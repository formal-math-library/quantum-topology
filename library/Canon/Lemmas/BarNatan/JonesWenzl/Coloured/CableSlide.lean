/-
Caps inside bands slide through crossings of cables.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingCapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BandAbsorption
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridSlide

/-!
# Crossings of cables and killed complexes

A cap on two strands of one cable slides through the crossing of two cables to a cap on two
strands of one cable, and every such cap arises at the bottom.  Hence a complex killed by all
these caps stays so under the crossings of both kinds stacked on top of it.

## Main results

* `BarNatan.LetterMoves.killedBands_cableUnit_mul`: crossings of cables keep complexes killed.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open TwistSlide (Slide FarEquiv)

attribute [local instance] additive_mapMat

namespace TwistSlide

/-- The exchanges of a word moved to the right. -/
theorem FarEquiv.shift (k : ℕ) {w w' : List ℕ} (h : FarEquiv w w') :
    FarEquiv (w.map (· + k)) (w'.map (· + k)) := by
  induction h with
  | refl w => exact .refl _
  | @swap u v j l h =>
    simpa using FarEquiv.swap (u.map (· + k)) (v.map (· + k)) (j := j + k) (l := l + k) (by omega)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A slide moved to the right. -/
theorem Slide.shift (k : ℕ) {n i j : ℕ} {w w' : List ℕ} {d s : ℕ} (h : Slide n i w w' j d s) :
    Slide (n + k) (i + k) (w.map (· + k)) (w'.map (· + k)) (j + k) d s := by
  induction h with
  | nil hi => exact .nil (by omega)
  | @farLeft i j hi h =>
    exact Slide.farLeft (n := n + k) (i := i + k) (j := j + k) (by omega) (by omega)
  | @farRight i j h hj =>
    exact (Slide.farRight (n := n + k) (i := i + k) (j := j + k) (by omega) (by omega)).congr rfl
      rfl (by simp; omega) rfl rfl rfl
  | @pair i j hi hj h =>
    exact Slide.pair (n := n + k) (i := i + k) (j := j + k) (by omega) (by omega) (by omega)
  | kink hi => exact .kink (by omega)
  | append _ _ ih₁ ih₂ => simpa using ih₁.append ih₂
  | far h _ ih => exact .far (h.shift k) ih

end TwistSlide

/-- The crossing of the first two cables is the grid. -/
theorem cableWord_zero (m : ℕ) : Braid.cableWord m 0 = gridWord m m := by
  have : ∀ p, ((List.range p).reverse.flatMap fun s => (List.range m).map fun t => m * 0 + s + t)
      = gridWord m p := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, ih, gridWord, List.range'_eq_map_range]
      simp
  exact this m

/-- The crossing of two cables is the grid moved to them. -/
theorem cableWord_eq_map_gridWord (m k : ℕ) :
    Braid.cableWord m k = (gridWord m m).map (· + m * k) := by
  rw [← cableWord_zero]
  simp only [Braid.cableWord, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun s _ => List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  omega

/-- A place starts a cap inside one of the bands of width `m`. -/
def InBand (m i : ℕ) : Prop := (i + 1) % m ≠ 0

/-- A cap inside a band slides through a crossing of two cables to such a cap, and all such caps
arise at the bottom. -/
theorem exists_slide_cableWord {m k N i : ℕ} (hk : m * (k + 2) ≤ N) (hi : i + 1 < N)
    (hb : InBand m i) :
    (∃ w' j d s, InBand m j ∧ Slide N i (Braid.cableWord m k) w' j d s) ∧
      ∃ w' j d s, InBand m j ∧ Slide N j (Braid.cableWord m k) w' i d s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have e : Braid.cableWord 0 k = [] := by simp [Braid.cableWord]
    rw [e]
    exact ⟨⟨_, i, _, _, hb, .nil hi⟩, _, i, _, _, hb, .nil hi⟩
  have hk2 : m * (k + 2) = m * k + (m + m) := by ring
  have hmem : ∀ x ∈ Braid.cableWord m k, m * k ≤ x ∧ x + 2 ≤ m * k + (m + m) := fun x hx => by
    have := Braid.le_of_mem_cableWord hx
    omega
  have hband : ∀ t, InBand m t → ¬ (t + 1 = m * k) ∧ ¬ (t + 1 = m * k + m) ∧
      ¬ (t + 1 = m * k + (m + m)) := fun t ht => by
    refine ⟨fun h => ht ?_, fun h => ht ?_, fun h => ht ?_⟩ <;> rw [h] <;>
      simp [Nat.add_mod]
  obtain ⟨b1, b2, b3⟩ := hband i hb
  rcases Nat.lt_or_ge i (m * k) with h | h
  · have S := Slide.farRightWord (n := N) hi (Braid.cableWord m k) fun x hx => by
      have := hmem x hx; omega
    exact ⟨⟨_, i, _, _, hb, S⟩, _, i, _, _, hb, S⟩
  rcases Nat.lt_or_ge i (m * k + (m + m)) with h' | h'
  swap
  · have S := Slide.farLeftWord (n := N) hi (Braid.cableWord m k) fun x hx => by
      have := hmem x hx; omega
    exact ⟨⟨_, i, _, _, hb, S⟩, _, i, _, _, hb, S⟩
  obtain ⟨p, rfl⟩ : ∃ p, i = p + m * k := ⟨i - m * k, by omega⟩
  have shiftBand : ∀ t, InBand m (t + m * k) ↔ InBand m t := fun t => by
    rw [InBand, InBand, show t + m * k + 1 = t + 1 + m * k by omega, Nat.add_mul_mod_self_left]
  have hN : N - m * k + m * k = N := by omega
  have hw : (gridWord m m).map (· + m * k) = Braid.cableWord m k :=
    (cableWord_eq_map_gridWord m k).symm
  have left : ∀ q, q + 1 < m → Slide N (q + m * k) (Braid.cableWord m k)
      ((gridWord m (m - 2)).map (· + m * k)) (q + m + m * k) m m := fun q hq =>
    ((TwistSlide.slide_gridWord_left (N := N - m * k) (n := m) m hq (by omega)).shift (m * k)).congr
      rfl hw rfl (by omega) rfl rfl |> (hN ▸ ·)
  have right : ∀ q, q + 1 < m → Slide N (q + m + m * k) (Braid.cableWord m k)
      ((gridWord (m - 2) m).map (· + m * k)) (q + m * k) m m := fun q hq =>
    ((TwistSlide.slide_gridWord_right (N := N - m * k) hq m (by omega)).shift (m * k)).congr
      (by omega) hw rfl rfl rfl rfl |> (hN ▸ ·)
  have inLow : ∀ q, q + 1 < m → InBand m (q + m * k) ∧ InBand m (q + m + m * k) := fun q hq => by
    have : InBand m q := by rw [InBand, Nat.mod_eq_of_lt hq]; omega
    refine ⟨(shiftBand q).2 this, (shiftBand _).2 ?_⟩
    rwa [InBand, show q + m + 1 = q + 1 + m by omega, Nat.add_mod_right]
  rcases Nat.lt_or_ge p m with hp | hp
  · have hq : p + 1 < m := by omega
    exact ⟨⟨_, _, _, _, (inLow p hq).2, left p hq⟩, _, _, _, _, (inLow p hq).2, right p hq⟩
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + m := ⟨p - m, by omega⟩
    have hq : q + 1 < m := by omega
    exact ⟨⟨_, _, _, _, (inLow q hq).1, right q hq⟩, _, _, _, _, (inLow q hq).1, left q hq⟩

variable {R : Type} [CommRing R] {a b c N : ℕ}

/-- A contractible lower factor makes the product contractible. -/
theorem isContractibleComplex_stack_right
    {A : CochainComplex (Mat_ (ShiftedDotted R (b + c))) ℤ} (hA : boundedAbove A)
    {K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ} (hK : boundedAbove K)
    (h : IsContractibleComplex K) :
    IsContractibleComplex (stackComplex (Or.inl rfl) A K hA hK) := by
  refine IsContractibleOn.nonempty_homotopy ?_
  refine isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (Or.inl rfl) 1
    (fun _ _ _ _ => Set.mem_univ _) fun x => ?_
  obtain ⟨e⟩ := nonempty_slotOne_complexIso (a := a) (b := b) (d := c) K
    (chosenObj (stackFamily A K) x) _ rfl
  exact ((isContractibleOn_map_of_isContractibleComplex _ h).of_homotopyEquiv
    (HomotopyEquiv.ofIso e.symm)).mono (Set.subset_univ _)

/-- A shifted cap kills whatever the cap kills. -/
theorem BddTangleComplex.KilledAt.shifted {X : BddTangleComplex R N} {i : ℕ} (h : X.KilledAt i)
    (hi : i + 1 < N) (r t : ℤ) :
    IsContractibleComplex (stackComplex (Or.inl rfl)
      (CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) i hi r t) X.1
      (boundedAbove_oneSummand r _) X.2) := by
  obtain ⟨_, hX⟩ := h
  let I := oneSummand (ComplexShape.up ℤ) r
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) t)
  have hI : boundedAbove I := boundedAbove_oneSummand r _
  obtain ⟨f⟩ := nonempty_stack_oneSummand (Or.inl rfl) r 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) t)
    (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N i hi)) 0)
  obtain ⟨g⟩ := nonempty_stackObj_id (R := R) (capDiagram N i hi) t 0
  let F := stackComplexMapIso (Or.inl rfl) hI (boundedAbove_diagramComplex R _ _) hI
      (boundedAbove_oneSummand 0 _) (Iso.refl _) (diagramIsoOneSummand _) ≪≫ f ≪≫
    oneSummandMapIso (r + 0) g ≪≫ (eqToIso (by rw [add_zero, add_zero]) :
      _ ≅ CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) i hi r t)
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hI
    (boundedAbove_diagramComplex R (ComplexShape.up ℤ)
      (Smoothing.ofDiagram (capDiagram N i hi))) X.2
  exact ((IsContractibleOn.of_homotopy (isContractibleComplex_stack_right hI
    (boundedAbove_stackComplex _ (boundedAbove_diagramComplex R _ _) X.2) hX).some
      Set.univ).of_homotopyEquiv (HomotopyEquiv.ofIso (α.symm ≪≫
        stackComplexMapIso (Or.inl rfl) (boundedAbove_stackComplex _ hI
          (boundedAbove_diagramComplex R _ _)) X.2 (boundedAbove_oneSummand r _) X.2 F
          (Iso.refl _)))).nonempty_homotopy

/-- The complex of a word of the kind `true` is the braid word complex. -/
theorem signedWord_true (w : List (Fin (N - 1))) :
    (signedWord R (w.map fun x => (x, true))).1 = braidWordComplex R w := by
  suffices h : signedWord R (w.map fun x => (x, true)) = braidWordData R w from
    congrArg Subtype.val h
  induction w with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons, signedWord, ih, braidWordData]; rfl

namespace StackClass

/-- A class is killed by the cap at `i`. -/
def KilledAt (x : StackClass R N) (i : ℕ) : Prop :=
  ∃ X, StackClass.mk X = x ∧ X.KilledAt i

/-- Every complex of a killed class is killed. -/
theorem killedAt_mk {X : BddTangleComplex R N} {i : ℕ} :
    (StackClass.mk X).KilledAt i ↔ X.KilledAt i :=
  ⟨fun ⟨_, hY, h⟩ => h.congr (StackClass.mk_eq_mk.1 hY), fun h => ⟨X, rfl, h⟩⟩

/-- A class killed by all caps inside bands of width `m`. -/
def KilledBands (m : ℕ) (x : StackClass R N) : Prop :=
  ∀ i, i + 1 < N → InBand m i → x.KilledAt i

end StackClass

namespace LetterMoves

variable (hL : LetterMoves R N) (hL' : LetterMoves R (N - 2))
include hL hL'

/-- **Crossings of cables keep complexes killed inside the bands.** -/
theorem killedBands_cableUnit_mul {m k : ℕ} (hk : m * (k + 2) ≤ N) (o : Bool)
    {x : StackClass R N} (hx : x.KilledBands m) :
    StackClass.KilledBands m ((hL.cableUnit m k o : StackClass R N) * x) := by
  intro i hi hb
  induction x using Quotient.ind with | _ X =>
  have hX : (StackClass.mk X).KilledBands m := hx
  change StackClass.KilledAt ((hL.cableUnit m k o : StackClass R N) * StackClass.mk X) i
  rw [← hL.mk_signedWord_cableLetters hk o, ← StackClass.mk_stack, StackClass.killedAt_mk]
  set W := finWord (N - 1) (Braid.cableWord m k) with hW
  have hmem : ∀ y ∈ Braid.cableWord m k, y < N - 1 := fun y hy => by
    have := Braid.le_of_mem_cableWord hy; omega
  have hWv : W.map Fin.val = Braid.cableWord m k := map_val_finWord hmem
  have hlet : ∀ o', cableLetters N m k o' = W.map fun x => (x, o') := fun o' => by
    rw [hW, cableLetters, finWord, List.map_filterMap]
    refine List.filterMap_congr fun y _ => ?_
    split_ifs <;> rfl
  obtain ⟨⟨w₁, j, d, s, hj, S⟩, ⟨w₂, j₂, d₂, s₂, hj₂, S₂⟩⟩ := exists_slide_cableWord hk hi hb
  have hdia : ∀ t (ht : t + 1 < N), boundedAbove (capAtComplex R t ht) := fun t ht =>
    boundedAbove_diagramComplex R _ _
  refine ⟨hi, ?_⟩
  cases o
  · -- the crossing of the kind `false`: undo the one of the kind `true`
    obtain ⟨W', hW', f⟩ := upFamily_capMoves.slide (R := R) (Or.inl rfl) S₂ W hWv
    have hj₂N : j₂ + 1 < N := S₂.range.1
    obtain ⟨e⟩ := f hj₂N hi d₂ s₂
    simp only [sub_self, show (s₂ : ℤ) + (-1) * s₂ = 0 by ring, upFamily_word] at e
    set Wt : BddTangleComplex R N := ⟨braidWordComplex R W, boundedAbove_braidWordComplex R W⟩
    set Wf := signedWord R (cableLetters N m k false) with hWf
    have hcancel : Nonempty (HomotopyEquiv (Wt.stack (Wf.stack X)).1 X.1) := by
      refine StackClass.mk_eq_mk.1 ?_
      have ht : StackClass.mk Wt = StackClass.mk (signedWord R (cableLetters N m k true)) :=
        congrArg StackClass.mk (Subtype.ext (by rw [hlet, signedWord_true]))
      rw [StackClass.mk_stack, StackClass.mk_stack, ht, hWf, hL.mk_signedWord_cableLetters hk,
        hL.mk_signedWord_cableLetters hk, ← mul_assoc, ← Units.val_mul]
      have := hL.cableUnit_mul_not m k true
      rw [Bool.not_true] at this
      rw [this, Units.val_one, one_mul]
    obtain ⟨E⟩ := hcancel
    -- the cap at the top of the other band kills the product
    have hkill : IsContractibleComplex (stackComplex (Or.inl rfl)
        (CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) j₂ hj₂N d₂ s₂)
        (Wt.stack (Wf.stack X)).1 (boundedAbove_oneSummand _ _) (Wt.stack (Wf.stack X)).2) := by
      obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
        (boundedAbove_oneSummand (c := ComplexShape.up ℤ) d₂
          (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N j₂ hj₂N)) s₂)) X.2
        (boundedAbove_oneSummand _ _) (Wt.stack (Wf.stack X)).2 ⟨HomotopyEquiv.refl _⟩ ⟨E.symm⟩
      obtain ⟨H⟩ := (StackClass.killedAt_mk.1 (hX j₂ hj₂N hj₂)).shifted hj₂N d₂ s₂
      exact ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv E').nonempty_homotopy
    set Wt' : BddTangleComplex R (N - 2) :=
      ⟨braidWordComplex R W', boundedAbove_braidWordComplex R W'⟩
    set Wf' := signedWord R ((W'.map fun x => (x, false)).reverse) with hWf'
    have hinv : Nonempty (HomotopyEquiv (Wf'.stack Wt').1
        (BddTangleComplex.id (R := R) (N := N - 2)).1) := by
      refine StackClass.mk_eq_mk.1 ?_
      have ht : StackClass.mk Wt' = StackClass.mk (signedWord R (W'.map fun x => (x, true))) :=
        congrArg StackClass.mk (Subtype.ext (signedWord_true W').symm)
      rw [StackClass.mk_stack, hWf', ht, mk_signedWord, mk_signedWord, StackClass.mk_id]
      clear_value Wt'
      clear ht hWf' Wf' f hW' e
      induction W' with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
          List.prod_cons, List.map_nil, List.prod_nil, mul_one]
        rw [mul_assoc, ← mul_assoc (StackClass.mk (signedLetter R (a, false)))]
        have := hL'.cancel a false
        rw [Bool.not_false] at this
        rw [this, one_mul, ih]
    obtain ⟨I⟩ := hinv
    -- reassociate and cancel on top
    let cap₀ := CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) i hi 0 0
    let cap₂ := CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) j₂ hj₂N (d₂ : ℤ) s₂
    have hc₀ : boundedAbove cap₀ := boundedAbove_oneSummand _ _
    have hc₂ : boundedAbove cap₂ := boundedAbove_oneSummand _ _
    have hY : boundedAbove (Wf.stack X).1 := (Wf.stack X).2
    obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hc₂ Wt.2 hY
    obtain ⟨α₀⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) Wt'.2 hc₀ hY
    obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_stackComplex (Or.inl rfl) hc₂ Wt.2) hY
      (boundedAbove_stackComplex (Or.inl rfl) Wt'.2 hc₀) hY ⟨e⟩ ⟨HomotopyEquiv.refl _⟩
    have hc₀Y := boundedAbove_stackComplex (Or.inl rfl) hc₀ hY
    have k₁ : IsContractibleComplex (stackComplex (Or.inl rfl) Wt'.1
        (stackComplex (Or.inl rfl) cap₀ (Wf.stack X).1 hc₀ hY) Wt'.2 hc₀Y) := by
      obtain ⟨H⟩ := hkill
      exact ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
        ((HomotopyEquiv.ofIso α₂.symm).trans (E₁.trans (HomotopyEquiv.ofIso α₀)))).nonempty_homotopy
    obtain ⟨H⟩ := isContractibleComplex_stack_right Wf'.2 (boundedAbove_stackComplex _ Wt'.2 hc₀Y)
      k₁
    obtain ⟨β⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) Wf'.2 Wt'.2 hc₀Y
    obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl) (Wf'.stack Wt').2 hc₀Y
      (BddTangleComplex.id (R := R) (N := N - 2)).2 hc₀Y ⟨I⟩ ⟨HomotopyEquiv.refl _⟩
    obtain ⟨u⟩ := nonempty_stackComplex_id_left (Or.inl rfl) _
      (BddTangleComplex.id (R := R) (N := N - 2)).2 hc₀Y
    exact ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
      ((HomotopyEquiv.ofIso β.symm).trans (E₂.trans ((HomotopyEquiv.ofIso u).trans
        (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) hc₀ hY (hdia i hi) hY
          (diagramIsoOneSummand _).symm (Iso.refl _))))))).nonempty_homotopy
  · -- the crossing of the kind `true`: the cap slides through
    obtain ⟨W', hW', f⟩ := upFamily_capMoves.slide (R := R) (Or.inl rfl) S W hWv
    have hjN : j + 1 < N := S.range.2.1
    obtain ⟨e⟩ := f hi hjN 0 0
    simp only [upFamily_word] at e
    let cap₁ := CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) i hi (0 : ℤ) 0
    let cap₂ := CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) j hjN ((0 : ℤ) - d)
      (0 + -1 * (s : ℤ))
    have hc₁ : boundedAbove cap₁ := boundedAbove_oneSummand _ _
    have hc₂ : boundedAbove cap₂ := boundedAbove_oneSummand _ _
    have hWb := boundedAbove_braidWordComplex R W
    have hWb' := boundedAbove_braidWordComplex R W'
    obtain ⟨α₁⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hc₁ hWb X.2
    obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hWb' hc₂ X.2
    obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_stackComplex (Or.inl rfl) hc₁ hWb) X.2
      (boundedAbove_stackComplex (Or.inl rfl) hWb' hc₂) X.2 ⟨e⟩ ⟨HomotopyEquiv.refl _⟩
    obtain ⟨H⟩ := isContractibleComplex_stack_right hWb'
      (boundedAbove_stackComplex (Or.inl rfl) hc₂ X.2)
      ((StackClass.killedAt_mk.1 (hX j hjN hj)).shifted hjN _ _)
    have ew : (signedWord R (cableLetters N m k true)).1 = braidWordComplex R W := by
      rw [hlet, signedWord_true]
    have hS := ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
      ((HomotopyEquiv.ofIso α₂.symm).trans (E₁.symm.trans ((HomotopyEquiv.ofIso α₁).trans
        (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) hc₁
          (boundedAbove_stackComplex (Or.inl rfl) hWb X.2) (hdia i hi)
          ((signedWord R (cableLetters N m k true)).stack X).2 (diagramIsoOneSummand _).symm
          (stackComplexMapIso (Or.inl rfl) hWb X.2 (signedWord R (cableLetters N m k true)).2 X.2
            (eqToIso ew.symm) (Iso.refl _)))))))).nonempty_homotopy
    exact hS

end LetterMoves

end BarNatan
