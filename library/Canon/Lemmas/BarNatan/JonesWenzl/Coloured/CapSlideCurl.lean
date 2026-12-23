/-
A cap slides through a cabled curl.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingCapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ClosureComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlDepth
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridSlide
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCaps

/-!
# Caps through cabled curls

A cap on a cabled curl moves into the partial closure, slides through the grid, goes round the
closed strands, slides through what is left of the grid and leaves the closure at the bottom.
For `n` strands this costs `2 n - 2` in the homological and `2 n` in the quantum degree.

## Main results

* `BarNatan.nonempty_cap_curlComplex`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open TwistSlide (Slide)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

/-- A slide of a cap through a word, however the numbers of points are named. -/
theorem nonempty_capTo_slide {N N₁ M M' : ℕ} (hN : N₁ = N) (h : N - 2 = M) (h' : N₁ - 2 = M')
    (hM : M' = M) {i j : ℕ} {w w' : List ℕ} {d s : ℕ} (hs : Slide N i w w' j d s)
    (hw : ∀ x ∈ w, x + 1 < N) (hi : i + 1 < N) (hj : j + 1 < N₁) (r t : ℤ) :
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (capToComplex R h i hi r t) (wordTo R hN w)
        (boundedAbove_oneSummand r _) (boundedAbove_wordTo hN w))
      (stackComplex (Or.inl rfl) (wordTo R hM w') (capToComplex R h' j hj (r - d) (t - s))
        (boundedAbove_wordTo hM w') (boundedAbove_oneSummand _ _))) := by
  subst hN h h'
  obtain ⟨W', hW', f⟩ := upFamily_capMoves.slide (R := R) (Or.inl rfl) hs (finWord (N₁ - 1) w)
    (map_val_finWord fun x hx => Nat.lt_sub_of_add_lt (hw x hx))
  obtain rfl : W' = finWord (N₁ - 2 - 1) w' :=
    List.map_injective_iff.2 Fin.val_injective (hW'.trans (map_val_finWord fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 (hW'.symm ▸ hx : x ∈ W'.map Fin.val)
      exact y.isLt).symm)
  obtain ⟨e⟩ := f hi hj r t
  simp only [upFamily_word, show t + (-1 : ℤ) * s = t - s by ring] at e
  exact ⟨e⟩

/-- A cap slides through the closed grid of a cabled curl. -/
theorem nonempty_cap_traceWord {n m : ℕ} (h₀ : n - 2 = m) (i : ℕ) (hi : i + 1 < n) (r t : ℤ) :
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (capToComplex R h₀ i hi r t) (traceWord R n n (gridWord n n))
        (boundedAbove_oneSummand r _) (boundedAbove_traceWord R _ _ _))
      (stackComplex (Or.inl rfl) (traceWord R m m (gridWord m m))
        (capToComplex R h₀ i hi (r - n - m) (t - n - m))
        (boundedAbove_traceWord R _ _ _) (boundedAbove_oneSummand _ _))) := by
  let c₂ := capToComplex R h₀ i hi (r - n - m) (t - n - m)
  have hA : n + n - 2 = m + n := by omega
  have hA' : n + n - 2 = n + m := by omega
  have hB : m + n - 2 = m + m := by omega
  have hB' : n + m - 2 = m + m := by omega
  have hM : n + m = m + n := Nat.add_comm n m
  have bc : ∀ {a b : ℕ} (F : ShiftedDotted R (n + m) ⥤ ShiftedDotted R (a + b)) [F.Additive]
      (r' t' : ℤ), boundedAbove ((F.mapMat_.mapHomologicalComplex _).obj
        (capToComplex R h₀ i hi r' t')) := fun F _ r' t' =>
    boundedAbove_mapMat F (boundedAbove_oneSummand r' _)
  obtain ⟨e₁⟩ := nonempty_traceComplex_stack_top (a := n) (l := n) (Or.inl rfl)
    (capToComplex R h₀ i hi r t) (braidWordComplex R (finWord (n + n - 1) (gridWord n n)))
    (bc _ r t) (boundedAbove_braidWordComplex R _) (boundedAbove_oneSummand r _)
    (boundedAbove_traceWord R n n _)
  obtain ⟨p₁⟩ := nonempty_padRight_capTo (R := R) n h₀ hA hi (by omega) r t
  have sl₁ : Slide (n + n) i (gridWord n n) (gridWord n m) (n + i) n n :=
    (TwistSlide.slide_gridWord_left n (p := i) (by omega) le_rfl).congr rfl rfl
      (by rw [h₀]) rfl rfl rfl
  obtain ⟨s₁⟩ := nonempty_capTo_slide (R := R) (N₁ := n + n) rfl hA hA' hM sl₁
    (fun x hx => lt_of_mem_gridWord x hx) (by omega) (by omega) r t
  obtain ⟨q₁⟩ := nonempty_padLeft_capTo (R := R) n h₀ hA' hi (by omega) (r - n) (t - n)
  obtain ⟨e₂⟩ := nonempty_traceComplex_stack_cycle (a := n) (b := m) (Or.inl rfl)
    (wordTo R hM (gridWord n m)) (capToComplex R h₀ i hi (r - n) (t - n))
    (boundedAbove_wordTo hM _) (bc _ _ _) (bc _ _ _)
  obtain ⟨q₂⟩ := nonempty_padLeft_capTo (R := R) m h₀ hB hi (by omega) (r - n) (t - n)
  have sl₂ : Slide (m + n) (m + i) (gridWord n m) (gridWord m m) i m m :=
    (TwistSlide.slide_gridWord_right hi m (le_of_eq (Nat.add_comm n m))).congr rfl rfl
      (by rw [h₀]) rfl rfl rfl
  obtain ⟨s₂⟩ := nonempty_capTo_slide (R := R) hM hB hB' rfl sl₂
    (fun x hx => (lt_of_mem_gridWord x hx).trans_eq hM) (by omega) (by omega) (r - n) (t - n)
  obtain ⟨q₃⟩ := nonempty_padRight_capTo (R := R) m h₀ hB' hi (by omega) (r - n - m) (t - n - m)
  obtain ⟨e₃⟩ := nonempty_traceComplex_stack_bot (c := m) (Or.inl rfl)
    (wordTo R (rfl : m + m = m + m) (gridWord m m)) c₂ (boundedAbove_wordTo _ _) (bc _ _ _)
    (boundedAbove_traceWord R m m _) (boundedAbove_oneSummand _ _)
  let T₁ := (traceFunctor n m n R).mapMat_
  let T₂ := (traceFunctor n m m R).mapMat_
  exact ⟨(HomotopyEquiv.ofIso e₁.symm).trans
    ((T₁.mapHomotopyEquiv ((HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) (bc _ r t)
        (boundedAbove_braidWordComplex R _) (boundedAbove_oneSummand r _)
        (boundedAbove_braidWordComplex R _) p₁ (Iso.refl _))).trans
      (s₁.trans (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) (boundedAbove_wordTo hM _)
        (boundedAbove_oneSummand _ _) (boundedAbove_wordTo hM _) (bc _ _ _) (Iso.refl _)
          q₁.symm))))).trans
    ((HomotopyEquiv.ofIso e₂).trans
    ((T₂.mapHomotopyEquiv ((HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) (bc _ _ _)
        (boundedAbove_wordTo hM _) (boundedAbove_oneSummand _ _) (boundedAbove_wordTo hM _)
          q₂ (Iso.refl _))).trans
      (s₂.trans (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) (boundedAbove_wordTo _ _)
        (boundedAbove_oneSummand _ _) (boundedAbove_wordTo _ _) (bc _ _ _) (Iso.refl _)
          q₃.symm))))).trans (HomotopyEquiv.ofIso e₃))))⟩

/-- The shift of the identity above a cap. -/
theorem nonempty_cap_stack_shift (m i : ℕ) (hi : i + 1 < m + 2) (r t : ℤ) :
    Nonempty (stackComplex (Or.inl rfl) (capSummand R (m + 2) i hi r t)
        (oneSummand (ComplexShape.up ℤ) 0 (ShiftedDotted.of R
          (Smoothing.ofDiagram (Diagram.id (m + 2))) (-((m + 2 : ℕ) : ℤ))))
        (boundedAbove_oneSummand r _) (boundedAbove_oneSummand 0 _) ≅
      stackComplex (Or.inl rfl) (oneSummand (ComplexShape.up ℤ) 0 (ShiftedDotted.of R
          (Smoothing.ofDiagram (Diagram.id m)) (-(m : ℤ))))
        (capSummand R (m + 2) i hi r (t - 2))
        (boundedAbove_oneSummand 0 _) (boundedAbove_oneSummand r _)) := by
  let I := fun (k : ℕ) => ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id k)) (-(k : ℤ))
  let C := fun s => ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram (m + 2) i hi)) s
  obtain ⟨e₁⟩ := nonempty_stack_oneSummand (a := m + 2) (Or.inl rfl) r 0 (C t) (I (m + 2))
  obtain ⟨e₂⟩ := nonempty_stack_oneSummand (b := m) (Or.inl rfl) 0 r (I m) (C (t - 2))
  have hd : ∀ {a b : ℕ} (D : Diagram a b) (s : ℤ),
      (ShiftedDotted.of R (Smoothing.ofDiagram D) s).smoothing.toDiagram = D ∧
        (ShiftedDotted.of R (Smoothing.ofDiagram D) s).smoothing.loopCount = 0 :=
    fun D s => ⟨Smoothing.toDiagram_ofDiagram D, Smoothing.loopCount_ofDiagram D⟩
  obtain ⟨h₁, l₁⟩ := stackObj_of_diagrams (hd (capDiagram (m + 2) i hi) t)
    (hd (Diagram.id (m + 2)) (-((m + 2 : ℕ) : ℤ)))
    ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
  obtain ⟨h₂, l₂⟩ := stackObj_of_diagrams (X := I m) (Y := C (t - 2)) (hd _ _) (hd _ _)
    ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
  have g : stackObj (C t) (I (m + 2)) ≅ stackObj (I m) (C (t - 2)) :=
    ShiftedDotted.isoOfDiagram _ _ (h₁.trans h₂.symm) (l₁.trans l₂.symm) (by
      simp only [shift_stackObj, C, I, ShiftedDotted.shift_of]
      push_cast
      ring)
  exact ⟨e₁ ≪≫ oneSummandMapIso _ g ≪≫ eqToIso (by rw [add_zero, zero_add]) ≪≫ e₂.symm⟩

/-- **A cap slides through a cabled curl**, losing `2 n - 2` in the homological and `2 n` in the
quantum degree. -/
theorem nonempty_cap_curlComplex (n i : ℕ) (hi : i + 1 < n) (r t : ℤ) :
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (capSummand R n i hi r t) (curlComplex R n)
        (boundedAbove_oneSummand r _) (boundedAbove_curlComplex R n))
      (stackComplex (Or.inl rfl) (curlComplex R (n - 2))
        (capSummand R n i hi (r - (2 * n - 2)) (t - 2 * n))
        (boundedAbove_curlComplex R (n - 2)) (boundedAbove_oneSummand _ _))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e⟩ := nonempty_cap_stack_shift (R := R) m i hi r t
  obtain ⟨E⟩ := nonempty_cap_traceWord (R := R) (show m + 2 - 2 = m from rfl) i hi r (t - 2)
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl)
    (boundedAbove_oneSummand r (ShiftedDotted.of R (Smoothing.ofDiagram
      (capDiagram (m + 2) i hi)) t))
    (boundedAbove_oneSummand (c := ComplexShape.up ℤ) 0 (ShiftedDotted.of R
      (Smoothing.ofDiagram (Diagram.id (m + 2))) (-((m + 2 : ℕ) : ℤ))))
    (boundedAbove_traceWord R (m + 2) (m + 2) (gridWord (m + 2) (m + 2)))
  let I : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ := oneSummand (ComplexShape.up ℤ) 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id m)) (-(m : ℤ)))
  have hI : boundedAbove I := boundedAbove_oneSummand 0 _
  have hT := boundedAbove_traceWord R (m + 2) (m + 2) (gridWord (m + 2) (m + 2))
  have hT' := boundedAbove_traceWord R m m (gridWord m m)
  have hC : ∀ r' t', boundedAbove (capSummand R (m + 2) i hi r' t') :=
    fun r' t' => boundedAbove_oneSummand _ _
  let f := stackComplexMapIso (Or.inl rfl) (boundedAbove_stackComplex _ _ _) hT
    (boundedAbove_stackComplex (Or.inl rfl) hI (hC r (t - 2))) hT e (Iso.refl _)
  obtain ⟨β⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hI (hC r (t - 2)) hT
  obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl) hI
    (boundedAbove_stackComplex (Or.inl rfl) (hC r (t - 2)) hT) hI
    (boundedAbove_stackComplex (Or.inl rfl) hT'
      (hC (r - (m + 2 : ℕ) - m) (t - 2 - (m + 2 : ℕ) - m))) ⟨HomotopyEquiv.refl _⟩ ⟨E⟩
  obtain ⟨γ⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hI hT'
    (hC (r - (m + 2 : ℕ) - m) (t - 2 - (m + 2 : ℕ) - m))
  rw [show r - (2 * ((m + 2 : ℕ) : ℤ) - 2) = r - (m + 2 : ℕ) - m by push_cast; ring,
    show t - 2 * ((m + 2 : ℕ) : ℤ) = t - 2 - (m + 2 : ℕ) - m by push_cast; ring]
  exact ⟨(HomotopyEquiv.ofIso (α.symm ≪≫ f ≪≫ β)).trans
    (E'.trans (HomotopyEquiv.ofIso γ.symm))⟩

end BarNatan

end
