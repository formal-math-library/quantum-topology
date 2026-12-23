/-
A slide of a cap through a word is a homotopy equivalence of the stacked complexes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Depth
import Canon.Lemmas.BarNatan.JonesWenzl.Slide

/-!
# Soundness of slides

`BarNatan.CrossingFamily.CapMoves K K'` collects the local moves of a crossing family `K` on `n`
strands and a family `K'` on `n - 2` strands at the caps: exchange of far crossings, the crossing
past a cap, the pair move and the kink, the last two with degree `-1` and shifts `σ`, `2σ`.  With
them every slide of `BarNatan.TwistSlide.Slide` gives a homotopy equivalence, so a cap on the
`k`-th power of the full twist lies deep.

## Main results

* `BarNatan.CrossingFamily.CapMoves.slide`: soundness.
* `BarNatan.CrossingFamily.CapMoves.hasModel_cap_fullTwist`: a cap on a power of the full twist.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b : ℕ}

/-- A shift may be split off as a shifted identity tangle stacked on top. -/
theorem nonempty_stackObj_id (D : Diagram a b) (t u : ℤ) :
    Nonempty (stackObj (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id b)) t)
      (ShiftedDotted.of R (Smoothing.ofDiagram D) u) ≅
        ShiftedDotted.of R (Smoothing.ofDiagram D) (t + u)) := by
  refine ⟨ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_⟩
  · rw [toDiagram_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram, Smoothing.toDiagram_ofDiagram,
      Diagram.comp_id]
  · rw [loopCount_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram, Smoothing.loopCount_ofDiagram,
      Smoothing.toDiagram_ofDiagram, Smoothing.toDiagram_ofDiagram, Diagram.loops_id_right]
  · rw [shift_stackObj, ShiftedDotted.shift_of, ShiftedDotted.shift_of, ShiftedDotted.shift_of]

variable (hc : StepsByOne sh)

/-- An equivalence of a diagram in degree `0` stacked on a complex with a diagram in one degree
may be shifted in degree and quantum degree. -/
theorem nonempty_homotopyEquiv_shift {c : ℕ} {D : Diagram b c} {D' : Diagram a c}
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X) {p v : ℤ}
    (e : Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh 0 (ShiftedDotted.of R (Smoothing.ofDiagram D) 0)) X
        (boundedAbove_oneSummand 0 _) hX)
      (oneSummand sh p (ShiftedDotted.of R (Smoothing.ofDiagram D') v)))) (r t : ℤ) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh r (ShiftedDotted.of R (Smoothing.ofDiagram D) t)) X
        (boundedAbove_oneSummand r _) hX)
      (oneSummand sh (r + p) (ShiftedDotted.of R (Smoothing.ofDiagram D') (t + v)))) := by
  obtain ⟨e⟩ := e
  let I := ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id c)) t
  obtain ⟨f⟩ := nonempty_stack_oneSummand hc r 0 I (ShiftedDotted.of R (Smoothing.ofDiagram D) 0)
  obtain ⟨g⟩ := nonempty_stackObj_id (R := R) D t 0
  obtain ⟨f'⟩ := nonempty_stack_oneSummand hc r p I (ShiftedDotted.of R (Smoothing.ofDiagram D') v)
  obtain ⟨g'⟩ := nonempty_stackObj_id (R := R) D' t v
  let F := f ≪≫ oneSummandMapIso (r + 0) g ≪≫
    (eqToIso (by rw [add_zero, add_zero]) :
      _ ≅ oneSummand sh r (ShiftedDotted.of R (Smoothing.ofDiagram D) t))
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_oneSummand r _) hX
      (boundedAbove_stackComplex hc (boundedAbove_oneSummand r I) (boundedAbove_oneSummand 0 _)) hX
          ⟨(HomotopyEquiv.ofIso F.symm)⟩ ⟨(HomotopyEquiv.refl X)⟩
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := hc) (boundedAbove_oneSummand r I)
    (boundedAbove_oneSummand 0 (ShiftedDotted.of R (Smoothing.ofDiagram D) 0)) hX
  obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_oneSummand r I)
      (boundedAbove_stackComplex hc (boundedAbove_oneSummand 0 _) hX)
      (boundedAbove_oneSummand r I) (boundedAbove_oneSummand p _) ⟨HomotopyEquiv.refl _⟩ ⟨e⟩
  exact ⟨((E.trans (HomotopyEquiv.ofIso α)).trans E').trans
    (HomotopyEquiv.ofIso (f' ≪≫ oneSummandMapIso (r + p) g'))⟩

namespace CrossingFamily

variable {σ : ℤ} {n : ℕ} (K : CrossingFamily R sh σ n)

/-- The complex of a word and of a word after it stack to that of the whole word. -/
theorem nonempty_word_append : ∀ u v : List (Fin (n - 1)),
    Nonempty (HomotopyEquiv (K.word hc (u ++ v))
      (stackComplex hc (K.word hc u) (K.word hc v) (K.boundedAbove_word hc u)
        (K.boundedAbove_word hc v)))
  | [], v => by
    obtain ⟨e⟩ := nonempty_stackComplex_id_left hc _ (boundedAbove_diagramComplex R sh _)
      (K.boundedAbove_word hc v)
    exact ⟨HomotopyEquiv.ofIso e.symm⟩
  | i :: u, v => by
    obtain ⟨e⟩ := nonempty_word_append u v
    obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := hc) (K.bdd i) (K.boundedAbove_word hc u)
      (K.boundedAbove_word hc v)
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (K.bdd i) (K.boundedAbove_word hc (u ++ v))
      (K.bdd i) (boundedAbove_stackComplex hc (K.boundedAbove_word hc u)
        (K.boundedAbove_word hc v)) ⟨(HomotopyEquiv.refl (K.cx i))⟩ ⟨e⟩
    exact ⟨E.trans (HomotopyEquiv.ofIso α.symm)⟩

/-- The complex of one letter is that of the crossing. -/
theorem nonempty_word_singleton (i : Fin (n - 1)) : Nonempty (K.word hc [i] ≅ K.cx i) :=
  nonempty_stackComplex_id_right hc _ (K.bdd i)
      (boundedAbove_diagramComplex R sh _)

/-- The complex of a word is within the bounds `0`, `0`. -/
theorem hasModel_word : ∀ w : List (Fin (n - 1)), HasModel (Within σ 0 0) (K.word hc w)
  | [] => by
    refine (HasModel.self (finite_support_oneSummand 0 _) (within_oneSummand ?_)).of_homotopyEquiv
      (HomotopyEquiv.ofIso (diagramIsoOneSummand _).symm)
    refine ⟨le_rfl, ?_⟩
    rw [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
    simp
  | i :: w => by
    obtain ⟨r₀, r₁, U₀, U₁, h₀, h₁, ⟨s⟩⟩ := K.ext i
    obtain ⟨M, ⟨e⟩, hf, hb⟩ := hasModel_word w
    have hM := boundedAbove_of_finite_support hf
    have hend : ∀ (r : ℤ) (U : ShiftedDotted R (n + n)), Light σ r U →
        HasModel (Within σ 0 0) (stackComplex hc (oneSummand sh r U) (K.word hc w)
          (boundedAbove_oneSummand r U) (K.boundedAbove_word hc w)) := by
      intro r U hU
      obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_oneSummand r U)
          (K.boundedAbove_word hc w)
        (boundedAbove_oneSummand r U) hM ⟨HomotopyEquiv.refl _⟩ ⟨e⟩
      refine (HasModel.self (finite_support_stackComplex hc (boundedAbove_oneSummand r U) hM
        (finite_support_oneSummand r U) hf) fun j z => ?_).of_homotopyEquiv E.symm
      obtain ⟨p, x, q, y, hj, hz⟩ := exists_summand_stackComplex hc (boundedAbove_oneSummand r U)
        hM j z
      rw [hz, hj]
      obtain rfl : p = r := x.down
      exact hU.within_stackObj (hb q y)
    exact HasModel.of_splitting (stackSplittingTop hc s (boundedAbove_oneSummand r₀ U₀)
      (boundedAbove_oneSummand r₁ U₁) (K.bdd i) (K.boundedAbove_word hc w)) (hend r₀ U₀ h₀)
      (hend r₁ U₁ h₁)

variable (K' : CrossingFamily R sh σ (n - 2))

/-- The local moves at the caps. -/
structure CapMoves : Prop where
  /-- Far crossings exchange. -/
  far : ∀ j l : Fin (n - 1), (j : ℕ) + 1 < l ∨ (l : ℕ) + 1 < j →
    Nonempty (HomotopyEquiv (stackComplex hc (K.cx j) (K.cx l) (K.bdd j) (K.bdd l))
      (stackComplex hc (K.cx l) (K.cx j) (K.bdd l) (K.bdd j)))
  /-- A crossing passes a cap on other strands. -/
  farCap : ∀ (i : ℕ) (hi : i + 1 < n) (j : Fin (n - 1)) (j' : Fin (n - 2 - 1)),
    ((j : ℕ) + 1 < i ∧ (j' : ℕ) = j) ∨ (i + 1 < (j : ℕ) ∧ (j' : ℕ) + 2 = j) → ∀ r t : ℤ,
    Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh r (ShiftedDotted.of R
        (Smoothing.ofDiagram (capDiagram n i hi)) t)) (K.cx j)
        (boundedAbove_oneSummand r _) (K.bdd j))
      (stackComplex hc (K'.cx j') (oneSummand sh r (ShiftedDotted.of R
        (Smoothing.ofDiagram (capDiagram n i hi)) t))
        (K'.bdd j') (boundedAbove_oneSummand r _)))
  /-- The pair move. -/
  pair : ∀ (i : ℕ) (hi : i + 1 < n) (j i' : Fin (n - 1)), (i' : ℕ) = i →
    (j : ℕ) + 1 = i ∨ i + 1 = (j : ℕ) →
    Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh 0 (ShiftedDotted.of R
        (Smoothing.ofDiagram (capDiagram n i hi)) 0))
        (stackComplex hc (K.cx j) (K.cx i') (K.bdd j) (K.bdd i'))
        (boundedAbove_oneSummand 0 _) (boundedAbove_stackComplex hc _ _))
      (oneSummand sh (-1) (ShiftedDotted.of R
        (Smoothing.ofDiagram (capDiagram n j (Nat.add_lt_of_lt_sub j.isLt))) σ)))
  /-- The kink. -/
  kink : ∀ (i : ℕ) (hi : i + 1 < n) (i' : Fin (n - 1)), (i' : ℕ) = i →
    Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh 0 (ShiftedDotted.of R
        (Smoothing.ofDiagram (capDiagram n i hi)) 0)) (K.cx i')
        (boundedAbove_oneSummand 0 _) (K.bdd i'))
      (oneSummand sh (-1) (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) (σ * 2))))

namespace CapMoves

variable {K K'} (M : CapMoves hc K K')

include M in
/-- Far equivalent words have equivalent complexes. -/
theorem farEquiv {w w' : List ℕ} (h : TwistSlide.FarEquiv w w') :
    ∀ W : List (Fin (n - 1)), W.map Fin.val = w → ∃ W' : List (Fin (n - 1)),
      W'.map Fin.val = w' ∧ Nonempty (HomotopyEquiv (K.word hc W) (K.word hc W')) := by
  induction h with
  | refl w => exact fun W hW => ⟨W, hW, ⟨HomotopyEquiv.refl _⟩⟩
  | @swap u v j l h =>
    intro W hW
    obtain ⟨U, W₁, rfl, hU, hW₁⟩ := List.map_eq_append_iff.1 hW
    obtain ⟨J, W₂, rfl, hJ, hW₂⟩ := List.map_eq_cons_iff.1 hW₁
    obtain ⟨L, V, rfl, hL, hV⟩ := List.map_eq_cons_iff.1 hW₂
    refine ⟨U ++ L :: J :: V, by simp [hU, hV, hJ, hL], ?_⟩
    obtain ⟨e⟩ := M.far J L (by omega)
    obtain ⟨a₁⟩ := nonempty_stackComplex_assoc (hc := hc) (K.bdd J) (K.bdd L) (K.boundedAbove_word
        hc V)
    obtain ⟨a₂⟩ := nonempty_stackComplex_assoc (hc := hc) (K.bdd L) (K.bdd J) (K.boundedAbove_word
        hc V)
    obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_stackComplex hc _ _)
        (K.boundedAbove_word hc V)
      (boundedAbove_stackComplex hc _ _) (K.boundedAbove_word hc V) ⟨e⟩ ⟨HomotopyEquiv.refl _⟩
    obtain ⟨b₁⟩ := K.nonempty_word_append hc U (J :: L :: V)
    obtain ⟨b₂⟩ := K.nonempty_word_append hc U (L :: J :: V)
    obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex hc (K.boundedAbove_word hc U)
        (K.boundedAbove_word hc (J :: L :: V))
      (K.boundedAbove_word hc U) (K.boundedAbove_word hc (L :: J :: V)) ⟨HomotopyEquiv.refl _⟩
          ⟨(((HomotopyEquiv.ofIso a₁.symm).trans E₁).trans (HomotopyEquiv.ofIso a₂))⟩
    exact ⟨(b₁.trans E₂).trans b₂.symm⟩
  | trans _ _ ih₁ ih₂ =>
    intro W hW
    obtain ⟨W₁, h₁, ⟨e₁⟩⟩ := ih₁ W hW
    obtain ⟨W₂, h₂, ⟨e₂⟩⟩ := ih₂ W₁ h₁
    exact ⟨W₂, h₂, ⟨e₁.trans e₂⟩⟩

/-- An equivalence past one crossing as one past the words of one letter. -/
theorem one_letter (J : Fin (n - 1)) (J' : Fin (n - 2 - 1))
    {A B : HomologicalComplex (Mat_ (ShiftedDotted R (n + (n - 2)))) sh} {hA : boundedAbove A}
    {hB : boundedAbove B}
    (h : Nonempty (HomotopyEquiv (stackComplex hc A (K.cx J) hA (K.bdd J))
      (stackComplex hc (K'.cx J') B (K'.bdd J') hB))) :
    Nonempty (HomotopyEquiv (stackComplex hc A (K.word hc [J]) hA (K.boundedAbove_word hc [J]))
      (stackComplex hc (K'.word hc [J']) B (K'.boundedAbove_word hc [J']) hB)) := by
  obtain ⟨e⟩ := h
  obtain ⟨a₁⟩ := K.nonempty_word_singleton hc J
  obtain ⟨a₂⟩ := K'.nonempty_word_singleton hc J'
  obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex hc hA (K.boundedAbove_word hc [J])
      hA (K.bdd J) ⟨(HomotopyEquiv.refl A)⟩ ⟨(HomotopyEquiv.ofIso a₁)⟩
  obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex hc (K'.bdd J') hB
      (K'.boundedAbove_word hc [J']) hB ⟨(HomotopyEquiv.ofIso a₂.symm)⟩ ⟨(HomotopyEquiv.refl B)⟩
  exact ⟨(E₁.trans e).trans E₂⟩

variable (R sh) in
/-- The cap at `i`, shifted by `t`, as a complex in degree `r`. -/
abbrev capComplex (i : ℕ) (hi : i + 1 < n) (r t : ℤ) :
    HomologicalComplex (Mat_ (ShiftedDotted R (n + (n - 2)))) sh :=
  oneSummand sh r (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) t)

include M in
/-- **Soundness of slides.** -/
theorem slide {i j : ℕ} {w w' : List ℕ} {d s : ℕ} (h : TwistSlide.Slide n i w w' j d s) :
    ∀ W : List (Fin (n - 1)), W.map Fin.val = w → ∃ W' : List (Fin (n - 2 - 1)),
      W'.map Fin.val = w' ∧ ∀ (hi : i + 1 < n) (hj : j + 1 < n) (r t : ℤ),
        Nonempty (HomotopyEquiv
          (stackComplex hc (capComplex R sh i hi r t) (K.word hc W) (boundedAbove_oneSummand r _)
            (K.boundedAbove_word hc W))
          (stackComplex hc (K'.word hc W') (capComplex R sh j hj (r - d) (t + σ * s))
            (K'.boundedAbove_word hc W') (boundedAbove_oneSummand _ _))) := by
  induction h with
  | @nil i hi =>
    intro W hW
    obtain rfl : W = [] := List.map_eq_nil_iff.1 hW
    refine ⟨[], rfl, fun _ _ r t => ?_⟩
    simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]
    obtain ⟨e⟩ := nonempty_stackComplex_id_right hc _ (boundedAbove_oneSummand (c := sh) r
      (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) t))
      (boundedAbove_diagramComplex R sh _)
    obtain ⟨e'⟩ := nonempty_stackComplex_id_left hc _ (boundedAbove_diagramComplex R sh _)
      (boundedAbove_oneSummand (c := sh) r
      (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) t))
    exact ⟨HomotopyEquiv.ofIso (e ≪≫ e'.symm)⟩
  | @farLeft i j hi h =>
    intro W hW
    obtain ⟨J, W₁, rfl, hJ, hW₁⟩ := List.map_eq_cons_iff.1 hW
    obtain rfl : W₁ = [] := List.map_eq_nil_iff.1 hW₁
    refine ⟨[⟨j, by omega⟩], rfl, fun _ _ r t => ?_⟩
    simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]
    exact one_letter hc J ⟨j, by omega⟩ (M.farCap i hi J _ (Or.inl ⟨by omega, hJ.symm⟩) r t)
  | @farRight i j h hj =>
    intro W hW
    obtain ⟨J, W₁, rfl, hJ, hW₁⟩ := List.map_eq_cons_iff.1 hW
    obtain rfl : W₁ = [] := List.map_eq_nil_iff.1 hW₁
    refine ⟨[⟨j - 2, by omega⟩], rfl, fun hi _ r t => ?_⟩
    simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]
    exact one_letter hc J ⟨j - 2, by omega⟩
      (M.farCap i hi J _ (Or.inr ⟨by omega, by simp only; omega⟩) r t)
  | @pair i j hi hj h =>
    intro W hW
    obtain ⟨J, W₁, rfl, hJ, hW₁⟩ := List.map_eq_cons_iff.1 hW
    obtain ⟨I, W₂, rfl, hI, hW₂⟩ := List.map_eq_cons_iff.1 hW₁
    obtain rfl : W₂ = [] := List.map_eq_nil_iff.1 hW₂
    refine ⟨[], rfl, fun _ hj' r t => ?_⟩
    subst hJ
    obtain ⟨e⟩ := nonempty_homotopyEquiv_shift hc (boundedAbove_stackComplex hc _ _)
      (M.pair i hi J I hI h) r t
    obtain ⟨a₁⟩ := K.nonempty_word_singleton hc I
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_oneSummand r _)
        (K.boundedAbove_word hc [J, I])
      (boundedAbove_oneSummand r _) (boundedAbove_stackComplex hc (K.bdd J) (K.bdd I))
          ⟨HomotopyEquiv.refl (capComplex R sh i hi r t)⟩
          ⟨(nonempty_homotopyEquiv_stackComplex hc (K.bdd J) (K.boundedAbove_word hc [I])
        (K.bdd J) (K.bdd I) ⟨(HomotopyEquiv.refl (K.cx J))⟩ ⟨(HomotopyEquiv.ofIso a₁)⟩).some⟩
    obtain ⟨e'⟩ := nonempty_stackComplex_id_left hc _ (boundedAbove_diagramComplex R sh _)
      (boundedAbove_oneSummand (c := sh) (r + -1)
      (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n J hj')) (t + σ)))
    simp only [Nat.cast_one, mul_one, sub_eq_add_neg]
    exact ⟨(E.trans e).trans (HomotopyEquiv.ofIso e'.symm)⟩
  | @kink i hi =>
    intro W hW
    obtain ⟨I, W₁, rfl, hI, hW₁⟩ := List.map_eq_cons_iff.1 hW
    obtain rfl : W₁ = [] := List.map_eq_nil_iff.1 hW₁
    refine ⟨[], rfl, fun _ _ r t => ?_⟩
    obtain ⟨e⟩ := nonempty_homotopyEquiv_shift hc (K.bdd I) (M.kink i hi I hI) r t
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_oneSummand r _)
        (K.boundedAbove_word hc [I])
      (boundedAbove_oneSummand r _) (K.bdd I) ⟨(HomotopyEquiv.refl (capComplex R sh i hi r t))⟩
          ⟨(HomotopyEquiv.ofIso (K.nonempty_word_singleton hc I).some)⟩
    obtain ⟨e'⟩ := nonempty_stackComplex_id_left hc _ (boundedAbove_diagramComplex R sh _)
      (boundedAbove_oneSummand (c := sh) (r + -1)
      (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) (t + σ * 2)))
    simp only [Nat.cast_one, Nat.cast_ofNat, sub_eq_add_neg]
    exact ⟨(E.trans e).trans (HomotopyEquiv.ofIso e'.symm)⟩
  | @append i j l u u' v v' d s d' s' h₁ h₂ ih₁ ih₂ =>
    intro W hW
    obtain ⟨U, V, rfl, hU, hV⟩ := List.map_eq_append_iff.1 hW
    obtain ⟨U', hU', f₁⟩ := ih₁ U hU
    obtain ⟨V', hV', f₂⟩ := ih₂ V hV
    refine ⟨U' ++ V', by rw [List.map_append, hU', hV'], fun hi hl r t => ?_⟩
    have hj : j + 1 < n := h₁.range.2.1
    obtain ⟨e₁⟩ := f₁ hi hj r t
    obtain ⟨e₂⟩ := f₂ hj hl (r - d) (t + σ * s)
    simp only [show r - ((d + d' : ℕ) : ℤ) = r - d - d' by push_cast; ring,
      show t + σ * ((s + s' : ℕ) : ℤ) = t + σ * s + σ * s' by push_cast; ring]
    obtain ⟨wa⟩ := K.nonempty_word_append hc U V
    obtain ⟨wb⟩ := K'.nonempty_word_append hc U' V'
    let A := capComplex R sh i hi r t
    let B := capComplex R sh j hj (r - d) (t + σ * s)
    let C := capComplex R sh l hl (r - d - d') (t + σ * s + σ * s')
    have hA : boundedAbove A := boundedAbove_oneSummand _ _
    have hB : boundedAbove B := boundedAbove_oneSummand _ _
    have hC : boundedAbove C := boundedAbove_oneSummand _ _
    have hU₀ := K.boundedAbove_word hc U
    have hV₀ := K.boundedAbove_word hc V
    have hU₁ := K'.boundedAbove_word hc U'
    have hV₁ := K'.boundedAbove_word hc V'
    obtain ⟨E₀⟩ := nonempty_homotopyEquiv_stackComplex hc hA (K.boundedAbove_word hc (U ++ V))
      hA (boundedAbove_stackComplex hc hU₀ hV₀) ⟨(HomotopyEquiv.refl A)⟩ ⟨wa⟩
    obtain ⟨α₁⟩ := nonempty_stackComplex_assoc (hc := hc) hA hU₀ hV₀
    obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_stackComplex hc hA hU₀) hV₀
      (boundedAbove_stackComplex hc hU₁ hB) hV₀ ⟨e₁⟩ ⟨HomotopyEquiv.refl _⟩
    obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := hc) hU₁ hB hV₀
    obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex hc hU₁ (boundedAbove_stackComplex hc hB hV₀)
      hU₁ (boundedAbove_stackComplex hc hV₁ hC) ⟨HomotopyEquiv.refl _⟩ ⟨e₂⟩
    obtain ⟨α₃⟩ := nonempty_stackComplex_assoc (hc := hc) hU₁ hV₁ hC
    obtain ⟨E₃⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_stackComplex hc hU₁ hV₁) hC
      (K'.boundedAbove_word hc (U' ++ V')) hC ⟨wb.symm⟩ ⟨(HomotopyEquiv.refl C)⟩
    exact ⟨((((((E₀.trans (HomotopyEquiv.ofIso α₁.symm)).trans E₁).trans
      (HomotopyEquiv.ofIso α₂)).trans E₂).trans (HomotopyEquiv.ofIso α₃.symm)).trans E₃)⟩
  | @far i j w₀ w w' d s he _ ih =>
    intro W hW
    obtain ⟨W₁, hW₁, ⟨e⟩⟩ := M.farEquiv hc he W hW
    obtain ⟨W', hW', f⟩ := ih W₁ hW₁
    refine ⟨W', hW', fun hi hj r t => ?_⟩
    obtain ⟨g⟩ := f hi hj r t
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_oneSummand r _)
        (K.boundedAbove_word hc W)
      (boundedAbove_oneSummand r _) (K.boundedAbove_word hc W₁)
          ⟨(HomotopyEquiv.refl (capComplex R sh i hi r t))⟩ ⟨e⟩
    exact ⟨E.trans g⟩

include M in
/-- **A cap on a power of the full twist lies deep.** -/
theorem hasModel_cap_fullTwist (hσ : σ * σ = 1) (k : ℕ) (W : List (Fin (n - 1)))
    (hW : W.map Fin.val = TwistSlide.wordPow (TwistSlide.fullTwistWord n) k) (i : ℕ)
    (hi : i + 1 < n) :
    HasModel (Within σ ((k * (2 * n - 2) : ℕ) : ℤ) ((k * (2 * n) : ℕ) - ((n - 2 : ℕ) : ℤ)))
      (stackComplex hc (diagramComplex R sh (Smoothing.ofDiagram (capDiagram n i hi)))
        (K.word hc W) (boundedAbove_diagramComplex R sh _) (K.boundedAbove_word hc W)) := by
  obtain ⟨W', -, f⟩ := M.slide hc (TwistSlide.slide_fullTwist_pow hi k) W hW
  obtain ⟨e⟩ := f hi hi 0 0
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_diagramComplex R sh _)
      (K.boundedAbove_word hc W)
      (boundedAbove_oneSummand 0 _) (K.boundedAbove_word hc W)
          ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand (Smoothing.ofDiagram (capDiagram n i hi)))⟩
          ⟨HomotopyEquiv.refl _⟩
  obtain ⟨N, ⟨eN⟩, hf, hb⟩ := K'.hasModel_word hc W'
  have hN := boundedAbove_of_finite_support hf
  obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex hc (K'.boundedAbove_word hc W')
      (boundedAbove_oneSummand _ _)
      hN (boundedAbove_oneSummand _ _) ⟨eN⟩
          ⟨(HomotopyEquiv.refl (capComplex R sh i hi (0 - ((k * (2 * n - 2) : ℕ) : ℤ))
      (0 + σ * ((k * (2 * n) : ℕ) : ℤ))))⟩
  have hcap : Within σ ((k * (2 * n - 2) : ℕ) : ℤ) ((k * (2 * n) : ℕ) : ℤ)
      (0 - ((k * (2 * n - 2) : ℕ) : ℤ)) (ShiftedDotted.of R
        (Smoothing.ofDiagram (capDiagram n i hi)) (0 + σ * ((k * (2 * n) : ℕ) : ℤ))) := by
    refine ⟨by omega, le_of_eq ?_⟩
    rw [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram,
      zero_add, Nat.cast_zero, sub_zero, ← mul_assoc σ σ, hσ, one_mul]
  exact ((HasModel.self (finite_support_stackComplex hc hN (boundedAbove_oneSummand _ _) hf
    (finite_support_oneSummand _ _)) fun r z => (within_stackComplex hc hN
      (boundedAbove_oneSummand _ _) hb (within_oneSummand hcap) r z).mono (by omega)
      (by omega)).of_homotopyEquiv ((E.trans e).trans E').symm)

end CapMoves

end CrossingFamily

end BarNatan

end
