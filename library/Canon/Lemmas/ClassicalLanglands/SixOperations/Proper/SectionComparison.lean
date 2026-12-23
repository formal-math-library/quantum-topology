import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineTrace
import Canon.Lemmas.ClassicalLanglands.SixOperations.SectionCriterion

/-!
# Proper and ordinary direct image along a projection with many sections

Let `p : X ⟶ Y` be such that `p^!` is a nonzero shift of `p^*` and every point of `X` lies on a
section whose complement `U` has fully faithful inverse image from `Y`, as for a projective line
over `Y`. Then `p_! ≅ p_*`: the comparison at the points and the trace from one section compose
both ways to endomorphisms invertible at the points, hence to isomorphisms.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.isIso_of_push_point`
* `ClassicalLanglands.ProperComparison.Operations.nonempty_bang_iso_push_of_sections`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {X Y : SmoothVariety k}
  {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

/-- An endomorphism of a direct image invertible at the points is invertible. -/
theorem isIso_of_push_point {p : X ⟶ Y} (ε : O.push p ⟶ O.push p)
    (h : ∀ (x : point ⟶ X) N, IsIso (ε.app ((O.push x).obj N))) : IsIso ε :=
  (O.starAdj p).isIso_of_sections ε ⟨Iso.refl _⟩ (fun x : point ⟶ X => O.starAdj x) h
    fun φ hφ => by
      obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle φ
      exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (O.isZero_of_point C fun x =>
        Triangle.isZero₃_of_isIso₁ _ ((O.star x).map_distinguished _ hT) (hφ x))

variable (hpull : ∀ {Z : SmoothVariety k} (M : H Z),
    (∀ x : point ⟶ Z, IsZero ((O.pull x).obj M)) → IsZero M)

include hpull in
/-- An endomorphism of a proper direct image invertible at the points is invertible. -/
theorem isIso_bang_of_push_point {p : X ⟶ Y} (ε : O.bang p ⟶ O.bang p)
    (h : ∀ (x : point ⟶ X) N, IsIso (ε.app ((O.push x).obj N))) : IsIso ε := by
  have h₁ : ∀ x : point ⟶ X,
      IsIso (Functor.whiskerRight (conjugateEquiv (O.bangAdj p) (O.bangAdj p) ε) (O.pull x)) :=
    fun x => by
      rw [← conjugateEquiv_whiskerLeft _ _ (O.bangAdj x)]
      have : ∀ N, IsIso ((Functor.whiskerLeft (O.bang x) ε).app N) := fun N =>
        (NatTrans.isIso_app_iff_of_iso ε
          ((O.bangIsoPush_of_isClosedImmersion x).some.app N)).2 (h x N)
      have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (O.bang x) ε)
      infer_instance
  have : IsIso (conjugateEquiv (O.bangAdj p) (O.bangAdj p) ε) := by
    have : ∀ N, IsIso ((conjugateEquiv (O.bangAdj p) (O.bangAdj p) ε).app N) := fun N => by
      obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle
        ((conjugateEquiv (O.bangAdj p) (O.bangAdj p) ε).app N)
      exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hpull C fun x =>
        Triangle.isZero₃_of_isIso₁ _ ((O.pull x).map_distinguished _ hT)
          (have := h₁ x
           inferInstanceAs (IsIso ((Functor.whiskerRight
             (conjugateEquiv (O.bangAdj p) (O.bangAdj p) ε) (O.pull x)).app N))))
    exact NatIso.isIso_of_isIso_app _
  exact conjugateEquiv_of_iso (O.bangAdj p) (O.bangAdj p) ε

include hpull in
/-- **The comparison along a projection with many sections.** -/
theorem nonempty_bang_iso_push_of_sections (p : X ⟶ Y) {n : ℤ} (hn : n ≠ 0)
    (e : shiftFunctor (H Y) n ⋙ O.star p ≅ O.pull p)
    (hpt : ∀ m : ℤ, m ≠ 0 → ∀ g : O.unitObject ⟶ O.unitObject⟦m⟧, g = 0)
    (hsec : ∀ x : point ⟶ X, ∃ (s : Y ⟶ X) (U : X.obj.left.Opens),
      IsSectionComplement p s U ∧ (O.star (openInclusion X U ≫ p)).Full ∧
        (O.star (openInclusion X U ≫ p)).Faithful ∧ (x ≫ p) ≫ s = x) :
    Nonempty (O.bang p ≅ O.push p) := by
  rcases isEmpty_or_nonempty (point ⟶ X) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨NatIso.ofComponents
      (fun M => ((O.bang p).map_isZero (O.isZero_of_isEmpty_point hX M)).iso
        ((O.push p).map_isZero (O.isZero_of_isEmpty_point hX M)))
      fun f => ((O.bang p).map_isZero (O.isZero_of_isEmpty_point hX _)).eq_of_src _ _⟩
  obtain ⟨s, U, h, _, _, -⟩ := hsec x₀
  obtain ⟨θ, hθ⟩ := O.exists_comparison p
  let τ := O.traceComparison hpull e h
  have hτ : ∀ (x : point ⟶ X) N, IsIso (τ.app ((O.push x).obj N)) := fun x N =>
    O.isIso_traceComparison_app_push_point hpull e h hn hpt x (hsec x) N
  have : IsIso (θ ≫ τ) := O.isIso_bang_of_push_point hpull _ fun x N => by
    have := hθ x N; have := hτ x N
    rw [NatTrans.comp_app]; infer_instance
  have : IsIso (τ ≫ θ) := O.isIso_of_push_point _ fun x N => by
    have := hθ x N; have := hτ x N
    rw [NatTrans.comp_app]; infer_instance
  have : Mono θ := mono_of_mono θ τ
  have : IsSplitEpi θ := IsSplitEpi.mk' ⟨inv (τ ≫ θ) ≫ τ, by simp⟩
  have : IsIso θ := isIso_of_mono_of_isSplitEpi θ
  exact ⟨asIso θ⟩

end ClassicalLanglands.ProperComparison.Operations
