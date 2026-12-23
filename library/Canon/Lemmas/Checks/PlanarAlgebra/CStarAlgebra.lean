import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Adjoint
import Canon.Lemmas.PlanarAlgebra.TracePositive

/-!
# C*-planar algebras

A planar algebra over the real or complex numbers is a C*-planar algebra if it is finite-dimensional
and non-degenerate, if the adjoint of a tangle, which is the reflected tangle with adjoint labels,
presents the adjoint element, and if the left trace of `x* x` is never negative. The tangles of
`PlanarAlgebraB.Presentation.IsCStar` are lists of slices. Here they are drawn in the standard box.

## Main results

* `Checks.BoxTangle.isCStar_iff_isAdjoint`: C*-planar algebras by drawn tangles.

## See more

* V. F. R. Jones, *Planar algebras, I*, Definitions 1.28, 1.32 and 1.37.
-/

open PlanarAlgebra PlanarAlgebraB

namespace Checks.BoxTangle

universe u v w

variable {L : ℕ → Type u} {𝕜 : Type w} [RCLike 𝕜] {P : ℕ → Type v} [∀ k, InvolutiveStar (L k)]
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] in
/-- In a planar algebra the partition function of the closure around the left is a linear functional
of the element that a tangle presents. -/
theorem exists_leftTrace {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) :
    ∃ t : P k →ₗ[𝕜] 𝕜, ∀ y, t (Φ.toFun k y) = Φ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) := by
  let F (y : MonoidAlgebra 𝕜 (TangleB L false k k)) := Φ.partitionFunction (shade false k)
    (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y)
  have hF : ∀ y y', Φ.toFun k y = Φ.toFun k y' → F y = F y' := fun y y' =>
    Φ.partitionFunction_closureLeft_congr k
  choose g hg using Φ.surjective k
  refine ⟨⟨⟨fun x => F (g x), fun x y => ?_⟩, fun c x => ?_⟩, fun y => hF _ _ (hg _)⟩
  · refine (hF _ (g x + g y) (by rw [hg, map_add, hg, hg])).trans ?_
    change Φ.partitionFunction _ _ = _
    rw [MonoidAlgebra.mapDomain_add, hΦ.partitionFunction_add]
  · refine (hF _ (c • g x) (by rw [hg, map_smul, hg])).trans ?_
    change Φ.partitionFunction _ _ = _
    rw [MonoidAlgebra.mapDomain_smul, hΦ.partitionFunction_smul]
    rfl

/-- **C*-planar algebras** are the finite-dimensional and non-degenerate planar algebras such that

* the adjoint of a tangle presents the adjoint of the element that the tangle presents, where the
  adjoint of a tangle in the standard box is the reflected tangle with adjoint labels;
* the left trace, which is the partition function of the closure around the left, is not negative on
  the elements `x* x`. -/
theorem isCStar_iff_isAdjoint [∀ k, StarModule 𝕜 (P k)] (Φ : Presentation 𝕜 L P incl) :
    Φ.IsCStar ↔ Φ.IsPlanar ∧ (∀ k, Module.Finite 𝕜 (P k)) ∧ Φ.IsNondegenerate ∧
      (∀ (k : ℕ) (T T' : LabelledBoxTangle L k) (w w' : List (Slice L)) (hw : Valid false k w k)
        (hw' : Valid false k w' k), IsDrawnAs T w → IsDrawnAs T' w' → T.IsAdjoint T' →
          Φ.toFun k (.of 𝕜 _ (.ofWord w' hw')) = star (Φ.toFun k (.of 𝕜 _ (.ofWord w hw)))) ∧
      ∀ k, ∃ t : P k →ₗ[𝕜] 𝕜, (∀ T, t (Φ.toFun k (.of 𝕜 _ T)) =
        Φ.partitionFunction (shade false k) (.of 𝕜 _ (TangleB.closureLeft k T))) ∧
          ∀ x, ∃ r : ℝ, 0 ≤ r ∧ t (star x * x) = r := by
  refine and_congr_right fun hΦ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hsingle : ∀ {k : ℕ} (T : TangleB L false k k) (a : 𝕜),
      MonoidAlgebra.single T a = a • MonoidAlgebra.of 𝕜 _ T := fun T a => by simp
  have hstar : (∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y)) ↔
      ∀ (k : ℕ) (T T' : LabelledBoxTangle L k) (w w' : List (Slice L)) (hw : Valid false k w k)
        (hw' : Valid false k w' k), IsDrawnAs T w → IsDrawnAs T' w' → T.IsAdjoint T' →
          Φ.toFun k (.of 𝕜 _ (.ofWord w' hw')) = star (Φ.toFun k (.of 𝕜 _ (.ofWord w hw))) := by
    refine forall_congr' fun k => ⟨fun h T T' w w' hw hw' hT hT' hTT => ?_, fun h y => ?_⟩
    · obtain ⟨T₁, h1, h2⟩ := HasWord.adjoint ⟨T, .refl T, hT⟩ hw hTT
      rw [(ofWord_eq_iff_isotopic hw' hw.star hT' h2).2 h1, ← h, MonoidAlgebra.of_apply,
        MonoidAlgebra.of_apply, TangleB.starCombination_single, map_one]
      rfl
    · induction y using MonoidAlgebra.induction_linear with
      | zero => rw [TangleB.starCombination_zero, map_zero, star_zero]
      | add f g hf hg => rw [TangleB.starCombination_add, map_add, map_add, star_add, hf, hg]
      | single T a =>
        obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
        obtain ⟨T, T', hT, hT', hTT⟩ := exists_isAdjoint hw
        have h1 := h T T' w _ hw hw.star hT hT' hTT
        rw [TangleB.starCombination_single, hsingle, hsingle, map_smul, map_smul, star_smul]
        exact congrArg _ h1
  rw [← hstar]
  refine and_congr_right fun h => forall_congr' fun k => ?_
  obtain ⟨t, ht⟩ := exists_leftTrace hΦ k
  have hmul : ∀ y, t (star (Φ.toFun k y) * Φ.toFun k y) = Φ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) := by
    intro y
    rw [← h, ← map_mul, ht]
  constructor
  · refine fun h1 => ⟨t, fun T => ?_, fun x => ?_⟩
    · rw [ht, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
      rfl
    · obtain ⟨y, rfl⟩ := Φ.surjective k x
      rw [hmul]
      exact h1 y
  · rintro ⟨t', ht', h1⟩ y
    have h2 : t' = t := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := Φ.surjective k x
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | single T a =>
        rw [hsingle, map_smul, map_smul, map_smul, ht', ht, MonoidAlgebra.of_apply,
          MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [← hmul, ← h2]
    exact h1 _

end Checks.BoxTangle
