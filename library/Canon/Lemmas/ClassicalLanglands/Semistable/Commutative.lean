import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.ClassicalLanglands.Semistable.AdjointTrivial
import Canon.Lemmas.ClassicalLanglands.Semistable.SubsheafStructure

/-!
# Bundles under a commutative group of dimension at most one

The adjoint representation of a commutative group is trivial, so for a group of dimension
at most one every adjoint bundle is the structure sheaf or zero; as this has no locally free
subsheaf of positive degree on a curve, every bundle and every family of bundles on a curve is
semistable if the group is reductive.

## Main results

* `AlgebraicGeometry.SchemeTorsor.hasSemistableAdjoint_of_isCocomm`.
* `ClassicalLanglands.Bun.hasSemistableAdjoint_of_isCocomm`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]

namespace AlgebraicGeometry.SchemeTorsor

/-- Every bundle of a commutative reductive group of dimension at most one on a curve is
semistable. -/
theorem hasSemistableAdjoint_of_isCocomm [CharZero k] (hG : HopfAlgebra.IsReductive k H)
    {Y : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K]
    [IsAlgClosed K] (f : Y.left ⟶ Spec (CommRingCat.of K)) [IsSmoothProjectiveCurve f]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
    {n : ℕ} (hn : n ≤ 1) (b : Module.Basis (Fin n) k (HopfAlgebra.PointDerivation k H)) :
    P.HasSemistableAdjoint f := by
  refine ⟨hG, fun F i r _ hF d hd ↦ ?_⟩
  have : AlgebraicGeometry.IsIntegral Y.left := hd.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have hF0 : 𝟙 F = 0 := by
      rw [← cancel_mono i, Category.id_comp, Limits.zero_comp, ← Category.comp_id i,
        P.id_adjointBundle_eq_zero b, Limits.comp_zero]
    have : Mono (0 : F ⟶ Scheme.Modules.structureModule Y.left) := ⟨fun g h _ ↦ by
      rw [← Category.comp_id g, ← Category.comp_id h, hF0, Limits.comp_zero, Limits.comp_zero]⟩
    exact CurveBridge.hasLineDegree_det_nonpos_of_mono (0 : F ⟶ _) f hF hd
  · obtain ⟨e⟩ := P.nonempty_adjointBundle_iso b
    exact CurveBridge.hasLineDegree_det_nonpos_of_mono (i ≫ e.hom) f hF hd

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.Bun

/-- Every family of bundles of a commutative reductive group of dimension at most one on a
curve is semistable. -/
theorem hasSemistableAdjoint_of_isCocomm [CharZero k] (hG : HopfAlgebra.IsReductive k H)
    {C : Over (Spec (CommRingCat.of k))}
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    {n : ℕ} (hn : n ≤ 1) (b : Module.Basis (Fin n) k (HopfAlgebra.PointDerivation k H)) :
    a.HasSemistableAdjoint :=
  fun _ _ _ _ s _ ↦ (a.torsor.pullback (C ◁ s)).hasSemistableAdjoint_of_isCocomm hG _ hn b

end ClassicalLanglands.Bun
