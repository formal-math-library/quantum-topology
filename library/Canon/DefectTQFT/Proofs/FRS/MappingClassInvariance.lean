/-
Invariance of correlators under mapping classes, from their well-definedness.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.Isotopy
import Canon.DefectTQFT.Proofs.FRS.Covariance

/-!
# Invariance under mapping classes

Once every world sheet has a double with exactly one correlator, lifts of isomorphisms and their
operators carry correlators to correlators.

## Main results

* `DefectTQFT.FRS.correlator_covariance`: the covariance, given well-definedness.
-/

open CategoryTheory MonoidalCategory MonObj AlgebraicTopology DGGPR
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {A : C} [FrobeniusObj A]

/-- **Covariance of correlators**, given that they are well defined: the lift is unique and keeps
the Lagrangian subspaces, every mapping class has a representative with an operator, the
operators compose and each carries the correlator to the correlator. -/
theorem correlator_covariance (Z : RTTheory k θ D)
    (hW : ∀ Y : WorldSheet k A, ∀ Yd : Double Y, ∃! y, IsCorrelator Z Yd y)
    (X Y : WorldSheet k A) (Xd : Double X) (Yd : Double Y) (f : WorldSheet.Iso X Y) :
    (∃! g : Xd.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Yd.surface.surface.carrier,
      Xd.IsLift Yd f g) ∧
    (∀ g, Xd.IsLift Yd f g → Yd.surface.lagrangian.map
      (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = Xd.surface.lagrangian) ∧
    (∃ (f₁ : WorldSheet.Iso X Y) (g : _) (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface),
      f.IsIsotopic f₁ ∧ Xd.IsLift Yd f₁ g ∧ IsCylinderOperator Z.map g φ) ∧
    (∀ (W : WorldSheet k A) (Wd : Double W) (f' : WorldSheet.Iso Y W) g g'
        (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface) (φ' : Z.obj Yd.surface ⟶ Z.obj Wd.surface),
      Xd.IsLift Yd f g → Yd.IsLift Wd f' g' → IsCylinderOperator Z.map g φ →
        IsCylinderOperator Z.map g' φ' → IsCylinderOperator Z.map (g.trans g') (φ ≫ φ')) ∧
    ∀ g (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface), Xd.IsLift Yd f g →
      IsCylinderOperator Z.map g φ → ∀ x y, IsCorrelator Z Xd x →
        IsCorrelator Z Yd y → φ x = y := by
  obtain ⟨F, g₁, φ₁, h0, hF, hg₁, hφ₁⟩ := exists_isCylinderOperator Xd Yd f
  refine ⟨Double.existsUnique_isLift Xd Yd f, fun g hg => Double.map_lagrangian hg,
    ⟨F 1, g₁, φ₁, ⟨F, h0, rfl, hF⟩, hg₁, hφ₁⟩,
    fun W Wd f' g g' φ φ' hg hg' hφ hφ' => ?_, fun g φ hg hφ x y hx hy => ?_⟩
  · exact isCylinderOperator_comp Z.isGraphTQFT.1 hg' hφ hφ'
  · exact apply_correlator_eq Z.isGraphTQFT.1 hg (hW Y Yd) hφ hx hy

end DefectTQFT.FRS

end
