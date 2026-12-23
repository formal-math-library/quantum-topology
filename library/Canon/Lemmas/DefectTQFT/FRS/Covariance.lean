/-
Correlators are covariant under isomorphisms of world sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Representative
import Canon.Lemmas.DefectTQFT.FRS.Transport.Cobordism
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.MarkRays

/-!
# Covariance of correlators

An operator of the lift of an isomorphism of world sheets carries a correlator to a correlator:
the connecting manifold with its graph, followed by the mapping cylinder, is that of the image.
So, where correlators are unique, it carries the correlator to the correlator; and such operators
compose without anomaly, as lifts keep the Lagrangian subspaces.

## Main results

* `DefectTQFT.FRS.isCorrelator_of_isCylinderOperator`: correlators go to correlators.
* `DefectTQFT.FRS.apply_correlator_eq`: with uniqueness, the correlator to the correlator.
* `DefectTQFT.FRS.isCylinderOperator_comp`: operators of lifts compose.
* `DefectTQFT.FRS.exists_isCylinderOperator`: every mapping class has a representative with an
  operator.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y W : WorldSheet k A}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {ν : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map ν unit) {f : WorldSheet.Iso X Y} {D : Double X} {D' : Double Y}
  {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
  (hg : D.IsLift D' f g) {φ : obj D.surface ⟶ obj D'.surface}

include hZ hg

/-- **An operator of a lift carries correlators to correlators.** -/
theorem isCorrelator_of_isCylinderOperator (hφ : IsCylinderOperator map g φ) {x : obj D.surface}
    (hx : IsCorrelatorVector map unit D x) : IsCorrelatorVector map unit D' (φ x) := by
  obtain ⟨B, hA, rfl⟩ := hφ
  obtain ⟨M, hM, rfl⟩ := hx
  have hr := MappingCylinder.sameRays_of_isMappingCylinder hA
  refine ⟨_, isFRSCobordism_readRays hg hr hM, ?_⟩
  have h := MappingCylinder.map_readRays_relabelOut hg.preserves (Double.comap_lagrangian hg) hr hZ
    M hA
  exact congrArg (fun F => (unit.hom ≫ F).hom (1 : k)) h

/-- Where the correlator of the image is unique, **an operator of a lift carries the correlator to
the correlator**. -/
theorem apply_correlator_eq (huniq : ∃! y, IsCorrelatorVector map unit D' y)
    (hφ : IsCylinderOperator map g φ) {x : obj D.surface} {y : obj D'.surface}
    (hx : IsCorrelatorVector map unit D x) (hy : IsCorrelatorVector map unit D' y) : φ x = y :=
  huniq.unique (isCorrelator_of_isCylinderOperator hZ hg hφ hx) hy

omit hg in
/-- **Operators of lifts compose without anomaly.** -/
theorem isCylinderOperator_comp {D'' : Double W} {f' : WorldSheet.Iso Y W}
    {g' : D'.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D''.surface.surface.carrier}
    (hg' : D'.IsLift D'' f' g') {φ' : obj D'.surface ⟶ obj D''.surface}
    (hφ : IsCylinderOperator map g φ) (hφ' : IsCylinderOperator map g' φ') :
    IsCylinderOperator map (g.trans g') (φ ≫ φ') := by
  obtain ⟨B, hB, -⟩ := id hφ'
  exact MappingCylinder.comp_of_sameRays hg'.preserves (Double.comap_lagrangian hg')
    (MappingCylinder.sameRays_of_isMappingCylinder hB) hZ hφ hφ'

omit hZ hg in
/-- **Every mapping class has a representative whose lift has an operator.** -/
theorem exists_isCylinderOperator (D : Double X) (D' : Double Y) (f : WorldSheet.Iso X Y) :
    ∃ (F : ℝ → WorldSheet.Iso X Y)
      (g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier)
      (φ : obj D.surface ⟶ obj D'.surface),
      F 0 = f ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2) ∧
      D.IsLift D' (F 1) g ∧ IsCylinderOperator map g φ := by
  obtain ⟨F, g, hF0, hFs, hg, hr⟩ := Double.exists_representative D D' f
  obtain ⟨B, hB⟩ :=
    MappingCylinder.exists_cylinder_of_sameRays hg.preserves (Double.comap_lagrangian hg) hr
  exact ⟨F, g, map B, hF0, hFs, hg, B, hB, rfl⟩

end DefectTQFT.FRS

end
