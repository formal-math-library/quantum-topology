/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Derived
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Glue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.UnionLaws
import Canon.Lemmas.HQFT.StateSum.Existence.UnionFilling
import Canon.Lemmas.HQFT.StateSum.Relative.CollarNatural
import Canon.Lemmas.HQFT.StateSum.Relative.CollarUnion

/-!
# The laws of transport and of disjoint unions

With collars that can be added to either end of a filling, numbered there in the order of the
mark, the laws of collars imply those of transport: fillings are carried along X-homeomorphisms
and homotopies, collars are natural, fillings glue, and cylinders are filled by collars.  The
values of fillings and of collars of disjoint unions are Kronecker products.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}

open Classical in
/-- The laws of collars imply those of transport. -/
theorem CollarLaws.transportLaws (L : CollarLaws.{u} φ R)
    (hadd₀ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F : Filling W a b), ∃ F' : Filling W a b,
        F'.value φ R = F.value φ R * a.collarValue φ R ∧ StrictMono F'.ι₀)
    (hadd₁ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F : Filling W a b), ∃ F' : Filling W a b,
        F'.value φ R = b.collarValue φ R * F.value φ R ∧ StrictMono F'.ι₁ ∧
          ∀ s ∈ F'.T.faces, (∀ v ∈ s, v ∈ Set.range F'.ι₁) → ∃ t ∈ b.T.faces, t.image F'.ι₁ = s) :
    TransportLaws.{u} φ R where
  toCollarLaws := L
  map := @fun _ _ F _ _ _ _ i j Z => ⟨Z.map F i j, Z.value_map_submatrix φ R F i j⟩
  collar_natural := @fun _ _ _ _ _ i => i.collarValue_submatrix
  homotopy := @fun _ _ _ _ hg e₀ e₁ he₀ he₁ _ _ _ _ i j Z =>
    exists_value_eq_of_homotopicRel φ R hg e₀ e₁ he₀ he₁ i j Z
  glue := @fun _ _ _ _ D _ _ _ Z₀ Z₁ =>
    exists_value_eq_glue hadd₀ hadd₁ (@fun _ _ _ _ _ i => i.collarValue_submatrix) D Z₀ Z₁
  cylinder := @fun _ _ D m =>
    exists_value_eq_of_cylinder
      (@fun _ _ F _ _ _ _ i j Z => ⟨Z.map F i j, Z.value_map_submatrix φ R F i j⟩) L.collar D m
  isotopic := @fun _ _ f g hfg m =>
    exists_value_eq_of_isotopic
      (@fun _ _ F _ _ _ _ i j Z => ⟨Z.map F i j, Z.value_map_submatrix φ R F i j⟩) L.collar
      (@fun _ _ _ i => i.collarValue_submatrix) f g hfg m

variable (φ R)

/-- The values of fillings and of collars of disjoint unions are Kronecker products. -/
theorem unionLaws : UnionLaws.{u} φ R where
  value_union := @fun _ _ _ D _ _ _ _ Z₁ Z₂ =>
    ⟨Z₁.union D Z₂, Z₁.value_union_eq_kronecker D Z₂ φ R⟩
  collarValue_union := @fun _ _ _ D a b => Mark.collarValue_union φ R D a b

end HQFT.StateSum

end
