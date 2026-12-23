/-
Wall's triple index of a marked surface is carried along isotopy classes of diffeomorphisms of
marked surfaces.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle

/-!
# Wall's triple index along a class of diffeomorphisms of marked surfaces

A diffeomorphism of marked surfaces preserves the orientations, so the pull-back along it
carries the cup product pairing of its target to that of its source.  Hence Wall's triple index
of three subgroups of the first cohomology of a marked surface does not change when the three
subgroups are carried along an isotopy class `c` of diffeomorphisms of marked surfaces:

`σ(c_* A, c_* B, c_* C) = σ(A, B, C)`.

With the cocycle identity of the triple index this is what the associativity of the composition
of morphisms of marked surfaces rests on.

## Main results

* `Submodule.map_baseChange_comap_of_surjective`: the real extension of a surjective
  homomorphism maps the real span of the preimage of a subgroup onto the real span of the
  subgroup.
* `BordismB.MarkedSurface.realForm_baseChange_map`: the real extension of the pull-back along a
  diffeomorphism of marked surfaces preserves the real intersection forms.
* `BordismB.MarkedSurface.cupForm_apply_eq_zero_of_mem_push`: the cup product pairing vanishes
  on `c_* A` when it vanishes on `A`.
* `BordismB.MarkedSurface.mem_push_of_forall_cupForm_apply_eq_zero`: `c_* A` contains its
  orthogonal when `A` does.
* `BordismB.MarkedSurface.wallIndex_push`: the triple index of `c_* A`, `c_* B`, `c_* C` is
  that of `A`, `B`, `C`.
-/

open scoped TensorProduct
open AlgebraicTopology

namespace Submodule

/-- The real extension of a surjective homomorphism `g` of abelian groups maps the real span of
the preimage of a subgroup `A` onto the real span of `A`. -/
theorem map_baseChange_comap_of_surjective {M M' : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup M'] [Module ℤ M'] (g : M' →ₗ[ℤ] M) (hg : Function.Surjective g)
    (A : Submodule ℤ M) :
    ((A.comap g).baseChange ℝ).map (g.baseChange ℝ) = A.baseChange ℝ := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨m', hm', rfl⟩, rfl⟩
    exact ⟨g m', hm', rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨m', rfl⟩ := hg m
    exact ⟨_, ⟨m', hm, rfl⟩, rfl⟩

end Submodule

noncomputable section

namespace BordismB.MarkedSurface

variable {S₁ S₂ : MarkedSurface}

/-- The pull-back along a diffeomorphism of marked surfaces, as an isomorphism of the first
integral cohomology groups: its inverse is the pull-back along the inverse diffeomorphism. -/
def Morphism.MarkedDiffeo.pullEquiv (f : Morphism.MarkedDiffeo S₁ S₂) :
    singularCohomologyB ℤ S₂.surface.carrier ℤ 1 ≃ₗ[ℤ]
      singularCohomologyB ℤ S₁.surface.carrier ℤ 1 :=
  LinearEquiv.ofLinearMap
    (singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)))
    (singularCohomologyB.map ℤ ℤ 1
      (⟨f.1.symm, f.1.symm.continuous⟩ : C(S₂.surface.carrier, S₁.surface.carrier)))
    (by
      rw [← singularCohomologyB.map_comp]
      have h : (⟨f.1.symm, f.1.symm.continuous⟩ : C(S₂.surface.carrier, S₁.surface.carrier)).comp
          (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) =
          ContinuousMap.id S₁.surface.carrier :=
        ContinuousMap.ext fun x => f.1.symm_apply_apply x
      rw [h, singularCohomologyB.map_id])
    (by
      rw [← singularCohomologyB.map_comp]
      have h : (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)).comp
          (⟨f.1.symm, f.1.symm.continuous⟩ : C(S₂.surface.carrier, S₁.surface.carrier)) =
          ContinuousMap.id S₂.surface.carrier :=
        ContinuousMap.ext fun x => f.1.apply_symm_apply x
      rw [h, singularCohomologyB.map_id])

/-- The isomorphism of a diffeomorphism of marked surfaces is the pull-back along it. -/
theorem Morphism.MarkedDiffeo.pullEquiv_apply (f : Morphism.MarkedDiffeo S₁ S₂)
    (a : singularCohomologyB ℤ S₂.surface.carrier ℤ 1) :
    f.pullEquiv a = singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) a :=
  rfl

/-- **The pull-back along a diffeomorphism of marked surfaces preserves the real intersection
forms**: the real intersection form of the source, on the real extensions of the pull-backs of
two vectors, is the real intersection form of the target on these vectors. -/
theorem realForm_baseChange_map (f : Morphism.MarkedDiffeo S₁ S₂)
    (a b : ℝ ⊗[ℤ] singularCohomologyB ℤ S₂.surface.carrier ℤ 1) :
    S₁.realForm (f.pullEquiv.baseChange ℤ ℝ _ _ a) (f.pullEquiv.baseChange ℤ ℝ _ _ b) =
      S₂.realForm a b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul s y =>
      change S₁.cupForm.baseChange ℝ (r ⊗ₜ[ℤ] f.pullEquiv x) (s ⊗ₜ[ℤ] f.pullEquiv y) =
        S₂.cupForm.baseChange ℝ (r ⊗ₜ[ℤ] x) (s ⊗ₜ[ℤ] y)
      rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        f.pullEquiv_apply, f.pullEquiv_apply,
        ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1)
          S₁.isCupPairing_cupForm S₂.isCupPairing_cupForm f.1 f.2.1 x y]
    | add c d hc hd => rw [map_add, map_add, hc, hd, map_add]
  | add c d hc hd => rw [map_add, map_add, LinearMap.add_apply, hc, hd, map_add,
      LinearMap.add_apply]

/-- The cup product pairing of a marked surface vanishes on the subgroup onto which an isotopy
class carries a subgroup on which the cup product pairing vanishes. -/
theorem cupForm_apply_eq_zero_of_mem_push
    (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)))
    {A : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S₁.cupForm a b = 0) :
    ∀ a ∈ Morphism.push c A, ∀ b ∈ Morphism.push c A, S₂.cupForm a b = 0 := by
  induction c using Quot.ind with
  | mk f =>
    intro a ha b hb
    rw [← ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1)
      S₁.isCupPairing_cupForm S₂.isCupPairing_cupForm f.1 f.2.1 a b]
    exact hA _ ha _ hb

/-- A subgroup which contains its orthogonal for the cup product pairing is carried by an
isotopy class to a subgroup which contains its orthogonal: if every class `x` of `Σ₁` with
`⟨x ∪ y, [Σ₁]⟩ = 0` for all `y` in `A` lies in `A`, then every class `x` of `Σ₂` with
`⟨x ∪ y, [Σ₂]⟩ = 0` for all `y` in `c_* A` lies in `c_* A`. -/
theorem mem_push_of_forall_cupForm_apply_eq_zero
    (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)))
    {A : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)}
    (hA : ∀ x, (∀ y ∈ A, S₁.cupForm x y = 0) → x ∈ A) :
    ∀ x, (∀ y ∈ Morphism.push c A, S₂.cupForm x y = 0) → x ∈ Morphism.push c A := by
  induction c using Quot.ind with
  | mk f =>
    intro x hx
    refine hA _ fun y' hy' => ?_
    obtain ⟨y, rfl⟩ := f.pullEquiv.surjective y'
    rw [f.pullEquiv_apply, ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1)
      S₁.isCupPairing_cupForm S₂.isCupPairing_cupForm f.1 f.2.1 x y]
    exact hx y hy'

/-- **Wall's triple index is carried along isotopy classes**: for an isotopy class `c` of
diffeomorphisms of marked surfaces from `Σ₁` to `Σ₂` and three subgroups `A`, `B`, `C` of the
first cohomology of `Σ₁` on which the cup product pairing vanishes,
`σ(c_* A, c_* B, c_* C) = σ(A, B, C)`. -/
theorem wallIndex_push (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)))
    {A B C : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S₁.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S₁.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S₁.cupForm a b = 0)
    (hA' : ∀ a ∈ Morphism.push c A, ∀ b ∈ Morphism.push c A, S₂.cupForm a b = 0)
    (hB' : ∀ a ∈ Morphism.push c B, ∀ b ∈ Morphism.push c B, S₂.cupForm a b = 0)
    (hC' : ∀ a ∈ Morphism.push c C, ∀ b ∈ Morphism.push c C, S₂.cupForm a b = 0) :
    S₂.wallIndex (Morphism.push c A) (Morphism.push c B) (Morphism.push c C) hA' hB' hC' =
      S₁.wallIndex A B C hA hB hC := by
  induction c using Quot.ind with
  | mk f =>
    have e : ∀ D : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1),
        ((Morphism.push (Quot.mk _ f) D).baseChange ℝ).map
          ((f.pullEquiv.baseChange ℤ ℝ _ _ : _ ≃ₗ[ℝ] _) : _ →ₗ[ℝ] _) = D.baseChange ℝ := fun D =>
      Submodule.map_baseChange_comap_of_surjective f.pullEquiv.toLinearMap
        f.pullEquiv.surjective D
    exact LinearMap.BilinForm.wallTripleIndex_eq_of_map_eq (f.pullEquiv.baseChange ℤ ℝ _ _)
      (realForm_baseChange_map f) (e A) (e B) (e C) _ _ _ _ _ _

end BordismB.MarkedSurface
