/-
The composite of two morphisms of marked surfaces, in the first homology.
-/
import Canon.Lemmas.Bordism.HomologyLagrangian
import Canon.Lemmas.Bordism.MarkedWallIndex
import Canon.Lemmas.Bordism.UnionHomology

/-!
# The composite of morphisms of marked surfaces, in homology

The Lagrangian subgroup of a marked surface is kept in the first integral cohomology, and so is the
correction term in the composition of morphisms.  Here the correction term is computed where
Andersen and Ueno have it: in the first homology, with the intersection pairing and with the maps
which the diffeomorphisms induce there.

## Main definitions

* `BordismB.MarkedSurface.homologyLagrangian S`: the Lagrangian subgroup of the first integral
  homology of a marked surface.

## Main results

* `BordismB.ClosedOrientedManifold.IsPoincareDual.map_diffeomorph`: orientation preserving
  diffeomorphisms respect Poincaré duality.
* `BordismB.MarkedSurface.Morphism.comp_mk_eq_homology`: the composite of two morphisms.
-/

open AlgebraicTopology CategoryTheory SingularHomology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

/-- **Poincaré duality is natural under orientation preserving diffeomorphisms**: the image of the
dual of the pull-back of a class `b` is the dual of `b`. -/
theorem ClosedOrientedManifold.IsPoincareDual.map_diffeomorph {q p : ℕ}
    {M N : ClosedOrientedManifold (q + p)}
    (f : M.carrier ≃ₘ^∞⟮𝓡 (q + p), 𝓡 (q + p)⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) {b : singularCohomologyB ℤ N.carrier ℤ p}
    {x : (singularHomologyB ℤ q).obj (TopCat.of M.carrier)}
    (hx : M.IsPoincareDual (singularCohomologyB.map ℤ ℤ p ⟨f, f.continuous⟩ b) x) :
    N.IsPoincareDual b
      (((singularHomologyB ℤ q).map (TopCat.ofHom ⟨f, f.continuous⟩)).hom x) := by
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨μ⟩ := FundamentalCycle.nonempty M
  exact (isPoincareDual_mk_iff β (μ.isFundamentalCycle.push_diffeomorph f hf)).2
    (hx.map_eq_cycleClass μ.isFundamentalCycle)

namespace MarkedSurface

/-- The **Lagrangian subgroup of the first integral homology** of a marked surface: the Poincaré
duals of the classes of its Lagrangian subgroup of the first cohomology. -/
def homologyLagrangian (S : MarkedSurface) : Submodule ℤ (integralH1 S.surface.carrier) :=
  S.lagrangian.map (S.surface.poincareDualMap (q := 1) (p := 1))

namespace Morphism

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The Poincaré duals of the subgroup onto which a diffeomorphism carries a subgroup `L` of the
first cohomology are the images of the Poincaré duals of `L`. -/
theorem map_poincareDualMap_push (f : MarkedDiffeo S₁ S₂)
    (L : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)) :
    (push (Quot.mk _ f) L).map (S₂.surface.poincareDualMap (q := 1) (p := 1)) =
      (L.map (S₁.surface.poincareDualMap (q := 1) (p := 1))).map
        (integralH1.map ⟨f.1, f.1.continuous⟩) := by
  have key : ∀ b, integralH1.map ⟨f.1, f.1.continuous⟩
      (S₁.surface.poincareDualMap (q := 1) (p := 1) (f.pullEquiv b)) =
        S₂.surface.poincareDualMap (q := 1) (p := 1) b := fun b =>
    (ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.1
      (ClosedOrientedManifold.IsPoincareDual.map_diffeomorph (q := 1) (p := 1) f.1 f.2.1
        (ClosedOrientedManifold.isPoincareDual_poincareDualMap _))).symm
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨_, hb, rfl⟩, key b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, rfl⟩ := f.pullEquiv.surjective a
    exact ⟨b, ha, (key b).symm⟩

/-- **The composite of two morphisms of marked surfaces, in homology.**  Let `Λᵢ` be the Lagrangian
subgroup of the first homology of the marked surface `Sᵢ`.  The composite of the morphisms `(f, s₁)`
and `(g, s₂)` is the class of `g ∘ f` with the integer `s₂ + s₁ - σ((g ∘ f)_* Λ₁, g_* Λ₂, Λ₃)`,
where `σ` is Wall's triple index of the real spans for the intersection pairing of `S₃`. -/
theorem comp_mk_eq_homology (f : MarkedDiffeo S₁ S₂) (g : MarkedDiffeo S₂ S₃) (s₁ s₂ : ℤ)
    {φ : LinearMap.BilinForm ℤ (integralH1 S₃.surface.carrier)}
    (hφ : S₃.surface.IsIntersectionPairing φ) :
    ∃ h₁ h₂ h₃, Morphism.comp ⟨Quot.mk _ g, s₂⟩ ⟨Quot.mk _ f, s₁⟩ = ⟨Quot.mk _ (f.trans g),
      s₂ + s₁ - @LinearMap.BilinForm.wallTripleIndex _ _ _ (φ.baseChange ℝ)
        ((S₁.homologyLagrangian.map
          (integralH1.map ⟨(f.trans g).1, (f.trans g).1.continuous⟩)).baseChange ℝ)
        ((S₂.homologyLagrangian.map (integralH1.map ⟨g.1, g.1.continuous⟩)).baseChange ℝ)
        (S₃.homologyLagrangian.baseChange ℝ) h₁ h₂ h₃⟩ := by
  let D := LinearEquiv.ofBijective _
    (ClosedOrientedManifold.bijective_poincareDualMap_one S₃.surface)
  have hform : ∀ a b, φ.baseChange ℝ (D.baseChange ℤ ℝ _ _ a) (D.baseChange ℤ ℝ _ _ b) =
      S₃.realForm a b := fun a b => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul r x =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul s y =>
        change φ.baseChange ℝ (r ⊗ₜ[ℤ] D x) (s ⊗ₜ[ℤ] D y) =
          S₃.cupForm.baseChange ℝ (r ⊗ₜ[ℤ] x) (s ⊗ₜ[ℤ] y)
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
        exact congrArg (· • (r * s)) (hφ.apply_of_isPoincareDual S₃.isCupPairing_cupForm
          (ClosedOrientedManifold.isPoincareDual_poincareDualMap x)
          (ClosedOrientedManifold.isPoincareDual_poincareDualMap y))
      | add c d hc hd => rw [map_add, map_add, hc, hd, map_add]
    | add c d hc hd => rw [map_add, map_add, LinearMap.add_apply, hc, hd, map_add,
        LinearMap.add_apply]
  have hspan : ∀ {L : Submodule ℤ (singularCohomologyB ℤ S₃.surface.carrier ℤ 1)}
      {Λ : Submodule ℤ (integralH1 S₃.surface.carrier)},
      L.map (S₃.surface.poincareDualMap (q := 1) (p := 1)) = Λ →
        (L.baseChange ℝ).map (D.baseChange ℤ ℝ _ _ : _ →ₗ[ℝ] _) = Λ.baseChange ℝ := by
    rintro L _ rfl
    rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hzero : ∀ {L : Submodule ℤ (singularCohomologyB ℤ S₃.surface.carrier ℤ 1)}
      {Λ : Submodule ℤ (integralH1 S₃.surface.carrier)},
      L.map (S₃.surface.poincareDualMap (q := 1) (p := 1)) = Λ →
        (∀ a ∈ L, ∀ b ∈ L, S₃.cupForm a b = 0) →
          ∀ x ∈ Λ.baseChange ℝ, ∀ y ∈ Λ.baseChange ℝ, φ.baseChange ℝ x y = 0 := by
    intro L Λ h hL x hx y hy
    rw [← hspan h] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact (hform a b).trans (S₃.realForm_apply_eq_zero hL a ha b hb)
  have e₁ := map_poincareDualMap_push (f.trans g) S₁.lagrangian
  have e₂ := map_poincareDualMap_push g S₂.lagrangian
  refine ⟨hzero e₁ (S₃.cupForm_push_apply_eq_zero _), hzero e₂ (S₃.cupForm_push_apply_eq_zero _),
    hzero rfl S₃.cupForm_apply_eq_zero, Morphism.ext rfl (congrArg (s₂ + s₁ - ·) ?_)⟩
  exact LinearMap.BilinForm.wallTripleIndex_eq_of_map_eq (D.baseChange ℤ ℝ _ _) hform
    (hspan e₁) (hspan e₂) (hspan rfl) _ _ _ _ _ _

end Morphism

end MarkedSurface

end BordismB
