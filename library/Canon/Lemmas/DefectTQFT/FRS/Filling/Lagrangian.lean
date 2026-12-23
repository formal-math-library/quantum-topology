/-
The weight of a filling glued on a double.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# The Lagrangian subspace carried through a connecting manifold

The classes of the double that extend to a connecting manifold are its Lagrangian subspace, so
gluing a filling on a connecting manifold to a cobordism adds the weights.

## Main results

* `DefectTQFT.FRS.Double.IsConnectingManifold.pushLagrangian_eq`.
* `DefectTQFT.FRS.Double.IsConnectingManifold.weight_eq_of_isGluing`.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB Set DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {D : Double X}

omit [RightRigidCategory C] in
/-- The empty surface carries its subspace to the Lagrangian subspace of the double. -/
theorem Double.IsConnectingManifold.pushLagrangian_eq
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) :
    W.pushLagrangian (DecoratedSurface.empty (C := C)).lagrangian = D.surface.lagrangian := by
  have hsub : Subsingleton
      (singularCohomologyB ℝ (DecoratedSurface.empty (C := C)).surface.carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := (DecoratedSurface.empty (C := C)).surface.carrier) 1
    unfold singularCohomologyB
    infer_instance
  let R : Set (X.carrier × ℝ) := {p | p.2 ^ 2 ≤ D.height p.1}
  have hR : ∀ z, e z ∈ R := fun z => he.range_eq.subset (mem_range_self z)
  let f : C(W.carrier, R) := ⟨fun z => ⟨e z, hR z⟩, he.contMDiff.continuous.subtype_mk hR⟩
  have hb : Function.Bijective f := by
    refine ⟨fun a b h => he.injective (congrArg Subtype.val h), fun p => ?_⟩
    obtain ⟨z, hz⟩ := he.range_eq.symm.subset p.2
    exact ⟨z, Subtype.ext hz⟩
  let H : W.carrier ≃ₜ R :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) f.continuous
  have hsurj : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 f) := fun a => by
    refine ⟨singularCohomologyB.map ℝ ℝ 1 (⟨H.symm, H.symm.continuous⟩ : C(R, W.carrier)) a, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (⟨H.symm, H.symm.continuous⟩ : C(R, W.carrier)).comp f = ContinuousMap.id _ from
        ContinuousMap.ext fun z => H.symm_apply_apply z, singularCohomologyB.map_id]
    rfl
  rw [BordismB.pushLagrangian,
    Subsingleton.elim (DecoratedSurface.empty (C := C)).lagrangian ⊤, Submodule.comap_top,
    Submodule.map_top, D.lagrangian_eq,
    ← LinearMap.range_comp_of_range_eq_top (singularCohomologyB.map ℝ ℝ 1 W.outEnd)
      (LinearMap.range_eq_top.2 hsurj), ← singularCohomologyB.map_comp]
  exact congrArg (fun g => LinearMap.range (singularCohomologyB.map ℝ ℝ 1 g))
    (ContinuousMap.ext fun s => Subtype.ext (he.outEnd s))

/-- A filling on a connecting manifold glued to a cobordism: the weights add. -/
theorem Double.IsConnectingManifold.weight_eq_of_isGluing
    {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    {e : M.toBordismB.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold M.toBordismB e)
    {T : DecoratedSurface C} {N : DecoratedCobordism D.surface T}
    {G : DecoratedCobordism DecoratedSurface.empty T} (hG : M.IsGluing N G) :
    G.weight = M.weight + N.weight := by
  obtain ⟨_, _, -, -, -, -, β, hβ, hw⟩ := hG
  obtain ⟨β₀, hβ₀, hL⟩ := D.surface.isLagrangian
  obtain rfl : β = β₀ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ₀
  rw [hw, he.pushLagrangian_eq, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hL.1
    fun _ hx _ _ _ => hx, sub_zero]

end DefectTQFT.FRS

end
