import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Manifold3.SmoothSurfaceBundle
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# The fundamental group of a surface bundle over the circle

Aschenbrenner, Friedl and Wilton, *3-manifold groups*, p. 73, use of a fibration `p : N → S¹` with
surface fibre `Σ` that it gives a short exact sequence `1 → π₁(Σ) → π₁(N) → π₁(S¹) → 1`, which
splits, so that `π₁(N)` is a semidirect product of `π₁(Σ)` and `ℤ`. The smooth surface bundles of
`Manifold3.IsSmoothSurfaceBundle` with a connected fibre have both properties.

## Main results

* `Checks.SurfaceBundle.exists_groupExtension`: the short exact sequence.
* `Checks.SurfaceBundle.exists_mulEquiv_semidirectProduct`: the semidirect product.
-/

open Bundle Set Topology Topology.CircleBundle unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceBundle

/-- When the fibre through `x₀` of a bundle over the circle is path connected, there are loops at
`x₀` whose images have any given winding number. -/
theorem surjective_windingNumber {N : Type*} [TopologicalSpace N] {f : C(N, Circle)} {x₀ : N}
    (Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀})) [PathConnectedSpace ↥(f ⁻¹' {f x₀})] :
    Function.Surjective
      ((Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)) := by
  have : PathConnectedSpace (Unwrapped f) := Φ.symm.surjective.pathConnectedSpace Φ.symm.continuous
  let q : Unwrapped f := ⟨(x₀, Complex.arg (f x₀ : ℂ) + 2 * Real.pi), by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]⟩
  let δ : Path (unwrappedBase f x₀) q := PathConnectedSpace.somePath _ _
  let c : Path x₀ x₀ := δ.map (unwrappedProj f).continuous
  have key := Circle.monodromy_exp_mk_eq (c.map f.continuous)
    ⟨fun t => (δ t).1.2, by fun_prop⟩ fun t => (δ t).2.symm
  let γ : FundamentalGroup N x₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)
  have hγ : Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = Multiplicative.ofAdd 1 := by
    refine congrArg Multiplicative.ofAdd (Eq.trans (congrArg (fun r : ℝ =>
      round ((r - Complex.arg (f x₀ : ℂ)) / (2 * Real.pi))) key) ?_)
    have h0 : (δ 0).1.2 = Complex.arg (f x₀ : ℂ) := by rw [δ.source]
    have h1 : (δ 1).1.2 = Complex.arg (f x₀ : ℂ) + 2 * Real.pi := by rw [δ.target]
    show round (((δ 1).1.2 + (Complex.arg (f x₀ : ℂ) - (δ 0).1.2) - Complex.arg (f x₀ : ℂ)) /
      (2 * Real.pi)) = 1
    rw [h0, h1, sub_self, add_zero, add_sub_cancel_left, div_self (by positivity), round_one]
  intro m
  refine ⟨γ ^ m.toAdd, ?_⟩
  rw [map_zpow, MonoidHom.comp_apply, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {f : C(N, Circle)}

/-- A smooth surface bundle is locally trivial with its own fibres. -/
theorem exists_trivialization (hf : Manifold3.IsSmoothSurfaceBundle f) (b : Circle) :
    ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
  obtain ⟨F, _, _, _, e, hb, -⟩ := hf b
  exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hb).symm, hb⟩

/-- A connected fibre of a smooth surface bundle is path connected. -/
theorem pathConnectedSpace_fibre (hf : Manifold3.IsSmoothSurfaceBundle f) {b : Circle}
    (hF : IsConnected (f ⁻¹' {b})) : PathConnectedSpace ↥(f ⁻¹' {b}) := by
  obtain ⟨F, _, _, _, e, hb, -⟩ := hf b
  let ε := e.preimageSingletonHomeomorph hb
  have : ConnectedSpace ↥(f ⁻¹' {b}) := isConnected_iff_connectedSpace.1 hF
  have : ConnectedSpace F := ε.surjective.connectedSpace ε.continuous
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact ε.symm.surjective.pathConnectedSpace ε.symm.continuous

/-- **The short exact sequence.** Let `F` be the fibre through `x₀` of a smooth surface bundle over
the circle, and let it be connected. Then `1 → π₁(F) → π₁(N) → ℤ → 1` is exact, with the map of the
inclusion of `F` and with the winding number of the image in the circle. -/
theorem exists_groupExtension (hf : Manifold3.IsSmoothSurfaceBundle f) (x₀ : N)
    (hF : IsConnected (f ⁻¹' {f x₀})) :
    ∃ S : GroupExtension (FundamentalGroup ↥(f ⁻¹' {f x₀}) ⟨x₀, rfl⟩) (FundamentalGroup N x₀)
      (Multiplicative ℤ),
      S.inl = FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ ∧
      S.rightHom = (Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀) := by
  obtain ⟨Φ, h, hΦ⟩ := exists_isUnwrapping f (fun b => exists_trivialization hf b) x₀
  have := pathConnectedSpace_fibre hf hF
  have key : ∀ (A : Set N) (hx : x₀ ∈ A), A = connectedComponentIn (f ⁻¹' {f x₀}) x₀ →
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, N)) ⟨x₀, hx⟩) ∧
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, N)) ⟨x₀, hx⟩).range =
        ((Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)).ker := by
    rintro _ hx rfl
    exact injective_map_component_and_range_eq_ker f hΦ fun γ => rfl
  obtain ⟨hinj, hker⟩ := key (f ⁻¹' {f x₀}) rfl (hF.isPreconnected.connectedComponentIn rfl).symm
  exact ⟨⟨_, _, hinj, hker, surjective_windingNumber Φ⟩, rfl, rfl⟩

/-- **The semidirect product.** The fundamental group of a smooth surface bundle over the circle
with connected fibre `F` is the semidirect product of that of `F` and `ℤ`, by an automorphism. -/
theorem exists_mulEquiv_semidirectProduct (hf : Manifold3.IsSmoothSurfaceBundle f) (x₀ : N)
    (hF : IsConnected (f ⁻¹' {f x₀})) :
    ∃ φ : MulAut (FundamentalGroup ↥(f ⁻¹' {f x₀}) ⟨x₀, rfl⟩),
      Nonempty (FundamentalGroup N x₀ ≃*
        FundamentalGroup ↥(f ⁻¹' {f x₀}) ⟨x₀, rfl⟩ ⋊[zpowersHom _ φ] Multiplicative ℤ) := by
  obtain ⟨S, -, -⟩ := exists_groupExtension hf x₀ hF
  obtain ⟨t, ht⟩ := S.rightHom_surjective (Multiplicative.ofAdd 1)
  let s : S.Splitting := ⟨zpowersHom _ t, fun m => by
    show S.rightHom (t ^ m.toAdd) = m
    rw [map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  refine ⟨s.conjAct (Multiplicative.ofAdd 1), ⟨?_⟩⟩
  have hs : zpowersHom _ (s.conjAct (Multiplicative.ofAdd 1)) = s.conjAct :=
    (zpowersHom _).apply_symm_apply s.conjAct
  rw [hs]
  exact s.semidirectProductMulEquiv.symm

end Checks.SurfaceBundle
