/-
The periods of the kernel of dual bases, and exactness of forms on pairs of points without
periods.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm

/-!
# Periods of the kernel of the residual fields

For bases of `H(M, ∂₁M)` and `H(M, ∂₂M)` dual for the intersection pairing the kernel `crossForm`
of their representatives has on closed forms `θ`, zero near `∂₂M`, and `φ`, zero near `∂₁M`, the
period `-∫ θ ∧ φ`.  A closed form of degree `d` on `M × M` with the boundary conditions of a
propagator whose periods on these forms vanish is the derivative of one with these conditions.

## Main results

* `BVBFV.PolarisedManifold.exists_dualBases`: the bases.
* `BVBFV.PolarisedManifold.pairing_crossForm_externalWedge`: the periods of the kernel.
* `BVBFV.PolarisedManifold.exists_extDeriv_eq_of_pairing_eq_zero`: exactness.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PolarisedManifold

/-- A functional is the combination of functionals biorthogonal to a basis with its values on the
basis as coefficients. -/
theorem apply_eq_sum_of_biorthogonal {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℝ V] (e : Basis ι ℝ V) (f : ι → V →ₗ[ℝ] ℝ)
    (hf : ∀ k l, f k (e l) = if k = l then 1 else 0) (g : V →ₗ[ℝ] ℝ) (x : V) :
    g x = ∑ k, g (e k) * f k x := by
  have h : g = ∑ k, g (e k) • f k := e.ext fun l => by simp [hf]
  conv_lhs => rw [h]
  simp

variable {n : ℕ} (P : PolarisedManifold n)
  {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p} {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}

/-- The representatives of bases of `H(M, ∂₁M)` and `H(M, ∂₂M)` in complementary degrees can be
dual for the integral of the product. -/
theorem exists_dualBases (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x) :
    ∃ (r : Fin (n + 2) → ℕ) (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
      (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))),
      ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
        if i = j then 1 else 0 := by
  have h : ∀ p : Fin (n + 2), ∃ (eA : Basis (Fin (finrank ℝ (P.cohomologyA p))) ℝ
      (P.cohomologyA p)) (eB : Basis (Fin (finrank ℝ (P.cohomologyA p))) ℝ
      (P.cohomologyB (n + 1 - p))), ∀ i j,
      P.wedgeIntegral (repB _ (eB i)).1.1 (repA _ (eA j)).1.1 = if i = j then 1 else 0 := by
    intro p
    have hpq : n + 1 - (p : ℕ) + p = n + 1 := by omega
    have : FiniteDimensional ℝ (P.cohomologyA p) := P.finiteDimensional_cohomologyA p
    obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing (p : ℕ) (n + 1 - p)
    have hinj : Function.Injective Φ := by
      refine LinearMap.ker_eq_bot.1 (Submodule.eq_bot_iff _ |>.2 fun x hx => ?_)
      rw [← hB _ x]
      exact P.eq_zero_of_wedgeIntegral_right hpq _ fun α => by
        rw [← hΦ, hB, LinearMap.mem_ker.1 hx]; rfl
    have hsurj : Function.Surjective Φ := fun φ => by
      obtain ⟨β, hβ⟩ := P.exists_wedgeIntegral_eq hpq (compl_compl P.aPart) φ
      refine ⟨P.classB _ β, LinearMap.ext fun x => ?_⟩
      obtain ⟨α, rfl⟩ : ∃ α, P.classA _ α = x := ⟨_, hA _ x⟩
      rw [hΦ]
      exact hβ α
    set e := finBasis ℝ (P.cohomologyA p)
    refine ⟨e, e.dualBasis.map (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm, fun i j => ?_⟩
    rw [← hΦ, hA, hB, Basis.map_apply]
    have hi : Φ ((LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm (e.dualBasis i)) = e.dualBasis i :=
      (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).apply_symm_apply _
    rw [hi, Basis.dualBasis_apply_self]
    simp [eq_comm]
  choose eA eB he using h
  exact ⟨_, eA, eB, he⟩

/-- A smooth closed form which vanishes on a part of the boundary is closed with vanishing
pull-back to it. -/
theorem exists_closed_of_eq_zero {s : Set P.N} {i : ℕ}
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hs : IsSmoothForm (𝓡∂ (n + 1)) θ) (hd : extDeriv (𝓡∂ (n + 1)) θ = 0)
    (h0 : ∀ x ∈ P.incl '' s, θ x = 0) :
    ∃ θ' : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s i),
      θ'.1.1 = θ :=
  ⟨⟨⟨θ, hs, fun _ hy => BoundaryKernel.pullback_eq_zero_apply (h0 _ (mem_image_of_mem _ hy))⟩,
    LinearMap.mem_ker.2 hd⟩, rfl⟩

variable {r : Fin (n + 2) → ℕ}

variable {eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)}
  {eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))}

/-- The integral of a product is the sum of the products of the coefficients in dual bases. -/
theorem wedgeIntegral_eq_sum_dual (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x)
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    {q : ℕ} (p : Fin (n + 2)) (θ : P.closedB q) (φ : P.closedA p) :
    P.wedgeIntegral θ.1.1 φ.1.1 = ∑ k, P.wedgeIntegral θ.1.1 (repA _ (eA p k)).1.1 *
      P.wedgeIntegral (repB _ (eB p k)).1.1 φ.1.1 := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing (p : ℕ) q
  obtain ⟨Ψ, hΨ⟩ := P.exists_cohomologyPairing (p : ℕ) (n + 1 - p)
  have hd : ∀ k l, Ψ (eB p k) (eA p l) = if k = l then 1 else 0 := fun k l => by
    refine Eq.trans ?_ ((hΨ (repB _ (eB p k)) (repA _ (eA p l))).trans (hdual p k l))
    rw [hA, hB]
  refine (hΦ θ φ).symm.trans ((apply_eq_sum_of_biorthogonal (eA p) (fun k => Ψ (eB p k)) hd
    _ _).trans (Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ ?_))
  · exact (congrArg (Φ (P.classB q θ)) (hA _ (eA p k))).symm.trans (hΦ θ _)
  · exact (congrArg (fun y => Ψ y (P.classA p φ)) (hB _ (eB p k))).symm.trans (hΨ _ φ)

/-- **The periods of the kernel of dual bases.**  On closed forms `θ`, zero near `∂₂M`, and `φ`,
zero near `∂₁M`, the kernel has the period `-∫ θ ∧ φ`. -/
theorem pairing_crossForm_externalWedge (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x)
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    {i j : ℕ} (hij : n + 1 + (i + j) = n + 1 + (n + 1))
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθs : IsSmoothForm (𝓡∂ (n + 1)) θ) (hθd : extDeriv (𝓡∂ (n + 1)) θ = 0)
    (hθ0 : ∀ x ∈ P.incl '' P.bPart, ∀ᶠ x' in 𝓝 x, θ x' = 0)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφs : IsSmoothForm (𝓡∂ (n + 1)) φ) (hφd : extDeriv (𝓡∂ (n + 1)) φ = 0)
    (hφ0 : ∀ x ∈ P.incl '' P.aPart, ∀ᶠ x' in 𝓝 x, φ x' = 0) :
    pairing (P.orientation.prod P.orientation)
        (crossForm (fun p k => repA _ (eA p k)) fun p k => repB _ (eB p k)) (externalWedge θ φ) =
      -P.wedgeIntegral θ φ := by
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : Fin (n + 2), (p₀ : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
  obtain ⟨θ', rfl⟩ := P.exists_closed_of_eq_zero (s := P.bPart) hθs hθd fun x hx =>
    (hθ0 x hx).self_of_nhds
  obtain ⟨φ', rfl⟩ := P.exists_closed_of_eq_zero (s := P.aPart) hφs hφd fun x hx =>
    (hφ0 x hx).self_of_nhds
  rw [P.pairing_crossForm_eq_sum _ _ (by omega) hθs hφs p₀ rfl,
    P.wedgeIntegral_eq_sum_dual hA hB hdual p₀ θ' φ']

/-- **Exactness of forms without periods.**  A smooth closed form of degree `d` on pairs of points
which vanishes on the vectors tangent to `∂₁M` in the first point, resp. to `∂₂M` in the second,
and whose periods on closed forms zero near `∂₂M`, resp. `∂₁M`, vanish, is the derivative of a
smooth form with the boundary conditions of a propagator at all pairs. -/
theorem exists_extDeriv_eq_of_pairing_eq_zero {χ : P.PairForm (n + 1)}
    (hχs : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hχd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ = 0)
    (hχc : ∀ z, χ z ∈ productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart) (n + 1) z)
    (h0 : ∀ i j, n + 1 + (i + j) = n + 1 + (n + 1) →
      ∀ θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (n + 1)) θ → extDeriv (𝓡∂ (n + 1)) θ = 0 →
        (∀ x ∈ P.incl '' P.bPart, ∀ᶠ x' in 𝓝 x, θ x' = 0) →
      ∀ φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (n + 1)) φ → extDeriv (𝓡∂ (n + 1)) φ = 0 →
        (∀ x ∈ P.incl '' P.aPart, ∀ᶠ x' in 𝓝 x, φ x' = 0) →
        pairing (P.orientation.prod P.orientation) χ (externalWedge θ φ) = 0) :
    ∃ γ : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ = χ ∧
      (∀ z ∈ P.aPart, ∀ (y : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
        γ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0) ∧
      ∀ z ∈ P.bPart, ∀ (x : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
        γ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  obtain ⟨hA, hB, hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 P.aPart P.isClopen_aPart
  obtain ⟨γ, hγs, hγc, hγd⟩ := exists_extDeriv_eq_of_periods_eq_zero P.orientation P.orientation
    hA hB hd hb hB hA hd.symm (hb.trans (union_comm _ _)) hχs hχd hχc h0
  have htan : ∀ (z : P.N) (u : TangentSpace (𝓡 n) z),
      (show EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z u) 0 = 0 :=
    fun z u => mfderiv_apply_zero_eq_zero ((P.smooth_incl z).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint (P.incl_spec.2.1.subset (mem_range_self z)) u
  exact ⟨γ, hγs, hγd,
    fun z hz y u w => (hγc (P.incl z, y)).1 (mem_image_of_mem _ hz) _ fun i => htan z (u i),
    fun z hz x u w => (hγc (x, P.incl z)).2 (mem_image_of_mem _ hz) _ fun i => htan z (u i)⟩

end BVBFV.PolarisedManifold
