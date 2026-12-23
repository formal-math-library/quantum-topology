/-
Periods of a parametrix with tangential boundary conditions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.ParametrixPeriods
import Canon.Lemmas.Manifold.BoundaryKernel.Periods

/-!
# Periods under tangential boundary conditions

The periods of the differential of a parametrix only need the pull-backs of the parametrix to the
pairs with the first point on `∂₁M` or the second on `∂₂M` to vanish: by Stokes' theorem on `M × M`
only these pull-backs enter.

## Main results

* `FieldTheoryResults.BVBFV.integral_extDeriv_eq_zero_of_pullback`: Stokes' theorem on `M × M`.
* `FieldTheoryResults.BVBFV.pairing_parametrix_of_vanishesOnParts`: the periods.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- Stokes' theorem on `M × M` for a form whose pull-backs to the two boundary faces vanish. -/
theorem integral_extDeriv_eq_zero_of_pullback {m : ℕ} (hm : m + 1 = n + 1 + (n + 1))
    {Θ : P.PairForm m} (hΘ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Θ)
    (h₁ : ∀ z, pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) Θ z = 0)
    (h₂ : ∀ z, pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) Θ z = 0) :
    integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.orientation.prod P.orientation)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Θ) = 0 := by
  have hn : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hn' : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := finrank_euclideanSpace_fin.symm
  have hst : ∀ η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) η → integral (𝓡∂ (n + 1)) P.orientation
        (extDeriv (𝓡∂ (n + 1)) η) =
          integral (𝓡 n) P.boundaryOrientation (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl η) :=
    fun η hη => P.isBoundary.integral_extDeriv_eq P.smooth_incl hη
  have hm' : m + 1 = finrank ℝ
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin]; exact hm
  refine (integral_extDeriv_prod_eq (oP := P.boundaryOrientation) (oQ := P.boundaryOrientation)
    P.smooth_incl P.smooth_incl hst hst hn' hn' hn hn hm' hΘ).trans ?_
  rw [integral_eq_zero _ h₁, integral_eq_zero _ h₂, smul_zero, add_zero]

variable {η : P.PairForm n} {D : P.PairForm (n + 1)}

/-- A pull-back of a product of forms vanishes at a point where that of the first factor does. -/
theorem pullback_wedgeForms_eq_zero_of_left {X : Type*} [TopologicalSpace X] {EX : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] {HX : Type*}
    [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold J ∞ X]
    {j : X → P.M × P.M} {x : X} {p q : ℕ} {α : P.PairForm p} (β : P.PairForm q)
    (h : pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j α x = 0) :
    pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j (wedgeForms α β) x = 0 := by
  rw [WedgeAlgebra.pullback_wedgeForms]
  exact wedgeForms_eq_zero_left h

/-- **The periods of the differential of a parametrix** with tangential boundary conditions. -/
theorem pairing_parametrix_of_vanishesOnParts (hη : IsSmoothOnTwoPoints P η)
    (h0 : VanishesOnParts P univ η)
    (hlim : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
      Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η)) (𝓝[>] 0) (𝓝 1))
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
    (hDd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0)
    (hdη : ∀ q, q.1 ≠ q.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) {i j : ℕ}
    (hij : i + j = n + 1)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hθd : extDeriv (𝓡∂ (n + 1)) θ = 0)
    (hθ0 : ∀ x ∈ P.incl '' P.bPart, ∀ᶠ x' in 𝓝 x, θ x' = 0)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) (hφd : extDeriv (𝓡∂ (n + 1)) φ = 0)
    (hφ0 : ∀ x ∈ P.incl '' P.aPart, ∀ᶠ x' in 𝓝 x, φ x' = 0) :
    pairing (P.orientation.prod P.orientation) D (externalWedge θ φ) =
      -P.wedgeIntegral θ φ := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hrange : range P.incl = (𝓡∂ (n + 1)).boundary P.M := P.isBoundary.2.2.1
  have hsupp : ∀ x ∈ (𝓡∂ (n + 1)).boundary P.M,
      (∀ᶠ x' in 𝓝 x, θ x' = 0) ∨ ∀ᶠ x' in 𝓝 x, φ x' = 0 := fun x hx => by
    obtain ⟨z, rfl⟩ := hrange.symm.le hx
    exact (em (z ∈ P.aPart)).symm.imp (fun h => hθ0 _ (mem_image_of_mem _ h))
      fun h => hφ0 _ (mem_image_of_mem _ h)
  obtain ⟨O₀, hO₀, hdiag₀, hsubst⟩ :=
    exists_open_pairing_substitution P.isBoundary P.smooth_incl hθ hθd hφ hφd hsupp
  set ζ := wedgeForms θ φ
  set K := (interior {x : P.M | ζ x = 0})ᶜ
  have hKb : ∀ x ∈ K, x ∉ (𝓡∂ (n + 1)).boundary P.M := fun x hx hxb => by
    refine hx (mem_interior_iff_mem_nhds.2 ((hsupp x hxb).elim (fun h => ?_) fun h => ?_))
    · filter_upwards [h] with x' hx' using wedgeForms_eq_zero_left hx'
    · filter_upwards [h] with x' hx' using wedgeForms_eq_zero_right hx'
  set O := O₀ \ ((𝓡∂ (n + 1)).boundary P.M ×ˢ K)
  have hO : IsOpen O := hO₀.sdiff ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).prod
    isOpen_interior.isClosed_compl)
  obtain ⟨η', hη', hout, hη'r⟩ := exists_isSmoothForm_eq_outside (I := II)
    isClosed_diagonal hO (K := diagonal P.M)
    (fun q (hq : q.1 = q.2) => ⟨by
      rw [show q = (q.1, q.1) from Prod.ext rfl hq.symm]; exact hdiag₀ _,
      fun h => hKb _ h.2 (hq ▸ h.1)⟩)
    (fun q hq => hη.contDiffWithinAt q hq)
  set Ω := externalWedge θ φ
  have h₁ : IsSmoothForm II (pullback II (𝓡∂ (n + 1)) (Prod.fst : P.M × P.M → P.M) θ) :=
    hθ.pullback contMDiff_fst
  have h₂ : IsSmoothForm II (pullback II (𝓡∂ (n + 1)) (Prod.snd : P.M × P.M → P.M) φ) :=
    hφ.pullback contMDiff_snd
  have hΩ : IsSmoothForm II Ω := isSmoothForm_externalWedge hθ hφ
  have hΩd : ∀ z, extDeriv II Ω z = 0 := fun z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    show extDeriv II (wedgeForms (pullback II (𝓡∂ (n + 1)) (Prod.fst : P.M × P.M → P.M) θ)
      (pullback II (𝓡∂ (n + 1)) (Prod.snd : P.M × P.M → P.M) φ)) z v = 0
    rw [WedgeAlgebra.extDeriv_wedgeForms_apply h₁ h₂, extDeriv_pullback hθ contMDiff_fst,
      extDeriv_pullback hφ contMDiff_snd, hθd, hφd, pullback_zero, pullback_zero,
      wedgeForms_eq_zero_left rfl, wedgeForms_eq_zero_right rfl]
    simp
  have hdim : n + 1 + (i + j) =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, hij]
  -- Stokes' theorem: the exact part does not contribute
  have hst : pairing (P.orientation.prod P.orientation) (extDeriv II η') Ω = 0 := by
    refine Eq.trans ?_ (integral_extDeriv_eq_zero_of_pullback
      (show n + (i + j) + 1 = n + 1 + (n + 1) by omega)
      (WedgeAlgebra.isSmoothForm_wedgeForms hη' hΩ) (fun z => ?_) fun z => ?_)
    · refine (integral_congr_finCongr _ (show n + (i + j) + 1 = n + 1 + (i + j) by omega)
        fun z v => ?_).symm
      rw [WedgeAlgebra.extDeriv_wedgeForms_apply hη' hΩ, wedgeForms_eq_zero_right (hΩd z)]
      simp
    · by_cases hz : z.1 ∈ P.aPart
      · refine pullback_wedgeForms_eq_zero_of_left Ω ?_
        rcases hη'r (P.incl z.1, z.2) with h' | ⟨hne, r, hr⟩
        · exact pullback_eq_zero_apply h'
        · refine ContinuousAlternatingMap.ext fun v => ?_
          have h1 := DFunLike.congr_fun (h0.1 z.1 hz z.2 hne (mem_univ _)) v
          rw [pullback_apply] at h1
          rw [pullback_apply]
          show η' (P.incl z.1, z.2) _ = 0
          rw [hr]
          exact (congrArg (r • ·) h1).trans (smul_zero r)
      · exact pullback_eq_zero_apply (wedgeForms_eq_zero_right (wedgeForms_eq_zero_left
          (pullback_eq_zero_apply (hθ0 _ (mem_image_of_mem _ hz)).self_of_nhds)))
    · by_cases hz : z.2 ∈ P.aPart
      · exact pullback_eq_zero_apply (wedgeForms_eq_zero_right (wedgeForms_eq_zero_right
          (pullback_eq_zero_apply (hφ0 _ (mem_image_of_mem _ hz)).self_of_nhds)))
      · refine pullback_wedgeForms_eq_zero_of_left Ω ?_
        rcases hη'r (z.1, P.incl z.2) with h' | ⟨hne, r, hr⟩
        · exact pullback_eq_zero_apply h'
        · refine ContinuousAlternatingMap.ext fun v => ?_
          have h1 := DFunLike.congr_fun (h0.2 z.2 hz z.1 hne (mem_univ _)) v
          rw [pullback_apply] at h1
          rw [pullback_apply]
          show η' (z.1, P.incl z.2) _ = 0
          rw [hr]
          exact (congrArg (r • ·) h1).trans (smul_zero r)
  have hZ : IsSmoothForm II (D - extDeriv II η') :=
    (smoothForms II (P.M × P.M) (n + 1)).sub_mem hD hη'.extDeriv
  have hZd : extDeriv II (D - extDeriv II η') = 0 := funext fun z => by
    rw [extDeriv_sub_apply (P := unrestricted)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hD univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv univ) (mem_univ z), hDd,
      extDeriv_extDeriv hη', sub_self, Pi.zero_apply]
  have hsplit : pairing (P.orientation.prod P.orientation) (D - extDeriv II η') Ω =
      pairing (P.orientation.prod P.orientation) D Ω := by
    rw [pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _ hdim isOpen_univ
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hD univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv univ)
      ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hΩ univ, univ, isCompact_univ, subset_rfl,
        fun z hz => absurd (mem_univ z) hz⟩, hst, sub_zero]
  rw [← hsplit, hsubst (show n + 1 + (i + j) = n + 1 + (n + 1) by omega) _ hZ hZd fun z hz => ?_,
    pairing, ← WedgeAlgebra.pullback_wedgeForms,
    WedgeAlgebra.integral_wedgeForms_pullback_snd P.orientation P.orientation
      finrank_euclideanSpace_fin.symm (hij.trans finrank_euclideanSpace_fin.symm) hZ
      (WedgeAlgebra.isSmoothForm_wedgeForms hθ hφ) (c := -1) fun y => ?_]
  · exact neg_one_mul _
  · by_cases hy : ζ y = 0
    · exact Or.inl hy
    have hyK : y ∈ K := fun h => hy (interior_subset (s := {x : P.M | ζ x = 0}) h)
    have hyi : (𝓡∂ (n + 1)).IsInteriorPoint y :=
      ((𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint y).resolve_right (hKb y hyK)
    refine Or.inr (integral_sub_extDeriv_slice hη hD hdη hyi (hlim y hyi) hη' fun z => ?_)
    exact (hout _ fun h => h.2 ⟨hrange.le (mem_range_self z), hyK⟩).1
  · have hzO : z ∉ O := fun h => hz h.1
    have hne : z.1 ≠ z.2 := fun h => hzO ⟨by
      rw [show z = (z.1, z.1) from Prod.ext rfl h.symm]; exact hdiag₀ _,
      fun h' => hKb _ h'.2 (h ▸ h'.1)⟩
    show D z - extDeriv II η' z = 0
    rw [(hout z hzO).2, hdη z hne, sub_self]

end FieldTheoryResults.BVBFV
