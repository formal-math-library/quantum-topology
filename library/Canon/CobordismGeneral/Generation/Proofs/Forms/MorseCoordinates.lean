import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Forms.CoordinatesNear
import Canon.CobordismGeneral.Sites.Proofs.Patches.Near
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Rows
import Canon.Lemmas.CobordismGeneral.Sites.FormChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Coordinates around a critical point of index `k`

At a critical point let the Hessian of the last time be negative on some `k` directions and, when
the rows are timed, positive on the common kernel of their differentials.  Then the point has a
patch whose first `k` coordinates are the times of the rows, in which the second derivative of the
last time is negative along these axes and positive along the others.

## Main definitions

* `CobordismGeneral.Generation.IsSignedData k J`: the hypothesis on the data.

## Main results

* `CobordismGeneral.Generation.exists_signedPatch_nhds`: the patch, with second derivatives in
  any open set of forms containing those of these signs.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf exists_isPatchOf_of_immersion)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ}

/-- The Hessian is negative on some `k` directions and, when there are rows, positive on the
common kernel of the differentials of their times. -/
def IsSignedData (k : ℕ) (J : CriticalData (n + 1)) : Prop :=
  k ≤ n + 1 ∧
  (∃ N : Submodule ℝ (Coord (n + 1)), Module.finrank ℝ N = k ∧
    ∀ u ∈ N, u ≠ 0 → J.hessian u u < 0) ∧
  (k ≤ n → ∀ u, (∀ i : Fin k, J.slope u (rowDir i) = 0) → u ≠ 0 → 0 < J.hessian u u)

/-- A critical point of index `k` has signed data when its Hessian is positive on the common
kernel of the rows. -/
theorem _root_.CobordismGeneral.CriticalData.IsMorse.isSignedData {k : ℕ}
    {J : CriticalData (n + 1)} (h : J.IsMorse k)
    (hpos : k ≤ n → ∀ u, (∀ i : Fin k, J.slope u (rowDir i) = 0) → u ≠ 0 → 0 < J.hessian u u) :
    IsSignedData k J := by
  obtain ⟨hk, P, hP, -, -⟩ := h
  refine ⟨hk, ⟨LinearMap.range P, hP.finrank_range, ?_⟩, hpos⟩
  rintro _ ⟨u, rfl⟩ hu
  exact hP.neg u hu

/-- The first `k` coordinates to take, for a form positive on the common kernel of the rows: the
rows themselves when they are timed. -/
theorem exists_rowMap {k : ℕ} (hk : k ≤ n + 1)
    {B : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} (L : Coord (n + 1) →L[ℝ] Coord (n + 1))
    (hpos : k ≤ n → ∀ u, (∀ i : Fin k, L u (rowDir i) = 0) → u ≠ 0 → 0 < B u u) :
    ∃ τ : Coord (n + 1) →L[ℝ] Fin k → ℝ,
      (∀ u, τ u = 0 → u ≠ 0 → 0 < B u u) ∧ (k ≤ n → ∀ u i, τ u i = L u (rowDir i)) := by
  by_cases h : k ≤ n
  · exact ⟨ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (rowDir i)).comp L,
      fun u hu hu0 ↦ hpos h u (fun i ↦ congrFun hu i) hu0, fun _ _ _ ↦ rfl⟩
  · exact ⟨ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castLE hk i),
      fun u hu hu0 ↦ (hu0 (funext fun i ↦ congrFun hu ⟨i, by omega⟩)).elim,
      fun h' ↦ absurd h' h⟩

/-- A change of coordinates in a chart of a family over the point gives a patch. -/
theorem exists_isPatchOf_chart_comp {M : Set (Point (n + 1) 0)} {N : ℕ}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' M)) {D U : Set (Coord (n + 1))}
    (hD : IsOpen D) (hU : IsOpen U) {ψ : Coord (n + 1) → (Fin N → ℝ) × Coord (n + 1)}
    (hψ : ContDiffOn ℝ ∞ ψ D) (hψinj : InjOn ψ D)
    (hψimm : ∀ ξ ∈ D, Function.Injective (fderiv ℝ ψ ξ)) {s : Canon.TopologicalSimplex 0}
    (hψM : ∀ ξ ∈ D, inclPoint N (ψ ξ, s) ∈ M) {φ : Coord (n + 1) → Coord (n + 1)}
    (hφ : ContDiffOn ℝ ∞ φ U) (hφD : MapsTo φ U D) (hφinj : InjOn φ U)
    (hφimm : ∀ z ∈ U, Function.Injective (fderiv ℝ φ z)) :
    ∃ W, IsOpen W ∧ IsPatchOf M W (U ×ˢ univ)
      fun q : Coord (n + 1) × Canon.TopologicalSimplex 0 ↦ ψ (φ q.1) := by
  have : Subsingleton (Canon.TopologicalSimplex 0) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  refine exists_isPatchOf_of_immersion hN hfam (hU.prod isOpen_univ)
    (IsSmoothAlongFibres.of_contDiffOn_fst hU (hψ.comp hφ hφD) fun q hq ↦ hq.1)
    (fun q hq q' hq' h ↦ Prod.ext (hφinj hq.1 hq'.1
      (hψinj (hφD hq.1) (hφD hq'.1) (congrArg Prod.fst h :))) (congrArg Prod.snd h :))
    (fun q hq ↦ ?_) fun q hq ↦ ?_
  · have h : fibreDeriv (fun q : Coord (n + 1) × Canon.TopologicalSimplex 0 ↦ ψ (φ q.1)) q =
        (fderiv ℝ ψ (φ q.1)).comp (fderiv ℝ φ q.1) :=
      fderiv_comp q.1 ((hψ.contDiffAt (hD.mem_nhds (hφD hq.1))).differentiableAt (by simp))
        ((hφ.contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by simp))
    rw [h]
    exact (hψimm _ (hφD hq.1)).comp (hφimm _ hq.1)
  · rw [Subsingleton.elim q.2 s]
    exact hψM _ (hφD hq.1)

/-- **Coordinates around a critical point of index `k`.** -/
theorem exists_signedPatch_nhds {m : ℕ} {k₀ : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ ⦋0⦌) (p : y.family.total)
    {k : ℕ} (hcrit : ∃ c, IsFrameChart (fibre y.family.total p.1.2) p.1.1 (value y p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hdata : IsCriticalIn (IsSignedData k) y p)
    {S : Set (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ)} (hS : IsOpen S)
    (hsign : ∀ B : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ,
      (∀ v : Coord (n + 1), (∀ i : Fin (n + 1), k ≤ (i : ℕ) → v i = 0) → v ≠ 0 → B v v < 0) →
      (∀ v : Coord (n + 1), (∀ i : Fin (n + 1), (i : ℕ) < k → v i = 0) → v ≠ 0 → 0 < B v v) →
      B ∈ S) :
    ∃ (N : ℕ) (W : Set (Point (n + 1) 0)) (y₀ : Coord (n + 1)) (r : ℝ)
      (φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × Coord (n + 1))
      (f : Coord (n + 1) → ℝ),
      IsOpen W ∧ p.1 ∈ W ∧ 0 < r ∧
      IsPatchOf y.family.total W (Metric.ball y₀ r ×ˢ univ) φ ∧
      inclPoint N (φ (y₀, p.1.2), p.1.2) = p.1 ∧
      ContDiffOn ℝ ∞ f (Metric.ball y₀ r) ∧ fderiv ℝ f y₀ = 0 ∧
      (∀ z ∈ Metric.ball y₀ r, fderiv ℝ (fderiv ℝ f) z ∈ S) ∧
      (∀ q ∈ Metric.ball y₀ r ×ˢ univ, (φ q).2 (Fin.last n) = f q.1) ∧
      (k ≤ n → ∀ q ∈ Metric.ball y₀ r ×ˢ univ, ∀ (i : Fin k) (hi : (i : ℕ) < n + 1),
        (φ q).2 (rowDir i) = q.1 ⟨i, hi⟩) := by
  obtain ⟨N, hN, hfam⟩ := y.family.isBordismFamily_total.exists_chart
  obtain ⟨D, ψ, hD, h0D, hψ, hψinj, hψimm, hψM, hc⟩ :=
    exists_smooth_isFrameChart y hN hfam p
  set c : Coord (n + 1) → Ambient (n + 1) := fun ξ ↦ inclLinear (n + 1) N (ψ ξ)
  have hT₀ : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 := by
    obtain ⟨c', hc', hcrit'⟩ := hcrit
    exact (fderiv_time_eq_zero_iff hc _).2 ((fderiv_time_eq_zero_iff hc' _).1 hcrit')
  have hJ := hdata c hc hT₀
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hJ
  obtain ⟨hk, ⟨V, hV, hVneg⟩, hpos⟩ := hJ
  set T : Coord (n + 1) → ℝ := fun ξ ↦ (ψ ξ).2 (Fin.last n)
  set B := fderiv ℝ (fderiv ℝ T) 0
  set L := fderiv ℝ (fun ξ ↦ (ψ ξ).2) 0
  -- the rows, and the coordinates extending them
  obtain ⟨τ, hτ, hτrows⟩ := exists_rowMap hk (B := B) L hpos
  obtain ⟨e, he, hneg', hpos'⟩ :=
    Sites.exists_linearEquiv_signs hk (Module.finrank_fin_fun ℝ) B τ hV hVneg hτ
  obtain ⟨χ, hχ, hχ₀, hχt⟩ := exists_timeCoordinates hD h0D hψ.snd e
    (S := fun i : Fin (n + 1) ↦ (i : ℕ) < k ∧ k ≤ n) (fun i h ↦ rowDir ⟨i, h.1⟩)
    fun i h u ↦ (hτrows h.2 u ⟨i, h.1⟩).symm.trans (he u ⟨i, h.1⟩).symm
  have hTD : ContDiffOn ℝ ∞ T D := (contDiff_apply ℝ ℝ _).comp_contDiffOn hψ.snd
  obtain ⟨r, φ, hr, hφ, hφ0, hφD, hχφ, -, hφimm, hφS⟩ :=
    Sites.exists_chart_secondDeriv_mem e hD h0D hTD hχ hχ₀ hT₀ hS fun B' hB' ↦
      hsign B' (fun v hv hv0 ↦ by rw [hB']; exact hneg' v hv hv0)
        fun v hv hv0 ↦ by rw [hB']; exact hpos' v hv hv0
  -- the patch
  obtain ⟨W, hW, hpatch⟩ := exists_isPatchOf_chart_comp hN hfam hD Metric.isOpen_ball hψ hψinj
    hψimm hψM hφ hφD
    (fun z hz z' hz' h ↦ (hχφ z hz).symm.trans ((congrArg χ h).trans (hχφ z' hz'))) hφimm
  have hcentre : inclPoint N (ψ (φ (χ 0)), p.1.2) = p.1 := by
    rw [hφ0, inclPoint_eq]
    exact Prod.ext hc.apply_zero rfl
  refine ⟨N, W, χ 0, r, fun q ↦ ψ (φ q.1), T ∘ φ, hW, ?_, hr, hpatch, hcentre,
    hTD.comp hφ hφD, ?_, hφS, fun q _ ↦ rfl, fun h q hq i hi ↦ ?_⟩
  · have := (hpatch.mem_inter (σ := y.family) (q := (χ 0, p.1.2))
      ⟨Metric.mem_ball_self hr, trivial⟩).1
    rwa [hcentre] at this
  · have hTd : DifferentiableAt ℝ T (φ (χ 0)) := by
      rw [hφ0]
      exact (hTD.contDiffAt (hD.mem_nhds h0D)).differentiableAt (by simp)
    have hφd : DifferentiableAt ℝ φ (χ 0) :=
      (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
        (by simp)
    rw [fderiv_comp _ hTd hφd, hφ0]
    exact (congrArg (fun A ↦ A.comp (fderiv ℝ φ (χ 0))) hT₀).trans
      (ContinuousLinearMap.zero_comp _)
  · have := congrFun (hχφ q.1 hq.1) ⟨i, hi⟩
    rw [hχt _ _ ⟨i.2, h⟩] at this
    exact this

end CobordismGeneral.Generation
