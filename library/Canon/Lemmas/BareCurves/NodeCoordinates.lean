/-
Coordinates of a thickened surface near a node.
-/
import Canon.Lemmas.BareCurves.BoundaryPoints
import Canon.Lemmas.BareCurves.Node.ChartInverse
import Canon.Lemmas.BareCurves.Node.FlatTangents
import Canon.Lemmas.BareCurves.NodeFamilies

/-!
# Coordinates near a node

## Main results

* `BareCurves.IsFlatChart.exists_coordinates`: the first two flat coordinates of the threefold,
  and a vector field across their plane, give coordinates of three-space.
* `BareCurves.IsFlatChart.det_ne_zero`: they are invertible.
-/

open Filter Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ}
  {i : SkeinCount.thickening F → X} {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

/-- **Coordinates of the threefold near a node**: the plane of the first two flat coordinates, and a
vector field across it. -/
theorem IsFlatChart.exists_coordinates (hE : Module.finrank ℝ E = 6) (h : IsFlatChart J₀ i φ U)
    {m : SkeinCount.thickening F} (hm : (0, i m) ∈ U) (h0 : φ 0 (i m) = 0) {O : Set X}
    (hO : IsOpen O) {κ : X → R3} (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ O)
    (hκi : ∀ m, i m ∈ O → κ (i m) = m) (hmO : i m ∈ O) {V : ℝ × R3 → R3}
    (hV : ∀ᶠ q in 𝓝 (0, (m : R3)), ContDiffAt ℝ ∞ V q) :
    ∃ Θ : ℝ × R3 → R3, Θ 0 = m ∧ (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Θ q) ∧
      (∀ q ∈ U, ∀ a b : ℝ, φ q.1 q.2 = ![(a : ℂ), (b : ℂ), 0] → κ q.2 = Θ (q.1, !₂[a, b, 0])) ∧
      (∀ᶠ q in 𝓝 (0 : ℝ × R3), ∃ h, i ⟨Θ (q.1, !₂[q.2 0, q.2 1, 0]), h⟩ ∈ O ∧
        ∀ x, (q.1, x) ∈ U ∧ φ q.1 x = ![(q.2 0 : ℂ), (q.2 1 : ℂ), 0] ↔
          x = i ⟨Θ (q.1, !₂[q.2 0, q.2 1, 0]), h⟩) ∧
      ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0])) := by
  have : Nonempty X := ⟨i m⟩
  obtain ⟨W, ψ, hW, hψ, h2, h1⟩ := h.exists_inverse hE
  let l : R3 →L[ℝ] Fin 3 → ℂ := ContinuousLinearMap.pi
    ![Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ),
      Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ), 0]
  have hl : ∀ p : R3, l p = ![(p 0 : ℂ), (p 1 : ℂ), 0] := fun p => by
    ext k
    fin_cases k <;> rfl
  let Ψ (q : ℝ × R3) : R3 := κ (ψ q.1 (l q.2))
  let Θ (q : ℝ × R3) : R3 := Ψ q + q.2 2 • V (q.1, Ψ q)
  have hΨ : ∀ r p, Ψ (r, !₂[p 0, p 1, 0]) = Ψ (r, p) := fun r p => by
    have : l !₂[p 0, p 1, 0] = l p := by
      rw [hl, hl]
      simp
    simp only [Ψ, this]
  have hΘ : ∀ r p, Θ (r, !₂[p 0, p 1, 0]) = Ψ (r, p) := fun r p => by
    simp [Θ, hΨ]
  have hψ0 : ψ 0 (l 0) = i m := by
    rw [map_zero, ← h0]
    exact (h1 _ hm).2
  have h3 : ((0 : ℝ), l 0) ∈ W := by
    rw [map_zero, ← h0]
    exact (h1 _ hm).1
  have hΨ0 : Ψ 0 = m := by
    show κ (ψ 0 (l 0)) = m
    rw [hψ0, hκi m hmO]
  have hl' : Continuous fun q : ℝ × R3 => (q.1, l q.2) := by fun_prop
  have hψc : ∀ᶠ q in 𝓝 (0 : ℝ × R3), (q.1, l q.2) ∈ W ∧ ψ q.1 (l q.2) ∈ O := by
    have h4 : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => ψ p.1 p.2) (0, l 0) :=
      hψ.continuousOn.continuousAt (hW.mem_nhds h3)
    have h5 : ContinuousAt (fun q : ℝ × R3 => ψ q.1 (l q.2)) 0 :=
      ContinuousAt.comp (f := fun q : ℝ × R3 => (q.1, l q.2)) (x := 0) h4 hl'.continuousAt
    exact (hl'.continuousAt.eventually_mem (hW.mem_nhds h3)).and
      (h5.eventually_mem (hO.mem_nhds (by
        show ψ 0 (l 0) ∈ O
        rwa [hψ0])))
  have hΨs : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Ψ q := hψc.mono fun q ⟨h4, h5⟩ => by
    have h6 : ContMDiffAt 𝓘(ℝ, ℝ × R3) 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) ∞ (fun q : ℝ × R3 => (q.1, l q.2)) q :=
      ContDiff.contMDiff (by fun_prop) q
    exact contMDiffAt_iff_contDiffAt.1 ((hκ.contMDiffAt (hO.mem_nhds h5)).comp q
      ((hψ.contMDiffAt (hW.mem_nhds h4)).comp q h6))
  refine ⟨Θ, ?_, ?_, fun q hq a b hab => ?_, hψc.mono fun q hq => ?_, fun r p => ?_⟩
  · simp [Θ, hΨ0]
  · have h4 : Tendsto (fun q => (q.1, Ψ q)) (𝓝 (0 : ℝ × R3)) (𝓝 (0, (m : R3))) := by
      have := (continuous_fst.tendsto (0 : ℝ × R3)).prodMk_nhds
        hΨs.self_of_nhds.continuousAt.tendsto
      rwa [hΨ0] at this
    filter_upwards [hΨs, h4.eventually hV] with q h5 h6
    have h7 : ContDiffAt ℝ ∞ (fun q : ℝ × R3 => q.2 2) q :=
      ((EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffAt
    exact h5.add (h7.smul (ContDiffAt.comp q h6 (contDiffAt_fst.prodMk h5)))
  · have h4 : l !₂[a, b, 0] = φ q.1 q.2 := by
      rw [hl, hab]
      simp
    rw [show Θ (q.1, !₂[a, b, 0]) = Ψ (q.1, !₂[a, b, 0]) from by simp [Θ]]
    simp only [Ψ, h4]
    rw [(h1 q hq).2]
  · obtain ⟨h4, h5⟩ : (q.1, ψ q.1 (l q.2)) ∈ U ∧ φ q.1 (ψ q.1 (l q.2)) = l q.2 := h2 _ hq.1
    obtain ⟨m', hm'⟩ := (h.mem_range_iff _ h4).2 fun k => by
      rw [h5, hl]
      fin_cases k <;> simp
    have hm'O : i m' ∈ O := hm'.symm ▸ hq.2
    have h6 : Θ (q.1, !₂[q.2 0, q.2 1, 0]) = m' :=
      (hΘ _ _).trans ((congrArg κ hm'.symm).trans (hκi m' hm'O))
    simp only [h6]
    refine ⟨m'.2, hm'O, fun x => ?_⟩
    rw [← hl, ← h5, hm']
    exact ⟨fun hx => h.injOn _ hx.1 h4 hx.2, fun hx => hx ▸ ⟨h4, rfl⟩⟩
  · rw [hΘ]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- These coordinates are invertible if the vector field leaves the plane. -/
theorem IsFlatChart.det_ne_zero (h : IsFlatChart J₀ i φ U) {m : SkeinCount.thickening F}
    (hm : (0, i m) ∈ U) (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m) {Θ V : ℝ × R3 → R3}
    (hΘ0 : Θ 0 = m) (hΘ : ContDiffAt ℝ ∞ Θ 0)
    (hΘφ : ∀ᶠ q in 𝓝 (0 : ℝ × R3), ∃ h,
      φ q.1 (i ⟨Θ (q.1, !₂[q.2 0, q.2 1, 0]), h⟩) = ![(q.2 0 : ℂ), (q.2 1 : ℂ), 0])
    (hΘV : ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0])))
    (hV : (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ 0) (i m)
      (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (V (0, m)))) 2 ≠ 0) :
    (fderiv ℝ (fun p => Θ (0, p)) 0).det ≠ 0 := by
  have hΘd : DifferentiableAt ℝ (fun p : R3 => Θ (0, p)) 0 := (ContDiffAt.comp
    (f := fun p : R3 => ((0 : ℝ), p)) 0 hΘ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  have hD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ 0) (i m) := h.mdifferentiableAt hm
  let L : R3 →L[ℝ] R3 := fderiv ℝ (fun p => Θ (0, p)) 0
  let D : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ 0) (i m)
  let T : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  have h1 (x y : ℝ) : D (T (L !₂[x, y, 0])) = ![(x : ℂ), (y : ℂ), 0] := by
    have h2 : HasDerivAt (fun t : ℝ => t • (!₂[x, y, 0] : R3)) !₂[x, y, 0] 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (!₂[x, y, 0] : R3)
    have h3 : HasDerivAt (fun t : ℝ => Θ (0, t • (!₂[x, y, 0] : R3))) (L !₂[x, y, 0]) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := fun p : R3 => Θ (0, p)) 0 ?_ h2
      rw [zero_smul]
      exact hΘd.hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => (t : ℂ) • ![(x : ℂ), (y : ℂ), 0])
        ![(x : ℂ), (y : ℂ), 0] 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const ![(x : ℂ), (y : ℂ), 0]
    have h0 {m' : SkeinCount.thickening F} (hm' : (m' : R3) = Θ (0, (0 : ℝ) • !₂[x, y, 0])) :
        m' = m := Subtype.ext (hm'.trans (by rw [zero_smul]; exact hΘ0))
    obtain ⟨m', hm', -, h5⟩ := exists_mfderiv_eq_velocity_of_eq (E := Fin 3 → ℂ)
      (i := fun m => φ 0 (i m)) (g := fun t : ℝ => (t : ℂ) • ![(x : ℂ), (y : ℂ), 0])
      h3.differentiableAt (fun m' hm' => h0 hm' ▸ hD.comp m hi) (by
        have h9 : Tendsto (fun t : ℝ => ((0 : ℝ), t • (!₂[x, y, 0] : R3))) (𝓝 0) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by rw [zero_smul, Prod.zero_eq_mk])
        filter_upwards [h9.eventually hΘφ] with t ⟨h6, h7⟩
        have h8 : (!₂[(t • (!₂[x, y, 0] : R3)) 0, (t • (!₂[x, y, 0] : R3)) 1, 0] : R3) =
            t • !₂[x, y, 0] := by
          ext k
          fin_cases k <;> simp
        refine ⟨h8 ▸ h6, ?_⟩
        simp only [h8] at h7
        rw [h7]
        ext k
        fin_cases k <;> simp)
    obtain rfl := h0 hm'
    refine (congrArg (fun v => D (T v)) h3.deriv.symm).trans
      ((DFunLike.congr_fun (mfderiv_comp _ hD hi) _).symm.trans (h5.trans ?_))
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv.trans h4.hasFDerivAt.fderiv) (1 : ℝ)).trans
      (one_smul ℝ _)
  have h2 : L (EuclideanSpace.single 2 1) = V (0, m) := hΘ0 ▸ fderiv_single_two hΘV hΘd
  intro h0
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
  replace hp : L p = 0 := hp
  have h3 : p = !₂[p 0, p 1, 0] + p 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> simp
  have h4 : D (T (L p)) = ![(p 0 : ℂ), (p 1 : ℂ), 0] + p 2 • D (T (V (0, m))) := by
    rw [← h2, ← h1, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add, ← h3]
  rw [hp, map_zero, map_zero] at h4
  have h5 : p 2 = 0 := by
    have h6 : 0 = 0 + p 2 • D (T (V (0, m))) 2 := congrFun h4 2
    rw [zero_add] at h6
    exact (smul_eq_zero.1 h6.symm).resolve_right hV
  rw [h5, zero_smul, add_zero] at h4
  refine hp0 ?_
  ext k
  fin_cases k
  exacts [Complex.ofReal_eq_zero.1 (congrFun h4 0).symm, Complex.ofReal_eq_zero.1
    (congrFun h4 1).symm, h5]

end BareCurves
