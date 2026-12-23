/-
A sheet flow run backwards.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Reverse
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetOrbits
import Canon.Manifold.Orientation

/-!
# Reversal of a sheet flow

The opposite field with the opposite height is a sheet flow for the opposite sign and the opposite
orientation: at each saddle the first two coordinates are exchanged.  It has the same regular
points.

## Main definitions

* `Canon.Sutured.SheetFlow.reverse`

## Main results

* `Canon.Sutured.SheetFlow.regular_reverse`
* `Canon.Sutured.SheetFlow.exists_rim_forward`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The exchange of the first two coordinates. -/
def swapPlane : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 0,
        EuclideanSpace.proj 2]))
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 0,
        EuclideanSpace.proj 2]))
    (fun y => by ext l; fin_cases l <;> simp)
    (fun y => by ext l; fin_cases l <;> simp)

@[simp] theorem swapPlane_zero (y : E3) : swapPlane y 0 = y 1 := by simp [swapPlane]

@[simp] theorem swapPlane_one (y : E3) : swapPlane y 1 = y 0 := by simp [swapPlane]

@[simp] theorem swapPlane_two (y : E3) : swapPlane y 2 = y 2 := by simp [swapPlane]

namespace SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate along the opposite field is opposite. -/
theorem rateAlong_neg_field (X : N → E3) (u : N → ℝ) (x : N) :
    rateAlong (fun y => -X y) u x = -rateAlong X u x := by
  let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show L (-X x) = -L (X x)
  exact map_neg _ _

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a chart followed by the exchange. -/
theorem mfderiv_swapPlane {e : OpenPartialHomeomorph N E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {q : N} (hq : q ∈ e.source)
    (v : TangentSpace (𝓡 3) q) :
    mfderiv (𝓡 3) (𝓡 3) (e.transHomeomorph swapPlane.toHomeomorph) q v =
      swapPlane (mfderiv (𝓡 3) (𝓡 3) e q v) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have h2 : mfderiv (𝓡 3) (𝓡 3) (swapPlane ∘ e) q v =
      mfderiv (𝓡 3) (𝓡 3) swapPlane (e q) (mfderiv (𝓡 3) (𝓡 3) e q v) :=
    mfderiv_comp_apply q swapPlane.differentiableAt.mdifferentiableAt h1 v
  rw [mfderiv_eq_fderiv (f := swapPlane), swapPlane.fderiv] at h2
  exact h2

/-- The sheet flow run backwards. -/
def reverse [T2Space N] [CompactSpace N] (G : SheetFlow o h s φ)
    (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) :
    SheetFlow (-o) h (fun x => -s x) φ where
  field x := -G.field x
  height x := -G.height x
  size := G.size
  saddle := G.saddle
  chart z := (G.chart z).transHomeomorph swapPlane.toHomeomorph
  contMDiff_field := G.contMDiff_field.neg_section
  contMDiff_height := G.contMDiff_height.neg
  tangent x hx hx1 := by
    rw [rateAlong_neg_field, G.tangent x hx hx1, neg_zero]
  rate_rim := by
    obtain ⟨c, hc, hr⟩ := G.rate_rim
    refine ⟨c, hc, fun x hx hx1 => ⟨(hr x hx hx1).1, ?_⟩⟩
    rw [rateAlong_neg_field, (hr x hx hx1).2]
    ring
  rate_sign x hx hx1 hs :=
    (G.rate_sign x hx hx1 (neg_eq_zero.1 hs)).trans_eq (rate_neg (hsd x)).symm
  height_rim x hx hx1 := by
    obtain ⟨h1, h2⟩ := G.height_rim x hx hx1
    refine ⟨?_, by simpa using h2⟩
    simp only [neg_pos]
    exact ⟨fun hn => lt_of_le_of_ne (not_lt.1 fun hp => (h1.2 hp).not_gt hn)
        fun e => hn.ne (h2.2 e),
      fun hn => lt_of_le_of_ne (not_lt.1 fun hp => (h1.1 hp).not_gt hn)
        fun e => hn.ne (h2.1 e)⟩
  increases x hx hx1 hz := (G.increases x hx hx1 hz).trans_eq
    (rate_neg (G.contMDiff_height x |>.mdifferentiableAt (by simp))).symm
  injective := G.injective
  saddle_mem z := ⟨(G.saddle_mem z).1, (G.saddle_mem z).2.1, by simp [(G.saddle_mem z).2.2]⟩
  chart_mem z := by
    obtain ⟨he, hz, h0⟩ := G.chart_mem z
    refine ⟨((G.chart z).transHomeomorph swapPlane.toHomeomorph).mem_maximalAtlas_of_contMDiffOn
      (swapPlane.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
        swapPlane.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy), hz, ?_⟩
    show swapPlane (G.chart z (G.saddle z)) = 0
    rw [h0, map_zero]
  chart_positive z := by
    obtain ⟨b, hb, hbo⟩ := G.chart_positive z
    obtain ⟨he, hz, -⟩ := G.chart_mem z
    let ε := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    let c := b.reindex ε
    let c' := c.reindex (Equiv.swap 0 1)
    refine ⟨c'.reindex ε.symm, fun k => ?_, ?_⟩
    · rw [mfderiv_swapPlane he hz, show c'.reindex ε.symm k = c' (ε k) from
        Basis.reindex_apply _ _ _, Basis.reindex_apply, Equiv.symm_swap]
      rw [show c (Equiv.swap 0 1 (ε k)) = b (ε.symm (Equiv.swap 0 1 (ε k))) from
        Basis.reindex_apply _ _ _, hb]
      change swapPlane (EuclideanSpace.single (ε (ε.symm (Equiv.swap 0 1 (ε k)))) (1 : ℝ)) =
        (EuclideanSpace.single (ε k) (1 : ℝ) : E3)
      rw [Equiv.apply_symm_apply]
      generalize ε k = j
      ext l
      fin_cases j <;> fin_cases l <;> simp [Equiv.swap_apply_def]
    · show _ = -o.toFun (G.saddle z)
      rw [← hbo]
      have h1 : b.det (c'.reindex ε.symm) = c.det c' := by
        rw [Basis.det_reindex b c' ε]
        congr 1
        funext k
        simp [c']
      have h2 : c.det c' = -1 := by
        rw [show (c' : Fin 3 → _) = c ∘ (Equiv.swap (0 : Fin 3) 1) from
          funext fun k => by rw [Basis.reindex_apply, Equiv.symm_swap]; rfl,
          c.det.map_perm, c.det_self]
        simp
      refine (Basis.orientation_ne_iff_eq_neg b _).1 fun heq => ?_
      have h3 := (Basis.orientation_eq_iff_det_pos b (c'.reindex ε.symm)).1 heq.symm
      rw [h1, h2] at h3
      linarith
  chart_sheet z q hq := by
    obtain ⟨h1, h2, h3⟩ := G.chart_sheet z q hq
    refine ⟨h1, ?_, ?_⟩
    · show φ q = 1 ↔ swapPlane (G.chart z q) 2 = 0
      rw [swapPlane_two]
      exact h2
    · show 0 < (φ q).im ↔ 0 < swapPlane (G.chart z q) 2
      rw [swapPlane_two]
      exact h3
  chart_field z q hq hq1 := by
    refine (mfderiv_swapPlane (G.chart_mem z).1 hq _).trans ?_
    let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) (G.chart z) q
    have hL : L (G.field q) = WithLp.toLp 2 ![G.chart z q 0, -(G.chart z q 1), 0] :=
      G.chart_field z q hq hq1
    show swapPlane (L (-G.field q)) =
      WithLp.toLp 2 ![swapPlane (G.chart z q) 0, -(swapPlane (G.chart z q) 1), 0]
    rw [map_neg, hL]
    ext l
    fin_cases l <;> simp
  no_connection z z' q hq hq1 := by
    rw [unstableIn_neg, stableIn_neg] at hq
    have h1 := G.no_connection z' z q ⟨hq.2, hq.1⟩ hq1
    obtain ⟨⟨γ, hγ, -, hγ0, hl⟩, -⟩ := hq
    have hz : Tendsto γ atTop (𝓝 (G.saddle z)) := hl
    refine h1.trans ?_
    obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
    have hconst : ∀ t ∈ Ici (0 : ℝ), γ t = G.saddle z' := fun t ht => by
      rw [eq_flow_Ici G.contMDiff_field hθ hγ ht, hγ0.trans h1]
      exact hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z').2.2 t
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hconst t ht).symm)) hz

variable [T2Space N] [CompactSpace N] (G : SheetFlow o h s φ)
  (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s)

/-- The regular points are the same backwards. -/
theorem regular_reverse : (G.reverse hsd).regular = G.regular := by
  simp only [regular, reverse, unstableIn_neg, stableIn_neg]
  simp only [union_comm (stableIn h G.field _)]

end SheetFlow

namespace SheetFlow

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N} (G : SheetFlow o P.height s φ)

/-- A point of the open sheet on no arc into a saddle meets the rim forwards, where `0 < s`. -/
theorem exists_rim_forward (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) {x : N} (hx : 0 < P.height x) (hx1 : φ x = 1)
    (hno : ∀ z, x ∉ stableIn P.height G.field (G.saddle z)) :
    ∃ T > 0, P.height (θ T x) = 0 ∧ φ (θ T x) = 1 ∧ 0 < s (θ T x) ∧
      ∀ u ∈ Ico 0 T, 0 < P.height (θ u x) := by
  obtain ⟨T, hT, h0, h1, hsT, hin⟩ :=
    (G.reverse (hs.mdifferentiable (by simp))).exists_rim_backward hφ hs.neg hθ.reverse hx hx1
      fun z => by
        show x ∉ unstableIn P.height (fun y => -G.field y) (G.saddle z)
        rw [unstableIn_neg]
        exact hno z
  exact ⟨-T, neg_pos.2 hT, h0, h1, neg_neg_iff_pos.1 hsT, fun u hu => by
    simpa using hin (-u) ⟨by linarith [hu.2], neg_nonpos.2 hu.1⟩⟩

end SheetFlow

end Canon.Sutured

end
