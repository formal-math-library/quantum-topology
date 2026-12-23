/-
The bootstrap for edge families: a gradient bound gives bounds on all derivatives up to the edge.
-/
import Canon.Lemmas.FloerAnalysis.REG.Prolongation
import Canon.Lemmas.FloerAnalysis.REG.TangentialDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Bootstrap up to the edge

If the solutions of an edge family have bounded gradient, then they are smooth up to the edge and
all their derivatives are bounded on smaller rectangles, independently of the index.  The proof
is an induction on the order over all edge families at once: the `t`-derivative extends
continuously to the closed rectangle and, together with the solution, forms an edge family again.
-/

open Set Filter
open scoped ContDiff Topology

namespace FloerAnalysis

universe uι uE uW

/-- A map that is differentiable on the open rectangle with bounded gradient agrees there with a
continuous map of the whole plane, whose values on the closed rectangle obey the bounds of the
original. -/
theorem exists_continuous_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ × ℝ → F} {L C : ℝ}
    (hd : DifferentiableOn ℝ f (openRect a b))
    (hL : ∀ z ∈ openRect a b, ‖fderiv ℝ f z‖ ≤ L) (hC : ∀ z ∈ openRect a b, ‖f z‖ ≤ C) :
    ∃ g : ℝ × ℝ → F, Continuous g ∧ EqOn g f (openRect a b) ∧
      ∀ z ∈ closedRect a b, ‖g z‖ ≤ C := by
  have hlip : LipschitzOnWith L.toNNReal f (openRect a b) := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun z hz => hd.differentiableAt (isOpen_openRect.mem_nhds hz)) (fun z hz => ?_)
      convex_openRect
    exact_mod_cast ((hL z hz).trans (Real.le_coe_toNNReal L))
  obtain ⟨g, hg, hgf⟩ := hlip.extend_finite_dimension
  refine ⟨g, hg.continuous, hgf.symm, fun z hz => ?_⟩
  rw [← closure_openRect ha hb] at hz
  refine le_on_closure (fun w hw => ?_) hg.continuous.norm.continuousOn continuousOn_const hz
  rw [← hgf hw]
  exact hC w hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map of the plane with the values `p.1` and `p.2` at the two unit vectors. -/
noncomputable def planeMap : E × E →L[ℝ] (ℝ × ℝ →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.fst ℝ E E) +
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ E E)

theorem planeMap_apply (p : E × E) (z : ℝ × ℝ) : planeMap p z = z.1 • p.1 + z.2 • p.2 := by
  simp [planeMap]

/-- A linear map of the plane is given by its values at the two unit vectors. -/
theorem planeMap_apply_eq (T : ℝ × ℝ →L[ℝ] E) : planeMap (T (1, 0), T (0, 1)) = T := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [planeMap_apply, ← map_smul, ← map_smul, ← map_add]
  simp

namespace IsEdgeFamily

variable {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : E →L[ℝ] W} {O : Set E}
  {a b : ℝ} {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E}
  {u : ι → ℝ × ℝ → E}

/-- The derivative in `s` that the equation gives from a value `v` of the derivative in `t`. -/
theorem hasFDerivWithinAt_closedRect (h : IsEdgeFamily P O a b A B u) {i : ι} {v : ℝ × ℝ → E}
    (hv : ContinuousOn v (closedRect a b))
    (hv' : ∀ z ∈ openRect a b, v z = dirDeriv (0, 1) (u i) z) {z : ℝ × ℝ}
    (hz : z ∈ closedRect a b) :
    HasFDerivWithinAt (u i) (planeMap (B i (z, u i z) - A i (z, u i z) (v z), v z))
      (closedRect a b) z := by
  have hpair : ContinuousOn (fun w => (w, u i w)) (closedRect a b) :=
    continuousOn_id.prodMk (h.continuousOn i)
  have hmaps : MapsTo (fun w => (w, u i w)) (closedRect a b) (closedRect a b ×ˢ O) :=
    fun w hw => ⟨hw, h.mapsTo i hw⟩
  set G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E) := fun w =>
    planeMap (B i (w, u i w) - A i (w, u i w) (v w), v w) with hG
  have hGc : ContinuousOn G (closedRect a b) :=
    planeMap.continuous.comp_continuousOn
      ((((h.inhom.1 i).continuousOn.comp hpair hmaps).sub
        (((h.coeff.1 i).continuousOn.comp hpair hmaps).clm_apply hv)).prodMk hv)
  have hfd : ∀ w ∈ openRect a b, fderiv ℝ (u i) w = G w := fun w hw => by
    have h1 : dirDeriv (1, 0) (u i) w = B i (w, u i w) - A i (w, u i w) (v w) := by
      rw [hv' w hw, eq_sub_iff_add_eq]
      exact h.equation i w hw
    simp only [hG]
    rw [← h1, hv' w hw]
    exact (planeMap_apply_eq _).symm
  rw [← closure_openRect h.pos_left h.pos_right]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv ((h.contDiffOn i).differentiableOn (by simp))
    convex_openRect isOpen_openRect (fun w hw => ?_) ?_
  · rw [closure_openRect h.pos_left h.pos_right] at hw
    exact ((h.continuousOn i) w hw).mono openRect_subset_closedRect
  · have ht : Tendsto G (𝓝[openRect a b] z) (𝓝 (G z)) :=
      ((hGc z hz).mono openRect_subset_closedRect).tendsto
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hfd w hw).symm

end IsEdgeFamily

/-- The bootstrap to a finite order, for all edge families at once. -/
theorem IsEdgeFamily.hasUniformDerivBounds_nat (k : ℕ) :
    ∀ {ι : Type uι} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [FiniteDimensional ℝ W] {P : E →L[ℝ] W} {O : Set E} {a b : ℝ}
      {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E},
      IsEdgeFamily P O a b A B u → ∀ L : ℝ,
      (∀ i, ∀ z ∈ openRect a b, ‖fderiv ℝ (u i) z‖ ≤ L) → ∀ a' b' : ℝ,
      0 < a' → a' < a → 0 < b' → b' < b →
      HasUniformDerivBounds (k : ℕ∞) u (closedRect a' b') := by
  induction k with
  | zero =>
    intro ι E _ _ _ W _ _ _ P O a b A B u h L _ a' b' ha₀ ha hb₀ hb
    refine ⟨fun i => ?_, fun m hm => ?_⟩
    · exact contDiffOn_zero.2 ((h.continuousOn i).mono (closedRect_mono ha.le hb.le))
    · obtain rfl : m = 0 := by
        have : m ≤ 0 := by exact_mod_cast hm
        omega
      obtain ⟨C, -, hC⟩ := h.exists_norm_le
      refine ⟨C, fun i x hx => ?_⟩
      rw [norm_iteratedFDerivWithin_zero]
      exact hC i x (closedRect_mono ha.le hb.le hx)
  | succ k ih =>
    intro ι E _ _ _ W _ _ _ P O a b A B u h L hL a' b' ha₀ ha hb₀ hb
    obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha
    obtain ⟨b₁, hb₁, hb₁'⟩ := exists_between hb
    obtain ⟨L', hL'⟩ := h.exists_partialT_gradient_bound hL ha₁'
      (hb₀.trans hb₁) hb₁'
    have h₁ := h.mono (ha₀.trans ha₁) ha₁'.le (hb₀.trans hb₁) hb₁'.le
    have hsub₁ : openRect a₁ b₁ ⊆ openRect a b := openRect_mono ha₁'.le hb₁'.le
    have hd : ∀ i, DifferentiableOn ℝ (dirDeriv (0, 1) (u i)) (openRect a₁ b₁) := fun i z hz =>
      ((contDiffAt_dirDeriv (m := 1)
        ((h₁.contDiffOn i).contDiffAt (isOpen_openRect.mem_nhds hz))
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).differentiableWithinAt
    have hv0 : ∀ i, ∀ z ∈ openRect a₁ b₁, ‖dirDeriv (0, 1) (u i) z‖ ≤ |L| := fun i z hz => by
      refine le_trans ?_ ((hL i z (hsub₁ hz)).trans (le_abs_self L))
      have h2 := (fderiv ℝ (u i) z).le_opNorm ((0 : ℝ), (1 : ℝ))
      simpa [dirDeriv, Prod.norm_def] using h2
    choose v hvc hveq hvb using fun i =>
      exists_continuous_extension (ha₀.trans ha₁) (hb₀.trans hb₁) (hd i) (hL' i) (hv0 i)
    have hU := h₁.prolong (v := v) (R := |L| + 1) (fun i => (hvc i).continuousOn)
      (fun i z hz => hveq i hz)
      (fun i z hz => (hvb i z hz).trans_lt (by linarith))
    have hUL : ∀ i, ∀ z ∈ openRect a₁ b₁, ‖fderiv ℝ (fun w => (u i w, v i w)) z‖ ≤ max L L' := by
      intro i z hz
      have hnhd := isOpen_openRect.mem_nhds hz
      have hu1 : DifferentiableAt ℝ (u i) z :=
        ((h₁.contDiffOn i).differentiableOn (by simp)).differentiableAt hnhd
      have hv1 : DifferentiableAt ℝ (dirDeriv (0, 1) (u i)) z := (hd i).differentiableAt hnhd
      have hev : (fun w => (u i w, v i w)) =ᶠ[𝓝 z] fun w => (u i w, dirDeriv (0, 1) (u i) w) := by
        filter_upwards [hnhd] with w hw
        rw [hveq i hw]
      rw [hev.fderiv_eq, hu1.fderiv_prodMk hv1, ContinuousLinearMap.opNorm_prod, Prod.norm_mk]
      exact max_le_max (hL i z (hsub₁ hz)) (hL' i z hz)
    have hbd := ih hU (max L L') hUL a' b' ha₀ ha₁ hb₀ hb₁
    have hs := uniqueDiffOn_closedRect ha₀ hb₀
    have hu : HasUniformDerivBounds (k : ℕ∞) u (closedRect a' b') :=
      hbd.clm_comp (ContinuousLinearMap.fst ℝ E E) hs
    have hv : HasUniformDerivBounds (k : ℕ∞) v (closedRect a' b') :=
      hbd.clm_comp (ContinuousLinearMap.snd ℝ E E) hs
    have hid : HasUniformDerivBounds (k : ℕ∞) (fun (_ : ι) (z : ℝ × ℝ) => z) (closedRect a' b') :=
      HasUniformDerivBounds.of_clm (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        isCompact_closedRect.isBounded hs
    have hpair := hid.prodMk hu hs
    have hmaps : ∀ i, MapsTo (fun z => (z, u i z)) (closedRect a' b') (closedRect a b ×ˢ O) :=
      fun i z hz => ⟨closedRect_mono ha.le hb.le hz,
        h.mapsTo i (closedRect_mono ha.le hb.le hz)⟩
    have hB := (h.inhom.of_le le_top).comp hpair h.uniqueDiffOn hs hmaps
    have hA := (h.coeff.of_le le_top).comp hpair h.uniqueDiffOn hs hmaps
    have hG := ((hB.sub (hA.clm_apply hv hs) hs).prodMk hv hs).clm_comp planeMap hs
    have hder : ∀ i, ∀ z ∈ closedRect a' b', HasFDerivWithinAt (u i)
        (planeMap (B i (z, u i z) - A i (z, u i z) (v i z), v i z)) (closedRect a' b') z :=
      fun i z hz => (h₁.hasFDerivWithinAt_closedRect (hvc i).continuousOn
        (fun w hw => hveq i hw) (closedRect_mono ha₁.le hb₁.le hz)).mono
          (closedRect_mono ha₁.le hb₁.le)
    have hfd : ∀ i, EqOn (fderivWithin ℝ (u i) (closedRect a' b'))
        (fun z => planeMap (B i (z, u i z) - A i (z, u i z) (v i z), v i z))
        (closedRect a' b') := fun i z hz => (hder i z hz).fderivWithin (hs z hz)
    obtain ⟨C, -, hC⟩ := h.exists_norm_le
    have hsucc := HasUniformDerivBounds.of_fderivWithin hs
      (fun i x hx => hC i x (closedRect_mono ha.le hb.le hx))
      (fun i x hx => (hder i x hx).differentiableWithinAt) (hG.congr hfd)
    exact_mod_cast hsucc

/-- Bootstrap: an edge family with bounded gradient is smooth up to the edge, with bounds on all
derivatives on smaller rectangles that do not depend on the index. -/
theorem IsEdgeFamily.hasUniformDerivBounds {ι : Type uι} {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W : Type uW} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {P : E →L[ℝ] W} {O : Set E} {a b : ℝ}
    {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E}
    (h : IsEdgeFamily P O a b A B u) {L : ℝ}
    (hL : ∀ i, ∀ z ∈ openRect a b, ‖fderiv ℝ (u i) z‖ ≤ L) {a' b' : ℝ} (ha₀ : 0 < a')
    (ha : a' < a) (hb₀ : 0 < b') (hb : b' < b) :
    HasUniformDerivBounds ⊤ u (closedRect a' b') := by
  refine ⟨fun i => contDiffOn_infty.2 fun n => ?_, fun k _ => ?_⟩
  · exact_mod_cast (hasUniformDerivBounds_nat n h L hL a' b' ha₀ ha hb₀ hb).1 i
  · exact (hasUniformDerivBounds_nat k h L hL a' b' ha₀ ha hb₀ hb).2 k le_rfl

end FloerAnalysis
