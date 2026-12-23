/-
The round circles of a disc in a surface.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Round circles in a disc of a surface

The image under a disc of a round circle of unit radius is a smoothly embedded circle, two such
circles whose centres are at distance one are transverse, and removing the closed disc of such a
circle from a connected open set that contains it leaves the set connected.

## Main results

* `FloerAnalysis.BP.discCircle`: the circle.
* `FloerAnalysis.BP.IsDisc.isSmoothEmbedding_discCircle`: it is smoothly embedded.
* `FloerAnalysis.BP.IsDisc.transverse_discCircle`: two of them are transverse.
* `FloerAnalysis.BP.IsDisc.isPreconnected_diff_image_closedBall`: the complement stays connected.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.BP

/-- A real linear map of the plane multiplies the area spanned by two vectors by its
determinant. -/
theorem im_conj_map_mul_map (L : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    (conj (L x) * L y).im = L.det * (conj x * y).im := by
  have h : ∀ v : ℂ, L v = v.re • L 1 + v.im • L Complex.I := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [h x, h y, det_eq_im_conj_mul]
  simp only [map_add, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The image under `ψ` of the circle of radius one about `c`. -/
def discCircle {S : Type*} (ψ : ℂ → S) (c : ℂ) (u : Circle) : S :=
  ψ (c + u)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {ψ : ℂ → S} {O : Set ℂ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The circle is the image of the sphere about its centre. -/
theorem range_discCircle (ψ : ℂ → S) (c : ℂ) : range (discCircle ψ c) = ψ '' sphere c 1 := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c + u, by simp [Circle.norm_coe], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z - c, ?_⟩, ?_⟩
    · simpa [Submonoid.unitSphere, ← dist_eq_norm] using hz
    · simp [discCircle]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The velocity of a round circle of a disc. -/
theorem IsDisc.velocity_discCircle (h : IsDisc ψ O) {c : ℂ} {u : Circle} (hu : c + u ∈ O) :
    HeegaardFloer.velocity (discCircle ψ c) u =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (c + u) : ℂ →L[ℝ] ℂ) ((u : ℂ) * Complex.I) := by
  have hγ : HasDerivAt (fun θ : ℝ => c + ((u * Circle.exp θ : Circle) : ℂ))
      ((u : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simpa using (h1.const_mul (u : ℂ)).const_add c
  have hd := (h.mdifferentiableAt hu).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id,
    id_comp] at hd
  have hd' := (hd.hasFDerivAt Filter.univ_mem).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  exact hd'.deriv

/-- A round circle of unit radius in the domain of a disc gives a smoothly embedded circle. -/
theorem IsDisc.isSmoothEmbedding_discCircle [T2Space S] (h : IsDisc ψ O) {c : ℂ}
    (hc : sphere c 1 ⊆ O) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (discCircle ψ c) := by
  have hmem : ∀ u : Circle, c + u ∈ O := fun u => hc (by simp [Circle.norm_coe])
  have hmap : ∀ t : ℝ, c + Complex.exp (t * Complex.I) ∈ O := fun t => by
    simpa using hmem (Circle.exp t)
  have hin : ContDiff ℝ ∞ fun t : ℝ => c + Complex.exp (t * Complex.I) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => ψ (c + Complex.exp (t * Complex.I)) :=
    fun t => (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hmap t))).comp t hin.contMDiff.contMDiffAt
  have he := Manifold.isSmoothEmbedding_circleDescent (γ := discCircle ψ c ∘ Circle.exp)
    (n := ∞) (by simp) (by simpa [discCircle, Function.comp_def, Circle.coe_exp] using hγ)
    (Circle.periodic_exp.comp _) (fun t => ?_) fun s t hst => ?_
  · rwa [Manifold.circleDescent_comp_exp] at he
  · have h1 : HasDerivAt (fun t : ℝ => c + Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_add c
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (ψ ∘ fun t : ℝ => c + Complex.exp (t * Complex.I)) t =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (c + Complex.exp (t * Complex.I))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => c + Complex.exp (t * Complex.I)) t) :=
      mfderiv_comp t (h.mdifferentiableAt (hmap t))
        ((hin.differentiable (by simp) t).mdifferentiableAt)
    intro h0
    rw [show discCircle ψ c ∘ Circle.exp = ψ ∘ fun t : ℝ => c + Complex.exp (t * Complex.I) from
      funext fun t => by simp [discCircle, Circle.coe_exp], h2, mfderiv_eq_fderiv,
      h1.hasFDerivAt.fderiv] at h0
    have h3 := DFunLike.congr_fun h0 (1 : ℝ)
    have h4 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (c + Complex.exp (t * Complex.I)) : ℂ →L[ℝ] ℂ)
        (Complex.exp (t * Complex.I) * Complex.I) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (c + Complex.exp (t * Complex.I)) : ℂ →L[ℝ] ℂ) 0 := by
      rw [map_zero]
      refine Eq.trans ?_ h3
      show _ = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (c + Complex.exp (t * Complex.I)) : ℂ →L[ℝ] ℂ)
        ((1 : ℝ) • (Complex.exp (t * Complex.I) * Complex.I))
      rw [one_smul]
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
      ((bijective_of_det_ne_zero (h.det_pos _ (hmap t)).ne').1 h4)
  · have h1 : Circle.exp s = Circle.exp t :=
      Subtype.ext (add_left_cancel (h.injOn (hmem _) (hmem _) hst))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    exact ⟨m, by linarith⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Two round circles of a disc whose centres are at distance one are transverse. -/
theorem IsDisc.transverse_discCircle (h : IsDisc ψ O) {c c' : ℂ} (hc : sphere c 1 ⊆ O)
    (hc' : sphere c' 1 ⊆ O) (hcc : ‖c - c'‖ = 1) {u v : Circle}
    (huv : discCircle ψ c u = discCircle ψ c' v) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (discCircle ψ c) u) *
      HeegaardFloer.velocity (discCircle ψ c') v).im ≠ 0 := by
  have hu : c + u ∈ O := hc (by simp [Circle.norm_coe])
  have hv : c' + v ∈ O := hc' (by simp [Circle.norm_coe])
  have he : c + u = c' + v := h.injOn hu hv huv
  rw [h.velocity_discCircle hu, h.velocity_discCircle hv, ← he]
  refine fun hzero => mul_ne_zero (h.det_pos _ hu).ne' (fun h0 => ?_)
    ((im_conj_map_mul_map (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (c + u) : ℂ →L[ℝ] ℂ)
      ((u : ℂ) * Complex.I) ((v : ℂ) * Complex.I)).symm.trans hzero)
  have e : conj ((u : ℂ) * Complex.I) * ((v : ℂ) * Complex.I) = conj (u : ℂ) * v := by
    rw [map_mul, Complex.conj_I]
    linear_combination -((conj (u : ℂ)) * v) * Complex.I_mul_I
  rw [e] at h0
  have hd : c - c' = (v : ℂ) - u := by linear_combination he
  have h1 : Complex.normSq (conj (u : ℂ) * v) = 1 := by
    simp [Complex.normSq_eq_norm_sq, Circle.norm_coe]
  have h2 : (conj (u : ℂ) * v).re ^ 2 = 1 := by
    rw [Complex.normSq_apply, h0] at h1
    linarith
  have h3 : ‖(v : ℂ) - u‖ ^ 2 = 2 - 2 * (conj (u : ℂ) * v).re := by
    have hu1 := Circle.norm_coe u
    have hv1 := Circle.norm_coe v
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hu1, hv1]
    simp [Complex.mul_re]
    ring
  rw [← hd, hcc] at h3
  nlinarith

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The open annulus between two circles about a point is connected. -/
theorem isPreconnected_ball_diff_closedBall (c : ℂ) {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (ball c R \ closedBall c r) := by
  have h : ball c R \ closedBall c r =
      (fun x : ℝ × ℝ => c + (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)) ''
        (Ioo r R ×ˢ univ) := by
    ext w
    simp only [mem_sdiff, mem_ball, mem_closedBall, not_le, dist_eq_norm]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖w - c‖, Complex.arg (w - c)), ⟨⟨h2, h1⟩, mem_univ _⟩, ?_⟩
      simp only
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨x, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr.trans h1.le), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨h2, h1⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A connected open set stays connected without a closed subset that has inside the set an open
neighbourhood with connected rest. -/
theorem isPreconnected_diff_of_neighbourhood {U K N : Set S} (hU : IsPreconnected U)
    (hK : IsClosed K) (hN : IsOpen N) (hKN : K ⊆ N) (hNU : N ⊆ U)
    (hNK : IsPreconnected (N \ K)) : IsPreconnected (U \ K) := by
  have key : ∀ A B : Set S, IsOpen A → IsOpen B → U \ K ⊆ A ∪ B → N \ K ⊆ A →
      ((U \ K) ∩ (A ∩ B)) = ∅ → (U \ K) ∩ A ≠ ∅ ∨ K.Nonempty → (U \ K) ∩ B = ∅ := by
    intro A B hA hB hcov hNA hAB hne
    by_contra hB'
    have hU1 : U ⊆ (A \ K ∪ N) ∪ (B \ K) := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hKN hxK))
      · rcases hcov ⟨hx, hxK⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, hxK⟩)
        · exact Or.inr ⟨h, hxK⟩
    obtain ⟨x, ⟨hxU, hxK⟩, hxB⟩ := nonempty_iff_ne_empty.2 hB'
    have hA' : (U ∩ (A \ K ∪ N)).Nonempty := by
      rcases hne with h | ⟨y, hy⟩
      · obtain ⟨y, ⟨hyU, hyK⟩, hyA⟩ := nonempty_iff_ne_empty.2 h
        exact ⟨y, hyU, Or.inl ⟨hyA, hyK⟩⟩
      · exact ⟨y, hNU (hKN hy), Or.inr (hKN hy)⟩
    obtain ⟨y, hyU, hy1, hy2⟩ := hU _ _ ((hA.sdiff hK).union hN) (hB.sdiff hK) hU1 hA'
      ⟨x, hxU, hxB, hxK⟩
    have hyA : y ∈ A := by
      rcases hy1 with h | h
      · exact h.1
      · exact hNA ⟨h, hy2.2⟩
    exact notMem_empty y (hAB ▸ ⟨⟨hyU, hy2.2⟩, hyA, hy2.1⟩)
  intro A B hA hB hcov hAne hBne
  rw [nonempty_iff_ne_empty]
  intro hAB
  by_cases hsub : N \ K ⊆ A
  · exact hBne.ne_empty (key A B hA hB hcov hsub hAB (Or.inl hAne.ne_empty))
  · have hsubB : N \ K ⊆ B := by
      intro x hx
      by_contra hxB
      obtain ⟨y, hy, hyA⟩ := not_subset.1 hsub
      have hyB : y ∈ B := (hcov ⟨hNU hy.1, hy.2⟩).resolve_left hyA
      have hxA : x ∈ A := (hcov ⟨hNU hx.1, hx.2⟩).resolve_right hxB
      obtain ⟨w, hw, hwAB⟩ := hNK A B hA hB (fun v hv => hcov ⟨hNU hv.1, hv.2⟩)
        ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
      exact notMem_empty w (hAB ▸ ⟨⟨hNU hw.1, hw.2⟩, hwAB⟩)
    exact hAne.ne_empty (key B A hB hA (union_comm A B ▸ hcov) hsubB
      (by rwa [inter_comm B A]) (Or.inl hBne.ne_empty))

/-- Removing the closed disc of a round circle from a connected open set that contains a larger
disc leaves the set connected. -/
theorem IsDisc.isPreconnected_diff_image_closedBall [T2Space S] (h : IsDisc ψ O) {c : ℂ}
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hc : ball c R ⊆ O) {U : Set S}
    (hU : IsPreconnected U) (hψU : ψ '' ball c R ⊆ U) :
    IsPreconnected (U \ ψ '' closedBall c r) := by
  have hb : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  refine isPreconnected_diff_of_neighbourhood hU
    (((isCompact_closedBall c r).image_of_continuousOn
      (h.contMDiffOn.continuousOn.mono (hb.trans hc))).isClosed)
    (h.isOpen_image isOpen_ball hc) (image_mono hb) hψU ?_
  rw [← (h.injOn.mono hc).image_sdiff_subset hb]
  exact (isPreconnected_ball_diff_closedBall c hr).image _
    (h.contMDiffOn.continuousOn.mono (sdiff_subset.trans hc))

end FloerAnalysis.BP
