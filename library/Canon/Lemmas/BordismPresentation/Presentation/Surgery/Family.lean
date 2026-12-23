/-
Critical points and their up discs in a family of functions near a Morse member.
-/
import Canon.Lemmas.Bordism.MorseExistence
import Canon.Lemmas.BordismPresentation.Generation.Morse.Existence
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.FamilyChart
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Families near a Morse function

In a family `K : P → M → ℝ`, smooth in both variables, a non-degenerate critical point of a
member moves smoothly with the parameter, and so do up discs at it, with one radius and one
constant of growth for all nearby parameters.  Hence the index stays.  On a compact manifold the
nearby members have exactly the moved critical points.

## Main results

* `BordismPresentation.Surgery.exists_criticalPoint_family`: the critical point follows.
* `BordismPresentation.Surgery.exists_upDisc_family`: up discs follow, uniformly.
* `BordismPresentation.Surgery.eventually_hasIndexAt`: the index stays.
* `BordismPresentation.Surgery.exists_criticalPoints_family`: all critical points follow.
* `BordismPresentation.exists_bumps`: bumps at finitely many interior points.
* `BordismPresentation.IsMorseFunctionOn.exists_criticalPoints_family`: on a bordism the members
  near a Morse function, adapted to the same collars, are Morse functions with the moved points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BordismPresentation.Surgery

section Calculus

/-- A function of one variable whose derivative vanishes at `0` and whose second derivative is at
least `K` on the unit interval grows there by at least `K / 2`. -/
theorem add_half_le_of_le_deriv {h h₁ h₂ : ℝ → ℝ} {K : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt h (h₁ s) s)
    (hd₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt h₁ (h₂ s) s) (h0 : h₁ 0 = 0)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, K ≤ h₂ s) : h 0 + K / 2 ≤ h 1 := by
  have hk : MonotoneOn (fun s => h₁ s - s * K) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => h₂ s - K) (convex_Icc 0 1)
      (fun s hs => ((hd₁ s hs).sub (hasDerivAt_mul_const K)).continuousAt.continuousWithinAt)
      (fun s hs => ((hd₁ s (interior_subset hs)).sub (hasDerivAt_mul_const K)).hasDerivWithinAt)
      fun s hs => sub_nonneg.2 (hK s (interior_subset hs))
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, s * K ≤ h₁ s := fun s hs => by
    simpa [h0] using hk (left_mem_Icc.2 zero_le_one) hs hs.1
  have hq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => K / 2 * s ^ 2) (s * K) s := fun s => by
    refine ((hasDerivAt_pow 2 s).const_mul (K / 2)).congr_deriv ?_
    push_cast
    ring
  have hm : MonotoneOn (fun s => h s - K / 2 * s ^ 2) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => h₁ s - s * K) (convex_Icc 0 1)
      (fun s hs => ((hd s hs).sub (hq s)).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (interior_subset hs)).sub (hq s)).hasDerivWithinAt)
      fun s hs => sub_nonneg.2 (hpos s (interior_subset hs))
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp at this
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {U : Set E} {c w : E}

/-- Along a segment the function and its differential have the derivatives of calculus. -/
theorem hasDerivAt_segment (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U) {s : ℝ}
    (hs : c + s • w ∈ U) :
    HasDerivAt (fun t : ℝ => G (c + t • w)) (fderiv ℝ G (c + s • w) w) s ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ G (c + t • w) w)
        (fderiv ℝ (fderiv ℝ G) (c + s • w) w w) s := by
  have hl : HasDerivAt (fun t : ℝ => c + t • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add c
  have h1 : DifferentiableAt ℝ G (c + s • w) :=
    (hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hs)
  have h2 : DifferentiableAt ℝ (fderiv ℝ G) (c + s • w) :=
    ((hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hs)
  refine ⟨h1.hasFDerivAt.comp_hasDerivAt s hl, ?_⟩
  have hD : HasDerivAt (fun t : ℝ => fderiv ℝ G (c + t • w))
      (fderiv ℝ (fderiv ℝ G) (c + s • w) w) s :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) s h2.hasFDerivAt hl
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt (x := fderiv ℝ G (c + s • w))
    ).comp_hasDerivAt s hD

/-- From a zero of the differential the function grows along a segment by half a lower bound of
the second derivative. -/
theorem add_half_le_of_le_fderiv_fderiv (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, c + s • w ∈ U) (h0 : fderiv ℝ G c = 0) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, K ≤ fderiv ℝ (fderiv ℝ G) (c + s • w) w w) :
    G c + K / 2 ≤ G (c + w) := by
  have h := add_half_le_of_le_deriv (h := fun t : ℝ => G (c + t • w))
    (fun s hs => (hasDerivAt_segment hU hG (hmem s hs)).1)
    (fun s hs => (hasDerivAt_segment hU hG (hmem s hs)).2) (by simp [h0]) hK
  simpa using h

/-- From a zero of the differential the function grows along a segment by at most half an upper
bound of the second derivative. -/
theorem le_add_half_of_fderiv_fderiv_le (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, c + s • w ∈ U) (h0 : fderiv ℝ G c = 0) {L : ℝ}
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ G) (c + s • w) w w ≤ L) :
    G (c + w) ≤ G c + L / 2 := by
  have h := add_half_le_of_le_deriv (h := fun t : ℝ => -G (c + t • w))
    (fun s hs => (hasDerivAt_segment hU hG (hmem s hs)).1.neg)
    (fun s hs => (hasDerivAt_segment hU hG (hmem s hs)).2.neg) (by simp [h0]) (K := -L)
    fun s hs => neg_le_neg (hL s hs)
  simp at h
  linarith

/-- From a zero of the differential the function increases strictly along a segment on which the
second derivative in its direction is positive. -/
theorem strictMonoOn_segment (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U) {R : ℝ}
    (hmem : ∀ s ∈ Icc 0 R, c + s • w ∈ U) (h0 : fderiv ℝ G c = 0)
    (hpos : ∀ s ∈ Icc 0 R, 0 < fderiv ℝ (fderiv ℝ G) (c + s • w) w w) :
    StrictMonoOn (fun t : ℝ => G (c + t • w)) (Icc 0 R) := by
  have h1 : StrictMonoOn (fun t : ℝ => fderiv ℝ G (c + t • w) w) (Icc 0 R) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 R)
      (fun s hs => (hasDerivAt_segment hU hG (hmem s hs)).2.continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_segment hU hG (hmem s (interior_subset hs))).2.hasDerivWithinAt)
      fun s hs => hpos s (interior_subset hs)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 R)
    (fun s hs => (hasDerivAt_segment hU hG (hmem s hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_segment hU hG (hmem s (interior_subset hs))).1.hasDerivWithinAt)
    fun s hs => ?_
  rw [interior_Icc] at hs
  simpa [h0] using h1 (left_mem_Icc.2 (hs.1.trans hs.2).le) (Ioo_subset_Icc_self hs) hs.1

/-- Along a map differentiable at the origin on which a function grows at least like the square
of the radius, its second derivative at a zero of the differential is positive on the image of
the differential of the map. -/
theorem pos_fderiv_fderiv_of_growth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U) (hc : c ∈ U) (h0 : fderiv ℝ G c = 0)
    {γ : F → E} {A : F →L[ℝ] E} (hγ : HasFDerivAt γ A 0) (hγ0 : γ 0 = c) {κ : ℝ} (hκ : 0 < κ)
    (hgrow : ∀ᶠ v in 𝓝 0, G c + κ * ‖v‖ ^ 2 ≤ G (γ v)) {u : F} (hu : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ G) c (A u) (A u) := by
  by_contra! hQ
  have hpos : 0 < κ * ‖u‖ ^ 2 := mul_pos hκ (pow_pos (norm_pos_iff.2 hu) 2)
  have hcont : ContinuousAt (fun q : E × E => fderiv ℝ (fderiv ℝ G) q.1 q.2 q.2) (c, A u) := by
    have h := (((hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
      le_rfl).continuousAt (hU.mem_nhds hc)).comp_of_eq
      (continuousAt_fst (p := (c, A u))) rfl
    exact (h.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  obtain ⟨B, hB, V, hV, hBV⟩ :=
    mem_nhds_prod_iff.1 (hcont.eventually_lt continuousAt_const (hQ.trans_lt hpos))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hB (hU.mem_nhds hc))
  have hline : HasDerivAt (fun r : ℝ => γ (r • u)) (A u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt_of_eq (l := γ) 0 hγ ?_ (by simp)
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hslope : Tendsto (fun r : ℝ => r⁻¹ • (γ (r • u) - c)) (𝓝[>] 0) (𝓝 (A u)) := by
    simpa [hγ0] using hline.tendsto_slope_zero_right
  have hto : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun r : ℝ => r • u := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hγc : Tendsto (fun r : ℝ => γ (r • u)) (𝓝[>] 0) (𝓝 c) :=
    hγ0 ▸ hγ.continuousAt.tendsto.comp hto
  obtain ⟨r, ⟨⟨hrV, hrB⟩, hrg⟩, hr⟩ := (((hslope.eventually hV).and
    (hγc.eventually (ball_mem_nhds c hρ))).and (hto.eventually hgrow) |>.and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set w₀ := γ (r • u) - c with hw₀
  set z := r⁻¹ • w₀ with hz
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, c + s • w₀ ∈ ball c ρ := fun s hs =>
    (convex_ball c ρ).add_smul_mem (mem_ball_self hρ) (by simpa [hw₀] using hrB) hs
  have hrne : r ≠ 0 := (mem_Ioi.1 hr).ne'
  have hzw : w₀ = r • z := by rw [hz, smul_inv_smul₀ hrne]
  have h := le_add_half_of_fderiv_fderiv_le hU hG (fun s hs => (hball (hseg s hs)).2) h0
    (L := r ^ 2 * (κ * ‖u‖ ^ 2)) fun s hs => by
      have h1 : fderiv ℝ (fderiv ℝ G) (c + s • w₀) z z < κ * ‖u‖ ^ 2 :=
        hBV (mk_mem_prod (hball (hseg s hs)).1 hrV)
      rw [show fderiv ℝ (fderiv ℝ G) (c + s • w₀) w₀ w₀ =
        r ^ 2 * fderiv ℝ (fderiv ℝ G) (c + s • w₀) z z by
          rw [show fderiv ℝ (fderiv ℝ G) (c + s • w₀) w₀ w₀ =
            fderiv ℝ (fderiv ℝ G) (c + s • w₀) (r • z) (r • z) by rw [← hzw]]
          simp only [map_smul, smul_apply, smul_eq_mul]
          ring]
      exact mul_le_mul_of_nonneg_left h1.le (sq_nonneg r)
  rw [hw₀, add_sub_cancel] at h
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hrg
  nlinarith [mul_pos (pow_pos (mem_Ioi.1 hr) 2) hpos]

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P → M → ℝ} {a : P} {p : M}

/-- **The critical point follows the parameter**: near a non-degenerate critical point `p` of
`K a` the member `K b`, `b` near `a`, has one critical point `c b`, non-degenerate, and `c` is
smooth at `a`. -/
theorem exists_criticalPoint_family [CompleteSpace P]
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2)
    (hp : Manifold.IsNondegenerateCriticalPointB I (K a) p) :
    ∃ c : P → M, c a = p ∧ ContMDiffAt 𝓘(ℝ, P) I ∞ c a ∧ (∀ᶠ b in 𝓝 a, ContinuousAt c b) ∧
      (∀ᶠ b in 𝓝 a, Manifold.IsNondegenerateCriticalPointB I (K b) (c b)) ∧
      ∀ᶠ q in 𝓝 (a, p), (Manifold.IsCriticalPoint I (K q.1) q.2 ↔ q.2 = c q.1) := by
  have := FiniteDimensional.complete ℝ E
  set φ := extChartAt I p with hφ
  set y₀ := φ p
  set U := interior φ.target
  have hyU : y₀ ∈ U := ModelWithCorners.isInteriorPoint_iff.1 hp.1
  have hs0 : φ.symm y₀ = p := φ.left_inv (mem_extChartAt_source p)
  have hO : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod isOpen_interior
  set g : P × E → ℝ := fun q => K q.1 (φ.symm q.2)
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ U) := contDiffOn_family_chart hK p
  set G : P × E → E →L[ℝ] ℝ := fun q => fderiv ℝ (fun w => g (q.1, w)) q.2
  have hG : ContDiffAt ℝ ∞ G (a, y₀) := by
    refine ContDiffAt.fderiv (f := fun (q : P × E) w => g (q.1, w)) ?_ contDiffAt_snd
      (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
    exact (hg.contDiffAt (hO.mem_nhds ⟨trivial, hyU⟩)).comp ((a, y₀), y₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hcrit : ∀ b, ∀ y ∈ U,
      (Manifold.IsCriticalPoint I (K b) (φ.symm y) ↔ G (b, y) = 0) := fun b y hy =>
    Manifold.isCriticalPoint_extChartAt_symm_iff (contMDiff_member hK b) p hy
  obtain ⟨h0, hinj⟩ :=
    (Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff (contMDiff_member hK a) p
      hyU).1 (by rw [hs0]; exact hp)
  have hder : fderiv ℝ G (a, y₀) ∘L .inr ℝ P E =
      fderiv ℝ (fderiv ℝ fun w => g (a, w)) y₀ :=
    ((hG.differentiableAt (by simp)).hasFDerivAt.comp y₀
      ((hasFDerivAt_const a y₀).prodMk (hasFDerivAt_id y₀))).fderiv.symm
  have hinv : (fderiv ℝ G (a, y₀) ∘L .inr ℝ P E).IsInvertible := by
    rw [hder]
    refine ⟨LinearEquiv.toContinuousLinearEquiv (LinearMap.linearEquivOfInjective
      (fderiv ℝ (fderiv ℝ fun w => g (a, w)) y₀).toLinearMap
      ((injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hne => ?_) ?_), rfl⟩
    · obtain ⟨v, hv⟩ := hinj u hne
      exact hv (DFunLike.congr_fun hu v)
    · rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap_self]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hG.implicitFunction hn hinv
  have hψ : ContDiffAt ℝ ∞ ψ a := hG.contDiffAt_implicitFunction hn hinv
  have hψa : ψ a = y₀ := hG.implicitFunction_apply_self hn hinv
  have hsymm : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm y := fun y hy =>
    ((contMDiffOn_extChartAt_symm p).mono interior_subset).contMDiffAt
      (isOpen_interior.mem_nhds hy)
  have hψU : ∀ᶠ b in 𝓝 a, ψ b ∈ U :=
    hψ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rw [hψa]; exact hyU))
  have hmap : Tendsto (fun b => (b, ψ b)) (𝓝 a) (𝓝 (a, y₀)) := by
    simpa [hψa] using (continuousAt_id.prodMk hψ.continuousAt).tendsto
  have hiff : ∀ᶠ q in 𝓝 (a, y₀), (G q = 0 ↔ ψ q.1 = q.2) :=
    (hG.eventually_apply_eq_iff_implicitFunction hn hinv).mono fun q hq => by
      rwa [show G (a, y₀) = 0 from h0] at hq
  have hnd : ∀ᶠ q in 𝓝 (a, y₀), fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2 ∉
      {A : E →L[ℝ] E →L[ℝ] ℝ | ∃ u : E, u ≠ 0 ∧ A u = 0} :=
    ((Manifold.continuousOn_fderiv_snd isOpen_interior
      (hg.of_le (WithTop.coe_le_coe.2 le_top))).2.continuousAt
        (hO.mem_nhds ⟨trivial, hyU⟩)).eventually
      (MorsePerturbation.isClosed_setOf_exists_ne_zero_apply_eq_zero.isOpen_compl.mem_nhds
        (by
          rintro ⟨u, hu, hu0⟩
          obtain ⟨v, hv⟩ := hinj u hu
          exact hv (DFunLike.congr_fun hu0 v)))
  refine ⟨fun b => φ.symm (ψ b), by simp [hψa, hs0], ?_, ?_, ?_, ?_⟩
  · exact (hsymm _ (hψa ▸ hyU)).comp a hψ.contMDiffAt
  · filter_upwards [(hψ.of_le (m := 1) (by simp)).eventually (by simp), hψU] with b hb hbU
    exact (hsymm _ hbU).continuousAt.comp hb.continuousAt
  · filter_upwards [hmap.eventually hiff, hmap.eventually hnd, hψU] with b hb hb' hbU
    refine (Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff
      (contMDiff_member hK b) p hbU).2 ⟨hb.2 rfl, fun u hu => ?_⟩
    by_contra! hv
    exact hb' ⟨u, hu, ContinuousLinearMap.ext hv⟩
  · have hmapφ : Tendsto (fun q : P × M => (q.1, φ q.2)) (𝓝 (a, p)) (𝓝 (a, y₀)) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (x := (a, p)) (continuousAt_extChartAt p) continuousAt_snd)
    filter_upwards [hmapφ.eventually (hiff.and (hO.eventually_mem ⟨trivial, hyU⟩)),
      continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) p),
      continuousAt_fst.eventually hψU] with q ⟨hq, hqU⟩ hqs hqψ
    have e : φ.symm (φ q.2) = q.2 := φ.left_inv hqs
    rw [← e, hcrit q.1 _ hqU.2, hq, e]
    refine ⟨fun h => by rw [h, e], fun h => ?_⟩
    rw [h, φ.right_inv (interior_subset hqψ)]

omit [FiniteDimensional ℝ E] in
/-- **Up discs follow the parameter**: if `c b` is a critical point of `K b` for `b` near `a` and
`δ` an up disc of `K a` at `c a`, then near `a` the members have up discs at `c b` which depend
continuously on the parameter and have one radius and one constant of growth. -/
theorem exists_upDisc_family
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2)
    {c : P → M} (hca : c a = p) (hc : ∀ᶠ b in 𝓝 a, ContinuousAt c b) (hpi : I.IsInteriorPoint p)
    (hcrit : ∀ᶠ b in 𝓝 a, Manifold.IsCriticalPoint I (K b) (c b)) {n : ℕ}
    {δ : EuclideanSpace ℝ (Fin n) → M} (hδ : IsUpDisc I (K a) p δ) :
    ∃ Δ : P → EuclideanSpace ℝ (Fin n) → M, Δ a 0 = p ∧
      ContinuousAt (fun q : P × EuclideanSpace ℝ (Fin n) => Δ q.1 q.2) (a, 0) ∧
      ∃ T ∈ 𝓝 a, ∃ r : ℝ, 0 < r ∧ ∃ κ : ℝ, 0 < κ ∧
        ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) => Δ q.1 q.2) (T ×ˢ closedBall 0 r) ∧
        (∀ b ∈ T, IsUpDisc I (K b) (c b) (Δ b) ∧ InjOn (Δ b) (closedBall 0 r) ∧
          ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
            StrictMonoOn (fun s : ℝ => K b (Δ b (s • u))) (Icc 0 r)) ∧
        ∀ b ∈ T, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
          K b (c b) + κ * ‖v‖ ^ 2 ≤ K b (Δ b v) := by
  subst hca
  set φ := extChartAt I (c a) with hφ
  set y₀ := φ (c a)
  set U := interior φ.target
  have hyU : y₀ ∈ U := ModelWithCorners.isInteriorPoint_iff.1 hpi
  have hs0 : φ.symm y₀ = c a := φ.left_inv (mem_extChartAt_source _)
  have hO : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod isOpen_interior
  set g : P × E → ℝ := fun q => K q.1 (φ.symm q.2)
  have hg : ContDiffOn ℝ 2 g (univ ×ˢ U) :=
    (contDiffOn_family_chart hK (c a)).of_le (WithTop.coe_le_coe.2 le_top)
  have hslice : ∀ b, ContDiffOn ℝ 2 (fun w => g (b, w)) U := fun b =>
    hg.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun w hw => ⟨trivial, hw⟩
  -- the differential of the disc in the chart
  have hγd : DifferentiableAt ℝ (φ ∘ δ) 0 := by
    have h : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (φ ∘ δ) 0 :=
      MDifferentiableAt.comp 0
        (hδ.apply_zero.symm ▸ mdifferentiableAt_extChartAt (mem_chart_source H (c a)))
        hδ.mdifferentiableAt
    exact h.differentiableAt
  set A := fderiv ℝ (φ ∘ δ) 0
  obtain ⟨κ₀, hκ₀, hgrow⟩ := hδ.exists_growth
  have hzero : ∀ b, ∀ y ∈ U, Manifold.IsCriticalPoint I (K b) (φ.symm y) →
      fderiv ℝ (fun w => g (b, w)) y = 0 := fun b y hy =>
    (Manifold.isCriticalPoint_extChartAt_symm_iff (contMDiff_member hK b) (c a) hy).1
  have hQ : ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun w => g (a, w)) y₀ (A u) (A u) := by
    intro u hu
    refine pos_fderiv_fderiv_of_growth isOpen_interior (hslice a) hyU
      (hzero a y₀ hyU (by rw [hs0]; exact hcrit.self_of_nhds)) hγd.hasFDerivAt
      (by simp [hδ.apply_zero, y₀]) hκ₀ ?_ hu
    filter_upwards [hgrow, hδ.tendsto.eventually (extChartAt_source_mem_nhds (I := I) (c a))]
      with v hv hvs
    simpa [g, hs0, φ.left_inv hvs] using hv
  have hAinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu =>
    by_contra fun hne => (hQ u hne).ne' (by simp [hu])
  -- one constant on the sphere
  have hsph : IsCompact (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  have hD : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2)
      (univ ×ˢ U) := (Manifold.continuousOn_fderiv_snd isOpen_interior hg).2
  obtain ⟨κ₁, hκ₁, hκQ⟩ := hsph.exists_forall_le'
    (f := fun u => fderiv ℝ (fderiv ℝ fun w => g (a, w)) y₀ (A u) (A u))
    (by fun_prop) (a := 0) fun u hu => hQ u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
  have hev : ∀ᶠ q in 𝓝 (a, y₀), ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      κ₁ / 2 ≤ fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2 (A u) (A u) := by
    refine hsph.eventually_forall_of_forall_eventually fun u hu => ?_
    have hcq : ContinuousAt (fun r : (P × E) × EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (fderiv ℝ fun w => g (r.1.1, w)) r.1.2 (A r.2) (A r.2)) ((a, y₀), u) := by
      have h := (hD.continuousAt (hO.mem_nhds ⟨trivial, hyU⟩)).comp_of_eq
        (continuousAt_fst (p := ((a, y₀), u))) rfl
      exact (h.clm_apply (A.continuous.continuousAt.comp continuousAt_snd)).clm_apply
        (A.continuous.continuousAt.comp continuousAt_snd)
    have hlt : κ₁ / 2 < fderiv ℝ (fderiv ℝ fun w => g (a, w)) y₀ (A u) (A u) :=
      (half_lt_self hκ₁).trans_le (hκQ u hu)
    exact (hcq.eventually (lt_mem_nhds hlt)).mono fun r hr => hr.le
  have hhom : ∀ (L : E →L[ℝ] E →L[ℝ] ℝ), (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      κ₁ / 2 ≤ L (A u) (A u)) → ∀ v, κ₁ / 2 * ‖v‖ ^ 2 ≤ L (A v) (A v) := fun L hL v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h := hL (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    field_simp at h
    linarith
  obtain ⟨B, hB, V, hV, hBV⟩ := mem_nhds_prod_iff.1 (hev.and (hO.eventually_mem ⟨trivial, hyU⟩))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hVU : ball y₀ ρ ⊆ U := fun y hy =>
    (hBV (mk_mem_prod (mem_of_mem_nhds hB) (hball hy))).2.2
  have hsymm : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm y := fun y hy =>
    ((contMDiffOn_extChartAt_symm (c a)).mono interior_subset).contMDiffAt
      (isOpen_interior.mem_nhds hy)
  have hφc : ContinuousAt (fun b => φ (c b)) a :=
    ContinuousAt.comp (continuousAt_extChartAt (c a)) hc.self_of_nhds
  have hT : ∀ᶠ b in 𝓝 a, b ∈ B ∧ ContinuousAt c b ∧ c b ∈ φ.source ∧
      φ (c b) ∈ ball y₀ (ρ / 2) ∧ Manifold.IsCriticalPoint I (K b) (c b) :=
    (show ∀ᶠ b in 𝓝 a, b ∈ B from hB).and (hc.and
      ((hc.self_of_nhds.eventually (extChartAt_source_mem_nhds (I := I) (c a))).and
      ((hφc.eventually (ball_mem_nhds y₀ (half_pos hρ))).and hcrit)))
  set r := ρ / (4 * (‖A‖ + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hAr : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ‖A v‖ < ρ / 2 := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv
    calc ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ ≤ (‖A‖ + 1) * r := mul_le_mul (by linarith) hv (norm_nonneg _) (by positivity)
      _ = ρ / 4 := by rw [hr]; field_simp
      _ < ρ / 2 := by linarith
  let Δ : P → EuclideanSpace ℝ (Fin n) → M := fun b v => φ.symm (φ (c b) + A v)
  have hin : ∀ b, φ (c b) ∈ ball y₀ (ρ / 2) → ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      φ (c b) + A v ∈ ball y₀ ρ := fun b hb v hv => by
    rw [mem_ball, dist_eq_norm] at hb ⊢
    calc ‖φ (c b) + A v - y₀‖ = ‖(φ (c b) - y₀) + A v‖ := by abel_nf
      _ ≤ ‖φ (c b) - y₀‖ + ‖A v‖ := norm_add_le _ _
      _ < ρ := by linarith [hAr v hv]
  have hcont : ∀ b, ContinuousAt c b → c b ∈ φ.source → φ (c b) ∈ ball y₀ (ρ / 2) →
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ContinuousAt (fun q : P × EuclideanSpace ℝ (Fin n) => Δ q.1 q.2) (b, v) := by
    intro b hb hbs hbb v hv
    have h1 : ContinuousAt (fun q : P × EuclideanSpace ℝ (Fin n) => φ (c q.1) + A q.2) (b, v) :=
      (((continuousAt_extChartAt' hbs).comp hb).comp_of_eq
        (continuousAt_fst (p := (b, v))) rfl).add (A.continuous.continuousAt.comp continuousAt_snd)
    exact ContinuousAt.comp (g := φ.symm) (hsymm _ (hVU (hin b hbb v hv))).continuousAt h1
  have hΔ0 : ∀ b, c b ∈ φ.source → Δ b 0 = c b := fun b hb => by simp [Δ, φ.left_inv hb]
  have hgr : ∀ b, b ∈ B → c b ∈ φ.source → φ (c b) ∈ ball y₀ (ρ / 2) →
      Manifold.IsCriticalPoint I (K b) (c b) →
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        K b (c b) + κ₁ / 4 * ‖v‖ ^ 2 ≤ K b (Δ b v) := by
    intro b hbB hbs hbb hbc v hv
    have hyb : φ (c b) ∈ ball y₀ ρ := ball_subset_ball (by linarith) hbb
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, φ (c b) + s • A v ∈ ball y₀ ρ := fun s hs =>
      (convex_ball y₀ ρ).add_smul_mem hyb (hin b hbb v hv) hs
    have h := add_half_le_of_le_fderiv_fderiv isOpen_interior (hslice b)
      (fun s hs => hVU (hseg s hs))
      (hzero b _ (hVU hyb) (by rw [φ.left_inv hbs]; exact hbc)) (K := κ₁ / 2 * ‖v‖ ^ 2)
      fun s hs => hhom _ (hBV (mk_mem_prod hbB (hball (hseg s hs)))).1 v
    simp only [g, φ.left_inv hbs] at h
    linarith
  obtain ⟨-, hca', hcs, hcb, -⟩ := hT.self_of_nhds
  refine ⟨Δ, hΔ0 a hcs, hcont a hca' hcs hcb 0 (mem_closedBall_self hr0.le),
    _, hT, r, hr0, κ₁ / 4, by positivity, ?_, ?_,
    fun b ⟨hbB, _, hbs, hbb, hbc⟩ => hgr b hbB hbs hbb hbc⟩
  · rintro ⟨b, v⟩ ⟨⟨-, hb, hbs, hbb, -⟩, hv⟩
    exact (hcont b hb hbs hbb v hv).continuousWithinAt
  rintro b ⟨hbB, hbc', hbs, hbb, hbc⟩
  refine ⟨⟨hΔ0 b hbs, ?_, ?_, κ₁ / 4, by positivity,
    eventually_of_mem (closedBall_mem_nhds 0 hr0) (hgr b hbB hbs hbb hbc)⟩,
    fun v hv v' hv' e => hAinj (add_left_cancel (φ.symm.injOn
      (interior_subset (hVU (hin b hbb v hv))) (interior_subset (hVU (hin b hbb v' hv'))) e)),
    fun u hu => ?_⟩
  on_goal 3 =>
    have hyb : φ (c b) ∈ ball y₀ ρ := ball_subset_ball (by linarith) hbb
    have hseg : ∀ s ∈ Icc 0 r, φ (c b) + s • A u ∈ ball y₀ ρ := fun s hs => by
      rw [← map_smul]
      exact hin b hbb _ (by simp [norm_smul, hu, abs_of_nonneg hs.1, hs.2])
    simpa only [Δ, g, map_smul] using strictMonoOn_segment isOpen_interior (hslice b)
      (fun s hs => hVU (hseg s hs))
      (hzero b _ (hVU hyb) (by rw [φ.left_inv hbs]; exact hbc))
      fun s hs => (half_pos hκ₁).trans_le
        ((hBV (mk_mem_prod hbB (hball (hseg s hs)))).1 u (by simp [hu]))
  · filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hr0] with v hv
    exact (hcont b hbc' hbs hbb v hv).comp_of_eq
      (f := fun w : EuclideanSpace ℝ (Fin n) => (b, w)) (continuousAt_const.prodMk continuousAt_id)
      rfl
  · refine MDifferentiableAt.comp (g := φ.symm) 0 ?_
      (((differentiableAt_const (φ (c b))).add A.differentiableAt).mdifferentiableAt)
    simpa using (hsymm _ (hVU (by simpa using hin b hbb 0 (mem_closedBall_self hr0.le)))
      ).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- Near `a` the index at the moving critical point stays. -/
theorem eventually_hasIndexAt
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2)
    {c : P → M} (hca : c a = p) (hc : ∀ᶠ b in 𝓝 a, ContinuousAt c b) (hpi : I.IsInteriorPoint p)
    (hcrit : ∀ᶠ b in 𝓝 a, Manifold.IsCriticalPoint I (K b) (c b)) {k l : ℕ}
    (h : HasIndexAt I (K a) p k l) : ∀ᶠ b in 𝓝 a, HasIndexAt I (K b) (c b) k l := by
  obtain ⟨⟨δ, hδ⟩, δ', hδ'⟩ := h
  obtain ⟨Δ, -, -, T, hT, r, -, κ, -, -, hup, -⟩ := exists_upDisc_family hK hca hc hpi hcrit hδ
  obtain ⟨Δ', -, -, T', hT', r', -, κ', -, -, hup', -⟩ :=
    exists_upDisc_family (K := fun b x => -K b x) hK.neg hca hc hpi
      (hcrit.mono fun b hb => by simpa using (Manifold.isCriticalPoint_const_sub_iff 0).2 hb) hδ'
  filter_upwards [hT, hT'] with b hb hb'
  exact ⟨⟨_, (hup b hb).1⟩, _, (hup' b hb').1⟩

/-- **All critical points follow the parameter**: on a compact manifold, if all critical points of
`K a` are non-degenerate and near `a` none lies in an open set outside which all points are
interior, the members near `a` have exactly the moving critical points, all non-degenerate. -/
theorem exists_criticalPoints_family [CompleteSpace P] [T2Space M] [CompactSpace M]
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2)
    (hnd : ∀ x, Manifold.IsCriticalPoint I (K a) x →
      Manifold.IsNondegenerateCriticalPointB I (K a) x)
    {U : Set M} (hU : IsOpen U) (hUint : ∀ x ∉ U, I.IsInteriorPoint x)
    (hUK : ∀ᶠ b in 𝓝 a, ∀ x ∈ U, ¬Manifold.IsCriticalPoint I (K b) x) :
    ∃ (S : Finset M) (c : M → P → M), (∀ x, x ∈ S ↔ Manifold.IsCriticalPoint I (K a) x) ∧
      (∀ p ∈ S, c p a = p ∧ ∀ᶠ b in 𝓝 a, ContinuousAt (c p) b) ∧
      ∀ᶠ b in 𝓝 a, (∀ p ∈ S, Manifold.IsNondegenerateCriticalPointB I (K b) (c p b)) ∧
        (∀ x, Manifold.IsCriticalPoint I (K b) x ↔ ∃ p ∈ S, c p b = x) ∧
        InjOn (fun p => c p b) S ∧
        ∀ x, Manifold.IsCriticalPoint I (K b) x →
          Manifold.IsNondegenerateCriticalPointB I (K b) x := by
  classical
  have hfin := finite_setOf_isCriticalPoint (contMDiff_member hK a) hnd
  set S := hfin.toFinset
  have hmem : ∀ x, x ∈ S ↔ Manifold.IsCriticalPoint I (K a) x := fun x => hfin.mem_toFinset
  choose c hca hsm hcc hcn hciff using
    fun p : S => exists_criticalPoint_family hK (hnd p ((hmem p).1 p.2))
  let c' : M → P → M := fun p => if h : p ∈ S then c ⟨p, h⟩ else fun _ => p
  have hc' : ∀ p : S, c' p = c p := fun p => dif_pos p.2
  refine ⟨S, c', hmem, fun p hp => ?_, ?_⟩
  · rw [show c' p = c ⟨p, hp⟩ from hc' ⟨p, hp⟩]
    exact ⟨hca _, hcc _⟩
  have hout : ∀ᶠ b in 𝓝 a, ∀ x ∈ Uᶜ, Manifold.IsCriticalPoint I (K b) x →
      ∃ p : S, c p b = x := by
    refine hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hxc : Manifold.IsCriticalPoint I (K a) x
    · have h : ∀ᶠ q in 𝓝 (a, x), (Manifold.IsCriticalPoint I (K q.1) q.2 ↔
          q.2 = c ⟨x, (hmem x).2 hxc⟩ q.1) := hciff ⟨x, (hmem x).2 hxc⟩
      exact h.mono fun q hq hqc => ⟨_, (hq.1 hqc).symm⟩
    · set φ := extChartAt I x
      have hxU : φ x ∈ interior φ.target :=
        ModelWithCorners.isInteriorPoint_iff.1 (hUint x hx)
      have hO : IsOpen ((univ : Set P) ×ˢ interior φ.target) := isOpen_univ.prod isOpen_interior
      have hne : fderiv ℝ (fun w => K a (φ.symm w)) (φ x) ≠ 0 := fun h0 => hxc (by
        have h := (Manifold.isCriticalPoint_extChartAt_symm_iff (contMDiff_member hK a) x
          hxU).2 h0
        rwa [extChartAt_to_inv] at h)
      have hev : ∀ᶠ q in 𝓝 (a, φ x), fderiv ℝ (fun w => K q.1 (φ.symm w)) q.2 ≠ 0 :=
        ((Manifold.continuousOn_fderiv_snd isOpen_interior
          ((contDiffOn_family_chart hK x).of_le (WithTop.coe_le_coe.2 le_top))).1.continuousAt
            (hO.mem_nhds ⟨trivial, hxU⟩)).eventually_ne hne
      have hmap : Tendsto (fun q : P × M => (q.1, φ q.2)) (𝓝 (a, x)) (𝓝 (a, φ x)) :=
        continuousAt_fst.prodMk
          (ContinuousAt.comp (x := (a, x)) (continuousAt_extChartAt x) continuousAt_snd)
      filter_upwards [hmap.eventually (hev.and (hO.eventually_mem ⟨trivial, hxU⟩)),
        continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) x)] with q hq hqs hqc
      refine absurd ?_ hq.1
      rw [← φ.left_inv hqs] at hqc
      exact (Manifold.isCriticalPoint_extChartAt_symm_iff (contMDiff_member hK q.1) x
        hq.2.2).1 hqc
  have hdis : ∀ᶠ b in 𝓝 a, ∀ p q : S, c p b = c q b → p = q := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun b _ => hpq
    have hne : c p a ≠ c q a := by
      rw [hca, hca]
      exact fun h => hpq (Subtype.ext h)
    obtain ⟨V, V', hV, hV', hcV, hcV', hVV⟩ := t2_separation hne
    filter_upwards [(hsm p).continuousAt.preimage_mem_nhds (hV.mem_nhds hcV),
      (hsm q).continuousAt.preimage_mem_nhds (hV'.mem_nhds hcV')] with b hb hb' hbe
    exact absurd hbe fun h => Set.disjoint_left.1 hVV hb (h ▸ hb')
  filter_upwards [eventually_all.2 hcn, hout, hUK, hdis] with b hbn hbo hbU hbd
  have hiff : ∀ x, Manifold.IsCriticalPoint I (K b) x ↔ ∃ p ∈ S, c' p b = x := by
    refine fun x => ⟨fun hx => ?_, fun ⟨p, hp, e⟩ => ?_⟩
    · obtain ⟨p, hp⟩ := hbo x (fun h => hbU x h hx) hx
      exact ⟨p, p.2, by rw [hc' p, hp]⟩
    · rw [← e, show c' p = c ⟨p, hp⟩ from hc' ⟨p, hp⟩]
      exact (hbn _).2.1
  refine ⟨fun p hp => ?_, hiff, fun p hp q hq h => ?_, fun x hx => ?_⟩
  · rw [show c' p = c ⟨p, hp⟩ from hc' ⟨p, hp⟩]
    exact hbn _
  · have h' : c' p b = c' q b := h
    rw [show c' p = c ⟨p, hp⟩ from hc' ⟨p, hp⟩, show c' q = c ⟨q, hq⟩ from hc' ⟨q, hq⟩] at h'
    exact congrArg Subtype.val (hbd _ _ h')
  · obtain ⟨p, hp, rfl⟩ := (hiff x).1 hx
    rw [show c' p = c ⟨p, hp⟩ from hc' ⟨p, hp⟩]
    exact hbn _

end BordismPresentation.Surgery

namespace BordismPresentation

open BordismB Surgery

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {K : P → W.carrier → ℝ} {t : P} {a b : ℝ}

/-- **Near a Morse function**: if the members of a smooth family are adapted to common collars,
those near a Morse function are Morse functions, and their critical points follow the
parameter. -/
theorem IsMorseFunctionOn.exists_criticalPoints_family
    (h : IsMorseFunctionOn W (K t) a b)
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ s in 𝓝 t,
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        K s (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        K s (W.outCollar p) = b - p.1.1 0) :
    ∃ (S : Finset W.carrier) (c : W.carrier → P → W.carrier),
      (∀ x, x ∈ S ↔ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K t) x) ∧
      (∀ p ∈ S, c p t = p ∧ ∀ᶠ s in 𝓝 t, ContinuousAt (c p) s) ∧
      ∀ᶠ s in 𝓝 t, IsMorseFunctionOn W (K s) a b ∧
        (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K s) x ↔ ∃ p ∈ S, c p s = x) ∧
        InjOn (fun p => c p s) S := by
  obtain ⟨ε, hε, hev⟩ := hcol
  obtain ⟨r, hr, hrε, hrlt⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ r < b - a :=
    ⟨min ε ((b - a) / 2), lt_min hε (by linarith [h.lt]), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [h.lt])⟩
  set U := W.collarNhd r
  obtain ⟨S, c, hS, hc, hev'⟩ := Surgery.exists_criticalPoints_family hK h.nondegenerate
    (W.isOpen_collarNhd r) (fun x hx => W.isInteriorPoint_of_notMem_collarNhd hr hx)
    (hev.mono fun s hs x hx => W.not_isCriticalPoint_of_mem_collarNhd
      (fun p hp => hs.1 p (hp.trans_le hrε)) (fun p hp => hs.2 p (hp.trans_le hrε)) hx)
  have hIoo : ∀ᶠ s in 𝓝 t, ∀ x ∈ Uᶜ, K s x ∈ Ioo a b := by
    refine (W.isOpen_collarNhd r).isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      fun x hx => ?_
    exact hK.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (h.mem_Ioo x fun hb => hx (W.boundary_subset_collarNhd hr hb)))
  refine ⟨S, c, hS, hc, ?_⟩
  filter_upwards [hev', hIoo, hev] with s hs hsI ⟨hin, hout⟩
  refine ⟨⟨contMDiff_member hK s, h.lt, ⟨ε, hε, hin⟩, ⟨ε, hε, hout⟩, fun x hx => ?_,
    hs.2.2.2⟩, hs.2.1, hs.2.2.1⟩
  by_cases hxU : x ∈ U
  · rw [W.boundary_eq] at hx
    rcases hxU with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have h0 : 0 ≤ p.1.1 0 := p.1.2
      have hne : p.1.1 0 ≠ 0 := fun e => hx (Or.inl ⟨p, e, rfl⟩)
      have hp' : p.1.1 0 < r := hp
      rw [hin p (hp'.trans_le hrε)]
      exact ⟨by linarith [h0.lt_of_ne' hne], by linarith⟩
    · have h0 : 0 ≤ p.1.1 0 := p.1.2
      have hne : p.1.1 0 ≠ 0 := fun e => hx (Or.inr ⟨p, e, rfl⟩)
      have hp' : p.1.1 0 < r := hp
      rw [hout p (hp'.trans_le hrε)]
      exact ⟨by linarith, by linarith [h0.lt_of_ne' hne]⟩
  · exact hsI x hxU

omit [CompleteSpace P] in
/-- **Bumps at finitely many points**: for finitely many interior points with given neighbourhoods
there are smooth functions, equal to one near their points, with disjoint supports in the
neighbourhoods and off the collars of some width. -/
theorem exists_bumps (C : Finset W.carrier) (hC : ∀ p ∈ C, (𝓡∂ (m + 1)).IsInteriorPoint p)
    {V : W.carrier → Set W.carrier} (hV : ∀ p ∈ C, V p ∈ 𝓝 p) :
    ∃ (φ : W.carrier → W.carrier → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ p ∈ C, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (φ p) ∧ φ p =ᶠ[𝓝 p] 1 ∧
        tsupport (φ p) ⊆ V p ∧ (∀ x, φ p x ∈ Icc (0 : ℝ) 1) ∧
        ∀ x ∈ W.collarNhd ε, φ p x = 0) ∧
      (C : Set W.carrier).Pairwise fun p q => Disjoint (tsupport (φ p)) (tsupport (φ q)) := by
  classical
  obtain ⟨O, hO, hdis⟩ := C.finite_toSet.t2_separation
  -- the points keep away from the ends
  have key : ∀ p ∈ C, ∀ᶠ s in 𝓝[>] (0 : ℝ), p ∉ W.closedCollarNhd s := by
    intro p hp
    have hnb : p ∉ (𝓡∂ (m + 1)).boundary W.carrier := fun hb =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).1 (hC p hp) hb
    rw [W.boundary_eq] at hnb
    have hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), p ∉ W.inCollar '' {q | q.1.1 0 ≤ s} := by
      by_cases h : p ∈ range W.inCollar
      · obtain ⟨q, rfl⟩ := h
        have hq : (0 : ℝ) < q.1.1 0 :=
          lt_of_le_of_ne q.1.2 fun e => hnb (Or.inl ⟨q, e.symm, rfl⟩)
        filter_upwards [Ioo_mem_nhdsGT hq] with s hs
        rintro ⟨q', hq', e⟩
        obtain rfl := W.injective_inCollar e
        exact absurd hs.2 (not_lt.2 hq')
      · exact Eventually.of_forall fun s h' => h (image_subset_range _ _ h')
    have hout : ∀ᶠ s in 𝓝[>] (0 : ℝ), p ∉ W.outCollar '' {q | q.1.1 0 ≤ s} := by
      by_cases h : p ∈ range W.outCollar
      · obtain ⟨q, rfl⟩ := h
        have hq : (0 : ℝ) < q.1.1 0 :=
          lt_of_le_of_ne q.1.2 fun e => hnb (Or.inr ⟨q, e.symm, rfl⟩)
        filter_upwards [Ioo_mem_nhdsGT hq] with s hs
        rintro ⟨q', hq', e⟩
        obtain rfl := W.injective_outCollar e
        exact absurd hs.2 (not_lt.2 hq')
      · exact Eventually.of_forall fun s h' => h (image_subset_range _ _ h')
    filter_upwards [hin, hout] with s h1 h2 h using h.elim h1 h2
  obtain ⟨ε, hεC, hε⟩ :=
    ((C.eventually_all.2 key).and
      (eventually_nhdsWithin_of_forall fun s hs => mem_Ioi.1 hs)).exists
  have hnhd : ∀ p ∈ C, V p ∩ O p ∩ (W.closedCollarNhd ε)ᶜ ∈ 𝓝 p := fun p hp =>
    inter_mem (inter_mem (hV p hp) ((hO p).2.mem_nhds (hO p).1))
      ((W.isClosed_closedCollarNhd ε).isOpen_compl.mem_nhds (hεC p hp))
  choose f hf using fun p : {p // p ∈ C} =>
    ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ (m + 1)) p.1).mem_iff.1 (hnhd p.1 p.2))
  let φ : W.carrier → W.carrier → ℝ := fun p =>
    if h : p ∈ C then f ⟨p, h⟩ else fun _ => 0
  have hφ : ∀ p, ∀ h : p ∈ C, φ p = f ⟨p, h⟩ := fun p h => dif_pos h
  refine ⟨φ, ε, hε, fun p hp => ?_, fun p hp q hq hne => ?_⟩
  · rw [hφ p hp]
    refine ⟨(f ⟨p, hp⟩).contMDiff, (f ⟨p, hp⟩).eventuallyEq_one,
      fun x hx => ((hf ⟨p, hp⟩).2 hx).1.1, fun x => ⟨(f ⟨p, hp⟩).nonneg, (f ⟨p, hp⟩).le_one⟩,
      fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
        ((hf ⟨p, hp⟩).2 h).2 (W.collarNhd_subset_closedCollarNhd ε hx)⟩
  · rw [Finset.mem_coe] at hp hq
    rw [hφ p hp, hφ q hq]
    exact (hdis hp hq hne).mono (fun x hx => ((hf ⟨p, hp⟩).2 hx).1.2)
      fun x hx => ((hf ⟨q, hq⟩).2 hx).1.2

end BordismPresentation
