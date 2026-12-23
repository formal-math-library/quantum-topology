/-
A function on the regions with the right corners has boundary paths on the curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Geometry.Manifold.Complex

/-!
# The boundary of a function on the regions

Let a function be constant on the regions of two crossing families of closed curves.  Its jump
across a curve is constant between crossings and changes at a crossing by the alternating sum of
the values in the four quarters.  When this sum is the number of the points of `x` at the crossing
less that of `y`, the jumps along the curves of the first family are the passages of paths from
`x` to `y`, and along the second those of paths from `y` to `x`.

## Main results

* `FloerAnalysis.DomainBoundary.HasCorners`: the condition at the crossings, and
  `FloerAnalysis.DomainBoundary.HasCorners.swap`, its symmetry.
* `FloerAnalysis.DomainBoundary.exists_boundaryAngles`: the paths on one family.
* `FloerAnalysis.DomainBoundary.exists_boundary`: the paths on both.
-/

noncomputable section

namespace FloerAnalysis

namespace DomainBoundary

open Set Filter Topology Metric Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real ComplexConjugate

/-! ### Functions on the line that are locally constant off a set -/

/-- A function on the line with one value near every point, the point excepted when it lies in
`P`, is constant off `P`. -/
theorem exists_eq_of_eventually_punctured {P : Set ℝ} {g : ℝ → ℤ}
    (h : ∀ θ, ∃ m, (∀ᶠ t in 𝓝[≠] θ, g t = m) ∧ (θ ∉ P → g θ = m)) :
    ∃ m, ∀ θ ∉ P, g θ = m := by
  choose M hM hMP using h
  have hloc : IsLocallyConstant M := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [(eventually_nhdsWithin_iff.1 (hM θ)).eventually_nhds] with t ht
    by_cases hte : t = θ
    · rw [hte]
    · have h1 : ∀ᶠ t' in 𝓝[≠] t, g t' = M θ := by
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds,
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds hte)] with t' h' hne
        exact h' hne
      obtain ⟨t', h2, h3⟩ := (h1.and (hM t)).exists
      exact h3.symm.trans h2
  exact ⟨M 0, fun θ hθ => (hMP θ hθ).trans (hloc.apply_eq_of_preconnectedSpace θ 0)⟩

/-- Near `θ₀` the function `θ ↦ ⌊(s - θ) / 2π⌋` takes one value on the left and on the right the
same value, less one when `s` is `θ₀` modulo `2π`. -/
theorem exists_floor_eventually (s θ₀ : ℝ) :
    ∃ N δ : ℤ, ((Circle.exp s = Circle.exp θ₀ → δ = 1) ∧
        (Circle.exp s ≠ Circle.exp θ₀ → δ = 0)) ∧
      (∀ᶠ t in 𝓝[<] θ₀, ⌊(s - t) / (2 * π)⌋ = N) ∧
      (∀ᶠ t in 𝓝[>] θ₀, ⌊(s - t) / (2 * π)⌋ = N - δ) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  by_cases h : Circle.exp s = Circle.exp θ₀
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    refine ⟨m, 1, ⟨fun _ => rfl, fun h' => absurd h h'⟩, ?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show θ₀ - 2 * π < θ₀ by linarith)),
        self_mem_nhdsWithin] with t (ht : θ₀ - 2 * π < t) (ht' : t < θ₀)
      rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      constructor <;> linarith
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show θ₀ < θ₀ + 2 * π by linarith)),
        self_mem_nhdsWithin] with t (ht : t < θ₀ + 2 * π) (ht' : θ₀ < t)
      rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      push_cast
      constructor <;> linarith
  · set N := ⌊(s - θ₀) / (2 * π)⌋
    have h1 : (N : ℝ) < (s - θ₀) / (2 * π) := by
      refine lt_of_le_of_ne (Int.floor_le _) fun he => h ?_
      refine Circle.exp_eq_exp.2 ⟨N, ?_⟩
      rw [he, div_mul_cancel₀ _ hπ.ne']
      ring
    have hc : Continuous fun t : ℝ => (s - t) / (2 * π) := by fun_prop
    have hev : ∀ᶠ t in 𝓝 θ₀, ⌊(s - t) / (2 * π)⌋ = N := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds h1 (Int.lt_floor_add_one _))] with t ht
      exact Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
    refine ⟨N, 0, ⟨fun h' => absurd h' h, fun _ => rfl⟩, nhdsWithin_le_nhds hev, ?_⟩
    rw [sub_zero]
    exact nhdsWithin_le_nhds hev

/-! ### The corners of a function on the regions -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

open Classical in
/-- At every crossing the alternating sum of `f` around it, in a positive crossing chart, is the
number of the points of `x` there less the number of the points of `y`. -/
def HasCorners (A B : Set S) (f : S → ℤ) (x y : SymmetricProductSpace S d) : Prop :=
  ∀ p ∈ A ∩ B, ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
    (∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) ∧
    CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
      ((SymmetricProductSpace.points x).count p : ℤ) - (SymmetricProductSpace.points y).count p

omit [ChartedSpace ℂ S] in
open Classical in
/-- The number of the entries of a tuple at a point. -/
theorem count_points_mk (P : Fin d → S) (p : S) :
    (SymmetricProductSpace.points (SymmetricProductSpace.mk P)).count p =
      (Finset.univ.filter fun k => P k = p).card := by
  rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  exact congrArg _ (Multiset.filter_congr fun k _ => eq_comm)

variable [RiemannSurface S] {A B : Set S} {f : S → ℤ} {x y : SymmetricProductSpace S d}

omit [RiemannSurface S] in
/-- Turning a crossing chart a quarter back exchanges the axes and changes the sign of the
alternating sum: the condition at the crossings is symmetric. -/
theorem HasCorners.swap (h : HasCorners A B f x y) : HasCorners B A f y x := by
  intro p hp
  obtain ⟨Ψ, hΨ, hax, hK⟩ := h p ⟨hp.2, hp.1⟩
  set R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (-I) (by simp) with hR
  set Ψ' := Ψ.trans R.toOpenPartialHomeomorph with hΨ'
  have happ : ∀ z, Ψ' z = -I * Ψ z := fun z => rfl
  have hsrc : Ψ'.source = Ψ.source := by simp [hΨ']
  have hsymm : ∀ w, Ψ'.symm w = Ψ.symm (I * w) := fun w => by
    simp [hΨ', hR, Complex.inv_I]
  have hmem : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → I * w ∈ ball (0 : ℂ) 1 := fun {w} hw => by
    simpa using hw
  set L : ℂ →L[ℝ] ℂ := (I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ with hL
  have hLa : ∀ w, L w = I * w := fun w => rfl
  have hF : chartAt ℂ p ∘ Ψ'.symm = (chartAt ℂ p ∘ Ψ.symm) ∘ L :=
    funext fun w => by simp [hsymm, hLa]
  have hdetL : L.det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hL]
  refine ⟨Ψ', ⟨?_, hsrc ▸ hΨ.mem_source, by rw [happ, hΨ.map_self, mul_zero],
    hsrc ▸ hΨ.source_subset, ?_, ?_, fun w hw => ?_⟩, fun z hz => ?_, ?_⟩
  · ext w
    simp [hΨ', hR, hΨ.target_eq, Complex.inv_I]
  · rw [hF]
    exact hΨ.contDiffOn.comp L.contDiff.contDiffOn fun w hw => hmem hw
  · rw [hsrc]
    refine ((contDiffOn_const (c := -I)).mul hΨ.contDiffOn_symm).congr fun z hz => ?_
    simp [happ]
  · have hd : HasFDerivAt (chartAt ℂ p ∘ Ψ.symm) (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (L w)) (L w) :=
      ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hmem hw))).hasFDerivAt
    rw [hF, (hd.comp w L.hasFDerivAt).fderiv]
    show 0 < LinearMap.det ((fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (L w) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      (L : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    have h1 : (0 : ℝ) < L.det := by
      rw [hdetL]
      exact one_pos
    exact mul_pos (hΨ.det_pos _ (hmem hw)) h1
  · rw [hsrc] at hz
    simp [happ, (hax z hz).1, (hax z hz).2]
  · have hq : ∀ j : ZMod 4, quadrantPoint (CornerChart.onUniv Ψ') j =
        quadrantPoint (CornerChart.onUniv Ψ) (j + 1) := by
      intro j
      simp only [quadrantPoint, CornerChart.onUniv_symm_apply, hsymm]
      refine congrArg _ ?_
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
          show (3 : ZMod 4).val = 3 from rfl, show (1 + 1 : ZMod 4) = 2 from rfl,
          show (2 + 1 : ZMod 4) = 3 from rfl, show (3 + 1 : ZMod 4) = 0 from rfl, pow_succ] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    simp only [CornerChart.alternatingSum, hq, zero_add, show (1 + 1 : ZMod 4) = 2 from rfl,
      show (2 + 1 : ZMod 4) = 3 from rfl, show (3 + 1 : ZMod 4) = 0 from rfl] at hK ⊢
    linarith

/-- At a point of the axis of a straightening chart that is carried to a curve, the jump across
the curve is the difference of the values just left and just right of it in the chart. -/
theorem hasJump_of_axis {c : Circle → S} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 p Ψ) {θ r u : ℝ} (hr : 0 < r) (hu : |u| < 1)
    (hpar : ∀ v : ℝ, |v| < 1 → Ψ.symm v = c (Circle.exp (θ + r * v)))
    (hf : ∀ᶠ z in 𝓝 (c (Circle.exp (θ + r * u))), z ∉ range c → ∀ᶠ w in 𝓝 z, f w = f z)
    {L R : ℤ} (hL : ∀ᶠ e : ℝ in 𝓝[>] 0, f (Ψ.symm (u + e * I)) = L)
    (hR : ∀ᶠ e : ℝ in 𝓝[>] 0, f (Ψ.symm (u - e * I)) = R) :
    HasJump f c (θ + r * u) (L - R) := by
  set φ := chartAt ℂ p
  set F := φ ∘ Ψ.symm with hF
  have hu' : (u : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using hu
  have hmem : c (Circle.exp (θ + r * u)) ∈ φ.source := by
    rw [← hpar u hu]
    exact hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hu'))
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump hinj hc hv hmem hf
  obtain ⟨hjump, hpath⟩ := hn.self_of_nhds
  set D := fderiv ℝ F u with hD
  set v := coordVelocity c p (Circle.exp (θ + r * u)) with hvdef
  have hFd : HasFDerivAt F D (u : ℂ) :=
    ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hu')).hasFDerivAt
  have hline : ∀ k : ℂ, HasDerivAt (fun e : ℝ => F (u + e * k)) (D k) 0 := fun k => by
    have h1 : HasDerivAt (fun e : ℝ => (u : ℂ) + e * k) k 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const k).const_add (u : ℂ)
    exact hFd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hD1 : D 1 = r • v := by
    refine (hline 1).unique ?_
    have h1 : HasDerivAt (fun e : ℝ => θ + r * (u + e)) r 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add u).const_mul r).const_add θ
    have h2 := (hasDerivAt_coordVelocity hc hmem).scomp_of_eq (0 : ℝ) h1 (by simp)
    refine h2.congr_of_eventuallyEq ?_
    have hcu : ContinuousAt (fun e : ℝ => |u + e|) 0 := by fun_prop
    filter_upwards [hcu.preimage_mem_nhds (Iio_mem_nhds (by simpa using hu))] with e he
    simp only [hF, Function.comp_apply]
    rw [show (u : ℂ) + e * 1 = ((u + e : ℝ) : ℂ) by push_cast; ring, hpar _ he]
  have hsgn : 0 < (conj v * D I).im := by
    have hdet := hΨ.det_pos (u : ℂ) hu'
    have h3 : D = reCLM.smulRight (D 1) + imCLM.smulRight (D I) := by
      refine ContinuousLinearMap.ext fun z => ?_
      conv_lhs => rw [← re_add_im z]
      rw [← real_smul, map_add, map_smul, show (z.re : ℂ) = z.re • (1 : ℂ) by simp, map_smul]
      rfl
    rw [← hD, h3, det_reCLM_smulRight_add, hD1, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_assoc, Complex.im_ofReal_mul] at hdet
    exact pos_of_mul_pos_right hdet hr.le
  have hσc : ContinuousAt (fun e : ℝ => Ψ.symm (u + e * I)) 0 :=
    (Ψ.continuousAt_symm (x := (u : ℂ)) (hΨ.target_eq ▸ hu')).comp_of_eq
      (f := fun e : ℝ => (u : ℂ) + e * I) (by fun_prop) (by simp)
  have hev := (hpath (fun e : ℝ => Ψ.symm (u + e * I)) (by simpa using hpar u hu) hσc (D I)
    (hline I)).1 hsgn
  obtain ⟨e, he, hLe, hRe⟩ := (hev.and (hL.and hR)).exists
  rw [show (u : ℂ) + ((-e : ℝ) : ℂ) * I = u - e * I by push_cast; ring, hLe, hRe] at he
  rwa [he]

section Curves

variable {a b : Fin d → Circle → S}

/-- The union of a family of curves is closed. -/
theorem isClosed_curves (ha : IsCurveFamily a) : IsClosed (⋃ k, range (a k)) :=
  isClosed_iUnion_of_finite ha.isClosed_range

omit [RiemannSurface S] in
/-- A function constant on the regions is locally constant off the curves. -/
theorem eventually_eq_of_regions (hA : IsClosed A) (hB : IsClosed B)
    (hf : ∀ z ∉ A ∪ B, ∀ w ∈ connectedComponentIn (A ∪ B)ᶜ z, f w = f z) {z : S}
    (hz : z ∉ A ∪ B) : ∀ᶠ w in 𝓝 z, f w = f z := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  exact eventually_of_mem ((hA.union hB).isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hz)) fun w hw => hf z hz w hw

/-- Near a point of one curve off the other family the function is locally constant off that
curve. -/
theorem eventually_locallyConstant (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {i : Fin d} {θ : ℝ} (hθ : a i (Circle.exp θ) ∉ ⋃ k, range (b k)) :
    ∀ᶠ z in 𝓝 (a i (Circle.exp θ)), z ∉ range (a i) → ∀ᶠ w in 𝓝 z, f w = f z := by
  obtain ⟨U, hU, hpU, hUa⟩ := exists_isOpen_arc ha i θ (A := univ) univ_mem
  filter_upwards [hU.mem_nhds hpU, (isClosed_curves hb).isOpen_compl.mem_nhds hθ] with z hzU hzB hz
  refine eventually_eq_of_regions (isClosed_curves ha) (isClosed_curves hb) hf ?_
  rintro (h | h)
  · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 h
    obtain ⟨rfl, -⟩ := hUa k s hzU
    exact hz ⟨s, rfl⟩
  · exact hzB h

/-- The jumps next to a crossing: on the right of it the difference of the first and the fourth
quarter, on the left that of the second and the third. -/
theorem eventually_hasJump_crossing (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {p : S} {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 1 p Ψ) {i : Fin d}
    {θ r : ℝ} (hr : 0 < r) (hpar : ∀ v : ℝ, |v| < 1 → Ψ.symm v = a i (Circle.exp (θ + r * v)))
    (hax : ∀ z ∈ Ψ.source, (z ∈ ⋃ k, range (a k) ↔ (Ψ z).im = 0) ∧
      (z ∈ ⋃ k, range (b k) ↔ (Ψ z).re = 0)) :
    (∀ᶠ t in 𝓝[>] θ, HasJump f (a i) t (f (quadrantPoint (CornerChart.onUniv Ψ) 0) -
      f (quadrantPoint (CornerChart.onUniv Ψ) 3))) ∧
    ∀ᶠ t in 𝓝[<] θ, HasJump f (a i) t (f (quadrantPoint (CornerChart.onUniv Ψ) 1) -
      f (quadrantPoint (CornerChart.onUniv Ψ) 2)) := by
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hoff : ∀ u : ℝ, |u| < 1 → u ≠ 0 → a i (Circle.exp (θ + r * u)) ∉ ⋃ k, range (b k) := by
    intro u hu hu0 hB
    have hu' : (u : ℂ) ∈ Ψ.target := by rw [hΨ.target_eq]; simpa using hu
    rw [← hpar u hu] at hB
    have := (hax _ (Ψ.map_target hu')).2.1 hB
    rw [Ψ.right_inv hu'] at this
    simp at this
    exact hu0 this
  -- the values next to a point of the axis
  have hval : ∀ (j : ZMod 4) (u s : ℝ), |u| < 1 →
      (∀ e : ℝ, 0 < e → ‖(u : ℂ) + (s * e : ℝ) * I‖ < 1 →
        (u : ℂ) + (s * e : ℝ) * I ∈ HeegaardFloer.sector j) →
      ∀ᶠ e : ℝ in 𝓝[>] 0, f (Ψ.symm (u + (s * e : ℝ) * I)) =
        f (quadrantPoint (CornerChart.onUniv Ψ) j) := by
    intro j u s hu hsec
    have hcn : ContinuousAt (fun e : ℝ => ‖(u : ℂ) + (s * e : ℝ) * I‖) 0 := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (hcn.preimage_mem_nhds
      (Iio_mem_nhds (by simpa using hu))), self_mem_nhdsWithin] with e he (he0 : 0 < e)
    exact CornerChart.apply_eq_quadrantPoint hf hc (hsec e he0 he)
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  have hkey : ∀ u : ℝ, |u| < 1 → u ≠ 0 → ∀ j k : ZMod 4,
      (∀ e : ℝ, 0 < e → ‖(u : ℂ) + (1 * e : ℝ) * I‖ < 1 →
        (u : ℂ) + (1 * e : ℝ) * I ∈ HeegaardFloer.sector j) →
      (∀ e : ℝ, 0 < e → ‖(u : ℂ) + (-1 * e : ℝ) * I‖ < 1 →
        (u : ℂ) + (-1 * e : ℝ) * I ∈ HeegaardFloer.sector k) →
      HasJump f (a i) (θ + r * u) (f (quadrantPoint (CornerChart.onUniv Ψ) j) -
        f (quadrantPoint (CornerChart.onUniv Ψ) k)) := by
    intro u hu hu0 j k hj hk
    refine hasJump_of_axis (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) hΨ hr hu hpar
      (eventually_locallyConstant ha hb hf (hoff u hu hu0)) ?_ ?_
    · simpa using hval j u 1 hu hj
    · simpa [sub_eq_add_neg, neg_mul] using hval k u (-1) hu hk
  constructor
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show θ < θ + r by linarith)),
      self_mem_nhdsWithin] with t (ht : t < θ + r) (ht' : θ < t)
    have hu : |(t - θ) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_of_pos (sub_pos.2 ht')]
      linarith
    have hu0 : 0 < (t - θ) / r := div_pos (sub_pos.2 ht') hr
    have h := hkey _ hu hu0.ne' 0 3
      (fun e he hn => (Manifold3.mem_sector_iff 0 _).2 ⟨hn, by simpa using hu0, by simpa using he⟩)
      (fun e he hn => (Manifold3.mem_sector_iff 3 _).2
        ⟨hn, by simpa [hv3] using hu0, by simpa [hv3] using he⟩)
    rwa [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show θ - r < θ by linarith)),
      self_mem_nhdsWithin] with t (ht : θ - r < t) (ht' : t < θ)
    have hu : |(t - θ) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_of_neg (sub_neg.2 ht')]
      linarith
    have hu0 : (t - θ) / r < 0 := div_neg_of_neg_of_pos (sub_neg.2 ht') hr
    have h := hkey _ hu hu0.ne 1 2
      (fun e he hn => (Manifold3.mem_sector_iff 1 _).2
        ⟨hn, by simpa [hv1] using hu0, by simpa [hv1] using he⟩)
      (fun e he hn => (Manifold3.mem_sector_iff 2 _).2
        ⟨hn, by simpa [hv2] using hu0, by simpa [hv2] using he⟩)
    rwa [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h

/-- **The boundary paths on one family**: a function constant on the regions with the corners of
`x` and `y` jumps across every curve of the first family, off the second, by the passages of a
path from the point of `x` to that of `y`. -/
theorem exists_boundaryAngles (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    (hK : HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y)
    (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
    (hy : y ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k)) :
    ∃ s t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y ∧
      ∀ k θ, a k (Circle.exp θ) ∉ ⋃ j, range (b j) →
        HasJump f (a k) θ (crossCount θ (s k) (t k)) := by
  classical
  have hlift : ∀ z ∈ torus fun k => range (a k),
      ∃ s : Fin d → ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = z := by
    rintro _ ⟨P, hP, rfl⟩
    choose σ hσ using hP
    choose s hs using fun k => Circle.exp_surjective (σ k)
    exact ⟨s, congrArg _ (funext fun k => by rw [hs k, hσ k])⟩
  obtain ⟨s, hs⟩ := hlift x hx.1
  obtain ⟨t₀, ht₀⟩ := hlift y hy.1
  have hcorner : ∀ z ∈ torus fun k => range (b k), ∀ s : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = z → ∀ k θ,
      a k (Circle.exp θ) ∉ ⋃ j, range (b j) → Circle.exp (s k) ≠ Circle.exp θ := by
    rintro _ ⟨Q, hQ, rfl⟩ s hs k θ hθ he
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hs
    refine hθ ?_
    rw [← he, show a k (Circle.exp (s k)) = Q (σ.symm k) by rw [hσ]; simp]
    exact mem_iUnion.2 ⟨_, hQ _⟩
  have hcount : ∀ (s : Fin d → ℝ) (i : Fin d) (θ : ℝ),
      ((SymmetricProductSpace.points (SymmetricProductSpace.mk
        fun k => a k (Circle.exp (s k)))).count (a i (Circle.exp θ)) : ℤ) =
        if Circle.exp (s i) = Circle.exp θ then 1 else 0 := by
    intro s i θ
    rw [count_points_mk]
    have he : (Finset.univ.filter fun k => a k (Circle.exp (s k)) = a i (Circle.exp θ)) =
        if Circle.exp (s i) = Circle.exp θ then {i} else ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k = i
      · subst hk
        split_ifs with h <;> simp [(ha.injective k).eq_iff, h]
      · have hne : a k (Circle.exp (s k)) ≠ a i (Circle.exp θ) := fun h =>
          Set.disjoint_left.1 (ha.disjoint hk) ⟨_, rfl⟩ ⟨_, h.symm⟩
        split_ifs <;> simp [hne, hk]
    rw [he]
    split_ifs <;> simp
  have hone : ∀ i, ∃ m : ℤ, ∀ θ, a i (Circle.exp θ) ∉ ⋃ j, range (b j) →
      HasJump f (a i) θ (crossCount θ (s i) (t₀ i) + m) := by
    intro i
    set P : Set ℝ := {θ | a i (Circle.exp θ) ∈ ⋃ j, range (b j)}
    set J : ℝ → ℤ := fun θ => if h : ∃ n, HasJump f (a i) θ n then h.choose else 0
    have hJ : ∀ {θ : ℝ} {n : ℤ}, HasJump f (a i) θ n → J θ = n := fun {θ n} h => by
      have he : ∃ n, HasJump f (a i) θ n := ⟨n, h⟩
      simp only [J, dif_pos he]
      exact he.choose_spec.unique h
    have hex : ∀ θ ∉ P, ∃ n, ∀ᶠ t in 𝓝 θ, HasJump f (a i) t n := by
      intro θ hθ
      obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
        (ha.velocity_ne_zero i) (mem_chart_source ℂ (a i (Circle.exp θ)))
        (eventually_locallyConstant ha hb hf hθ)
      exact ⟨n, hn.mono fun t ht => ht.1⟩
    have hg : ∀ θ, ∃ m, (∀ᶠ t in 𝓝[≠] θ, J t - crossCount t (s i) (t₀ i) = m) ∧
        (θ ∉ P → J θ - crossCount θ (s i) (t₀ i) = m) := by
      intro θ
      obtain ⟨Ns, δs, hδs, hsl, hsr⟩ := exists_floor_eventually (s i) θ
      obtain ⟨Nt, δt, hδt, htl, htr⟩ := exists_floor_eventually (t₀ i) θ
      by_cases hθ : θ ∈ P
      · obtain ⟨j, u, hju⟩ := mem_iUnion.1 hθ
        obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
        obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
          (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hju.symm (U := univ) univ_mem
        obtain ⟨Ψ₀, hΨ₀, hax₀, hK₀⟩ := hK (a i (Circle.exp θ))
          ⟨mem_iUnion.2 ⟨i, _, rfl⟩, hθ⟩
        have hsum := (CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero
          hΨ hΨ₀ hax hax₀).trans hK₀
        rw [← hs, ← ht₀, hcount, hcount] at hsum
        have e1 : (if Circle.exp (s i) = Circle.exp θ then (1 : ℤ) else 0) = δs := by
          split_ifs with h
          · exact (hδs.1 h).symm
          · exact (hδs.2 h).symm
        have e2 : (if Circle.exp (t₀ i) = Circle.exp θ then (1 : ℤ) else 0) = δt := by
          split_ifs with h
          · exact (hδt.1 h).symm
          · exact (hδt.2 h).symm
        rw [e1, e2] at hsum
        obtain ⟨hjr, hjl⟩ := eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
        refine ⟨f (quadrantPoint (CornerChart.onUniv Ψ) 1) -
          f (quadrantPoint (CornerChart.onUniv Ψ) 2) - (Nt - Ns), ?_, fun h => absurd hθ h⟩
        rw [punctured_nhds_eq_nhdsWithin_sup_nhdsWithin, eventually_sup]
        constructor
        · filter_upwards [hjl, hsl, htl] with t h1 h2 h3
          rw [hJ h1, crossCount, h2, h3]
        · filter_upwards [hjr, hsr, htr] with t h1 h2 h3
          rw [hJ h1, crossCount, h2, h3]
          simp only [CornerChart.alternatingSum] at hsum
          omega
      · obtain ⟨n, hn⟩ := hex θ hθ
        refine ⟨n - crossCount θ (s i) (t₀ i), ?_, fun _ => by rw [hJ hn.self_of_nhds]⟩
        -- both counts are constant near a point without a jump
        have hflat : ∀ {z : ℝ}, Circle.exp z ≠ Circle.exp θ →
            ∀ᶠ t in 𝓝[≠] θ, ⌊(z - t) / (2 * π)⌋ = ⌊(z - θ) / (2 * π)⌋ := by
          intro z hz
          have hπ : (0 : ℝ) < 2 * π := by positivity
          have h1 : (⌊(z - θ) / (2 * π)⌋ : ℝ) < (z - θ) / (2 * π) := by
            refine lt_of_le_of_ne (Int.floor_le _) fun he => hz ?_
            refine Circle.exp_eq_exp.2 ⟨⌊(z - θ) / (2 * π)⌋, ?_⟩
            rw [he, div_mul_cancel₀ _ hπ.ne']
            ring
          have hc : Continuous fun t : ℝ => (z - t) / (2 * π) := by fun_prop
          filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
            (Ioo_mem_nhds h1 (Int.lt_floor_add_one _)))] with t ht
          exact Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
        filter_upwards [nhdsWithin_le_nhds hn, hflat (hcorner x hx.2 s hs i θ hθ),
          hflat (hcorner y hy.2 t₀ ht₀ i θ hθ)] with t h1 h2 h3
        rw [hJ h1, crossCount, crossCount, h2, h3]
    obtain ⟨m, hm⟩ := exists_eq_of_eventually_punctured hg
    refine ⟨m, fun θ hθ => ?_⟩
    obtain ⟨n, hn⟩ := hex θ hθ
    have := hm θ hθ
    rw [hJ hn.self_of_nhds] at this
    rw [show crossCount θ (s i) (t₀ i) + m = n by omega]
    exact hn.self_of_nhds
  choose m hm using hone
  refine ⟨s, fun k => t₀ k + m k * (2 * π), hs, ?_, fun k θ hθ => ?_⟩
  · rw [← ht₀]
    refine congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨m k, rfl⟩))
  · have e : crossCount θ (s k) (t₀ k + m k * (2 * π)) = crossCount θ (s k) (t₀ k) + m k := by
      have h : (2 * π : ℝ) ≠ 0 := by positivity
      rw [crossCount, crossCount, show (t₀ k + m k * (2 * π) - θ) / (2 * π) =
        (t₀ k - θ) / (2 * π) + m k by field_simp; ring, Int.floor_add_intCast]
      ring
    rw [e]
    exact hm k θ hθ

/-- **The boundary of a function on the regions**: with the corners of `x` and `y`, its jumps are
the passages of paths from `x` to `y` on the first family and from `y` to `x` on the second. -/
theorem exists_boundary (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    (hK : HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y)
    (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
    (hy : y ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k)) :
    ∃ sa ta sb tb : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (ta k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (tb k))) = x ∧
      (∀ k θ, a k (Circle.exp θ) ∉ ⋃ j, range (b j) →
        HasJump f (a k) θ (crossCount θ (sa k) (ta k))) ∧
      ∀ k θ, b k (Circle.exp θ) ∉ ⋃ j, range (a j) →
        HasJump f (b k) θ (crossCount θ (sb k) (tb k)) := by
  obtain ⟨sa, ta, h1, h2, h3⟩ := exists_boundaryAngles ha hb hab hf hK hx hy
  have hba : Crosses b a := fun i j s t h h0 => hab j i t s h.symm (by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    linarith)
  obtain ⟨sb, tb, h4, h5, h6⟩ := exists_boundaryAngles hb ha hba
    (by rwa [union_comm]) hK.swap ⟨hy.2, hy.1⟩ ⟨hx.2, hx.1⟩
  exact ⟨sa, ta, sb, tb, h1, h2, h4, h5, h3, h6⟩

end Curves

end DomainBoundary

end FloerAnalysis
