/-
Balls around the double points of a singular link, from coordinates near them.
-/
import Canon.Lemmas.Checks.DoublePoints.Unfolding
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# From coordinates near a double point to a ball

Coordinates near a double point of a singular link in which the two strands run along axes give a
ball around it in which there is nothing else of the singular link: by compactness a small ball in
the coordinates has this property, and it is stretched to the whole of `ℝ³`.

## Main results

* `Checks.DoublePoints.IsCrossingChart.exists_crossingBall`: coordinates give a ball.
* `Checks.DoublePoints.exists_crossingBalls_of_charts`: disjoint balls around all double points.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Clasper Filter

noncomputable section

namespace Checks.DoublePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}

/-- Read in the coordinates `φ`, the curves of `γ` run at the parameter `x` along the `i`-th axis,
in the direction in which the coordinate grows. -/
def IsAlong (γ : SingularLink I M P c) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (i : Fin 3) (x : CurveParam a c) : Prop :=
  ∃ s r : ℝ, φ (γ.curves x) = s • EuclideanSpace.single i 1 ∧ 0 < r ∧
    velocity I γ.curves x = r • coordVector I φ i (s • EuclideanSpace.single i 1)

/-- `φ` are positively oriented coordinates near the interior point `p`, in which the strand of `γ`
through the parameter `x₀` runs along the first coordinate axis and the strand through `y₀` along
the second one, both in the direction in which the coordinate grows. -/
structure IsCrossingChart (o : Manifold.Orientation I M) (γ : SingularLink I M P c) (p : M)
    (x₀ y₀ : CurveParam a c) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  contMDiffOn : ContMDiffOn I (𝓡 3) ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) I ∞ φ.symm φ.target
  source_subset : φ.source ⊆ I.interior M
  mem_source : p ∈ φ.source
  map_eq : φ p = 0
  isPositiveFrame : IsPositiveFrame o p fun i => coordVector I φ i 0
  along_first : ∀ᶠ x in 𝓝 x₀, IsAlong γ φ 0 x
  along_second : ∀ᶠ y in 𝓝 y₀, IsAlong γ φ 1 y

/-! ### Stretching a ball -/

section Stretch

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {δ : ℝ}

/-- The diffeomorphism of the space onto a ball moves every point on its ray. -/
theorem univBall_apply (hδ : 0 < δ) (v : V) :
    OpenPartialHomeomorph.univBall (0 : V) δ v = (δ * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • OpenPartialHomeomorph.univUnitBall v +ᵥ (0 : V) = _
  rw [OpenPartialHomeomorph.univUnitBall_apply, smul_smul, vadd_eq_add, add_zero]

/-- On a ray the diffeomorphism of the space onto a ball is increasing. -/
theorem exists_hasDerivAt_univBall (hδ : 0 < δ) {v : V} (hv : ‖v‖ = 1) (s : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      HasDerivAt (fun t : ℝ => OpenPartialHomeomorph.univBall (0 : V) δ (t • v)) (r • v) s := by
  have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (s / √(1 + s ^ 2)) s := by
    have := ((hasDerivAt_pow 2 s).const_add 1).sqrt (by positivity)
    convert this using 1
    rw [Nat.cast_two, Nat.add_one_sub_one, pow_one, mul_div_mul_left _ _ two_ne_zero]
  have h0 : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 := (((hasDerivAt_id s).div h1 h0.ne').const_mul δ).smul_const v
  refine ⟨_, ?_, h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  · refine mul_pos hδ (div_pos ?_ (by positivity))
    rw [one_mul, sub_pos, id, ← mul_div_assoc, div_lt_iff₀ h0, Real.mul_self_sqrt (by positivity)]
    linarith [sq s]
  · simp only [univBall_apply hδ, norm_smul, hv, smul_smul, mul_one, Real.norm_eq_abs, sq_abs,
      Pi.div_apply, id]
    congr 1
    ring

end Stretch

/-! ### Parameters near the preimages of a double point -/

/-- A property of points that holds near a parameter holds near every parameter of the same
point. -/
theorem eventually_of_sameParam {x y : CurveParam a c} (h : SameParam x y)
    {Q : CurveParam a c → Prop} (hQ : ∀ z w, SameParam z w → Q w → Q z) (hy : ∀ᶠ z in 𝓝 y, Q z) :
    ∀ᶠ z in 𝓝 x, Q z := by
  rcases x with p | ⟨j, s⟩ <;> rcases y with q | ⟨j', s'⟩
  · rwa [sameParam_inl_inl.1 h]
  · exact absurd h not_sameParam_inl_inr
  · exact absurd h not_sameParam_inr_inl
  · obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 h
    simp only at h1 hn
    subst h1
    let τ : CurveParam a c → CurveParam a c := Sum.map id fun q => (q.1, q.2 - n * (2 * Real.pi))
    have hτ : Continuous τ := by fun_prop
    have hτ0 : τ (Sum.inr (j, s)) = Sum.inr (j, s') := by
      simp only [τ, Sum.map_inr]
      rw [← hn, sub_sub_cancel]
    filter_upwards [hτ.continuousAt.eventually (hτ0 ▸ hy)] with z hz
    refine hQ z (τ z) ?_ hz
    rcases z with q | q
    · exact SameParam.refl _
    · exact sameParam_inr_inr.2 ⟨rfl, n, by simp⟩

/-- A compact set of parameters that contains a parameter of every point. -/
theorem exists_isCompact :
    ∃ K : Set (CurveParam a c), IsCompact K ∧ ∀ x, ∃ y ∈ K, SameParam x y := by
  refine ⟨range Sum.inl ∪ Sum.inr '' (univ ×ˢ Icc 0 (2 * Real.pi)),
    (isCompact_range continuous_inl).union ((isCompact_univ.prod isCompact_Icc).image
      continuous_inr), fun x => ?_⟩
  rcases x with q | ⟨j, s⟩
  · exact ⟨_, Or.inl ⟨q, rfl⟩, SameParam.refl _⟩
  · have hp : 0 < 2 * Real.pi := Real.two_pi_pos
    have h := toIcoMod_mem_Ico hp 0 s
    refine ⟨Sum.inr (j, toIcoMod hp 0 s), Or.inr ⟨(j, toIcoMod hp 0 s), ⟨mem_univ _, h.1,
      by simpa using h.2.le⟩, rfl⟩, sameParam_inr_inr.2 ⟨rfl, toIcoDiv hp 0 s, ?_⟩⟩
    simp [self_sub_toIcoMod hp 0 s]

variable {o : Manifold.Orientation I M} {γ : SingularLink I M P c} {p : M}
  {x₀ y₀ : CurveParam a c} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

omit [IsManifold I 1 M] in
/-- Whether the curves run along an axis does not depend on the parameter of a point. -/
theorem IsAlong.of_sameParam {i : Fin 3} {x y : CurveParam a c} (h : SameParam x y)
    (hy : IsAlong γ φ i y) : IsAlong γ φ i x := by
  obtain ⟨s, r, hs, hr, hv⟩ := hy
  exact ⟨s, r, (congrArg φ (γ.curves_eq_of_sameParam x y h)).trans hs, hr,
    (γ.velocity_eq_of_sameParam h).trans hv⟩

/-- Near a double point the curves run along one of the two axes. -/
theorem IsCrossingChart.eventually (hφ : IsCrossingChart o γ p x₀ y₀ φ)
    (hp : ∀ x, γ.curves x = p → SameParam x x₀ ∨ SameParam x y₀) :
    ∀ᶠ q in 𝓝 p, ∀ x, γ.curves x = q →
      (∀ᶠ z in 𝓝 x, IsAlong γ φ 0 z) ∨ ∀ᶠ z in 𝓝 x, IsAlong γ φ 1 z := by
  have := γ.t2Space
  obtain ⟨K, hK, hK'⟩ := exists_isCompact (a := a) (c := c)
  let A : Fin 3 → Set (CurveParam a c) := fun i => interior {x | IsAlong γ φ i x}
  have hA : ∀ i x, x ∈ A i ↔ ∀ᶠ z in 𝓝 x, IsAlong γ φ i z := fun i x => mem_interior_iff_mem_nhds
  have hC : IsCompact (K \ (A 0 ∪ A 1)) := hK.diff (isOpen_interior.union isOpen_interior)
  have hne : p ∉ γ.curves '' (K \ (A 0 ∪ A 1)) := by
    rintro ⟨x, ⟨-, hx⟩, hxp⟩
    refine hx ?_
    rcases hp x hxp with h | h
    · exact Or.inl ((hA _ _).2 (eventually_of_sameParam h (fun _ _ => IsAlong.of_sameParam)
        hφ.along_first))
    · exact Or.inr ((hA _ _).2 (eventually_of_sameParam h (fun _ _ => IsAlong.of_sameParam)
        hφ.along_second))
  filter_upwards [(hC.image (continuous_curves γ)).isClosed.isOpen_compl.mem_nhds hne]
    with q hq x hx
  obtain ⟨y, hy, hxy⟩ := hK' x
  have h1 : y ∈ A 0 ∪ A 1 := by_contra fun h =>
    hq ⟨y, ⟨hy, h⟩, (γ.curves_eq_of_sameParam x y hxy).symm.trans hx⟩
  simp only [mem_union, hA] at h1
  exact h1.imp (eventually_of_sameParam hxy fun _ _ => IsAlong.of_sameParam)
    (eventually_of_sameParam hxy fun _ _ => IsAlong.of_sameParam)

omit [IsManifold I 1 M] in
/-- The coordinate vectors of stretched coordinates, along the axes. -/
theorem exists_coordVector_trans (hφ : ContMDiffOn (𝓡 3) I ∞ φ.symm φ.target) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball 0 δ ⊆ φ.target) (i : Fin 3) (s : ℝ) : ∃ r : ℝ, 0 < r ∧
      coordVector I (φ.trans (OpenPartialHomeomorph.univBall 0 δ).symm) i
        (s • EuclideanSpace.single i 1) = r • coordVector I φ i
          (OpenPartialHomeomorph.univBall 0 δ (s • EuclideanSpace.single i 1)) := by
  set T := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) δ with hT
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1 with he
  obtain ⟨r, hr, hd⟩ := exists_hasDerivAt_univBall hδ (v := e) (by simp [he]) s
  have h1 : DifferentiableAt ℝ T (s • e) :=
    (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) _
  have h2 : HasDerivAt (fun t : ℝ => t • e) e s := by
    simpa using (hasDerivAt_id s).smul_const e
  have h3 : fderiv ℝ T (s • e) e = r • e := (h1.hasFDerivAt.comp_hasDerivAt s h2).unique hd
  have h4 : T (s • e) ∈ φ.target := hball (by
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hδ]
    exact T.map_source (by simp [hT]))
  have h5 : MDifferentiableAt (𝓡 3) I φ.symm (T (s • e)) :=
    (hφ.contMDiffAt (φ.open_target.mem_nhds h4)).mdifferentiableAt (by simp)
  refine ⟨r, hr, ?_⟩
  refine (mfderiv_comp_apply (f := T) (g := φ.symm) (s • e) h5 h1.mdifferentiableAt e).trans ?_
  have h6 : mfderiv (𝓡 3) (𝓡 3) T (s • e) e = r • e := by
    rw [mfderiv_eq_fderiv]
    exact h3
  refine (congrArg (mfderiv (𝓡 3) I φ.symm (T (s • e))) h6).trans ?_
  exact map_smul (mfderiv (𝓡 3) I φ.symm (T (s • e))) r e

omit [IsManifold I 1 M] in
/-- A point on an axis in the coordinates `φ` is on the same axis in the stretched coordinates. -/
theorem IsAlong.trans (hφ : ContMDiffOn (𝓡 3) I ∞ φ.symm φ.target) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball 0 δ ⊆ φ.target) {i : Fin 3} {x : CurveParam a c} (hx : IsAlong γ φ i x)
    (hxδ : φ (γ.curves x) ∈ Metric.ball 0 δ) :
    IsAlong γ (φ.trans (OpenPartialHomeomorph.univBall 0 δ).symm) i x := by
  obtain ⟨s, r, hs, hr, hv⟩ := hx
  set T := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) δ with hT
  have h1 : φ (γ.curves x) ∈ T.target := by
    rwa [hT, OpenPartialHomeomorph.univBall_target _ hδ]
  have h2 := T.right_inv h1
  rw [hT, univBall_apply hδ, ← hT] at h2
  set w := T.symm (φ (γ.curves x)) with hw
  have h3 : 0 < δ * (√(1 + ‖w‖ ^ 2))⁻¹ := mul_pos hδ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  have h4 : w = ((δ * (√(1 + ‖w‖ ^ 2))⁻¹)⁻¹ * s) • EuclideanSpace.single i 1 := by
    rw [mul_smul, ← hs, ← h2, inv_smul_smul₀ h3.ne']
  obtain ⟨r', hr', hv'⟩ := exists_coordVector_trans hφ hδ hball i ((δ * (√(1 + ‖w‖ ^ 2))⁻¹)⁻¹ * s)
  rw [← h4, ← hT, T.right_inv h1, hs] at hv'
  refine ⟨_, r * r'⁻¹, h4, mul_pos hr (inv_pos.2 hr'), ?_⟩
  rw [← h4, hv', smul_smul, inv_mul_cancel_right₀ hr'.ne', hv]

/-- The curves run along two axes only at the centre, and not in the same direction. -/
theorem IsCrossingChart.not_isAlong (hφ : IsCrossingChart o γ p x₀ y₀ φ) {x : CurveParam a c}
    (h0 : IsAlong γ φ 0 x) (h1 : IsAlong γ φ 1 x) : False := by
  obtain ⟨s, r, hs, hr, hv⟩ := h0
  obtain ⟨s', r', hs', -, hv'⟩ := h1
  rw [hs] at hs'
  have e0 : s = 0 := by simpa using congrFun (congrArg WithLp.ofLp hs') 0
  have e1 : s' = 0 := by simpa using (congrFun (congrArg WithLp.ofLp hs') 1).symm
  rw [hv, e0, e1, zero_smul, zero_smul] at hv'
  have hl := hφ.isPositiveFrame.linearIndependent
  rw [Fintype.linearIndependent_iff] at hl
  refine hr.ne' (hl ![r, -r', 0] ?_ 0)
  simp [Fin.sum_univ_three, hv']

/-- **Near a double point with coordinates there is a ball around it**, in every neighbourhood. -/
theorem IsCrossingChart.exists_crossingBall (hφ : IsCrossingChart o γ p x₀ y₀ φ)
    (hp : ∀ x, γ.curves x = p → SameParam x x₀ ∨ SameParam x y₀) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ B : CrossingBall o γ p, B.coord.source ⊆ U := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.target := hφ.map_eq ▸ φ.map_source hφ.mem_source
  have hs0 : φ.symm 0 = p := by rw [← hφ.map_eq, φ.left_inv hφ.mem_source]
  have hc := (φ.continuousAt_symm h0).eventually
    (p := fun q => (∀ x, γ.curves x = q →
      (∀ᶠ z in 𝓝 x, IsAlong γ φ 0 z) ∨ ∀ᶠ z in 𝓝 x, IsAlong γ φ 1 z) ∧ q ∈ U)
    (hs0.symm ▸ (hφ.eventually hp).and hU)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and (φ.open_target.mem_nhds h0))
  have hball : Metric.ball 0 δ ⊆ φ.target := fun v hv => (hδ' v hv).2
  set T := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) δ with hT
  have hTt : T.target = Metric.ball 0 δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hTs : ∀ v, T v ∈ Metric.ball 0 δ := fun v => hTt ▸ T.map_source (by simp [hT])
  have hsource : (φ.trans T.symm).source = φ.source ∩ φ ⁻¹' Metric.ball 0 δ := by
    rw [OpenPartialHomeomorph.trans_source, T.symm_source, hTt]
  have hmem : ∀ x, γ.curves x ∈ (φ.trans T.symm).source →
      (∀ᶠ z in 𝓝 x, IsAlong γ φ 0 z) ∨ ∀ᶠ z in 𝓝 x, IsAlong γ φ 1 z := fun x hx => by
    rw [hsource] at hx
    exact (hδ' _ hx.2).1.1 x (φ.left_inv hx.1).symm
  have hopen : IsOpen (γ.curves ⁻¹' (φ.trans T.symm).source) :=
    (φ.trans T.symm).open_source.preimage (continuous_curves γ)
  refine ⟨{
    coord := φ.trans T.symm
    first := γ.curves ⁻¹' (φ.trans T.symm).source ∩ {x | ∀ᶠ z in 𝓝 x, IsAlong γ φ 0 z}
    second := γ.curves ⁻¹' (φ.trans T.symm).source ∩ {x | ∀ᶠ z in 𝓝 x, IsAlong γ φ 1 z}
    target_eq := ?_
    contMDiffOn_coord := ?_
    contMDiff_symm := ?_
    mem_source := ?_
    coord_self := ?_
    isPositiveFrame := ?_
    isOpen_first := hopen.inter isOpen_setOfPred_eventually_nhds
    isOpen_second := hopen.inter isOpen_setOfPred_eventually_nhds
    disjoint := ?_
    union_eq := ?_
    along_first := ?_
    along_second := ?_ }, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, T.symm_target, hT,
      OpenPartialHomeomorph.univBall_source, univ_inter]
    exact eq_univ_of_forall fun v => hball (hTs v)
  · have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T.symm (Metric.ball 0 δ) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
    rw [hsource]
    exact h1.comp (hφ.contMDiffOn.mono inter_subset_left) fun q hq => hq.2
  · exact hφ.contMDiffOn_symm.comp_contMDiff OpenPartialHomeomorph.contDiff_univBall.contMDiff
      fun v => hball (hTs v)
  · rw [hsource]
    exact ⟨hφ.mem_source, by simpa [hφ.map_eq] using hδ⟩
  · show T.symm (φ p) = 0
    rw [hφ.map_eq]
    exact OpenPartialHomeomorph.univBall_symm_apply_center _ _
  · choose r hr hv using fun i => exists_coordVector_trans hφ.contMDiffOn_symm hδ hball i 0
    simp only [zero_smul, OpenPartialHomeomorph.univBall_apply_zero] at hv
    simp only [hT, hv]
    exact isPositiveFrame_smul hφ.isPositiveFrame hr
  · exact disjoint_left.2 fun x hx hx' => hφ.not_isAlong hx.2.self_of_nhds hx'.2.self_of_nhds
  · rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x hx => hmem x hx
  · rintro x ⟨hx, hx'⟩
    rw [mem_preimage, hsource] at hx
    obtain ⟨s, r, hs, hr, hv⟩ := hx'.self_of_nhds.trans hφ.contMDiffOn_symm hδ hball hx.2
    rw [smul_single_zero] at hs hv
    exact ⟨s, r, hs, hr, hv⟩
  · rintro x ⟨hx, hx'⟩
    rw [mem_preimage, hsource] at hx
    obtain ⟨s, r, hs, hr, hv⟩ := hx'.self_of_nhds.trans hφ.contMDiffOn_symm hδ hball hx.2
    rw [smul_single_one] at hs hv
    exact ⟨s, r, hs, hr, hv⟩
  · show (φ.trans T.symm).source ⊆ U
    rw [hsource]
    intro q hq
    rw [← φ.left_inv hq.1]
    exact (hδ' _ hq.2).1.2

/-- If there are coordinates near every double point, there are disjoint balls around them. -/
theorem exists_crossingBalls_of_charts (h : ∀ p ∈ γ.doublePoints, ∃ x y φ, ¬SameParam x y ∧
      γ.curves x = p ∧ γ.curves y = p ∧ IsCrossingChart o γ p x y φ) :
    ∃ b : ∀ p : γ.doublePoints, CrossingBall o γ (p : M),
      Pairwise fun p q => Disjoint (b p).coord.source (b q).coord.source := by
  have := γ.t2Space
  obtain ⟨U, hU, hd⟩ := γ.doublePoints.finite_toSet.t2_separation
  have hb : ∀ p : γ.doublePoints, ∃ B : CrossingBall o γ (p : M), B.coord.source ⊆ U p := by
    rintro ⟨p, hp⟩
    obtain ⟨x, y, φ, hxy, hx, hy, hφ⟩ := h p hp
    refine hφ.exists_crossingBall (fun z hz => ?_) ((hU p).2.mem_nhds (hU p).1)
    rcases γ.sameParam_of_eq x z y (hx.trans hz.symm) (hz.trans hy.symm) with h | h | h
    exacts [Or.inl h.symm, Or.inr h, absurd h hxy]
  choose b hb using hb
  exact ⟨b, fun p q hpq => (hd p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).mono (hb p) (hb q)⟩

end Checks.DoublePoints
