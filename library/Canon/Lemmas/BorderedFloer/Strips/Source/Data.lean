/-
Deformation discs for a map to the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Deform

/-!
# Existence of the deformation discs

A map to the strip has finitely many points inside near which it is not injective; they hold all
its critical points, and about them it is a power in coordinates.  So for given points on the two
lines there are disjoint discs about those points of the source, with cut-offs, and disjoint discs
about the given points that the map does not take in them.

## Main results

* `BorderedRiemannSurface.deriv_change_ne_zero`: changes of coordinates have non-zero derivative.
* `StripCover.IsStripMap.finite_not_injOn`: the finiteness.
* `BorderedFloer.Strips.exists_deformationData`: the discs, in given neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BorderedRiemannSurface

open EuclideanHalfSpace DiscBranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X]

/-- Inside, a change of coordinates is holomorphic with non-zero derivative. -/
theorem deriv_change_ne_zero {e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) (he' : e' ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ}
    (hz : 0 < z.im) (ht : ofComplex z ∈ (e.symm ≫ₕ e').source) :
    DifferentiableAt ℂ (fun w => coord e' (param e w)) z ∧
      deriv (fun w => coord e' (param e w)) z ≠ 0 := by
  have hdiff : ∀ {e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)},
      e ∈ atlas (EuclideanHalfSpace 2) X → e' ∈ atlas (EuclideanHalfSpace 2) X → ∀ {z : ℂ},
      0 < z.im → ofComplex z ∈ (e.symm ≫ₕ e').source →
      DifferentiableAt ℂ (fun w => coord e' (param e w)) z := fun {e e'} he he' {z} hz ht =>
    (BorderedRiemannSurface.isHolomorphicInside e he e' he').differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_im).inter
        ((e.symm ≫ₕ e').open_source.preimage continuous_ofComplex)).mem_nhds ⟨hz, ht⟩)
  refine ⟨hdiff he he' hz ht, fun h0 => ?_⟩
  set g := fun w => coord e' (param e w)
  have hp : param e z ∈ e.source := e.map_target ht.1
  have hp' : param e z ∈ e'.source := ht.2
  have hgz : 0 < (g z).im := (coord_im_nonneg e' _).lt_of_ne' fun h => hz.ne' <| by
    have h1 := (coord_im_eq_zero_iff he hp).2 ((coord_im_eq_zero_iff he' hp').1 h)
    rwa [coord_param e ⟨hz.le, ht.1⟩] at h1
  have hback : DifferentiableAt ℂ (fun w => coord e (param e' w)) (g z) := by
    refine hdiff he' he hgz ⟨?_, ?_⟩
    · exact (coord_mem_half e' hp').2
    · show param e' (g z) ∈ e.source
      rw [param_coord e' hp']
      exact hp
  have hid : ((fun w => coord e (param e' w)) ∘ g) =ᶠ[𝓝 z] id := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.symm ≫ₕ e').open_source.preimage continuous_ofComplex)).mem_nhds ⟨hz, ht⟩] with w hw
    show coord e (param e' (coord e' (param e w))) = w
    rw [param_coord e' (q := param e w) hw.2.2, coord_param e ⟨hw.1.le, hw.2.1⟩]
  have h1 := (hback.hasDerivAt.comp z (hdiff he he' hz ht).hasDerivAt).congr_of_eventuallyEq
    hid.symm
  rw [h0, mul_zero] at h1
  exact one_ne_zero ((hasDerivAt_id z).unique h1)

end BorderedRiemannSurface

namespace StripCover.IsStripMap

open EuclideanHalfSpace DiscBranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}

/-- There are only finitely many points inside near which the map is not injective. -/
theorem finite_not_injOn [CompactSpace X] (hv : IsStripMap v P Q) :
    {q | q ∉ (𝓡∂ 2).boundary X ∧ ∀ U ∈ 𝓝 q, ¬ InjOn v U}.Finite := by
  refine (hv.isDiscMap.finite_not_isSimplePoint hv.isNowhereConstant).subset fun q hq hs => ?_
  obtain ⟨U, hU, hinj⟩ := hs
  have hqpq : q ∉ P ∪ Q := fun h => hq.1 (hv.subset_boundary h)
  refine hq.2 (U ∩ (P ∪ Q)ᶜ) (inter_mem hU (hv.finite.isClosed.isOpen_compl.mem_nhds hqpq))
    fun a ha b hb h => hinj ha.1 hb.1 ?_
  rw [completion_of_notMem ha.2, completion_of_notMem hb.2, h]

/-- About a point inside, in every coordinate, the map is a power of a holomorphic coordinate, of
exponent one only if it is injective near the point. -/
theorem exists_disc (hv : IsStripMap v P Q) {q : X} (hq : q ∉ (𝓡∂ 2).boundary X) {N : Set X}
    (hN : N ∈ 𝓝 q) :
    ∃ (n : ℕ) (Φ : OpenPartialHomeomorph X ℂ), 0 < n ∧ q ∈ Φ.source ∧ Φ q = 0 ∧ Φ.source ⊆ N ∧
      (∀ p ∈ Φ.source, p ∉ (𝓡∂ 2).boundary X ∧ v p = v q + Φ p ^ n) ∧
      (∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
        param e z ∈ Φ.source → DifferentiableAt ℂ (fun w => Φ (param e w)) z ∧
          deriv (fun w => Φ (param e w)) z ≠ 0) ∧
      (n = 1 → InjOn v Φ.source) := by
  set e₀ := chartAt (EuclideanHalfSpace 2) q
  have he₀ : e₀ ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  have hqe : q ∈ e₀.source := mem_chart_source _ q
  set z₀ := coord e₀ q
  have hz₀ : 0 < z₀.im := (coord_im_nonneg e₀ q).lt_of_ne' fun h =>
    hq ((coord_im_eq_zero_iff he₀ hqe).1 h)
  set f : ℂ → ℂ := fun z => v (param e₀ z)
  have hfq : f z₀ = v q := congrArg v (param_coord e₀ hqe)
  have hD : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e₀.target} ∈ 𝓝 z₀ :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e₀)).mem_nhds
      ⟨hz₀, (coord_mem_half e₀ hqe).2⟩
  have hfa : AnalyticAt ℂ f z₀ := (hv.holomorphic e₀ he₀).analyticAt hD
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀ := fun hcon => hv.isNowhereConstant q <| by
    filter_upwards [((continuousOn_coord e₀).continuousAt
      (e₀.open_source.mem_nhds hqe)).eventually hcon, e₀.open_source.mem_nhds hqe,
      hv.finite.isClosed.isOpen_compl.mem_nhds fun h => hq (hv.subset_boundary h)]
      with r hr hrs hrpq
    rw [completion_of_notMem hrpq, completion_of_notMem fun h => hq (hv.subset_boundary h)]
    simp only [f] at hr
    rw [param_coord e₀ hrs, param_coord e₀ hqe] at hr
    rw [hr]
  obtain ⟨n, φ, hn, hφ, hφ0, hφd, hpow⟩ := HolomorphicLocalFibres.exists_coordinate_pow hfa hne
  have hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hφd
  set T := hs.toOpenPartialHomeomorph φ
  have hT : (T : ℂ → ℂ) = φ := hs.toOpenPartialHomeomorph_coe
  have hgood : ∀ᶠ z in 𝓝 z₀, z ∈ T.source ∧ (0 < z.im ∧ ofComplex z ∈ e₀.target) ∧
      param e₀ z ∈ N ∧ f z = f z₀ + φ z ^ n ∧ AnalyticAt ℂ φ z ∧ deriv φ z ≠ 0 :=
    (T.open_source.eventually_mem hs.mem_toOpenPartialHomeomorph_source).and <|
      (eventually_of_mem hD fun _ h => h).and <|
      (((continuousOn_param e₀).continuousAt ((isOpen_preimage_target e₀).mem_nhds
        (coord_mem_half e₀ hqe).2)).eventually
          (show ∀ᶠ p in 𝓝 (param e₀ z₀), p ∈ N by rw [param_coord e₀ hqe]; exact hN)).and <|
      hpow.and <| hφ.eventually_analyticAt.and (hφ.deriv.continuousAt.eventually_ne hφd)
  obtain ⟨W, hWsub, hWo, hzW⟩ := _root_.eventually_nhds_iff.1 hgood
  have hcp : ∀ z ∈ W, coord e₀ (param e₀ z) = z := fun z hz =>
    coord_param e₀ ⟨(hWsub z hz).2.1.1.le, (hWsub z hz).2.1.2⟩
  let Φ : OpenPartialHomeomorph X ℂ :=
    { toFun := fun p => φ (coord e₀ p)
      invFun := fun w => param e₀ (T.symm w)
      source := e₀.source ∩ coord e₀ ⁻¹' W
      target := T.target ∩ T.symm ⁻¹' W
      map_source' := fun p hp => by
        have h1 := (hWsub _ hp.2).1
        refine ⟨hT ▸ T.map_source h1, ?_⟩
        show T.symm (φ (coord e₀ p)) ∈ W
        rw [← hT, T.left_inv h1]
        exact hp.2
      map_target' := fun w hw => by
        refine ⟨param_mem_source e₀ ⟨(hWsub _ hw.2).2.1.1.le, (hWsub _ hw.2).2.1.2⟩, ?_⟩
        show coord e₀ (param e₀ (T.symm w)) ∈ W
        rw [hcp _ hw.2]
        exact hw.2
      left_inv' := fun p hp => by
        rw [← hT, T.left_inv (hWsub _ hp.2).1, param_coord e₀ hp.1]
      right_inv' := fun w hw => by rw [hcp _ hw.2, ← hT, T.right_inv hw.1]
      open_source := (continuousOn_coord e₀).isOpen_inter_preimage e₀.open_source hWo
      open_target := T.continuousOn_symm.isOpen_inter_preimage T.open_target hWo
      continuousOn_toFun := fun p hp => ((hWsub _ hp.2).2.2.2.2.1.continuousAt.comp
        ((continuousOn_coord e₀).continuousAt
          (e₀.open_source.mem_nhds hp.1))).continuousWithinAt
      continuousOn_invFun := (continuousOn_param e₀).comp
        (T.continuousOn_symm.mono inter_subset_left) fun w hw => (hWsub _ hw.2).2.1.2 }
  have hval : ∀ p ∈ Φ.source, v p = v q + Φ p ^ n := fun p hp => by
    have h := (hWsub _ hp.2).2.2.2.1
    simp only [f] at h
    rw [param_coord e₀ hp.1, param_coord e₀ hqe] at h
    exact h
  refine ⟨n, Φ, hn, ⟨hqe, hzW⟩, hφ0, fun p hp => ?_, fun p hp => ⟨fun hb => ?_, hval p hp⟩,
    fun e he z hz ht hp => ?_, fun h1 a ha b hb h => ?_⟩
  · rw [← param_coord e₀ hp.1]
    exact (hWsub _ hp.2).2.2.1
  · exact (hWsub _ hp.2).2.1.1.ne' ((coord_im_eq_zero_iff he₀ hp.1).2 hb)
  · obtain ⟨hd, hd'⟩ :=
      BorderedRiemannSurface.deriv_change_ne_zero he he₀ hz ⟨ht, hp.1⟩
    obtain ⟨-, -, -, -, ha, ha'⟩ := hWsub _ hp.2
    have h := ha.differentiableAt.hasDerivAt.comp z hd.hasDerivAt
    exact ⟨h.differentiableAt, h.deriv.symm ▸ mul_ne_zero ha' hd'⟩
  · rw [hval a ha, hval b hb, h1, pow_one, pow_one] at h
    exact Φ.injOn ha hb (add_left_cancel h)

/-- Where the map is injective near a point inside its derivative is not zero. -/
theorem deriv_ne_zero_of_injOn (hv : IsStripMap v P Q)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im) (ht : ofComplex z ∈ e.target)
    {U : Set X} (hU : U ∈ 𝓝 (param e z)) (hinj : InjOn v U) :
    deriv (fun w => v (param e w)) z ≠ 0 := by
  intro h0
  have hnb : param e z ∉ (𝓡∂ 2).boundary X := fun h => hz.ne' <| by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.le, ht⟩)).2 h
    rwa [coord_param e ⟨hz.le, ht⟩] at h1
  obtain ⟨n, Φ, hn, hpΦ, hΦ0, hΦN, hΦv, hΦh, -⟩ := hv.exists_disc hnb hU
  obtain ⟨hd, hd'⟩ := hΦh e he z hz ht hpΦ
  have hev : (fun w => v (param e w)) =ᶠ[𝓝 z]
      fun w => v (param e z) + Φ (param e w) ^ n := by
    filter_upwards [((continuousOn_param e).continuousAt
      ((isOpen_preimage_target e).mem_nhds ht)).eventually (Φ.open_source.mem_nhds hpΦ)]
      with w hw using (hΦv _ hw).2
  rcases Nat.lt_or_ge 1 n with h | h
  · -- a power with exponent at least two is not injective near its centre
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (Φ.open_target.mem_nhds (hΦ0 ▸ Φ.map_source hpΦ))
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
      ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
    set a : ℂ := ((δ / 2 : ℝ) : ℂ)
    have ha : ‖a‖ = δ / 2 := by simp [a, abs_of_pos hδ]
    have hmem1 : a ∈ Φ.target := hsub (mem_ball_zero_iff.2 (by linarith))
    have hmem2 : ζ * a ∈ Φ.target := hsub (mem_ball_zero_iff.2 (by
      rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)]
      linarith))
    have hva : v (Φ.symm a) = v (Φ.symm (ζ * a)) := by
      rw [(hΦv _ (Φ.map_target hmem1)).2, (hΦv _ (Φ.map_target hmem2)).2, Φ.right_inv hmem1,
        Φ.right_inv hmem2, mul_pow, hζ.pow_eq_one, one_mul]
    have h1 := congrArg Φ (hinj (hΦN (Φ.map_target hmem1)) (hΦN (Φ.map_target hmem2)) hva)
    rw [Φ.right_inv hmem1, Φ.right_inv hmem2] at h1
    refine hζ.ne_one h (mul_right_cancel₀ (b := a) ?_ ?_)
    · intro ha0
      rw [ha0, norm_zero] at ha
      linarith
    · rw [one_mul]
      exact h1.symm
  · obtain rfl : n = 1 := by omega
    rw [hev.deriv_eq] at h0
    simp only [pow_one, deriv_const_add'] at h0
    exact hd' h0

end StripCover.IsStripMap

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {P Q : Set X}

/-- **The discs.** For finitely many given points of the two lines there are deformation discs
about the points inside near which the map is not injective, the discs of the given points being
disjoint. -/
theorem exists_deformationData (hv : StripCover.IsStripMap v P Q) {κ : Type*} [Finite κ]
    {c : κ → ℂ} (hc : Function.Injective c) (hline : ∀ l, (c l).re = 0 ∨ (c l).re = 1)
    {N : X → Set X} (hN : ∀ q, N q ∈ 𝓝 q) :
    ∃ S : Finset X, (∀ q, q ∈ S ↔ q ∉ (𝓡∂ 2).boundary X ∧ ∀ U ∈ 𝓝 q, ¬ InjOn v U) ∧
      ∃ D : DeformationData v S κ, D.centre = c ∧
        (∀ i : S, D.value i = v i ∧ (i : X) ∈ (D.disc i).source ∧ D.disc i i = 0 ∧
          2 ≤ D.order i ∧ (D.disc i).source ⊆ N i) ∧
        Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
          (closedBall (D.centre l') (D.bump l').rOut) := by
  cases nonempty_fintype κ
  have hfin := hv.finite_not_injOn
  refine ⟨hfin.toFinset, fun q => hfin.mem_toFinset, ?_⟩
  set S := hfin.toFinset
  have hS : ∀ {q}, q ∈ S → q ∉ (𝓡∂ 2).boundary X ∧ ∀ U ∈ 𝓝 q, ¬ InjOn v U :=
    fun h => hfin.mem_toFinset.1 h
  obtain ⟨W, hW, hWd⟩ := S.finite_toSet.t2_separation
  -- the margin of each branch value from the lines
  set m : X → ℝ := fun q => min (v q).re (1 - (v q).re) / 2
  have hm : ∀ q ∈ S, 0 < m q := fun q hq => by
    have h := hv.re_mem_Ioo (hS hq).1
    simp only [m]
    exact half_pos (lt_min h.1 (sub_pos.2 h.2))
  have hnear : ∀ i : S, W i ∩ {p | dist (v p) (v i) < m i} ∩ N i ∈ 𝓝 (i : X) := fun i => by
    refine inter_mem (inter_mem ((hW i).2.mem_nhds (hW i).1) ?_) (hN i)
    refine (hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds
      fun h => (hS i.2).1 (hv.subset_boundary h))).preimage_mem_nhds (t := ball (v i) (m i)) ?_
    exact Metric.ball_mem_nhds _ (hm _ i.2)
  choose n Φ hn hqΦ hΦ0 hΦN hΦv hΦh hΦinj using fun i : S => hv.exists_disc (hS i.2).1 (hnear i)
  choose R hR hball using fun i : S => Metric.mem_nhds_iff.1
    ((Φ i).open_target.mem_nhds (hΦ0 i ▸ (Φ i).map_source (hqΦ i)))
  -- the radius of the discs of the given points
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ :=
    (((eventually_all.2 fun l : κ × κ => eventually_imp_distrib_left.2 fun h : l.1 ≠ l.2 =>
        (eventually_lt_nhds (half_pos (dist_pos.2 (hc.ne h)))).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 fun i : S =>
        (eventually_lt_nhds (hm _ i.2)).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨{
    order := n
    value := fun i => v i
    disc := Φ
    cut := fun i => ⟨R i / 4, R i / 2, by linarith [hR i], by linarith [hR i]⟩
    centre := c
    bump := fun l => ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    order_pos := hn
    closedBall_subset := fun i => (closedBall_subset_ball (by
      show R i / 2 < R i
      linarith [hR i])).trans (hball i)
    inside := fun i p hp => (hΦv i p hp).1
    eq_pow := fun i p hp => (hΦv i p hp).2
    holomorphic := hΦh
    disjoint := fun i j hij => (hWd i.2 j.2 (Subtype.coe_ne_coe.2 hij)).mono
      (fun p hp => (hΦN i hp).1.1) fun p hp => (hΦN j hp).1.1
    separated := fun i p hp l => ?_
    critical := fun e he z hz ht h0 => ?_ }, rfl,
    fun i => ⟨rfl, hqΦ i, hΦ0 i, ?_, fun p hp => (hΦN i hp).2⟩, fun l l' hl => ?_⟩
  · show r ≤ dist (v p) (c l)
    have h1 : |(v p).re - (v i).re| < m i := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using (hΦN i hp).1.2)
    have h2 : |(v p).re - (c l).re| ≤ dist (v p) (c l) := by
      rw [dist_eq_norm, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have h3 := hr2 i
    have h4 := abs_lt.1 h1
    simp only [m] at h3 h4
    have h5 := min_le_left (v i).re (1 - (v i).re)
    have h6 := min_le_right (v i).re (1 - (v i).re)
    rcases hline l with h | h <;> rw [h] at h2 <;>
      linarith [le_abs_self ((v p).re - (c l).re), neg_le_abs ((v p).re - (c l).re),
        le_abs_self ((v p).re - (0 : ℝ)), neg_le_abs ((v p).re - (1 : ℝ))]
  · have hp := e.map_target ht
    have hnb : param e z ∉ (𝓡∂ 2).boundary X := fun h => hz.ne' <| by
      have h1 := (coord_im_eq_zero_iff he hp).2 h
      rwa [show coord e (e.symm (ofComplex z)) = z from coord_param e ⟨hz.le, ht⟩] at h1
    have hmem : param e z ∈ S := hfin.mem_toFinset.2
      ⟨hnb, fun U hU hinj => hv.deriv_ne_zero_of_injOn he hz ht hU hinj h0⟩
    exact ⟨⟨_, hmem⟩, hqΦ _, hΦ0 _⟩
  · rcases Nat.lt_or_ge 1 (n i) with h | h
    · exact h
    · exact absurd (hΦinj i (by have := hn i; omega))
        ((hS i.2).2 _ ((Φ i).open_source.mem_nhds (hqΦ i)))
  · refine closedBall_disjoint_closedBall ?_
    show r + r < dist (c l) (c l')
    linarith [hr1 (l, l') hl]

end BorderedFloer.Strips
