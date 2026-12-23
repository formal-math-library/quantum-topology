/-
The two cores of a pair of bands on opposite sides of a region are not opposite in homology.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CoreClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandSign
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CommonDual

/-!
# The directions of a bounding pair

Let two disjoint positive bands have non-separating cores which together are the frontier of a
closed region, on the positive side of the first and on the negative side of the second.  A curve
crossing each core once crosses them in the same sense, so a circle map dual to it turns the same
way along both, and the classes of the cores are not opposite away from any set off the bands.

## Main results

* `Canon.loopCycleClass_coreLoop_ne_neg`
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real unitInterval

namespace Canon

open SmoothDisc (cross)

variable {S : ClosedOrientedManifold 2}

/-- For a positive band a crossing vector and the direction of the core make a positive frame
exactly when the height decreases along the vector. -/
private theorem isPositiveFrame_parallel_iff {e : ℝ × ℝ → S.carrier}
    (he : IsAnnularBand (𝓡 2) e)
    (hpos : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e)
    (g : SimpleClosedCurve (𝓡 2) S.carrier) {t u s : ℝ} (htu : e (t, s) = g u) :
    IsPositiveFrame (S.orientation.orient (e (t, s)))
        (planeFrame (g.velocity u) ((he.parallel s).velocity t)) ↔
      deriv (fun u => bandHeight e (g u)) u < 0 := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, s)
  obtain ⟨c, hc, hiff⟩ :=
    exists_isPositiveFrame_planeFrame_iff (S.orientation.orient (e (t, s)))
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ, D z = g.velocity u := (he.bijective_mfderiv (t, s)).2 _
  have hderiv : deriv (fun u => bandHeight e (g u)) u = z.2 := by
    have hcomp := mfderiv_comp (I' := 𝓡 2) u (g := bandHeight e) (f := g.toFun)
      (htu ▸ (he.contMDiffAt_bandHeight (t, s)).mdifferentiableAt (by simp))
      (g.contMDiff_toFun.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hcomp
    refine (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcomp).trans ?_
    change mfderiv (𝓡 2) 𝓘(ℝ) (bandHeight e) (g u) (g.velocity u) = z.2
    rw [← hz, ← htu]
    exact he.mfderiv_bandHeight (t, s) z
  have hK : 0 < c * cross (D (1, 0)) (D (0, 1)) := by
    obtain ⟨hd, h⟩ := hpos (t, s)
    refine (hiff _ _).1 ?_
    have h' := (h ((Basis.finTwoProd ℝ).reindex (finCongr (by simp)))).1
      (isPositiveFrame_orientation_self _)
    refine cast (congrArg (IsPositiveFrame _) (funext fun i => ?_)) h'
    simp only [frameMap, planeFrame, Basis.reindex_apply, differential, D]
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective i
    fin_cases j <;> simp <;> rfl
  have hcross : cross (D z) (D (1, 0)) = -(z.2 * cross (D (1, 0)) (D (0, 1))) := by
    have hlin : D z = z.1 • D (1, 0) + z.2 • D (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [hlin]
    simp [cross]
    ring
  rw [hiff, he.velocity_parallel, ← hz]
  refine (iff_of_eq (congrArg (fun x => 0 < c * x) hcross)).trans ?_
  rw [hderiv, mul_neg, mul_left_comm, neg_pos, mul_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    exacts [absurd hK h.not_gt, h]
  · exact fun h => Or.inr ⟨h, hK⟩

/-- Near a zero with non-zero derivative a function takes both signs on the two sides. -/
private theorem eventually_sign {s : ℝ → ℝ} {t₀ D : ℝ} (hs : HasDerivAt s D t₀) (hD : D ≠ 0)
    (h0 : s t₀ = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < D * s (t₀ + ε) ∧ D * s (t₀ - ε) < 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hs).mul_const D
  have hev := h.eventually_const_lt (mul_self_pos.2 hD)
  have hr : Tendsto (fun ε : ℝ => t₀ + ε) (𝓝[>] 0) (𝓝[≠] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 t₀ (add_zero _))
      |>.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ε hε => by simp [ne_of_gt (mem_Ioi.1 hε)]⟩
  have hl : Tendsto (fun ε : ℝ => t₀ - ε) (𝓝[>] 0) (𝓝[≠] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 0 t₀ (sub_zero _))
      |>.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ε hε => by simp [ne_of_gt (mem_Ioi.1 hε)]⟩
  filter_upwards [hr.eventually hev, hl.eventually hev, self_mem_nhdsWithin] with ε h1 h2
    (hε : 0 < ε)
  rw [slope_def_field, h0, sub_zero, div_mul_eq_mul_div, div_pos_iff] at h1 h2
  constructor
  · rcases h1 with h | h <;> nlinarith [h.1, h.2]
  · rcases h2 with h | h <;> nlinarith [h.1, h.2]

/-- A curve meets a parallel of its band only at the translates of one parameter, transversally. -/
private theorem crossing {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    {g : SimpleClosedCurve (𝓡 2) S.carrier} (ht : g.IsTransverse (he.parallel 0))
    (hone : (g.range ∩ (he.parallel 0).range).ncard = 1) :
    ∃ u t, e (t, 0) = g u ∧ deriv (fun u => bandHeight e (g u)) u ≠ 0 ∧
      ∀ v, g v ∈ Band.core e → ∃ n : ℤ, v = u + n := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hone
  obtain ⟨⟨u, hu⟩, t, ht'⟩ : p ∈ g.range ∩ (he.parallel 0).range := hp ▸ mem_singleton p
  have heq : e (t, 0) = g u := ht'.trans hu.symm
  refine ⟨u, t, heq, ?_, fun v hv => ?_⟩
  · refine (he.isTransverse_parallel_iff g 0).1 (fun x y hxy => ?_) u ⟨_, heq⟩
      (by rw [← heq, he.bandHeight_apply])
    rw [Set.pair_comm]
    exact ht y x hxy.symm
  · have : g v ∈ g.range ∩ (he.parallel 0).range := ⟨mem_range_self v, hv⟩
    rw [hp, mem_singleton_iff] at this
    exact g.injective_mod _ _ (hu.trans this.symm)

/-- A lift of a circle map dual to a band increases along a crossing curve with the sign of the
height. -/
private theorem exists_increase {f : ℝ × ℝ → S.carrier} (hf : IsAnnularBand (𝓡 2) f)
    (a : SimpleClosedCurve (𝓡 2) S.carrier) {t₀ u₀ : ℝ} (h₀ : f (u₀, 0) = a t₀)
    (hH : deriv (fun t => bandHeight f (a t)) t₀ ≠ 0)
    (honly : ∀ t, a t ∈ Band.core f → ∃ n : ℤ, t = t₀ + n) :
    ∃ l : C(ℝ, ℝ), (∀ t, Circle.exp (l t) = IsAnnularBand.dualMap f (a t)) ∧
      0 < deriv (fun t => bandHeight f (a t)) t₀ * (l 1 - l 0) := by
  set H := deriv (fun t => bandHeight f (a t)) t₀
  have hq : Continuous (IsAnnularBand.dualMap f) :=
    continuous_induced_rng.2 hf.contMDiff_dualMap.continuous
  let c : C(ℝ, Circle) :=
    ⟨fun t => IsAnnularBand.dualMap f (a t), hq.comp a.contMDiff_toFun.continuous⟩
  have hc0 : c t₀ = Circle.exp π := hf.dualMap_eq_exp_pi_iff.2 ⟨u₀, h₀⟩
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c t₀ π hc0.symm
  have hl' : ∀ t, Circle.exp (l t) = c t := fun t => congrFun hl t
  refine ⟨l, hl', ?_⟩
  -- the lift is shifted by one amount over a period
  have hshift : ∀ t, l (t + 1) = l t + (l 1 - l 0) := by
    have hper : ∀ t, c (t + 1) = c t := fun t => congrArg (IsAnnularBand.dualMap f) (a.periodic t)
    obtain ⟨l', -, huniq⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c 0 (l 0) (hl' 0)
    have e1 := huniq ⟨fun t => l (t + 1) - (l 1 - l 0), by fun_prop⟩
      ⟨by simp, funext fun t => by
        change Circle.exp (l (t + 1) - (l 1 - l 0)) = c t
        have h10 : c 1 = c 0 := by simpa using hper 0
        rw [Circle.exp_sub, Circle.exp_sub, hl', hl', hl', hper, h10, div_self', div_one]⟩
    intro t
    have := DFunLike.congr_fun (e1.trans (huniq l ⟨rfl, funext hl'⟩).symm) t
    change l (t + 1) - (l 1 - l 0) = l t at this
    linarith
  -- near the crossing the lift follows the step of the height
  have hrange : a t₀ ∈ range f := ⟨_, h₀⟩
  have hh := hf.contDiffAt_height_comp a hrange
  have hh0 : bandHeight f (a t₀) = 0 := by rw [← h₀, hf.bandHeight_apply]
  have hloc : ∀ᶠ t in 𝓝 t₀, l t - π = 2 * π * Band.step (bandHeight f (a t)) - π := by
    have h1 : ContinuousAt (fun t => l t - 2 * π * Band.step (bandHeight f (a t))) t₀ :=
      l.continuous.continuousAt.sub (continuousAt_const.mul
        (Band.contDiff_step.continuous.continuousAt.comp hh.continuousAt))
    have h2 := h1.abs.tendsto
    rw [hl0, hh0, Band.step_eq_half_iff.2 rfl, show π - 2 * π * (1 / 2) = 0 by ring, abs_zero] at h2
    filter_upwards [h2.eventually_lt_const Real.two_pi_pos,
      (a.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
        (hf.isOpen_range.mem_nhds hrange))] with t ht ⟨q, hq⟩
    have hexp : Circle.exp (l t) = Circle.exp (2 * π * Band.step (bandHeight f (a t))) := by
      rw [hl']
      change IsAnnularBand.dualMap f (a t) = _
      rw [← hq, hf.dualMap_apply, hf.bandHeight_apply, Band.phase]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    rw [show l t - 2 * π * Band.step (bandHeight f (a t)) = m * (2 * π) by rw [hm]; ring,
      abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at ht
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht)
    push_cast at hm
    linarith
  have hstep : ∀ x : ℝ, 0 < H * x → 0 < H * (2 * π * Band.step x - π) := fun x hx => by
    have hmono : Monotone Band.step := fun p q h => Real.smoothTransition.monotone (by linarith)
    have h0 : Band.step 0 = 1 / 2 := Band.step_eq_half_iff.2 rfl
    have hne : Band.step x ≠ 1 / 2 := fun h => by simp [Band.step_eq_half_iff.1 h] at hx
    rcases mul_pos_iff.1 hx with ⟨hH', hx'⟩ | ⟨hH', hx'⟩
    · exact mul_pos hH' (by nlinarith [Real.pi_pos, ((h0 ▸ hmono hx'.le).lt_of_ne' hne)])
    · exact mul_pos_of_neg_of_neg hH'
        (by nlinarith [Real.pi_pos, ((h0 ▸ hmono hx'.le).lt_of_ne hne)])
  have hstep' : ∀ x : ℝ, H * x < 0 → H * (2 * π * Band.step x - π) < 0 := fun x hx => by
    have := hstep (-x) (by linarith)
    rw [Band.step_neg] at this
    linarith
  have hev := (eventually_sign ((hh.differentiableAt (by simp)).hasDerivAt) hH hh0).and
    (((((continuous_const.add continuous_id).tendsto' (0 : ℝ) t₀ (add_zero _))).eventually
      hloc).filter_mono nhdsWithin_le_nhds |>.and
    (((((continuous_const.sub continuous_id).tendsto' (0 : ℝ) t₀ (sub_zero _))).eventually
      hloc).filter_mono nhdsWithin_le_nhds |>.and
    (eventually_mem_set.2 (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)))))
  obtain ⟨ε, ⟨hp, hn⟩, hlp, hln, hε⟩ := hev.exists
  simp only [Pi.add_apply, Pi.sub_apply, id] at hlp hln
  have hr : 0 < H * (l (t₀ + ε) - π) := by rw [hlp]; exact hstep _ hp
  have hl2 : H * (l (t₀ - ε) - π) < 0 := by rw [hln]; exact hstep' _ hn
  by_contra hcon
  have hl3 : H * (l (t₀ - ε + 1) - π) < 0 := by
    rw [hshift, show H * (l (t₀ - ε) + (l 1 - l 0) - π) =
      H * (l (t₀ - ε) - π) + H * (l 1 - l 0) by ring]
    linarith
  obtain ⟨z, hz, hlz⟩ : ∃ z ∈ uIcc (t₀ + ε) (t₀ - ε + 1), l z = π := by
    refine intermediate_value_uIcc l.continuous.continuousOn ?_
    rw [mem_uIcc]
    rcases mul_pos_iff.1 hr with h | h
    · exact Or.inr ⟨by nlinarith [h.1], by linarith [h.2]⟩
    · exact Or.inl ⟨by linarith [h.2], by nlinarith [h.1]⟩
  obtain ⟨n, hn'⟩ := honly z (hf.dualMap_eq_exp_pi_iff.1 (by rw [← hlz, hl']; rfl))
  rw [uIcc_of_le (by linarith [hε.2])] at hz
  have h1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [hz.1, hε.1])
  have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hz.2, hε.1])
  omega

/-- A preconnected set off the frontier of a closed set lies inside or outside. -/
private theorem subset_or_disjoint {X : Type*} [TopologicalSpace X] {R T : Set X}
    (hR : IsClosed R) (hT : IsPreconnected T) (h : Disjoint T (frontier R)) :
    T ⊆ R ∨ T ⊆ Rᶜ := by
  refine (hT.subset_or_subset isOpen_interior hR.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) fun x hx => ?_).imp_left
    fun h => h.trans interior_subset
  by_cases hxR : x ∈ R
  · exact Or.inl (by_contra fun hi => disjoint_left.1 h hx ⟨subset_closure hxR, hi⟩)
  · exact Or.inr hxR

/-- **The cores of a bounding pair are not opposite.**  Two disjoint positive bands whose
non-separating cores make up the frontier of a closed region, on the left of the first and the
right of the second, have cores whose classes in the complement of a set off the bands are not
negatives of each other. -/
theorem loopCycleClass_coreLoop_ne_neg {P R : Set S.carrier}
    {a b : ℝ × ℝ → S.carrier} (ha : IsAnnularBand (𝓡 2) a) (hb : IsAnnularBand (𝓡 2) b)
    (hap : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation a)
    (hbp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation b)
    (hab : Disjoint (range a) (range b)) (hPa : Disjoint (range a) P) (hPb : Disjoint (range b) P)
    (hsa : IsPreconnected (Band.core a)ᶜ) (hsb : IsPreconnected (Band.core b)ᶜ)
    (hR : IsClosed R) (hfr : frontier R = Band.core a ∪ Band.core b)
    (hRa : ∀ q, a q ∈ R ↔ 0 ≤ q.2) (hRb : ∀ q, b q ∈ R ↔ q.2 ≤ 0) :
    loopCycleClass (Band.coreLoop ha hPa) ≠ -loopCycleClass (Band.coreLoop hb hPb) := by
  set A : SimpleClosedCurve (𝓡 2) S.carrier := ha.parallel 0
  set B : SimpleClosedCurve (𝓡 2) S.carrier := hb.parallel 0
  have hAB : Disjoint A.range B.range :=
    hab.mono (show A.range ⊆ range a from fun _ ⟨t, ht⟩ => ⟨(t, 0), ht⟩)
      (show B.range ⊆ range b from fun _ ⟨t, ht⟩ => ⟨(t, 0), ht⟩)
  -- a curve crossing each core once
  obtain ⟨d, -, had, hone⟩ := exists_dual S.orientation isOpen_univ (subset_univ A.range)
    (by rw [← compl_eq_univ_sdiff]; exact hsa)
  obtain ⟨γ, -, hγA, hγA1, hγB, hγB1⟩ := exists_meetsOnce_both S.orientation isOpen_univ
    isOpen_univ subset_rfl (subset_univ A.range) (subset_univ d.range)
    (fun x y hxy => by rw [Set.pair_comm]; exact had y x hxy.symm)
    (by rw [inter_comm]; exact hone) B (subset_univ _) hAB
    (by rw [← compl_eq_univ_sdiff]; exact hsb) fun hpre => by
      have hin : a (0, 1) ∈ interior R := by
        have h : a '' {q | 0 < q.2} ⊆ R := image_subset_iff.2 fun q hq => (hRa q).2 (le_of_lt hq)
        exact interior_maximal h (ha.isLocalDiffeomorph.isOpenMap _
          (isOpen_lt continuous_const continuous_snd)) ⟨(0, 1), show (0 : ℝ) < 1 from zero_lt_one, rfl⟩
      have hout : a (0, -1) ∉ R := fun h => by have := (hRa _).1 h; norm_num at this
      have hoff : (univ \ B.range) \ A.range = (frontier R)ᶜ := by
        rw [hfr, compl_union, ← compl_eq_univ_sdiff, inter_comm]
        rfl
      rw [hoff] at hpre
      rcases subset_or_disjoint hR hpre disjoint_compl_left with h | h
      · exact hout (h fun hf => hout (hR.frontier_subset hf))
      · exact h (fun hf => hf.2 hin) (interior_subset hin)
  obtain ⟨u, x, hux, hDa, honlyA⟩ := crossing ha hγA hγA1
  obtain ⟨v₀, y, hvy₀, hDb₀, honlyB⟩ := crossing hb hγB hγB1
  set m : ℤ := ⌈u - v₀⌉
  set v := v₀ + m with hv
  have hγper : ∀ (t : ℝ) (k : ℤ), γ (t + k) = γ t := fun t k => by
    simpa using (show Periodic γ.toFun 1 from γ.periodic).int_mul k t
  have hvy : b (y, 0) = γ v := by rw [hv, hγper]; exact hvy₀
  have hDb : deriv (fun u => bandHeight b (γ u)) v ≠ 0 := by
    have h := deriv_comp_add_const (f := fun u => bandHeight b (γ u)) (a := (m : ℝ)) (x := v₀)
    rw [hv, ← h]
    simpa only [hγper] using hDb₀
  have huv : u < v ∧ v < u + 1 := by
    refine ⟨lt_of_le_of_ne (by linarith [Int.le_ceil (u - v₀)]) fun h => ?_,
      by linarith [Int.ceil_lt_add_one (u - v₀)]⟩
    exact disjoint_left.1 hab ⟨(x, 0), hux⟩ ⟨(y, 0), hvy.trans (congrArg γ h.symm)⟩
  -- the curve enters the region through one core when it leaves it through the other
  have hsign : 0 < deriv (fun u => bandHeight a (γ u)) u ↔
      0 < deriv (fun u => bandHeight b (γ u)) v := by
    have hha := ha.contDiffAt_height_comp γ ⟨_, hux⟩
    have hhb := hb.contDiffAt_height_comp γ ⟨_, hvy⟩
    have hea := eventually_sign ((hha.differentiableAt (by simp)).hasDerivAt) hDa
      (by rw [← hux, ha.bandHeight_apply])
    have heb := eventually_sign ((hhb.differentiableAt (by simp)).hasDerivAt) hDb
      (by rw [← hvy, hb.bandHeight_apply])
    have hnear : ∀ {e : ℝ × ℝ → S.carrier}, IsAnnularBand (𝓡 2) e → ∀ {w : ℝ} (k : ℝ),
        γ w ∈ range e → ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ (w + k * ε) ∈ range e := fun he w k hw =>
      ((γ.contMDiff_toFun.continuous.comp (continuous_const.add (continuous_const.mul
        continuous_id))).tendsto' 0 (γ w) (by simp)).eventually
          (he.isOpen_range.mem_nhds hw) |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, hea', heb', hra, hrb, hε⟩ := (hea.and (heb.and ((hnear ha 1 ⟨_, hux⟩).and
      ((hnear hb (-1) ⟨_, hvy⟩).and (eventually_mem_set.2
        (Ioo_mem_nhdsGT (show (0 : ℝ) < (v - u) / 2 by linarith))))))).exists
    rw [one_mul] at hra
    rw [neg_one_mul, ← sub_eq_add_neg] at hrb
    have hpre := subset_or_disjoint hR
      ((isPreconnected_Ioo (a := u) (b := v)).image _ γ.contMDiff_toFun.continuous.continuousOn)
      (disjoint_left.2 <| by
        rintro _ ⟨t, ht, rfl⟩ hf
        rw [hfr] at hf
        rcases hf with hf | hf
        · obtain ⟨n, hn⟩ := honlyA t hf
          have h1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [ht.1])
          have h2 : n < (1 : ℤ) := by
            exact_mod_cast (show (n : ℝ) < 1 by linarith [ht.2, huv.2])
          omega
        · obtain ⟨n, hn⟩ := honlyB t hf
          have h1 : m - 1 < n := by
            exact_mod_cast (show ((m - 1 : ℤ) : ℝ) < n by push_cast; linarith [ht.1, huv.2])
          have h2 : n < m := by exact_mod_cast (show (n : ℝ) < m by linarith [ht.2])
          omega)
    have hmema : u + ε ∈ Ioo u v := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hmemb : v - ε ∈ Ioo u v := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    obtain ⟨qa, hqa⟩ := hra
    obtain ⟨qb, hqb⟩ := hrb
    have key : 0 ≤ qa.2 ↔ qb.2 ≤ 0 := by
      rw [← hRa, ← hRb, hqa, hqb]
      rcases hpre with h | h
      · exact iff_of_true (h ⟨_, hmema, rfl⟩) (h ⟨_, hmemb, rfl⟩)
      · exact iff_of_false (h ⟨_, hmema, rfl⟩) (h ⟨_, hmemb, rfl⟩)
    have h1 := hea'.1
    have h2 := heb'.2
    rw [show γ (u + ε) = a qa from hqa.symm, ha.bandHeight_apply] at h1
    rw [show γ (v - ε) = b qb from hqb.symm, hb.bandHeight_apply] at h2
    constructor
    · intro hpos
      have h3 : qb.2 < 0 := (key.1 (pos_of_mul_pos_right h1 hpos.le).le).lt_of_ne
        fun h0 => by simp [h0] at h2
      exact pos_of_mul_neg_left h2 h3.le
    · intro hpos
      have h3 : 0 < qa.2 := (key.2 (neg_of_mul_neg_right h2 hpos.le).le).lt_of_ne
        fun h0 => by simp [← h0] at h1
      exact pos_of_mul_pos_left h1 h3.le
  -- a band round the curve
  obtain ⟨f, hf, hcore, -⟩ := γ.exists_band_subset S.orientation isOpen_univ (subset_univ _)
  obtain ⟨E, hE⟩ := hf.exists_sign S.orientation
  have hfcore : ∀ z, z ∈ Band.core f ↔ z ∈ γ.range :=
    fun z => exists_congr fun t => by simp [hcore]
  have hvel : ∀ t, (hf.parallel 0).velocity t = γ.velocity t := fun t => by
    have : (hf.parallel 0).toFun = γ.toFun := funext hcore
    exact congrArg (fun g : ℝ → S.carrier => curveVelocity (𝓡 2) g t) this
  have hAdata : ∀ {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
      γ.IsTransverse (he.parallel 0) → ∀ (w x : ℝ), e (x, 0) = γ w →
      deriv (fun u => bandHeight e (γ u)) w ≠ 0 →
      deriv (fun t => bandHeight f (e (t, 0))) x ≠ 0 ∧
      ((0 < deriv (fun t => bandHeight f (e (t, 0))) x ↔ E = true) ↔
        deriv (fun u => bandHeight e (γ u)) w < 0) := fun {e} he hep htr w x hwx hD => by
    have hfx : f (w, 0) = (he.parallel 0) x := (hcore w).trans hwx.symm
    have hH : deriv (fun t => bandHeight f ((he.parallel 0) t)) x ≠ 0 := by
      refine (hf.isTransverse_parallel_iff (he.parallel 0) 0).1 (fun p q hpq => ?_) x ⟨_, hfx⟩
        (by rw [← hfx, hf.bandHeight_apply])
      rw [hvel]
      exact htr p q ((hcore p).symm.trans hpq)
    refine ⟨hH, ?_⟩
    refine ((hE (he.parallel 0) 0 w x hfx hH).symm.trans ?_).trans
      (isPositiveFrame_parallel_iff he hep γ hwx)
    rw [show (hf.parallel 0) w = e (x, 0) from hfx, hvel]
    rfl
  obtain ⟨hHa, hsa'⟩ := hAdata ha hap hγA u x hux hDa
  obtain ⟨hHb, hsb'⟩ := hAdata hb hbp hγB v y hvy hDb
  have honly : ∀ {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) (w x : ℝ),
      e (x, 0) = γ w → (γ.range ∩ (he.parallel 0).range).ncard = 1 →
      ∀ t, (he.parallel 0) t ∈ Band.core f → ∃ n : ℤ, t = x + n := fun {e} he w x hwx h1 t ht => by
    obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
    have e1 : (he.parallel 0) t ∈ γ.range ∩ (he.parallel 0).range :=
      ⟨(hfcore _).1 ht, mem_range_self t⟩
    have e2 : (he.parallel 0) x ∈ γ.range ∩ (he.parallel 0).range :=
      ⟨⟨w, hwx.symm⟩, mem_range_self x⟩
    rw [hp, mem_singleton_iff] at e1 e2
    exact (he.parallel 0).injective_mod _ _ (e2.trans e1.symm)
  obtain ⟨la, hla, hla'⟩ := exists_increase hf A (u₀ := u) ((hcore u).trans hux.symm) hHa
    (honly ha u x hux hγA1)
  obtain ⟨lb, hlb, hlb'⟩ := exists_increase hf B (u₀ := v) ((hcore v).trans hvy.symm) hHb
    (honly hb v y hvy hγB1)
  have hq : Continuous (IsAnnularBand.dualMap f) :=
    continuous_induced_rng.2 hf.contMDiff_dualMap.continuous
  let F : C(↥Pᶜ, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨(IsAnnularBand.dualMap f (z : S.carrier) : ℂ), Circle.coe_ne_zero _⟩, by fun_prop⟩
  obtain ⟨φ, hφ⟩ := exists_increaseHom F
  intro heq
  have ea := hφ (Band.coreLoop ha hPa) ⟨fun s : I => (la (s : ℝ) : ℂ) * Complex.I, by fun_prop⟩
    fun s => by
      change Complex.exp ((la (s : ℝ) : ℂ) * Complex.I) = _
      rw [← Circle.coe_exp, hla]
      rfl
  have eb := hφ (Band.coreLoop hb hPb) ⟨fun s : I => (lb (s : ℝ) : ℂ) * Complex.I, by fun_prop⟩
    fun s => by
      change Complex.exp ((lb (s : ℝ) : ℂ) * Complex.I) = _
      rw [← Circle.coe_exp, hlb]
      rfl
  rw [heq, map_neg, eb] at ea
  have hsum : la 1 - la 0 = -(lb 1 - lb 0) := by
    have h' := congrArg Complex.im ea
    simp at h'
    linarith
  have hH : 0 < deriv (fun t => bandHeight f (a (t, 0))) x ↔
      0 < deriv (fun t => bandHeight f (b (t, 0))) y := by
    have h1 : deriv (fun u => bandHeight a (γ u)) u < 0 ↔
        deriv (fun u => bandHeight b (γ u)) v < 0 := by
      constructor <;> intro h
      · exact hDb.lt_or_gt.resolve_right fun h' => h.not_gt (hsign.2 h')
      · exact hDa.lt_or_gt.resolve_right fun h' => h.not_gt (hsign.1 h')
    have h2 := hsa'.trans (h1.trans hsb'.symm)
    cases E
    · simpa [not_iff_not, ← not_lt] using h2
    · simpa using h2
  rw [hsum] at hla'
  rcases mul_pos_iff.1 hla' with h | h <;> rcases mul_pos_iff.1 hlb' with h' | h'
  · linarith [h.2, h'.2]
  · exact h'.1.not_gt (hH.1 h.1)
  · exact h.1.not_gt (hH.2 h'.1)
  · linarith [h.2, h'.2]

end Canon
