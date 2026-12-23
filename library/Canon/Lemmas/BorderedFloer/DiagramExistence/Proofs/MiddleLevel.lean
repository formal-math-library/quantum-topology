/-
The middle level of a height with one maximum, seen from the boundary and from the maximum.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopColumns
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The middle level from below and from above

Off the feet the columns land on the middle level, as a homeomorphism onto the points that do not
come from the saddles below; these points form an open set of the level.  The points that do not
run into the saddles above rise to a small sphere about the maximum, so they form a connected set,
also without finitely many of them.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_column_eq`, `not_tendsto_column`: the landing.
* `BorderedFloer.IsMiddleFlow.isEmbedding_column`: it is an embedding.
* `BorderedFloer.IsMiddleFlow.eventually_exists_column_eq`: its image is open.
* `BorderedFloer.IsMiddleFlow.exists_topSphere`: a ball about the maximum above a level.
* `BorderedFloer.IsMiddleFlow.isPreconnected_middle_sdiff`: connectedness from above.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)

include F

omit [IsEmpty N.carrier] in
/-- The middle level is positive. -/
theorem middle_pos : 0 < c := F.height.pos.trans F.lt_middle

omit [IsEmpty N.carrier] in
/-- The points of the middle level are not zeros. -/
theorem field_middle {q : W.carrier} (hq : f q = c) : v' q ≠ 0 := fun hv => by
  have := (F.eq_low_of_zero ⟨hq ▸ F.middle_pos, hq ▸ F.mem.2⟩ hv).2
  linarith [F.mem.1]

/-- The middle level lies in the interior. -/
theorem middle_mem_interior {q : W.carrier} (hq : f q = c) :
    q ∈ (𝓡∂ 3).interior W.carrier :=
  (F.height.isInteriorPoint_iff q).2 (hq ▸ F.middle_pos)

omit [IsEmpty N.carrier] in
/-- Off the feet the middle level is in the domain of the columns. -/
theorem middle_mem_domain {x : M.carrier} (hx : x ∉ columnFeet W f δ low Θ) {a : ℝ}
    (ha : a ∈ Icc 0 c) : (a, x) ∈ columnDomain W f δ low high Θ :=
  .inr ⟨⟨ha.1, ha.2.trans_lt F.mem.2⟩, hx⟩

/-- The landing of a point off the feet has the middle height. -/
theorem f_column_middle {x : M.carrier} (hx : x ∉ columnFeet W f δ low Θ) :
    f (column W f δ c Θ c x) = c :=
  F.f_column (F.middle_mem_domain hx ⟨F.middle_pos.le, le_rfl⟩)

/-- No column comes from a saddle below. -/
theorem not_tendsto_column {x : M.carrier} (hx : x ∉ columnFeet W f δ low Θ) {a : ℝ}
    (ha : a ∈ Ioc 0 c) {p : W.carrier} (hp : f p = low) :
    ¬Tendsto (fun t => Θ t (column W f δ c Θ a x)) atBot (𝓝 p) := fun h => by
  have hd := F.middle_mem_domain hx (Ioc_subset_Icc_self ha)
  rw [F.column_eq hd ha.1] at h
  obtain ⟨t, ht⟩ : ∃ t, Θ t (Sutured.levelPoint (fun q => f q - c) Θ (a - c) (collarBase W δ x)) =
      collarBase W δ x := ⟨_, by rw [Sutured.levelPoint, F.flow.flow_neg_flow]⟩
  have h1 := (F.flow.monotone_height
    (Sutured.levelPoint (fun q => f q - c) Θ (a - c) (collarBase W δ x))).le_of_tendsto
      (((F.height.contMDiff.continuous.sub continuous_const).tendsto p).comp h) t
  simp only [Pi.sub_apply, ht, F.f_collarBase, hp] at h1
  linarith [F.height.lt_low, F.height.pos]

/-- A point of the middle level that comes from no saddle below is a landing. -/
theorem exists_column_eq {q : W.carrier} (hq : f q = c)
    (hns : ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = low →
      ¬Tendsto (fun t => Θ t q) atBot (𝓝 p)) :
    ∃ x, x ∉ columnFeet W f δ low Θ ∧ column W f δ c Θ c x = q := by
  have hd := F.height.pos
  have hv := F.field_middle hq
  rcases F.flow.exists_time_or_tendsto_atBot (c := δ / 2 - c) hv
    (by linarith [F.lt_middle]) ((F.finite_zeros (half_pos hd)).subset
      fun p hp => ⟨hp.1, by linarith [hp.2.1]⟩) with ⟨t, ht⟩ | ⟨p, hp, hpI, hlim⟩
  swap
  · obtain ⟨hc, hl⟩ := F.eq_low_of_zero
      ⟨by linarith [hpI.1], by linarith [hpI.2, F.mem.2]⟩ hp
    exact absurd hlim (hns p hc hl)
  obtain ⟨x, hx⟩ := F.exists_collarBase_eq (q := Θ t q) (by linarith)
  have hnf : x ∉ columnFeet W f δ low Θ := fun ⟨p, _, hl, hlim⟩ => by
    have h1 := (F.flow.monotone_height (collarBase W δ x)).ge_of_tendsto
      (((F.height.contMDiff.continuous.sub continuous_const).tendsto p).comp hlim) (-t)
    simp only [Pi.sub_apply, hx, hl, F.flow.flow_neg_flow, hq] at h1
    linarith [F.mem.1]
  refine ⟨x, hnf, ?_⟩
  rw [F.column_eq (F.middle_mem_domain hnf ⟨F.middle_pos.le, le_rfl⟩) F.middle_pos, hx,
    F.flow.levelPoint_flow hv ⟨0, by rw [F.flow.map_zero, hq]⟩,
    F.flow.levelPoint_self hv (by rw [hq])]

/-- The landing descends to the base. -/
theorem levelPoint_landing {x : M.carrier} (hx : x ∉ columnFeet W f δ low Θ) :
    (∃ t, f (Θ t (column W f δ c Θ c x)) - c = δ / 2 - c) ∧
      Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) (column W f δ c Θ c x) =
        collarBase W δ x := by
  have h := F.levelPoint_column (F.middle_mem_domain hx ⟨F.middle_pos.le, le_rfl⟩) F.middle_pos
  exact ⟨⟨_, by rw [← F.f_collarBase x, ← h]; rfl⟩, h⟩

/-- The landing is an embedding. -/
theorem isEmbedding_column :
    Topology.IsEmbedding ((columnFeet W f δ low Θ)ᶜ.domRestrict (column W f δ c Θ c)) := by
  set A := (columnFeet W f δ low Θ)ᶜ
  set g := A.domRestrict (column W f δ c Θ c)
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    have h := (F.contMDiffAt_column (F.middle_mem_domain x.2 ⟨F.middle_pos.le, le_rfl⟩)
      F.middle_pos).continuousAt
    exact (h.comp (f := fun y => ((c, y) : ℝ × M.carrier))
      (continuous_const.prodMk continuous_id).continuousAt).comp
        continuous_subtype_val.continuousAt
  have hb : Topology.IsEmbedding fun x : A => collarBase W δ x :=
    (((contMDiff_collarBase (W := W) (δ := δ)).continuous.isClosedEmbedding
      injective_collarBase).isEmbedding).comp Topology.IsEmbedding.subtypeVal
  refine Topology.IsEmbedding.subtypeVal.comp (g := Subtype.val) (f := rangeFactorization g) ?_
  refine Topology.IsEmbedding.of_comp hc.rangeFactorization
    (g := fun q : range g => Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) q) ?_ ?_
  · refine continuous_iff_continuousAt.2 fun ⟨q, x, hx⟩ => ?_
    have hq : v' q ≠ 0 := F.field_middle (hx ▸ F.f_column_middle x.2)
    exact ContinuousAt.comp (g := Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c))
      (F.flow.continuousAt_flow_levelTime hq (hx ▸ (F.levelPoint_landing x.2).1))
      continuous_subtype_val.continuousAt
  · convert hb using 1
    funext x
    exact (F.levelPoint_landing x.2).2

/-- The landings form an open set of the middle level. -/
theorem eventually_exists_column_eq {x : M.carrier} (hx : x ∉ columnFeet W f δ low Θ) :
    ∀ᶠ q in 𝓝[{q | f q = c}] column W f δ c Θ c x,
      ∃ y, y ∉ columnFeet W f δ low Θ ∧ column W f δ c Θ c y = q := by
  have hd := F.height.pos
  obtain ⟨hex, -⟩ := F.levelPoint_landing hx
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (F.flow.eventually_levelTime_mem (F.field_middle (F.f_column_middle hx)) hex one_pos)]
    with q hq hq'
  refine F.exists_column_eq hq fun p _ hl hlim => ?_
  obtain ⟨t, ht⟩ := hq'.1
  have h1 := (F.flow.monotone_height q).le_of_tendsto
    (((F.height.contMDiff.continuous.sub continuous_const).tendsto p).comp hlim) t
  simp only [Pi.sub_apply, hl] at h1
  linarith [F.height.lt_low]

omit [IsEmpty N.carrier] in
/-- A small ball about the maximum is everything above some height over the upper value. -/
theorem exists_topSphere : ∃ (a ρ : ℝ) (φ : OpenPartialHomeomorph W.carrier E3),
    a ∈ Ioo high (f top) ∧ 0 < ρ ∧ top ∈ φ.source ∧ φ top = 0 ∧ closedBall 0 ρ ⊆ φ.target ∧
    {q | a ≤ f q} = φ.symm '' closedBall 0 ρ ∧
    (∀ x ∈ closedBall 0 ρ, f (φ.symm x) = f top - ‖x‖ ^ 2) ∧ ρ ^ 2 = f top - a := by
  obtain ⟨-, -, i, hi, φ, hφt, hφ0, -, -, hread⟩ :=
    F.height.critical top F.height.critical_top
  obtain rfl : i = 3 := by
    rcases hi with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h
    · linarith [F.height.low_lt, F.height.high_lt]
    · exact absurd rfl h
  have hf : ∀ y ∈ φ.source, f y = f top - ‖φ y‖ ^ 2 := fun y hy => by
    rw [(hread y hy).1, EuclideanSpace.norm_sq_eq]
    simp [morseSign, Fin.sum_univ_three]
    ring
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1 φ.open_target 0
    (hφ0 ▸ φ.map_source hφt)
  have hK : IsCompact (φ.symm '' ball 0 R)ᶜ :=
    (φ.isOpen_image_symm_of_subset_target isOpen_ball hRt).isClosed_compl.isCompact
  obtain ⟨m, hm, hmK⟩ : ∃ m < f top, ∀ y ∈ (φ.symm '' ball 0 R)ᶜ, f y ≤ m := by
    rcases ((φ.symm '' ball (0 : E3) R)ᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨f top - 1, by linarith, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne F.height.contMDiff.continuous.continuousOn
    refine ⟨f y, F.height.lt_top y fun e => hy ⟨0, mem_ball_self hR, ?_⟩, fun z hz => hmax hz⟩
    rw [← hφ0, e, φ.left_inv hφt]
  obtain ⟨a, ha, hat⟩ := exists_between (show max (max m high) (f top - R ^ 2) < f top from
    max_lt (max_lt hm F.height.high_lt) (by linarith [pow_pos hR 2]))
  simp only [max_lt_iff] at ha
  obtain ⟨⟨hm', hh'⟩, hR'⟩ := ha
  set ρ := Real.sqrt (f top - a)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = f top - a := Real.sq_sqrt (by linarith)
  have hsub : closedBall (0 : E3) ρ ⊆ φ.target :=
    (closedBall_subset_ball (lt_of_pow_lt_pow_left₀ 2 hR.le (by linarith))).trans hRt
  have hfφ : ∀ x ∈ φ.target, f (φ.symm x) = f top - ‖x‖ ^ 2 := fun x hx => by
    rw [hf _ (φ.map_target hx), φ.right_inv hx]
  refine ⟨a, ρ, φ, ⟨hh', hat⟩, hρ, hφt, hφ0, hsub, ?_, fun x hx => hfφ x (hsub hx), hρ2⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ : y ∈ φ.symm '' ball 0 R :=
      by_contra fun h => by linarith [hmK y h, show a ≤ f y from hy]
    refine ⟨x, mem_closedBall_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg x) hρ.le
      two_ne_zero).1 ?_), rfl⟩
    linarith [hfφ x (hRt hx), show a ≤ f (φ.symm x) from hy]
  · rintro ⟨x, hx, rfl⟩
    show a ≤ f (φ.symm x)
    rw [hfφ x (hsub hx)]
    linarith [pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx) 2]

omit [IsEmpty N.carrier] in
/-- **From above.**  The points of the middle level that run into no saddle above form a connected
set, also without finitely many of them. -/
theorem isPreconnected_middle_sdiff {G : Set W.carrier} (hG : G.Finite) :
    IsPreconnected ({q | f q = c ∧ ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
      ¬Tendsto (fun t => Θ t q) atTop (𝓝 p)} \ G) := by
  set L := {q | f q = c ∧ ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
      ¬Tendsto (fun t => Θ t q) atTop (𝓝 p)}
  have hfc := F.height.contMDiff.continuous
  -- a sphere about the maximum that is a whole level
  obtain ⟨a, ρ, φ, ⟨hh', hat⟩, hρ, -, -, hρK, hcap, hfφ, hρ2⟩ := F.exists_topSphere
  set Q : sphere (0 : E3) 1 → W.carrier := fun u => φ.symm (ρ • (u : E3))
  have hρn : ∀ u : sphere (0 : E3) 1, ‖ρ • (u : E3)‖ = ρ := fun u => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hρ.le]
  have hρt : ∀ u : sphere (0 : E3) 1, ρ • (u : E3) ∈ φ.target := fun u =>
    hρK (mem_closedBall_zero_iff.2 (hρn u).le)
  have hfQ : ∀ u, f (Q u) = a := fun u => by
    rw [hfφ _ (mem_closedBall_zero_iff.2 (hρn u).le), hρn, hρ2]
    ring
  have hlevel : ∀ y, f y = a → ∃ u, Q u = y := fun y hy => by
    obtain ⟨w, hw, rfl⟩ : y ∈ φ.symm '' closedBall 0 ρ := hcap ▸ hy.ge
    rw [hfφ w hw] at hy
    have hn : ‖w‖ = ρ := (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 (by linarith)
    refine ⟨⟨ρ⁻¹ • w, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), hn, inv_mul_cancel₀ hρ.ne']
    · simp only [Q, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hQi : Injective Q := fun u u' e =>
    Subtype.ext (smul_right_injective E3 hρ.ne' (φ.symm.injOn (hρt u) (hρt u') e))
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun u =>
    (φ.continuousAt_symm (hρt u)).comp (f := fun u : sphere (0 : E3) 1 => ρ • (u : E3))
      (continuous_subtype_val.const_smul ρ).continuousAt
  -- between the levels the only zeros are the saddles above
  have hzero : ∀ p, v' p = 0 → f p ∈ Icc c a →
      Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = high := fun p hp hI => by
    obtain ⟨hc, rfl | h | ⟨h, -⟩⟩ := F.critical_of_zero (F.middle_pos.trans_le hI.1) hp
    · linarith [hI.2]
    · linarith [hI.1, F.mem.1]
    · exact ⟨hc, h⟩
  have hva : ∀ u, v' (Q u) ≠ 0 := fun u hv => by
    have := (hzero _ hv ⟨by linarith [hfQ u, F.mem.2], (hfQ u).le⟩).2
    linarith [hfQ u]
  set P : sphere (0 : E3) 1 → W.carrier :=
    fun u => Sutured.levelPoint (fun q => f q - c) Θ 0 (Q u)
  set D := {u | (∃ t, f (Θ t (Q u)) - c = 0) ∧ P u ∉ G}
  have hexa : ∀ u, ∃ t, f (Θ t (Q u)) - c = a - c :=
    fun u => ⟨0, by rw [F.flow.map_zero, hfQ]⟩
  have hback : ∀ {u}, (∃ t, f (Θ t (Q u)) - c = 0) →
      Sutured.levelPoint (fun q => f q - c) Θ (a - c) (P u) = Q u := fun {u} _ => by
    rw [F.flow.levelPoint_levelPoint (hva u) (hexa u),
      F.flow.levelPoint_self (hva u) (by rw [hfQ])]
  -- only finitely many points of the sphere are left out
  obtain ⟨n, q, Ψ, -, hΨ, hq⟩ := F.exists_saddles_upper
  have hfin : Dᶜ.Finite := by
    have h1 : (⋃ j, {y | -v' y ≠ 0 ∧ -(f y - c) = -(a - c) ∧
        Tendsto (fun t => Θ (-t) y) atTop (𝓝 (q j))}).Finite :=
      finite_iUnion fun j => ((hΨ j).finite_descending_level F.flow.neg
        (neg_eq_zero.2 ((F.eq_zero_iff _).2 (.inr (hq.subset (mem_range_self j)).1))) _).1
    refine ((h1.preimage hQi.injOn).union
      ((hG.image (Sutured.levelPoint (fun q => f q - c) Θ (a - c))).preimage
        hQi.injOn)).subset fun u hu => ?_
    by_cases hex : ∃ t, f (Θ t (Q u)) - c = 0
    · exact .inr ⟨P u, not_not.1 fun h => hu ⟨hex, h⟩, hback hex⟩
    · obtain ⟨p, hp, hI, hlim⟩ := (F.flow.exists_time_or_tendsto_atBot (c := 0) (hva u)
        (by linarith [hfQ u, F.mem.2]) ((F.finite_zeros F.middle_pos).subset
          fun p hp => ⟨hp.1, by linarith [hp.2.1]⟩)).resolve_left hex
      obtain ⟨j, rfl⟩ : p ∈ range q := hq ▸ hzero p hp
        ⟨by linarith [hI.1], by linarith [hI.2, hfQ u]⟩
      exact .inl (mem_iUnion.2 ⟨j, neg_ne_zero.2 (hva u), by rw [hfQ],
        hlim.comp tendsto_neg_atTop_atBot⟩)
  -- the sphere without them is connected and lands onto the rest of the level
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hD : IsPreconnected D := by
    rw [show D = univ \ Dᶜ by simp]
    refine Manifold.isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) (I := 𝓡 2) ?_
      isOpen_univ ?_ (fun x _ => BoundarylessManifold.isInteriorPoint) hfin
    · rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]; norm_num
    · have := isPreconnected_sphere (x := (0 : E3)) (r := 1)
        (by rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]; norm_num)
      exact (Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1
        (by rwa [image_univ, Subtype.range_coe])
  have himg : L \ G = P '' D := by
    ext y
    constructor
    · rintro ⟨⟨hy, hns⟩, hyG⟩
      have hv := F.field_middle hy
      obtain ⟨t, ht⟩ : ∃ t, f (Θ t y) = a := by
        rcases F.flow.neg.exists_time_or_tendsto_atBot (c := -(a - c)) (neg_ne_zero.2 hv)
          (by linarith [F.mem.2]) ((F.finite_zeros F.middle_pos).subset
            fun p hp => ⟨neg_eq_zero.1 hp.1, by linarith [hp.2.2]⟩) with
          ⟨t, ht⟩ | ⟨p, hp, hI, hlim⟩
        · exact ⟨-t, by linarith⟩
        · obtain ⟨hc, hh⟩ := hzero p (neg_eq_zero.1 hp)
            ⟨by linarith [hI.2], by linarith [hI.1]⟩
          refine absurd ?_ (hns p hc hh)
          simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot
      obtain ⟨u, hu⟩ := hlevel _ ht
      have hPu : P u = y := by
        show Sutured.levelPoint (fun q => f q - c) Θ 0 (Q u) = y
        rw [hu, F.flow.levelPoint_flow hv ⟨0, by rw [F.flow.map_zero, hy, sub_self]⟩,
          F.flow.levelPoint_self hv (by rw [hy, sub_self])]
      exact ⟨u, ⟨⟨-t, by rw [hu, F.flow.flow_neg_flow, hy, sub_self]⟩, hPu ▸ hyG⟩, hPu⟩
    · rintro ⟨u, ⟨hex, huG⟩, rfl⟩
      have h0 : f (P u) = c := by
        have : f (P u) - c = 0 :=
          Sutured.IsHeightFlow.height_levelPoint (g := fun q => f q - c) hex
        linarith
      refine ⟨⟨h0, fun p _ hh hlim => ?_⟩, huG⟩
      obtain ⟨t, ht⟩ : ∃ t, Θ t (P u) = Q u :=
        ⟨_, by rw [← hback hex]; rfl⟩
      have h1 := (F.flow.monotone_height (P u)).ge_of_tendsto
        (((hfc.sub continuous_const).tendsto p).comp hlim) t
      simp only [Pi.sub_apply, ht, hfQ, hh] at h1
      linarith
  rw [himg]
  exact hD.image _ fun u hu =>
    ((F.flow.continuousAt_flow_levelTime (hva u) hu.1).comp hQc.continuousAt).continuousWithinAt

end IsMiddleFlow

end BorderedFloer
