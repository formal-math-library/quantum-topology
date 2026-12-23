/-
Lemmas only: the number of hits with a chain near a hyperbolic node.
-/
import Canon.Lemmas.BareCurves.NodeHits
import Canon.Lemmas.BareCurves.NoHits
import Canon.Lemmas.BareCurves.Node.Gluing

/-!
# Hits near a hyperbolic node

When two boundary points of a curve pass each other, its number of hits with a chain does not
change, and the curves with a band at the node have the same number of hits: there are none near the
node, if the chain leaves the threefold in a direction that is independent of the curve.

## Main result

* `BareCurves.ChainSystem.exists_hits_band`
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
  (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i)
  {t₀ : ℝ} {u : BareMap (range i)} {w : ℝ → u.carrier → X}
include hi

/-- **Near a hyperbolic node** the numbers of hits do not change. -/
theorem ChainSystem.exists_hits_band (B : Band J i t₀ u) (hw : IsEdgeMotion J t₀ u w)
    (h : IsHyperbolic E t₀ u w) {η : R3} (hη : η ∈ ball 0 1) (hη' : C.IsSkew (t₀, η) u)
    (hm : ∀ m : thickening F, i m = u.toFun (B.left 0) → LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.left 0) (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.right 0) (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (t₀, η) m))]) (k : ι)
    {K : Set u.carrier} (hK : IsClopen K) (hK' : B.left 0 ∈ K ↔ B.right 0 ∈ K) :
    ∃ n, (∀ᶠ r in 𝓝[>] 0, C.hits k (B.time r, η) (B.curve r)
        (B.map r '' (K ∩ offDiscs B.radius r B.left B.right)) = n) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
          C.hits k (t, η) v (e '' K) = n := by
  obtain ⟨-, hw0, -, hw2⟩ := id hw
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun :=
    hw0 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hρ := B.radius_pos
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt hρ⟩
  obtain ⟨m, hm0⟩ := u.mapsTo_boundary ((B.isEdgeDisc_left.mem_boundary_iff 0 h0).2 rfl)
  obtain ⟨hmU, hm1, hm2⟩ := B.mfderiv_two_ne_zero hu (hi.contMDiff.mdifferentiableAt (by simp)) hm0
    (hm m hm0)
  obtain ⟨ε, hε, hnode⟩ := C.exists_forall_mem_boundary hi.contMDiff k hη (pow_pos hρ 2)
    B.contDiffOn_time B.isFlatChart hmU hm1 (by rwa [B.time_zero])
  -- there are no hits near the node
  have hno {r : ℝ} (hr : r ∈ Ico 0 (B.radius ^ 2)) (hrε : r < ε) {x : u.carrier} {a : ℂ}
      (ha : a ∈ halfDisc B.radius) (hx : x = B.left a ∨ x = B.right a) (har : r ≤ B.radius * ‖a‖)
      (haε : ‖a‖ < ε) (haε' : r / ‖a‖ < ε) {w : C.carrier k}
      (hw : w ∈ (𝓡∂ 4).interior (C.carrier k))
      (hwx : C.room (B.path r x) = C.toFun k (B.time r, η) w) : False := by
    refine (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨hw, ?_⟩
    have hr1 : r ∈ ball 0 (B.radius ^ 2) := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1]
      exact hr.2
    have hr2 := abs_of_nonneg hr.1
    have h1 : ‖-r / a‖ < ε := by
      rwa [neg_div, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1]
    obtain rfl | rfl := hx
    · obtain ⟨h2, h3⟩ := B.path_left r hr1 a ha (hr2.trans_le har)
      refine hnode r _ (hr2.trans_lt hrε) h2 ?_ (by rw [h3]; rfl) w hwx.symm
      rw [h3]
      refine (pi_norm_lt_iff hε).2 fun l => ?_
      fin_cases l
      exacts [haε, h1, norm_zero.trans_lt hε]
    · obtain ⟨h2, h3⟩ := B.path_right r hr1 a ha (hr2.trans_le har)
      refine hnode r _ (hr2.trans_lt hrε) h2 ?_ (by rw [h3]; rfl) w hwx.symm
      rw [h3]
      refine (pi_norm_lt_iff hε).2 fun l => ?_
      fin_cases l
      exacts [h1, haε, norm_zero.trans_lt hε]
  obtain ⟨ε₁, h1, h1'⟩ := exists_between (lt_min hε hρ)
  obtain ⟨ε₀, h2, h2'⟩ := exists_between h1
  rw [lt_min_iff] at h1'
  -- the part of the curve off the node
  let K' : Set u.carrier := K ∩ offDiscs B.radius (B.radius * ε₀) B.left B.right
  let D : Set u.carrier := B.left '' (halfDisc B.radius ∩ ball 0 ε₁) ∪
    B.right '' (halfDisc B.radius ∩ ball 0 ε₁)
  have hD : IsOpen D := (B.isEdgeDisc_left.isOpen_image isOpen_ball).union
    (B.isEdgeDisc_right.isOpen_image isOpen_ball)
  have hA : IsCompact (K \ D) := (hK.isClosed.sdiff hD).isCompact
  have hAK : K \ D ⊆ K' := by
    refine fun x hx => ⟨hx.1, fun a ha har => ?_⟩
    have h3 : a ∈ ball 0 ε₁ :=
      mem_ball_zero_iff.2 ((le_of_mul_le_mul_left har hρ).trans_lt h2')
    exact ⟨fun h => hx.2 (.inl ⟨a, ⟨ha, h3⟩, h.symm⟩), fun h => hx.2 (.inr ⟨a, ⟨ha, h3⟩, h.symm⟩)⟩
  have hK'o : IsOpen K' := hK.isOpen.inter (isOpen_offDiscs hρ B.isEdgeDisc_left B.isEdgeDisc_right
    (by nlinarith))
  have hDK {x : u.carrier} (hx : x ∈ K') (hxD : x ∈ D) : ∃ a ∈ halfDisc B.radius,
      (x = B.left a ∨ x = B.right a) ∧ ε₀ < ‖a‖ ∧ ‖a‖ < ε₁ := by
    obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ | ⟨a, ⟨ha, ha'⟩, rfl⟩ := hxD
    · exact ⟨a, ha, .inl rfl, not_le.1 fun h => (hx.2 a ha (by gcongr)).1 rfl,
        mem_ball_zero_iff.1 ha'⟩
    · exact ⟨a, ha, .inr rfl, not_le.1 fun h => (hx.2 a ha (by gcongr)).2 rfl,
        mem_ball_zero_iff.1 ha'⟩
  -- the number of hits of the nodal curve
  have hap (K : Set u.carrier) := C.isApart_of_isEdgeMotion hi hw hη hη' k (K := K)
    fun p hp => h.1 p hp.2
  have hr0 : (0 : ℝ) ∈ Ico 0 (B.radius ^ 2) := ⟨le_rfl, pow_pos hρ 2⟩
  have hno0 {x : u.carrier} {a : ℂ} (ha : a ∈ halfDisc B.radius) (hx : x = B.left a ∨ x = B.right a)
      (haε : ‖a‖ < ε) {w : C.carrier k} (hw : w ∈ (𝓡∂ 4).interior (C.carrier k))
      (hwx : C.room (u.toFun x) = C.toFun k (t₀, η) w) : False := by
    rw [← B.time_zero, ← B.path_zero] at hwx
    exact hno hr0 hε ha hx (by positivity) haε (by rwa [zero_div]) hw hwx
  obtain ⟨n, hn⟩ := C.exists_hasHits hi hu hη k (hap K') hK'o hA hAK fun x hx => by
    refine ⟨⟨hx.1.1.1, fun hxD => ?_⟩, mem_univ _⟩
    obtain ⟨a, ha, hxa, -, ha'⟩ := hDK hx.1.1 hxD
    exact hno0 ha hxa (ha'.trans h1'.1) hx.2.1 hx.2.2
  have hnK : HasHits (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k (t₀, η)) n := by
    refine hn.mono inter_subset_left fun x hx => ⟨⟨hx.1.1, fun a ha har => ?_⟩, mem_univ _⟩
    rw [← not_or]
    exact fun h => hno0 ha h ((le_of_mul_le_mul_left har hρ).trans_lt (h2'.trans h1'.1))
      hx.2.1 hx.2.2
  refine ⟨n, ?_, ?_⟩
  · have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (B.radius ^ 2) ∧ r < ε ∧ r < B.radius * ε₀ ∧
        r < ε * ε₀ ∧ r < ε₀ * ε₀ := by
      have h3 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
        nhdsWithin_le_nhds (gt_mem_nhds hδ)
      filter_upwards [Ioo_mem_nhdsGT (pow_pos hρ 2), h3 hε, h3 (mul_pos hρ h2), h3 (mul_pos hε h2),
        h3 (mul_pos h2 h2)] with r h4 h5 h6 h7 h8 using ⟨h4, h5, h6, h7, h8⟩
    have hoff {r : ℝ} (hr : r < B.radius * ε₀) : K' ⊆ offDiscs B.radius r B.left B.right :=
      inter_subset_right.trans (offDiscs_anti hr.le)
    have hτ : Tendsto B.time (𝓝[>] 0) (𝓝 t₀) := by
      have h3 := B.contDiffOn_time.continuousOn.continuousAt (ball_mem_nhds 0 (pow_pos hρ 2))
      rw [ContinuousAt, B.time_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hC1 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) (𝓝[>] 0) B.path u.toFun K' := by
      rw [← B.path_zero]
      refine tendsC1_of_contMDiffAt (I'' := 𝓘(ℝ, ℝ)) (f := B.path) (τ := id) (fun x hx => ?_)
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      obtain ⟨h3, h4⟩ := hx.2 0 h0 (by rw [norm_zero, mul_zero]; positivity)
      exact (B.contMDiffAt_path x h3 h4).of_le (by simp)
    have h3 := eventually_hasHits (C := C) hi.isEmbedding hτ hη hK'o hA hAK hu.contMDiffOn
      (f' := B.path) ?_ hC1 ?_ k (hap K') ?_ hn
    · filter_upwards [h3, hsmall] with r h3 ⟨hr, h4, h5, h6, h7⟩
      have hinj : InjOn (B.map r) K' := fun x hx y hy hxy => by
        obtain hxy | ⟨a, ha, b, hb, hab, hxy⟩ :=
          (B.map_eq_map_iff r hr x (hoff h5 hx) y (hoff h5 hy)).1 hxy
        · exact hxy
        have h8 := congrArg norm hab
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at h8
        have h9 (h10 : B.left a ∈ K') (h11 : B.right b ∈ K') : False := by
          have h12 : ε₀ < ‖a‖ := not_le.1 fun h => (h10.2 a ha (by gcongr)).1 rfl
          have h13 : ε₀ < ‖b‖ := not_le.1 fun h => (h11.2 b hb (by gcongr)).2 rfl
          nlinarith
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hxy
        exacts [(h9 hx hy).elim, (h9 hy hx).elim]
      have h8 : HasHits (C.orientation k) (B.map r '' K') (C.room ∘ (B.curve r).toFun)
          (C.toFun k (B.time r, η)) n := by
        refine (hasHits_image_iff hK'o ((B.contMDiffOn_map r hr).mono (hoff h5)) hinj
          (fun p hp => B.preservesAt_map r hr p (hoff h5 hp))
          fun p hp => B.map_mem_boundary_iff r hr p (hoff h5 hp)).2 (h3.congr fun p hp => ?_)
        exact congrArg C.room (B.curve_map r hr p (hoff h5 hp)).symm
      refine C.hits_eq hη (B.isClopen_image_map hK hK' hr).isOpen
        (h8.mono (image_mono fun x hx => ⟨hx.1, hoff h5 hx⟩) fun y hy => ⟨?_, mem_univ _⟩)
      obtain ⟨⟨⟨x, hx, hxy⟩, -⟩, hyw, hye⟩ := hy
      rw [← hxy, Function.comp_apply, B.curve_map r hr x hx.2] at hye
      by_cases hxK : x ∈ K'
      · exact ⟨x, hxK, hxy⟩
      -- a point near the node is glued to one off the node
      obtain ⟨a, ha, har, hxa⟩ : ∃ a ∈ halfDisc B.radius, B.radius * ‖a‖ ≤ B.radius * ε₀ ∧
          (x = B.left a ∨ x = B.right a) := by
        by_contra! h9
        exact hxK ⟨hx.1, h9⟩
      have ha0 : r < B.radius * ‖a‖ := not_le.1 fun h9 => hxa.elim (hx.2 a ha h9).1 (hx.2 a ha h9).2
      have haε := (le_of_mul_le_mul_left har hρ).trans_lt (h2'.trans h1'.1)
      have h9 : ε ≤ r / ‖a‖ := not_lt.1 fun h9 =>
        hno (Ioo_subset_Ico_self hr) h4 ha hxa ha0.le haε h9 hyw hye
      have h10 {s : ℝ} (hs : ‖a‖ * s = r) : B.radius * ε₀ < B.radius * s := by
        have h11 : 0 < ‖a‖ := pos_of_mul_pos_right (hr.1.trans ha0) hρ.le
        rw [← hs, mul_div_cancel_left₀ _ h11.ne'] at h9
        exact mul_lt_mul_of_pos_left ((h2'.trans h1'.1).trans_le h9) hρ
      obtain rfl | rfl := hxa
      · obtain ⟨b, hb, hab, -, h11⟩ := B.exists_map_left_eq hr ha ha0
        refine ⟨B.right b, ⟨(B.left_mem_iff hK hK' ha hb).1 hx.1, ?_⟩, h11.symm.trans hxy⟩
        rw [offDiscs_swap]
        exact (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).2 (h10 hab)
      · obtain ⟨b, hb, hab, -, h11⟩ := B.exists_map_right_eq hr ha ha0
        refine ⟨B.left b, ⟨(B.left_mem_iff hK hK' hb ha).2 hx.1, ?_⟩, h11.symm.trans hxy⟩
        exact (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint hb).2
          (h10 ((mul_comm _ _).trans hab))
    · filter_upwards [hsmall] with r ⟨hr, h4, h5, h6, h7⟩
      exact ((B.isEdgeHolomorphic r hr).1.comp_contMDiffOn ((B.contMDiffOn_map r hr).mono
        (hoff h5))).congr fun x hx => (B.curve_map r hr x (hoff h5 hx)).symm
    · filter_upwards [hsmall] with r ⟨hr, h4, h5, h6, h7⟩ p hp
      rw [← B.curve_map r hr p (hoff h5 hp.1)]
      exact (B.curve r).mapsTo_boundary ((B.map_mem_boundary_iff r hr p (hoff h5 hp.1)).2 hp.2)
    · filter_upwards [hsmall] with r ⟨hr, h4, h5, h6, h7⟩ x hx
      refine ⟨⟨hx.1.1.1, fun hxD => ?_⟩, mem_univ _⟩
      obtain ⟨a, ha, hxa, ha0, ha'⟩ := hDK hx.1.1 hxD
      exact hno (Ioo_subset_Ico_self hr) h4 ha hxa (h5.le.trans (by gcongr)) (ha'.trans h1'.1)
        ((div_lt_iff₀ (h2.trans ha0)).2 (h6.trans (by gcongr))) hx.2.1 hx.2.2
  · have h3 := C.eventually_hasHits_of_isEdgeMotion hi.isEmbedding hw hη k hK.isOpen
      hK.isClosed.isCompact subset_rfl (hap K) (.of_forall fun t x hx => ⟨hx.1.1, mem_univ _⟩) hnK
    filter_upwards [nhdsWithin_le_nhds h3] with t ht v e _ he hve
    refine C.hits_image_eq hη he hK.isOpen ?_
    rwa [hve]

end BareCurves
