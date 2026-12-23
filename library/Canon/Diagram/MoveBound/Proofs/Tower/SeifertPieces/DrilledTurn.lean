/-
Turning and squeezing a collar with a drilled circle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Drill
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The collar of a drilled level

In the collar of a drilled level the first coordinate circle turns every level and keeps the
drilled solid torus.  A change of the levels that fixes the inner end extends by the identity to a
map of the level into itself.

## Main definitions

* `LowDimensionalTopology.Tower.collarTurn`: the turn of the collar along the first coordinate.
* `LowDimensionalTopology.Tower.collarSqueeze`: the change of levels continued by the identity.
-/

open Set Metric Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x} {t N : ℕ}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ} {τ : SolidTori 1}

/-- A point of the collar moved by `p.2` along the first coordinate circle. -/
def collarTurn (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ)
    (χ : ℂ → EuclideanSpace ℝ (Fin 3)) (d : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  c (χ (d (ci p.1).1 + p.2), (ci p.1).2)

open Classical in
/-- The levels of the collar changed by `g`, and the identity off the collar. -/
def collarSqueeze (X : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) then c ((ci x).1, g (ci x).2) else x

namespace IsCollarDrilled

variable (hd : IsCollarDrilled X h c ci N χ d τ)
include hd

theorem chart_mem_frontier (z : ℂ) : χ z ∈ frontier X :=
  hd.chart.range_eq ▸ mem_range_self z

theorem inv_apply (z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ci (c (χ z, s)) = (χ z, s) :=
  hd.invOn.1 ⟨hd.chart_mem_frontier z, hs⟩

theorem mem_collar (z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c (χ z, s) ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) :=
  mem_image_of_mem c ⟨hd.chart_mem_frontier z, hs⟩

theorem exists_of_mem_collar {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) :
    ∃ z, ∃ s ∈ Icc (0 : ℝ) 1, c (χ z, s) = x := by
  obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := hd.chart.range_eq.symm.subset hp
  exact ⟨z, s, hs, rfl⟩

theorem frontier_subset_collar : frontier X ⊆ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) :=
  fun x hx => ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hd.zero x hx⟩

theorem isCompact_collar (hX : IsCompact X) :
    IsCompact (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) :=
  ((hX.of_isClosed_subset isClosed_frontier hX.isClosed.frontier_subset).prod
    isCompact_Icc).image_of_continuousOn hd.continuousOn

/-- The open collar is open in space. -/
theorem isOpen_openCollar : IsOpen (c '' (frontier X ×ˢ Ioo (0 : ℝ) 1)) := by
  let q : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => c (χ p.1, p.2)
  have hqc : ContinuousOn q (univ ×ˢ Icc 0 1) :=
    hd.continuousOn.comp ((hd.chart.continuous.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun p hp => ⟨hd.chart_mem_frontier p.1, hp.2⟩
  have hcover : c '' (frontier X ×ˢ Ioo (0 : ℝ) 1) =
      ⋃ p : ℂ × ℝ, q '' (univ ×ˢ Ioo 0 1 ∩ ball p (1 / 2)) := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hd.chart.range_eq.symm.subset hy
      exact ⟨(z, s), (z, s), ⟨⟨mem_univ _, hs⟩, mem_ball_self (by norm_num)⟩, rfl⟩
    · rintro ⟨p, a, ⟨ha, -⟩, rfl⟩
      exact ⟨(χ a.1, a.2), ⟨hd.chart_mem_frontier a.1, ha.2⟩, rfl⟩
  rw [hcover]
  refine isOpen_iUnion fun p => Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])
    ((isOpen_univ.prod isOpen_Ioo).inter isOpen_ball)
    (hqc.mono fun x hx => ⟨mem_univ _, Ioo_subset_Icc_self hx.1.2⟩) fun x hx y hy hxy => ?_
  have he := (hd.inv_apply x.1 (Ioo_subset_Icc_self hx.1.2)).symm.trans
    ((congrArg ci hxy).trans (hd.inv_apply y.1 (Ioo_subset_Icc_self hy.1.2)))
  simp only [Prod.mk.injEq] at he
  obtain ⟨a, b, hab⟩ := (hd.chart.eq_iff _ _).1 he.1
  have h1 : dist x.1 y.1 < 1 := by
    have := (max_lt_iff.1 ((Prod.dist_eq (x := x) (y := p)) ▸ mem_ball.1 hx.2)).1
    have := (max_lt_iff.1 ((Prod.dist_eq (x := y) (y := p)) ▸ mem_ball.1 hy.2)).1
    linarith [dist_triangle_right x.1 y.1 p.1]
  rw [dist_eq_norm, hab] at h1
  have ha : |(a : ℝ)| < 1 := by simpa using (Complex.abs_re_le_norm _).trans_lt h1
  have hb : |(b : ℝ)| < 1 := by simpa using (Complex.abs_im_le_norm _).trans_lt h1
  have ha0 : a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
  have hb0 : b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
  refine Prod.ext (sub_eq_zero.1 ?_) he.2
  rw [hab, ha0, hb0]
  simp

/-- The collar is a neighbourhood in the level of its points below the inner end. -/
theorem collar_mem_nhdsWithin {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ c '' (frontier X ×ˢ Ico (0 : ℝ) 1)) :
    c '' (frontier X ×ˢ Icc (0 : ℝ) 1) ∈ nhdsWithin x X := by
  obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hx
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [hd.zero p hp]
    exact Filter.mem_of_superset (hd.nhds p hp) (image_mono (prod_mono le_rfl Ico_subset_Icc_self))
  · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      (hd.isOpen_openCollar.mem_nhds ⟨(p, s), ⟨hp, h0, hs.2⟩, rfl⟩)
      (image_mono (prod_mono le_rfl Ioo_subset_Icc_self)))

/-- A point of the collar next to the rest of the level lies on the inner end. -/
theorem level_eq_one {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1))
    (hx' : x ∈ closure (X \ c '' (frontier X ×ˢ Icc (0 : ℝ) 1))) : (ci x).2 = 1 := by
  obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hx
  rw [hd.invOn.1 ⟨hp, hs⟩]
  refine hs.2.antisymm (not_lt.1 fun hlt => ?_)
  obtain ⟨U, hU, hxU, hsub⟩ :=
    mem_nhdsWithin.1 (hd.collar_mem_nhdsWithin ⟨(p, s), ⟨hp, hs.1, hlt⟩, rfl⟩)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx' U hU hxU
  exact hy.2 (hsub ⟨hyU, hy.1⟩)

theorem squeeze_apply (g : ℝ → ℝ) (z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    collarSqueeze X c ci g (c (χ z, s)) = c (χ z, g s) := by
  rw [collarSqueeze, if_pos (hd.mem_collar z hs), hd.inv_apply z hs]

theorem continuousOn_squeeze (hX : IsCompact X) {g : ℝ → ℝ} (hg : Continuous g)
    (hgI : MapsTo g (Icc 0 1) (Icc 0 1)) (hg1 : g 1 = 1) :
    ContinuousOn (collarSqueeze X c ci g) X := by
  set C := c '' (frontier X ×ˢ Icc (0 : ℝ) 1)
  have hcover : X ⊆ C ∪ closure (X \ C) := fun x hx => by
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr (subset_closure ⟨hx, h⟩)
  refine (ContinuousOn.union_of_isClosed ?_ ?_ (hd.isCompact_collar hX).isClosed
    isClosed_closure).mono hcover
  · refine ContinuousOn.congr ?_ fun x hx => if_pos hx
    refine hd.continuousOn.comp ((continuous_fst.comp_continuousOn hd.continuousOn_inv).prodMk
      (hg.comp_continuousOn (continuous_snd.comp_continuousOn hd.continuousOn_inv))) ?_
    rintro _ ⟨p, hp, rfl⟩
    show ((ci (c p)).1, g (ci (c p)).2) ∈ _
    rw [hd.invOn.1 hp]
    exact ⟨hp.1, hgI hp.2⟩
  · refine continuousOn_id.congr fun x hx => ?_
    show collarSqueeze X c ci g x = x
    by_cases h : x ∈ C
    · rw [collarSqueeze, if_pos h, hd.level_eq_one h hx, hg1, ← hd.level_eq_one h hx]
      exact hd.invOn.2 h
    · exact if_neg h

theorem squeeze_mem {g : ℝ → ℝ} (hgI : MapsTo g (Icc 0 1) (Icc 0 1))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ X) : collarSqueeze X c ci g x ∈ X := by
  by_cases h : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1)
  · obtain ⟨p, hp, rfl⟩ := h
    rw [collarSqueeze, if_pos (mem_image_of_mem c hp), hd.invOn.1 hp]
    exact hd.mapsTo ⟨hp.1, hgI hp.2⟩
  · rwa [collarSqueeze, if_neg h]

theorem turn_apply (z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    collarTurn c ci χ d (c (χ z, s), u) = c (χ (z + u), s) := by
  obtain ⟨a, b, hab⟩ :=
    (hd.chart.eq_iff _ _).1 (hd.chart.section_spec _ (hd.chart_mem_frontier z)).1
  have hχ : χ (d (χ z) + u) = χ (z + u) :=
    (hd.chart.eq_iff _ _).2 ⟨a, b, by rw [← hab]; ring⟩
  simp only [collarTurn, hd.inv_apply z hs, hχ]

theorem turn_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1))
    (u : ℝ) : collarTurn c ci χ d (x, u) ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨z, s, hs, rfl⟩ := hd.exists_of_mem_collar hx
  rw [hd.turn_apply z hs]
  exact hd.mem_collar _ hs

theorem turn_int {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1))
    (k : ℤ) : collarTurn c ci χ d (x, (k : ℝ)) = x := by
  obtain ⟨z, s, hs, rfl⟩ := hd.exists_of_mem_collar hx
  rw [hd.turn_apply z hs]
  exact congrArg (fun y => c (y, s)) ((hd.chart.eq_iff _ _).2 ⟨k, 0, by push_cast; ring⟩)

theorem turn_injOn {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) :
    InjOn (fun u => collarTurn c ci χ d (x, u)) (Ico (0 : ℝ) 1) := by
  intro u hu v hv huv
  obtain ⟨z, s, hs, rfl⟩ := hd.exists_of_mem_collar hx
  simp only [hd.turn_apply z hs] at huv
  have he := (hd.inv_apply _ hs).symm.trans ((congrArg ci huv).trans (hd.inv_apply _ hs))
  obtain ⟨a, b, hab⟩ := (hd.chart.eq_iff _ _).1 (Prod.mk.injEq .. ▸ he).1
  have hre : u - v = a := by simpa using congrArg Complex.re hab
  have ha : |(a : ℝ)| < 1 := by
    rw [← hre, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have ha0 : a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
  rw [ha0, Int.cast_zero] at hre
  linarith

theorem continuousOn_turn :
    ContinuousOn (collarTurn c ci χ d)
      ((c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) ×ˢ Icc (0 : ℝ) 1) := by
  set C := c '' (frontier X ×ˢ Icc (0 : ℝ) 1)
  let sq : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1
  let D : Set ((ℂ × ℝ) × ℝ) := (sq ×ˢ Icc 0 1) ×ˢ Icc 0 1
  have hD : IsCompact D :=
    ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  have := isCompact_iff_compactSpace.1 hD
  let Φ : D → ↥(C ×ˢ Icc (0 : ℝ) 1) :=
    fun p => ⟨(c (χ p.1.1.1, p.1.1.2), p.1.2), hd.mem_collar _ p.2.1.2, p.2.2⟩
  have hcoll : ∀ f : D → ℂ, Continuous f → Continuous fun p : D => c (χ (f p), p.1.1.2) :=
    fun f hf => hd.continuousOn.comp_continuous
      ((hd.chart.continuous.comp hf).prodMk (by fun_prop))
      fun p => ⟨hd.chart_mem_frontier _, p.2.1.2⟩
  have hΦc : Continuous Φ :=
    ((hcoll (fun p => p.1.1.1) (by fun_prop)).prodMk (by fun_prop)).subtype_mk _
  have hΦs : Function.Surjective Φ := by
    rintro ⟨⟨x, u⟩, hxu⟩
    obtain ⟨⟨⟨y, s⟩, ⟨hy, hs⟩, he⟩, hu⟩ := hxu
    obtain rfl : c (y, s) = x := he
    exact ⟨⟨((d y, s), u), ⟨(hd.chart.section_spec y hy).2, hs⟩, hu⟩,
      Subtype.ext (Prod.ext (by simp [Φ, (hd.chart.section_spec y hy).1]) rfl)⟩
  have hq : Topology.IsQuotientMap Φ := hΦc.isClosedMap.isQuotientMap hΦc hΦs
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact (hcoll (fun p => p.1.1.1 + p.1.2) (by fun_prop)).congr
    fun p => (hd.turn_apply p.1.1.1 p.2.1.2 p.1.2).symm

theorem mem_openSet_iff (z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c (χ z, s) ∈ τ.openSet ↔ |Int.fract z.im - 1 / 2| < 1 / 4 ∧ |s - 1 / 2| < 1 / 4 := by
  rw [hd.openSet_eq]
  refine ⟨?_, fun hzs => ⟨(z, s), hzs, rfl⟩⟩
  rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, e⟩
  have hr' : r ∈ Icc (0 : ℝ) 1 := by
    have := abs_lt.1 hr
    constructor <;> linarith [this.1, this.2]
  have he := (hd.inv_apply w hr').symm.trans ((congrArg ci e).trans (hd.inv_apply z hs))
  simp only [Prod.mk.injEq] at he
  obtain ⟨a, b, hab⟩ := (hd.chart.eq_iff _ _).1 he.1
  have him : w.im = z.im + b := by
    have : w.im - z.im = b := by simpa using congrArg Complex.im hab
    linarith
  simp only [him, he.2, Int.fract_add_intCast] at hw hr
  exact ⟨hw, hr⟩

theorem openSet_subset_collar : τ.openSet ⊆ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) := by
  rw [hd.openSet_eq]
  rintro _ ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
  have := abs_lt.1 hs
  exact hd.mem_collar z ⟨by linarith [this.1], by linarith [this.2]⟩

theorem frontier_openSet_subset_collar (hX : IsCompact X) :
    frontier τ.openSet ⊆ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) :=
  frontier_subset_closure.trans
    (closure_minimal hd.openSet_subset_collar (hd.isCompact_collar hX).isClosed)

theorem turn_mem_openSet_iff {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) (u : ℝ) :
    collarTurn c ci χ d (x, u) ∈ τ.openSet ↔ x ∈ τ.openSet := by
  obtain ⟨z, s, hs, rfl⟩ := hd.exists_of_mem_collar hx
  rw [hd.turn_apply z hs, hd.mem_openSet_iff _ hs, hd.mem_openSet_iff _ hs]
  simp

/-- The turn keeps the frontier of the level and that of the solid torus. -/
theorem turn_mem_frontier (hX : IsCompact X) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier X ∪ frontier τ.openSet) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    collarTurn c ci χ d (x, u) ∈ frontier X ∪ frontier τ.openSet := by
  rcases hx with hx | hx
  · obtain ⟨z, rfl⟩ := hd.chart.range_eq.symm.subset hx
    rw [← hd.zero (χ z) hx, hd.turn_apply z ⟨le_rfl, zero_le_one⟩,
      hd.zero _ (hd.chart_mem_frontier _)]
    exact Or.inl (hd.chart_mem_frontier _)
  · refine Or.inr ?_
    have hxC := hd.frontier_openSet_subset_collar hX hx
    rw [τ.isOpen_openSet.frontier_eq] at hx ⊢
    refine ⟨?_, fun hin => hx.2 ((hd.turn_mem_openSet_iff hxC u).1 hin)⟩
    have hcont : ContinuousWithinAt (fun y => collarTurn c ci χ d (y, u)) τ.openSet x :=
      (hd.continuousOn_turn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => ⟨hy, hu⟩).continuousWithinAt hxC |>.mono hd.openSet_subset_collar
    exact hcont.mem_closure hx.1
      fun y hy => (hd.turn_mem_openSet_iff (hd.openSet_subset_collar hy) u).2 hy

end IsCollarDrilled

end LowDimensionalTopology.Tower

end
