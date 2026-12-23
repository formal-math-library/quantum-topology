/-
The quadrants of the boxes of a drawing and the regions of the plane off the shadow.
-/
import Canon.Knot.StateSurface.Proofs.FibreModel
import Canon.Knot.StateSurface.Proofs.FibreRealisation
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Quadrants and regions

The shadow of a link with a connected code is drawn by a plane realisation of the code.  In a box
of a drawing the arc that leaves by a slot starts along the half axis of that slot, so each open
quadrant lies in the region on the left of its first slot.

## Main results

* `SkeinStructure.StateSurface.exists_realisation`: the realisation and its support.
* `SkeinStructure.StateSurface.Drawing.box_mem_leftRegion`: the quadrants.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Complex (equivRealProdCLM)

namespace SkeinStructure.StateSurface

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The shadow of a link is the union of the shadows of its components. -/
theorem mem_shadow_iff {q : ℝ × ℝ} :
    q ∈ groundPoint '' L.carrier ↔ ∃ i t, L.toPeriodOne.shadow i t = q := by
  rw [← Knot.Link.image_toPeriodOne]
  simp only [Canon.Link.image, image_iUnion, mem_iUnion, mem_image, mem_range]
  exact ⟨fun ⟨i, _, ⟨t, rfl⟩, h⟩ => ⟨i, t, h⟩, fun ⟨i, t, h⟩ => ⟨i, _, ⟨t, rfl⟩, h⟩⟩

variable {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- A plane realisation whose arcs run along the strands of a drawing from their crossings. -/
def IsStrandRealisation (V : C.Visits L.toPeriodOne)
    (R : C.toUnorientedDiagram.PlaneRealisation) : Prop :=
  ∀ x : Fin C.numCrossings × Fin 4, ∃ μ : ℝ, (if C.isOutgoing x then 0 < μ else μ < 0) ∧
    ∀ t, R.arc x t = L.toPeriodOne.complexShadow (V.comp (x.1, Canon.LinkDiagram.isUpper x))
      (V.time (x.1, Canon.LinkDiagram.isUpper x) + μ * t)

/-- A drawn code with a crossing on every component is realised by arcs along the shadow, which
cover it. -/
theorem exists_realisation (hV : ∀ i, ∃ x, V.comp x = i) :
    ∃ R : C.toUnorientedDiagram.PlaneRealisation, IsStrandRealisation V R ∧
      R.support = equivRealProdCLM.symm '' (groundPoint '' L.carrier) := by
  obtain ⟨R, hR⟩ := Canon.LinkDiagram.IsProjectionVia.exists_planeRealisation
    (L := L.toPeriodOne) (D := C) V.generic (strand := V.strand)
    ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
  refine ⟨R, hR, Subset.antisymm ?_ ?_⟩
  · intro v hv
    obtain ⟨x, t, -, rfl⟩ := mem_iUnion.1 hv
    obtain ⟨μ, -, hμ⟩ := hR x
    rw [hμ]
    exact mem_image_of_mem _ (mem_shadow_iff.2 ⟨_, _, rfl⟩)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨i, t, rfl⟩ := mem_shadow_iff.1 hq
  change t ∈ L.toPeriodOne.complexShadow i ⁻¹' R.support
  have hclosed : IsClosed (L.toPeriodOne.complexShadow i ⁻¹' R.support) :=
    R.isClosed_support.preimage (L.toPeriodOne.contDiff_complexShadow i).continuous
  obtain ⟨y, rfl⟩ := hV i
  have hne : (L.toPeriodOne.complexShadow (V.comp y) ⁻¹' R.support).Nonempty := by
    refine ⟨V.time y, ?_⟩
    obtain ⟨μ, -, hμ⟩ := hR (y.1, C.outSlot y.1 y.2)
    rw [mem_preimage]
    have := R.mem_support (x := (y.1, C.outSlot y.1 y.2)) (t := 0) ⟨le_rfl, zero_le_one⟩
    rwa [hμ, mul_zero, add_zero, Canon.LinkDiagram.isUpper_outSlot] at this
  suffices hopen : IsOpen (L.toPeriodOne.complexShadow (V.comp y) ⁻¹' R.support) by
    exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne).symm.subset (mem_univ t)
  rw [isOpen_iff_mem_nhds]
  intro s hs
  by_cases hd : L.toPeriodOne.IsDoublePoint (V.comp y, s)
  · obtain ⟨⟨c, b⟩, hz⟩ := (V.mem_range (V.comp y, Int.fract s)).2
      ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by
        have := (L.toPeriodOne.isDoublePoint_iff_of_eq_add_int (V.comp y) (Int.fract s) ⌊s⌋).1
        rw [Int.fract_add_floor] at this
        exact this hd⟩
    obtain ⟨μ, hμs, hμ⟩ := hR (c, C.outSlot c b)
    obtain ⟨ν, hνs, hν⟩ := hR (c, C.inSlot c b)
    have hout : C.isOutgoing (c, C.outSlot c b) = true := by
      cases b <;> cases hp : C.isPositive c <;>
        simp [Canon.LinkDiagram.isOutgoing, Canon.LinkDiagram.outSlot, hp]
    have hin : C.isOutgoing (c, C.inSlot c b) = false := by
      cases b <;> cases hp : C.isPositive c <;>
        simp [Canon.LinkDiagram.isOutgoing, Canon.LinkDiagram.inSlot, hp]
    rw [hout, if_pos rfl] at hμs
    rw [hin, if_neg (by simp)] at hνs
    rw [Canon.LinkDiagram.isUpper_outSlot] at hμ
    rw [Canon.LinkDiagram.isUpper_inSlot] at hν
    have hi : V.comp (c, b) = V.comp y := (Prod.ext_iff.1 hz).1
    have ht : V.time (c, b) = Int.fract s := (Prod.ext_iff.1 hz).2
    have hshift : ∀ v, L.toPeriodOne.complexShadow (V.comp y) v =
        L.toPeriodOne.complexShadow (V.comp (c, b)) (V.time (c, b) + (v - s)) := fun v => by
      rw [hi, ht]
      refine L.toPeriodOne.complexShadow_eq_iff.2 ?_
      rw [← L.toPeriodOne.shadow_add_int (V.comp y) (Int.fract s + (v - s)) ⌊s⌋]
      congr 1
      linarith [Int.fract_add_floor s]
    filter_upwards [Ioo_mem_nhds (show s + ν < s by linarith) (show s < s + μ by linarith)]
      with v hv
    rw [mem_preimage, hshift]
    rcases le_total s v with h | h
    · have := R.mem_support (x := (c, C.outSlot c b)) (t := (v - s) / μ)
        ⟨div_nonneg (by linarith) hμs.le, by rw [div_le_one hμs]; linarith [hv.2]⟩
      rwa [hμ, mul_div_cancel₀ _ hμs.ne'] at this
    · have := R.mem_support (x := (c, C.inSlot c b)) (t := (v - s) / ν)
        ⟨div_nonneg_of_nonpos (by linarith) hνs.le, by
          rw [div_le_one_of_neg hνs]; linarith [hv.1]⟩
      rwa [hν, mul_div_cancel₀ _ hνs.ne] at this
  · obtain ⟨x, u, hu, hxu⟩ := mem_iUnion.1 hs
    have hsame : ∀ {j : Fin L.toPeriodOne.numComponents} {v : ℝ},
        L.toPeriodOne.shadow j v = L.toPeriodOne.shadow (V.comp y) s →
        j = V.comp y ∧ ∃ k : ℤ, s = v + k := fun {j v} h => by
      by_contra hne
      exact hd (L.toPeriodOne.isDoublePoint_of_eq (q := (j, v)) h hne)
    have hend : ∀ z, L.toPeriodOne.complexShadow (V.comp z) (V.time z) ≠
        L.toPeriodOne.complexShadow (V.comp y) s :=
      fun z h => by
        obtain ⟨hj, k, hk⟩ := hsame (L.toPeriodOne.complexShadow_eq_iff.1 h)
        exact hd (hk ▸ hj ▸ V.isDoublePoint_time z k)
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
      · obtain ⟨μ, -, hμ⟩ := hR x
        exact hend _ (by rw [← hxu, hμ, ← h, mul_zero, add_zero])
      · obtain ⟨μ, -, hμ⟩ := hR (C.edge x)
        refine hend ((C.edge x).1, Canon.LinkDiagram.isUpper (C.edge x)) ?_
        rw [← hxu, h, show R.arc x 1 = R.arc (C.edge x) 0 by rw [R.arc_edge, sub_zero], hμ,
          mul_zero, add_zero]
    obtain ⟨μ, hμs, hμ⟩ := hR x
    rw [hμ] at hxu
    obtain ⟨hj, k, hk⟩ := hsame (L.toPeriodOne.complexShadow_eq_iff.1 hxu)
    have hμ0 : μ ≠ 0 := by
      intro h
      simp [h] at hμs
    have hc : Continuous fun v : ℝ => (v - s) / μ + u := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show 0 < (s - s) / μ + u by simpa using hu'.1)
        (show (s - s) / μ + u < 1 by simpa using hu'.2))] with v hv
    have := R.mem_support (x := x) (Ioo_subset_Icc_self hv)
    rw [hμ] at this
    rw [mem_preimage]
    refine (congrArg (· ∈ R.support) ?_).mp this
    rw [hj]
    refine L.toPeriodOne.complexShadow_eq_iff.2 ?_
    rw [← L.toPeriodOne.shadow_add_int _ _ k]
    congr 1
    field_simp
    linarith

namespace Drawing

variable {F : Set (EuclideanSpace ℝ (Fin 3))} (d : Drawing L F V) (c : Fin C.numCrossings)

/-- Over a box the shadow is the two axes. -/
theorem box_mem_shadow_iff {u : ℝ × ℝ} (hu : u ∈ square) :
    d.box c u ∈ groundPoint '' L.carrier ↔ u.1 = 0 ∨ u.2 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_shadow_iff.1 h
    rcases height_cases hu ht with ⟨h0, -⟩ | ⟨h0, -⟩
    exacts [Or.inr h0, Or.inl h0]
  · rintro (h0 | h0)
    · obtain ⟨i, t, e, -⟩ := exists_strand ((d.mem_carrier_iff c u hu _).2 (Or.inr ⟨h0, rfl⟩))
      exact mem_shadow_iff.2 ⟨i, t, e⟩
    · obtain ⟨i, t, e, -⟩ := exists_strand ((d.mem_carrier_iff c u hu _).2 (Or.inl ⟨h0, rfl⟩))
      exact mem_shadow_iff.2 ⟨i, t, e⟩

/-- The coordinates of a box are continuous on it. -/
theorem continuousOn_boxInv :
    ContinuousOn (Function.invFunOn (d.box c) square) (d.box c '' square) :=
  Canon.StateSurface.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
    (d.continuous_box c).continuousOn (d.injOn_box c)

/-- The coordinates of a point of a box. -/
theorem boxInv_box {u : ℝ × ℝ} (hu : u ∈ square) :
    Function.invFunOn (d.box c) square (d.box c u) = u :=
  (d.injOn_box c).leftInvOn_invFunOn hu

/-- Near the visit `b` the strand runs along its axis, from the negative half to the positive one
as the sign of the crossing says. -/
theorem exists_axisCoord (b : Bool) : ∃ g : ℝ → ℝ,
    Tendsto g (𝓝 (V.time (c, b))) (𝓝 0) ∧
    (∀ᶠ t in 𝓝 (V.time (c, b)), L.toPeriodOne.shadow (V.comp (c, b)) t =
      d.box c (if b then (g t, 0) else (0, g t))) ∧
    (∀ᶠ t in 𝓝[>] V.time (c, b), 0 < (if b then C.realSign c else 1) * g t) ∧
    ∀ᶠ t in 𝓝[<] V.time (c, b), (if b then C.realSign c else 1) * g t < 0 := by
  set τ := V.time (c, b)
  set σ : ℝ := if b then C.realSign c else 1
  have hσ : σ ≠ 0 := by
    cases b <;> cases hp : C.isPositive c <;> simp [σ, Canon.LinkDiagram.realSign, hp]
  let γ : ℝ → ℝ × ℝ := L.toPeriodOne.shadow (V.comp (c, b))
  let u : ℝ → ℝ × ℝ := fun t => Function.invFunOn (d.box c) square (γ t)
  let g : ℝ → ℝ := fun t => if b then (u t).1 else (u t).2
  have hγ : Continuous γ := (L.toPeriodOne.contDiff_shadow _).continuous
  have hh : Continuous fun t => L.toPeriodOne.curve (V.comp (c, b)) t 2 := by
    have := (L.toPeriodOne.smooth (V.comp (c, b))).continuous
    fun_prop
  have hγτ : γ τ = d.box c (0, 0) := by
    cases b
    exacts [(V.meets c).symm.trans (d.box_zero c).symm, (d.box_zero c).symm]
  have h00 : ((0, 0) : ℝ × ℝ) ∈ openSquare := by norm_num
  have hheight : if b then L.toPeriodOne.curve (V.comp (c, b)) τ 2 = d.hi c 0
      else L.toPeriodOne.curve (V.comp (c, b)) τ 2 = d.lo c 0 := by
    have ht := height_cases (d := d) (openSquare_subset h00) ((d.box_zero c).symm)
    have hf := height_cases (d := d) (c := c) (openSquare_subset h00)
      ((V.meets c).symm.trans (d.box_zero c).symm)
    have hlt := V.higher c
    have hpos := d.hi_pos c 0 (by norm_num)
    have hneg := d.lo_neg c 0 (by norm_num)
    rcases ht with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases hf with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      first
      | linarith
      | (cases b <;> simp only [τ, if_true, Bool.false_eq_true, if_false] <;> assumption)
  have hnbhd : d.box c '' openSquare ∈ 𝓝 (γ τ) :=
    (d.isOpen_image_box c).mem_nhds (hγτ ▸ mem_image_of_mem _ h00)
  have hu0 : u τ = (0, 0) := by
    show Function.invFunOn (d.box c) square (γ τ) = _
    rw [hγτ, boxInv_box d c (openSquare_subset h00)]
  have hucont : ContinuousAt u τ :=
    ((continuousOn_boxInv d c).mono (image_mono openSquare_subset)).continuousAt hnbhd |>.comp
      hγ.continuousAt
  have hsign : ∀ᶠ t in 𝓝 τ, if b then 0 < L.toPeriodOne.curve (V.comp (c, b)) t 2
      else L.toPeriodOne.curve (V.comp (c, b)) t 2 < 0 := by
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hheight ⊢
    · exact hh.continuousAt.eventually (eventually_lt_nhds
        (hheight.trans_lt (d.lo_neg c 0 (by norm_num))))
    · exact hh.continuousAt.eventually (eventually_gt_nhds
        ((d.hi_pos c 0 (by norm_num)).trans_eq hheight.symm))
  have hev : ∀ᶠ t in 𝓝 τ, u t ∈ openSquare ∧
      γ t = d.box c (if b then (g t, 0) else (0, g t)) ∧
      L.toPeriodOne.curve (V.comp (c, b)) t 2 = if b then d.hi c (g t) else d.lo c (g t) := by
    filter_upwards [hγ.continuousAt.eventually_mem hnbhd, hsign] with t ⟨w, hw, hwt⟩ hst
    have hut : u t = w := by
      show Function.invFunOn (d.box c) square (γ t) = w
      rw [← hwt, boxInv_box d c (openSquare_subset hw)]
    refine ⟨hut ▸ hw, ?_⟩
    have hlo : ∀ {r : ℝ}, r ∈ Ioo (-1 : ℝ) 1 → d.lo c r < 0 := fun hr => d.lo_neg c _ hr
    have hhi : ∀ {r : ℝ}, r ∈ Ioo (-1 : ℝ) 1 → 0 < d.hi c r := fun hr => d.hi_pos c _ hr
    rcases height_cases (openSquare_subset hw) hwt.symm with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;>
      cases b <;> simp only [g, hut, if_true, Bool.false_eq_true, if_false] at hst ⊢
    · linarith [hhi hw.1]
    · exact ⟨by rw [← hwt, ← Prod.mk.eta (p := w), h0], hz⟩
    · exact ⟨by rw [← hwt, ← Prod.mk.eta (p := w), h0], hz⟩
    · linarith [hlo hw.2]
  have hgcont : ContinuousAt g τ := by
    cases b
    exacts [continuous_snd.continuousAt.comp hucont, continuous_fst.continuousAt.comp hucont]
  have hg0 : g τ = 0 := by simp [g, hu0]
  have hafter : ∀ᶠ t in 𝓝[>] τ, 0 < σ * g t := by
    have hd := d.axis_direction c
    cases b
    · filter_upwards [hd.2, hev.filter_mono nhdsWithin_le_nhds] with t ht ht'
      simpa [σ, g] using ht (u t) (openSquare_subset ht'.1) (by
        obtain ⟨w, hw, hwt⟩ : γ t ∈ d.box c '' square := ⟨_, by
          have := openSquare_subset ht'.1
          exact ⟨by norm_num, this.2⟩, ht'.2.1.symm⟩
        show d.box c (Function.invFunOn (d.box c) square (γ t)) = γ t
        rw [← hwt, boxInv_box d c hw])
    · filter_upwards [hd.1, hev.filter_mono nhdsWithin_le_nhds] with t ht ht'
      simpa [σ, g] using ht (u t) (openSquare_subset ht'.1) (by
        obtain ⟨w, hw, hwt⟩ : γ t ∈ d.box c '' square := ⟨_, by
          have := openSquare_subset ht'.1
          exact ⟨this.1, by norm_num⟩, ht'.2.1.symm⟩
        show d.box c (Function.invFunOn (d.box c) square (γ t)) = γ t
        rw [← hwt, boxInv_box d c hw])
  refine ⟨g, hg0 ▸ hgcont, hev.mono fun t ht => ht.2.1, hafter, ?_⟩
  -- the strand takes no value twice near the crossing
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  set δ' := min δ (1 / 3)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hball : ∀ t, |t - τ| < δ' → u t ∈ openSquare ∧
      γ t = d.box c (if b then (g t, 0) else (0, g t)) ∧
      L.toPeriodOne.curve (V.comp (c, b)) t 2 = if b then d.hi c (g t) else d.lo c (g t) :=
    fun t ht =>
    hδev (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
  have hinj : ∀ t t', |t - τ| < δ' → |t' - τ| < δ' → g t = g t' → t = t' := by
    intro t t' ht ht' he
    obtain ⟨-, h1, h2⟩ := hball t ht
    obtain ⟨-, h1', h2'⟩ := hball t' ht'
    have hcurve : L.toPeriodOne.curve (V.comp (c, b)) t = L.toPeriodOne.curve (V.comp (c, b)) t' :=
      planeHeightHomeomorph.symm.injective (Prod.ext (show γ t = γ t' by rw [h1, h1', he])
        (show L.toPeriodOne.curve (V.comp (c, b)) t 2 = L.toPeriodOne.curve (V.comp (c, b)) t' 2
          by rw [h2, h2', he]))
    obtain ⟨-, k, hk⟩ := L.toPeriodOne.eq_imp _ _ _ _ hcurve
    have hb := abs_lt.1 ht
    have hb' := abs_lt.1 ht'
    have hm : δ' ≤ 1 / 3 := min_le_right _ _
    have h1 : ((k : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < k := by linarith
    have hk0 : k = 0 := by
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      omega
    simpa [hk0] using hk.symm
  have hcont : ∀ t, |t - τ| < δ' → ContinuousAt g t := fun t ht => by
    have hin : d.box c '' openSquare ∈ 𝓝 (γ t) := by
      obtain ⟨hu', -⟩ := hball t ht
      refine (d.isOpen_image_box c).mem_nhds ⟨u t, hu', ?_⟩
      obtain ⟨w, hw, hwt⟩ : γ t ∈ d.box c '' square := by
        refine ⟨_, ?_, (hball t ht).2.1.symm⟩
        cases b
        exacts [⟨by norm_num, (openSquare_subset hu').2⟩, ⟨(openSquare_subset hu').1, by norm_num⟩]
      show d.box c (Function.invFunOn (d.box c) square (γ t)) = γ t
      rw [← hwt, boxInv_box d c hw]
    have := ((continuousOn_boxInv d c).mono (image_mono openSquare_subset)).continuousAt hin |>.comp
      hγ.continuousAt
    cases b
    exacts [continuous_snd.continuousAt.comp this, continuous_fst.continuousAt.comp this]
  obtain ⟨t₁, ht₁, ht₁δ⟩ := (hafter.and (Ioo_mem_nhdsGT (show τ < τ + δ' by linarith))).exists
  filter_upwards [Ioo_mem_nhdsLT (show τ - δ' < τ by linarith)] with t ht
  have htd : |t - τ| < δ' := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht₁d : |t₁ - τ| < δ' := abs_lt.2 ⟨by linarith [ht₁δ.1], by linarith [ht₁δ.2]⟩
  have hne : g t ≠ 0 := fun h => ht.2.ne (hinj t τ htd (by simpa using hδ') (h.trans hg0.symm))
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hne) with h | h
  · exact h
  -- a value of the same sign on both sides would be taken twice
  exfalso
  set m := min (σ * g t) (σ * g t₁) / 2
  have hm : 0 < m := half_pos (lt_min h ht₁)
  have hgo : ContinuousOn (fun v => σ * g v) (Ioo (τ - δ') (τ + δ')) := fun v hv =>
    (continuousAt_const.mul (hcont v (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩))
      ).continuousWithinAt
  obtain ⟨a, ha, hga⟩ := intermediate_value_Ioo' ht.2.le
    (hgo.mono (Icc_subset_Ioo ht.1 (by linarith))) (show m ∈ Ioo (σ * g τ) (σ * g t) from
      ⟨by simpa [hg0] using hm, (half_lt_self (lt_min h ht₁)).trans_le (min_le_left _ _)⟩)
  obtain ⟨a', ha', hga'⟩ := intermediate_value_Ioo ht₁δ.1.le
    (hgo.mono (Icc_subset_Ioo (by linarith) ht₁δ.2)) (show m ∈ Ioo (σ * g τ) (σ * g t₁) from
      ⟨by simpa [hg0] using hm, (half_lt_self (lt_min h ht₁)).trans_le (min_le_right _ _)⟩)
  have := hinj a a' (abs_lt.2 ⟨by linarith [ha.1, ht.1], by linarith [ha.2]⟩)
    (abs_lt.2 ⟨by linarith [ha'.1], by linarith [ha'.2, ht₁δ.2]⟩)
    (mul_left_cancel₀ hσ (hga.trans hga'.symm))
  linarith [ha.2, ha'.1]

/-- The half axis of a slot. -/
def armSign : Fin 4 → ℝ × ℝ := ![(0, -1), (1, 0), (0, 1), (-1, 0)]

variable {R : C.toUnorientedDiagram.PlaneRealisation}

/-- The arc that leaves by a slot starts along the half axis of the slot. -/
theorem eventually_arc_eq (hR : IsStrandRealisation V R) (s : Fin 4) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ • armSign s ∈ openSquare ∧
      R.arc (c, s) h = equivRealProdCLM.symm (d.box c (ρ • armSign s)) := by
  obtain ⟨μ, hμs, hμ⟩ := hR (c, s)
  set b := Canon.LinkDiagram.isUpper (c, s)
  obtain ⟨g, hg0, hgs, hga, hgb⟩ := exists_axisCoord d c b
  set τ := V.time (c, b)
  have htend : Tendsto (fun h => τ + μ * h) (𝓝[>] (0 : ℝ)) (𝓝 τ) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 τ
      (by simp [τ])).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), |g (τ + μ * h)| < 1 := by
    filter_upwards [(hg0.comp htend).eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num))] with h hh
    exact abs_lt.2 hh
  have hsgn : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < (if C.isOutgoing (c, s) then (1 : ℝ) else -1) *
        ((if b then C.realSign c else 1) * g (τ + μ * h)) := by
    cases ho : C.isOutgoing (c, s) <;> rw [ho] at hμs <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hμs ⊢
    · filter_upwards [(tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (eventually_mem_nhdsWithin.mono fun h hh => show τ + μ * h < τ by
          nlinarith [show (0 : ℝ) < h from hh])).eventually hgb] with h hh
      linarith
    · filter_upwards [(tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (eventually_mem_nhdsWithin.mono fun h hh => show τ < τ + μ * h by
          nlinarith [show (0 : ℝ) < h from hh])).eventually hga] with h hh
      linarith
  filter_upwards [htend.eventually hgs, hsmall, hsgn] with h hh habs hs
  refine ⟨|g (τ + μ * h)|, ?_⟩
  have hcases : d.box c (if b then (g (τ + μ * h), 0) else (0, g (τ + μ * h))) =
      d.box c (|g (τ + μ * h)| • armSign s) := by
    congr 1
    revert hs
    fin_cases s <;> cases hp : C.isPositive c <;>
      simp [b, armSign, Canon.LinkDiagram.isUpper, Canon.LinkDiagram.isOutgoing,
        Canon.LinkDiagram.realSign, hp] <;>
      intro hs <;> first | exact (abs_of_pos hs).symm | exact (abs_of_neg hs).symm |
        (rw [abs_of_pos hs]) | (rw [abs_of_neg hs]; ring)
  refine ⟨abs_pos.2 fun h0 => by rw [h0] at hs; simp at hs, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 habs
    have := abs_nonneg (g (τ + μ * h))
    fin_cases s <;> simp [armSign] <;> constructor <;> linarith
  · rw [hμ]
    show equivRealProdCLM.symm (L.toPeriodOne.shadow (V.comp (c, b)) (τ + μ * h)) = _
    rw [hh, hcases]

/-- **The quadrants.**  An open quadrant of a box lies in the region on the left of the first of
its two slots. -/
theorem box_mem_leftRegion (hR : IsStrandRealisation V R)
    (hsupp : R.support = equivRealProdCLM.symm '' (groundPoint '' L.carrier)) (s : Fin 4)
    {u : ℝ × ℝ} (hu : u ∈ square) (h1 : 0 < (cornerCoord s).1 * u.1)
    (h2 : 0 < (cornerCoord s).2 * u.2) :
    equivRealProdCLM.symm (d.box c u) ∈ leftRegion R (c, s) := by
  set e := equivRealProdCLM.symm
  obtain ⟨η, hη, hcorner⟩ := exists_corner_leftRegion R c s
  set P : ℝ × ℝ → ℂ := fun w => R.arc (c, s) w.1 + R.arc (c, s + 1) w.2 - R.point c
  have hP : Continuous P := (((R.contDiff _).continuous.comp continuous_fst).add
    ((R.contDiff _).continuous.comp continuous_snd)).sub continuous_const
  have hP0 : e.symm (P (0, 0)) = d.box c (0, 0) := by
    have h := (eventually_arc_eq d c hR s).exists
    obtain ⟨μ, -, hμ⟩ := hR (c, s)
    show e.symm (R.arc (c, s) 0 + R.arc (c, s + 1) 0 - R.point c) = _
    rw [R.arc_zero, R.arc_zero, add_sub_cancel_right, show R.point c = R.arc (c, s) 0 from
      (R.arc_zero (c, s)).symm, hμ, mul_zero, add_zero]
    show e.symm (e _) = _
    rw [e.symm_apply_apply]
    cases Canon.LinkDiagram.isUpper (c, s)
    exacts [(V.meets c).symm.trans (d.box_zero c).symm, (d.box_zero c).symm]
  obtain ⟨ε, hε, hεbox⟩ := Metric.mem_nhds_iff.1
    ((e.symm.continuous.comp hP).continuousAt.preimage_mem_nhds (show d.box c '' openSquare ∈
      𝓝 ((e.symm ∘ P) (0, 0)) from (d.isOpen_image_box c).mem_nhds (by
        show e.symm (P (0, 0)) ∈ _
        rw [hP0]
        exact mem_image_of_mem _ (by norm_num))))
  set η' := min η (min (ε / 2) 1)
  have hη' : 0 < η' := lt_min hη (lt_min (half_pos hε) one_pos)
  set I : Set (ℝ × ℝ) := Ioo 0 η' ×ˢ Ioo 0 η'
  have hbox : ∀ w ∈ I, ∃ v ∈ openSquare, e (d.box c v) = P w := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := hεbox (a := w) (by
      have hle : η' ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, sub_zero,
        sub_zero, abs_of_pos hw.1.1, abs_of_pos hw.2.1]
      exact ⟨by linarith [hw.1.2], by linarith [hw.2.2]⟩)
    exact ⟨v, hv, by rw [hvw]; exact e.apply_symm_apply _⟩
  have hreg : ∀ w ∈ I, P w ∈ leftRegion R (c, s) := fun w hw =>
    (hcorner w.1 ⟨hw.1.1, hw.1.2.trans_le (min_le_left _ _)⟩ w.2
      ⟨hw.2.1, hw.2.2.trans_le (min_le_left _ _)⟩).1
  -- the coordinates of the corner
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w => Function.invFunOn (d.box c) square (e.symm (P w))
  have hΦ : ∀ w ∈ I, Φ w ∈ openSquare ∧ e (d.box c (Φ w)) = P w := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := hbox w hw
    have : Φ w = v := by
      show Function.invFunOn (d.box c) square (e.symm (P w)) = v
      rw [← hvw, e.symm_apply_apply, boxInv_box d c (openSquare_subset hv)]
    exact this ▸ ⟨hv, hvw⟩
  have hΦc : ContinuousOn Φ I := (continuousOn_boxInv d c).comp
    (e.symm.continuous.comp hP).continuousOn fun w hw => by
      obtain ⟨v, hv, hvw⟩ := hbox w hw
      exact ⟨v, openSquare_subset hv, by
        show d.box c v = e.symm (P w)
        rw [← hvw, e.symm_apply_apply]⟩
  have hΦne : ∀ w ∈ I, (Φ w).1 ≠ 0 ∧ (Φ w).2 ≠ 0 := fun w hw => by
    obtain ⟨hv, hvw⟩ := hΦ w hw
    rw [← not_or, ← box_mem_shadow_iff d c (openSquare_subset hv)]
    intro hsh
    exact leftRegion_subset R _ (hreg w hw) (hsupp ▸ hvw ▸ mem_image_of_mem _ hsh)
  have hI : IsPreconnected I := ((convex_Ioo 0 η').prod (convex_Ioo 0 η')).isPreconnected
  have hconst : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ w ∈ I, f (Φ w) ≠ 0) → ∀ w ∈ I,
      0 < f (Φ w) → ∀ w' ∈ I, 0 < f (Φ w') := fun f hf hne w hw hpos w' hw' => by
    by_contra! hle
    obtain ⟨z, hz, hz0⟩ := (hI.image _ (hf.comp_continuousOn hΦc)).ordConnected.out
      (mem_image_of_mem _ hw') (mem_image_of_mem _ hw) (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, hpos.le⟩)
    exact hne z hz hz0
  -- the limit along each arm
  have harm : ∀ (s' : Fin 4) (sw : ℝ → ℝ → ℝ × ℝ), (∀ h, Continuous (sw h)) →
      (∀ h ∈ Ioo 0 η', ∀ k ∈ Ioo 0 η', sw h k ∈ I) → (∀ h, P (sw h 0) = R.arc (c, s') h) →
      ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ ρ : ℝ, 0 < ρ → 0 < f (ρ • armSign s')) →
        ∃ w ∈ I, 0 < f (Φ w) := by
    intro s' sw hsw hmem hlim f hf hpos
    obtain ⟨h, ⟨ρ, hρ, hρsq, hρe⟩, hh⟩ :=
      ((eventually_arc_eq d c hR s').and (Ioo_mem_nhdsGT hη')).exists
    have hv : e.symm (P (sw h 0)) = d.box c (ρ • armSign s') := by
      rw [hlim, hρe, e.symm_apply_apply]
    have hat : ContinuousAt (fun k => Φ (sw h k)) 0 :=
      (((continuousOn_boxInv d c).mono (image_mono openSquare_subset)).continuousAt
        ((d.isOpen_image_box c).mem_nhds (hv ▸ mem_image_of_mem _ hρsq))).comp
          ((e.symm.continuous.comp (hP.comp (hsw h))).continuousAt)
    have hpos0 : 0 < f (Φ (sw h 0)) := by
      show 0 < f (Function.invFunOn (d.box c) square (e.symm (P (sw h 0))))
      rw [hv, boxInv_box d c (openSquare_subset hρsq)]
      exact hpos ρ hρ
    obtain ⟨k, hk, hkI⟩ := ((((hf.continuousAt.comp hat).eventually
      (eventually_gt_nhds hpos0)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT hη')).exists
    exact ⟨sw h k, hmem h hh k hkI, hk⟩
  have hx := harm s (fun h k => (h, k)) (fun h => by fun_prop) (fun h hh k hk => ⟨hh, hk⟩)
    (fun h => by
      show R.arc (c, s) h + R.arc (c, s + 1) 0 - R.point c = _
      rw [R.arc_zero]; ring)
  have hy := harm (s + 1) (fun h k => (k, h)) (fun h => by fun_prop) (fun h hh k hk => ⟨hk, hh⟩)
    (fun h => by
      show R.arc (c, s) 0 + R.arc (c, s + 1) h - R.point c = _
      rw [R.arc_zero]; ring)
  obtain ⟨hf1, hf2⟩ : (∀ w ∈ I, 0 < (cornerCoord s).1 * (Φ w).1) ∧
      ∀ w ∈ I, 0 < (cornerCoord s).2 * (Φ w).2 := by
    have hne1 : ∀ w ∈ I, (cornerCoord s).1 * (Φ w).1 ≠ 0 := fun w hw =>
      mul_ne_zero (fun h => by simp [h] at h1) (hΦne w hw).1
    have hne2 : ∀ w ∈ I, (cornerCoord s).2 * (Φ w).2 ≠ 0 := fun w hw =>
      mul_ne_zero (fun h => by simp [h] at h2) (hΦne w hw).2
    have hc1 : Continuous fun v : ℝ × ℝ => (cornerCoord s).1 * v.1 := by fun_prop
    have hc2 : Continuous fun v : ℝ × ℝ => (cornerCoord s).2 * v.2 := by fun_prop
    constructor
    · obtain ⟨w, hw, hw'⟩ : ∃ w ∈ I, 0 < (cornerCoord s).1 * (Φ w).1 := by
        by_cases hs : s = 0 ∨ s = 2
        · refine hy _ hc1 fun ρ hρ => ?_
          rcases hs with rfl | rfl <;> simp [cornerCoord, armSign] <;> linarith
        · refine hx _ hc1 fun ρ hρ => ?_
          fin_cases s <;> simp at hs <;> simp [cornerCoord, armSign] <;> linarith
      exact hconst _ hc1 hne1 w hw hw'
    · obtain ⟨w, hw, hw'⟩ : ∃ w ∈ I, 0 < (cornerCoord s).2 * (Φ w).2 := by
        by_cases hs : s = 0 ∨ s = 2
        · refine hx _ hc2 fun ρ hρ => ?_
          rcases hs with rfl | rfl <;> simp [cornerCoord, armSign] <;> linarith
        · refine hy _ hc2 fun ρ hρ => ?_
          fin_cases s <;> simp at hs <;> simp [cornerCoord, armSign] <;> linarith
      exact hconst _ hc2 hne2 w hw hw'
  set Q : Set (ℝ × ℝ) :=
    square ∩ ({v | 0 < (cornerCoord s).1 * v.1} ∩ {v | 0 < (cornerCoord s).2 * v.2})
  have hQ : Convex ℝ Q := by
    refine ((convex_Icc _ _).prod (convex_Icc _ _)).inter (Convex.inter ?_ ?_)
    · exact convex_halfSpace_gt (((cornerCoord s).1 • LinearMap.fst ℝ ℝ ℝ).isLinear) 0
    · exact convex_halfSpace_gt (((cornerCoord s).2 • LinearMap.snd ℝ ℝ ℝ).isLinear) 0
  have hQsub : (fun v => e (d.box c v)) '' Q ⊆ R.supportᶜ := by
    rintro _ ⟨v, ⟨hv, hv1, hv2⟩, rfl⟩ hmem
    rw [hsupp, e.injective.mem_set_image, box_mem_shadow_iff d c hv] at hmem
    rcases hmem with h | h
    · simp [h] at hv1
    · simp [h] at hv2
  have hw₀ : ((η' / 2, η' / 2) : ℝ × ℝ) ∈ I :=
    ⟨⟨half_pos hη', half_lt_self hη'⟩, half_pos hη', half_lt_self hη'⟩
  exact subset_leftRegion R (hQ.isPreconnected.image _
    (e.continuous.comp (d.continuous_box c)).continuousOn) hQsub
    ⟨Φ (η' / 2, η' / 2), ⟨openSquare_subset (hΦ _ hw₀).1, hf1 _ hw₀, hf2 _ hw₀⟩, (hΦ _ hw₀).2⟩
    (hreg _ hw₀) ⟨u, ⟨hu, h1, h2⟩, rfl⟩

end Drawing

end SkeinStructure.StateSurface
