import Canon.Knot.StateSurface.Proofs.Injective.Pocket
import Canon.Knot.StateSurface.Proofs.Injective.Value
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop

/-!
# Values of paths in a disc and along a band

A path in a piece of the surface from the centre of a disc to an end of a band has as value the
label at the corner there times one frame of the disc, and across a band the value is the quotient
of the labels of the two sides of the upper arc.

## Main results

* `SkeinStructure.StateSurface.Drawing.IsPathValue.exists_frame`
* `SkeinStructure.StateSurface.Drawing.IsPathValue.exists_crossBand`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint)
open Canon.LinkDiagram.Visits (quarterSlot)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V}

/-- A slot at an end of a band. -/
def endSlot (c : Fin C.numCrossings) (σ : Bool) : Fin C.numCrossings × Fin 4 :=
  (c, if σ then 1 else 3)

/-- The surface without the link as a subspace of space less the link. -/
def surfaceInclusion : C(↥(F \ L.carrier), ↥L.toPeriodOne.complement) :=
  ⟨fun p => ⟨p.1, fun h => p.2.2 ((Knot.Link.image_toPeriodOne L).subset h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The inside of a band coordinate square maps over the open box, off the axes unless on the
crossing line. -/
theorem bandBase_mem_openSquare {s u : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    bandBase s u ∈ openSquare := by
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨u0, u1⟩ := hu
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bandBase] <;> nlinarith

/-- An inner point of a band lies above the box, with its coordinates in the square. -/
theorem bandPoint_mem_aboveBox (d : Drawing L F V) (c : Fin C.numCrossings) {s u : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    d.bandPoint c (s, u) ∈ d.aboveBox c ∧ d.coord c (d.bandPoint c (s, u)) = bandBase s u :=
  ⟨⟨_, bandBase_mem_openSquare hs hu, (groundPoint_bandPoint (d := d) (c := c) (s, u)).symm⟩,
    coord_eq (openSquare_subset (bandBase_mem_openSquare hs hu))
      (groundPoint_bandPoint (d := d) (c := c) (s, u))⟩

/-- A band is off the link except along its two edges. -/
theorem bandPoint_mem_surface (d : Drawing L F V) (c : Fin C.numCrossings) {s u : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    d.bandPoint c (s, u) ∈ F \ L.carrier := by
  refine ⟨d.surface_eq.symm.subset (Or.inr (mem_iUnion.2
    ⟨c, (s, u), ⟨hs, Ioo_subset_Icc_self hu⟩, rfl⟩)), fun h => ?_⟩
  rw [bandPoint, d.mem_carrier_iff c _
    (openSquare_subset (bandBase_mem_openSquare hs hu))] at h
  have h0 : s = 0 := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [bandBase] at h
    · simpa [hu.1.ne'] using h
    · simpa [sub_eq_zero, hu.2.ne'] using h
  have hlt := (d.lo_neg c 0 (by norm_num)).trans (d.hi_pos c 0 (by norm_num))
  subst h0
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [bandBase, mul_zero, neg_zero] at h <;>
    nlinarith [hu.1, hu.2]

/-- Off the crossing line a band is seen from above. -/
theorem bandPoint_mem_upper (d : Drawing L F V) (c : Fin C.numCrossings) {s u : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs0 : s ≠ 0) (hu : u ∈ Ioo (0 : ℝ) 1) :
    d.bandPoint c (s, u) ∈ upper (L := L) := by
  obtain ⟨hab, hco⟩ := d.bandPoint_mem_aboveBox c hs hu
  rw [mem_upper_iff hab, hco]
  constructor <;> intro h <;> simp [bandBase, hu.1.ne', hs0, sub_eq_zero, hu.2.ne'] at h

/-- The inside of a disc is on the surface off the link. -/
theorem disc_mem_surface (d : Drawing L F V) (j : Fin d.numDiscs)
    {z : Metric.closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) : d.disc j z ∈ F \ L.carrier :=
  ⟨d.surface_eq.symm.subset (Or.inl (mem_iUnion.2 ⟨j, mem_range_self z⟩)),
    disc_not_mem_carrier hz⟩

/-- A segment in band coordinates gives a path on the surface. -/
theorem exists_bandPath (d : Drawing L F V) (c : Fin C.numCrossings) {a b u v : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ p : Path (⟨_, d.bandPoint_mem_surface c ha hu⟩ : ↥(F \ L.carrier))
        ⟨_, d.bandPoint_mem_surface c hb hv⟩,
      ∀ t, ∃ s ∈ uIcc a b, ∃ w ∈ uIcc u v, (p t).1 = d.bandPoint c (s, w) := by
  have hseg : ∀ t, (Path.segment (a, u) (b, v) t : ℝ × ℝ) ∈ uIcc a b ×ˢ uIcc u v := fun t => by
    refine ((convex_uIcc (𝕜 := ℝ) a b).prod (convex_uIcc u v)).segment_subset (x := (a, u))
      (y := (b, v))
      ⟨left_mem_uIcc, left_mem_uIcc⟩ ⟨right_mem_uIcc, right_mem_uIcc⟩ ?_
    rw [← Path.range_segment]
    exact mem_range_self t
  have hmem : ∀ t, d.bandPoint c (Path.segment (a, u) (b, v) t) ∈ F \ L.carrier := fun t =>
    d.bandPoint_mem_surface c (uIcc_subset_Icc ha hb (hseg t).1)
      ((ordConnected_Ioo.uIcc_subset hu hv) (hseg t).2)
  exact ⟨⟨⟨fun t => ⟨_, hmem t⟩,
    ((d.continuous_bandPoint c).comp (Path.segment (a, u) (b, v)).continuous).subtype_mk _⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩,
    fun t => ⟨_, (hseg t).1, _, (hseg t).2, rfl⟩⟩

variable {G : Type} [Group G] {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}

/-- The value of a path of the surface. -/
theorem IsPathValue.map_trans (h : d.IsPathValue R φ Φ) {a b c : ↥(F \ L.carrier)}
    (p : Path a b) (q : Path b c) :
    Φ (cls ((p.trans q).map surfaceInclusion.continuous)) =
      Φ (cls (q.map surfaceInclusion.continuous)) *
        Φ (cls (p.map surfaceInclusion.continuous)) := by
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, h.mul]

/-- The reversed path has the inverse value. -/
theorem IsPathValue.map_symm (h : d.IsPathValue R φ Φ) {a b : ↥(F \ L.carrier)} (p : Path a b) :
    Φ (cls (p.symm.map surfaceInclusion.continuous)) =
      (Φ (cls (p.map surfaceInclusion.continuous)))⁻¹ := by
  rw [← h.symm, ← Path.Homotopic.Quotient.mk_symm, Path.map_symm]

/-- Along a band on one side of the crossing the value is `1`. -/
theorem IsPathValue.eq_one_of_band (h : d.IsPathValue R φ Φ) {c : Fin C.numCrossings}
    {a b u v : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hab : 0 < a * b)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    {x y : ↥(F \ L.carrier)} (p : Path x y)
    (hp : ∀ t, ∃ s ∈ uIcc a b, ∃ w ∈ uIcc u v, (p t).1 = d.bandPoint c (s, w)) :
    Φ (cls (p.map surfaceInclusion.continuous)) = 1 := by
  refine h.upper_eq _ (range_subset_iff.2 fun t => ?_)
  obtain ⟨s, hs, w, hw, e⟩ := hp t
  have hs0 : s ≠ 0 := fun h0 => by
    subst h0
    rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  show (p t).1 ∈ upper (L := L)
  rw [e]
  exact d.bandPoint_mem_upper c (uIcc_subset_Icc ha hb hs) hs0
    (ordConnected_Ioo.uIcc_subset hu hv hw)

variable {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- A frame of each disc: paths in a simply connected piece from the centre to the end of a band
have as value the label at the corner times the frame. -/
theorem IsPathValue.exists_frame (h : d.IsPathValue R φ Φ) (hφ : V.IsFaceLabel R φ)
    (he : d.IsEndDisc e) {piece : Fin d.numDiscs → Set ↥(F \ L.carrier)}
    (hsc : ∀ j, IsSimplyConnected (piece j)) {centre : Fin d.numDiscs → ↥(F \ L.carrier)}
    (hcentre : ∀ j, (centre j).1 = d.disc j ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    (hdisc : ∀ (j) (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ < 1),
      (⟨_, d.disc_mem_surface j hz⟩ : ↥(F \ L.carrier)) ∈ piece j)
    (hend : ∀ c σ (y : ↥(F \ L.carrier)), y.1 = d.bandPoint c (endCoord σ, 1 / 2) →
      y ∈ piece (e c σ)) :
    ∃ k : Fin d.numDiscs → G, ∀ c σ (y : ↥(F \ L.carrier)),
      y.1 = d.bandPoint c (endCoord σ, 1 / 2) → ∀ p : Path (centre (e c σ)) y,
        range p ⊆ piece (e c σ) →
          Φ (cls (p.map surfaceInclusion.continuous)) = R (endSlot c σ) * k (e c σ) := by
  classical
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- a point of the disc just inside the middle of each end
  have hq : ∀ c σ, ∃ (q : ↥(F \ L.carrier)) (r : Path (centre (e c σ)) q)
      (s : ∀ y : ↥(F \ L.carrier), y.1 = d.bandPoint c (endCoord σ, 1 / 2) → Path q y),
      q.1 ∈ upper (L := L) ∧ d.belowLabel R φ q.1 = R (endSlot c σ) ∧
      (∀ t, (r t).1 ∈ d.below) ∧ range r ⊆ piece (e c σ) ∧
      ∀ y hy, range (s y hy) ⊆ piece (e c σ) ∧ ∀ t, (s y hy t).1 ∈ upper (L := L) := by
    intro c σ
    obtain ⟨hσ, hσ0⟩ := endCoord_mem σ
    obtain ⟨z, hz⟩ := he c σ (1 / 2) (by norm_num)
    obtain ⟨hab, hco⟩ := d.bandPoint_mem_aboveBox c hσ hhalf
    have hnear : ∀ᶠ w : Metric.closedBall (0 : ℂ) 1 in 𝓝 z, ‖(w : ℂ)‖ < 1 →
        d.disc (e c σ) w ∈ upper (L := L) ∧
          d.belowLabel R φ (d.disc (e c σ) w) = R (endSlot c σ) := by
      have hc : Tendsto (d.disc (e c σ)) (𝓝 z) (𝓝 (d.bandPoint c (endCoord σ, 1 / 2))) :=
        hz ▸ (d.isEmbedding_disc _).continuous.tendsto z
      filter_upwards [d.eventually_not_isBeside_rim he c σ hhalf hz,
        hc.eventually (eventually_sign (continuousAt_coord_fst hab)
          (by rw [hco]; norm_num [bandBase, hσ0])),
        hc.eventually (eventually_sign (continuousAt_coord_snd hab)
          (by rw [hco]; norm_num [bandBase, hσ0]))] with w h1 h2 h3 hw
      obtain ⟨ha, hb⟩ := h1 hw
      refine ⟨(mem_upper_iff ha).2 ⟨fun h0 => absurd h0 h3.1, fun h0 => absurd h0 h2.1⟩, ?_⟩
      rw [belowLabel_of_not hb, ← (coord_spec ha).2,
        d.quarter R φ hφ c _ (coord_spec ha).1 h2.1 h3.1, h2.2, h3.2, hco]
      cases σ <;> norm_num [bandBase, endCoord, endSlot, quarterSlot]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have hnorm : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → ‖(a : ℂ) * z‖ ≤ a := fun a ha => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_right ha.1 (mem_closedBall_zero_iff.1 z.2)
    let g : ℝ → Metric.closedBall (0 : ℂ) 1 := fun a =>
      ⟨((projIcc 0 1 zero_le_one a : ℝ) : ℂ) * z, mem_closedBall_zero_iff.2
        ((hnorm _ (projIcc 0 1 zero_le_one a).2).trans (projIcc 0 1 zero_le_one a).2.2)⟩
    have hgv : ∀ a ∈ Icc (0 : ℝ) 1, (g a : ℂ) = (a : ℂ) * z := fun a ha => by
      simp [g, projIcc_of_mem _ ha]
    have hg1 : g 1 = z := Subtype.ext (by rw [hgv 1 (by norm_num)]; simp)
    have hlt : ∀ a ∈ Ico (0 : ℝ) 1, ‖(g a : ℂ)‖ < 1 := fun a ha =>
      (hgv a (Ico_subset_Icc_self ha) ▸ hnorm a (Ico_subset_Icc_self ha)).trans_lt ha.2
    have hmem : ∀ a ∈ Icc (0 : ℝ) 1, d.disc (e c σ) (g a) ∈ F \ L.carrier := fun a ha => by
      rcases ha.2.eq_or_lt with rfl | h1
      · rw [hg1, hz]
        exact d.bandPoint_mem_surface c hσ hhalf
      · exact d.disc_mem_surface _ (hlt a ⟨ha.1, h1⟩)
    have hgc : Continuous fun a => d.disc (e c σ) (g a) :=
      (d.isEmbedding_disc _).continuous.comp (by fun_prop)
    set t₀ : ℝ := max (1 / 2) (1 - δ / 2)
    have ht₀ : t₀ ∈ Ico (0 : ℝ) 1 := by
      refine ⟨le_max_of_le_left (by norm_num), max_lt (by norm_num) (by linarith)⟩
    have hupper : ∀ a ∈ Icc t₀ 1, d.disc (e c σ) (g a) ∈ upper (L := L) := fun a ha => by
      rcases ha.2.eq_or_lt with rfl | h1
      · rw [hg1, hz]
        exact d.bandPoint_mem_upper c hσ hσ0 hhalf
      · refine (hball ?_ (hlt a ⟨ht₀.1.trans ha.1, h1⟩)).1
        rw [Subtype.dist_eq, hgv a ⟨ht₀.1.trans ha.1, h1.le⟩, dist_eq_norm,
          show (a : ℂ) * z - z = ((a - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : a - 1 < 0)]
        have := mem_closedBall_zero_iff.1 z.2
        nlinarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), norm_nonneg (z : ℂ), ha.1]
    have hlabel : d.belowLabel R φ (d.disc (e c σ) (g t₀)) = R (endSlot c σ) := by
      refine (hball ?_ (hlt t₀ ht₀)).2
      rw [Subtype.dist_eq, hgv t₀ (Ico_subset_Icc_self ht₀), dist_eq_norm,
        show (t₀ : ℂ) * z - z = ((t₀ - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [ht₀.2] : t₀ - 1 < 0)]
      have := mem_closedBall_zero_iff.1 z.2
      nlinarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), norm_nonneg (z : ℂ)]
    have hI : ∀ t : unitInterval, t₀ * t ∈ Icc (0 : ℝ) 1 ∧
        t₀ + (1 - t₀) * t ∈ Icc t₀ 1 := fun t => by
      obtain ⟨t0, t1⟩ := t.2
      refine ⟨⟨mul_nonneg ht₀.1 t0, mul_le_one₀ ht₀.2.le t0 t1⟩, ?_, ?_⟩ <;> nlinarith [ht₀.2]
    let q : ↥(F \ L.carrier) := ⟨_, hmem t₀ (Ico_subset_Icc_self ht₀)⟩
    let r : Path (centre (e c σ)) q :=
      { toFun := fun t => ⟨_, hmem (t₀ * t) (hI t).1⟩
        continuous_toFun := (hgc.comp (by fun_prop)).subtype_mk _
        source' := Subtype.ext (by
          simp only [hcentre, Icc.coe_zero, mul_zero]
          exact congrArg _ (Subtype.ext (by simp [hgv 0 (by norm_num)])))
        target' := by simp [q] }
    refine ⟨q, r, fun y hy =>
      { toFun := fun t => ⟨_, hmem (t₀ + (1 - t₀) * t) ⟨ht₀.1.trans (hI t).2.1, (hI t).2.2⟩⟩
        continuous_toFun := (hgc.comp (by fun_prop)).subtype_mk _
        source' := by simp [q]
        target' := Subtype.ext (by simp [hy, hg1, hz]) },
      hupper _ ⟨le_rfl, ht₀.2.le⟩, hlabel, fun t => ?_, range_subset_iff.2 fun t => ?_,
      fun y hy => ⟨range_subset_iff.2 fun t => ?_, fun t => hupper _ (hI t).2⟩⟩
    · exact disc_mem_below d _ (hlt _ ⟨(hI t).1.1,
        (mul_le_of_le_one_right ht₀.1 t.2.2).trans_lt ht₀.2⟩)
    · exact hdisc _ _ (hlt _ ⟨(hI t).1.1,
        (mul_le_of_le_one_right ht₀.1 t.2.2).trans_lt ht₀.2⟩)
    · rcases (hI t).2.2.eq_or_lt with h1 | h1
      · refine hend c σ _ ?_
        simp [h1, hg1, hz]
      · exact hdisc _ _ (hlt _ ⟨ht₀.1.trans (hI t).2.1, h1⟩)
  choose q r s hqu hql hrb hrp hs using hq
  let V₀ : Fin C.numCrossings × Bool → G := fun x =>
    (R (endSlot x.1 x.2))⁻¹ * Φ (cls ((r x.1 x.2).map surfaceInclusion.continuous))
  have hsame : ∀ x x' : Fin C.numCrossings × Bool, e x.1 x.2 = e x'.1 x'.2 → V₀ x = V₀ x' := by
    intro x x' hxx
    let r' : Path (centre (e x.1 x.2)) (q x'.1 x'.2) :=
      (r x'.1 x'.2).cast (congrArg centre hxx) rfl
    have hcast : Φ (cls (r'.map surfaceInclusion.continuous)) =
        Φ (cls ((r x'.1 x'.2).map surfaceInclusion.continuous)) := by
      have : ∀ {a a' b : ↥(F \ L.carrier)} (p : Path a b) (ha : a' = a),
          Φ (cls ((p.cast ha rfl).map surfaceInclusion.continuous)) =
            Φ (cls (p.map surfaceInclusion.continuous)) := by
        rintro a a' b p rfl
        rfl
      exact this _ _
    have key := h.below_eq ((((r x.1 x.2).symm.trans r')).map surfaceInclusion.continuous)
      (hqu x.1 x.2) (hqu x'.1 x'.2) fun t => by
        show ((((r x.1 x.2).symm.trans r')) t).1 ∈ d.below
        rw [Path.trans_apply]
        split_ifs
        exacts [hrb _ _ _, hrb _ _ _]
    rw [h.map_trans, h.map_symm, hcast] at key
    replace key := key.trans (congrArg₂ (fun a b => a * b⁻¹) (hql x'.1 x'.2) (hql x.1 x.2))
    simp only [V₀]
    rw [mul_inv_eq_iff_eq_mul.1 key]
    group
  let k : Fin d.numDiscs → G := fun j =>
    if hj : ∃ x : Fin C.numCrossings × Bool, e x.1 x.2 = j then V₀ hj.choose else 1
  refine ⟨k, fun c σ y hy p hp => ?_⟩
  have hj : ∃ x : Fin C.numCrossings × Bool, e x.1 x.2 = e c σ := ⟨(c, σ), rfl⟩
  obtain ⟨hsp, hsu⟩ := hs c σ y hy
  rw [show Φ (cls (p.map surfaceInclusion.continuous)) =
      Φ (cls (((r c σ).trans (s c σ y hy)).map surfaceInclusion.continuous)) from
    congrArg _ (Path.Homotopic.Quotient.eq.2 (((hsc _).path_homotopic hp (by
      rw [Path.trans_range]
      exact union_subset (hrp c σ) hsp)).map surfaceInclusion))]
  rw [h.map_trans, h.upper_eq _ (range_subset_iff.2 hsu), one_mul]
  simp only [k, dif_pos hj, hsame _ (c, σ) hj.choose_spec, V₀, mul_inv_cancel_left]

/-- Between two points of a band just either side of the crossing the value is the quotient of
the labels beside the upper arc. -/
theorem IsPathValue.exists_crossBand (h : d.IsPathValue R φ Φ) (c : Fin C.numCrossings) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (x y : ↥(F \ L.carrier)) (p : Path x y),
      x.1 = d.bandPoint c (δ, 1 / 2) → y.1 = d.bandPoint c (-δ, 1 / 2) →
      (∀ t, ∃ s ∈ Icc (-δ) δ, (p t).1 = d.bandPoint c (s, 1 / 2)) →
      Φ (cls (p.map surfaceInclusion.continuous)) = R (c, 2) * (R (c, 1))⁻¹ := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hab, hco⟩ := d.bandPoint_mem_aboveBox c (s := 0) (by norm_num) hhalf
  have h0 : d.bandPoint c (0, 1 / 2) ∈ d.between c := by
    refine ⟨hab, ?_⟩
    rw [hco, bandPoint_height]
    simp only [bandBase, mul_zero, neg_zero]
    constructor <;> linarith [d.hi_pos c 0 (by norm_num), d.lo_neg c 0 (by norm_num)]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((d.continuous_bandPoint c).comp (Continuous.prodMk_left (1 / 2 : ℝ))).continuousAt
      (isOpen_between.mem_nhds h0))
  refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), by
    linarith [min_le_right (δ / 2) (1 / 2)]⟩, fun x y p hx hy hp => ?_⟩
  set ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε ∧ ε ≤ δ / 2 ∧ ε ≤ 1 / 2 :=
    ⟨lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hm : ∀ s ∈ Icc (-ε) ε, d.bandPoint c (s, 1 / 2) ∈ d.between c := fun s hs =>
    hball (show dist s 0 < δ by
      rw [Real.dist_0_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2])
  have hI : ε ∈ Icc (-1 : ℝ) 1 ∧ -ε ∈ Icc (-1 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine (h.between_eq c (p.map surfaceInclusion.continuous) ?_ ?_ fun t => ?_).trans ?_
  · show x.1 ∈ upper (L := L)
    exact hx ▸ d.bandPoint_mem_upper c hI.1 hε.1.ne' hhalf
  · show y.1 ∈ upper (L := L)
    exact hy ▸ d.bandPoint_mem_upper c hI.2 (by linarith) hhalf
  · obtain ⟨s, hs, e⟩ := hp t
    show (p t).1 ∈ d.between c
    exact e ▸ hm s hs
  · show d.bridgeLabel c R y.1 * (d.bridgeLabel c R x.1)⁻¹ = _
    rw [bridgeLabel, bridgeLabel, hx, hy, (d.bandPoint_mem_aboveBox c hI.1 hhalf).2,
      (d.bandPoint_mem_aboveBox c hI.2 hhalf).2]
    simp [bandBase, hε.1, hε.1.le]

end SkeinStructure.StateSurface.Drawing
