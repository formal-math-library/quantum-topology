import Canon.Bridge.Proofs.Knot.Movie.AgreeingPlaces
import Canon.Bridge.Proofs.Knot.Movie.DrawnCrossings
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Edges that agree keep their slots

Let two drawings agree off a closed region, have corresponding crossings at the same points off
it, and have their strands there running the same way. Then an edge that misses the region in one
has the points of the edge at the corresponding slot in the other.

## Main results

* `Canon.LinkDiagram.Drawing.AgreesOff.liesOn_relabelled`;
* `Canon.LinkDiagram.Drawing.AgreesOff.meetsOver_inl_iff`;
* `Canon.LinkDiagram.Drawing.AgreesOff.strand_curve_eq`.
-/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Canon.LinkDiagram

variable {D D' : LinkDiagram}

/-- The inverse of a relabelling. -/
theorem Relabelling.exists_inverse (R : D.Relabelling D') : ∃ R' : D'.Relabelling D,
    (∀ c, R.crossing (R'.crossing c) = c) ∧ ∀ p, R.point (R'.point p) = p := by
  refine ⟨⟨R.crossing.symm, R.circle.symm, fun c => ?_, fun x => ?_⟩,
    R.crossing.apply_symm_apply, fun p => ?_⟩
  · conv_rhs => rw [← R.crossing.apply_symm_apply c]
    exact (R.isPositive_eq _).symm
  · refine (R.crossing.injective.prodMap Function.injective_id) (Eq.trans ?_ (R.edge_eq _).symm)
    simp [Prod.map]
  · rcases p with ⟨c, j⟩ | k
    exacts [congrArg Sum.inl (Prod.ext (R.crossing.apply_symm_apply c) rfl),
      congrArg Sum.inr (R.circle.apply_symm_apply k)]

namespace Drawing

variable {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'} {Q : Set (ℝ × ℝ)}

/-- Near a point of a curve the sign of the product with the velocity is that of the parameter. -/
theorem exists_inner_sign (K : Link) (i : Fin K.numComponents) (s : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < ⟪deriv (K.curve i) s, v⟫) :
    ∃ η > 0, ∀ u, |u - s| < η → (0 < u - s → 0 < ⟪K.curve i u - K.curve i s, v⟫) ∧
      (u - s ≤ 0 → ⟪K.curve i u - K.curve i s, v⟫ ≤ 0) := by
  set f : ℝ → ℝ := fun u => ⟪K.curve i u - K.curve i s, v⟫
  have hf : ∀ u, HasDerivAt f ⟪deriv (K.curve i) u, v⟫ u := fun u => by
    simpa using (((K.smooth i).differentiable (by simp) u).hasDerivAt.sub_const
      (K.curve i s)).inner ℝ (hasDerivAt_const u v)
  have hc : Continuous fun u => ⟪deriv (K.curve i) u, v⟫ :=
    ((K.smooth i).continuous_deriv (by simp)).inner continuous_const
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (lt_mem_nhds hv))
  have hmono : StrictMonoOn f (Ioo (s - η) (s + η)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuous_iff_continuousAt.2 fun u => (hf u).continuousAt).continuousOn fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [(hf u).deriv]
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  refine ⟨η, hη, fun u hu => ?_⟩
  rw [abs_lt] at hu
  have hs : s ∈ Ioo (s - η) (s + η) := ⟨by linarith, by linarith⟩
  have h0 : f s = 0 := by simp [f]
  exact ⟨fun h => h0 ▸ hmono hs ⟨by linarith, by linarith⟩ (by linarith),
    fun h => h0 ▸ hmono.monotoneOn ⟨by linarith, by linarith⟩ hs (by linarith)⟩

/-- Crossings at one place off the region have their strands at the same points of space. -/
theorem AgreesOff.strand_curve_eq (h : V.AgreesOff V' Q) {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (hc : V'.crossingPoint c' = V.crossingPoint c)
    (hQc : V.crossingPoint c ∉ Q) (b : Bool) :
    L'.curve (V'.strand (c', b)).1 (V'.strand (c', b)).2 =
      L.curve (V.strand (c, b)).1 (V.strand (c, b)).2 := by
  have hP : ∀ b, L.shadow (V.strand (c, b)).1 (V.strand (c, b)).2 = V.crossingPoint c := fun b => by
    cases b
    · exact (V.meets c).symm
    · rfl
  have hmem : ∀ b, L.curve (V.strand (c, b)).1 (V.strand (c, b)).2 ∈ L'.image := fun b =>
    (h.same _ fun e => hQc (hP b ▸ e)).1 (mem_iUnion.2 ⟨_, _, rfl⟩)
  choose j u hu using fun b => mem_iUnion.1 (hmem b)
  have hs : ∀ b, L'.shadow (j b) (u b) = V'.crossingPoint c' := fun b => by
    rw [hc, ← hP b]
    simp only [Link.shadow, hu]
  obtain ⟨hT, hB⟩ := V'.sameParam_strand (a := (j true, u true)) (b := (j false, u false))
    (hs true) (hs false) (by rw [hu, hu]; exact V.higher c)
  rw [← hu b]
  cases b
  · exact (L'.curve_eq_of_sameParam hB).symm
  · exact (L'.curve_eq_of_sameParam hT).symm

/-- An edge that misses the region has the points of the edge at the corresponding slot. -/
theorem AgreesOff.liesOn_relabelled (h : V.AgreesOff V' Q) (hQ : IsClosed Q)
    (R : D.Relabelling D') (hcross : ∀ c, V.crossingPoint c ∉ Q)
    (hpt : ∀ c b, L'.curve (V'.strand (R.crossing c, b)).1 (V'.strand (R.crossing c, b)).2 =
      L.curve (V.strand (c, b)).1 (V.strand (c, b)).2)
    (hray : ∀ c b, SameRay ℝ (deriv (L.curve (V.strand (c, b)).1) (V.strand (c, b)).2)
      (deriv (L'.curve (V'.strand (R.crossing c, b)).1) (V'.strand (R.crossing c, b)).2))
    {y : Fin D.numCrossings × Fin 4} (hy : ¬ V.MeetsOver Q (.inl y)) :
    ¬ V'.MeetsOver Q (R.point (.inl y)) ∧ ∀ q, V.LiesOn (.inl y) q →
      ∃ q', V'.LiesOn (R.point (.inl y)) q' ∧ L'.curve q'.1 q'.2 = L.curve q.1 q.2 := by
  obtain ⟨c, b, hyo⟩ := exists_outSlot_samePlace (D := D) y
  obtain ⟨p', hp', htwin⟩ := h.exists_twin hQ hy
  suffices hsame : D'.SamePlace p' (R.point (.inl (c, D.outSlot c b))) by
    have hs : D'.SamePlace p' (R.point (.inl y)) := hsame.trans (hyo.map R).symm
    exact ⟨fun e => hp' (e.congr hs.symm), fun q hq =>
      let ⟨q', hq', e⟩ := htwin q hq
      ⟨q', V'.liesOn_samePlace hs hq', e⟩⟩
  obtain ⟨z', t, hE⟩ := V.exists_isEdge (c, b)
  obtain ⟨z'', t', hE'⟩ := V'.exists_isEdge (R.crossing c, b)
  set i := (V.strand (c, b)).1
  set s := (V.strand (c, b)).2
  set j := (V'.strand (R.crossing c, b)).1
  set r := (V'.strand (R.crossing c, b)).2
  set x := L.curve i s
  set v := deriv (L.curve i) s
  have hx : L'.curve j r = x := hpt c b
  have hv : v ≠ 0 := L.deriv_ne_zero i s
  obtain ⟨k, hk, hkv⟩ := (hray c b).exists_pos_left hv (L'.deriv_ne_zero j r)
  have hvv : 0 < ⟪v, v⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  obtain ⟨η, hη, hsign⟩ := exists_inner_sign L i s (v := v) hvv
  obtain ⟨η', hη', hsign'⟩ := exists_inner_sign L' j r (v := v)
    (by rw [← hkv, real_inner_smul_left]; positivity)
  set θ := min η (min (t - s) (1 / 2))
  have hθ : 0 < θ := lt_min hη (lt_min (sub_pos.2 hE.lt) (by norm_num))
  set C := (⋃ m ∈ {m | m ≠ i}, range (L.curve m)) ∪ L.curve i '' Icc (s + θ) (s + 1 - θ)
  have hC : IsClosed C := ((Set.toFinite _).isClosed_biUnion fun m _ => by
    rw [← (L.periodic m).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L.smooth m).continuous).isClosed).union
    (isCompact_Icc.image (L.smooth i).continuous).isClosed
  have hxC : x ∉ C := by
    rintro (hm | ⟨u, hu, he⟩)
    · obtain ⟨m, hm, u, he⟩ := mem_iUnion₂.1 hm
      exact hm (L.eq_imp _ _ _ _ he).1
    · obtain ⟨-, n, hn⟩ := L.eq_imp _ _ _ _ he
      rcases lt_trichotomy n 0 with h0 | rfl | h0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
        linarith [hu.2]
      · simp only [Int.cast_zero, add_zero] at hn
        linarith [hu.1]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        linarith [hu.1]
  have hxQ : (x 0, x 1) ∉ Q := by
    have hs : L.shadow i s = V.crossingPoint c := by
      cases b
      · exact (V.meets c).symm
      · rfl
    exact fun hm => hcross c (hs ▸ hm)
  have hev : ∀ᶠ u in 𝓝 r, L'.curve j u ∉ C ∧ (L'.curve j u 0, L'.curve j u 1) ∉ Q ∧
      |u - r| < η' ∧ u < t' := by
    have hc' := (L'.smooth j).continuous.continuousAt (x := r)
    refine (hc'.eventually (hx ▸ hC.isOpen_compl.mem_nhds hxC)).and
      ((hc'.eventually (p := fun z => (z 0, z 1) ∉ Q) ?_).and ?_)
    · rw [hx]
      exact ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1))
        ).continuousAt.eventually (hQ.isOpen_compl.mem_nhds hxQ)
    · exact ((continuous_abs.comp (continuous_sub_right r)).continuousAt.eventually_lt
      continuousAt_const (by simpa using hη')).and (eventually_lt_nhds hE'.lt)
  obtain ⟨u', ⟨hCu, hQu, huη, hut⟩, hru : r < u'⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi r))).exists
  obtain ⟨m, u, hu⟩ := mem_iUnion.1 ((h.same _ hQu).2 (mem_iUnion.2 ⟨j, u', rfl⟩))
  obtain rfl : m = i := by_contra fun hm => hCu (.inl (mem_iUnion₂.2 ⟨m, hm, u, hu⟩))
  -- the representative of the parameter next to `s`
  set w := u - ⌊u - s + θ⌋
  have hw : L.curve i w = L'.curve j u' := by
    rw [← hu, show w = u + ((-⌊u - s + θ⌋ : ℤ) : ℝ) by push_cast; simp only [w]; ring,
      L.curve_add_int]
  have hfl := Int.floor_le (u - s + θ)
  have hfl' := Int.lt_floor_add_one (u - s + θ)
  have hwθ : w < s + θ := by
    by_contra hge
    refine hCu (.inr ⟨w, ⟨not_lt.1 hge, ?_⟩, hw⟩)
    simp only [w]
    linarith
  have hwη : |w - s| < η := by
    have hθη : θ ≤ η := min_le_left _ _
    refine abs_lt.2 ⟨?_, by linarith⟩
    rcases (show s - θ ≤ w by simp only [w]; linarith).lt_or_eq with e | e
    · linarith
    refine absurd (show L'.curve j u' ∈ C from .inr ⟨w + 1, ⟨?_, by linarith⟩, ?_⟩) hCu
    · linarith [show θ ≤ 1 / 2 from (min_le_right _ _).trans (min_le_right _ _)]
    · rw [L.periodic i, hw]
  have hpos : s < w := by
    by_contra hle
    have h₁ := (hsign w hwη).2 (by linarith [not_lt.1 hle])
    have h₂ := (hsign' u' huη).1 (sub_pos.2 hru)
    rw [hw] at h₁
    rw [hx] at h₂
    linarith
  have hwt : w ∈ Ioo s t := ⟨hpos, hwθ.trans_le (by
    linarith [show θ ≤ t - s from (min_le_right _ _).trans (min_le_left _ _)])⟩
  obtain ⟨q', hq', he⟩ := htwin _ (V.liesOn_samePlace hyo.symm (hE.liesOn hwt))
  have hRo : R.point (.inl (c, D.outSlot c b)) =
      .inl (R.crossing c, D'.outSlot (R.crossing c) b) := by
    refine congrArg Sum.inl (Prod.ext rfl ?_)
    simp only [Prod.map, id, LinkDiagram.outSlot, R.isPositive_eq]
  rw [hRo]
  exact V'.samePlace_of_liesOn (liesOn_of_curve_eq hq' (he.trans hw))
    (hE'.liesOn ⟨hru, hut⟩)

/-- An edge meets the region exactly when the edge at the corresponding slot does. -/
theorem AgreesOff.meetsOver_inl_iff (h : V.AgreesOff V' Q) (hQ : IsClosed Q)
    (R : D.Relabelling D') (hcross : ∀ c, V.crossingPoint c ∉ Q)
    (hpt : ∀ c b, L'.curve (V'.strand (R.crossing c, b)).1 (V'.strand (R.crossing c, b)).2 =
      L.curve (V.strand (c, b)).1 (V.strand (c, b)).2)
    (hray : ∀ c b, SameRay ℝ (deriv (L.curve (V.strand (c, b)).1) (V.strand (c, b)).2)
      (deriv (L'.curve (V'.strand (R.crossing c, b)).1) (V'.strand (R.crossing c, b)).2))
    (y : Fin D.numCrossings × Fin 4) :
    V.MeetsOver Q (.inl y) ↔ V'.MeetsOver Q (R.point (.inl y)) := by
  refine ⟨fun hm => by_contra fun hn => ?_, fun hm => by_contra fun hn =>
    (h.liesOn_relabelled hQ R hcross hpt hray hn).1 hm⟩
  obtain ⟨R', hR', hRp⟩ := R.exists_inverse
  obtain ⟨y', hy'⟩ : ∃ y', R.point (.inl y) = .inl y' := ⟨_, rfl⟩
  rw [hy'] at hn
  refine (h.symm.liesOn_relabelled hQ R' (fun c hc => ?_) (fun c b => ?_) (fun c b => ?_) hn).1 ?_
  · obtain ⟨c₀, rfl⟩ := R.crossing.surjective c
    refine hcross c₀ ?_
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (hpt c₀ true)
    simp only [crossingPoint, Link.shadow] at hc ⊢
    exact this ▸ hc
  · have := hpt (R'.crossing c) b
    rw [hR' c] at this
    exact this.symm
  · have := hray (R'.crossing c) b
    rw [hR' c] at this
    exact this.symm
  · have hinj : Function.Injective R.point :=
      (R.crossing.injective.prodMap Function.injective_id).sumMap R.circle.injective
    rwa [← hinj ((hRp _).trans hy'.symm).symm]

end Drawing

end Canon.LinkDiagram

end
