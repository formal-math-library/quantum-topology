/-
Edges at the crossings over which a cobordism rests.
-/
import Canon.Bridge.Proofs.Knot.Movie.SlotTwins
import Canon.Bridge.Proofs.Knot.Movie.StillCrossing
import Canon.Bridge.Proofs.Skein.AlongCurves

/-!
# Edges at resting crossings

Where a cobordism between two frames that agree off a region rests over a crossing, the edges that
leave it and miss the region have the points of the edges that leave the crossing at its place after
the cobordism.

## Main results

* `Canon.LinkDiagram.Drawing.AgreesOff.exists_twin_on_outSlot`;
* `Knot.Frame.RestsOver.exists_twin_on_outSlot`.
-/

noncomputable section

open Diagram Filter Set
open scoped Topology RealInnerProductSpace

namespace Canon.LinkDiagram.Drawing

/-- The edge that leaves a crossing outside the region has the points of the edge that leaves the
crossing of the agreeing drawing through the same point, if it misses the region and the two
strands run to one side of a plane there. -/
theorem AgreesOff.exists_twin_on_outSlot {D D' : LinkDiagram} {K K' : Link} {V : D.Drawing K}
    {V' : D'.Drawing K'} {Q : Set (ℝ × ℝ)} (h : V.AgreesOff V' Q) (hQ : IsClosed Q)
    {k : Fin D.numCrossings} {k' : Fin D'.numCrossings} {top : Bool}
    (hpt : K'.curve (V'.strand (k', top)).1 (V'.strand (k', top)).2 =
      K.curve (V.strand (k, top)).1 (V.strand (k, top)).2)
    (hvel : ∃ v, 0 < ⟪deriv (K.curve (V.strand (k, top)).1) (V.strand (k, top)).2, v⟫ ∧
      0 < ⟪deriv (K'.curve (V'.strand (k', top)).1) (V'.strand (k', top)).2, v⟫)
    (hy : ¬ V.MeetsOver Q (.inl (k, D.outSlot k top))) {q : Fin K.numComponents × ℝ}
    (hq : V.LiesOn (.inl (k, D.outSlot k top)) q) :
    ∃ q', V'.LiesOn (.inl (k', D'.outSlot k' top)) q' ∧
      K'.curve q'.1 q'.2 = K.curve q.1 q.2 := by
  obtain ⟨v, hv, hv'⟩ := hvel
  obtain ⟨p, -, htwin⟩ := h.exists_twin hQ hy
  obtain ⟨z₁, t, hE⟩ := V.exists_isEdge (k, top)
  obtain ⟨z₂, t', hE'⟩ := V'.exists_isEdge (k', top)
  set i := (V.strand (k, top)).1
  set s := (V.strand (k, top)).2
  set j := (V'.strand (k', top)).1
  set r := (V'.strand (k', top)).2
  obtain ⟨η, hη, hsign⟩ := exists_inner_sign K i s hv
  obtain ⟨η', hη', hsign'⟩ := exists_inner_sign K' j r hv'
  have hnear := Skein.OtherBridge.eventually_parameter_near
    (fun m => (K'.smooth m).continuous) K'.periodic K'.eq_imp j r
    (lt_min hη' (sub_pos.2 hE'.lt))
  rw [hpt] at hnear
  obtain ⟨w, ⟨hwn, hwη, hwt⟩, hsw : s < w⟩ :=
    (((((K.smooth i).continuous.tendsto s).eventually hnear).and
      ((eventually_lt_nhds (lt_add_of_pos_right s hη)).and (eventually_lt_nhds hE.lt))
      ).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi s))).exists
  obtain ⟨⟨j', u⟩, hu, hue⟩ := htwin (i, w) (hE.liesOn ⟨hsw, hwt⟩)
  obtain ⟨rfl, m, hm⟩ := hwn j' u hue
  obtain ⟨hm₁, hm₂⟩ := lt_min_iff.1 hm
  have hcurve : K'.curve j (u - m) = K'.curve j u := by
    rw [sub_eq_add_neg, ← Int.cast_neg, K'.curve_add_int]
  have hpos : 0 < u - m - r := by
    by_contra hle
    have h₁ := (hsign' (u - m) hm₁).2 (not_lt.1 hle)
    have h₂ := (hsign w (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (sub_pos.2 hsw)
    rw [hcurve, hue, hpt] at h₁
    linarith
  have hsame := V'.samePlace_of_liesOn
    (liesOn_of_curve_eq (q := (j, u - m)) hu hcurve.symm)
    (hE'.liesOn (u := u - m) ⟨by linarith, by linarith [(abs_lt.1 hm₂).2]⟩)
  obtain ⟨q', hq', he⟩ := htwin q hq
  exact ⟨q', V'.liesOn_samePlace hsame hq', he⟩

end Canon.LinkDiagram.Drawing

namespace Knot.Frame

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {k : Fin X.1.numCrossings} {k' : Fin Y.1.numCrossings}
  {Q : Set (ℝ × ℝ)}

/-- The edge that leaves a crossing over which the cobordism rests has the points of the edge that
leaves the crossing at its place after the cobordism, if it misses the region off which the frames
agree. -/
theorem RestsOver.exists_twin_on_outSlot (h : RestsOver E (F.toDrawing.crossingPoint k))
    (hk : G.toDrawing.crossingPoint k' = F.toDrawing.crossingPoint k)
    (hag : F.toDrawing.AgreesOff G.toDrawing Q) (hQ : IsClosed Q)
    (hkQ : F.toDrawing.crossingPoint k ∉ Q) {top : Bool}
    (hy : ¬ F.toDrawing.MeetsOver Q (.inl (k, (X.1.toLinkDiagram X.2).outSlot k top)))
    {q : Fin F.n × ℝ}
    (hq : F.toDrawing.LiesOn (.inl (k, (X.1.toLinkDiagram X.2).outSlot k top)) q) :
    ∃ q', G.toDrawing.LiesOn (.inl (k', (Y.1.toLinkDiagram Y.2).outSlot k' top)) q' ∧
      G.link.toPeriodOne.curve q'.1 q'.2 = F.link.toPeriodOne.curve q.1 q.2 := by
  refine hag.exists_twin_on_outSlot hQ (hag.strand_curve_eq hk hkQ top) ?_ hy hq
  set w := deriv (F.link.toPeriodOne.shadow (F.toDrawing.strand (k, top)).1)
    (F.toDrawing.strand (k, top)).2 with hw
  have hw0 : w ≠ 0 := F.isProjectionOf.isGeneric_toPeriodOne.immersed _ _
  obtain ⟨r, hr, her⟩ := (h.sameRay_deriv_shadow hk top).exists_pos_left hw0
    (G.isProjectionOf.isGeneric_toPeriodOne.immersed _ _)
  let π₀ : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hd : ∀ (K : Canon.Link) (i : Fin K.numComponents) (t : ℝ),
      deriv (K.shadow i) t = π₀ (deriv (K.curve i) t) := fun K i t =>
    (π₀.hasFDerivAt.comp_hasDerivAt t
      (((K.smooth i).differentiable (by simp)) t).hasDerivAt).deriv
  have hin : ∀ v : (EuclideanSpace ℝ (Fin 3)), ⟪v, (!₂[w.1, w.2, 0] : EuclideanSpace ℝ (Fin 3))⟫
      = (π₀ v).1 * w.1 + (π₀ v).2 * w.2 :=
    fun v => by simp [π₀, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hpos : 0 < w.1 * w.1 + w.2 * w.2 := by
    rcases not_and_or.1 (mt Prod.ext_iff.2 hw0) with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h)
  refine ⟨!₂[w.1, w.2, 0], ?_, ?_⟩
  · rw [hin, ← hd]
    exact hpos
  · rw [hin, ← hd, ← her]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_pos hr hpos]

end Knot.Frame

end
