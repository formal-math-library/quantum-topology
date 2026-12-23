/-
The ball with a straight arc as a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BallArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlaneTrees
import Canon.Lemmas.WRT.PointStateSpace.Cables
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# The ball with an arc

The closed ball is the product of a disc and an interval with its edges rounded.  The edge of
`FurtherTheorems.GraphLikeBasis.BallArc.graph` is a diameter of it, from pole to pole, whose ends are
two banded points of the sphere that run the same way along the rim of the disc.

* `FurtherTheorems.GraphLikeBasis.BallArc.isPlanarHandlebody`: this is a planar handlebody.
* `FurtherTheorems.GraphLikeBasis.BallArc.isGraphLikeVector`: the graph-like vector of the edge
  coloured one is the ball with the straight band.
* `FurtherTheorems.GraphLikeBasis.BallArc.not_isPlanarHandlebody`: it is none for two points that run
  the opposite ways along the rim.
-/

open scoped Manifold ContDiff
open BordismB Set WRT FurtherTheory

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.BallArc

/-- **The graph is a uni-trivalent graph of genus zero.** -/
theorem isUnitrivalentGraph_graph : IsUnitrivalentGraph graph 0 :=
  ⟨nonempty_homeomorph_plane, isDeformationRetract_support,
    Or.inr fun v => Or.inr (card_halfEdges v)⟩

variable (B : CGP.UnitBall.Model)

/-- **The ball with an arc is a planar handlebody**, with two points of any one colour. -/
theorem isPlanarHandlebody (c : ℕ) :
    IsPlanarHandlebody graph (Manifold.Orientation.euclidean 2) (fun _ => c) (points c)
      (Ball.ball B) (presentation B) where
  contMDiff := contMDiff_presentation B
  injective := injective_presentation B
  preserves := preserves_presentation B
  range_eq := exists_range_presentation B
  inside x hx := by
    obtain ⟨y, hy, h⟩ := exists_presentation_eq B hx
    refine ⟨y, hy, fun hb => ?_⟩
    obtain ⟨i, t, ht, h⟩ := h hb
    refine ⟨i, SpherePoints.poleSign i * t, poleSign_mul_mem i ht, Eq.trans (congrArg
      (fun t => B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc i t)) ?_) h⟩
    rw [← mul_assoc, SpherePoints.poleSign_sq, one_mul]
  ends := show ∀ i : Fin 2, _ from fun i => ⟨(0, decide (i = 0)),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, card_halfEdges _⟩, rfl, SpherePoints.poleSign i,
    by fin_cases i <;> simp [SpherePoints.poleSign],
    fun t _ => (presentation_arc B i _).trans (by simp [graph])⟩
  points h _ := ⟨(if h.2 then 0 else 1 : Fin 2), (presentation_arc B _ _).trans (by
    obtain ⟨-, b⟩ := h
    cases b <;> simp [graph])⟩
  level := ⟨1 / 8, by norm_num, fun i _ hr _ _ => presentation_outCollar_arc B hr.1 hr.2 i _⟩
  directed _ _ hij := exists_isRelLink B c hij
  isEmpty := inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier)
  holes := ⟨0, nonempty_homeomorph_plane⟩
  retract := isDeformationRetract_support

/-- The strands of the cables of two points of colour one. -/
theorem cable_eq (i : Fin 2) (k : Fin 1) (t : ℝ) :
    (points 1).cable (finSigmaFinEquiv (⟨i, k⟩ : Σ i, Fin ((points 1).colour i))) t =
      SpherePoints.arc i (SpherePoints.poleSign i * (1 / 2 * t)) := by
  have h : Skein.cableStrand 1 k t = 1 / 2 * t := by
    rw [Subsingleton.elim k 0]
    norm_num [Skein.cableStrand, Skein.cableCentre]
    ring
  show (points 1).interval (finSigmaFinEquiv.symm _).1 _ = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun x => SpherePoints.arc i (SpherePoints.poleSign i * x)) h

/-- The points of the strands of the cables. -/
theorem mem_cableSet_iff (y : SpherePoints.sphereSurface.surface.carrier) :
    y ∈ (points 1).cableSet ↔
      ∃ e : Fin 2, ∃ t ∈ Icc (-1 : ℝ) 1, SpherePoints.arc e (1 / 2 * t) = y := by
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    exact ⟨i, _, poleSign_mul_mem i ht, by rw [cable_eq i k]; congr 1; ring⟩
  · rintro ⟨e, t, ht, rfl⟩
    refine ⟨_, SpherePoints.poleSign e * t, poleSign_mul_mem e ht, (cable_eq e 0 _).trans ?_⟩
    congr 1
    linear_combination (1 / 2 * t) * SpherePoints.poleSign_sq e

variable {g : ℝ → ℝ}

/-- The band of half the width is a relative framed link at the cables. -/
theorem isRelLinkParam_cable (hg : IsAbsProfile g) :
    Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun j t => B.W.outCollar (Manifold.halfLineMk 0, (points 1).cable j t))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → B.W.carrier) fun _ : Fin 1 => rect B g (1 / 2) := by
  refine isRelLinkParam_rect B hg (by norm_num) (by norm_num)
    (i₀ := finSigmaFinEquiv (⟨(0 : Fin 2), (0 : Fin 1)⟩ : Σ i, Fin ((points 1).colour i)))
    (i₁ := finSigmaFinEquiv (⟨(1 : Fin 2), (0 : Fin 1)⟩ : Σ i, Fin ((points 1).colour i)))
    (fun j => ?_) (fun t _ => ?_) fun t _ => ?_
  · obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    revert i k
    show ∀ (i : Fin 2) (k : Fin 1), _
    intro i k
    rw [Subsingleton.elim k 0]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine congrArg (fun y => B.W.outCollar (Manifold.halfLineMk 0, y)) ((cable_eq 0 0 t).trans ?_)
    simp [SpherePoints.poleSign]
  · refine congrArg (fun y => B.W.outCollar (Manifold.halfLineMk 0, y)) ((cable_eq 1 0 t).trans ?_)
    simp [SpherePoints.poleSign]

/-- **The straight band is a tangle** at the two points of colour one. -/
theorem isTangle_band (hg : IsAbsProfile g) :
    (points 1).IsTangle B.W.outCollar (Skein.arcSet fun _ : Fin 1 => rect B g (1 / 2)) := by
  refine .of_outCollar ⟨0, 1, _, _, isRelLinkParam_cable B hg, by simp [Skein.bandSet]⟩
    (show (0 : ℝ) < 1 / 8 by norm_num) ?_
  rintro ⟨h, y⟩ hh
  have he : (Skein.arcSet fun _ : Fin 1 => rect B g (1 / 2)) =
      rect B g (1 / 2) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨-, s, t, h0, h1, ht, rfl⟩
      exact ⟨(s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨0, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  rw [he, ← Manifold.halfLineMk_coord h, mem_cableSet_iff]
  exact outCollar_mem_iff B hg (Manifold.halfLineCoord_nonneg h) hh y

/-- The ball with the straight band. -/
def filling (hg : IsAbsProfile g) : PointFilling (points 1) :=
  ⟨⟨ExtendedSurface.empty, inferInstance⟩, Ball.ball B, _, isTangle_band B hg⟩

/-- The straight band is a framing of its centre line. -/
theorem isRelFramingOf_band (hg : IsAbsProfile g) : Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ
    (fun j t => B.W.outCollar (Manifold.halfLineMk 0, (points 1).cable j t))
    (Skein.arcSet fun _ : Fin 1 => rect B g (1 / 2))
    {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ rect B g (1 / 2) (s, 0) = x} :=
  (isTangle_band B hg).isRelFramingOf
    ⟨(isTangle_band B hg).1.2, 0, 1, _, _, isRelLinkParam_cable B hg, by simp [Skein.bandSet], by simp⟩

/-- The straight band is a flat tangle over the arc. -/
theorem isFlatVector (p : ℕ) (A : ℂˣ) (hg : IsAbsProfile g)
    (D : Fin 1 → TemperleyLiebB.Diagram 1 1) {n : Fin 0 → ℕ} (s : Finset (Σ i, Fin (n i))) :
    IsFlatVector graph Fin.elim0 (Ball.ball B) (presentation B) (fun _ => 1) D s
      (PointStateSpace.mk p A (filling B hg)) := by
  have hs : ∀ q : Σ i, Fin (n i), False := fun q => q.1.elim0
  refine ⟨_, fun _ => ∅, fun _ => 0, _, {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ rect B g (1 / 2) (s, 0) = x},
    isTangle_band B hg, isTangleState_centre D, fun q => (hs q).elim, fun q => (hs q).elim,
    isRelFramingOf_band B hg, ?_, ?_, rfl⟩
  · have he : (⋃ q ∈ s, (∅ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ ({0} : Set ℝ)) = ∅ := by simp
    rw [he, union_empty]
    have hline : ∀ s ∈ Icc (0 : ℝ) 1, presentation B (rect B g (1 / 2) (s, 0)) =
        (sheet (1 - s, 0), 0) := fun s hs => by
      rw [presentation_rect B hg _ (q := (s, 0)) hs]
      simp [sheet]
      ring
    ext q
    constructor
    · rintro ⟨_, ⟨s, h0, h1, rfl⟩, rfl⟩
      rw [hline s ⟨h0, h1⟩]
      exact ⟨⟨(1 - s, 0), ⟨⟨by linarith, by linarith⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, hq⟩, hq2⟩
      obtain rfl : t = 0 := ht
      refine ⟨_, ⟨1 - s, by linarith [hs.2], by linarith [hs.1], rfl⟩, ?_⟩
      rw [hline _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]
      exact Prod.ext hq (Eq.symm hq2)
  · rintro _ ⟨_, ⟨-, s, t, h0, h1, -, rfl⟩, rfl⟩
    exact ⟨mem_univ _, Or.inl
      (congrArg Prod.snd (presentation_rect B hg (1 / 2) (q := (s, t)) ⟨h0, h1⟩))⟩

/-- **The graph-like vector of the arc coloured one is the ball with the straight band.** -/
theorem isGraphLikeVector (p : ℕ) (A : ℂˣ) (hg : IsAbsProfile g) :
    IsGraphLikeVector graph Fin.elim0 (Manifold.Orientation.euclidean 2) (fun _ => 1) (Ball.ball B)
      (presentation B) (fun _ => 1) (PointStateSpace.mk p A (filling B hg)) := by
  have hσ : halfStickColouring graph Fin.elim0 (fun _ => 1) = fun _ => 1 :=
    funext fun e => dif_neg fun ⟨i, _⟩ => i.elim0
  have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  refine ⟨Or.inr ⟨rfl, isUnitrivalentGraph_graph⟩, isPlanarHandlebody B 1,
    ⟨fun i => i.elim0, fun _ _ _ _ => rfl, fun v hv => ?_⟩, ?_⟩
  · rw [card_halfEdges] at hv
    omega
  unfold graphLikeSum
  rw [hσ]
  refine ⟨fun _ _ => PointStateSpace.mk p A (filling B hg),
    fun D s => isFlatVector B p A hg D s, ?_⟩
  rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 1),
    Fintype.sum_subsingleton _ ∅, Finset.prod_eq_one fun e _ => ?_]
  · simp [relLollipopFactor]
  · exact Finsupp.single_eq_same

/-- An immersion of the square in the disc does not join two arcs of the circle that run the same
way. -/
theorem false_of_ends {p : ℝ × ℝ → ℝ × ℝ} {ε : ℝ} (hε : ε * ε = 1)
    (hp : ContDiffOn ℝ ∞ p (Icc 0 1 ×ˢ Icc (-1) 1))
    (hi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ p (Icc 0 1 ×ˢ Icc (-1) 1) q))
    (hb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (p q).2 ^ 2 ≤ 1)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, p (0, t) = (-Real.sin t, ε * Real.cos t))
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, p (1, t) = (Real.sin t, -ε * Real.cos t)) : False := by
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hu : UniqueDiffOn ℝ R := UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
    (uniqueDiffOn_Icc (by norm_num))
  have hconv : Convex ℝ R := (convex_Icc 0 1).prod (convex_Icc (-1) 1)
  set D := fderivWithin ℝ p R with hD
  have hd : ∀ q ∈ R, HasFDerivWithinAt p (D q) R q := fun q hq =>
    (hp.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hDc : ContinuousOn D R := hp.continuousOn_fderivWithin hu (by simp)
  have hDv : ∀ v : ℝ × ℝ, ContinuousOn (fun q => D q v) R := fun v =>
    hDc.clm_apply continuousOn_const
  let J : ℝ × ℝ → ℝ := fun q => (D q (1, 0)).1 * (D q (0, 1)).2 - (D q (1, 0)).2 * (D q (0, 1)).1
  have hJc : ContinuousOn (fun q => ε * J q) R := continuousOn_const.mul
    (((continuous_fst.comp_continuousOn (hDv _)).mul (continuous_snd.comp_continuousOn (hDv _))).sub
      ((continuous_snd.comp_continuousOn (hDv _)).mul (continuous_fst.comp_continuousOn (hDv _))))
  have hJ : ∀ q ∈ R, J q ≠ 0 := by
    intro q hq hJ
    have hJ' : (D q (1, 0)).1 * (D q (0, 1)).2 - (D q (1, 0)).2 * (D q (0, 1)).1 = 0 := hJ
    have key : ∀ a b : ℝ, D q (a, b) = a • D q (1, 0) + b • D q (0, 1) := fun a b => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have e1 := hi q hq ((key (D q (0, 1)).2 (-(D q (1, 0)).2)).trans (Eq.trans
      (Prod.ext (by simp; linarith) (by simp; ring)) (map_zero (D q)).symm))
    have e2 := hi q hq ((key (D q (0, 1)).1 (-(D q (1, 0)).1)).trans (Eq.trans
      (Prod.ext (by simp; ring) (by simp; linarith)) (map_zero (D q)).symm))
    have e3 : D q (1, 0) = 0 := Prod.ext (by simpa using (Prod.mk.inj e2).2)
      (by simpa using (Prod.mk.inj e1).2)
    exact one_ne_zero (congrArg Prod.fst (hi q hq (e3.trans (map_zero (D q)).symm)))
  -- the velocity across the band at its two ends
  have hcross : ∀ x ∈ Icc (0 : ℝ) 1, ∀ w : ℝ × ℝ,
      HasDerivWithinAt (fun t => p (x, t)) w (Icc (-1 : ℝ) 1) 0 → D (x, 0) (0, 1) = w := by
    intro x hx w hw
    have hγ : HasDerivWithinAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) (0, 1) (Icc (-1 : ℝ) 1) 0 :=
      ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt
    exact (uniqueDiffOn_Icc (by norm_num) 0 hz).eq_deriv _
      ((hd (x, 0) ⟨hx, hz⟩).comp_hasDerivWithinAt 0 hγ fun t ht => ⟨hx, ht⟩) hw
  have hl : D (0, 0) (0, 1) = (-1, 0) := hcross 0 (by norm_num) _ (by
    have h : HasDerivWithinAt (fun t => (-Real.sin t, ε * Real.cos t)) (-1, 0)
        (Icc (-1 : ℝ) 1) 0 := by
      simpa using ((Real.hasDerivAt_sin 0).neg.prodMk
        ((Real.hasDerivAt_cos 0).const_mul ε)).hasDerivWithinAt
    exact h.congr h0 (h0 0 hz))
  have hr : D (1, 0) (0, 1) = (1, 0) := hcross 1 (by norm_num) _ (by
    have h : HasDerivWithinAt (fun t => (Real.sin t, -ε * Real.cos t)) (1, 0)
        (Icc (-1 : ℝ) 1) 0 := by
      simpa using ((Real.hasDerivAt_sin 0).prodMk
        ((Real.hasDerivAt_cos 0).const_mul (-ε))).hasDerivWithinAt
    exact h.congr h1 (h1 0 hz))
  -- the velocity along the band points into the disc
  have hin : ∀ (e : ℝ) (a v : ℝ × ℝ), e * e = 1 → a ∈ R → a + v ∈ R → (p a).2 = e →
      e * (D a v).2 ≤ 0 := by
    intro e a v he ha hav hpa
    have hf : HasFDerivWithinAt (fun q => e * (p q).2)
        (e • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (D a)) R a :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasFDerivWithinAt a (hd a ha)).const_mul e
    have hm : IsMaxOn (fun q => e * (p q).2) R a := fun q hq => by
      show e * (p q).2 ≤ e * (p a).2
      rw [hpa, he]
      nlinarith [hb q hq, sq_nonneg (e - (p q).2)]
    exact hm.localize.hasFDerivWithinAt_nonpos hf
      (mem_posTangentConeAt_of_segment_subset (hconv.segment_subset ha hav))
  have k0 := hin ε (0, 0) (1, 0) hε ⟨by norm_num, hz⟩ ⟨by norm_num, by norm_num⟩
    (by rw [h0 0 hz]; simp)
  have k1 := hin (-ε) (1, 0) (-1, 0) (by linarith) ⟨by norm_num, hz⟩ ⟨by norm_num, by norm_num⟩
    (by rw [h1 0 hz]; simp)
  have k1' : ε * (D (1, 0) (1, 0)).2 ≤ 0 := by
    have : D (1, 0) ((-1, 0) : ℝ × ℝ) = -D (1, 0) (1, 0) := by rw [← map_neg]; simp
    rw [this] at k1
    simpa using k1
  obtain ⟨q, hq, hq0⟩ := hconv.isPreconnected.intermediate_value (a := (0, 0)) (b := (1, 0))
    ⟨by norm_num, hz⟩ ⟨by norm_num, hz⟩ hJc (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by simpa [J, hl] using k0, by simpa [J, hr] using k1'⟩)
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  exact hJ q hq ((mul_eq_zero.1 hq0).resolve_left hε0)

/-- The map of the model to space is an immersion. -/
theorem injective_mfderiv_ι (w : B.W.carrier) :
    Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w) := by
  obtain ⟨L, hL, -⟩ := B.isSpaceModel.2.2.2 w
  intro u v h
  exact L.injective ((hL u).trans (h.trans (hL v).symm))

/-- **The arcs round the poles that run the same way in space are no such points**: along the rim
of the disc they run in opposite directions, so that no flat band joins them. -/
theorem not_isPlanarHandlebody {nV nE : ℕ}
    (G : Skein.StripGraph (EuclideanSpace ℝ (Fin 2)) nV nE)
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (point : Fin nV → ℕ)
    (c : Fin 2 → ℕ) :
    ¬ IsPlanarHandlebody G o point (SpherePoints.points c) (Ball.ball B) (presentation B) := by
  intro h
  obtain ⟨L, hL, -, n, m, b, a, ⟨-, -, hsm, himm, hinj, -, -, hends, hall⟩, rfl⟩ :=
    h.directed (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨j, -⟩ := hall 0
  obtain ⟨i, i', he⟩ := hends j
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hii : i ≠ i' := by
    rintro rfl
    have h1 := ((he 0 hz).1.trans (by rw [neg_zero])).trans (he 0 hz).2.symm
    have := (hinj j j (0, 0) ⟨by norm_num, hz⟩ (1, 0) ⟨by norm_num, hz⟩ h1).2
    norm_num at this
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  have hu : UniqueDiffOn ℝ R := UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
    (uniqueDiffOn_Icc (by norm_num))
  let P : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => B.ι (a j q)
  have hP : ContDiffOn ℝ ∞ P R :=
    contMDiffOn_iff_contDiffOn.1 (B.isSpaceModel.1.comp_contMDiffOn (hsm j))
  have hPd : ∀ q ∈ R, HasFDerivWithinAt P (fderivWithin ℝ P R q) R q := fun q hq =>
    (hP.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hflat : ∀ q ∈ R, (P q).2.1 = 0 := fun q hq => by
    have h1 := (hL ⟨a j q, Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩, rfl⟩).2
    exact neg_eq_zero.1 h1
  have hPi : ∀ q ∈ R, Function.Injective (fderivWithin ℝ P R q) := fun q hq => by
    have hc := mfderiv_comp_mfderivWithin q
      ((B.isSpaceModel.1 (a j q)).mdifferentiableAt (by simp))
      ((hsm j q hq).mdifferentiableWithinAt (by simp)) (hu q hq).uniqueMDiffWithinAt
    intro v w hvw
    rw [← mfderivWithin_eq_fderivWithin] at hvw
    exact himm j q hq (injective_mfderiv_ι B (a j q)
      ((DFunLike.congr_fun hc v).symm.trans (hvw.trans (DFunLike.congr_fun hc w))))
  have hξ : ∀ (i : Fin 2) (t : ℝ), B.ι (![fun t => B.W.outCollar (Manifold.halfLineMk 0,
      SpherePoints.arc 0 t), fun t => B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc 1 t)]
      i t) = (Real.sin t, 0, SpherePoints.poleSign i * Real.cos t) := fun i t => by
    fin_cases i
    · exact B.ι_outEnd (SpherePoints.arc 0 t)
    · exact B.ι_outEnd (SpherePoints.arc 1 t)
  have hsgn : SpherePoints.poleSign i' = -SpherePoints.poleSign i := by
    have hc : ∀ i i' : Fin 2, i ≠ i' → SpherePoints.poleSign i' = -SpherePoints.poleSign i :=
      fun i i' h => by fin_cases i <;> fin_cases i' <;> simp [SpherePoints.poleSign] at h ⊢
    exact hc i i' hii
  refine false_of_ends (p := fun q => ((P q).1, (P q).2.2)) (SpherePoints.poleSign_sq i)
    (hP.fst.prodMk hP.snd.snd) (fun q hq => ?_) (fun q hq => ?_) (fun t ht => ?_) fun t ht => ?_
  · have hd := (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).comp_hasFDerivWithinAt q
      (hPd q hq)).prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasFDerivWithinAt q (hPd q hq))
    have h0 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasFDerivWithinAt q (hPd q hq))
    have h0' := (hu q hq).eq h0 ((hasFDerivWithinAt_const (0 : ℝ) q R).congr hflat (hflat q hq))
    rw [show fderivWithin ℝ (fun q => ((P q).1, (P q).2.2)) R q = _ from hd.fderivWithin (hu q hq)]
    refine (injective_iff_map_eq_zero _).2 fun v hv => hPi q hq (Eq.trans ?_ (map_zero _).symm)
    obtain ⟨e1, e2⟩ := Prod.mk.inj hv
    exact Prod.ext e1 (Prod.ext (DFunLike.congr_fun h0' v) e2)
  · have h1 : P q ∈ range B.ι := mem_range_self _
    rw [B.isSpaceModel.2.2.1] at h1
    have h2 : (P q).1 ^ 2 + (P q).2.1 ^ 2 + (P q).2.2 ^ 2 ≤ 1 := h1
    show (P q).2.2 ^ 2 ≤ 1
    nlinarith [sq_nonneg (P q).1, sq_nonneg (P q).2.1]
  · have h1 : P (0, t) = _ := (congrArg B.ι (he t ht).1).trans (hξ i (-t))
    simp only [h1, Real.sin_neg, Real.cos_neg]
  · have h1 : P (1, t) = _ := (congrArg B.ι (he t ht).2).trans (hξ i' t)
    simp only [h1, hsgn]

end FurtherTheorems.GraphLikeBasis.BallArc
