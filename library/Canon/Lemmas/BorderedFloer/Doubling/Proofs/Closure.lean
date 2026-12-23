/-
The closures of the surface and of the curves of a bordered diagram in the manifold it represents.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedSplitting

/-!
# The boundary of the embedded diagram

The punctured surface of a diagram is embedded in the manifold that the diagram represents, and its
end runs out to the marked circle on the boundary.  So its closure is the surface with boundary of
the source, and the closures of the α-arcs end at the points of the pointed matched circle.

## Main results

* `BorderedFloer.Gluing.closure_image_of_end`: the closure of a set that is radial at the puncture.
* `BorderedFloer.Gluing.IsPiece.closure_surface`, `BorderedFloer.Gluing.IsPiece.closure_alphaSet`,
  `BorderedFloer.Gluing.IsPiece.closure_betaSet`.
-/

noncomputable section

open scoped Manifold Real
open Set Metric Function Topology BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type*}
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {e : H.Surface → Y} {Hα Hβ : Set Y} {turn : ℝ → ℝ}

/-- Points of the chart off its centre are not the puncture. -/
theorem chartPolar_ne_puncture {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    chartPolar H r θ ≠ H.puncture := fun he => by
  have := (chartPolar_mem_ball_iff H (θ := θ) (ρ := r) ⟨hr.1.le, hr.2⟩ hr.2.le).1
    (he ▸ puncture_mem H hr.1)
  exact lt_irrefl _ this

omit [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y] in
/-- When the end of the surface runs out to the marked circle, the closure of a closed set which
near the puncture is made of the rays at the turns in `T`. -/
theorem closure_image_of_end (he : ∀ x, x ≠ H.puncture → ContinuousAt e x)
    (ht : AnalyticBorderedDiagram.IsTurn H.angle turn)
    (hend : ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then φ (Surface.markedCircle Z v.1)
      else e (chartPolar H v.2 (turn v.1))) (Icc 0 1 ×ˢ Ico 0 1))
    {C : Set H.Surface} (hC : IsClosed C) {T : Set ℝ} (hT : IsClosed T) (hTI : T ⊆ Icc 0 1)
    (hCT : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, chartPolar H r (turn t) ∈ C ↔ t ∈ T) :
    closure (e '' (C \ {H.puncture})) =
      e '' (C \ {H.puncture}) ∪ φ '' (Surface.markedCircle Z '' T) := by
  let E : ℝ × ℝ → Y := fun v => if v.2 = 0 then φ (Surface.markedCircle Z v.1)
    else e (chartPolar H v.2 (turn v.1))
  have hE : ContinuousOn E (Icc 0 1 ×ˢ Ico 0 1) := hend
  refine subset_antisymm (closure_minimal subset_union_left ?_) (union_subset subset_closure ?_)
  · have hP : IsCompact (C \ H.endChart.symm '' ball 0 (1 / 2)) :=
      (hC.sdiff (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball (by
        rw [OpenPartialHomeomorph.symm_source, H.endChart_spec.2.2.1]
        exact ball_subset_ball (by norm_num)))).isCompact
    have hQ : IsCompact (T ×ˢ Icc (0 : ℝ) (1 / 2)) :=
      (isCompact_Icc.of_isClosed_subset hT hTI).prod isCompact_Icc
    have hQs : T ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 ×ˢ Ico 0 1 :=
      prod_mono hTI fun r hr => ⟨hr.1, by linarith [hr.2]⟩
    have heq : e '' (C \ {H.puncture}) ∪ φ '' (Surface.markedCircle Z '' T) =
        e '' (C \ H.endChart.symm '' ball 0 (1 / 2)) ∪ E '' (T ×ˢ Icc 0 (1 / 2)) := by
      have hpos : ∀ {r : ℝ} (t : ℝ), 0 < r → E (t, r) = e (chartPolar H r (turn t)) :=
        fun t hr => if_neg hr.ne'
      refine subset_antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
      · rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
        by_cases hxb : x ∈ H.endChart.symm '' ball 0 (1 / 2)
        · obtain ⟨z, hz, rfl⟩ := hxb
          rw [mem_ball_zero_iff] at hz
          have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => hxp (by
            rw [h0, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]; rfl)
          obtain ⟨t, htI, hzt⟩ := exists_turn_eq ht.1 ht.2.2.1 ht.2.2.2.1 (z := z)
          have hxt : H.endChart.symm z = chartPolar H ‖z‖ (turn t) := congrArg H.endChart.symm hzt
          rw [hxt] at hx ⊢
          exact .inr ⟨(t, ‖z‖), ⟨(hCT _ ⟨hz0, by linarith⟩ t htI).1 hx, hz0.le, hz.le⟩, hpos t hz0⟩
        · exact .inl ⟨x, ⟨hx, hxb⟩, rfl⟩
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact .inr ⟨(t, 0), ⟨ht, le_rfl, by norm_num⟩, if_pos rfl⟩
      · exact (image_mono (sdiff_subset_sdiff_right
          (singleton_subset_iff.2 (puncture_mem H (by norm_num))))).trans subset_union_left
      · rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
        rcases hr.1.eq_or_lt with rfl | h0
        · exact .inr ⟨_, ⟨t, ht, rfl⟩, (if_pos rfl).symm⟩
        · have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith [hr.2]⟩
          rw [hpos t h0]
          exact .inl ⟨_, ⟨(hCT r hr' t (hTI ht)).2 ht, chartPolar_ne_puncture hr' _⟩, rfl⟩
    rw [heq]
    refine ((hP.image_of_continuousOn fun x hx => ?_).union
      (hQ.image_of_continuousOn (hE.mono hQs))).isClosed
    exact (he x fun h => hx.2 (h ▸ puncture_mem H (by norm_num))).continuousWithinAt
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hx : ((t, 0) : ℝ × ℝ) ∈ closure ({t} ×ˢ Ioo (0 : ℝ) 1) := by
      rw [closure_prod_eq, closure_singleton, closure_Ioo zero_ne_one]
      exact ⟨rfl, left_mem_Icc.2 zero_le_one⟩
    have hc := ((hE (t, 0) ⟨hTI ht, left_mem_Ico.2 one_pos⟩).mono
      (prod_mono (singleton_subset_iff.2 (hTI ht)) Ioo_subset_Ico_self)).mem_closure_image hx
    rw [show E (t, 0) = φ (Surface.markedCircle Z t) from if_pos rfl] at hc
    refine closure_mono ?_ hc
    rintro _ ⟨⟨_, r⟩, ⟨rfl, hr⟩, rfl⟩
    rw [show E (_, r) = e (chartPolar H r (turn _)) from if_neg hr.1.ne']
    exact ⟨_, ⟨(hCT r hr _ (hTI ht)).2 ht, chartPolar_ne_puncture hr _⟩, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y] in
/-- When the end of the surface runs out to the marked circle, this completes the surface. -/
theorem closure_surface_of_end (he : ∀ x, x ≠ H.puncture → ContinuousAt e x)
    (ht : AnalyticBorderedDiagram.IsTurn H.angle turn)
    (hend : ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then φ (Surface.markedCircle Z v.1)
      else e (chartPolar H v.2 (turn v.1))) (Icc 0 1 ×ˢ Ico 0 1)) :
    closure (e '' {H.puncture}ᶜ) = e '' {H.puncture}ᶜ ∪ φ '' range (Surface.markedCircle Z) := by
  have := closure_image_of_end he ht hend isClosed_univ isClosed_Icc Subset.rfl fun _ _ t ht =>
    iff_of_true (mem_univ _) ht
  rwa [← compl_eq_univ_sdiff, image_markedCircle] at this

/-- The closure in the manifold of a closed set of the surface which near the puncture is made of
the rays at the turns in `T`. -/
theorem IsPiece.closure_image (h : IsPiece H o φ e Hα Hβ turn) {C : Set H.Surface}
    (hC : IsClosed C) {T : Set ℝ} (hT : IsClosed T) (hTI : T ⊆ Icc 0 1)
    (hCT : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, chartPolar H r (turn t) ∈ C ↔ t ∈ T) :
    closure (e '' (C \ {H.puncture})) =
      e '' (C \ {H.puncture}) ∪ φ '' (Surface.markedCircle Z '' T) :=
  closure_image_of_end (fun x hx => (h.regular x hx).2.1.continuousAt) h.isTurn h.continuousOn_end
    hC hT hTI hCT

/-- The closure of the surface: it is completed by the marked circle. -/
theorem IsPiece.closure_surface (h : IsPiece H o φ e Hα Hβ turn) :
    closure (e '' {H.puncture}ᶜ) = e '' {H.puncture}ᶜ ∪ φ '' range (Surface.markedCircle Z) :=
  closure_surface_of_end (fun x hx => (h.regular x hx).2.1.continuousAt) h.isTurn
    h.continuousOn_end

/-- The closure of the β-circles: they are closed. -/
theorem IsPiece.closure_betaSet (h : IsPiece H o φ e Hα Hβ turn) :
    closure (e '' (H.betaSet \ {H.puncture})) = e '' H.betaSet := by
  have hp : H.puncture ∉ H.betaSet := fun hp => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hp
    exact beta_notMem H j s (hs.symm ▸ H.endChart_spec.1)
  have := h.closure_image (C := H.betaSet) (T := ∅)
    (isClosed_iUnion_of_finite fun j => (isCompact_range
      (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed) isClosed_empty (empty_subset _)
    fun r hr t _ => iff_of_false (fun hm => ?_) (notMem_empty t)
  · rw [sdiff_singleton_eq_self hp] at this ⊢
    rwa [image_empty, image_empty, union_empty] at this
  · obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    refine beta_notMem H j s (hs.symm ▸ H.endChart.map_target (mem_endChart_target H ?_))
    rw [norm_polar hr.1.le]
    exact hr.2

/-- The closure of the α-curves: the arcs are completed by the points of the matched circle. -/
theorem IsPiece.closure_alphaSet (h : IsPiece H o φ e Hα Hβ turn) :
    closure (e '' (H.alphaSet \ {H.puncture})) =
      e '' (H.alphaSet \ {H.puncture}) ∪
        φ '' (Surface.markedCircle Z '' range (middle (k := k))) := by
  refine h.closure_image (C := H.alphaSet) ?_ (finite_range _).isClosed
    (range_subset_iff.2 middle_mem) fun r hr t ht => ?_
  · exact (isClosed_singleton.union (isClosed_iUnion_of_finite fun i => (isCompact_range
      (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range
        (H.arc_spec.1 i).1.continuous).isClosed)
  · have hn : ‖(r : ℂ) * Complex.exp ((turn t : ℂ) * Complex.I)‖ = r := norm_polar hr.1.le
    have hz : (r : ℂ) * Complex.exp ((turn t : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (hn.trans_lt hr.2)
    have harc : ∀ i, chartPolar H r (turn t) ∈ range (H.arc i) ↔
        ∃ q, Z.matching q = i ∧ t = middle q := fun i => by
      refine (H.arc_rays i _ hz).trans ⟨?_, ?_⟩
      · rintro (h0 | ⟨q, hq, he⟩)
        · rw [h0, norm_zero] at hn
          exact absurd hn hr.1.ne
        · rw [hn, ← turn_middle h.isTurn q] at he
          refine ⟨q, hq, ?_⟩
          rcases (exp_turn_eq_iff h.isTurn.2.1 h.isTurn.2.2.1 h.isTurn.2.2.2.1 ht (middle_mem q)).1
            (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') he) with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
          · exact h1
          · have h2 := turn_middle h.isTurn q
            rw [h1, h.isTurn.2.2.2.1] at h2
            exact absurd h2 (H.angle_spec.2 q).1.ne
          · have h2 := turn_middle h.isTurn q
            rw [h1, h.isTurn.2.2.1] at h2
            exact absurd h2.symm (H.angle_spec.2 q).2.ne
      · rintro ⟨q, hq, rfl⟩
        exact .inr ⟨q, hq, by rw [hn, turn_middle h.isTurn]⟩
    constructor
    · rintro ((hp | hα) | hi)
      · exact absurd hp (chartPolar_ne_puncture hr _)
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hα
        exact absurd (hs ▸ H.endChart.map_target (mem_endChart_target H (mem_ball_zero_iff.1 hz)))
          (alpha_notMem H i s)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hi
        obtain ⟨q, -, rfl⟩ := (harc i).1 hi
        exact mem_range_self q
    · rintro ⟨q, rfl⟩
      exact .inr (mem_iUnion.2 ⟨_, (harc _).2 ⟨q, rfl, rfl⟩⟩)

end BorderedFloer.Gluing
