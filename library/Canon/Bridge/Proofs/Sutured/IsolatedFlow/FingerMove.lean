/-
Moves of a sign by finger families, and the moves off the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeShift
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.PathConnected

/-!
# Finger moves

A finger move takes one sign to another by a finger family, changes it near the rim only at a given
set and leaves in every component of the edge off the rim the signs it had.  The sutures can be
moved off the rim so that any point of a component in which a sign occurs gets this sign.

## Main definitions

* `Canon.Sutured.Piece.IsFingerMove`

## Main results

* `Canon.Sutured.Piece.IsCrossingSign.isFingerMove_shift`: a shift in a chart as a move.
* `Canon.Sutured.Piece.IsCrossingSign.exists_move_neg`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (P : Piece N) (φ : N → ℂ)

/-- A finger family from one sign to a crossing one that changes it near the rim only at `U` and
keeps the signs that occur in each component of the edge off the rim. -/
structure IsFingerMove (U : Set N) (s s' : N → ℝ) : Prop where
  isCrossingSign : P.IsCrossingSign φ s'
  exists_family : ∃ S, P.IsFingerFamily φ S ∧ S 0 = s ∧ S 1 = s'
  eventuallyEq : ∀ x ∈ P.rim φ, x ∉ U → s' =ᶠ[𝓝 x] s
  exists_sign : ∀ (y : N) (b : ℝ),
    (∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, b * s w < 0) →
      ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, b * s' w < 0

variable {P φ}

/-- Finger moves follow one another. -/
theorem IsFingerMove.trans {U V : Set N} {s s' s'' : N → ℝ} (h : P.IsFingerMove φ U s s')
    (h' : P.IsFingerMove φ V s' s'') : P.IsFingerMove φ (U ∪ V) s s'' := by
  obtain ⟨S, hS, hS0, hS1⟩ := h.exists_family
  obtain ⟨T, hT, hT0, hT1⟩ := h'.exists_family
  obtain ⟨W, hW, hW0, hW1⟩ := hS.exists_trans hT (hS1.trans hT0.symm)
  exact ⟨h'.isCrossingSign, ⟨W, hW, hW0.trans hS0, hW1.trans hT1⟩, fun x hx hxU =>
    (h'.eventuallyEq x hx fun hv => hxU (Or.inr hv)).trans
      (h.eventuallyEq x hx fun hv => hxU (Or.inl hv)),
    fun y b hy => h'.exists_sign y b (h.exists_sign y b hy)⟩

/-- A finger move is one at any set that is greater on the rim. -/
theorem IsFingerMove.mono {U V : Set N} {s s' : N → ℝ} (h : P.IsFingerMove φ U s s')
    (hUV : U ∩ P.rim φ ⊆ V) : P.IsFingerMove φ V s s' :=
  { h with eventuallyEq := fun x hx hxV => h.eventuallyEq x hx fun hxU => hxV (hUV ⟨hxU, hx⟩) }

/-- A crossing sign stays where it is. -/
theorem IsCrossingSign.isFingerMove_refl {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    (hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im) : P.IsFingerMove φ ∅ s s :=
  ⟨hs, ⟨fun _ => s, hs.isFingerFamily_const hI, rfl, rfl⟩, fun _ _ _ => EventuallyEq.rfl,
    fun _ _ h => h⟩

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The height is submersive on the edge. -/
theorem surjective_mfderiv_height (P : Piece N) {x : N} (hx : P.height x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x) :=
  LinearMap.surjective_of_ne_zero
    (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x).toLinearMap)
    fun h => P.isCompactSide.regular x hx (ContinuousLinearMap.coe_injective h)

variable [T2Space N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : OpenPartialHomeomorph N E} {χ : E → ℝ} {d : E}

/-- A sign followed by a shift that keeps the height, has the handedness of a finger where it moves
the rim, ends crossing and keeps the signs of the components is a finger move. -/
theorem IsCrossingSign.isFingerMove_shift {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    (hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im) (H : IsChartShift e χ d)
    (hh : ∀ t x, P.height (chartShift e χ d t x) = P.height x) {U : Set N}
    (hU : e.symm '' tsupport χ ∩ P.rim φ ⊆ U)
    (hallow : ∀ t, ∀ x ∈ P.rim φ, x ∈ e.symm '' tsupport χ → s (chartShift e χ d t x) = 0 →
      ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s (chartShift e χ d t y)) x v)
    (hcross : ∀ x ∈ P.rim φ, x ∈ e.symm '' tsupport χ → s (chartShift e χ d 1 x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, s (chartShift e χ d 1 y), (φ y).im)) x))
    (hsign : ∀ (y : N) (b : ℝ),
      (∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, b * s w < 0) →
        ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, b * s (chartShift e χ d 1 w) < 0) :
    P.IsFingerMove φ U s fun y => s (chartShift e χ d 1 y) := by
  have hsm : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (chartShift e χ d t) := fun t =>
    H.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hst : ∀ t x, P.height x = 0 → s (chartShift e χ d t x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, s (chartShift e χ d t y))) x) := fun t x hx h0 => by
    rw [show (fun y => (P.height y, s (chartShift e χ d t y))) =
        (fun y => (P.height y, s y)) ∘ chartShift e χ d t from funext fun y => by
          simp only [comp_apply, hh],
      mfderiv_comp x (((P.isCompactSide.contMDiff.prodMk_space hs.contMDiff) _).mdifferentiableAt
        (by simp)) ((hsm t x).mdifferentiableAt (by simp))]
    exact (hs.transverse _ ((hh t x).trans hx) h0).comp (H.surjective_mfderiv t x)
  have hsame : ∀ t, ∀ x ∉ e.symm '' tsupport χ, (fun y => s (chartShift e χ d t y)) =ᶠ[𝓝 x] s :=
    fun t x hx => (H.eventuallyEq_id hx t).mono fun y hy => congrArg s hy
  have hend : P.IsCrossingSign φ fun y => s (chartShift e χ d 1 y) := by
    refine ⟨hs.contMDiff.comp (hsm 1), hst 1, fun x hx h0 => ?_⟩
    by_cases hxK : x ∈ e.symm '' tsupport χ
    · exact hcross x hx hxK h0
    · rw [IsChartShift.apply_eq_self hxK] at h0
      rw [((EventuallyEq.refl _ P.height).prodMk
        ((hsame 1 x hxK).prodMk (EventuallyEq.refl _ fun y => (φ y).im))).mfderiv_eq]
      exact hs.crossing x hx h0
  refine ⟨hend, ⟨fun t y => s (chartShift e χ d t y), ⟨hs.contMDiff.comp H.contMDiff,
    fun t ht => ?_, fun t ht => ?_, hst, fun t x hx h0 => ?_⟩, ?_, rfl⟩,
    fun x hx hxU => hsame 1 x fun hK => hxU (hU ⟨hK, hx⟩), hsign⟩
  · simp only [IsChartShift.apply_of_nonpos ht, IsChartShift.apply_of_nonpos le_rfl]
  · simp only [IsChartShift.apply_of_one_le ht]
  · by_cases hxK : x ∈ e.symm '' tsupport χ
    · exact hallow t x hx hxK h0
    · rw [IsChartShift.apply_eq_self hxK] at h0
      obtain ⟨v, hv, hv', hv''⟩ := hs.exists_allowed hI hx h0
      exact ⟨v, hv, hv', by rw [(hsame t x hxK).mfderiv_eq]; exact hv''⟩
  · simp only [IsChartShift.apply_of_nonpos le_rfl]

omit [T2Space N] in
/-- About a point of the edge off the rim there is a level chart of the height in a ball, whose
middle part is a preconnected subset of the edge off the rim. -/
theorem exists_edgeBall (hφ : Continuous φ) {z : N} (hz : z ∈ P.edge \ P.rim φ) :
    ∃ (e : OpenPartialHomeomorph N (ℝ × EuclideanSpace ℝ (Fin 2))) (R : ℝ), 0 < R ∧
      z ∈ e.source ∧ ball (e z) R ⊆ e.target ∧ Disjoint e.source (P.rim φ) ∧
      (∀ x ∈ e.source, (e x).1 = P.height x) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ e.symm e.target ∧
      ∀ x ∈ e.source ∩ P.edge, e x ∈ ball (e z) R → ∀ y ∈ e.source ∩ P.edge, e y ∈ ball (e z) R →
        connectedComponentIn (P.edge \ P.rim φ) x = connectedComponentIn (P.edge \ P.rim φ) y := by
  obtain ⟨e₀, hze, hfst, he, he'⟩ := exists_smoothLevelChart P.isCompactSide.contMDiff
    (surjective_mfderiv_height P hz.1) (k := 2) (by simp)
  have hcl : IsClosed (P.rim φ) := (isClosed_eq P.isCompactSide.contMDiff.continuous
    continuous_const).inter (isClosed_eq hφ continuous_const)
  set e := e₀.restrOpen _ hcl.isOpen_compl with he_def
  have hsrc : e.source = e₀.source ∩ (P.rim φ)ᶜ := e₀.restrOpen_source _ hcl.isOpen_compl
  have hzs : z ∈ e.source := hsrc ▸ ⟨hze, hz.2⟩
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hzs))
  refine ⟨e, R, hR, hzs, hball, ?_, fun x hx => hfst x (hsrc ▸ hx :).1,
    he.mono fun x hx => (hsrc ▸ hx :).1, he'.mono fun v hv => hv.1, fun x hx hxB y hy hyB => ?_⟩
  · rw [hsrc]
    exact disjoint_compl_left.mono_left inter_subset_right
  · set B := ball (e z) R ∩ {v : ℝ × EuclideanSpace ℝ (Fin 2) | v.1 = 0}
    have hB : IsPreconnected (e.symm '' B) := by
      refine IsPreconnected.image (Convex.isPreconnected ?_) _
        (e.continuousOn_symm.mono fun v hv => hball hv.1)
      exact (convex_ball _ _).inter fun u hu v hv a b _ _ _ => by simp_all
    have hsub : e.symm '' B ⊆ P.edge \ P.rim φ := by
      rintro _ ⟨v, hv, rfl⟩
      have hvs := e.map_target (hball hv.1)
      have h1 : (e (e.symm v)).1 = P.height (e.symm v) := hfst _ (hsrc ▸ hvs :).1
      rw [e.right_inv (hball hv.1)] at h1
      exact ⟨h1.symm.trans hv.2, (hsrc ▸ hvs :).2⟩
    have hmem : ∀ p ∈ e.source ∩ P.edge, e p ∈ ball (e z) R → p ∈ e.symm '' B := fun p hp hpB =>
      ⟨e p, ⟨hpB, (hfst p (hsrc ▸ hp.1 :).1).trans hp.2⟩, e.left_inv hp.1⟩
    exact connectedComponentIn_eq
      (hB.subset_connectedComponentIn (hmem x hx hxB) hsub (hmem y hy hyB))

/-- Any two nearby points of the edge off the rim are such that one can get, by a move off the rim,
the sign of the other. -/
private theorem eventually_exists_move (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.edge \ P.rim φ) :
    ∃ O ∈ 𝓝 z, ∀ p ∈ O ∩ P.edge, ∀ q ∈ O ∩ P.edge, ∀ s, P.IsCrossingSign φ s →
      ∃ s', P.IsFingerMove φ ∅ s s' ∧ s' p = s q := by
  obtain ⟨e, R, hR, hzs, hball, hdisj, hfst, he, he', hcomp⟩ :=
    exists_edgeBall hφ.contMDiff.continuous hz
  let f : ContDiffBump (e z) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := (f.contDiff (n := 1).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  set δ := min (R / 8) (1 / (4 * (|C| + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδC : (2 * δ) * |C| < 1 := by
    have : δ * (4 * (|C| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [abs_nonneg C]
  refine ⟨e.source ∩ e ⁻¹' ball (e z) δ,
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hzs, mem_ball_self hδ⟩,
    fun p hp q hq s hs => ?_⟩
  set d := e q - e p
  have hd : ‖d‖ < 2 * δ := by
    have h1 := mem_ball.1 hp.1.2
    have h2 := mem_ball.1 hq.1.2
    calc ‖d‖ = dist (e q) (e p) := (dist_eq_norm _ _).symm
      _ ≤ dist (e q) (e z) + dist (e p) (e z) := dist_triangle_right _ _ _
      _ < 2 * δ := by linarith
  have hd8 : ‖d‖ < R / 4 := lt_of_lt_of_le hd (by linarith [min_le_left (R / 8) (1 / (4 * (|C| + 1)))])
  have hd0 : d.1 = 0 := by
    show (e q).1 - (e p).1 = 0
    rw [hfst q hq.1.1, hfst p hp.1.1, show P.height q = 0 from hq.2,
      show P.height p = 0 from hp.2, sub_zero]
  have hsupp : tsupport f ⊆ ball (e z) R := f.tsupport_eq.subset.trans
    (closedBall_subset_ball (by show R / 2 < R; linarith))
  have hstays : ∀ v ∈ tsupport f, ∀ r ∈ Icc (0 : ℝ) 1, v + r • d ∈ ball (e z) R := by
    intro v hv r hr
    have hv' := mem_closedBall.1 (f.tsupport_eq.subset hv)
    have hv'' : dist v (e z) ≤ R / 2 := hv'
    have hrd : ‖r • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    rw [mem_ball]
    calc dist (v + r • d) (e z) ≤ dist (v + r • d) v + dist v (e z) := dist_triangle _ _ _
      _ ≤ ‖d‖ + R / 2 := add_le_add (by rw [dist_self_add_left]; exact hrd) hv''
      _ < R := by linarith
  have H : IsChartShift e f d := by
    refine ⟨he, he', f.contDiff, fun v => ⟨f.nonneg, f.le_one⟩, f.hasCompactSupport,
      hsupp.trans hball, fun v hv r hr => hball (hstays v hv r hr), fun v => ?_⟩
    have h1 := (fderiv ℝ f v).le_opNorm d
    have h2 : ‖fderiv ℝ f v‖ * ‖d‖ ≤ |C| * (2 * δ) :=
      mul_le_mul ((hC v).trans (le_abs_self C)) hd.le (norm_nonneg _) (abs_nonneg C)
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (fderiv ℝ f v d)]
  have hsrc : ∀ x ∈ e.symm '' tsupport f, x ∈ e.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact e.map_target (hball (hsupp hv))
  have hh : ∀ t x, P.height (chartShift e f d t x) = P.height x := fun t x => by
    by_cases hx : x ∈ e.source
    · obtain ⟨hs', he''⟩ := H.map_mem_source hx t
      rw [← hfst _ hs', he'', ← hfst x hx]
      simp [hd0]
    · rw [chartShift, if_neg hx]
  have hoff : ∀ x ∈ P.rim φ, x ∉ e.symm '' tsupport f := fun x hx hK =>
    disjoint_left.1 hdisj (hsrc x hK) hx
  refine ⟨fun y => s (chartShift e f d 1 y), hs.isFingerMove_shift hφ.contMDiff_im H hh
    (fun x hx => (hoff x hx.2 hx.1).elim) (fun t x hx hK => (hoff x hx hK).elim)
    (fun x hx hK => (hoff x hx hK).elim) fun y b => ?_, ?_⟩
  · rintro ⟨w, hw, hwb⟩
    obtain ⟨x, hxw, hx⟩ := H.exists_preimage 1 w
    refine ⟨x, ?_, by rw [hxw]; exact hwb⟩
    rcases hx with rfl | ⟨hxs, hws, r, hr, hxsupp, hr'⟩
    · exact hw
    · have hwF := connectedComponentIn_subset _ _ hw
      have hxE : x ∈ P.edge := (hh 1 x).symm.trans ((congrArg P.height hxw).trans hwF.1)
      have hxF : x ∈ P.edge \ P.rim φ := ⟨hxE, fun h => disjoint_left.1 hdisj hxs h⟩
      rw [connectedComponentIn_eq hw, ← hcomp x ⟨hxs, hxE⟩ (hsupp hxsupp) w ⟨hws, hwF.1⟩
        (hr'.symm ▸ hstays _ hxsupp r hr)]
      exact mem_connectedComponentIn hxF
  · show s (chartShift e f d 1 p) = s q
    have h1 : f (e p) = 1 := f.one_of_mem_closedBall
      (mem_closedBall.2 ((mem_ball.1 hp.1.2).le.trans (by
        show δ ≤ R / 4; linarith [min_le_left (R / 8) (1 / (4 * (|C| + 1)))])))
    rw [chartShift, if_pos hp.1.1, h1, Real.smoothTransition.one, mul_one, one_smul,
      add_sub_cancel, e.left_inv hq.1.1]

/-- **Moving a sign off the rim.** If in the component of `y` in the edge off the rim the sign `s`
is somewhere opposite to `a`, a move that changes nothing near the rim makes it so at `y`. -/
theorem IsCrossingSign.exists_move_neg (hφ : P.IsSheet φ) {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    {y : N} {a : ℝ} (h : ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, a * s w < 0) :
    ∃ s', P.IsFingerMove φ ∅ s s' ∧ a * s' y < 0 := by
  obtain ⟨w, hw, hwa⟩ := h
  set F := P.edge \ P.rim φ
  have hy : y ∈ F := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
  let Reach : N → Prop := fun p => ∃ s', P.IsFingerMove φ ∅ s s' ∧ a * s' p < 0
  have key : ∀ p ∈ connectedComponentIn F y, ∀ q ∈ connectedComponentIn F y, Reach p → Reach q :=
    fun p hp q hq => isPreconnected_connectedComponentIn.induction₂'
      (fun p q => Reach p → Reach q)
      (fun z hz => by
        obtain ⟨O, hO, hO'⟩ := eventually_exists_move hφ (connectedComponentIn_subset _ _ hz)
        have hzO : z ∈ O ∩ P.edge := ⟨mem_of_mem_nhds hO, (connectedComponentIn_subset _ _ hz).1⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with q hq hqF
        have hqO : q ∈ O ∩ P.edge := ⟨hq, (connectedComponentIn_subset _ _ hqF).1⟩
        constructor <;> rintro ⟨s₁, h₁, hn⟩
        · obtain ⟨s₂, h₂, he⟩ := hO' q hqO z hzO s₁ h₁.isCrossingSign
          exact ⟨s₂, (h₁.trans h₂).mono (by simp), by rw [he]; exact hn⟩
        · obtain ⟨s₂, h₂, he⟩ := hO' z hzO q hqO s₁ h₁.isCrossingSign
          exact ⟨s₂, (h₁.trans h₂).mono (by simp), by rw [he]; exact hn⟩)
      (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) hp hq
  exact key w hw y (mem_connectedComponentIn hy) ⟨s, hs.isFingerMove_refl hφ.contMDiff_im, hwa⟩

end Canon.Sutured.Piece
