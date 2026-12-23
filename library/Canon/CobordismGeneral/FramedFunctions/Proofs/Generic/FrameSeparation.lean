import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.SmallCriticalClusters
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Map
import Canon.Lemmas.CobordismGeneral.Sites.FrameCoords
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Critical points separated by the frame

The frame, read in finitely many coordinates, gives at each point a linear map sending it to the
coordinate vectors.  A member is separated at a precision and a scale when, at its critical points
closer than the scale, these maps differ by less than the precision and see the difference of the
points by more than twice the precision, and the frame is short for the precision.  This is open in
the parameter and holds for a family at a small precision and scale.  So it is kept by a small
deformation to small clusters, on each of which the maps near these are injective at the critical
points and send the frame near the coordinate vectors.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsSeparatedAt`: separation at a parameter.

## Main results

* `CobordismGeneral.FramedFunctions.isOpen_setOf_isSeparatedAt`: separation is open.
* `CobordismGeneral.FramedFunctions.exists_isSeparatedAt`: a family is separated.
-/

open CategoryTheory Simplicial Set Filter Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow.Generic (atParam IsChartBound exists_isChartBound)
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (frameCoords frameCoords_combination continuousAt_frameCoords)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}

/-- Where the differential of a family of maps is seen by a linear map by more than twice `c`, so
are, by maps near it, the differences of values at near points over near parameters. -/
theorem exists_ball_forall_two_mul_lt {T F G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P] {g : T × P → F} {O : Set (T × P)}
    (hO : IsOpen O) (hg : IsSmoothAlongFibres g O) {y : T × P} (hy : y ∈ O) (L₀ : F →L[ℝ] G)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ u ≠ 0, 2 * c * ‖fibreDeriv g y u‖ < ‖L₀ (fibreDeriv g y u)‖) :
    ∃ r > 0, ∃ V ∈ 𝓝 y.2, ∃ ε > 0, ∀ L ∈ ball L₀ ε, ∀ t ∈ V, ∀ e₁ ∈ ball y.1 r, ∀ e₂ ∈ ball y.1 r,
      e₁ ≠ e₂ → 2 * c * ‖g (e₂, t) - g (e₁, t)‖ < ‖L (g (e₂, t) - g (e₁, t))‖ := by
  set D := fibreDeriv g y with hD
  obtain ⟨μ, hμ, hμu⟩ : ∃ μ > 0, ∀ u ∈ sphere (0 : T) 1, μ ≤ ‖L₀ (D u)‖ - 2 * c * ‖D u‖ :=
    (isCompact_sphere (0 : T) 1).exists_forall_le' (by fun_prop) fun u hu ↦
      sub_pos.2 (h u fun h0 ↦ by simp [h0] at hu)
  have hlow : ∀ w : T, μ * ‖w‖ ≤ ‖L₀ (D w)‖ - 2 * c * ‖D w‖ := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h := hμu (‖w‖⁻¹ • w) (by simp [norm_smul, hw])
      simp only [map_smul, norm_smul, norm_inv, norm_norm] at h
      calc μ * ‖w‖ ≤ (‖w‖⁻¹ * ‖L₀ (D w)‖ - 2 * c * (‖w‖⁻¹ * ‖D w‖)) * ‖w‖ := by gcongr
        _ = _ := by field_simp
  have hBpos : 0 < ‖D‖ + ‖L₀‖ + 1 + 2 * c := by positivity
  obtain ⟨ε, hε, hε1, hεB⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ε * (‖D‖ + ‖L₀‖ + 1 + 2 * c) < μ :=
    ⟨min 1 (μ / (2 * (‖D‖ + ‖L₀‖ + 1 + 2 * c))), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hBpos.le).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith)⟩
  have hopen : IsOpen (O ∩ fibreDeriv g ⁻¹' ball D ε) :=
    (hg.fibreDeriv hO).continuousOn.isOpen_inter_preimage hO isOpen_ball
  obtain ⟨U₁, V₁, hU₁, hV₁, hy₁, hs₁, hsub⟩ :=
    isOpen_prod_iff.1 hopen y.1 y.2 ⟨hy, mem_ball_self hε⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU₁ _ hy₁
  refine ⟨r, hr, V₁, hV₁.mem_nhds hs₁, ε, hε, fun L hL t ht e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  have hin : ∀ e ∈ ball y.1 r, (e, t) ∈ O ∧ ‖fibreDeriv g (e, t) - D‖ ≤ ε := fun e he ↦ by
    obtain ⟨h, h'⟩ := hsub (mk_mem_prod (hrU he) ht)
    rw [mem_preimage, mem_ball, dist_eq_norm] at h'
    exact ⟨h, h'.le⟩
  have hmvt : ‖g (e₂, t) - g (e₁, t) - D (e₂ - e₁)‖ ≤ ε * ‖e₂ - e₁‖ :=
    (convex_ball y.1 r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun e ↦ g (e, t)) (f' := fun e ↦ fibreDeriv g (e, t))
      (fun e he ↦ (hg.hasFDerivAt (q := (e, t)) (hin e he).1).hasFDerivWithinAt)
      (fun e he ↦ (hin e he).2) he₁ he₂
  set w := e₂ - e₁
  set d := g (e₂, t) - g (e₁, t)
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  rw [mem_ball, dist_eq_norm] at hL
  have hLn : ‖L‖ ≤ ‖L₀‖ + 1 := by linarith [norm_le_norm_add_norm_sub' L L₀]
  have hd : ‖d‖ ≤ ‖D w‖ + ε * ‖w‖ :=
    (norm_le_norm_add_norm_sub' d (D w)).trans (by linarith)
  have e : L₀ (D w) = L d - (L - L₀) (D w) - L (d - D w) := by simp [map_sub]
  have hLd : ‖L₀ (D w)‖ ≤ ‖L d‖ + ε * (‖D‖ * ‖w‖) + (‖L₀‖ + 1) * (ε * ‖w‖) := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hL.le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hε.le)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hLn hmvt (norm_nonneg _) (by positivity))
  nlinarith [hlow w, mul_lt_mul_of_pos_right hεB hw, mul_le_mul_of_nonneg_left hd hc]

variable (R : FrameReading D)

/-- In the first `N` coordinates the frame is independent, short by the bound `ε` for the
precision `c`, and combinations of it are seen by more than twice the precision. -/
def IsFrameSeen (x : StructuredFamily (fieldStructure D) m k b) (N : ℕ) (ε c : ℝ)
    (p : x.family.total) : Prop :=
  LinearIndependent ℝ (frameVector R x N p) ∧ (∀ i, c * ‖frameVector R x N p i‖ < ε) ∧
    ∀ a : Fin n → ℝ, a ≠ 0 → 2 * c * ‖∑ i, a i • frameVector R x N p i‖ < ‖a‖

/-- The frame coordinates at a point see the difference to another by more than twice the
precision. -/
def IsSecantSeen (x : StructuredFamily (fieldStructure D) m k b) (N : ℕ) (c : ℝ)
    (p p' : x.family.total) : Prop :=
  2 * c * ‖projLinear n N p'.1.1 - projLinear n N p.1.1‖ <
    ‖frameCoords (frameVector R x N p) (projLinear n N p'.1.1 - projLinear n N p.1.1)‖

/-- At the critical points over a parameter the frame is seen, and between points closer than `δ`
its coordinates differ by less than the precision and see their difference. -/
structure IsSeparatedAt (x : StructuredFamily (fieldStructure D) m k b) (i₀ : Fin n) (N : ℕ)
    (ε c δ : ℝ) (s : TopologicalSimplex b.len) : Prop where
  /-- The frame is seen. -/
  frame_seen : ∀ p : x.family.total, p.1 ∈ criticalPoints x.family i₀ → p.1.2 = s →
    IsFrameSeen R x N ε c p
  /-- Near points have near coordinates. -/
  norm_sub_lt : ∀ p p' : x.family.total, p.1 ∈ criticalPoints x.family i₀ →
    p'.1 ∈ criticalPoints x.family i₀ → p.1.2 = s → p'.1.2 = s →
    dist (projLinear n N p.1.1) (projLinear n N p'.1.1) ≤ δ →
      ‖frameCoords (frameVector R x N p) - frameCoords (frameVector R x N p')‖ < c
  /-- The difference of near points is seen. -/
  secant_seen : ∀ p p' : x.family.total, p.1 ∈ criticalPoints x.family i₀ →
    p'.1 ∈ criticalPoints x.family i₀ → p.1.2 = s → p'.1.2 = s →
    dist (projLinear n N p.1.1) (projLinear n N p'.1.1) ≤ δ → p ≠ p' → IsSecantSeen R x N c p p'

/-- Separation of a member of a pullback is separation of the member. -/
theorem isSeparatedAt_atParam (x : StructuredFamily (fieldStructure D) m k b) (i₀ : Fin n)
    (ε c δ : ℝ) (s : TopologicalSimplex b.len) (t : TopologicalSimplex 0) :
    IsSeparatedAt R (atParam x s) i₀ N ε c δ t ↔ IsSeparatedAt R x i₀ N ε c δ s := by
  have hpc := CobordismLow.Stage.isPiece_pullField 0 x
    (ContinuousMap.const (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) s)
  let down : (atParam x s).family.total → x.family.total :=
    fun q ↦ ⟨(q.1.1, s), hpc.mem_total q.1 q.2⟩
  have hfv : ∀ q, frameVector R (atParam x s) N q = frameVector R x N (down q) := fun q ↦
    funext fun i ↦ congrArg (fun v ↦ projLinear n N (R.frame v i)) (hpc.value_eq q.1 q.2)
  have hcrit : ∀ {q : (atParam x s).family.total}, q.1.2 = t →
      (q.1 ∈ criticalPoints (atParam x s).family i₀ ↔ (down q).1 ∈ criticalPoints x.family i₀) :=
    fun {q} hq ↦ by
      have h := Set.ext_iff.1 (criticalSlice_atParam x i₀ s t) q.1.1
      rw [show q.1 = (q.1.1, t) from Prod.ext rfl hq]
      exact h
  have hup : ∀ p : x.family.total, p.1.2 = s →
      ∃ q : (atParam x s).family.total, q.1.2 = t ∧ down q = p := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    refine ⟨⟨(p.1.1, t), ?_⟩, rfl, Subtype.ext (Prod.ext rfl hp.symm)⟩
    have hfib := CobordismLow.DimensionOne.fibre_total_pullFamily
      (ContinuousMap.const (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) s) x.family t
    exact (Set.ext_iff.1 hfib p.1.1).2 (hp ▸ p.2)
  have hinj : ∀ {q q' : (atParam x s).family.total}, q.1.2 = t → q'.1.2 = t → down q = down q' →
      q = q' := fun {q q'} hq hq' h ↦
    Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.1) h) (hq.trans hq'.symm))
  constructor
  · refine fun h ↦ ⟨fun p hp hps ↦ ?_, fun p p' hp hp' hps hps' hd ↦ ?_,
      fun p p' hp hp' hps hps' hd hne ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hup p hps
      simpa only [IsFrameSeen, hfv] using h.frame_seen q ((hcrit hq).2 hp) hq
    all_goals obtain ⟨q, hq, rfl⟩ := hup p hps; obtain ⟨q', hq', rfl⟩ := hup p' hps'
    · simpa only [hfv] using h.norm_sub_lt q q' ((hcrit hq).2 hp) ((hcrit hq').2 hp') hq hq' hd
    · simpa only [IsSecantSeen, hfv] using
        h.secant_seen q q' ((hcrit hq).2 hp) ((hcrit hq').2 hp') hq hq' hd
        fun he ↦ hne (congrArg down he)
  · refine fun h ↦ ⟨fun q hp hq ↦ ?_, fun q q' hp hp' hq hq' hd ↦ ?_,
      fun q q' hp hp' hq hq' hd hne ↦ ?_⟩
    · simpa only [IsFrameSeen, hfv] using h.frame_seen (down q) ((hcrit hq).1 hp) rfl
    · simpa only [hfv] using
        h.norm_sub_lt (down q) (down q') ((hcrit hq).1 hp) ((hcrit hq').1 hp') rfl rfl hd
    · simpa only [IsSecantSeen, hfv] using
        h.secant_seen (down q) (down q') ((hcrit hq).1 hp) ((hcrit hq').1 hp') rfl rfl hd
          fun he ↦ hne (hinj hq hq' he)

variable (x : StructuredFamily (fieldStructure D) m k b) {ε c δ : ℝ}

/-- The frame coordinates are continuous where the frame is independent. -/
theorem continuousAt_frameCoords_frameVector {p : x.family.total}
    (hp : LinearIndependent ℝ (frameVector R x N p)) :
    ContinuousAt (fun q : x.family.total ↦ frameCoords (frameVector R x N q)) p :=
  (continuousAt_frameCoords hp).comp
    (f := fun q : x.family.total ↦ frameVector R x N q)
    (continuous_pi fun i ↦ continuous_frameVector i).continuousAt

/-- Where the frame is seen, differences of near points of a member are seen. -/
theorem exists_nhds_forall_isSecantSeen (hc : 0 ≤ c) (p : x.family.total)
    (hp : IsFrameSeen R x N ε c p) :
    ∃ X ∈ 𝓝 p, ∀ p₁ ∈ X, ∀ p₂ ∈ X, p₁.1.2 = p₂.1.2 → p₁ ≠ p₂ → IsSecantSeen R x N c p₁ p₂ := by
  obtain ⟨M, hM⟩ := exists_isChartBound x.family
  let pr : x.family.total → Coords n M × TopologicalSimplex b.len :=
    fun q ↦ (projLinear n M q.1.1, q.1.2)
  have hpr : Continuous pr :=
    ((projLinear n M).continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd
  have hincl : ∀ q, inclPoint M (pr q) = q.1 := fun q ↦ inclPoint_projLinear (hM.zero q.1 q.2)
  have hprS : ∀ q, pr q ∈ inclPoint M ⁻¹' x.family.total := fun q ↦ by
    rw [mem_preimage, hincl]
    exact q.2
  let Φ : Coords n M →L[ℝ] Coords n N := (projLinear n N).comp (inclLinear n M)
  have hΦ : ∀ q, projLinear n N q.1.1 = Φ (pr q).1 := fun q ↦
    congrArg (projLinear n N) (congrArg Prod.fst ((hincl q).symm.trans (inclPoint_eq (pr q))))
  let T := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, (pr p).2) ∈ inclPoint M ⁻¹' x.family.total} (pr p).1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : Coords n M →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hM.total.exists_graph (p := pr p) (hprS p) rfl π hπ
  obtain ⟨hy₀, -⟩ := huniq _ hpW (hprS p)
  set y₀ : T × TopologicalSimplex b.len := (π (pr p).1, (pr p).2)
  have hpp : (⟨inclPoint M (pr p), hprS p⟩ : x.family.total) = p := Subtype.ext (hincl p)
  have hfv : ∀ i, Φ (frameVector R x M p i) = frameVector R x N p i := fun i ↦ by
    have h := inclLinear_frameVector (R := R) hM (q := pr p) (hprS p) i
    rw [hpp] at h
    exact congrArg (projLinear n N) h
  have hg : IsSmoothAlongFibres (fun y ↦ Φ (sec y)) O := hsec.comp_left Φ
  have hd : fibreDeriv (fun y ↦ Φ (sec y)) y₀ = Φ.comp (fibreDeriv sec y₀) :=
    (Φ.hasFDerivAt.comp y₀.1 (hsec.hasFDerivAt hy₀)).fderiv
  obtain ⟨r, hr, V, hV, η, hη, hgood⟩ := exists_ball_forall_two_mul_lt hO hg hy₀
    (frameCoords (frameVector R x N p)) hc fun u hu ↦ by
      have hmem : fibreDeriv sec y₀ u ∈
          Submodule.span ℝ (range (frameVector R x M ⟨_, hprS p⟩)) := by
        refine (span_frameVector hM (hprS p)).ge ?_
        exact (span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hpW (hprS p)).ge
          (LinearMap.mem_range_self _ u)
      rw [hpp, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨a, ha⟩ := hmem
      have hne : a ≠ 0 := by
        rintro rfl
        refine hu ?_
        have h := hsec.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
          (fun z hz ↦ (hval z hz).2) hy₀ u
        rw [← show (0 : Coords n M) = fibreDeriv sec y₀ u by simpa using ha, map_zero] at h
        exact h.symm
      rw [hd, ContinuousLinearMap.comp_apply, ← ha, map_sum,
        Finset.sum_congr rfl fun i _ ↦ (map_smul Φ (a i) _).trans (congrArg (a i • ·) (hfv i))]
      rw [frameCoords_combination hp.1]
      exact hp.2.2 a hne
  let proj : x.family.total → T × TopologicalSimplex b.len := fun q ↦ (π (pr q).1, (pr q).2)
  have hproj : Continuous proj := (π.continuous.comp hpr.fst).prodMk hpr.snd
  refine ⟨pr ⁻¹' W ∩ proj ⁻¹' (ball y₀.1 r ×ˢ V) ∩
    (fun q ↦ frameCoords (frameVector R x N q)) ⁻¹' ball (frameCoords (frameVector R x N p)) η,
    inter_mem (inter_mem ((hW.preimage hpr).mem_nhds hpW)
      (hproj.continuousAt.preimage_mem_nhds
        (prod_mem_nhds (ball_mem_nhds _ hr) hV : ball y₀.1 r ×ˢ V ∈ 𝓝 (y₀.1, y₀.2))))
      ((continuousAt_frameCoords_frameVector R x hp.1).preimage_mem_nhds (ball_mem_nhds _ hη)),
    fun p₁ h₁ p₂ h₂ hs hne ↦ ?_⟩
  obtain ⟨⟨hW₁, hb₁, hV₁⟩, hA₁⟩ := h₁
  obtain ⟨⟨hW₂, hb₂, -⟩, -⟩ := h₂
  have e₁ : sec (π (pr p₁).1, p₁.1.2) = (pr p₁).1 := (huniq _ hW₁ (hprS p₁)).2
  have e₂ : sec (π (pr p₂).1, p₁.1.2) = (pr p₂).1 := hs ▸ (huniq _ hW₂ (hprS p₂)).2
  have h := hgood _ hA₁ _ hV₁ _ hb₁ _ hb₂ fun he ↦ hne (Subtype.ext (by
    rw [← hincl p₁, ← hincl p₂,
      show pr p₁ = pr p₂ from Prod.ext (e₁.symm.trans
        ((congrArg (fun e ↦ sec (e, p₁.1.2)) he).trans e₂)) hs]))
  rw [show (pr p₁).2 = p₁.1.2 from rfl, e₁, e₂, ← hΦ, ← hΦ] at h
  exact h

/-- The frame is seen at an open set of points. -/
theorem isOpen_setOf_isFrameSeen : IsOpen {p | IsFrameSeen R x N ε c p} := by
  have hv : Continuous fun q : x.family.total ↦ frameVector R x N q :=
    continuous_pi fun i ↦ continuous_frameVector i
  have hu : Continuous fun z : (Fin n → ℝ) × x.family.total ↦
      ∑ i, z.1 i • frameVector R x N z.2 i :=
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).smul
      ((continuous_frameVector i).comp continuous_snd)
  simp only [IsFrameSeen, ofPred_and, ofPred_forall]
  refine (isOpen_setOfPred_linearIndependent.preimage hv).inter
    ((isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (continuous_const.mul ((continuous_apply i).comp hv).norm) continuous_const).inter ?_)
  simp only [← ofPred_forall]
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  have hall := (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun (q : x.family.total) (a : Fin n → ℝ) ↦
      2 * c * ‖∑ i, a i • frameVector R x N q i‖ < ‖a‖) (x₀ := p) fun a ha ↦ by
      refine Tendsto.eventually (Continuous.tendsto (continuous_snd.prodMk continuous_fst) (p, a))
        ((isOpen_lt (continuous_const.mul hu.norm) continuous_fst.norm).eventually_mem
          (x := (a, p)) ?_)
      exact hp a fun h0 ↦ by simp [h0] at ha
  refine hall.mono fun q hq a ha ↦ ?_
  have h₁ := hq (‖a‖⁻¹ • a) (by simp [norm_smul, ha])
  rw [show ∑ i, (‖a‖⁻¹ • a) i • frameVector R x N q i =
    ‖a‖⁻¹ • ∑ i, a i • frameVector R x N q i by simp [Finset.smul_sum, smul_smul],
    norm_smul, norm_smul, mul_left_comm] at h₁
  exact lt_of_mul_lt_mul_left h₁ (norm_nonneg _)

/-- At a pair the frame coordinates at the first point are continuous where it is independent. -/
theorem continuousAt_frameCoords_fst {z : x.family.total × x.family.total}
    (hz : LinearIndependent ℝ (frameVector R x N z.1)) :
    ContinuousAt (fun w : x.family.total × x.family.total ↦ frameCoords (frameVector R x N w.1))
      z :=
  ContinuousAt.comp (g := fun q : x.family.total ↦ frameCoords (frameVector R x N q))
    (f := Prod.fst) (continuousAt_frameCoords_frameVector R x hz) continuousAt_fst

/-- Pairs of points of one member with far coordinates of the frame. -/
def farPairs (N : ℕ) (c : ℝ) : Set (x.family.total × x.family.total) :=
  {z | z.1.1.2 = z.2.1.2 ∧
    c ≤ ‖frameCoords (frameVector R x N z.1) - frameCoords (frameVector R x N z.2)‖}

/-- Pairs of distinct points of one member with unseen difference. -/
def unseenPairs (N : ℕ) (c : ℝ) : Set (x.family.total × x.family.total) :=
  {z | z.1.1.2 = z.2.1.2 ∧ z.1 ≠ z.2 ∧ ¬ IsSecantSeen R x N c z.1 z.2}

/-- A limit of pairs with far coordinates is one where the frame is seen at both. -/
theorem mem_closure_farPairs {p p' : x.family.total}
    (h : (p, p') ∈ closure (farPairs R x N c)) (hp : IsFrameSeen R x N ε c p)
    (hp' : IsFrameSeen R x N ε c p') : (p, p') ∈ farPairs R x N c := by
  refine ⟨closure_minimal (fun z hz ↦ hz.1)
    (isClosed_eq (continuous_subtype_val.snd.comp continuous_fst)
      (continuous_subtype_val.snd.comp continuous_snd)) h, ?_⟩
  have hf : ContinuousAt (fun z : x.family.total × x.family.total ↦
      ‖frameCoords (frameVector R x N z.1) - frameCoords (frameVector R x N z.2)‖) (p, p') :=
    ((continuousAt_frameCoords_fst R x (z := (p, p')) hp.1).sub
      (ContinuousAt.comp (g := fun q : x.family.total ↦ frameCoords (frameVector R x N q))
        (f := Prod.snd) (x := (p, p')) (continuousAt_frameCoords_frameVector R x hp'.1)
        continuousAt_snd)).norm
  simpa using hf.continuousWithinAt.mem_closure h (t := Ici c) fun z hz ↦ hz.2

/-- A limit of pairs with unseen difference is one where the frame is seen. -/
theorem mem_closure_unseenPairs (hc : 0 ≤ c) {p p' : x.family.total}
    (h : (p, p') ∈ closure (unseenPairs R x N c)) (hp : IsFrameSeen R x N ε c p) :
    (p, p') ∈ unseenPairs R x N c := by
  have hs : p.1.2 = p'.1.2 := closure_minimal (fun z hz ↦ hz.1)
    (isClosed_eq (continuous_subtype_val.snd.comp continuous_fst)
      (continuous_subtype_val.snd.comp continuous_snd)) h
  refine ⟨hs, fun he ↦ ?_, fun hlt ↦ ?_⟩
  · obtain rfl : p = p' := he
    obtain ⟨X, hX, hXX⟩ := exists_nhds_forall_isSecantSeen R x hc p hp
    obtain ⟨⟨q, q'⟩, ⟨hq, hq'⟩, hs', hne, hle⟩ :=
      mem_closure_iff_nhds.1 h _ (prod_mem_nhds hX hX)
    exact hle (hXX q hq q' hq' hs' hne)
  · have hP : Continuous fun q : x.family.total ↦ projLinear n N q.1.1 :=
      (projLinear n N).continuous.comp continuous_subtype_val.fst
    have hd : Continuous fun z : x.family.total × x.family.total ↦
        projLinear n N z.2.1.1 - projLinear n N z.1.1.1 :=
      (hP.comp continuous_snd).sub (hP.comp continuous_fst)
    have hf : ContinuousAt (fun z : x.family.total × x.family.total ↦
        2 * c * ‖projLinear n N z.2.1.1 - projLinear n N z.1.1.1‖ -
          ‖frameCoords (frameVector R x N z.1) (projLinear n N z.2.1.1 - projLinear n N z.1.1.1)‖)
        (p, p') :=
      (continuousAt_const.mul hd.continuousAt.norm).sub
        ((continuousAt_frameCoords_fst R x (z := (p, p')) hp.1).clm_apply hd.continuousAt).norm
    have hge := hf.continuousWithinAt.mem_closure h (t := Ici 0) fun z hz ↦
      sub_nonneg.2 (not_lt.1 hz.2.2)
    rw [closure_Ici, mem_Ici, sub_nonneg] at hge
    exact hge.not_gt hlt

variable (i₀ : Fin n)

/-- The critical points of a family are compact among its points. -/
theorem isCompact_preimage_criticalPoints (hi₀ : ∀ i, i ≤ i₀) :
    IsCompact (Subtype.val ⁻¹' criticalPoints x.family i₀ : Set x.family.total) :=
  Topology.IsInducing.subtypeVal.isCompact_iff.2 (by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 fun p hp ↦ hp.1]
    exact isCompact_criticalPoints x.family hi₀)

/-- Pairs of critical points closer than a scale are a closed set of pairs. -/
theorem isCompact_nearPairs (hi₀ : ∀ i, i ≤ i₀) (δ : ℝ) :
    IsCompact ((Subtype.val ⁻¹' criticalPoints x.family i₀ : Set x.family.total) ×ˢ
      (Subtype.val ⁻¹' criticalPoints x.family i₀ : Set x.family.total) ∩
        {z | dist (projLinear n N z.1.1.1) (projLinear n N z.2.1.1) ≤ δ}) :=
  ((isCompact_preimage_criticalPoints x i₀ hi₀).prod
    (isCompact_preimage_criticalPoints x i₀ hi₀)).inter_right (isClosed_le
      ((((projLinear n N).continuous.comp continuous_subtype_val.fst).comp continuous_fst).dist
        (((projLinear n N).continuous.comp continuous_subtype_val.fst).comp continuous_snd))
      continuous_const)

/-- **Separation is open.** -/
theorem isOpen_setOf_isSeparatedAt (hi₀ : ∀ i, i ≤ i₀) (hc : 0 ≤ c) :
    IsOpen {s | IsSeparatedAt R x i₀ N ε c δ s} := by
  set K : Set x.family.total := Subtype.val ⁻¹' criticalPoints x.family i₀
  let near : Set (x.family.total × x.family.total) :=
    K ×ˢ K ∩ {z | dist (projLinear n N z.1.1.1) (projLinear n N z.2.1.1) ≤ δ}
  let D₁ : Set x.family.total := K ∩ {p | ¬ IsFrameSeen R x N ε c p}
  let D₂ : Set (x.family.total × x.family.total) := near ∩ closure (farPairs R x N c)
  let D₃ : Set (x.family.total × x.family.total) := near ∩ closure (unseenPairs R x N c)
  have hs : Continuous fun q : x.family.total ↦ q.1.2 := continuous_subtype_val.snd
  have hnear : IsCompact near := isCompact_nearPairs x i₀ hi₀ δ
  have h₁ : IsCompact D₁ := (isCompact_preimage_criticalPoints x i₀ hi₀).inter_right
    (isOpen_setOf_isFrameSeen R x).isClosed_compl
  have he : {s | IsSeparatedAt R x i₀ N ε c δ s} = ((fun q ↦ q.1.2) '' D₁ ∪
      (fun z ↦ z.1.1.2) '' D₂ ∪ (fun z ↦ z.1.1.2) '' D₃)ᶜ := by
    ext s
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun p hp hps ↦ ?_, fun p p' hp hp' hps hps' hd ↦ ?_,
      fun p p' hp hp' hps hps' hd hne ↦ ?_⟩⟩
    · rintro ((⟨p, ⟨hp, hle⟩, rfl⟩ | ⟨⟨p, p'⟩, ⟨⟨hpK, hd⟩, hcl⟩, rfl⟩) |
        ⟨⟨p, p'⟩, ⟨⟨hpK, hd⟩, hcl⟩, rfl⟩)
      · exact hle (h.frame_seen p hp rfl)
      · have hpp : p.1.2 = p'.1.2 := closure_minimal (fun z hz ↦ hz.1)
          (isClosed_eq (hs.comp continuous_fst) (hs.comp continuous_snd)) hcl
        obtain ⟨-, hle⟩ := mem_closure_farPairs R x hcl (h.frame_seen p hpK.1 rfl)
          (h.frame_seen p' hpK.2 hpp.symm)
        exact (h.norm_sub_lt p p' hpK.1 hpK.2 rfl hpp.symm hd).not_ge hle
      · obtain ⟨hpp, hne, hle⟩ := mem_closure_unseenPairs R x hc hcl (h.frame_seen p hpK.1 rfl)
        exact hle (h.secant_seen p p' hpK.1 hpK.2 rfl hpp.symm hd hne)
    · exact by_contra fun hle ↦ h (.inl (.inl ⟨p, ⟨hp, hle⟩, hps⟩))
    · exact lt_of_not_ge fun hle ↦ h (.inl (.inr ⟨(p, p'),
        ⟨⟨⟨hp, hp'⟩, hd⟩, subset_closure ⟨hps.trans hps'.symm, hle⟩⟩, hps⟩))
    · exact by_contra fun hle ↦ h (.inr ⟨(p, p'),
        ⟨⟨⟨hp, hp'⟩, hd⟩, subset_closure ⟨hps.trans hps'.symm, hne, hle⟩⟩, hps⟩)
  rw [he]
  exact (((h₁.image hs).union ((hnear.inter_right isClosed_closure).image
    (hs.comp continuous_fst))).union ((hnear.inter_right isClosed_closure).image
      (hs.comp continuous_fst))).isClosed.isOpen_compl

/-- **A family is separated** at some precision and scale, with any bound on its frame. -/
theorem exists_isSeparatedAt (hN : IsChartBound x.family N) (hi₀ : ∀ i, i ≤ i₀) (hε : 0 < ε) :
    ∃ c > 0, ∃ δ > 0, ∀ s, IsSeparatedAt R x i₀ N ε c δ s := by
  set K : Set x.family.total := Subtype.val ⁻¹' criticalPoints x.family i₀
  have hK := isCompact_preimage_criticalPoints x i₀ hi₀
  have hincl : ∀ q : x.family.total, inclPoint N (projLinear n N q.1.1, q.1.2) = q.1 :=
    fun q ↦ inclPoint_projLinear (hN.zero q.1 q.2)
  have hP : Continuous fun q : x.family.total ↦ projLinear n N q.1.1 :=
    (projLinear n N).continuous.comp continuous_subtype_val.fst
  -- the frame is short and seen at small precision
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : x.family.total ↦ frameVector R x N q)
    (continuous_pi fun i ↦ continuous_frameVector i).continuousOn
  obtain ⟨c, hc, hc₁, hc₂⟩ : ∃ c > (0 : ℝ), c * (|B| + 1) ≤ ε ∧ 2 * c * (n * (|B| + 1)) < 1 := by
    refine ⟨min (ε / (|B| + 1)) (1 / (2 * (n * (|B| + 1)) + 1)), by positivity,
      (le_div_iff₀ (by positivity)).1 (min_le_left _ _), ?_⟩
    calc 2 * min (ε / (|B| + 1)) (1 / (2 * (n * (|B| + 1)) + 1)) * (n * (|B| + 1))
        ≤ 2 * (1 / (2 * (n * (|B| + 1)) + 1)) * (n * (|B| + 1)) := by
          gcongr
          exact min_le_right _ _
      _ < 1 := by
          rw [mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
          linarith
  have hframe : ∀ p ∈ K, IsFrameSeen R x N ε c p := fun p hp ↦ by
    have hb : ∀ i, ‖frameVector R x N p i‖ ≤ |B| := fun i ↦
      (norm_le_pi_norm _ i).trans ((hB p hp).trans (le_abs_self B))
    refine ⟨?_, fun i ↦ ?_, fun a ha ↦ ?_⟩
    · have hli := linearIndependent_frameVector (R := R) hN
        (q := (projLinear n N p.1.1, p.1.2)) (by rw [hincl]; exact p.2)
      have e : (⟨inclPoint N (projLinear n N p.1.1, p.1.2), by rw [hincl]; exact p.2⟩ :
          x.family.total) = p := Subtype.ext (hincl p)
      rwa [e] at hli
    · nlinarith [hb i, norm_nonneg (frameVector R x N p i)]
    · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
      have hu : ‖∑ i, a i • frameVector R x N p i‖ ≤ n * (‖a‖ * |B|) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖a‖ * |B|)
          fun i _ ↦ ?_).trans (by simp))
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm a i) (hb i) (norm_nonneg _) (norm_nonneg _)
      calc 2 * c * ‖∑ i, a i • frameVector R x N p i‖ ≤ 2 * c * (n * (‖a‖ * |B|)) := by gcongr
        _ ≤ 2 * c * (n * (|B| + 1)) * ‖a‖ := by
            nlinarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)) ha'.le]
        _ < 1 * ‖a‖ := by gcongr
        _ = ‖a‖ := one_mul _
  -- the scale
  let Bad : Set (x.family.total × x.family.total) :=
    K ×ˢ K ∩ (closure (farPairs R x N c) ∪ closure (unseenPairs R x N c))
  have hBad : IsCompact Bad :=
    (hK.prod hK).inter_right (isClosed_closure.union isClosed_closure)
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ > 0, ∀ z ∈ Bad,
      δ ≤ dist (projLinear n N z.1.1.1) (projLinear n N z.2.1.1) := by
    refine hBad.exists_forall_le'
      ((hP.comp continuous_fst).dist (hP.comp continuous_snd)).continuousOn
      fun ⟨p, p'⟩ ⟨hpK, h⟩ ↦ dist_pos.2 fun he ↦ ?_
    have hpe : p.1.2 = p'.1.2 → p = p' := fun hs ↦ Subtype.ext
      ((hincl p).symm.trans ((congrArg (inclPoint N) (Prod.ext he hs)).trans (hincl p')))
    rcases h with hcl | hcl
    · obtain ⟨hs, hle⟩ := mem_closure_farPairs R x hcl (hframe p hpK.1) (hframe p' hpK.2)
      obtain rfl := hpe hs
      simp only [sub_self, norm_zero] at hle
      exact hc.not_ge hle
    · obtain ⟨hs, hne, -⟩ := mem_closure_unseenPairs R x hc.le hcl (hframe p hpK.1)
      exact hne (hpe hs)
  refine ⟨c, hc, δ / 2, half_pos hδ, fun s ↦ ⟨fun p hp _ ↦ hframe p hp,
    fun p p' hp hp' hps hps' hd ↦ lt_of_not_ge fun hle ↦ ?_,
    fun p p' hp hp' hps hps' hd hne ↦ by_contra fun hle ↦ ?_⟩⟩
  · have := hδB (p, p') ⟨⟨hp, hp'⟩, .inl (subset_closure ⟨hps.trans hps'.symm, hle⟩)⟩
    linarith
  · have := hδB (p, p') ⟨⟨hp, hp'⟩, .inr (subset_closure ⟨hps.trans hps'.symm, hne, hle⟩)⟩
    linarith

end CobordismGeneral.FramedFunctions
