/-
The node step.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Assembly
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedStageMaps
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist
import Canon.Lemmas.DiscEmbedding.Tower.NodeLevel
import Canon.Lemmas.DiscEmbedding.Tower.NodeRoot
import Canon.Lemmas.DiscEmbedding.Tower.NodeTop
import Canon.Lemmas.DiscEmbedding.Tower.NodeComponent
import Canon.Lemmas.DiscEmbedding.HandleModel.CollarModels
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.NodePiece
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RoundExists

/-!
# The node step

In a node state three rounds stand on the circle, the last storey with null caps. Below the
sockets of the first stage of the third storey they have thin models, which together are the
model of a block with any number of chambers; what stands on the sockets are the parts of the
children, which one squeeze carries into small balls. The first two storeys keep below the levels
a state on the circle.

## Main results

* `DiscEmbedding.isNodeStep`: an oriented four-manifold has node steps.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)
open StageEmbedding (stageFibre)

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

/-- The kinds of the stages of three rounds leave no chambers. -/
theorem foldl_next_rounds {n m k : ℕ} (hm : 2 * k ≤ m) :
    (List.replicate n StageKind.bing ++ StageKind.whitehead ::
      (List.replicate m StageKind.bing ++ [StageKind.whitehead])).foldl (fun a K => K.next a) k
      = 0 := by
  have hb : ∀ n a : ℕ, (List.replicate n StageKind.bing).foldl (fun a K => K.next a) a = a - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      rw [List.replicate_succ, List.foldl_cons, ih]
      simp only [StageKind.next]
      omega
  rw [List.foldl_append, List.foldl_cons, List.foldl_append, hb, hb]
  simp only [List.foldl_cons, List.foldl_nil, StageKind.next]
  omega

/-- The radius after the shrink increases with the radius. -/
theorem strictMonoOn_handleShrinkFactor_mul {R T : ℝ} (hR : 0 < R) (hT : R ≤ T) :
    StrictMonoOn (fun s => handleShrinkFactor R T s * s) (Ici 0) := by
  have hd : (0 : ℝ) < 2 * T - R := by linarith
  have h1 : StrictMonoOn (fun s => handleShrinkFactor R T s * s) (Icc 0 (R / 2)) :=
    fun a ha b hb hab => by
      simp only [handleShrinkFactor_of_le hR hT ha.2, handleShrinkFactor_of_le hR hT hb.2]
      exact mul_lt_mul_of_pos_left hab (inv_pos.2 hR)
  have h2 : StrictMonoOn (fun s => handleShrinkFactor R T s * s) (Ici (R / 2)) :=
    fun a ha b hb hab => by
      simp only [handleShrinkFactor_mul_of_ge hR (mem_Ici.1 ha),
        handleShrinkFactor_mul_of_ge hR (mem_Ici.1 hb)]
      gcongr
  rw [← Icc_union_Ici_eq_Ici (by linarith : (0 : ℝ) ≤ R / 2)]
  exact h1.union h2 (isGreatest_Icc (by linarith)) isLeast_Ici

/-- Up to the top radius the radius after the shrink is at most one. -/
theorem handleShrinkFactor_mul_mem_Icc {R T s : ℝ} (hR : 0 < R) (hT : R ≤ T) (hs : s ∈ Icc 0 T) :
    handleShrinkFactor R T s * s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (handleShrinkFactor_pos hR hT s).le hs.1, ?_⟩
  refine ((strictMonoOn_handleShrinkFactor_mul hR hT).monotoneOn hs.1
    (hs.1.trans hs.2) hs.2).trans_eq ?_
  rw [handleShrinkFactor_mul_of_ge hR (by linarith), div_eq_one_iff_eq (by linarith)]
  ring

/-- The radius after the shrink depends continuously on the radius. -/
theorem continuous_handleShrinkFactor_mul {R T : ℝ} (hR : 0 < R) :
    Continuous fun s => handleShrinkFactor R T s * s :=
  (((continuous_const.div (continuous_const.max continuous_id)
    fun _ => (lt_max_of_lt_left (half_pos hR)).ne').const_add _).div_const _).mul continuous_id

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- A reading of the edge of a long handle after the shrink is a radial reading at the level. -/
theorem socketReading_handleShrink_edgePoint {C : ℂ × ℂ → M}
    (hC : IsTube (𝓡∂ 4) circlePeriods C) {R T : ℝ} (η σ ν s : ℝ) (w : ℂ) :
    socketReading C η σ ν (handleShrink R T (edgePoint s w)) =
      stateCollar C 1 s σ ((η * (handleShrinkFactor R T ‖w‖ * ‖w‖) / ‖w‖) • stageFibre ν w) := by
  rw [socketReading, stateCollar,
    show (handleShrink R T (edgePoint s w)).1 = (edgePoint s w).1 from rfl, 
    hC.apply_arg s (a := (edgePoint s w).1) rfl]
  rcases eq_or_ne w 0 with rfl | h
  · simp [handleShrink, edgePoint, stageFibre, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · have h' : η * (handleShrinkFactor R T ‖w‖ * ‖w‖) / ‖w‖ = η * handleShrinkFactor R T ‖w‖ := by
      field_simp
    rw [h']
    simp [handleShrink, edgePoint, stageFibre, mul_assoc, mul_left_comm]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The box about the level twice a small one lies in the thin tube, on the positive side. -/
theorem exists_of_mem_levelBox {C : ℂ × ℂ → M} {η δ : ℝ} (hη : η ∈ Ioo 0 (δ / 3)) {y : M}
    (hy : y ∈ levelBox C (5 * η / 4) (2 * η) (η / 2)) :
    ∃ p : ℂ × ℂ, y = C p ∧ |p.1.im| ≤ δ ∧ ‖p.2‖ ≤ δ ∧ 0 < p.2.re := by
  obtain ⟨⟨s, ρ, u⟩, ⟨-, hρ, hu⟩, rfl⟩ := hy
  obtain ⟨h0, h3⟩ := hη
  rw [mem_closedBall_zero_iff] at hu
  simp only [mem_Icc] at hρ
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp only [one_mul]
    exact (Complex.abs_re_le_norm u).trans (hu.trans (by linarith))
  · refine le_of_lt (lt_of_lt_of_le ?_ (by linarith : 3 * η ≤ δ))
    refine (sq_lt_sq₀ (norm_nonneg _) (by linarith)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [one_mul]
    have h1 : ρ * ρ ≤ (5 / 2 * η) * (5 / 2 * η) := mul_self_le_mul_self (by linarith) (by linarith)
    have h2 : u.im * u.im ≤ (5 / 4 * η) * (5 / 4 * η) := by
      nlinarith [sq_abs u.im, Complex.abs_im_le_norm u, abs_nonneg u.im]
    nlinarith
  · show 0 < ρ
    linarith

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- A point of a block that avoids the boxes about its children is below the children: children
come to their levels within the boxes. -/
theorem mem_blockLow_of_notMem_levelBox {k : ℕ} {B : Block Unit k} (H : B.Handles) {R T b : ℝ}
    (hR : 0 < R) (hT : R ≤ T) {ψ : ℂ × ℂ → M} {sock : B.Child → ℂ × ℂ → M}
    {η ν : B.Child → ℝ} (hη : ∀ c, 0 < η c) (hν : ∀ c, |ν c| = 1)
    (hψ : ∀ c (s : ℝ) (w : ℂ), ‖w‖ ≤ T → ψ (longMap R (H.map c) (edgePoint s w)) =
      stateCollar (sock c) 1 s (2 * η c)
        ((η c * (handleShrinkFactor R T ‖w‖ * ‖w‖) / ‖w‖) • stageFibre (ν c) w))
    {z : ℂ × ℂ} (hz : z ∈ blockDom R T H.map) (h1 : ‖z.1‖ < 1) (h2 : ‖z.2‖ < b)
    (hb : ∀ c, ψ z ∉ levelBox (sock c) (5 * η c / 4) (2 * η c) (η c / 2)) :
    z ∈ blockLow R b H.map := by
  refine ⟨⟨h1, h2⟩, fun hc => ?_⟩
  obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hc
  rcases (show ‖w.1‖ ≤ 1 from hw).lt_or_eq with hw' | hw'
  · exact hz.2 (mem_iUnion.2 ⟨c, w, hw', rfl⟩)
  · have hwT : ‖w.2‖ ≤ T := (lt_or_ge ‖w.2‖ R).elim (fun h => h.le.trans hT) fun h =>
      (((H.isHandleMap c).isLong hR).norm_eq hw'.le h).symm.trans_le hz.1.2
    obtain ⟨s, hs⟩ := exists_edgePoint_eq (⟨hw', hwT⟩ : w ∈ edge T)
    refine hb c ?_
    rw [← hs, hψ c s w.2 hwT]
    refine mem_levelBox (by simp; linarith [hη c]) ?_
    have h01 := handleShrinkFactor_mul_mem_Icc hR hT ⟨norm_nonneg w.2, hwT⟩
    rw [norm_smul, norm_stageFibre (hν c), Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (hη c).le h01.1) (norm_nonneg _))]
    rcases eq_or_ne w.2 0 with h | h
    · simp [h]; linarith [hη c]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
      nlinarith [h01.2, hη c]

variable [IsManifold (𝓡∂ 4) ∞ M]

/-- A framed circle is positive for one of the orientations. -/
theorem exists_orientation_preservesAt (o : Manifold.Orientation (𝓡∂ 4) M) {C : ℂ × ℂ → M}
    (hC : IsTube (𝓡∂ 4) circlePeriods C)
    (ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))) :
    ∃ o₁ : Manifold.Orientation (𝓡∂ 4) M,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o₁ (C ∘ collarSwap) 0 := by
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν) o
    (f := C ∘ collarSwap) (x := 0) (by
      rw [mfderiv_comp 0 (hC.contMDiff.mdifferentiableAt (by simp))
        collarSwap.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, collarSwap.fderiv]
      exact (hC.bijective_mfderiv _).comp collarSwap.bijective) with h | h
  exacts [⟨o, h⟩, ⟨-o, h⟩]

variable [T2Space M] [SecondCountableTopology M]

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Near the edge a collar lies in any open set holding the edge. -/
theorem exists_collar_subset {C : ℂ × ℂ → M} (hC : IsTube (𝓡∂ 4) circlePeriods C) {η ν t : ℝ}
    {N : Set M} (hN : IsOpen N)
    (h : ∀ (s : ℝ) (w : ℂ), ‖w‖ ≤ t → stateCollar C η s 0 (stageFibre ν w) ∈ N) :
    ∃ ρ₀ > (0 : ℝ), ∀ (s ρ : ℝ) (w : ℂ), ρ ∈ Ioc 0 ρ₀ → ‖w‖ ≤ t →
      stateCollar C η s ρ (stageFibre ν w) ∈ N := by
  set G : ℝ × (ℝ × ℂ) → M := fun q => stateCollar C η q.2.1 q.1 (stageFibre ν q.2.2)
  have hG : Continuous G := by
    refine (continuous_stateCollar hC η).comp (f := fun q : ℝ × (ℝ × ℂ) =>
      (q.2.1, q.1, stageFibre ν q.2.2)) ?_
    simp only [stageFibre, Complex.mk_eq_add_mul_I]
    fun_prop
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod (isCompact_closedBall 0 t)) (hG.isOpen_preimage _ hN)
    (s := {(0 : ℝ)}) (t := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) t) (by
      rintro ⟨ρ, s, w⟩ ⟨rfl : ρ = 0, -, hw⟩
      exact h s w (mem_closedBall_zero_iff.1 hw))
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  refine ⟨ρ₀ / 2, half_pos hρ₀, fun s ρ w hρ hw => ?_⟩
  have hm : (ρ, Int.fract s, w) ∈ G ⁻¹' N := huv ⟨hsub (mem_ball_zero_iff.2 (by
      rw [Real.norm_of_nonneg hρ.1.le]; linarith [hρ.2])),
    hv ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, mem_closedBall_zero_iff.2 hw⟩⟩
  have hper : stateCollar C η s ρ (stageFibre ν w) =
      stateCollar C η (Int.fract s) ρ (stageFibre ν w) :=
    (hC.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨-⌊s⌋, by
      simp [Complex.ext_iff]⟩⟩
  rw [hper]
  exact hm

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- The open discs of the caps of the upper storey of a round lie above it, off its body. -/
theorem Round.cap_subset {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n m : ℕ}
    (R : Round (𝓡∂ 4) X C n m) : ∀ d ∈ R.upperCaps, ∀ i,
      (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 ⊆
        ((𝓡∂ 4).interior M \ R.top) \ storeyBody R.upperCaps R.upperBody := fun d hd i => by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨d.2.mem_interior i (x, 0) ⟨ball_subset_ball one_le_two hx,
    mem_ball_self d.2.radius_pos⟩, R.upper.toFun_cap_notMem d hd i x hx⟩,
    fun h => h.2 (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩)⟩


/-- **The node step.** -/
theorem isNodeStep (o : Manifold.Orientation (𝓡∂ 4) M) : IsNodeStep M := by
  have hstage : ∀ {X : Set M} {ι : Type} [Finite ι] (T : TubedDiscs (𝓡∂ 4) M ι)
      (C : ι → ℂ × ℂ → M), T.StagesAttachedTo X → (∀ k, IsTube (𝓡∂ 4) circlePeriods (C k)) →
      (∀ k, T.HasCollar k (C k)) →
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) → HasStageMaps T C :=
    fun T C _ hC hcol _ => T.hasStageMaps hC hcol
  have hkink : ∀ {ι : Type} {D : PlumbedDiscs (𝓡∂ 4) M ι} (P : D.CornerPlan), D.IsBalancedSelf →
      ∀ (i : ι) (C : ℂ × ℂ → M), IsTube (𝓡∂ 4) circlePeriods C → D.HasCollar i C → ∀ w > (0 : ℝ),
      (∀ pq ∈ D.pairs, IsTube (𝓡∂ 4) circlePeriods (P.circle w pq)) →
      HasChildModels StageKind.whitehead (fun _ _ => True) (fun _ : Unit => C)
        (fun k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} => P.circle w k.1)
        (D.disc i ∪ ⋃ k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i}, P.fin k.1) :=
    fun P hD i C hC hcol w hw htube => P.hasChildModels_cap hD i hC hcol hw htube
  intro v β Y hY hYi hs k 𝒰 h𝒰
  have hR := cellRadius_pos v
  have hT := (cellRadius_lt_topRadius v).le
  have htop : 0 ≤ topRadius v := hR.le.trans hT
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  obtain ⟨Y₀, hY₀Y, hY₀, hY₀c, hs₀⟩ := hs.exists_component htop hY
  suffices h : ∃ P : BlockPiece M k, P.IsExtension v β Y₀ 𝒰 ∧
      (∀ c, IsNodeState (topRadius v) (P.attach v c) (P.room c)) ∧
      ∀ t < bottomRadius v, IsNodeState t β (P.lowRoom v) by
    obtain ⟨P, hP, hc, hl⟩ := h
    exact ⟨P, { hP with
      mapsTo_room := hP.mapsTo_room.mono_right hY₀Y
      region_subset := fun c => (hP.region_subset c).trans hY₀Y }, hc, hl⟩
  have hYi₀ : Y₀ ⊆ (𝓡∂ 4).interior M := hY₀Y.trans hYi
  obtain ⟨C, η, ν, hη, hν, hCt, hedge, hbox, n, P₀, S₀, hn, hS₀, hnull₀⟩ := hs₀
  have hC : ∀ u, IsTube (𝓡∂ 4) circlePeriods (C u) := fun _ => hCt
  have hint : (𝓡∂ 4).interior M \ Y₀ᶜ = Y₀ := by rw [sdiff_compl, inter_eq_right.2 hYi₀]
  -- one circle is positive for one of the orientations
  obtain ⟨o₁, hpos₀⟩ := exists_orientation_preservesAt o hCt
    (Module.finBasis ℝ (ℂ × ℂ)).orientation
  have hpos : ∀ u, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ)
      (Module.finBasis ℝ (ℂ × ℂ)).orientation).PreservesAt o₁ (C u ∘ collarSwap) 0 := fun _ => hpos₀
  -- the three rounds
  obtain ⟨R₁, -, hpos₁, -⟩ :=
    exists_round hY₀.isClosed_compl (hint.symm ▸ hY₀c) hC hpos hn hS₀ hnull₀ (le_max_left 6 (2 * k))
  have := R₁.finite_index
  obtain ⟨R₂, -, hpos₂, -⟩ := exists_round (R₁.isClosed_top hY₀.isClosed_compl) R₁.isPathConnected
    R₁.isTube_circle hpos₁ (le_max_left 6 (2 * k)) R₁.upper R₁.null (show 6 ≤ 7 by norm_num)
  have := R₂.finite_index
  obtain ⟨R₃, -⟩ := exists_round (R₂.isClosed_top (R₁.isClosed_top hY₀.isClosed_compl))
    R₂.isPathConnected R₂.isTube_circle hpos₂ (show 6 ≤ 7 by norm_num) R₂.upper R₂.null le_rfl
  have := R₃.finite_index
  obtain ⟨Z, hZ, hZd, hZeq⟩ := R₃.exists_isHung R₃.upper R₃.null R₃.cap_subset
  have hZi : ∀ s, s.1 ∈ R₃.caps → Z s ⊆ (𝓡∂ 4).interior M := fun s hs y hy => by
    rcases hZeq.subset (mem_iUnion₂.2 ⟨s, hs, hy⟩) with h | h
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      exact R₃.fins_subset_interior d hd
    · exact R₃.upper.subset_interior h
  -- the sockets and the models
  obtain ⟨μ, _, sock, full, δ, hδ, hsock, -, hoff, hapart, hstrip, huniq, hfacts, K₃, hK₃, hK₃d,
    hK₃X, hK₃col, -, hmod₃⟩ := R₃.storey.exists_nodeTop hstage
      (R₂.isClosed_top (R₁.isClosed_top hY₀.isClosed_compl)) R₂.isTube_circle hZ hZi hZd
  let part : ℝ → μ → Set M := fun ε c => trimPart (sock c) (full c) ε
  have hcirc : ∀ c, ∀ σ ∈ Icc 0 δ, ∀ s : ℝ,
      shiftCircle (sock c) σ ((s : ℂ), 0) ∈ part σ c := fun c σ hσ s => by
    refine ⟨by simpa [shiftCircle] using hstrip c σ hσ s, ?_⟩
    rintro ⟨⟨a, b⟩, ⟨-, hb⟩, he⟩
    have := ((hsock c).eq_iff _ _).1 (he.trans (by rfl))
    have hre := congrArg Complex.re this.1
    simp at hre
    linarith [hb.2]
  have hEnd : IsSigmaClosed (NodeLeaves sock part δ) :=
    isSigmaClosed_nodeLeaves hsock fun c ε hε => by
      refine ⟨by simpa using hstrip c δ (right_mem_Icc.2 hδ.le) 0, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨-, hb⟩, he⟩
      have := congrArg Complex.re (((hsock c).eq_iff _ _).1 he).1
      simp at this
      linarith [hb.2, hε.2]
  obtain ⟨K₂, hK₂, hK₂d, hK₂X, hK₂col, hK₂eq, hmod₂⟩ := R₂.exists_thinModels
    (isSigmaClosed_hasLastModels hEnd) hstage hkink R₁.isTube_circle hK₃ hK₃d hK₃X hK₃col hmod₃
  obtain ⟨K₁, hK₁, -, hK₁X, hK₁col, hK₁eq, hmod₁⟩ := R₁.exists_thinModels
    (isSigmaClosed_hasLastModels hEnd) hstage hkink hC hK₂ hK₂d hK₂X hK₂col hmod₂
  have hK₁Y : K₁ () \ range (fun s : ℝ => C () ((s : ℂ), 0)) ⊆ Y₀ := fun y hy => by
    by_contra h
    exact hy.2 ((hK₁X ()).subset ⟨hy.1, h⟩)
  obtain ⟨B, H, ψ, α, U, Q, hψc, hψi, hψedge, hψY, hψchild, hψnear, hcover, hUsub,
      f, ηl, νl, hfinj, hleaf, hQ⟩ := exists_block_of_hasThinModels (foldl_next_rounds
    (le_max_right 6 (2 * k))) hR hT hCt hη hν hY₀ (fun s w hw => (hedge s w hw).2) hbox
    (hK₁ ()) hK₁Y (hK₁col ()) (hmod₁ ())
  have hpt : ∀ c, ηl c ∈ Ioo 0 (δ / 3) := fun c => (hleaf c).1
  have hlev : ∀ c, 2 * ηl c ∈ Ioo (0 : ℝ) δ := fun c =>
    ⟨by linarith [(hpt c).1], by linarith [(hpt c).1, (hpt c).2]⟩
  let core := R₁.top ∪ R₂.body
  have hcore : core ⊆ R₂.top := subset_union_left
  have htopY : R₂.topᶜ ⊆ Y₀ := fun y hy => by
    by_contra h
    exact hy (Or.inl (Or.inl (Or.inl (Or.inl h))))
  let rad : B.Child → ℝ := fun c => 5 * ηl c / 4
  let wid : B.Child → ℝ := fun c => ηl c / 2
  -- points of a box
  have hboxpt : ∀ c, ∀ y ∈ levelBox (sock (f c)) (rad c) (2 * ηl c) (wid c),
      ∃ p : ℂ × ℂ, y = sock (f c) p ∧ |p.1.im| ≤ δ ∧ ‖p.2‖ ≤ δ ∧ 0 < p.2.re :=
    fun c y hy => exists_of_mem_levelBox (hpt c) hy
  have hboxsub : ∀ c, levelBox (sock (f c)) (rad c) (2 * ηl c) (wid c) ⊆ Y₀ \ core := by
    intro c y hy
    obtain ⟨p, rfl, h1, h2, h3⟩ := hboxpt c y hy
    exact ⟨htopY (huniq _ p h1 h2 h3).1, fun h => (huniq _ p h1 h2 h3).1 (hcore h)⟩
  have hcoreclosed : IsClosed core :=
    (R₁.isClosed_top hY₀.isClosed_compl).union R₂.storey.isCompact.isClosed
  have hchildpt : ∀ c (s : ℝ) (w : ℂ), ‖w‖ ≤ topRadius v →
      ψ (longMap (cellRadius v) (H.map c) (edgePoint s w)) = stateCollar (sock (f c)) 1 s
        (2 * ηl c) ((ηl c * (handleShrinkFactor (cellRadius v) (topRadius v) ‖w‖ * ‖w‖) / ‖w‖) •
          stageFibre (νl c) w) := fun c s w hw => by
    have hm : handleShrink (cellRadius v) (topRadius v) (edgePoint s w) ∈ handleEdge :=
      ⟨mapsTo_handleShrink hR hT (edgePoint_mem hw).1.le hw, (edgePoint_mem (t := ‖w‖) le_rfl).1⟩
    exact ((hψchild c (edgePoint_mem hw)).trans ((hleaf c).2.2.1 hm)).trans
      (socketReading_handleShrink_edgePoint (hsock _) _ _ _ _ _)
  -- what is below the levels
  have hlow : ∀ z ∈ blockDom (cellRadius v) (topRadius v) H.map, ‖z.1‖ < 1 →
      ‖z.2‖ < bottomRadius v →
      (∀ c, ψ z ∉ levelBox (sock (f c)) (rad c) (2 * ηl c) (wid c)) →
      z ∈ blockLow (cellRadius v) (bottomRadius v) H.map :=
    fun z => mem_blockLow_of_notMem_levelBox H hR hT (fun c => (hpt c).1)
      (fun c => (hleaf c).2.1) hchildpt
  refine NodeModel.exists_piece
    { block := B
      handles := H
      map := ψ
      core := core
      part := fun c => part (2 * ηl c) (f c)
      circle := fun c => sock (f c)
      sign := νl
      level := fun c => 2 * ηl c
      width := wid
      radius := rad
      profile := fun c s => ηl c * (handleShrinkFactor (cellRadius v) (topRadius v) s * s)
      width_pos := fun c => half_pos (hpt c).1
      radius_pos := fun c => by simp only [rad]; linarith [(hpt c).1]
      continuousOn_profile := fun c =>
        ((continuous_handleShrinkFactor_mul hR).const_mul _).continuousOn
      strictMonoOn_profile := fun c a ha b hb hab => mul_lt_mul_of_pos_left
        (strictMonoOn_handleShrinkFactor_mul hR hT ha.1 hb.1 hab) (hpt c).1
      profile_zero := fun c => by simp
      profile_top := fun c => by
        have := (handleShrinkFactor_mul_mem_Icc hR hT ⟨htop, le_rfl⟩).2
        simp only [rad]
        nlinarith [(hpt c).1]
      isTube_circle := fun c => hsock _
      abs_sign := fun c => (hleaf c).2.1
      isOpen_diff_core := hY₀.sdiff hcoreclosed
      continuousOn := hψc
      injOn := hψi
      eqOn_edge := fun z hz => by
        obtain ⟨s, hs⟩ := exists_edgePoint_eq hz
        have he : (edgePoint s z.2).1 = z.1 := congrArg Prod.fst hs
        rw [hψedge hz]
        conv_rhs => rw [← hs, (hedge s z.2 hz.2).1]
        exact hCt.apply_arg s (he.symm.trans rfl) _ _
      edge_notMem := fun z hz => by
        obtain ⟨s, hs⟩ := exists_edgePoint_eq hz
        rw [← hs, (hedge s z.2 hz.2).1]
        exact (hedge s z.2 hz.2).2
      mapsTo := hψY
      map_child := hchildpt
      box_subset := hboxsub
      disjoint_box := fun c d hcd => disjoint_left.2 fun y hy hy' => hcd (hfinj (by
        obtain ⟨p, rfl, h1, h2, h3⟩ := hboxpt c y hy
        obtain ⟨q, hq, h1', h2', h3'⟩ := hboxpt d _ hy'
        exact ((huniq _ p h1 h2 h3).2 _).2 q h1' h2' h3' hq))
      part_inter_box := fun c d y hy => by
        obtain ⟨p, rfl, h1, h2, h3⟩ := hboxpt d y hy.2
        obtain ⟨-, h4, h5⟩ := ((huniq _ p h1 h2 h3).2 _).1 hy.1.1
        refine ⟨(p.1.re, p.2.re), ?_⟩
        simp only [stateCollar_one, Complex.zero_re, Complex.zero_im]
        rw [show (⟨p.1.re, 0⟩ : ℂ) = p.1 from Complex.ext rfl h4.symm,
          show (⟨p.2.re, 0⟩ : ℂ) = p.2 from Complex.ext rfl h5.symm]
      upper_notMem := fun c s ρ u hu hρ hm => by
        have h := (hleaf c).2.2.2.1 s ρ u
          ⟨hρ.1, hρ.2.trans (by simp only [wid]; linarith [(hpt c).1])⟩
          (hu.trans (by simp only [rad]; linarith [(hpt c).1]))
        exact (hUsub h).2 hm
      part_subset := fun c y hy =>
        have h := disjoint_left.1 (hoff _ _ (hlev c)) hy
        ⟨htopY h, fun hc => h (hcore hc)⟩
      levelCircle_subset := fun c => by
        rintro _ ⟨s, rfl⟩
        exact hcirc _ _ ⟨(hlev c).1.le, (hlev c).2.le⟩ s
      part_inter_map := fun c y hy => by
        by_contra h
        exact (hUsub ((hleaf c).2.2.2.2 ⟨hy.1, h⟩)).2 hy.2
      disjoint_part := fun c d hcd => hapart _ _ (hfinj.ne hcd) _ (hlev c) _ (hlev d)
      loopNullPiece := fun c => (hfacts _ _ (hlev c)).2.2.1 _ (hY₀.sdiff hcoreclosed)
        (sdiff_subset.trans hYi₀) (fun y hy => ⟨htopY fun h => hy.1.2 (Or.inl (Or.inl h)),
          fun h => hy.1.2 (Or.inl (Or.inl (hcore h)))⟩) fun y hy =>
          have h := disjoint_left.1 (hoff _ _ (hlev c)) hy
          ⟨htopY h, fun hc => h (hcore hc)⟩
      isGraphCollapsible := fun c => (hfacts _ _ (hlev c)).2.1
      child_state := fun c R hR' hRY hsub hdis =>
        (hfacts _ _ (hlev c)).2.2.2 R hR' (hRY.trans hYi₀) hsub hdis
      low_state := ?_ } hYi₀ ⟨h𝒰.1, hY₀Y.trans h𝒰.2⟩
  intro t ht R hR' hRY hcoreR ⟨N, hN, hedgeN, hNR⟩
  let boxes := ⋃ c, levelBox (sock (f c)) (rad c) (2 * ηl c) (wid c)
  have ht' : t ≤ topRadius v := ht.le.trans (bottomRadius_lt_topRadius v).le
  obtain ⟨ρ₁, hρ₁, hnear⟩ := hψnear t (bottomRadius v) ht (bottomRadius_lt_topRadius v).le
  obtain ⟨ρ₂, hρ₂, hin⟩ := exists_collar_subset hCt (t := t) (η := η) (ν := ν)
    (hN.sdiff (isClosed_iUnion_of_finite fun c => (isCompact_levelBox (hsock (f c)) (rad c)
      (2 * ηl c) (wid c)).isClosed)) fun s w hw =>
    ⟨hedgeN ⟨edgePoint s w, edgePoint_mem (hw.trans ht'), (hedge s w (hw.trans ht')).1⟩,
      fun hb => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 hb
        exact (hedge s w (hw.trans ht')).2 (hboxsub c hc).1⟩
  refine ⟨C, η, ν, hη, hν, hCt, fun s w hw => ⟨(hedge s w (hw.trans ht')).1,
      fun h => (hedge s w (hw.trans ht')).2 (hRY h)⟩,
    ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun s ρ w hρ hw => ?_⟩, ?_⟩
  · obtain ⟨z, ⟨hz, hz1, hz2⟩, hze⟩ := hnear s ρ w ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩ hw
    obtain ⟨hyN, hyb⟩ := hin s ρ w ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩ hw
    rw [← hze] at hyN hyb ⊢
    exact hNR ⟨⟨z, hlow z hz hz1 hz2 fun c hc => hyb (mem_iUnion.2 ⟨c, hc⟩), rfl⟩, hyN⟩
  · refine R₁.hasNullCaps hn hC R₂.storey hR' (hRY.trans hYi₀)
      (disjoint_left.2 fun y hy hy' => hy' (hRY hy)) fun y ⟨hy, hyX⟩ => ?_
    have hyY : y ∈ Y₀ := not_not.1 hyX
    have hycore : y ∈ core := by
      rcases hy with (hy | hy) | hy
      exacts [Or.inl (Or.inl (Or.inr hy)), Or.inl (Or.inr hy), Or.inr hy]
    have hyK : y ∈ K₁ () := by
      have hy' : y ∈ ⋃ u, K₁ u := by
        rw [hK₁eq]
        rcases hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr (hK₂eq.superset (Or.inl (Or.inl hy)))
      obtain ⟨u, hu⟩ := mem_iUnion.1 hy'
      exact hu
    rcases hcover ⟨hyK, fun hc => ((hK₁X ()).superset hc).2 hyY⟩ with ⟨z, ⟨hz, hz1, hz2⟩, hze⟩ | hq
    · refine hcoreR ⟨hycore, z, hlow z hz hz1 ?_ fun c hc => (hboxsub c hc).2 (hze ▸ hycore), hze⟩
      linarith [cellRadius_lt v]
    · obtain ⟨c, hc⟩ := mem_iUnion.1 (hQ hq)
      exact absurd (hcore hycore) (disjoint_left.1 (hoff _ _ (hlev c)) hc)

end DiscEmbedding

end
