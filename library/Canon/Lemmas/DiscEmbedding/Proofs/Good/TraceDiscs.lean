import Canon.Lemmas.DiscEmbedding.Good.TraceDisc
import Canon.Lemmas.DiscEmbedding.Good.TraceParallels
import Canon.Lemmas.DiscEmbedding.Proofs.Good.TracePiece
import Canon.Lemmas.DiscEmbedding.Proofs.Good.TracePosition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Discs with connected traces on given framed circles

Plumbed discs leave an open set `U` only over inner parts which meet it in connected traces, also
for all small parallels. Framed circles in `U` off the discs, whose classes lie in the normal
closure of the rims of the discs, then bound further plumbed discs, each leaving its circle turned
some number of times, which again have connected traces in `U`: a planar surface in `U` is filled
with parallels of the given discs, put in general position and plumbed.

## Main results

* `DiscEmbedding.eventually_thin_tubes`: thin tubes of disjoint circles are disjoint.
* `DiscEmbedding.exists_traceDiscs_off`: the discs, for circles off the given discs.
-/

open Set Filter Function Metric Module Manifold FundamentalGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- What holds on a compact set holds on thin neighbourhoods of it. -/
theorem eventually_forall_thin_mem {X E Y : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {F : X × E → Y}
    (hF : ∀ x ∈ K, ContinuousAt F (x, 0)) {O : Set Y} (hO : IsOpen O)
    (hmem : ∀ x ∈ K, F (x, 0) ∈ O) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ v : E, ‖v‖ ≤ t → F (x, v) ∈ O := by
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ K, F (x, v) ∈ O :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      ((hF x hx).comp_of_eq continuous_swap.continuousAt (y := (x, (0 : E))) rfl).preimage_mem_nhds
        (hO.mem_nhds (hmem x hx))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [eventually_lt_nhds hr] with t ht x hx v hv
  exact hr' v (mem_ball_zero_iff.2 (hv.trans_lt ht)) x hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] {ι κ : Type*}

omit [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- The differential along the disc of a map read through a change of the plane. -/
theorem mfderiv_sheet_apply {g : ℂ × ℂ → M} {φ : ℂ → ℂ} {c x : ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (φ x, c)) (hφ : DifferentiableAt ℝ φ x)
    (u : ℂ) :
    (show EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun y => g (φ y, c)) x u) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (φ x, c) (fderiv ℝ φ x u, 0) := by
  have hd : HasFDerivAt (fun y : ℂ => (φ y, c)) ((fderiv ℝ φ x).prod 0) x :=
    hφ.hasFDerivAt.prodMk (hasFDerivAt_const c x)
  rw [show (fun y => g (φ y, c)) = g ∘ fun y : ℂ => (φ y, c) from rfl,
    mfderiv_comp x hg hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  [T2Space M] in
/-- A point of a turned collar is a point of the circle's sheet. -/
theorem turnCircle_ray (j : ℤ) (C : ℂ × ℂ → M) (s ρ : ℝ) :
    ∃ q : ℂ × ℂ, turnCircle j C (⟨s, 0⟩, ⟨ρ, 0⟩) = C q ∧ q.1 = ⟨s, 0⟩ ∧ ‖q.2‖ = |ρ| ∧
      q.2 = Complex.exp ((2 * Real.pi * (j * s) : ℝ) * Complex.I) * (ρ : ℂ) := by
  refine ⟨_, rfl, rfl, ?_, rfl⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Complex.norm_real ρ

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- Thin tubes of disjoint circles in an open set lie in it and are disjoint. -/
theorem eventually_thin_tubes [Finite κ] {U : Set M} (hU : IsOpen U) {C : κ → ℂ × ℂ → M}
    (hC : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C w))
    (hCU : ∀ w (s : ℝ), C w ((s : ℂ), 0) ∈ U)
    (hdisj : Pairwise fun w w' => ∀ s t : ℝ, C w ((s : ℂ), 0) ≠ C w' ((t : ℂ), 0)) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), (∀ w (q : ℂ × ℂ), |q.1.im| ≤ θ → ‖q.2‖ ≤ θ → C w q ∈ U) ∧
      ∀ w w' (q q' : ℂ × ℂ), w ≠ w' → |q.1.im| ≤ θ → ‖q.2‖ ≤ θ → |q'.1.im| ≤ θ →
        ‖q'.2‖ ≤ θ → C w q ≠ C w' q' := by
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hcC : ∀ w, Continuous fun p : ℝ × ℝ × ℂ => C w (⟨p.1, p.2.1⟩, p.2.2) := fun w =>
    (hC w).contMDiff.continuous.comp ((hmk.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  have hred : ∀ w (q : ℂ × ℂ), ∃ s ∈ Icc (0 : ℝ) 1, C w q = C w (⟨s, q.1.im⟩, q.2) := fun w q => by
    refine ⟨Int.fract q.1.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ((hC w).eq_iff _ _).2 ⟨rfl, ?_⟩⟩
    simp only [circlePeriods, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊q.1.re⌋, Complex.ext ?_ (by simp)⟩
    rw [Complex.sub_re, ← Int.self_sub_floor]
    simp
  have hn : ∀ {t η : ℝ} {u : ℂ}, |η| ≤ t → ‖u‖ ≤ t → ‖((η, u) : ℝ × ℂ)‖ ≤ t := fun h h' =>
    max_le h h'
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℂ, ‖p‖ ≤ t →
      C w (⟨s, p.1⟩, p.2) ∈ U :=
    eventually_all.2 fun w => eventually_forall_thin_mem isCompact_Icc
      (fun s _ => (hcC w).continuousAt) hU fun s _ => hCU w s
  have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w w', w ≠ w' → ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ p : (ℝ × ℂ) × ℝ × ℂ, ‖p‖ ≤ t →
      (C w (⟨y.1, p.1.1⟩, p.1.2), C w' (⟨y.2, p.2.1⟩, p.2.2)) ∈ (diagonal M)ᶜ :=
    eventually_all.2 fun w => eventually_all.2 fun w' => eventually_imp_distrib_left.2 fun hne =>
      eventually_forall_thin_mem (F := fun a : (ℝ × ℝ) × (ℝ × ℂ) × ℝ × ℂ =>
        (C w (⟨a.1.1, a.2.1.1⟩, a.2.1.2), C w' (⟨a.1.2, a.2.2.1⟩, a.2.2.2)))
        (isCompact_Icc.prod isCompact_Icc)
        (fun y _ => (((hcC w).comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
          ((hcC w').comp (continuous_fst.snd.prodMk continuous_snd.snd))).continuousAt)
        isClosed_diagonal.isOpen_compl fun y _ e => hdisj hne y.1 y.2 e
  filter_upwards [h3, h5] with θ a3 a5
  refine ⟨fun w q h h' => ?_, fun w w' q q' hne h h' g g' e => ?_⟩
  · obtain ⟨s, hs, he⟩ := hred w q
    exact he ▸ a3 w s hs (q.1.im, q.2) (hn h h')
  · obtain ⟨s, hs, he⟩ := hred w q
    obtain ⟨s', hs', he'⟩ := hred w' q'
    exact a5 w w' hne (s, s') ⟨hs, hs'⟩ ((q.1.im, q.2), (q'.1.im, q'.2))
      (max_le (hn h h') (hn g g')) (he.symm.trans (e.trans he'))

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- Separation of the framed circles, of the discs and of the open sets at a small size. -/
theorem exists_thin_size [Finite ι] [Finite κ] {U W : Set M} (hU : IsOpen U) (hW : IsOpen W)
    (D₀ : PlumbedDiscs (𝓡∂ 4) M ι) (hD₀ : D₀.support ⊆ W) {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ x : ℂ, 1 - δ < ‖x‖ → ‖x‖ ≤ 1 → D₀.toFun i (x, 0) ∈ U)
    {C : κ → ℂ × ℂ → M} (hC : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C w))
    (hCU : ∀ w (s : ℝ), C w ((s : ℂ), 0) ∈ U)
    (hdisj : Pairwise fun w w' => ∀ s t : ℝ, C w ((s : ℂ), 0) ≠ C w' ((t : ℂ), 0))
    (hoff : ∀ w (s : ℝ), C w ((s : ℂ), 0) ∉ D₀.support) :
    ∃ θ : ℝ, 0 < θ ∧ θ < D₀.radius ∧ θ < δ ∧
      (∀ i (x v : ℂ), ‖x‖ ≤ 1 → ‖v‖ ≤ θ → D₀.toFun i (x, v) ∈ W) ∧
      (∀ i (x v : ℂ), 1 - δ / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ θ → D₀.toFun i (x, v) ∈ U) ∧
      (∀ w (q : ℂ × ℂ), |q.1.im| ≤ θ → ‖q.2‖ ≤ θ → C w q ∈ U) ∧
      (∀ w i (q : ℂ × ℂ) (x v : ℂ), |q.1.im| ≤ θ → ‖q.2‖ ≤ θ → ‖x‖ ≤ 1 → ‖v‖ ≤ θ →
        C w q ≠ D₀.toFun i (x, v)) ∧
      ∀ w w' (q q' : ℂ × ℂ), w ≠ w' → |q.1.im| ≤ θ → ‖q.2‖ ≤ θ → |q'.1.im| ≤ θ →
        ‖q'.2‖ ≤ θ → C w q ≠ C w' q' := by
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hcC : ∀ w, Continuous fun p : ℝ × ℝ × ℂ => C w (⟨p.1, p.2.1⟩, p.2.2) := fun w =>
    (hC w).contMDiff.continuous.comp ((hmk.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  have hD : ∀ i, ∀ x : ℂ, ‖x‖ ≤ 1 → ContinuousAt (D₀.toFun i) (x, 0) := fun i x hx =>
    (D₀.contMDiffOn i).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self D₀.radius_pos⟩)
  have hred : ∀ w (q : ℂ × ℂ), ∃ s ∈ Icc (0 : ℝ) 1, C w q = C w (⟨s, q.1.im⟩, q.2) := fun w q => by
    refine ⟨Int.fract q.1.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ((hC w).eq_iff _ _).2 ⟨rfl, ?_⟩⟩
    simp only [circlePeriods, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊q.1.re⌋, Complex.ext ?_ (by simp)⟩
    rw [Complex.sub_re, ← Int.self_sub_floor]
    simp
  have hn : ∀ {t η : ℝ} {u : ℂ}, |η| ≤ t → ‖u‖ ≤ t → ‖((η, u) : ℝ × ℂ)‖ ≤ t := fun h h' =>
    max_le h h'
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ v : ℂ, ‖v‖ ≤ t →
      D₀.toFun i (x, v) ∈ W :=
    eventually_all.2 fun i => eventually_forall_thin_mem (isCompact_closedBall _ _)
      (fun x hx => hD i x (mem_closedBall_zero_iff.1 hx)) hW
      fun x hx => hD₀ (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1 \ ball 0 (1 - δ / 2), ∀ v : ℂ,
      ‖v‖ ≤ t → D₀.toFun i (x, v) ∈ U :=
    eventually_all.2 fun i => eventually_forall_thin_mem
      ((isCompact_closedBall _ _).diff isOpen_ball)
      (fun x hx => hD i x (mem_closedBall_zero_iff.1 hx.1)) hU
      fun x hx => hcollar i x
        (by linarith [not_lt.1 (mt mem_ball_zero_iff.2 hx.2)]) (mem_closedBall_zero_iff.1 hx.1)
  have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w i, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ∀ p : (ℝ × ℂ) × ℂ, ‖p‖ ≤ t →
      (C w (⟨y.1, p.1.1⟩, p.1.2), D₀.toFun i (y.2, p.2)) ∈ (diagonal M)ᶜ :=
    eventually_all.2 fun w => eventually_all.2 fun i =>
      eventually_forall_thin_mem (F := fun a : (ℝ × ℂ) × (ℝ × ℂ) × ℂ =>
        (C w (⟨a.1.1, a.2.1.1⟩, a.2.1.2), D₀.toFun i (a.1.2, a.2.2)))
        (isCompact_Icc.prod (isCompact_closedBall _ _))
        (fun y hy => ((hcC w).comp
          (continuous_fst.fst.prodMk continuous_snd.fst)).continuousAt.prodMk
          ((hD i y.2 (mem_closedBall_zero_iff.1 hy.2)).comp_of_eq
            (continuous_fst.snd.prodMk continuous_snd.snd).continuousAt rfl))
        isClosed_diagonal.isOpen_compl
        fun y hy e => hoff w y.1 (mem_iUnion.2 ⟨i, y.2, hy.2, (show _ = _ from e).symm⟩)
  have hall := h1.and (h2.and (h4.and ((eventually_thin_tubes hU hC hCU hdisj).and
    ((eventually_lt_nhds D₀.radius_pos).and (eventually_lt_nhds hδ)))))
  obtain ⟨θ, hθ, a1, a2, a4, ⟨a3, a5⟩, a6, a7⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists.imp fun _ h => And.intro h.2 h.1
  refine ⟨θ, hθ, a6, a7, fun i x v hx hv => a1 i x (mem_closedBall_zero_iff.2 hx) v hv,
    fun i x v hx hx' hv => a2 i x ⟨mem_closedBall_zero_iff.2 hx',
      fun h => by linarith [mem_ball_zero_iff.1 h]⟩ v hv,
    a3, fun w i q x v h h' hx hv e => ?_, a5⟩
  obtain ⟨s, hs, he⟩ := hred w q
  exact a4 w i (s, x) ⟨hs, mem_closedBall_zero_iff.2 hx⟩ ((q.1.im, q.2), v)
    (max_le (hn h h') hv) (he.symm.trans e)

variable {o : Orientation (𝓡∂ 4) M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {U W : Set M}

/-- **Discs with connected traces.** If plumbed discs have collars in `U` and connected traces in
it, also for small parallels, then framed circles in `U`, off the discs, whose classes are in the
normal closure of the rims bound plumbed discs, together with the given ones, which leave the
circles turned and all have connected traces in `U`. -/
theorem exists_traceDiscs_off [Finite ι] [Finite κ] (hU : IsOpen U) (hW : IsOpen W)
    (hWint : W ⊆ (𝓡∂ 4).interior M) (hUW : U ⊆ W) (D₀ : PlumbedDiscs (𝓡∂ 4) M ι)
    (hD₀ : D₀.support ⊆ W)
    (hpos₀ : ∀ i, ∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₀.radius,
      (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (D₀.toFun i) z)
    {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ x : ℂ, 1 - δ < ‖x‖ → ‖x‖ ≤ 1 → D₀.toFun i (x, 0) ∈ U)
    (htrace : ∀ i (v : ℂ), ‖v‖ < δ → IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D₀.toFun i (x, v) ∈ U})
    {C : κ → ℂ × ℂ → M} (hC : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C w))
    (hpos : ∀ w, (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C w ∘ collarSwap) 0)
    (hCU : ∀ w (s : ℝ), C w ((s : ℂ), 0) ∈ U)
    (hdisj : Pairwise fun w w' => ∀ s t : ℝ, C w ((s : ℂ), 0) ≠ C w' ((t : ℂ), 0))
    (hoff : ∀ w (s : ℝ), C w ((s : ℂ), 0) ∉ D₀.support)
    (old : ι → C(Circle, ↥U))
    (hold : ∀ i (s : ℝ), (old i (Circle.exp (2 * Real.pi * s)) : M) =
      D₀.toFun i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0))
    (new : κ → C(Circle, ↥U))
    (hnew : ∀ w (s : ℝ), (new w (Circle.exp (2 * Real.pi * s)) : M) = C w ((s : ℂ), 0))
    {y : κ → ↥U} {g : ∀ w, FundamentalGroup (↥U) (y w)}
    (hg : ∀ w, RepresentsLoop (g w) (new w))
    (hmem : ∀ w, g w ∈ Subgroup.normalClosure {a | ∃ i, RepresentsLoop a (old i)}) :
    ∃ (D : PlumbedDiscs (𝓡∂ 4) M (ι ⊕ κ)) (j : κ → ℤ), D.support ⊆ W ∧
      (∀ i (x : ℂ), D.toFun (.inl i) (x, 0) = D₀.toFun i (x, 0)) ∧
      (∃ r < (1 : ℝ), ∀ i (x v : ℂ), r ≤ ‖x‖ → D.toFun (.inl i) (x, v) = D₀.toFun i (x, v)) ∧
      (∀ w, D.HasCollar (.inr w) (turnCircle (j w) (C w))) ∧
      ∀ a, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun a (x, 0) ∈ U} := by
  classical
  have := Fintype.ofFinite κ
  set d := min δ (1 / 2)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hdδ : d ≤ δ := min_le_left _ _
  have hd1 : d ≤ 1 / 2 := min_le_right _ _
  obtain ⟨θ, hθ, hθr, hθd, hdiscW, hband, hCθ, hsep₀, hsep⟩ := exists_thin_size hU hW D₀ hD₀ hd
    (fun i x hx hx' => hcollar i x (by linarith) hx') hC hCU hdisj hoff
  have hdiscon : ∀ i, ContinuousOn (fun x => D₀.toFun i (x, 0)) (closedBall (0 : ℂ) 1) := fun i =>
    (D₀.contMDiffOn i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨closedBall_subset_ball (by norm_num) hx, mem_ball_self D₀.radius_pos⟩
  have hmk : Continuous fun t : ℝ => (⟨t, 0⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hplanar := fun w => exists_planarDisc (U := U) (q := fun i x => D₀.toFun i (x, 0)) hdiscon
    (half_pos hd) (fun i x hx hx' => hcollar i x (by linarith) hx')
    (c := fun p => C w (⟨p.1, 0⟩, ⟨p.2, 0⟩))
    ((hC w).contMDiff.continuous.comp ((hmk.comp continuous_fst).prodMk (hmk.comp continuous_snd)))
    (fun s ρ => by
      rw [show ((⟨s + 1, 0⟩ : ℂ)) = (⟨s, 0⟩ : ℂ) + 1 from Complex.ext (by simp) (by simp)]
      exact (hC w).periodic (⟨s, 0⟩, ⟨ρ, 0⟩))
    hU (hCU w) (hnew w) old hold (hg w) (hmem w)
  choose f ε₀ H' hH' h hε₀ hε₀4 hf hfC hgood hhdisj hfq hfU using hplanar
  -- heights of the parallels
  have := Fintype.ofFinite (Σ w, H' w)
  set e := Fintype.equivFin (Σ w, H' w)
  set v : (Σ w, H' w) → ℂ := fun k => ((θ / ((e k : ℕ) + 1) : ℝ) : ℂ) with hv_def
  have hv : ∀ k, ‖v k‖ ≤ θ ∧ v k ≠ 0 := fun k => by
    have hk : (1 : ℝ) ≤ (e k : ℕ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine ⟨?_, Complex.ofReal_ne_zero.2 (div_ne_zero hθ.ne' (by linarith))⟩
    rw [hv_def, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_self hθ.le hk
  have hvinj : Injective v := fun a b hab => by
    have h1 := Complex.ofReal_inj.1 hab
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 : ((e a : ℕ) : ℝ) = (e b : ℕ) := by nlinarith [mul_left_cancel₀ hθ.ne' h1]
    exact e.injective (Fin.ext (by exact_mod_cast h2))
  -- the thickened discs
  have hpiece := fun w => exists_tracePiece (o := o) (ν := ν) hU hW hWint hUW D₀ hd hθ hθr hdiscW
    hband (hC w) (hpos w) (hCθ w) (fun k => (hgood w k).1) (fun k => (hgood w k).2) (hhdisj w)
    (hf w) (hε₀ w) (hfC w) (hfq w) (hfU w) (v := fun k => v ⟨w, k⟩) fun k => (hv _).1
  choose G r ε j hr hε hεθ hε8 hG hGW hGU hGcore hGgerm using hpiece
  -- the family and its fixed parts
  set Z : κ → Set ℂ := fun w =>
    (⋃ k, (h w k).core (d / 2)) ∪ {x | 1 - ε w / 8 ≤ ‖x‖}
  have hbump : ∀ w, ∃ χ : ℂ → ℝ, χ.support = (Z w)ᶜ ∧ ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 :=
    fun w => IsOpen.exists_contDiff_support_eq (((isClosed_iUnion_of_finite fun k =>
      (hgood w k).1.isCompact_region.isClosed.inter
        (isClosed_closedBall.preimage (hgood w k).1.contDiff.continuous)).union
      (isClosed_le continuous_const continuous_norm)).isOpen_compl)
  choose χ' hχsupp hχs hχr using hbump
  have hχ0 : ∀ w x, χ' w x = 0 ↔ x ∈ Z w := fun w x => by
    have h1 : x ∈ (χ' w).support ↔ x ∉ Z w := by rw [hχsupp w]; rfl
    rw [mem_support] at h1
    exact not_iff_not.1 h1
  set F : ι ⊕ κ → ℂ × ℂ → M := Sum.elim D₀.toFun G
  set χ : ι ⊕ κ → ℂ → ℝ := Sum.elim (fun _ _ => 0) χ'
  obtain ⟨r₀, hr₀, hr₀D, hr₀r⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ D₀.radius ∧ ∀ w, r₀ ≤ r w := by
    obtain ⟨t, ⟨h1, h2⟩, h0⟩ := ((((eventually_lt_nhds D₀.radius_pos).and
      (eventually_all.2 fun w => eventually_lt_nhds (hr w))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨t, h0, h1.le, fun w => (h2 w).le⟩
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ ∀ w, η ≤ ε w / 8 := by
    obtain ⟨t, h1, h0⟩ := (((eventually_all.2 fun w => eventually_lt_nhds
      (show (0 : ℝ) < ε w / 8 by linarith [hε w])).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨t, h0, fun w => (h1 w).le⟩
  have hF : ∀ a, ∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (F a) z ∧ F a z ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (F a) z := by
    rintro (i | w) z hz
    · have hz' : z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₀.radius :=
        ⟨hz.1, ball_subset_ball hr₀D hz.2⟩
      refine ⟨isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ (D₀.bijective_mfderiv i z hz'),
        D₀.mem_interior i z hz', hpos₀ i z hz'⟩
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hz'] with z' hz''
      exact (D₀.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hz'')
    · exact hG w z ⟨hz.1, ball_subset_ball (hr₀r w) hz.2⟩
  -- marks of the fixed parts on the given discs
  set Mark : (ι ⊕ κ) → ℂ → ι × ℂ × ℂ → Prop := fun a x m =>
    (∃ i, a = .inl i ∧ m = (i, x, 0)) ∨ ∃ w k, a = .inr w ∧ x ∈ (h w k).core (d / 2) ∧
      m = ((h w k).index, (h w k).chart x, v ⟨w, k⟩)
  set V : Set ℂ := insert 0 (range v)
  have hVθ : ∀ u ∈ V, ‖u‖ < D₀.radius := by
    rintro u (rfl | ⟨k, rfl⟩)
    · simpa using D₀.radius_pos
    · exact (hv k).1.trans_lt hθr
  have hmarkinj : ∀ a x m a' x', Mark a x m → Mark a' x' m → (a, x) = (a', x') := by
    rintro a x m a' x' (⟨i, rfl, rfl⟩ | ⟨w, k, rfl, hx, rfl⟩)
      (⟨i', rfl, hm⟩ | ⟨w', k', rfl, hx', hm⟩) <;> simp only [Prod.mk.injEq] at hm
    · rw [hm.1, hm.2.1]
    · exact absurd hm.2.2.symm (hv _).2
    · exact absurd hm.2.2 (hv _).2
    · cases hvinj hm.2.2
      rw [(hgood w k).1.bijOn.injOn hx.1 hx'.1 hm.2.1]
  have hmark : ∀ a x m, ‖x‖ ≤ 1 → Mark a x m → ‖m.2.1‖ ≤ 1 ∧ m.2.2 ∈ V ∧ ‖m.2.2‖ ≤ θ ∧
      F a (x, 0) = D₀.toFun m.1 (m.2.1, m.2.2) ∧ (‖m.2.1‖ < 1 → ‖x‖ < 1) ∧
      ∃ L : ℂ →L[ℝ] ℂ, Injective L ∧ ∀ u : ℂ,
        (show EuclideanSpace ℝ (Fin 4) from
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (F a) (x, 0) (u, 0)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (D₀.toFun m.1) (m.2.1, m.2.2) (L u, 0) := by
    rintro a x m hx (⟨i, rfl, rfl⟩ | ⟨w, k, rfl, hxk, rfl⟩)
    · exact ⟨hx, mem_insert _ _, by simpa using hθ.le, rfl, id,
        ContinuousLinearMap.id ℝ ℂ, injective_id, fun u => rfl⟩
    have hyd : ((h w k).chart x, v ⟨w, k⟩) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₀.radius :=
      ⟨closedBall_subset_ball (by norm_num) ((hgood w k).1.bijOn.mapsTo hxk.1),
        mem_ball_zero_iff.2 ((hv _).1.trans_lt hθr)⟩
    have hxd : ((x : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ :=
      ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hr₀⟩
    have hx4 : x ∈ (h w k).core (d / 4) :=
      ⟨hxk.1, closedBall_subset_closedBall (by linarith) hxk.2⟩
    refine ⟨mem_closedBall_zero_iff.1 ((hgood w k).1.bijOn.mapsTo hxk.1),
      mem_insert_of_mem _ ⟨_, rfl⟩, (hv _).1, hGcore w k x hx4, fun _ => ?_,
      fderiv ℝ (h w k).chart x, ((hgood w k).1.bijective_fderiv x hxk.1).1, fun u => ?_⟩
    · linarith [mem_ball_zero_iff.1 ((hgood w k).2 hxk.1)]
    have he : (fun z => G w (id z, 0)) =ᶠ[𝓝 x]
        fun z => D₀.toFun (h w k).index ((h w k).chart z, v ⟨w, k⟩) := by
      filter_upwards [((hgood w k).1.isOpen_inter (show 1 - d / 4 ≤ 1 by linarith)).mem_nhds
        (show x ∈ (h w k).region ∩ (h w k).chart ⁻¹' ball 0 (1 - d / 4) from
          ⟨hxk.1, closedBall_subset_ball (by linarith) hxk.2⟩)] with z hz
      exact hGcore w k z ⟨hz.1, ball_subset_closedBall hz.2⟩
    have h1 := mfderiv_sheet_apply (g := G w) (φ := id) (c := 0)
      ((hF (.inr w) _ hxd).1.mdifferentiableAt (by simp)) differentiableAt_id u
    have h2 := mfderiv_sheet_apply (g := D₀.toFun (h w k).index) (φ := (h w k).chart)
      (c := v ⟨w, k⟩) (((D₀.contMDiffOn _).contMDiffAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds hyd)).mdifferentiableAt (by simp))
      (((hgood w k).1.contDiff.differentiable (by simp)) x) u
    rw [fderiv_id, ContinuousLinearMap.id_apply] at h1
    exact h1.symm.trans ((congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L u)
      he.mfderiv_eq).trans h2)
  -- the rims are apart from the rest
  have hrimeq : ∀ w x, 1 - ε w / 8 ≤ ‖x‖ → ‖x‖ ≤ 1 → ∃ s ρ : ℝ, |ρ| ≤ θ ∧
      F (.inr w) (x, 0) = turnCircle (j w) (C w) (⟨s, 0⟩, ⟨ρ, 0⟩) ∧
      x = ((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
    intro w x hx hx1
    have he : x = ((1 - (1 - ‖x‖) : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (Complex.arg x / (2 * Real.pi)) : ℝ) * Complex.I) := by
      rw [sub_sub_cancel, show 2 * Real.pi * (Complex.arg x / (2 * Real.pi)) = Complex.arg x by
        field_simp, Complex.norm_mul_exp_arg_mul_I]
    refine ⟨Complex.arg x / (2 * Real.pi), 1 - ‖x‖, ?_, ?_, he⟩
    · rw [abs_of_nonneg (by linarith)]; linarith [hεθ w, hε w]
    · show G w (x, 0) = _
      conv_lhs => rw [he]
      exact hGgerm w _ _ 0 (by linarith [hε w])
  have hapart : ∀ z ∈ Plumbing.coincidences F, χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 →
      ∃ m, Mark z.1.1 z.1.2 m := by
    rintro ⟨⟨a, x⟩, b, x'⟩ ⟨hne, hx, hx', heq⟩ ha hb
    dsimp only at hne hx hx' heq ha hb ⊢
    rcases a with i | w
    · exact ⟨_, Or.inl ⟨i, rfl, rfl⟩⟩
    rcases (hχ0 w x).1 ha with hxk | hxr
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hxk
      exact ⟨_, Or.inr ⟨w, k, rfl, hk, rfl⟩⟩
    exfalso
    obtain ⟨s, ρ, hρ, he, hxe⟩ := hrimeq w x hxr hx
    obtain ⟨q, hq, hq1, hq2, hq3⟩ := turnCircle_ray (j w) (C w) s ρ
    have hqim : |q.1.im| ≤ θ := by rw [hq1]; simpa using hθ.le
    have hoffD : ∀ m, Mark b x' m → False := fun m hm => by
      obtain ⟨h1, -, h2, h3, -⟩ := hmark b x' m hx' hm
      exact hsep₀ w _ q _ _ hqim (hq2 ▸ hρ) h1 h2
        (hq.symm.trans (he.symm.trans (heq.trans h3)))
    rcases b with i | w'
    · exact hoffD _ (Or.inl ⟨i, rfl, rfl⟩)
    rcases (hχ0 w' x').1 hb with hxk' | hxr'
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hxk'
      exact hoffD _ (Or.inr ⟨w', k, rfl, hk, rfl⟩)
    obtain ⟨s', ρ', hρ', he', hxe'⟩ := hrimeq w' x' hxr' hx'
    obtain ⟨q', hq', hq1', hq2', hq3'⟩ := turnCircle_ray (j w') (C w') s' ρ'
    have heC : C w q = C w' q' := hq.symm.trans (he.symm.trans (heq.trans (he'.trans hq')))
    rcases eq_or_ne w w' with rfl | hww
    · obtain ⟨e1, e2⟩ := ((hC w).eq_iff _ _).1 heC
      rw [hq1, hq1'] at e2
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 e2
      have hs : s' = s + n := by
        have := congrArg Complex.re hn
        simp at this
        linarith
      have hexp : ∀ m : ℤ, Complex.exp ((2 * Real.pi * (m * s') : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * (m * s) : ℝ) * Complex.I) := fun m => by
        rw [show ((2 * Real.pi * (m * s') : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (m * s) : ℝ) : ℂ) * Complex.I + ((m * n : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I) by rw [hs]; push_cast; ring,
          Complex.exp_periodic.int_mul _ _]
      rw [hq3, hq3', hexp] at e1
      have hρρ : ρ = ρ' := by
        exact_mod_cast mul_left_cancel₀ (Complex.exp_ne_zero _) e1
      refine hne (Prod.ext rfl ?_)
      show x = x'
      rw [hxe, hxe', hρρ]
      have := hexp 1
      simp only [Int.cast_one, one_mul] at this
      rw [this]
    · exact hsep w w' q q' hww hqim (hq2 ▸ hρ) (by rw [hq1']; simpa using hθ.le) (hq2' ▸ hρ') heC
  have hswap : ∀ z ∈ Plumbing.coincidences F, (z.2, z.1) ∈ Plumbing.coincidences F := fun z hz =>
    ⟨hz.1.symm, hz.2.2.1, hz.2.1, hz.2.2.2.symm⟩
  have hpar : ∀ z ∈ Plumbing.coincidences F, χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 →
      ∃ m m', Mark z.1.1 z.1.2 m ∧ Mark z.2.1 z.2.2 m' ∧
        ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2) := by
    intro z hz ha hb
    obtain ⟨m, hm⟩ := hapart z hz ha hb
    obtain ⟨m', hm'⟩ := hapart _ (hswap z hz) hb ha
    refine ⟨m, m', hm, hm', fun ⟨e1, e2, e3⟩ => hz.1 ?_⟩
    have : m = m' := Prod.ext e1 (Prod.ext e2 e3)
    exact hmarkinj _ _ m' _ _ (this ▸ hm) hm'
  -- general position
  set P : Set M := {p | ∃ i l x x', ∃ u ∈ V, ∃ u' ∈ V, ‖x‖ ≤ 1 ∧ ‖x'‖ ≤ 1 ∧
    D₀.toFun i (x, u) = p ∧ D₀.toFun l (x', u') = p ∧ ¬ (i = l ∧ x = x' ∧ u = u')}
  set R : ∀ w, H' w → Set ℂ := fun w k => (h w k).region ∩ (h w k).chart ⁻¹' ball 0 (1 - d / 2)
  set K : κ ⊕ κ → Set ℂ :=
    Sum.elim (fun _ => closedBall 0 1) fun w => closedBall 0 1 \ ⋃ k, R w k
  have hfix : ∀ z ∈ Plumbing.coincidences F, χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 →
      ‖z.1.2‖ < 1 ∧ F z.1.1 (z.1.2, 0) ∈ P ∧
      ∀ u w : ℂ, (show EuclideanSpace ℝ (Fin 4) from
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (F z.1.1) (z.1.2, 0) (u, 0)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (F z.2.1) (z.2.2, 0) (w, 0) → u = 0 ∧ w = 0 := by
    intro z hz ha hb
    obtain ⟨m, m', hm, hm', hne⟩ := hpar z hz ha hb
    obtain ⟨a1, a2, -, a4, a5, L, hL, a6⟩ := hmark _ _ m hz.2.1 hm
    obtain ⟨b1, b2, -, b4, -, L', hL', b6⟩ := hmark _ _ m' hz.2.2.1 hm'
    have he : D₀.toFun m.1 (m.2.1, m.2.2) = D₀.toFun m'.1 (m'.2.1, m'.2.2) :=
      a4.symm.trans (hz.2.2.2.trans b4)
    refine ⟨a5 (D₀.parallel_norm_lt a1 b1 (hVθ _ a2) (hVθ _ b2) he hne),
      ⟨_, _, _, _, _, a2, _, b2, a1, b1, a4.symm, b4.symm.trans hz.2.2.2.symm, hne⟩,
      fun u u' hu => ?_⟩
    obtain ⟨h1, h2⟩ := D₀.parallel_transverse a1 b1 (hVθ _ a2) (hVθ _ b2) he hne
      ((a6 u).symm.trans (hu.trans (b6 u')))
    exact ⟨hL (h1.trans (map_zero L).symm), hL' (h2.trans (map_zero L').symm)⟩
  have huniq : ∀ z ∈ Plumbing.coincidences F, ∀ z' ∈ Plumbing.coincidences F, z.1 = z'.1 →
      χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 → χ z'.2.1 z'.2.2 = 0 → z.2 = z'.2 := by
    intro z hz z' hz' he ha hb hb'
    obtain ⟨m, m₁, hm, hm₁, hne₁⟩ := hpar z hz ha hb
    obtain ⟨n, m₂, hn, hm₂, hne₂⟩ := hpar z' hz' (by rw [← he]; exact ha) hb'
    obtain ⟨a1, a2, -, a4, -⟩ := hmark _ _ m hz.2.1 hm
    obtain ⟨b1, b2, -, b4, -⟩ := hmark _ _ m₁ hz.2.2.1 hm₁
    obtain ⟨b1', b2', -, b4', -⟩ := hmark _ _ m₂ hz'.2.2.1 hm₂
    have hmn : n = m := by
      rw [← he] at hn
      rcases hm with ⟨i, hi, rfl⟩ | ⟨w, k, hw, hk, rfl⟩ <;>
        rcases hn with ⟨i', hi', rfl⟩ | ⟨w', k', hw', hk', rfl⟩
      · rw [Sum.inl.inj (hi'.symm.trans hi)]
      · exact absurd (hw'.symm.trans hi) Sum.inr_ne_inl
      · exact absurd (hi'.symm.trans hw) Sum.inl_ne_inr
      obtain rfl : w' = w := Sum.inr.inj (hw'.symm.trans hw)
      have : k' = k := by
        by_contra hne
        exact (hhdisj _ hne).le_bot ⟨hk'.1, hk.1⟩
      rw [this]
    subst hmn
    obtain ⟨e1, e2, e3⟩ := D₀.parallel_unique a1 b1 b1' (hVθ _ a2) (hVθ _ b2) (hVθ _ b2')
      (a4.symm.trans (hz.2.2.2.trans b4))
      (a4.symm.trans (by rw [he]; exact hz'.2.2.2.trans b4')) hne₁ hne₂
    exact hmarkinj _ _ m₁ _ _ hm₁ ((show m₁ = m₂ from Prod.ext e1 (Prod.ext e2 e3)) ▸ hm₂)
  obtain ⟨F', r', hF', hsame, hkeep, -⟩ := exists_transverse_push (o := o) (ν := ν) (h := F) hr₀ hF
    (χ := χ) (fun a => a.rec (fun _ => contDiff_const) fun w => hχs w)
    (fun a x => a.rec (fun _ => le_rfl) fun w => (hχr w ⟨x, rfl⟩).1) hη
    (fun a x hx => a.rec (fun _ => rfl) fun w =>
      (hχ0 w x).2 (Or.inr (show 1 - ε w / 8 ≤ ‖x‖ by linarith [hη1 w])))
    (P := P) (D₀.finite_parallel_coincidences ((finite_range v).insert 0) hVθ)
    hfix huniq
    (a := fun k : κ ⊕ κ => (.inr (k.elim id id) : ι ⊕ κ)) (K := K)
    (fun k => k.rec (fun _ => isCompact_closedBall _ _) fun w =>
      (isCompact_closedBall _ _).diff
        (isOpen_iUnion fun k => (hgood w k).1.isOpen_inter (by linarith)))
    (fun k => k.rec (fun _ => Subset.rfl) fun _ => sdiff_subset)
    (O := Sum.elim (fun _ => W) fun _ => U) (fun k => k.rec (fun _ => hW) fun _ => hU)
    (fun k x hx => by
      rcases k with w | w
      · exact hGW w x hx
      · exact hGU w x hx.1 fun k hk => hx.2 (mem_iUnion.2 ⟨k, hk⟩))
    (σ := Empty) (τ := Empty) (S := Empty.elim) (Ω := Empty.elim) (fun k => k.elim)
    (fun k => k.elim) (γ := Empty.elim) (Θ := Empty.elim) (fun k => k.elim) fun k => k.elim
  -- plumbing
  obtain ⟨D, -, hDcore, ⟨r₁, hr₁, hDrim⟩, -, -⟩ := Plumbing.exists_plumbedDiscs hF'
  have hDsame : ∀ a x, χ a x = 0 → D.toFun a (x, 0) = F a (x, 0) := fun a x hx =>
    (hDcore a x).trans (hsame a x 0 hx)
  refine ⟨D, j, ?_, fun i x => hDsame (.inl i) x rfl, ⟨r₁, hr₁, fun i x u hx =>
    (hDrim _ x u hx).trans (hsame (.inl i) x u rfl)⟩, fun w => ?_, ?_⟩
  · refine iUnion_subset fun a => ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases a with i | w
    · show D.toFun (.inl i) (x, 0) ∈ W
      rw [hDsame (.inl i) x rfl]
      exact hD₀ (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
    · show D.toFun (.inr w) (x, 0) ∈ W
      rw [hDcore (.inr w) x]
      exact hkeep (.inl w) x hx
  · refine ⟨min (ε w / 8) (1 - r₁), lt_min (by linarith [hε w]) (by linarith), fun s ρ u hρ _ => ?_⟩
    have hρ1 := abs_lt.1 (hρ.trans_le (min_le_left _ _))
    have hρ2 := abs_lt.1 (hρ.trans_le (min_le_right _ _))
    have hn : ‖((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 1 - ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hε8 w])]
    rw [hDrim _ _ u (by rw [hn]; linarith), hsame (.inr w) _ u
      ((hχ0 w _).2 (Or.inr (show 1 - ε w / 8 ≤ _ by rw [hn]; linarith)))]
    exact hGgerm w s ρ u (by linarith [hε w])
  · rintro (i | w)
    · simp only [fun x => hDsame (.inl i) x rfl]
      exact htrace i 0 (by simpa using hδ)
    set T := {x : ℂ | ‖x‖ < 1 ∧ D.toFun (.inr w) (x, 0) ∈ U}
    have hout : ∀ x, ‖x‖ ≤ 1 → (∀ k, x ∉ R w k) → D.toFun (.inr w) (x, 0) ∈ U := fun x hx h' =>
      (hDcore _ x).symm ▸ hkeep (.inr w) x
        ⟨mem_closedBall_zero_iff.2 hx, fun hk => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 hk
          exact h' k hk⟩
    refine isPreconnected_of_holes (R := fun k => (h w k).region ∩ (h w k).chart ⁻¹' ball 0 1)
      (core := fun k => (h w k).core (d / 2)) (fun x hx => mem_ball_zero_iff.2 hx.1)
      (fun k => (hgood w k).1.isOpen_inter le_rfl)
      (fun k l hkl => (hhdisj w hkl).mono inter_subset_left inter_subset_left)
      (fun k => (hgood w k).1.isCompact_region.isClosed.inter
        (isClosed_closedBall.preimage (hgood w k).1.contDiff.continuous))
      (fun k => inter_subset_inter_right _ (preimage_mono (closedBall_subset_ball (by linarith))))
      (fun x hx h' => ⟨mem_ball_zero_iff.1 hx, hout x (mem_ball_zero_iff.1 hx).le fun k hk =>
        h' k ⟨hk.1, ball_subset_closedBall hk.2⟩⟩) fun k => ?_
    convert (hgood w k).1.isPreconnected_preimage
      (S := {y : ℂ | ‖y‖ < 1 ∧ D₀.toFun (h w k).index (y, v ⟨w, k⟩) ∈ U})
      (fun y hy => mem_closedBall_zero_iff.2 hy.1.le)
      (htrace _ _ ((hv _).1.trans_lt (hθd.trans_le hdδ))) using 1
    ext x
    have key : ∀ hx : x ∈ (h w k).region, ‖(h w k).chart x‖ < 1 →
        (D.toFun (.inr w) (x, 0) ∈ U ↔
          D₀.toFun (h w k).index ((h w k).chart x, v ⟨w, k⟩) ∈ U) := fun hx hx1 => by
      by_cases hc : ‖(h w k).chart x‖ ≤ 1 - d / 2
      · have hcore : x ∈ (h w k).core (d / 2) := ⟨hx, mem_closedBall_zero_iff.2 hc⟩
        rw [hDsame (.inr w) x ((hχ0 w x).2 (Or.inl (mem_iUnion.2 ⟨k, hcore⟩)))]
        show G w (x, 0) ∈ U ↔ _
        rw [hGcore w k x ⟨hx, closedBall_subset_closedBall (by linarith) hcore.2⟩]
      · refine iff_of_true (hout x ?_ fun l hl => ?_)
          (hband _ _ _ (le_of_not_ge hc) hx1.le (hv _).1)
        · linarith [mem_ball_zero_iff.1 ((hgood w k).2 hx)]
        · rcases eq_or_ne l k with rfl | hne
          · exact hc (mem_ball_zero_iff.1 hl.2).le
          · exact (hhdisj w hne).le_bot ⟨hl.1, hx⟩
    constructor
    · rintro ⟨⟨-, hxU⟩, hx, hx1⟩
      exact ⟨hx, mem_ball_zero_iff.1 hx1, (key hx (mem_ball_zero_iff.1 hx1)).1 hxU⟩
    · rintro ⟨hx, hx1, hxU⟩
      exact ⟨⟨by linarith [mem_ball_zero_iff.1 ((hgood w k).2 hx)], (key hx hx1).2 hxU⟩, hx,
        mem_ball_zero_iff.2 hx1⟩

end DiscEmbedding
