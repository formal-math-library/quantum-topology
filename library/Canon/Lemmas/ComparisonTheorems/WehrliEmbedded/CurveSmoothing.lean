/-
The arcs and the circles of a smooth curve in the disc.
-/
import Canon.BarNatan.Cobordism
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Chords
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveEnds
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.ReturnArcs
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value

/-!
# The smoothing of a curve in the disc

A compact smooth curve in the closed unit disc, transverse to the circle, consists of arcs which
join its points on the circle in pairs and of finitely many circles inside the disc.  The pairing is
crossingless.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isArc_or_isJordanCurve_of_mem_pieces`: the components of the curve.
* `ComparisonTheorems.WehrliEmbedded.exists_smoothing`: the pairing and the circles.
-/

open Set Metric Function Topology Jordan FurtherNotions BarNatan BarNatan.CylinderCobordism
open scoped ContDiff NNReal ComplexConjugate

namespace ComparisonTheorems.WehrliEmbedded

/-- A vector tangent to the unit circle at the point `b` is a multiple of `b * I`. -/
theorem eq_smul_of_isTangentToDisc {b v : ℂ} (hb : ‖b‖ = 1) (hv : IsTangentToDisc b v) :
    v = (v * conj b).im • (b * Complex.I) := by
  have h1 : b.re * b.re + b.im * b.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
  have h2 := hv hb
  apply Complex.ext
  · simp
    linear_combination (-v.re) * h1 + b.re * h2
  · simp
    linear_combination (-v.im) * h1 + b.im * h2

/-- Near a point on the unit circle a neat curve is a ray from the rim of a half-plane, in
coordinates the second of which measures the distance to the circle. -/
theorem exists_rimChart {T : Set ℂ} (hT : IsNeatCurve T) {b : ℂ} (hb : b ∈ T) (hb1 : ‖b‖ = 1) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), b ∈ e.source ∧ e b = 0 ∧
      (∀ z ∈ e.source, (e z).2 = 1 - ‖z‖ ^ 2) ∧
      ∀ z ∈ e.source, (z ∈ T ↔ (e z).1 = 0 ∧ 0 ≤ (e z).2) := by
  obtain ⟨U, g, hU, hbU, hg, hdg, hTU⟩ := hT b hb
  have hbg : g b = 0 := (hTU.le ⟨hb, hbU⟩).2.2
  obtain ⟨v, hv, hgv⟩ := hdg b hbU
  rw [eq_smul_of_isTangentToDisc hb1 hv, map_smul, smul_eq_mul] at hgv
  have hbI : fderiv ℝ g b (b * Complex.I) ≠ 0 := right_ne_zero_of_mul hgv
  set L : ℂ →L[ℝ] ℝ := -(2 : ℝ) • (innerSL ℝ b)
  have hL : ∀ w, L w = -2 * (b.re * w.re + b.im * w.im) := fun w => by
    simp [L, Complex.inner, mul_comm]
  set D : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ g b).prod L
  have hinj : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : fderiv ℝ g b w = 0 := congrArg Prod.fst hw
    have h2 : L w = 0 := congrArg Prod.snd hw
    rw [hL] at h2
    have h3 : IsTangentToDisc b w := fun _ => by linarith
    rw [eq_smul_of_isTangentToDisc hb1 h3] at h1 ⊢
    rw [map_smul, smul_eq_mul] at h1
    rw [(mul_eq_zero.1 h1).resolve_right hbI, zero_smul]
  set A : ℂ ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap)
      (by rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self])).1 hinj))
  set Φ : ℂ → ℝ × ℝ := fun z => (g z, 1 - ‖z‖ ^ 2)
  have hΦ : ContDiff ℝ ∞ Φ := hg.prodMk (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hd : HasFDerivAt Φ (A : ℂ →L[ℝ] ℝ × ℝ) b := by
    have h1 := (hg.differentiable (by simp) b).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => 1 - ‖z‖ ^ 2) L b := by
      refine ((hasFDerivAt_id b).norm_sq.const_sub 1).congr_fderiv ?_
      ext w
      simp [L]
      ring
    exact (h1.prodMk h2).congr_fderiv rfl
  set e := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hd (by simp)
  have he : ∀ z, e z = Φ z := fun z => rfl
  refine ⟨e.restrOpen U hU, ⟨hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), hbU⟩,
    ?_, fun z _ => rfl, fun z hz => ?_⟩
  · show Φ b = 0
    simp [Φ, hbg, hb1]
  · show z ∈ T ↔ g z = 0 ∧ 0 ≤ 1 - ‖z‖ ^ 2
    have h1 := Set.ext_iff.1 hTU z
    have hzU : z ∈ U := hz.2
    simp only [mem_inter_iff, hzU, and_true, mem_ofPred_eq, true_and, mem_closedBall_zero_iff] at h1
    rw [h1, and_comm, sub_nonneg, sq_le_one_iff₀ (norm_nonneg z)]

/-- Inside the disc a neat curve is a smooth curve of the plane. -/
theorem isCurveAt_of_isNeatCurve {T : Set ℂ} (hT : IsNeatCurve T) {p : ℂ} (hp : p ∈ T)
    (hp1 : ‖p‖ < 1) : PlaneCurve.IsCurveAt (T ∩ ball 0 1) p := by
  obtain ⟨U, g, hU, hpU, hg, hdg, hTU⟩ := hT p hp
  obtain ⟨v, -, hv⟩ := hdg p hpU
  refine ⟨U ∩ ball 0 1, g, hU.inter isOpen_ball, ⟨hpU, mem_ball_zero_iff.2 hp1⟩, hg.contDiffOn,
    fun h => hv (by rw [h]; rfl), ?_⟩
  ext z
  have h1 := Set.ext_iff.1 hTU z
  have h2 : z ∈ ball (0 : ℂ) 1 → z ∈ closedBall (0 : ℂ) 1 := fun h => ball_subset_closedBall h
  simp only [mem_inter_iff, mem_ofPred_eq] at h1 ⊢
  tauto

/-- **A neat curve in the disc is a curve whose ends are its points on the circle.** -/
theorem isCurveWithEnds {T : Set ℂ} (hT : IsNeatCurve T) (hT1 : T ⊆ closedBall 0 1) :
    IsCurveWithEnds {x : T | ‖(x : ℂ)‖ = 1} := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx1 : ‖(x : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 (hT1 x.2)).lt_of_ne hx
    obtain ⟨g, hg, t, ht⟩ := (isCurveAt_of_isNeatCurve hT x.2 hx1).exists_arc
      ⟨x.2, mem_ball_zero_iff.2 hx1⟩
    have hi : IsOpenEmbedding (Set.inclusion (inter_subset_left : T ∩ ball 0 1 ⊆ T)) := by
      refine ⟨IsEmbedding.inclusion _, isOpen_induced_iff.2 ⟨ball 0 1, isOpen_ball, ?_⟩⟩
      ext z
      rw [range_inclusion]
      exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩
    refine ⟨_, hi.comp hg, ⟨t, ?_⟩, ?_⟩
    · exact Subtype.ext (congrArg (fun y : ↥(T ∩ ball 0 1) => (y : ℂ)) ht)
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ hs
      exact (mem_ball_zero_iff.1 (g s).2.2).ne hs
  · obtain ⟨e, hbe, heb, he2, heT⟩ := exists_rimChart hT x.2 hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hbe)
    rw [heb] at hball
    -- a coordinate on the half-open interval
    set k : ℝ≥0 → ℝ := fun t => ε * (t / (1 + t))
    set m : ℝ → ℝ≥0 := fun y => (y / (ε - y)).toNNReal
    have hk : Continuous k := by
      refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
      positivity
    have hk0 : ∀ t, 0 ≤ k t := fun t => by positivity
    have hkε : ∀ t, k t < ε := fun t => by
      refine mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 ?_)
      linarith
    have hmk : ∀ t, m (k t) = t := fun t => by
      have h1 : (1 : ℝ) + t ≠ 0 := by positivity
      have h2 : k t / (ε - k t) = t := by
        simp only [k]
        field_simp
        ring
      simp only [m, h2, Real.toNNReal_coe]
    have hkm : ∀ y, 0 ≤ y → y < ε → k (m y) = y := fun y h0 h1 => by
      have h2 : 0 < ε - y := sub_pos.2 h1
      simp only [k, m]
      rw [Real.coe_toNNReal _ (by positivity)]
      field_simp
      ring
    have hm : ContinuousOn m (Iio ε) := continuous_real_toNNReal.comp_continuousOn
      (continuousOn_id.div (by fun_prop) fun y hy => (sub_pos.2 hy).ne')
    have hkt : ∀ t, ((0 : ℝ), k t) ∈ e.target := fun t => hball (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      simpa [abs_of_nonneg (hk0 t), hε] using hkε t)
    have hek : ∀ t, e (e.symm (0, k t)) = (0, k t) := fun t => e.right_inv (hkt t)
    have hmem : ∀ t, e.symm (0, k t) ∈ T := fun t =>
      (heT _ (e.map_target (hkt t))).2 (by rw [hek]; exact ⟨rfl, hk0 t⟩)
    refine ⟨fun t => ⟨e.symm (0, k t), hmem t⟩, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, ?_⟩
    · exact (e.continuousOn_symm.comp_continuous (continuous_const.prodMk hk) hkt).subtype_mk _
    · intro s t hst
      have h1 := congrArg e (congrArg Subtype.val hst)
      simp only [hek] at h1
      have h2 : k s = k t := congrArg Prod.snd h1
      rw [← hmk s, ← hmk t, h2]
    · intro S hS
      have h1 : IsOpen (Iio ε ∩ m ⁻¹' S) := hm.isOpen_inter_preimage isOpen_Iio hS
      have h2 : IsOpen (e.source ∩ e ⁻¹' (univ ×ˢ (Iio ε ∩ m ⁻¹' S))) :=
        e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod h1)
      refine isOpen_induced_iff.2 ⟨_, h2, ?_⟩
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨hze, -, hzε, hzS⟩
        obtain ⟨h3, h4⟩ := (heT z hze).1 hz
        refine ⟨_, hzS, Subtype.ext ?_⟩
        show e.symm (0, k (m (e z).2)) = z
        rw [hkm _ h4 hzε, ← h3, Prod.mk.eta, e.left_inv hze]
      · rintro ⟨t, ht, htz⟩
        have h3 : e.symm (0, k t) = z := congrArg Subtype.val htz
        subst h3
        refine ⟨e.map_target (hkt t), trivial, ?_⟩
        show (e (e.symm (0, k t))).2 ∈ Iio ε ∩ m ⁻¹' S
        rw [hek]
        exact ⟨hkε t, by rwa [mem_preimage, hmk]⟩
    · refine Subtype.ext ?_
      have h1 : k 0 = 0 := by simp [k]
      show e.symm (0, k 0) = x
      rw [h1, ← e.left_inv hbe, heb]
      rfl
    · intro t ht
      have h1 := he2 _ (e.map_target (hkt t))
      have h2 : ‖e.symm (0, k t)‖ = 1 := ht
      rw [hek, h2, one_pow, sub_self] at h1
      have h3 : k t = 0 := h1
      have h4 := hmk t
      rw [h3] at h4
      rw [← h4]
      simp [m]

/-- A point of the unit circle on the line through two other points of the circle is one of them. -/
theorem eq_or_eq_of_side_eq_zero {a c z : ℂ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : a ≠ c)
    (hz : ‖z‖ = 1) (h : side a c z = 0) : z = a ∨ z = c := by
  by_contra hne
  rw [not_or] at hne
  have h1 : z ∈ segment ℝ a c :=
    (mem_segment_iff ha hc hac).2 ⟨hz.le, h⟩
  have h2 : z ∈ ball (0 : ℂ) 1 := openSegment_subset_ball_of_ne
    (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hc.le) hac
    (mem_openSegment_of_ne_left_right (Ne.symm hne.1) (Ne.symm hne.2) h1)
  exact (mem_ball_zero_iff.1 h2).ne hz

/-- The points of an arc of the unit circle lie on one side of the line through its ends. -/
theorem side_mul_side_pos_of_isArc {A : Set ℂ} {a c : ℂ} (hA : IsArc A a c) (hA1 : A ⊆ sphere 0 1)
    {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A) (hza : z ≠ a) (hzc : z ≠ c) (hwa : w ≠ a) (hwc : w ≠ c) :
    0 < side a c z * side a c w := by
  have hac := hA.ne
  have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 (hA1 hA.left_mem)
  have hc : ‖c‖ = 1 := mem_sphere_zero_iff_norm.1 (hA1 hA.right_mem)
  obtain ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ := hA
  have h0 : ∀ t ∈ Ioo (0 : ℝ) 1, side (γ 0) (γ 1) (γ t) ≠ 0 := fun t ht h => by
    have ht' := Ioo_subset_Icc_self ht
    rcases eq_or_eq_of_side_eq_zero ha hc hac
      (mem_sphere_zero_iff_norm.1 (hA1 (mem_image_of_mem γ ht'))) h with h | h
    · exact ht.1.ne' (hγi ht' (left_mem_Icc.2 zero_le_one) h)
    · exact ht.2.ne (hγi ht' (right_mem_Icc.2 zero_le_one) h)
  have hcont : ContinuousOn (fun t => side (γ 0) (γ 1) (γ t)) (Ioo 0 1) :=
    (contDiff_side _ _).continuous.comp_continuousOn (hγ.mono Ioo_subset_Icc_self)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ γ 0 → γ t ≠ γ 1 → t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht h h' => ⟨ht.1.lt_of_ne fun e => h (by rw [e]), ht.2.lt_of_ne fun e => h' (by rw [e])⟩
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨t, ht, rfl⟩ := hw
  have hs' := hmem s hs hza hzc
  have ht' := hmem t ht hwa hwc
  by_contra hneg
  rw [not_lt] at hneg
  have hS : IsPreconnected ((fun t => side (γ 0) (γ 1) (γ t)) '' Ioo 0 1) :=
    isPreconnected_Ioo.image _ hcont
  have hx := mem_image_of_mem (fun t => side (γ 0) (γ 1) (γ t)) hs'
  have hy := mem_image_of_mem (fun t => side (γ 0) (γ 1) (γ t)) ht'
  obtain ⟨u, hu, hu0⟩ : (0 : ℝ) ∈ (fun t => side (γ 0) (γ 1) (γ t)) '' Ioo 0 1 := by
    rcases mul_nonpos_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hS.ordConnected.out hy hx ⟨h2, h1⟩
    · exact hS.ordConnected.out hx hy ⟨h1, h2⟩
  exact h0 u hu hu0

/-- **Disjoint arcs across the disc do not cross**: the ends of one lie on one side of the line
through the ends of the other. -/
theorem side_mul_side_pos_of_disjoint {L M : Set ℂ} {a c r t : ℂ} (hL : IsArc L a c)
    (hL1 : L ⊆ ball 0 1 ∪ {a, c}) (hM : IsArc M r t) (hM1 : M ⊆ ball 0 1 ∪ {r, t})
    (hLM : Disjoint L M) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hr : ‖r‖ = 1) (ht : ‖t‖ = 1) :
    0 < side a c r * side a c t := by
  have hne : ∀ z ∈ M, z ≠ a ∧ z ≠ c := fun z hz =>
    ⟨fun h => hLM.le_bot ⟨hL.left_mem, h ▸ hz⟩, fun h => hLM.le_bot ⟨hL.right_mem, h ▸ hz⟩⟩
  have hJ := isJordanCurve_sphere one_pos
  rw [← inside_sphere one_pos] at hL1 hM1
  obtain ⟨A, A', hA, hA', hun, -⟩ := hJ.exists_isArc_union_eq (mem_sphere_zero_iff_norm.2 ha)
    (mem_sphere_zero_iff_norm.2 hc) hL.ne
  have hr' := hne r hM.left_mem
  have ht' := hne t hM.right_mem
  have key : ∀ A : Set ℂ, IsArc A a c → A ⊆ sphere 0 1 → r ∈ A → 0 < side a c r * side a c t :=
    fun A hA hA1 hrA => side_mul_side_pos_of_isArc hA hA1 hrA
      (hJ.right_mem_of_disjoint_crosscuts hA hA1 hL hL1 hM hM1 hLM hrA
        (mem_sphere_zero_iff_norm.2 ht)) hr'.1 hr'.2 ht'.1 ht'.2
  rcases hun.ge (mem_sphere_zero_iff_norm.2 hr) with h | h
  · exact key A hA (subset_union_left.trans hun.le) h
  · exact key A' hA' (subset_union_right.trans hun.le) h

/-- **The components of a neat curve**: arcs across the disc and circles inside the disc. -/
theorem isArc_or_isJordanCurve_of_mem_pieces {T : Set ℂ} (hc : IsCompact T) (hT : IsNeatCurve T)
    (hT1 : T ⊆ closedBall 0 1) {K : Set ℂ} (hK : K ∈ pieces T) :
    (∃ a b, IsArc K a b ∧ K ∩ sphere 0 1 = {a, b}) ∨ IsJordanCurve K ∧ K ⊆ ball 0 1 := by
  have := isCompact_iff_compactSpace.1 hc
  obtain ⟨x, hx, rfl⟩ := hK
  rw [connectedComponentIn_eq_image hx]
  rcases (isCurveWithEnds hT hT1).isArc_or_isJordanCurve ⟨x, hx⟩ with
    ⟨a, b, hab, hends⟩ | ⟨⟨γ, hγ, hγi, hγr⟩, hd⟩
  · refine Or.inl ⟨a, b, hab.image continuous_subtype_val.continuousOn
      Subtype.val_injective.injOn, ?_⟩
    rw [← image_pair, ← hends]
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      exact ⟨y, ⟨hy, mem_sphere_zero_iff_norm.1 hz⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, mem_sphere_zero_iff_norm.2 hy1⟩
  · refine Or.inr ⟨⟨_, continuous_subtype_val.comp hγ, Subtype.val_injective.comp hγi, ?_⟩, ?_⟩
    · rw [range_comp, hγr]
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hT1 y.2)).lt_of_ne fun h =>
        hd.le_bot ⟨hy, h⟩)

/-- A neat curve has finitely many components. -/
theorem finite_pieces_of_isNeatCurve {T : Set ℂ} (hc : IsCompact T) (hT : IsNeatCurve T)
    (hT1 : T ⊆ closedBall 0 1) : (pieces T).Finite := by
  have := isCompact_iff_compactSpace.1 hc
  have hE := isCurveWithEnds hT hT1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : T → Set T)
    hE.isOpen_connectedComponent fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine (s.finite_toSet.image fun x => Subtype.val '' connectedComponent x).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ (⟨x, hx⟩ : T)))
  exact ⟨y, hy, by dsimp only; rw [connectedComponentIn_eq_image hx, connectedComponent_eq hxy]⟩

variable {k : ℕ} {p : Fin k → ℂ} {T : Set ℂ}

/-- **The smoothing of a curve in the disc.**  Let `k` points on the unit circle be numbered
counterclockwise, and let `T` be a compact smooth curve in the disc, transverse to the circle, which
meets the circle in these points.  The components of `T` through them are arcs, which join them in
pairs without crossings, and the other components are finitely many circles inside the disc. -/
theorem exists_smoothing (hinj : Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) (hT : IsSmoothing (range p) T) :
    ∃ (O : Smoothing k) (c : O.Loop → Set ℂ),
      (∀ i, IsArc (connectedComponentIn T (p i)) (p i) (p (O.pair i)) ∧
        connectedComponentIn T (p i) ∩ sphere 0 1 = {p i, p (O.pair i)}) ∧
      BijOn c univ {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1} ∧
      ∀ l, IsJordanCurve (c l) := by
  classical
  obtain ⟨-, hc, hT1, hneat, hTp⟩ := hT
  have hmem : ∀ i, p i ∈ T ∧ p i ∈ sphere (0 : ℂ) 1 := fun i => hTp.ge (mem_range_self i)
  have hp : ∀ i, ‖p i‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (hmem i).2
  have hK : ∀ i, ∃ j, IsArc (connectedComponentIn T (p i)) (p i) (p j) ∧
      connectedComponentIn T (p i) ∩ sphere 0 1 = {p i, p j} := fun i => by
    have hi : p i ∈ connectedComponentIn T (p i) := mem_connectedComponentIn (hmem i).1
    rcases isArc_or_isJordanCurve_of_mem_pieces hc hneat hT1 (mem_image_of_mem _ (hmem i).1) with
      ⟨a, b, hab, hends⟩ | ⟨-, hd⟩
    · have hsub : ∀ z ∈ ({a, b} : Set ℂ), ∃ j, p j = z := fun z hz =>
        hTp.le ⟨connectedComponentIn_subset _ _ (hends.ge hz).1, (hends.ge hz).2⟩
      rcases hends.le ⟨hi, (hmem i).2⟩ with h | h
      · obtain ⟨j, rfl⟩ := hsub b (Or.inr rfl)
        exact ⟨j, h ▸ hab, h ▸ hends⟩
      · obtain ⟨j, rfl⟩ := hsub a (Or.inl rfl)
        rw [mem_singleton_iff] at h
        subst h
        exact ⟨j, hab.symm, hends.trans (pair_comm _ _)⟩
    · exact absurd (mem_ball_zero_iff.1 (hd hi)) (hp i).not_lt
  choose q hq hq1 using hK
  have hcomp : ∀ {i j}, p j ∈ connectedComponentIn T (p i) →
      connectedComponentIn T (p j) = connectedComponentIn T (p i) := fun hj =>
    (connectedComponentIn_eq hj).symm
  have hqq : ∀ i, q (q i) = i := fun i => by
    have h1 := hq1 (q i)
    rw [hcomp (hq i).right_mem, hq1 i] at h1
    have h2 : p i ∈ ({p (q i), p (q (q i))} : Set ℂ) := h1.le (Or.inl rfl)
    rcases h2 with h2 | h2
    · exact absurd h2 (hq i).ne
    · exact (hinj h2).symm
  have hsub : ∀ i, connectedComponentIn T (p i) ⊆ ball 0 1 ∪ {p i, p (q i)} := fun i z hz => by
    by_cases hz1 : ‖z‖ = 1
    · exact Or.inr ((hq1 i).le ⟨hz, mem_sphere_zero_iff_norm.2 hz1⟩)
    · exact Or.inl (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1
        (hT1 (connectedComponentIn_subset _ _ hz))).lt_of_ne hz1))
  have hcross : IsCrossingless q := fun i j hij hj => by
    by_contra hne
    rw [not_lt] at hne
    have h1 : q i ≠ q j := fun e => hij.ne (by rw [← hqq i, ← hqq j, e])
    have hd : Disjoint (connectedComponentIn T (p i)) (connectedComponentIn T (p j)) := by
      refine disjoint_left.2 fun z hzi hzj => ?_
      have h2 : p j ∈ connectedComponentIn T (p i) := by
        rw [connectedComponentIn_eq hzi, ← connectedComponentIn_eq hzj]
        exact mem_connectedComponentIn (hmem j).1
      rcases (hq1 i).le ⟨h2, (hmem j).2⟩ with h3 | h3
      · exact hij.ne' (hinj h3)
      · exact hj.ne (hinj h3)
    have h2 := side_mul_side_pos_of_disjoint (hq i) (hsub i) (hq j) (hsub j) hd (hp _) (hp _)
      (hp _) (hp _)
    have h3 : side (p i) (p (q i)) (p j) < 0 := by
      rw [side_swap, neg_lt_zero]
      exact h _ _ _ hij hj
    exact absurd (h _ _ _ (hij.trans hj) (hne.lt_of_ne h1)) (neg_of_mul_pos_right h2 h3.le).not_gt
  set L : Set (Set ℂ) := {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1}
  have := ((finite_pieces_of_isNeatCurve hc hneat hT1).subset (sep_subset _ _ : L ⊆ _)).fintype
  refine ⟨⟨q, hqq, fun i e => (hq i).ne (by rw [e]), hcross, L⟩, Subtype.val,
    fun i => ⟨hq i, hq1 i⟩, ⟨fun K _ => K.2, Subtype.val_injective.injOn,
      fun K hK => ⟨⟨K, hK⟩, trivial, rfl⟩⟩, fun K => ?_⟩
  refine ((isArc_or_isJordanCurve_of_mem_pieces hc hneat hT1 K.2.1).resolve_left ?_).1
  rintro ⟨a, b, -, hends⟩
  have ha := hends.ge (Or.inl rfl)
  exact (mem_ball_zero_iff.1 (K.2.2 ha.1)).ne (mem_sphere_zero_iff_norm.1 ha.2)

end ComparisonTheorems.WehrliEmbedded
