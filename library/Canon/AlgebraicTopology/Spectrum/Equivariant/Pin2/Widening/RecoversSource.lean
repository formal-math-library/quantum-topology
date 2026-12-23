import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Canon.AlgebraicTopology.Spectrum.Equivariant.Pin2.Sanity

open CategoryTheory Metric
noncomputable section
namespace Quaternion

section EquivariantSplit

open MeasureTheory Filter Topology

open scoped LinearMap.FiniteRangeSetoid

/-- Pin(2) is compact: it is a closed bounded subset of the unit quaternions in `ℍ`.

See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((III) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem compactSpace_pin2 : CompactSpace pin2 := by
  let f : pin2 → ℍ[ℝ] := fun g => ((g : unitary ℍ[ℝ]) : ℍ[ℝ])
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hr : Set.range f = {q : ℍ[ℝ] | q ∈ unitary ℍ[ℝ] ∧
      ((q.imJ = 0 ∧ q.imK = 0) ∨ (q.re = 0 ∧ q.imI = 0))} := by
    ext q
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(g : unitary ℍ[ℝ]).2, g.2⟩
    · rintro ⟨hq, hc⟩
      exact ⟨⟨⟨q, hq⟩, hc⟩, rfl⟩
  have hc : IsCompact (Set.range f) := by
    rw [hr]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_unitary (R := ℍ[ℝ])).inter ?_
      exact (((isClosed_eq continuous_imJ continuous_const).inter
        (isClosed_eq continuous_imK continuous_const)).union
        ((isClosed_eq continuous_re continuous_const).inter
        (isClosed_eq continuous_imI continuous_const)))
    · refine (isBounded_closedBall (x := (0 : ℍ[ℝ])) (r := 1)).subset ?_
      rintro q ⟨hq, -⟩
      rw [mem_closedBall_zero_iff, CStarRing.norm_of_mem_unitary hq]
  exact ⟨by rw [hf.isCompact_iff, Set.image_univ]; exact hc⟩

/-- A strongly continuous family of real linear isometric equivalences acts jointly continuously:
`x ↦ act (a x) (b x)` is continuous when `a` and `b` are.

See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((III) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem continuous_isometry_apply {X G E : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (act : G → (E ≃ₗᵢ[ℝ] E))
    (hact : ∀ v, Continuous fun g => act g v) {a : X → G} (ha : Continuous a) {b : X → E}
    (hb : Continuous b) : Continuous fun x => act (a x) (b x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have h1 : Tendsto (fun x => act (a x) (b x - b x₀)) (𝓝 x₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [LinearIsometryEquiv.norm_map]
    have := (hb.tendsto x₀).sub_const (b x₀)
    rw [sub_self] at this
    exact tendsto_zero_iff_norm_tendsto_zero.1 this
  have h2 : Tendsto (fun x => act (a x) (b x₀)) (𝓝 x₀) (𝓝 (act (a x₀) (b x₀))) :=
    ((hact (b x₀)).comp ha).tendsto x₀
  have := h1.add h2
  rw [zero_add] at this
  exact this.congr fun x => by rw [map_sub, sub_add_cancel]

/-- Between real inner product spaces, a continuous linear `K` with `K(B(0, 1))` relatively
compact is within `ε > 0` in norm of a map of finite rank (project onto the span of an
`ε`-net of `K(B(0, 1))`).

See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((I) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem exists_finiteRange_opNorm_sub_le {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (hK : IsCompact (closure (K '' closedBall 0 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : H₁ →L[ℝ] H₂, (F : H₁ →ₗ[ℝ] H₂).HasFiniteRange ∧ ‖K - F‖ ≤ ε := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hK hε
  let W : Submodule ℝ H₂ := Submodule.span ℝ t
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ ht
  refine ⟨W.subtypeL ∘L (W.orthogonalProjectionOnto ∘L K), ?_, ?_⟩
  · exact LinearMap.HasFiniteRange.comp_left LinearMap.HasFiniteRange.of_isNoetherian_rng _
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx => ?_
    have hKx : K x ∈ closure (K '' closedBall 0 1) :=
      subset_closure ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hKx)
    have hyW : y ∈ W := Submodule.subset_span hy
    have hmin := W.starProjection_minimal (K x)
    have hle : ‖K x - W.starProjection (K x)‖ ≤ ‖K x - y‖ := by
      rw [hmin]
      exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨y, hyW⟩ : W)
    rw [mem_ball, dist_eq_norm] at hxy
    exact le_trans (le_of_eq rfl) (hle.trans hxy.le)

/-- Between real Hilbert spaces, a Fredholm operator plus a continuous linear `K` with
`K(B(0, 1))` relatively compact is Fredholm (a quasi-inverse of `L` is corrected by a Neumann
series for the small part of `K`; the rest of `K` has finite rank).

See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((I) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem isFredholm_add_of_isCompact_closure_image {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (L K : H₁ →L[ℝ] H₂) (hL : L.IsFredholm)
    (hK : IsCompact (closure (K '' closedBall 0 1))) : (L + K).IsFredholm := by
  obtain ⟨v, hv⟩ := hL.exists_isQuasiInverse
  set δ : ℝ := 1 / (2 * (‖v‖ + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF, hKF⟩ := exists_finiteRange_opNorm_sub_le K hK hδ
  have hvδ : ‖v‖ * δ < 1 := by
    rw [hδdef, mul_one_div, div_lt_one (by positivity)]
    linarith [norm_nonneg v]
  have h1 : ‖-(v ∘L (K - F))‖ < 1 := by
    rw [norm_neg]
    exact ((v.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hKF (norm_nonneg _))).trans_lt
      hvδ
  have h2 : ‖-((K - F) ∘L v)‖ < 1 := by
    rw [norm_neg]
    refine (((K - F).opNorm_comp_le v).trans ?_).trans_lt hvδ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hKF (norm_nonneg _)
  set A := Units.oneSub _ h1
  set B := Units.oneSub _ h2
  have hA : ∀ y, (↑A⁻¹ : H₁ →L[ℝ] H₁) (y + v (K y - F y)) = y := fun y => by
    have e : y + v (K y - F y) = (A : H₁ →L[ℝ] H₁) y := by
      simp [A, Units.val_oneSub]
      try abel
    rw [e]
    exact congrArg (fun T : H₁ →L[ℝ] H₁ => T y) A.inv_mul
  have hB : ∀ z, (↑B⁻¹ : H₂ →L[ℝ] H₂) z + (K (v ((↑B⁻¹ : H₂ →L[ℝ] H₂) z)) -
      F (v ((↑B⁻¹ : H₂ →L[ℝ] H₂) z))) = z := fun z => by
    have e : ∀ w, w + (K (v w) - F (v w)) = (B : H₂ →L[ℝ] H₂) w := fun w => by
      simp [B, Units.val_oneSub]
      try abel
    rw [e]
    exact congrArg (fun T : H₂ →L[ℝ] H₂ => T z) B.mul_inv
  let wl : H₂ →L[ℝ] H₁ := (↑A⁻¹ : H₁ →L[ℝ] H₁) ∘L v
  let wr : H₂ →L[ℝ] H₁ := v ∘L (↑B⁻¹ : H₂ →L[ℝ] H₂)
  have hvL : ((v : H₂ →ₗ[ℝ] H₁) ∘ₗ (L : H₁ →ₗ[ℝ] H₂) - LinearMap.id).HasFiniteRange :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hv.1
  have hLv : ((L : H₁ →ₗ[ℝ] H₂) ∘ₗ (v : H₂ →ₗ[ℝ] H₁) - LinearMap.id).HasFiniteRange :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hv.2
  have hvF : ((v : H₂ →ₗ[ℝ] H₁) ∘ₗ (F : H₁ →ₗ[ℝ] H₂)).HasFiniteRange := hF.comp_left _
  have hFv : ((F : H₁ →ₗ[ℝ] H₂) ∘ₗ (v : H₂ →ₗ[ℝ] H₁)).HasFiniteRange := hF.comp_right _
  have eqL : (wl : H₂ →ₗ[ℝ] H₁) ∘ₗ ((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂) - LinearMap.id =
      ((↑A⁻¹ : H₁ →L[ℝ] H₁) : H₁ →ₗ[ℝ] H₁) ∘ₗ
        (((v : H₂ →ₗ[ℝ] H₁) ∘ₗ (L : H₁ →ₗ[ℝ] H₂) - LinearMap.id) +
          (v : H₂ →ₗ[ℝ] H₁) ∘ₗ (F : H₁ →ₗ[ℝ] H₂)) := by
    ext x
    have key : v ((L + K) x) - (x + v (K x - F x)) = (v (L x) - x) + v (F x) := by
      change v (L x + K x) - (x + v (K x - F x)) = _
      simp only [map_add, map_sub]
      abel
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, LinearMap.add_apply]
    rw [← key, map_sub, hA x]
    rfl
  have eqR : ((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂) ∘ₗ (wr : H₂ →ₗ[ℝ] H₁) - LinearMap.id =
      (((L : H₁ →ₗ[ℝ] H₂) ∘ₗ (v : H₂ →ₗ[ℝ] H₁) - LinearMap.id) +
          (F : H₁ →ₗ[ℝ] H₂) ∘ₗ (v : H₂ →ₗ[ℝ] H₁)) ∘ₗ
        ((↑B⁻¹ : H₂ →L[ℝ] H₂) : H₂ →ₗ[ℝ] H₂) := by
    ext z
    have key : ∀ w, (L + K) (v w) - (w + (K (v w) - F (v w))) = (L (v w) - w) + F (v w) :=
      fun w => by
        change (L (v w) + K (v w)) - (w + (K (v w) - F (v w))) = _
        abel
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, LinearMap.add_apply]
    rw [← key, hB z]
    rfl
  have hl : (wl : H₂ →ₗ[ℝ] H₁) ∘ₗ ((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂) ≈ LinearMap.id :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 (by
      rw [eqL]; exact (hvL.add hvF).comp_left _)
  have hr : ((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂) ∘ₗ (wr : H₂ →ₗ[ℝ] H₁) ≈ LinearMap.id :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 (by
      rw [eqR]; exact (hLv.add hFv).comp_right _)
  have hw : (wl : H₂ →ₗ[ℝ] H₁) ≈ (wr : H₂ →ₗ[ℝ] H₁) := by
    calc (wl : H₂ →ₗ[ℝ] H₁) = (wl : H₂ →ₗ[ℝ] H₁) ∘ₗ LinearMap.id := rfl
      _ ≈ (wl : H₂ →ₗ[ℝ] H₁) ∘ₗ (((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂) ∘ₗ
          (wr : H₂ →ₗ[ℝ] H₁)) := LinearMap.FiniteRangeSetoid.equiv_comp_left (Setoid.symm hr)
      _ = ((wl : H₂ →ₗ[ℝ] H₁) ∘ₗ ((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂)) ∘ₗ
          (wr : H₂ →ₗ[ℝ] H₁) := rfl
      _ ≈ LinearMap.id ∘ₗ (wr : H₂ →ₗ[ℝ] H₁) := LinearMap.FiniteRangeSetoid.equiv_comp_right hl
      _ = (wr : H₂ →ₗ[ℝ] H₁) := rfl
  have hr' : LinearMap.IsRightQuasiInverse (wr : H₂ →ₗ[ℝ] H₁)
      ((L + K : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂) := hr
  exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := wl)
    ⟨hl, hr'.congr hw (Setoid.refl _)⟩

/-- Under the source's hypotheses (I) and (III) — `L` Fredholm, `C` continuous with relatively
compact images of bounded sets, `L + C` Pin(2)-equivariant — there are a Pin(2)-equivariant Fredholm
`L'` (in the proof: the Haar average of `L` over Pin(2)) and a continuous `C'` with relatively
compact
images of bounded sets such that `L' + C' = L + C`: the equivariance of `L`, which
`SeibergWittenMap` adds as a field, costs no printed map.
Hypotheses not printed: the actions are linear, isometric and strongly continuous (the page says
only that Pin(2) acts), the spaces are real and in `Type`; agrees with the source where these hold;
where they
fail this statement, as we formalise it, says nothing (as we read the page, it leaves open the topology and linearity of the actions).
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((I)–(III) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem exists_equivariant_fredholm_compact_split {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] (act₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁)) (act₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂))
    (hc₁ : ∀ v, Continuous fun g => act₁ g v) (hc₂ : ∀ v, Continuous fun g => act₂ g v)
    (L : H₁ →L[ℝ] H₂) (hL : L.IsFredholm) (C : H₁ → H₂) (hC : Continuous C)
    (hCc : ∀ s, Bornology.IsBounded s → IsCompact (closure (C '' s)))
    (hLC : ∀ g x, L (act₁ g x) + C (act₁ g x) = act₂ g (L x + C x)) :
    ∃ (L' : H₁ →L[ℝ] H₂) (C' : H₁ → H₂), L'.IsFredholm ∧ Continuous C' ∧
      (∀ s, Bornology.IsBounded s → IsCompact (closure (C' '' s))) ∧
      (∀ x, L' x + C' x = L x + C x) ∧ (∀ g x, L' (act₁ g x) = act₂ g (L' x)) := by
  let _ : MeasurableSpace pin2 := borel pin2
  have : BorelSpace pin2 := ⟨rfl⟩
  have : CompactSpace pin2 := compactSpace_pin2
  let μ : Measure pin2 := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts pin2))
    simpa using this⟩
  have hmul₁ : ∀ a b v, act₁ (a * b) v = act₁ a (act₁ b v) := fun a b v => by
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have hmul₂ : ∀ a b v, act₂ (a * b) v = act₂ a (act₂ b v) := fun a b v => by
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have hinv₁ : ∀ a v, act₁ a⁻¹ (act₁ a v) = v := fun a v => by
    rw [← hmul₁, inv_mul_cancel, map_one]
    rfl
  have hinv₂ : ∀ a v, act₂ a (act₂ a⁻¹ v) = v := fun a v => by
    rw [← hmul₂, mul_inv_cancel, map_one]
    rfl
  have hcomp : ∀ T : H₁ → H₂, Continuous T → ∀ x,
      Continuous fun g : pin2 => act₂ g (T (act₁ g⁻¹ x)) := fun T hT x =>
    continuous_isometry_apply (act₂ ·) hc₂ continuous_id
      (hT.comp (continuous_isometry_apply (act₁ ·) hc₁ continuous_inv continuous_const))
  have hint : ∀ T : H₁ → H₂, Continuous T → ∀ x,
      Integrable (fun g : pin2 => act₂ g (T (act₁ g⁻¹ x))) μ := fun T hT x =>
    (hcomp T hT x).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  let L'lin : H₁ →ₗ[ℝ] H₂ :=
    { toFun := fun x => ∫ g, act₂ g (L (act₁ g⁻¹ x)) ∂μ
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (hint L L.continuous x) (hint L L.continuous y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
  let L' : H₁ →L[ℝ] H₂ := L'lin.mkContinuous ‖L‖ fun x => by
    show ‖∫ g, act₂ g (L (act₁ g⁻¹ x)) ∂μ‖ ≤ ‖L‖ * ‖x‖
    refine (norm_integral_le_of_norm_le_const (C := ‖L‖ * ‖x‖) (ae_of_all _ fun g => ?_)).trans ?_
    · rw [LinearIsometryEquiv.norm_map]
      exact (L.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    · simp
  let C' : H₁ → H₂ := fun x => ∫ g, act₂ g (C (act₁ g⁻¹ x)) ∂μ
  have hL'apply : ∀ x, L' x = ∫ g, act₂ g (L (act₁ g⁻¹ x)) ∂μ := fun x => rfl
  have hsum : ∀ x, L' x + C' x = L x + C x := fun x => by
    rw [hL'apply, ← integral_add (hint L L.continuous x) (hint C hC x)]
    have : ∀ g : pin2, act₂ g (L (act₁ g⁻¹ x)) + act₂ g (C (act₁ g⁻¹ x)) = L x + C x :=
      fun g => by rw [← map_add, hLC, hinv₂]
    rw [integral_congr_ae (Eventually.of_forall this)]
    simp
  have hequiv : ∀ h x, L' (act₁ h x) = act₂ h (L' x) := fun h x => by
    rw [hL'apply, hL'apply]
    have e := integral_mul_left_eq_self (μ := μ)
      (fun g => act₂ g (L (act₁ g⁻¹ (act₁ h x)))) h
    rw [← e]
    have : ∀ g : pin2, act₂ (h * g) (L (act₁ (h * g)⁻¹ (act₁ h x))) =
        act₂ h (act₂ g (L (act₁ g⁻¹ x))) := fun g => by
      rw [mul_inv_rev, hmul₁, hinv₁, hmul₂]
    simp only [this]
    exact (act₂ h).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
      (hint L L.continuous x)
  have hC'cont : Continuous C' := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hK := hCc _ (isBounded_closedBall (x := (0 : H₁)) (r := ‖x₀‖ + 1))
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · exact Eventually.of_forall fun x => (hcomp C hC x).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
      refine ae_of_all _ fun g => ?_
      rw [LinearIsometryEquiv.norm_map]
      have hx' : act₁ g⁻¹ x ∈ closedBall (0 : H₁) (‖x₀‖ + 1) := by
        rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
        rw [mem_ball, dist_eq_norm] at hx
        have := norm_sub_norm_le x x₀
        linarith
      exact mem_closedBall_zero_iff.1 (hM (subset_closure ⟨_, hx', rfl⟩))
    · exact ae_of_all _ fun g =>
        ((act₂ g).continuous.comp (hC.comp (act₁ g⁻¹).continuous)).continuousAt
  have hC'c : ∀ s, Bornology.IsBounded s → IsCompact (closure (C' '' s)) := fun s hs => by
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    have hK := hCc _ (isBounded_closedBall (x := (0 : H₁)) (r := R))
    let T : Set H₂ :=
      (fun p : pin2 × H₂ => act₂ p.1 p.2) '' (Set.univ ×ˢ closure (C '' closedBall 0 R))
    have hT : IsCompact T := (isCompact_univ.prod hK).image
      (continuous_isometry_apply (act₂ ·) hc₂ continuous_fst continuous_snd)
    have hQ : IsCompact (closure (convexHull ℝ T)) :=
      hT.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
    refine hQ.of_isClosed_subset isClosed_closure (closure_minimal ?_ hQ.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    refine (convex_convexHull ℝ T).closure.integral_mem isClosed_closure
      (ae_of_all _ fun g => subset_closure (subset_convexHull ℝ T
        ⟨(g, C (act₁ g⁻¹ x)), ⟨Set.mem_univ _, subset_closure ⟨_, ?_, rfl⟩⟩, rfl⟩))
      (hint C hC x)
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 (hR hx)
  have hKc : IsCompact (closure ((L' - L) '' closedBall 0 1)) := by
    have hA := hCc _ (isBounded_closedBall (x := (0 : H₁)) (r := 1))
    have hB := hC'c _ (isBounded_closedBall (x := (0 : H₁)) (r := 1))
    have hS := (hA.prod hB).image (continuous_sub (G := H₂))
    refine hS.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS.isClosed)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(C y, C' y), ⟨subset_closure ⟨y, hy, rfl⟩, subset_closure ⟨y, hy, rfl⟩⟩, ?_⟩
    show C y - C' y = L' y - L y
    rw [sub_eq_sub_iff_add_eq_add, hsum y, add_comm]
  have hF : L'.IsFredholm := by
    have e : L' = L + (L' - L) := by abel
    rw [e]
    exact isFredholm_add_of_isCompact_closure_image L (L' - L) hL hKc
  exact ⟨L', C', hF, hC'cont, hC'c, hsum, hequiv⟩

/-- Under the source's hypotheses (I)–(III) with `SW = L + C` Pin(2)-equivariant alone (no
equivariance of `L` assumed), together with `0 < ε`, `‖SW 0‖ ≤ ε` and `‖SW x‖ ≤ ε → ‖x‖ ≤ R₀`
of (II), there is a `SeibergWittenMap` with the same actions, `R₀`, `ε` and the same map
`linearPart + compactPart = L + C`: the field `linearPart_equivariant` drops no printed map.
Hypotheses we add in formalising: the actions are linear, isometric and strongly continuous, the spaces
real and in `Type`, and `0 < ε`; agrees with the source as we read it where these hold; where they fail this
statement says nothing (`SeibergWittenMap` bears these as fields; as we read the page, it leaves open the topology and
linearity of the actions).
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((I)–(III) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem SeibergWittenMap.exists_of_map_equivariant {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] (act₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁)) (act₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂))
    (hc₁ : ∀ v, Continuous fun g => act₁ g v) (hc₂ : ∀ v, Continuous fun g => act₂ g v)
    (L : H₁ →L[ℝ] H₂) (hL : L.IsFredholm) (C : H₁ → H₂) (hC : Continuous C)
    (hCc : ∀ s, Bornology.IsBounded s → IsCompact (closure (C '' s))) (R₀ ε : ℝ) (hε : 0 < ε)
    (h0 : ‖L 0 + C 0‖ ≤ ε) (hR : ∀ x, ‖L x + C x‖ ≤ ε → ‖x‖ ≤ R₀)
    (hLC : ∀ g x, L (act₁ g x) + C (act₁ g x) = act₂ g (L x + C x)) :
    ∃ sw : SeibergWittenMap H₁ H₂, sw.act₁ = act₁ ∧ sw.act₂ = act₂ ∧ sw.R₀ = R₀ ∧ sw.ε = ε ∧
      ∀ x, sw.linearPart x + sw.compactPart x = L x + C x := by
  obtain ⟨L', C', hF, hC', hC'c, hsum, heq⟩ :=
    exists_equivariant_fredholm_compact_split act₁ act₂ hc₁ hc₂ L hL C hC hCc hLC
  let sw : SeibergWittenMap H₁ H₂ :=
    { act₁ := act₁
      act₂ := act₂
      continuous_act₁ := hc₁
      continuous_act₂ := hc₂
      linearPart := L'
      isFredholm := hF
      compactPart := C'
      continuous_compactPart := hC'
      isCompact_closure_image := hC'c
      R₀ := R₀
      ε := ε
      ε_pos := hε
      norm_map_zero_le := by rw [hsum]; exact h0
      norm_le_of_norm_map_le := fun x hx => hR x (by rwa [hsum] at hx)
      linearPart_equivariant := heq
      map_equivariant := fun g x => by rw [hsum, hsum, hLC] }
  exact ⟨sw, rfl, rfl, rfl, rfl, hsum⟩

end EquivariantSplit

end Quaternion
end
