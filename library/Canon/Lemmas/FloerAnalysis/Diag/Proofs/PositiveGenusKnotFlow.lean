/-
Flows of positive genus through a knot.
-/
import Canon.Bridge.Proofs.Heegaard.KnotExistence
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Flows of positive genus through a knot

The height from which a flow through a knot is built gets a birth with different signs at a point
off the knot.  This raises its genus by one, and the cancellation which leaves one source and one
sink keeps the genus, so every knot is carried by a flow with a saddle of index one: its diagram
has a circle of each kind.

## Main results

* `FloerAnalysis.Diag.exists_isBirth_of_not_isCriticalPoint`: a birth at a regular point.
* `FloerAnalysis.Diag.exists_heegaardFlow_carriesKnot_genus_pos`: the flow of positive genus.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Diag

open Canon Canon.BirthModel Canon.LinearZeroFlow MorseDynamics

variable {M : ClosedOrientedManifold 3}

/-- Near a regular point a Morse function takes a birth with different signs, inside any given
neighbourhood of the point. -/
theorem exists_isBirth_of_not_isCriticalPoint {f : M.carrier → ℝ} (hf : IsMorseFunction (𝓡 3) f)
    {p : M.carrier} (hp : ¬IsCriticalPoint (𝓡 3) f p) {W : Set M.carrier} (hW : IsOpen W)
    (hpW : p ∈ W) :
    ∃ (f' : M.carrier → ℝ) (a : ℝ) (χ : OpenPartialHomeomorph M.carrier Space),
      IsBirth f f' 1 (-1) a (f p) χ ∧ χ.source ⊆ W ∧ IsMorseFunction (𝓡 3) f' := by
  obtain ⟨φ, hφ, hpφ, hφW, hφf⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hW hpW
    hf.1.contMDiffOn fun h => hp ⟨hf.1.contMDiffAt.mdifferentiableAt (by simp), h⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hpφ)
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : Space) 128).image
    (flatCoord 1 (-1)).continuous).isBounded.exists_norm_le
  set a := r / (|R| + 1)
  have ha : 0 < a := by positivity
  -- the translated and scaled coordinates, read in those of the model
  set T : Space ≃ₜ Space := ((Homeomorph.addRight (-φ p)).trans
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))).trans (flatCoord 1 (-1)).symm
  have hTapp : ∀ y, T y = (flatCoord 1 (-1)).symm (a⁻¹ • (y + -φ p)) := fun _ => rfl
  have hT : ContDiff ℝ ∞ T := by
    rw [funext hTapp]
    exact (contDiff_flatCoord_symm 1 (-1)).comp
      ((contDiff_id.add contDiff_const).const_smul a⁻¹)
  have hTsymm : ∀ y, T.symm y = a • flatCoord 1 (-1) y + φ p := fun y => by
    simp [T, Homeomorph.addRight]
  have hT' : ContDiff ℝ ∞ T.symm := by
    rw [funext hTsymm]
    exact ((contDiff_flatCoord 1 (-1)).const_smul a).add contDiff_const
  set χ := φ.transHomeomorph T
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hφ T hT hT'
  have hball' : closedBall 0 128 ⊆ χ.target := fun y hy => by
    show T.symm y ∈ φ.target
    refine hball ?_
    rw [hTsymm, mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha.le]
    have h1 : ‖flatCoord 1 (-1) y‖ ≤ R := hR _ (mem_image_of_mem _ hy)
    calc a * ‖flatCoord 1 (-1) y‖ < a * (|R| + 1) :=
          mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) ha
      _ = r := div_mul_cancel₀ r (by positivity)
  have hflat : ∀ x ∈ χ.source, f x = a * flat 1 (-1) (χ x) + f p := fun x hx => by
    show _ = a * flat 1 (-1) (T (φ x)) + _
    rw [← flatCoord_apply_zero, hTapp, Homeomorph.apply_symm_apply]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, hφf x hx, hφf p hpφ]
    field_simp
    ring
  -- the birth
  set E : Space → ℝ := fun y => a * (height 1 (-1) 0 y - flat 1 (-1) y)
  have hE0 : ∀ y ∉ closedBall (0 : Space) 46, E y = 0 := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [E, height_zero_eq_flat 1 (-1) (show 2048 ≤ ‖y‖ ^ 2 by nlinarith)]
  set D : M.carrier → ℝ := χ.source.indicator fun x => E (χ x)
  have h46 : closedBall (0 : Space) 46 ⊆ χ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball'
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    (contMDiff_indicator_chart hχ (X := fun q => E q.2)
      ((contDiff_const.mul ((contDiff_height 1 (-1) 0).sub (contDiff_flat 1 (-1)))).comp
        contDiff_snd).contDiffOn
      (isCompact_closedBall _ _) h46 fun _ z _ hz => hE0 z hz).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hbirth : IsBirth f (fun x => f x + D x) 1 (-1) a (f p) χ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := ha
      mem_atlas := hχ
      closedBall_subset := hball'
      eq_flat := hflat
      eq_height := fun x hx => by
        simp only [D, indicator_of_mem hx, E, hflat x hx]
        ring
      eq_outside := fun x hx => by simp [D, indicator_of_notMem hx] }
  exact ⟨_, a, χ, hbirth, hφW, isMorseFunction_of_height hbirth.sq hbirth.sq' ha.ne' hχ
    (hf.1.add hD) hf hbirth.eq_height fun x hx =>
      hbirth.eventuallyEq (x := x) fun ⟨y, hy, hyx⟩ => hx (hyx ▸ χ.map_target (h46 hy))⟩

/-- The properties of the height of a knot from which a flow through it is built: Morse charts at
all critical points, a minimum and a maximum in charts along whose first axis the knot runs, and
the height `1/2 - re z / 4` with no other critical point on the knot. -/
structure IsAdaptedHeight (K : Circle → M.carrier) (f : M.carrier → ℝ)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) : Prop where
  isMorse : IsMorseFunction (𝓡 3) f
  chart₀ : IsMorseChart f (K 1) 0 ψ₀
  chart₁ : IsMorseChart f (K (-1)) 3 ψ₁
  axis₀ : ∀ x ∈ ψ₀.source, x ∈ range K ↔ perp (ψ₀ x) = 0
  axis₁ : ∀ x ∈ ψ₁.source, x ∈ range K ↔ perp (ψ₁ x) = 0
  value : ∀ z : Circle, f (K z) = 1 / 2 - (z : ℂ).re / 4
  critical : ∀ z, IsCriticalPoint (𝓡 3) f (K z) → z = 1 ∨ z = -1
  exists_chart : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i φ, IsMorseChart (n := 3) f p i φ

/-- A point of the circle of real part at least one is `1`. -/
private theorem eq_one_of_one_le_re {z : Circle} (h : 1 ≤ (z : ℂ).re) : z = 1 := by
  have h2 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have him : (z : ℂ).im = 0 := by nlinarith [sq_nonneg (z : ℂ).im]
  exact Subtype.ext (Complex.ext (by simp only [Circle.coe_one, Complex.one_re]; nlinarith)
    (by simp [him]))

variable {K : Circle → M.carrier} {f : M.carrier → ℝ}
  {ψ₀ ψ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}

/-- An adapted height gives a flow with one source and one sink through the knot, with as many
saddles of index one as the genus of the height. -/
theorem IsAdaptedHeight.exists_heegaardFlow [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hA : IsAdaptedHeight K f ψ₀ ψ₁) :
    ∃ H : HeegaardFlow M, H.toLinearZeroFlow.CarriesKnot K ∧
      ((H.zeros 1).card : ℤ) = splittingGenus f := by
  obtain ⟨hf, hψ₀, hψ₁, hax₀, hax₁, hfK, hcrit, hcharts⟩ := hA
  obtain ⟨X, hX, htan⟩ :=
    exists_isGradientLike_tangent hK hf hψ₀ hψ₁ hax₀ hax₁ hfK hcrit hcharts
  have hC2 : ∀ p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f p := fun p =>
    hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hz : ∀ {Z p i φ}, IsGradientLike f Z → IsMorseChart (n := 3) f p i φ → i ≤ 3 →
      IsLinearZero Z p i := fun {Z p i φ} hZ hφ hi =>
    hZ.isLinearZero_of_hasMorseIndex (hφ.isNondegenerateCriticalPoint (hC2 p)).2.2.1 ⟨hi, φ, hφ⟩
  have hno : ∀ x ∈ range K, ¬IsLinearZero X x 1 ∧ ¬IsLinearZero X x 2 := by
    rintro x ⟨z, rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      rcases hcrit z (hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero) with rfl | rfl
    exacts [absurd ((hz hX hψ₀ (by omega)).unique h) (by omega),
      absurd ((hz hX hψ₁ le_rfl).unique h) (by omega),
      absurd ((hz hX hψ₀ (by omega)).unique h) (by omega),
      absurd ((hz hX hψ₁ le_rfl).unique h) (by omega)]
  obtain ⟨X', φ', h', hφ', hXK, -, hB⟩ := hX.exists_branches_to_extrema hf
    (K₀ := range K) (isCompact_range hK.isEmbedding.continuous).isClosed hno
  have hmem : ∀ t z, φ' t (K z) ∈ range K := flow_mem_range_of_tangent hK h'.1 hφ' fun z => by
    rw [hXK ⟨z, rfl⟩]
    exact htan z
  have hend : ∀ {z : Circle} {l : Filter ℝ} [l.NeBot] {p : M.carrier},
      IsCriticalPoint (𝓡 3) f p → Tendsto (fun t => φ' t (K z)) l (𝓝 p) →
      p = K 1 ∨ p = K (-1) := fun {z l _ p} hp hlim => by
    obtain ⟨w, rfl⟩ := (isCompact_range hK.isEmbedding.continuous).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun t => hmem t z)
    exact (hcrit w hp).imp (congrArg K) (congrArg K)
  have hmono : ∀ z : Circle, Monotone fun t => f (φ' t (K z)) := fun z =>
    h'.monotone_height hφ' hf.1 (K z)
  set L := h'.linearZeroFlow hf hφ'
  have hc : L.CarriesKnot K := by
    refine ⟨hK.isEmbedding.continuous, hK.isEmbedding.injective,
      (h'.mem_linearZeroFlow_zeros hf hφ').2 (hz h' hψ₀ (by omega)),
      (h'.mem_linearZeroFlow_zeros hf hφ').2 (hz h' hψ₁ le_rfl), hmem, fun z hz => ?_,
      fun z hz => ?_⟩
    · obtain ⟨p, hp, hlim⟩ := h'.exists_tendsto_atBot hφ' hf (K z)
      rcases hend hp hlim with rfl | rfl
      · exact hlim
      · have hle := (hmono z).le_of_tendsto ((hf.1.continuous.tendsto _).comp hlim) 0
        simp only [hφ'.map_zero, hfK, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
          Complex.one_re] at hle
        have h1 : 1 ≤ ((-z : Circle) : ℂ).re := by
          simp only [Circle.coe_neg, Complex.neg_re]
          linarith
        exact absurd (by rw [← eq_one_of_one_le_re h1, neg_neg]) hz
    · obtain ⟨p, hp, hlim⟩ := h'.exists_tendsto_atTop hφ' hf (K z)
      rcases hend hp hlim with rfl | rfl
      · have hle := (hmono z).ge_of_tendsto ((hf.1.continuous.tendsto _).comp hlim) 0
        simp only [hφ'.map_zero, hfK, Circle.coe_one, Complex.one_re] at hle
        exact absurd (eq_one_of_one_le_re (by linarith)) hz
      · exact hlim
  have hgenus : L.genus = splittingGenus f := by
    refine LinearZeroFlow.genus_eq_splittingGenus (fun i p hp => h'.isCriticalPoint_of_field_eq_zero
      ((h'.mem_linearZeroFlow_zeros hf hφ').1 hp).field_eq_zero) fun p hp => ?_
    obtain ⟨i, φ, hφ⟩ := hcharts p hp
    have hφ₃ : IsMorseChart f p (min i 3) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.1, fun x hx => by
      rw [hφ.2.2.2 x hx]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      simp [morseSign, l.isLt]⟩
    exact ⟨_, (h'.mem_linearZeroFlow_zeros hf hφ').2 (hz h' hφ₃ (min_le_right i 3)),
      hφ₃.isLowCritical_iff (hC2 p), hφ₃.forall_pos_iff⟩
  obtain ⟨H, hH, hHg⟩ := exists_heegaardFlow_of_cancelKeeps (cancelKeeps_carriesKnot K)
    (cancelKeeps_carriesKnot (M := M.reverse) fun z => K (-z)) (fun _ h => h.reverse)
    (fun H' h => by
      have h' := h.reverse
      simp only [neg_neg] at h'
      exact ⟨h'.continuous, h'.injective, h'.source_mem, h'.sink_mem, h'.flow_mem,
        h'.tendsto_atBot, h'.tendsto_atTop⟩) L hB hc
  refine ⟨H, hH, ?_⟩
  rw [← hgenus, ← hHg, LinearZeroFlow.genus, H.card_zeros_zero]
  simp

/-- An adapted height becomes one of the next genus. -/
theorem IsAdaptedHeight.exists_genus_succ (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (hA : IsAdaptedHeight K f ψ₀ ψ₁) :
    ∃ (g : M.carrier → ℝ)
      (φ₀ φ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))),
      IsAdaptedHeight K g φ₀ φ₁ ∧ splittingGenus g = splittingGenus f + 1 := by
  classical
  have hKc : IsClosed (range K) := (isCompact_range hK.isEmbedding.continuous).isClosed
  -- a regular point off the knot
  obtain ⟨p, hpK, hp⟩ : ∃ p, p ∉ range K ∧ ¬IsCriticalPoint (𝓡 3) f p := by
    by_contra! hcon
    let γ : Option {p | IsCriticalPoint (𝓡 3) f p} → ℝ → M.carrier :=
      fun o => o.elim (K ∘ Circle.exp) fun p _ => p.1
    have : Finite {p | IsCriticalPoint (𝓡 3) f p} := hA.isMorse.finite_setOf_isCriticalPoint
    have h := interior_eq_empty_of_subset_curves (I := 𝓡 3) (γ := γ) (s := fun _ => univ)
      (K := univ) (by simp) (fun o t _ => by
        cases o
        · exact ((hK.isImmersion.contMDiff.comp contMDiff_circleExp).of_le (by simp)).contMDiffAt
        · exact contMDiffAt_const)
      fun x _ => by
        by_cases hx : x ∈ range K
        · obtain ⟨z, rfl⟩ := hx
          exact mem_iUnion.2 ⟨none, z.1.arg, mem_univ _, by simp [γ, Circle.exp_arg]⟩
        · exact mem_iUnion.2 ⟨some ⟨x, hcon x hx⟩, 0, mem_univ _, rfl⟩
    rw [interior_univ] at h
    exact (h ▸ notMem_empty (K 1)) (mem_univ _)
  obtain ⟨F, hF, hFc, hFK⟩ := exists_mem_nhds_isClosed_subset (hKc.isOpen_compl.mem_nhds hpK)
  obtain ⟨f', a, χ, hb, hχW, hf'⟩ := exists_isBirth_of_not_isCriticalPoint hA.isMorse hp
    isOpen_interior (mem_interior_iff_mem_nhds.2 hF)
  -- away from the birth, where the knot is, nothing has changed
  set O := Fᶜ
  have hO : IsOpen O := hFc.isOpen_compl
  have hKO : ∀ z, K z ∈ O := fun z hz => hFK hz ⟨z, rfl⟩
  have hfO : ∀ x ∈ O, f' x = f x := fun x hx =>
    hb.eq_outside x fun hxs => hx (interior_subset (hχW hxs))
  have hc₀ : IsMorseChart f' (K 1) 0 (ψ₀.restr O) := hA.chart₀.restr hO (hKO 1) hfO
  have hc₁ : IsMorseChart f' (K (-1)) 3 (ψ₁.restr O) := hA.chart₁.restr hO (hKO (-1)) hfO
  have hcrit' : ∀ z, IsCriticalPoint (𝓡 3) f' (K z) → z = 1 ∨ z = -1 := fun z hz =>
    hA.critical z ((isCriticalPoint_iff_of_eventuallyEq
      ((eventually_of_mem (hO.mem_nhds (hKO z)) hfO : f' =ᶠ[𝓝 (K z)] f))).1 hz)
  obtain ⟨D₀, hD₀, hpD₀, hD₀s⟩ := exists_compact_subset (ψ₀.restr O).open_source hc₀.2.1
  obtain ⟨D₁, hD₁, hpD₁, hD₁s⟩ := exists_compact_subset (ψ₁.restr O).open_source hc₁.2.1
  set C := range K ∪ D₀ ∪ D₁
  have hCc : IsClosed C := (hKc.union hD₀.isClosed).union hD₁.isClosed
  obtain ⟨g, hg, hgC, hgH, hiff, hcharts⟩ :=
    exists_isMorseFunction_forall_isMorseChart hf' hCc
  have hend : ∀ {q D i} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))},
      IsMorseChart f' q i φ → q ∈ interior D → D ⊆ C →
        IsMorseChart g q i (φ.restr (interior D)) := fun hφ hq hD =>
    hφ.restr isOpen_interior hq fun x hx => hgC (hD (interior_subset hx))
  refine ⟨g, (ψ₀.restr O).restr (interior D₀), (ψ₁.restr O).restr (interior D₁),
    ⟨hg, hend hc₀ hpD₀ (subset_union_right.trans subset_union_left),
      hend hc₁ hpD₁ subset_union_right, fun x hx => ?_, fun x hx => ?_, fun z => ?_,
      fun z hz => hcrit' z ((hiff _).1 hz), fun q hq => ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior, ψ₀.restr_source' _ hO] at hx
    exact hA.axis₀ x hx.1.1
  · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior, ψ₁.restr_source' _ hO] at hx
    exact hA.axis₁ x hx.1.1
  · rw [hgC (Or.inl (Or.inl ⟨z, rfl⟩)), hfO _ (hKO z), hA.value]
  · by_cases hqC : q ∈ C
    · rcases hqC with (⟨z, rfl⟩ | hq') | hq'
      · rcases hcrit' z ((hiff _).1 hq) with rfl | rfl
        exacts [⟨_, _, hend hc₀ hpD₀ (subset_union_right.trans subset_union_left)⟩,
          ⟨_, _, hend hc₁ hpD₁ subset_union_right⟩]
      · obtain rfl : q = K 1 := hc₀.eq_of_isCriticalPoint (hD₀s hq') ((hiff q).1 hq)
        exact ⟨_, _, hend hc₀ hpD₀ (subset_union_right.trans subset_union_left)⟩
      · obtain rfl : q = K (-1) := hc₁.eq_of_isCriticalPoint (hD₁s hq') ((hiff q).1 hq)
        exact ⟨_, _, hend hc₁ hpD₁ subset_union_right⟩
    · exact hcharts q ((hiff q).1 hq) hqC
  · have key : ∀ P : (Space →L[ℝ] Space →L[ℝ] ℝ) → Prop,
        {x | IsCriticalPoint (𝓡 3) g x ∧ P (chartHessian (𝓡 3) g x)} =
          {x | IsCriticalPoint (𝓡 3) f' x ∧ P (chartHessian (𝓡 3) f' x)} := fun P => by
      ext x
      exact ⟨fun h => ⟨(hiff x).1 h.1, hgH x ((hiff x).1 h.1) ▸ h.2⟩,
        fun h => ⟨(hiff x).2 h.1, (hgH x h.1).symm ▸ h.2⟩⟩
    have hlow : {x | IsLowCritical g x} = {x | IsLowCritical f' x} :=
      key fun H => ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space, ∀ v, v ≠ 0 → 0 < H (L v) (L v)
    have hsum := hb.splittingGenus_eq hA.isMorse.1 hf'.1 hA.isMorse
    rw [if_neg (by norm_num)] at hsum
    rw [← hsum, splittingGenus, splittingGenus, hlow,
      key fun H => ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < H v v]

/-- **Flows of positive genus through a knot.** Every smoothly embedded circle in a connected
closed oriented three-manifold is carried by a flow with one source, one sink and at least one
saddle of index one. -/
theorem exists_heegaardFlow_carriesKnot_genus_pos (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {K : Circle → M.carrier}
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ H : HeegaardFlow M, H.toLinearZeroFlow.CarriesKnot K ∧ 0 < (H.zeros 1).card := by
  obtain ⟨f, ψ₀, ψ₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_isMorseFunction_adapted hK
  have hA : IsAdaptedHeight K f ψ₀ ψ₁ := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨g, φ₀, φ₁, hB, hgenus⟩ := hA.exists_genus_succ hK
  obtain ⟨H₀, -, e₀⟩ := hA.exists_heegaardFlow hK
  obtain ⟨H, hH, e⟩ := hB.exists_heegaardFlow hK
  exact ⟨H, hH, by omega⟩

end FloerAnalysis.Diag

end
