/-
The number of sheets of a holomorphic function over a ring.
-/
import Canon.Lemmas.BareCurves.BoundarySpeed
import Canon.Lemmas.BareCurves.Ring.Sheets

/-!
# The degree over a ring

A holomorphic function on a compact surface whose boundary values lie on two circles covers the ring
between them with a number of sheets.

## Main result

* `BareCurves.exists_degree`: the number of sheets; for one sheet the function is an isomorphism.
-/

open BorderedRiemannSurface Complex Filter Function Manifold MeasureTheory Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

section BareMap

variable {L : Set ℂ} {u : BareMap L} {r R : ℝ}

/-- The values near a point are all values in the ring nearby. -/
private theorem eventually_mem_image_ring (hu : IsHolomorphicFunction u.toFun) (hr : 0 ≤ r)
    (hrR : r < R) (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) {p : u.carrier} {U : Set u.carrier} (hU : U ∈ 𝓝 p) :
    ∀ᶠ w in 𝓝 (u.toFun p), ‖w‖ ∈ Icc r R → w ∈ u.toFun '' U := by
  have hm := norm_mem_ring hu hr hrR hb h0
  have hc := hu.1.continuous.norm.continuousAt (x := p)
  by_cases hp : p ∈ (𝓡∂ 2).interior u.carrier
  · have h1 := nhds_le_map_nhds (v := u.toFun) (fun e he z hz =>
      (differentiableAt_comp_symm_of_turn he hz.1 hz.2 (hu.1.mdifferentiableAt (by simp))
        (mvfderiv_turn (hu.2 _))).differentiableWithinAt) hp fun h => by
      obtain ⟨q, hq, hqp⟩ := u.isBare p
      exact hqp (eq_of_eventually_eq hu.1 (fun q _ => .of_forall hu.2) h q hq)
    exact mem_of_superset (h1 (image_mem_map hU)) fun w hw _ => hw
  have hp' : p ∈ (𝓡∂ 2).boundary u.carrier := by
    rwa [← ModelWithCorners.compl_interior]
  rcases hb p hp' with h | ⟨hr0, h⟩
  · refine (eventually_mem_image hu.1 hp' (norm_ne_zero_iff.1 (by rw [h]; linarith))
      (fun q _ => .of_forall hu.2) (.of_forall fun q => h ▸ (hm q).2) ?_ (u.isBare p) hU).mono
        fun w hw hwr => hw (h ▸ hwr.2)
    filter_upwards [continuousAt_const.eventually_lt hc (h ▸ hrR)] with q hq hqb
    exact ((hb q hqb).resolve_right fun h => hq.ne' h.2).trans h.symm
  · have h0 (q) := h0 q hr0
    have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (u.toFun p)⁻¹ := fun q =>
      ((contDiffAt_inv ℂ (h0 q)).restrict_scalars ℝ).contMDiffAt.comp q (hu.1 q)
    have h2 := eventually_mem_image h1 hp' (inv_ne_zero (h0 p)) (fun q _ => .of_forall fun x => by
      rw [partialDeriv_inv hu.1 (h0 x), partialDeriv_inv hu.1 (h0 x), hu.2]
      ring) (.of_forall fun q => by
      rw [norm_inv, norm_inv, h]
      exact inv_anti₀ hr0 (hm q).1) (by
      filter_upwards [hc.eventually_lt continuousAt_const (h ▸ hrR)] with q hq hqb
      rw [norm_inv, norm_inv, h, ((hb q hqb).resolve_left hq.ne).2]) (by
      obtain ⟨q, hq, hqp⟩ := u.isBare p
      exact ⟨q, hq, fun h => hqp (inv_injective h)⟩) hU
    filter_upwards [(tendsto_inv₀ (h0 p)).eventually h2] with w hw hwr
    obtain ⟨q, hq, hqw⟩ := hw (by
      rw [norm_inv, norm_inv, h]
      exact inv_anti₀ hr0 hwr.1)
    exact ⟨q, hq, inv_injective hqw⟩

/-- A neighbourhood of a point of a ring contains an open part of the ring. -/
private theorem volume_inter_ring_pos (hrR : r < R) {w : ℂ} (hr : 0 ≤ r) (hw : ‖w‖ ∈ Icc r R)
    {D : Set ℂ} (hD : D ∈ 𝓝 w) : 0 < volume (D ∩ {w | ‖w‖ ∈ Icc r R}) := by
  have h1 : Continuous fun s : ℝ => (s : ℂ) * exp (arg w * I) := by fun_prop
  have h2 := map_mem_closure h1 ((closure_Ioo hrR.ne).symm ▸ hw) (t := {w | ‖w‖ ∈ Ioo r R})
    fun s hs => by simpa [norm_exp, abs_of_pos (hr.trans_lt hs.1)] using hs
  rw [norm_mul_exp_arg_mul_I] at h2
  obtain ⟨O, hOD, hO, hwO⟩ := mem_nhds_iff.1 hD
  exact ((hO.inter (isOpen_Ioo.preimage continuous_norm)).measure_pos volume
    (mem_closure_iff.1 h2 O hO hwO)).trans_le
      (measure_mono (inter_subset_inter hOD (preimage_mono Ioo_subset_Icc_self)))

variable {μ : Measure u.carrier} {d : ℕ}

/-- Each part of the domain covers a part of the ring. -/
private theorem exists_nhds_volume_le (hu : IsHolomorphicFunction u.toFun)
    (hμ : IsAreaMeasure u planeForm μ) (hr : 0 ≤ r) (hrR : r < R)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) {p : u.carrier} {U : Set u.carrier} (hU : U ∈ 𝓝 p) :
    ∀ᶠ D in (𝓝 (u.toFun p)).smallSets, IsOpen D →
      volume (D ∩ {w : ℂ | ‖w‖ ∈ Icc r R}) ≤ μ (interior U ∩ u.toFun ⁻¹' D) ∧
        (Injective u.toFun → μ (u.toFun ⁻¹' D) ≤ volume (D ∩ {w : ℂ | ‖w‖ ∈ Icc r R})) := by
  obtain ⟨N, hN, hNA⟩ := exists_nhds_volume_image_le hu hμ p
  have h1 := eventually_mem_image_ring hu hr hrR hb h0 (interior_mem_nhds.2 (inter_mem hU hN))
  filter_upwards [h1.smallSets] with D hD hDo
  have h2 : MeasurableSet (interior (U ∩ N) ∩ u.toFun ⁻¹' D) :=
    (_root_.isOpen_interior.inter (hDo.preimage hu.1.continuous)).measurableSet
  have h3 : u.toFun '' (interior (U ∩ N) ∩ u.toFun ⁻¹' D) = D ∩ {w : ℂ | ‖w‖ ∈ Icc r R} := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hq.2, norm_mem_ring hu hr hrR hb h0 q⟩
    · obtain ⟨q, hq, rfl⟩ := hD w hw.1 hw.2
      exact ⟨q, ⟨hq, hw.1⟩, rfl⟩
  have h4 := hNA _ (inter_subset_left.trans (interior_subset.trans inter_subset_right)) h2
  rw [h3] at h4
  refine ⟨h4.1.trans (measure_mono (inter_subset_inter_left _
    (interior_mono inter_subset_left))), fun hi => le_of_eq_of_le ?_ (h4.2 hi.injOn)⟩
  congr 1
  refine (inter_eq_right.2 fun q hq => ?_).symm
  obtain ⟨q', hq', h5⟩ := hD _ hq (norm_mem_ring hu hr hrR hb h0 q)
  exact hi h5 ▸ hq'

/-- Two points with the same value lie in different sheets. -/
private theorem two_le_of_eq (hu : IsHolomorphicFunction u.toFun)
    (hμ : IsAreaMeasure u planeForm μ) (hr : 0 ≤ r) (hrR : r < R)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0)
    (hd : μ.map u.toFun = (d : ENNReal) • volume.restrict {w : ℂ | ‖w‖ ∈ Icc r R})
    {p q : u.carrier} (hpq : p ≠ q) (h : u.toFun p = u.toFun q) : 2 ≤ d := by
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  have h1 := exists_nhds_volume_le hu hμ hr hrR hb h0 (hU.mem_nhds hpU)
  have h2 := exists_nhds_volume_le hu hμ hr hrR hb h0 (hV.mem_nhds hqV)
  rw [← h] at h2
  obtain ⟨s, hs, hD⟩ := eventually_smallSets.1 (h1.and h2)
  have h3 := hD _ interior_subset
  have hDo : IsOpen (interior s) := _root_.isOpen_interior
  have h4 := add_le_add (h3.1 hDo).1 (h3.2 hDo).1
  have h5 : μ (u.toFun ⁻¹' interior s) = d * volume (interior s ∩ {w : ℂ | ‖w‖ ∈ Icc r R}) := by
    rw [← Measure.map_apply hu.1.continuous.measurable hDo.measurableSet, hd, Measure.smul_apply,
      Measure.restrict_apply hDo.measurableSet, smul_eq_mul]
  rw [← measure_union (hUV.mono (inter_subset_left.trans interior_subset)
    (inter_subset_left.trans interior_subset)) (_root_.isOpen_interior.inter
      (hDo.preimage hu.1.continuous)).measurableSet, ← two_mul] at h4
  have h6 := h4.trans
    ((measure_mono (union_subset inter_subset_right inter_subset_right)).trans_eq h5)
  have h7 := volume_inter_ring_pos hrR hr (norm_mem_ring hu hr hrR hb h0 p) (interior_mem_nhds.2 hs)
  have := hμ.1
  have h8 := ((h3.1 hDo).1.trans_lt (measure_lt_top μ _)).ne
  exact_mod_cast (ENNReal.mul_le_mul_iff_left h7.ne' h8).1 h6

/-- A form on the plane is a multiple of the area form. -/
private theorem eq_smul_form (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (w : ℂ) :
    α = α ![1, I] • planeForm.toFun w := by
  have key (β : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → ℂ) : β v = β ![1, I] * basisOneI.det v := by
    have h := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det basisOneI β.toAlternatingMap) v
    rwa [coe_basisOneI] at h
  ext v
  have h1 := (planeForm_apply w 1 I).trans (by simp : _ = (1 : ℝ))
  exact (key α v).trans (congrArg (α ![1, I] * ·)
    ((key _ v).trans ((congrArg (· * _) h1).trans (one_mul _))).symm)

/-- The derivative of a holomorphic function is injective where it does not vanish. -/
private theorem injective_mfderiv (hu : IsHolomorphicFunction u.toFun) {p : u.carrier}
    (h : partialDeriv u.toFun 1 p ≠ 0) : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) u.toFun p) := by
  have key (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
      (h0 : T (EuclideanSpace.single 0 1) = I * T (EuclideanSpace.single 1 1))
      (h1 : T (EuclideanSpace.single 1 1) ≠ 0) : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    have h2 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [h2, map_add, map_smul, map_smul, h0, real_smul, real_smul, ← mul_assoc, ← add_mul] at hv
    have h3 := (mul_eq_zero.1 hv).resolve_right h1
    have h4 := congrArg im h3
    have h5 := congrArg re h3
    ext k
    fin_cases k
    · simpa using h4
    · simpa using h5
  exact key _ (hu.2 p) h

/-- On the boundary the derivative does not vanish. -/
private theorem partialDeriv_ne_zero (hu : IsHolomorphicFunction u.toFun) (hr : 0 ≤ r)
    (hrR : r < R) (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
    partialDeriv u.toFun 1 p ≠ 0 := by
  have hne : ¬∀ q ∈ connectedComponent p, u.toFun q = u.toFun p := fun h => by
    obtain ⟨q, hq, hqp⟩ := u.isBare p
    exact hqp (h q hq)
  rcases hr.eq_or_lt with rfl | hr
  · have hb' (q) (hq : q ∈ (𝓡∂ 2).boundary u.carrier) : ‖u.toFun q‖ = R :=
      (hb q hq).resolve_right fun h => h.1.false
    have hp0 : u.toFun p ≠ 0 := norm_ne_zero_iff.1 (by
      rw [hb' p hp]
      exact hrR.ne')
    obtain ⟨c, hc, h1⟩ := (exists_partialDeriv_eq hu.1 hp hp0 (fun q _ => .of_forall hu.2)
      (.of_forall fun q => hb' p hp ▸ (norm_mem_ring hu le_rfl hrR hb h0 q).2)
      (.of_forall fun q hq => (hb' q hq).trans (hb' p hp).symm)).resolve_left hne
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hc.ne') I_ne_zero) hp0
  · obtain ⟨c, hc, h1⟩ := ((norm_mem_and_speed_pos hu.1 (fun q => h0 q hr) hr
      (half_pos (sub_pos.2 hrR)) (by linarith) (fun q _ => hu.2 q)
        fun q hq => (hb q hq).symm.imp_left And.right).2 p hp).resolve_left hne
    rw [h1]
    refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ?_) I_ne_zero) (h0 p hr)
    split_ifs
    exacts [hc.ne', (neg_lt_zero.2 hc).ne]

/-- The theorem for bare maps. -/
private theorem exists_sheets (hu : IsHolomorphicFunction u.toFun) (hr : 0 ≤ r) (hrR : r < R)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) :
    ∃ d : ℕ, (∀ τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ τ →
        Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
          (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) u.toFun τ) =
            d * ∫ w in {w : ℂ | ‖w‖ ∈ Icc r R}, τ w ![1, I]) ∧
      (d = 0 → IsEmpty u.carrier) ∧ (Injective u.toFun → d ≤ 1) ∧
      (d = 1 → Injective u.toFun ∧ range u.toFun = {w | ‖w‖ ∈ Icc r R} ∧
        ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) u.toFun p)) := by
  obtain ⟨μ, hμ⟩ := (isTameMap_plane hu).exists_isAreaMeasure
  obtain ⟨d, hd⟩ := exists_map_eq_smul_volume hu hμ hr hrR hb h0
  have hm := hu.1.continuous.measurable
  have hD {D : Set ℂ} (h : IsOpen D) : μ (u.toFun ⁻¹' D) =
      d * volume (D ∩ {w : ℂ | ‖w‖ ∈ Icc r R}) := by
    rw [← Measure.map_apply hm h.measurableSet, hd, Measure.smul_apply,
      Measure.restrict_apply h.measurableSet, smul_eq_mul]
  have hi (hd1 : d = 1) : Injective u.toFun := fun p q h => by_contra fun hpq => by
    have := two_le_of_eq hu hμ hr hrR hb h0 hd hpq h
    omega
  refine ⟨d, fun τ hτ => ?_, ?_, fun hi => ?_, fun hd1 => ⟨hi hd1, ?_, fun p => ?_⟩⟩
  · let φ (w : ℂ) : ℝ := τ w ![1, I]
    have hφ : Continuous φ :=
      (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, I]).continuous.comp hτ.continuous
    have h1 : pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) u.toFun τ = fun p => φ (u.toFun p) •
        pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) u.toFun planeForm.toFun p := by
      ext p v
      exact DFunLike.congr_fun (eq_smul_form (τ (u.toFun p)) (u.toFun p)) _
    rw [h1]
    refine (hμ.2 _ (hφ.comp hu.1.continuous)).symm.trans ?_
    refine (integral_map hm.aemeasurable hφ.aestronglyMeasurable).symm.trans ?_
    rw [hd, integral_smul_measure]
    simp [φ]
  · rintro rfl
    by_contra h
    obtain ⟨p⟩ := not_isEmpty_iff.1 h
    obtain ⟨s, hs, h1⟩ := eventually_smallSets.1
      (exists_nhds_volume_le hu hμ hr hrR hb h0 (univ_mem : univ ∈ 𝓝 p))
    have h2 := (h1 _ interior_subset _root_.isOpen_interior).1
    rw [interior_univ, univ_inter, hD _root_.isOpen_interior, Nat.cast_zero, zero_mul] at h2
    exact (volume_inter_ring_pos hrR hr (norm_mem_ring hu hr hrR hb h0 p)
      (interior_mem_nhds.2 hs)).not_ge h2
  · rcases isEmpty_or_nonempty u.carrier with h | ⟨⟨p⟩⟩
    · have h1 := hD isOpen_univ
      rw [Subsingleton.elim (u.toFun ⁻¹' univ) ∅, measure_empty, eq_comm, mul_eq_zero] at h1
      have h2 := h1.resolve_right (volume_inter_ring_pos (w := R) hrR hr (by
        simp [abs_of_pos (hr.trans_lt hrR), hrR.le]) univ_mem).ne'
      rw [Nat.cast_eq_zero] at h2
      omega
    obtain ⟨s, hs, h1⟩ := eventually_smallSets.1
      (exists_nhds_volume_le hu hμ hr hrR hb h0 (univ_mem : univ ∈ 𝓝 p))
    have h2 := h1 _ interior_subset _root_.isOpen_interior
    rw [interior_univ, univ_inter] at h2
    have := hμ.1
    have h3 := (h2.1.trans_lt (measure_lt_top μ _)).ne
    have h4 := h2.2 hi
    rw [hD _root_.isOpen_interior] at h4
    have h5 := (volume_inter_ring_pos hrR hr (norm_mem_ring hu hr hrR hb h0 p)
      (interior_mem_nhds.2 hs)).ne'
    exact_mod_cast (ENNReal.mul_le_mul_iff_left h5 h3).1 (h4.trans_eq (one_mul _).symm)
  · refine Subset.antisymm (range_subset_iff.2 (norm_mem_ring hu hr hrR hb h0)) fun w hw => ?_
    by_contra h
    have h1 : IsOpen (range u.toFun)ᶜ := (isCompact_range hu.1.continuous).isClosed.isOpen_compl
    have h2 := hD h1
    rw [preimage_compl, preimage_range, compl_univ, measure_empty, hd1, Nat.cast_one, one_mul] at h2
    exact (volume_inter_ring_pos hrR hr hw (h1.mem_nhds h)).ne h2
  · by_cases hp : p ∈ (𝓡∂ 2).interior u.carrier
    · exact injective_mvfderiv_of_mem_interior isOpen_univ hp (mem_univ p)
        (fun q _ => hu.1.mdifferentiableAt (by simp)) (fun q _ => mvfderiv_turn (hu.2 q))
          (hi hd1).injOn
    · rw [← ModelWithCorners.compl_boundary, notMem_compl_iff] at hp
      exact injective_mfderiv hu (partialDeriv_ne_zero hu hr hrR hb h0 hp)

end BareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **The number of sheets.** A holomorphic function with its boundary values on the circles of
radius `r` and `R` (for `r = 0` on one circle) covers the ring with a number `d` of sheets; for
`d = 1` it is an isomorphism. -/
theorem exists_degree {f : S → ℂ} (hf : IsHolomorphicFunction f) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = R ∨ 0 < r ∧ ‖f p‖ = r)
    (hf0 : ∀ p, 0 < r → f p ≠ 0) (hne : ∀ p, ∃ q ∈ connectedComponent p, f q ≠ f p) :
    ∃ d : ℕ, (∀ τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ τ →
        Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
          (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) f τ) =
            d * ∫ w in {w : ℂ | ‖w‖ ∈ Icc r R}, τ w ![1, Complex.I]) ∧
      (d = 0 → IsEmpty S) ∧ (Function.Injective f → d ≤ 1) ∧
      (d = 1 → Function.Injective f ∧ range f = {w | ‖w‖ ∈ Icc r R} ∧
        ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)) :=
  exists_sheets (u := (⟨S, f, hf.1.continuous, hb, hne⟩ : BareMap
    {w : ℂ | ‖w‖ = R ∨ 0 < r ∧ ‖w‖ = r})) hf hr hrR hb hf0

end BareCurves
