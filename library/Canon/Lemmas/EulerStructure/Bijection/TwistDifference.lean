/-
A vector field and its twist along a curve differ by the curve.
-/
import Canon.EulerStructure.Translate
import Canon.Lemmas.EulerStructure.Correspondence.HomologousTrace
import Canon.Lemmas.EulerStructure.Correspondence.IndexInCoordinates
import Canon.Lemmas.EulerStructure.TwistSmooth

/-!
# The difference of a vector field and its twist

A field which runs against a curve near it is turned over inside a regular neighbourhood of the
curve, so as to run along it.  On the segment between the two fields there is a zero only halfway
and on the curve.  A field between them, nearer to the first one on one half of the curve and nearer
to the second one on the other half, has two zeros of opposite indices, and the chains which are
traced on the way from the first field to the second one add up to the curve.

## Main definitions

* `VectorFieldTrace.coreArc`: the arcs of the curve.

## Main results

* `VectorFieldTrace.differ_of_twist`: the difference of a field and its twist.
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure Manifold3.ZeroSurgery
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

/-! ### The field between the two fields, in coordinates -/

/-- The coordinates of a field between a field and its twist. -/
def betweenCoords (p : ℝ × ℂ) : ℝ × ℂ :=
  (1 - (1 + Real.cos p.1) / 2) • (-1, 0) + ((1 + Real.cos p.1) / 2) • twistCoords p.2

theorem contDiff_betweenCoords : ContDiff ℝ ∞ betweenCoords := by
  have := contDiff_twistCoords
  unfold betweenCoords
  fun_prop

theorem betweenCoords_eq_zero {θ : ℝ} (h : Real.cos θ = 0) : betweenCoords (θ, 0) = 0 := by
  simp [betweenCoords, h, twistCoords]
  norm_num

/-- The determinant of the derivative at a zero. -/
theorem det_fderiv_betweenCoords {θ : ℝ} (h : Real.cos θ = 0) :
    (fderiv ℝ betweenCoords (θ, 0)).det = -Real.sin θ * (Real.pi / 2) ^ 2 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => (1 + Real.cos p.1) / 2)
      ((-Real.sin θ / 2) • ContinuousLinearMap.fst ℝ ℝ ℂ) (θ, 0) := by
    have : HasDerivAt (fun t => (1 + Real.cos t) / 2) (-Real.sin θ / 2) θ :=
      ((Real.hasDerivAt_cos θ).const_add 1).div_const 2
    exact HasDerivAt.comp_hasFDerivAt (θ, (0 : ℂ)) this
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt
  have h2 : HasFDerivAt betweenCoords
      (((-Real.sin θ) • ContinuousLinearMap.id ℝ ℝ).prodMap
        ((Real.pi / 2) • ContinuousLinearMap.id ℝ ℂ)) (θ, 0) := by
    refine (((h1.const_sub 1).smul_const ((-1 : ℝ), (0 : ℂ))).add (h1.smul
      (HasFDerivAt.comp (θ, (0 : ℂ)) hasFDerivAt_twistCoords
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt))).congr_fderiv ?_
    have h3 : twistCoords 0 = (1, 0) := by simp [twistCoords]
    refine ContinuousLinearMap.ext fun q => Prod.ext ?_ ?_
    · simp [h3, h]
      ring
    · simp [h3, h]
      ring
  rw [h2.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace I x}

/-! ### Regular neighbourhoods -/

/-- The curve is closed. -/
theorem apply_add_int_mul (hV : IsRegularNeighborhood I V) (θ : ℝ) (k : ℤ) :
    V (θ + k * (2 * Real.pi), 0) = V (θ, 0) := by
  obtain ⟨-, τ, -, hτ⟩ := hV
  rw [eq_comm, hτ]
  exact ⟨k, Prod.ext rfl (map_zero _).symm⟩

/-- The neighbourhood of radius one is compact. -/
theorem isCompact_image_of_isRegularNeighborhood (hV : IsRegularNeighborhood I V) :
    IsCompact (V '' {p | ‖p.2‖ ≤ 1}) := by
  obtain ⟨hd, τ, -, hτ⟩ := hV
  convert ((isCompact_Icc (a := 0) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : ℂ) 1)).image hd.contMDiff.continuous using 1
  refine subset_antisymm ?_ (image_mono fun p hp => by simpa using hp.2)
  rintro _ ⟨⟨θ, r⟩, hr, rfl⟩
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  refine ⟨(toIcoMod Real.two_pi_pos 0 θ, (τ ^ (-toIcoDiv Real.two_pi_pos 0 θ)) r), ⟨?_, ?_⟩, ?_⟩
  · exact ⟨h1.1, by simpa using h1.2.le⟩
  · simpa using hr
  · rw [eq_comm, hτ]
    exact ⟨-toIcoDiv Real.two_pi_pos 0 θ, Prod.ext (by simp [toIcoMod, sub_eq_add_neg]) rfl⟩

/-- The part of a regular neighbourhood over an arc of the curve is contractible. -/
theorem contractibleSpace_image_of_isRegularNeighborhood (hV : IsRegularNeighborhood I V) (a : ℝ) :
    ContractibleSpace ↥(V '' (Ioo (a - Real.pi) (a + Real.pi) ×ˢ univ)) := by
  obtain ⟨hd, τ, -, hτ⟩ := hV
  have : ContractibleSpace ↥(Ioo (a - Real.pi) (a + Real.pi) ×ˢ (univ : Set ℂ)) :=
    ((convex_Ioo _ _).prod convex_univ).contractibleSpace ⟨(a, 0), by simp [Real.pi_pos]⟩
  have hinj : InjOn V (Ioo (a - Real.pi) (a + Real.pi) ×ˢ univ) := by
    rintro ⟨θ, r⟩ h1 ⟨θ', r'⟩ h2 h
    obtain ⟨k, hk⟩ := (hτ _ _).1 h
    have h3 := congrArg Prod.fst hk
    have h4 := h1.1
    have h5 := h2.1
    simp only [mem_Ioo] at h3 h4 h5
    have hk0 : k = 0 := by
      have h6 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h7 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have h6' : k < 1 := by exact_mod_cast h6
      have h7' : -1 < k := by exact_mod_cast h7
      omega
    rw [hk, hk0]
    simp
  exact ((Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hd.contMDiff.continuous.comp continuous_subtype_val) (injOn_iff_injective.1 hinj)
    (hd.isOpenMap.domRestrict (isOpen_Ioo.prod isOpen_univ))).toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_domRestrict V _))).symm.contractibleSpace

/-- A point of the curve lies over the arc about an angle which is not opposite. -/
theorem mem_image_of_cos_ne (hV : IsRegularNeighborhood I V) {a θ : ℝ}
    (h : Real.cos (θ - a) ≠ -1) :
    V (θ, 0) ∈ V '' (Ioo (a - Real.pi) (a + Real.pi) ×ˢ univ) := by
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos (a - Real.pi) θ
  have h2 : θ = toIcoMod Real.two_pi_pos (a - Real.pi) θ +
      toIcoDiv Real.two_pi_pos (a - Real.pi) θ * (2 * Real.pi) := by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  refine ⟨(toIcoMod Real.two_pi_pos (a - Real.pi) θ, 0), ⟨⟨h1.1.lt_of_ne fun h3 => h ?_, ?_⟩,
    mem_univ _⟩, ?_⟩
  · rw [← h3] at h2
    rw [h2, show a - Real.pi + toIcoDiv Real.two_pi_pos (a - Real.pi) θ * (2 * Real.pi) - a =
      -Real.pi + toIcoDiv Real.two_pi_pos (a - Real.pi) θ * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi]
  · linarith [h1.2]
  · conv_rhs => rw [h2]
    exact (apply_add_int_mul hV _ _).symm

/-- The arc of the curve between two angles, as a singular simplex. -/
def coreArc (hV : IsRegularNeighborhood I V) (a b : ℝ) : C(stdSimplex ℝ (Fin 2), M) :=
  ⟨fun s => V (a + (b - a) * (s : Fin 2 → ℝ) 1, 0), hV.1.contMDiff.continuous.comp
    ((continuous_const.add (continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val))).prodMk continuous_const)⟩

theorem coreArc_vertex_zero (hV : IsRegularNeighborhood I V) (a b : ℝ) :
    coreArc hV a b (stdSimplex.vertex 0) = V (a, 0) := by
  simp [coreArc]

theorem coreArc_vertex_one (hV : IsRegularNeighborhood I V) (a b : ℝ) :
    coreArc hV a b (stdSimplex.vertex 1) = V (b, 0) := by
  simp [coreArc]

theorem range_coreArc_subset (hV : IsRegularNeighborhood I V) {a b c : ℝ}
    (hb : b ∈ Ioo (a - Real.pi) (a + Real.pi)) (hc : c ∈ Ioo (a - Real.pi) (a + Real.pi)) :
    range (coreArc hV b c) ⊆ V '' (Ioo (a - Real.pi) (a + Real.pi) ×ˢ univ) := by
  rintro _ ⟨s, rfl⟩
  refine ⟨(b + (c - b) * (s : Fin 2 → ℝ) 1, 0), ⟨?_, mem_univ _⟩, rfl⟩
  have := (convex_Ioo (a - Real.pi) (a + Real.pi)).add_smul_sub_mem hb hc
    (mem_Icc_of_mem_stdSimplex s.2 1)
  rwa [smul_eq_mul, mul_comm] at this

/-- Two half turns along the curve are homologous to the full turn. -/
theorem coreArc_add_sub_mem_range (hV : IsRegularNeighborhood I V) :
    simplexChain (coreArc hV (-(Real.pi / 2)) (Real.pi / 2)) +
        simplexChain (coreArc hV (Real.pi / 2) (3 * Real.pi / 2)) -
          simplexChain (coreArc hV 0 (2 * Real.pi)) ∈
      LinearMap.range ((intChains M).d 2 1).hom := by
  have : ContractibleSpace (ULift.{u} ℝ) := Homeomorph.ulift.contractibleSpace
  let g : C(ULift.{u} ℝ, M) := ⟨fun y => V (y.down, 0), hV.1.contMDiff.continuous.comp
    (continuous_uliftDown.prodMk continuous_const)⟩
  let A : ℝ → ℝ → C(stdSimplex ℝ (Fin 2), ULift.{u} ℝ) := fun a b =>
    ⟨fun s => ULift.up (a + (b - a) * (s : Fin 2 → ℝ) 1), continuous_uliftUp.comp
      (continuous_const.add (continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val)))⟩
  have hA : ∀ a b, g.comp (A a b) = coreArc hV a b := fun _ _ => rfl
  have h0 : ∀ a b, A a b (stdSimplex.vertex 0) = ULift.up a := fun a b => by simp [A]
  have h1 : ∀ a b, A a b (stdSimplex.vertex 1) = ULift.up b := fun a b => by simp [A]
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace g
    (simplexChain (A (-(Real.pi / 2)) (Real.pi / 2)) +
      simplexChain (A (Real.pi / 2) (3 * Real.pi / 2)) +
        simplexChain (A (3 * Real.pi / 2) (2 * Real.pi)) -
          simplexChain (A (-(Real.pi / 2)) 0) - simplexChain (A 0 (2 * Real.pi))) (by
      simp only [map_add, map_sub, d_simplexChain_one, h0, h1]
      abel)
  have h2 : coreArc hV (3 * Real.pi / 2) (2 * Real.pi) = coreArc hV (-(Real.pi / 2)) 0 := by
    refine ContinuousMap.ext fun s => ?_
    refine Eq.trans ?_ (apply_add_int_mul hV _ 1)
    refine congrArg (fun t : ℝ => V (t, 0)) ?_
    push_cast
    ring
  simp only [map_add, map_sub, map_simplexChain, hA, h2] at hw
  exact ⟨w, hw.trans (by abel)⟩

/-! ### The two fields -/

/-- On the segment from a field to its twist there is a zero only halfway and on the curve. -/
theorem eq_half_of_twist (hV : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) (hu : ∀ x, u x ≠ 0)
    (hon : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → u (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0) ∧
      v (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (twistCoords p.2))
    (hoff : ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x) {s : ℝ} {x : M}
    (h : (1 - s) • u x + s • v x = 0) : ∃ θ, V (θ, 0) = x ∧ s = 1 / 2 := by
  by_cases hx : ∀ p, ‖p.2‖ ≤ 1 → V p ≠ x
  · rw [hoff x hx, ← add_smul, sub_add_cancel, one_smul] at h
    exact (hu x h).elim
  · push Not at hx
    obtain ⟨⟨θ, r⟩, hr, rfl⟩ := hx
    obtain ⟨A, hAu, hAv⟩ : ∃ A : (ℝ × ℂ) ≃L[ℝ] E,
        u (V (θ, r)) = A (-1, 0) ∧ v (V (θ, r)) = A (twistCoords r) :=
      ⟨(hV (θ, r)).mfderivToContinuousLinearEquiv (by simp), hon (θ, r) hr⟩
    have h1 : (1 - s) • ((-1 : ℝ), (0 : ℂ)) + s • twistCoords r = 0 :=
      A.injective (by rw [map_add, map_smul, map_smul, map_zero, ← hAu, ← hAv]; exact h)
    rw [twistCoords_eq] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, smul_zero, zero_add, Complex.real_smul, mul_eq_zero,
      Complex.ofReal_eq_zero, div_eq_zero_iff, norm_eq_zero] at h2 h3
    have hr0 : r = 0 → ∃ θ', V (θ', 0) = V (θ, r) ∧ s = 1 / 2 := by
      rintro rfl
      refine ⟨θ, rfl, ?_⟩
      rw [norm_zero, mul_zero, Real.cos_zero] at h2
      linarith
    rcases h3 with rfl | (h3 | h3) | h3
    · simp at h2
    · rcases hr.eq_or_lt with hr | hr
      · rw [hr, mul_one, Real.cos_pi] at h2
        linarith
      · refine hr0 (norm_eq_zero.1 ((mul_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1
          h3)).resolve_left Real.pi_ne_zero))
        · nlinarith [Real.pi_pos, norm_nonneg r]
        · nlinarith [Real.pi_pos, norm_nonneg r, (show ‖r‖ < 1 from hr)]
    · exact hr0 h3
    · exact hr0 h3

/-- A field between a field and its twist, with two zeros of opposite indices on the curve. -/
theorem exists_between_twist [IsManifold I ∞ M] [T2Space M] (hV : IsRegularNeighborhood I V)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v)
    (hon : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → u (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0) ∧
      v (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (twistCoords p.2))
    (hoff : ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x) :
    ∃ φ : M → ℝ, (∀ p, φ (V p) = (1 + Real.cos p.1) / 2) ∧
      IsTraceable I (fun x => (1 - φ x) • u x + φ x • v x) ∧
        zeroChain I (fun x => (1 - φ x) • u x + φ x • v x) =
          pointChain (V (-(Real.pi / 2), 0)) - pointChain (V (Real.pi / 2, 0)) := by
  have hφ : ∀ p, Function.extend V (fun p => (1 + Real.cos p.1) / 2) 0 (V p) =
      (1 + Real.cos p.1) / 2 := fun p =>
    Function.FactorsThrough.extend_apply (fun p q h => by
      obtain ⟨-, τ, -, hτ⟩ := hV
      obtain ⟨k, rfl⟩ := (hτ p q).1 h
      simp only [Real.cos_add_int_mul_two_pi]) _ _
  have hφ0 : ∀ x ∉ range V, Function.extend V (fun p => (1 + Real.cos p.1) / 2) 0 x = 0 :=
    fun x hx => Function.extend_apply' _ _ _ hx
  refine ⟨Function.extend V (fun p => (1 + Real.cos p.1) / 2) 0, hφ, ?_⟩
  generalize Function.extend V (fun p => (1 + Real.cos p.1) / 2) 0 = φ at hφ hφ0
  set f : ∀ x : M, TangentSpace I x := fun x => (1 - φ x) • u x + φ x • v x
  have hf : Continuous fun x => (⟨x, f x⟩ : TangentBundle I M) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range V
    · obtain ⟨p, rfl⟩ := hx
      have h1 : ContinuousAt φ (V p) := by
        refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (hV.1.isOpenMap.nhds_le p)
        rw [show φ ∘ V = fun p => (1 + Real.cos p.1) / 2 from funext hφ, hφ]
        exact Continuous.tendsto (by fun_prop) p
      rw [← continuousWithinAt_univ] at h1 ⊢
      exact Manifold.continuousWithinAt_tangent_smul_add_smul (p := id)
        hu.1.continuousWithinAt hv.1.continuousWithinAt (continuousWithinAt_const.sub h1) h1
    · refine hu.1.continuousAt.congr ?_
      filter_upwards [(isCompact_image_of_isRegularNeighborhood hV).isClosed.isOpen_compl.mem_nhds
        fun h => hx (image_subset_range _ _ h)] with z hz
      refine congrArg (TotalSpace.mk z) ?_
      simp only [f]
      rw [hoff z fun p hp h => hz ⟨p, hp, h⟩, ← add_smul, sub_add_cancel, one_smul]
  have hev : ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → ∀ᶠ q' in 𝓝 q,
      f (V q') = mfderiv 𝓘(ℝ, ℝ × ℂ) I V q' (betweenCoords q') := fun q hq => by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hq]
      with q hq
    obtain ⟨A, hA, hAu, hAv⟩ : ∃ A : ℝ × ℂ →L[ℝ] E,
        A (betweenCoords q) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V q (betweenCoords q) ∧
          u (V q) = A (-1, 0) ∧ v (V q) = A (twistCoords q.2) :=
      ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) I V q, rfl, hon q (le_of_lt hq)⟩
    rw [← hA, betweenCoords, map_add, map_smul, map_smul, ← hAu, ← hAv, ← hφ]
    rfl
  have hz : ∀ x, f x = 0 → ∃ θ, Real.cos θ = 0 ∧ V (θ, 0) = x := fun x hx => by
    obtain ⟨θ, rfl, h⟩ := eq_half_of_twist hV.1 hu.2.1 hon hoff hx
    refine ⟨θ, ?_, rfl⟩
    rw [hφ] at h
    linarith
  have hidx : ∀ θ, Real.cos θ = 0 →
      index I f (V (θ, 0)) = SignType.sign (-Real.sin θ * (Real.pi / 2) ^ 2) := fun θ hθ => by
    rw [index_eq_sign_of_isLocalDiffeomorphAt (hV.1 (θ, 0)) (hev (θ, 0) (by simp))
      contDiff_betweenCoords (betweenCoords_eq_zero hθ), det_fderiv_betweenCoords hθ]
  refine ⟨⟨hf, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have h1 : x ∉ range V := by
      rintro ⟨p, rfl⟩
      exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp) (hV.1 p)).1
          BoundarylessManifold.isInteriorPoint) hx
    have h2 : f x = u x := by simp [f, hφ0 x h1]
    exact h2 ▸ hu.2.2 x hx
  · obtain ⟨θ, hθ, rfl⟩ := hz x hx
    filter_upwards [(hV.1.isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const)).mem_nhds (mem_image_of_mem V (show ‖((θ, 0) : ℝ × ℂ).2‖ < 1 by simp))]
      with z hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact contMDiffAt_of_isLocalDiffeomorphAt (hV.1 q) (hev q hq) contDiff_betweenCoords
  · obtain ⟨θ, hθ, rfl⟩ := hz x hx
    rw [hidx θ hθ]
    refine coe_sign_ne_zero (mul_ne_zero (neg_ne_zero.2 fun h => ?_) (by positivity))
    simpa [h, hθ] using Real.sin_sq_add_cos_sq θ
  -- the two zeros
  have hne : V (-(Real.pi / 2), 0) ≠ V (Real.pi / 2, 0) := fun h => by
    obtain ⟨-, τ, -, hτ⟩ := hV
    obtain ⟨k, hk⟩ := (hτ _ _).1 h
    have h1 := congrArg Prod.fst hk
    simp only at h1
    have h2 : (2 * k : ℝ) = 1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega
  classical
  rw [zeroChain, finsum_eq_sum_of_support_subset
    (s := {V (-(Real.pi / 2), 0), V (Real.pi / 2, 0)}) _ fun x hx => ?_, Finset.sum_pair hne,
    hidx _ (by simp), hidx _ (by simp)]
  · rw [Real.sin_neg, Real.sin_pi_div_two, neg_neg, one_mul, neg_one_mul, Left.sign_neg,
      sign_pos (by positivity)]
    simp [sub_eq_add_neg]
  · have hx0 : f x = 0 := by
      by_contra h
      exact hx (by simp only [index_eq_zero h, zero_zsmul])
    obtain ⟨θ, hθ, rfl⟩ := hz x hx0
    obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.1 hθ
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · rw [show (2 * ((2 * m : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + m * (2 * Real.pi) by
        push_cast; ring, apply_add_int_mul hV]
      simp
    · rw [show (2 * ((2 * m + 1 : ℤ) : ℝ) + 1) * Real.pi / 2 =
        -(Real.pi / 2) + (m + 1 : ℤ) * (2 * Real.pi) by push_cast; ring, apply_add_int_mul hV]
      simp

/-- **The difference of a field and its twist** is the curve along which it is twisted. -/
theorem differ_of_twist [IsManifold I ∞ M] [T2Space M] (hV : IsRegularNeighborhood I V)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v)
    (hon : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → u (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0) ∧
      v (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (twistCoords p.2))
    (hoff : ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x) :
    Differ v u (simplexChain (coreArc hV 0 (2 * Real.pi))) := by
  obtain ⟨φ, hφ, htr, hzc⟩ := exists_between_twist hV hu hv hon hoff
  have hO : ∀ a, IsOpen (V '' (Ioo (a - Real.pi) (a + Real.pi) ×ˢ univ)) := fun a =>
    hV.1.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  have hπ := Real.pi_pos
  have hd1 : Differ (fun x => (1 - φ x) • u x + φ x • v x) u
      (simplexChain (coreArc hV (-(Real.pi / 2)) (Real.pi / 2))) := by
    have := contractibleSpace_image_of_isRegularNeighborhood hV 0
    refine Differ.of_contractibleSpace htr (.of_isRelativeVectorField hu) (hO 0)
      (fun x hx t ht h => hx ?_) (simplexChain_mem_carriedChains
        (range_coreArc_subset hV ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)) ?_
    · have h1 : (1 - (1 - t) * φ x) • u x + ((1 - t) * φ x) • v x = 0 := by
        rw [← h]
        module
      obtain ⟨θ, rfl, h2⟩ := eq_half_of_twist hV.1 hu.2.1 hon hoff h1
      refine mem_image_of_cos_ne hV fun h3 => ?_
      rw [hφ, ← sub_zero θ, h3] at h2
      norm_num at h2
    · rw [d_simplexChain_one, coreArc_vertex_zero, coreArc_vertex_one, hzc,
        zeroChain_eq_zero hu.2.1, zero_sub, neg_sub]
  have hd2 : Differ v (fun x => (1 - φ x) • u x + φ x • v x)
      (simplexChain (coreArc hV (Real.pi / 2) (3 * Real.pi / 2))) := by
    have := contractibleSpace_image_of_isRegularNeighborhood hV Real.pi
    refine Differ.of_contractibleSpace (.of_isRelativeVectorField hv) htr (hO Real.pi)
      (fun x hx t ht h => hx ?_) (simplexChain_mem_carriedChains
        (range_coreArc_subset hV ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)) ?_
    · have h1 : (1 - (1 - t + t * φ x)) • u x + (1 - t + t * φ x) • v x = 0 := by
        rw [← h]
        module
      obtain ⟨θ, rfl, h2⟩ := eq_half_of_twist hV.1 hu.2.1 hon hoff h1
      refine mem_image_of_cos_ne hV fun h3 => ?_
      rw [Real.cos_sub_pi, neg_inj] at h3
      rw [hφ, h3] at h2
      norm_num at h2
    · have h1 : 3 * Real.pi / 2 = -(Real.pi / 2) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [d_simplexChain_one, coreArc_vertex_zero, coreArc_vertex_one, hzc,
        zeroChain_eq_zero hv.2.1, sub_zero, h1, apply_add_int_mul hV]
  refine (hd2.trans hd1).congr ?_
  rw [add_comm]
  exact coreArc_add_sub_mem_range hV

end VectorFieldTrace
