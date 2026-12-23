/-
Two sections of the contact planes along a map of a closed surface have the same number of zeros.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.PlanePairing
import Canon.Lemmas.EmbeddedContact.ZeroCount.Section
import Canon.Lemmas.EmbeddedContact.ZeroCount.SurfaceFunction
import Canon.Lemmas.Manifold.CompactImmersion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Comparison of two sections

Two sections of the contact planes `ker α` along a map of a closed surface have a complex-valued
pairing: its real part is a metric and its imaginary part `dα`.  It vanishes where one of the
sections does, with the sign of a zero of the second section and the opposite of the sign of a zero
of the first, so the numbers of zeros are compared by the zeros of a function.

## Main results

* `EmbeddedContact.sum_zeroSign_eq`: the comparison.
* `EmbeddedContact.IsTransverseSection.sum_eq_of_disjoint`: two sections without common zeros that
  agree outside a compact set have the same signed number of zeros.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Module

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  {f : D → M} {s s' : D → EuclideanSpace ℝ (Fin 3)} {z₀ : D}
  {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}

/-- At a zero of a section of `ker α` its derivative has values in `ker α`. -/
theorem apply_sectionDeriv_eq_zero (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hs : IsSmoothSectionAt f s z₀) (hker : ∀ᶠ z in 𝓝 z₀, GaugeAnalysis.formAt α (f z) (s z) = 0)
    (h0 : s z₀ = 0) (h : ℂ) : GaugeAnalysis.formAt α (f z₀) (sectionDeriv f s z₀ h) = 0 := by
  have h1 := hasMFDerivAt_apply_section
    (contMDiffAt_formAt hα (mem_extChartAt_source (f z₀)) hs.contMDiffAt) hs h0
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => GaugeAnalysis.formAt α (f z) (s z)) z₀ 
      (0 : ℂ →L[ℝ] ℝ) :=
    (hasMFDerivAt_const (0 : ℝ) z₀).congr_of_eventuallyEq hker
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) h

/-- The real part of the pairing of two vectors. -/
theorem planeMap_re (x : M) (v w : EuclideanSpace ℝ (Fin 3)) :
    (pairingMap α e x v w).re = ⟪diffAt e x v, diffAt e x w⟫ := by
  simp [pairingMap]

/-- The imaginary part of the pairing of two vectors. -/
theorem planeMap_im (x : M) (v w : EuclideanSpace ℝ (Fin 3)) :
    (pairingMap α e x v w).im = GaugeAnalysis.curvatureAt α x v w := by
  simp [pairingMap]

/-- The comparison of planes on the derivative of a section keeps the sign of a zero. -/
theorem sign_det_planeMap (hα : Manifold3.IsContactForm o α) {x : M}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : GaugeAnalysis.formAt α x v = 0) (hv0 : v ≠ 0)
    (he : Function.Injective (diffAt e x)) {L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : ∀ h, GaugeAnalysis.formAt α x (L h) = 0) :
    SignType.sign ((pairingMap α e x v).comp L).det =
      SignType.sign (Manifold.extDeriv (𝓡 3) α x ![L 1, L Complex.I]) := by
  have h := (GaugeAnalysis.isContactPair hα x).re_mul_im_sub finrank_euclideanSpace_fin (diffAt e x)
    hv (hL 1) (hL Complex.I)
  have hre : ∀ w, (pairingMap α e x v w).re = ⟪diffAt e x w, diffAt e x v⟫ := fun w =>
    (planeMap_re x v w).trans (real_inner_comm _ _)
  have hdet : ((pairingMap α e x v).comp L).det = ⟪diffAt e x v, diffAt e x v⟫ *
      Manifold.extDeriv (𝓡 3) α x ![L 1, L Complex.I] := by
    refine (det_eq _).trans ?_
    change (pairingMap α e x v (L 1)).re * (pairingMap α e x v (L Complex.I)).im -
      (pairingMap α e x v (L 1)).im * (pairingMap α e x v (L Complex.I)).re = _
    rw [hre, hre, planeMap_im, planeMap_im, h]
    exact congrArg _ (GaugeAnalysis.bilinear_apply _ _ _)
  have hpos : 0 < ⟪diffAt e x v, diffAt e x v⟫ :=
    real_inner_self_pos.2 fun h => hv0 (he (h.trans (map_zero _).symm))
  rw [hdet, sign_mul, sign_pos hpos, one_mul]

/-- Near a zero of the second section the pairing of two sections has the sign of this zero. -/
theorem sign_det_pairing (hα : Manifold3.IsContactForm o α) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e)
    (hinj : Function.Injective (diffAt e (f z₀))) (hs : IsSmoothSectionAt f s z₀)
    (hs' : IsSmoothSectionAt f s' z₀) (hk : GaugeAnalysis.formAt α (f z₀) (s z₀) = 0)
    (hk' : ∀ᶠ z in 𝓝 z₀, GaugeAnalysis.formAt α (f z) (s' z) = 0) (hne : s z₀ ≠ 0) (h0 : s' z₀ = 0) :
    ∃ w' : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z => pairingMap α e (f z) (s z) (s' z)) z₀ w' ∧
        (SignType.sign w'.det : ℤ) = zeroSign α f s' z₀ :=
  ⟨_, hasMFDerivAt_apply_section (contMDiffAt_planeMap hα.1 he hs (mem_extChartAt_source (f z₀)))
    hs' h0, congrArg _ (sign_det_planeMap hα hk hne hinj
      (apply_sectionDeriv_eq_zero hα.1 hs' hk' h0))⟩

/-- Exchanging two vectors conjugates their pairing. -/
theorem planeMap_swap (hα : Manifold3.IsContactForm o α) (x : M)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    pairingMap α e x w v = starRingEnd ℂ (pairingMap α e x v w) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re, planeMap_re, planeMap_re, real_inner_comm]
  · rw [Complex.conj_im, planeMap_im, planeMap_im, (GaugeAnalysis.isContactPair hα x).skew]

/-- Near a zero of the first section the pairing of two sections has the opposite sign. -/
theorem sign_det_pairing_left (hα : Manifold3.IsContactForm o α) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e)
    (hinj : Function.Injective (diffAt e (f z₀))) (hs : IsSmoothSectionAt f s z₀)
    (hs' : IsSmoothSectionAt f s' z₀) (hk : ∀ᶠ z in 𝓝 z₀, GaugeAnalysis.formAt α (f z) (s z) = 0)
    (hk' : GaugeAnalysis.formAt α (f z₀) (s' z₀) = 0) (hne : s' z₀ ≠ 0) (h0 : s z₀ = 0) :
    ∃ w' : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z => pairingMap α e (f z) (s z) (s' z)) z₀ w' ∧
        (SignType.sign w'.det : ℤ) = -zeroSign α f s z₀ := by
  obtain ⟨w', hw', hd⟩ := sign_det_pairing hα he hinj hs' hs hk' hk hne h0
  refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp w', ?_, ?_⟩
  · refine (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasMFDerivAt).comp z₀ hw').congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact planeMap_swap hα (f z) (s' z) (s z)
  · rw [← hd]
    have h1 : ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp w').det = -w'.det := by
      refine (det_eq _).trans (Eq.trans ?_ (congrArg _ (det_eq _).symm))
      simp
      ring
    rw [h1, Left.sign_neg]
    simp

/-- **Zeros of two sections**: let two sections of `ker α` along a map of a closed surface be smooth
on a set `K` and have no common zeros in it, and let their pairing near `K` extend to a smooth
function on the surface whose zeros outside `K` are transverse.  Then the signed number of zeros of
the first section is that of the second and of the function outside `K` together. -/
theorem sum_zeroSign_eq [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D]
    (hα : Manifold3.IsContactForm o α) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e) {K : Set D}
    (hinj : ∀ z ∈ K, Function.Injective (diffAt e (f z)))
    (hs : ∀ z ∈ K, IsSmoothSectionAt f s z ∧ IsSmoothSectionAt f s' z)
    (hk : ∀ z ∈ K, ∀ᶠ z' in 𝓝 z,
      GaugeAnalysis.formAt α (f z') (s z') = 0 ∧ GaugeAnalysis.formAt α (f z') (s' z') = 0)
    {Z Z' Y : Finset D} (hZ : ∀ z ∈ Z, z ∈ K ∧ s z = 0 ∧ s' z ≠ 0 ∧ zeroSign α f s z ≠ 0)
    (hZ' : ∀ z ∈ Z', z ∈ K ∧ s' z = 0 ∧ s z ≠ 0 ∧ zeroSign α f s' z ≠ 0)
    {W : D → ℂ} {W' : D → ℂ →L[ℝ] ℂ} (hW : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ W)
    (hWs : ∀ z ∈ K, W =ᶠ[𝓝 z] fun z => pairingMap α e (f z) (s z) (s' z))
    (hY : ∀ z ∈ Y, z ∉ K ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W z (W' z) ∧ (W' z).det ≠ 0)
    (h0 : ∀ z, W z = 0 ↔ z ∈ Y ∨ z ∈ Z ∨ z ∈ Z') :
    ∑ z ∈ Z, zeroSign α f s z =
      ∑ z ∈ Z', zeroSign α f s' z + ∑ z ∈ Y, (SignType.sign (W' z).det : ℤ) := by
  classical
  have hd : Disjoint Z Z' := Finset.disjoint_left.2 fun z hz hz' =>
    (hZ z hz).2.2.1 (hZ' z hz').2.1
  have hYZ : Disjoint Y (Z ∪ Z') := Finset.disjoint_left.2 fun z hz hz' =>
    (hY z hz).1 ((Finset.mem_union.1 hz').elim (fun h => (hZ z h).1) fun h => (hZ' z h).1)
  have h1 : ∀ z, W z = 0 → ∃ w' : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W z w' ∧ w'.det ≠ 0 ∧
      (z ∈ Z → (SignType.sign w'.det : ℤ) = -zeroSign α f s z) ∧
      (z ∈ Z' → (SignType.sign w'.det : ℤ) = zeroSign α f s' z) ∧ (z ∈ Y → w' = W' z) := by
    intro z hz
    rcases (h0 z).1 hz with h | h | h
    · exact ⟨W' z, (hY z h).2.1, (hY z h).2.2, fun h' => absurd (hZ z h').1 (hY z h).1,
        fun h' => absurd (hZ' z h').1 (hY z h).1, fun _ => rfl⟩
    · obtain ⟨hK, hs0, hs1, hs2⟩ := hZ z h
      obtain ⟨w', hw', hs3⟩ := sign_det_pairing_left hα he (hinj z hK) (hs z hK).1 (hs z hK).2
        ((hk z hK).mono fun _ h => h.1) (hk z hK).self_of_nhds.2 hs1 hs0
      exact ⟨w', hw'.congr_of_eventuallyEq (hWs z hK),
        cast_sign_ne_zero.1 (hs3 ▸ neg_ne_zero.2 hs2),
        fun _ => hs3, fun h2 => absurd (hZ' z h2).2.1 hs1, fun h2 => absurd hK (hY z h2).1⟩
    · obtain ⟨hK, hs0, hs1, hs2⟩ := hZ' z h
      obtain ⟨w', hw', hs3⟩ := sign_det_pairing hα he (hinj z hK) (hs z hK).1 (hs z hK).2
        (hk z hK).self_of_nhds.1 ((hk z hK).mono fun _ h => h.2) hs1 hs0
      exact ⟨w', hw'.congr_of_eventuallyEq (hWs z hK), cast_sign_ne_zero.1 (hs3 ▸ hs2),
        fun h2 => absurd (hZ z h2).2.1 hs1, fun _ => hs3, fun h2 => absurd hK (hY z h2).1⟩
  choose! w' hw' hdet h2 h3 h4 using h1
  have key := finsum_sign_det_eq_zero hW hw' hdet
  have hset : {z | W z = 0} = ((Y ∪ (Z ∪ Z') : Finset D) : Set D) :=
    Set.ext fun z => by simpa using h0 z
  rw [hset, finsum_mem_coe_finset, Finset.sum_union hYZ, Finset.sum_union hd,
    Finset.sum_congr (s₁ := Z) rfl fun z hz => h2 z ((h0 z).2 (.inr (.inl hz))) hz,
    Finset.sum_congr (s₁ := Z') rfl fun z hz => h3 z ((h0 z).2 (.inr (.inr hz))) hz,
    Finset.sum_congr (s₁ := Y) rfl fun z hz => by rw [h4 z ((h0 z).2 (.inl hz)) hz],
    Finset.sum_neg_distrib] at key
  linarith

/-- The pairing of two vectors of `ker α` vanishes only if one of them does. -/
theorem planeMap_eq_zero (hα : Manifold3.IsContactForm o α) {x : M}
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : GaugeAnalysis.formAt α x v = 0)
    (hw : GaugeAnalysis.formAt α x w = 0)
    (he : Function.Injective (diffAt e x)) (h : pairingMap α e x v w = 0) : v = 0 ∨ w = 0 := by
  by_contra! hne
  obtain ⟨v', -, -, hdec⟩ := (GaugeAnalysis.isContactPair hα x).exists_dual finrank_euclideanSpace_fin
    hv hne.1
  have hre := (planeMap_re x v w).symm.trans (congrArg Complex.re h)
  have him := (planeMap_im x v w).symm.trans (congrArg Complex.im h)
  have hw' := hdec w hw
  rw [him, Complex.zero_im, zero_smul, add_zero] at hw'
  rw [hw', map_smul, inner_smul_right, Complex.zero_re, mul_eq_zero] at hre
  rcases hre with h1 | h1
  · exact hne.2 (by rw [hw', h1, zero_smul])
  · exact hne.1 (he ((inner_self_eq_zero.1 h1).trans (map_zero _).symm))

/-- The section `s` of `ker α` along `f` is smooth on `U`, and its zeros there are transverse and
are the points of `Z`. -/
structure IsTransverseSection (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (f : D → M)
    (U : Set D) (s : D → EuclideanSpace ℝ (Fin 3)) (Z : Finset D) : Prop where
  /-- The section is smooth. -/
  smooth : ∀ z ∈ U, IsSmoothSectionAt f s z
  /-- The section has values in `ker α`. -/
  apply_eq_zero : ∀ z ∈ U, GaugeAnalysis.formAt α (f z) (s z) = 0
  /-- The zeros are the points of `Z`. -/
  mem_iff : ∀ z, z ∈ Z ↔ z ∈ U ∧ s z = 0
  /-- The zeros are transverse. -/
  zeroSign_ne_zero : ∀ z ∈ Z, zeroSign α f s z ≠ 0

/-- **Two sections without common zeros** that agree and have no zeros outside a compact set have
the same signed number of zeros. -/
theorem IsTransverseSection.sum_eq_of_disjoint [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D]
    [T2Space M] (hα : Manifold3.IsContactForm o α) {U K : Set D} {Z Z' : Finset D} (hU : IsOpen U)
    (h : IsTransverseSection α f U s Z) (h' : IsTransverseSection α f U s' Z')
    (hd : Disjoint Z Z') (hK : IsCompact K) (hKU : K ⊆ U)
    (heq : ∀ z ∈ U \ K, s z = s' z ∧ s z ≠ 0) :
    ∑ z ∈ Z, zeroSign α f s z = ∑ z ∈ Z', zeroSign α f s' z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    hU.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKU)
  have hS : tsupport β ⊆ U := fun z hz => by
    by_contra hzU
    have h1 := (eventually_nhdsSet_iff_forall.1 hβ0) z hzU
    exact (notMem_tsupport_iff_eventuallyEq.2 h1) hz
  have hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z := fun z hz => (h.smooth z hz).contMDiffAt
  obtain ⟨n, e, he, hinj⟩ := Manifold.exists_contMDiff_injective_mfderiv (I := 𝓡 3)
    ((isClosed_tsupport β).isCompact.image_of_continuousOn
      fun z hz => (hf z (hS hz)).continuousAt.continuousWithinAt)
  replace hinj : ∀ z ∈ tsupport β, Function.Injective (diffAt e (f z)) := fun z hz =>
    hinj _ (mem_image_of_mem f hz)
  have hβK : ∀ z ∈ K, β =ᶠ[𝓝 z] 1 := eventually_nhdsSet_iff_forall.1 hβ1
  have hKS : K ⊆ tsupport β := fun z hz => subset_tsupport β (by
    rw [Function.mem_support, (hβK z hz).self_of_nhds]
    exact one_ne_zero)
  let w : D → ℂ := fun z => pairingMap α e (f z) (s z) (s' z)
  have hw : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w z := fun z hz =>
    contMDiffAt_pairing hα.1 he (h.smooth z hz) (h'.smooth z hz)
  let W : D → ℂ := fun z => (β z : ℝ) • (w z - 1) + 1
  have hW : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ W := by
    intro z
    by_cases hz : z ∈ U
    · exact ((β.contMDiff z).smul ((hw z hz).sub contMDiffAt_const)).add contMDiffAt_const
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hβ0) z hz] with z' hz'
      simp [W, hz']
  have hWK : ∀ z ∈ K, W =ᶠ[𝓝 z] w := fun z hz => by
    filter_upwards [hβK z hz] with z' hz'
    simp [W, hz']
  have hZK : ∀ z ∈ Z, z ∈ K ∧ s z = 0 ∧ s' z ≠ 0 ∧ zeroSign α f s z ≠ 0 := fun z hz => by
    obtain ⟨hzU, h0⟩ := (h.mem_iff z).1 hz
    refine ⟨by_contra fun hzK => (heq z ⟨hzU, hzK⟩).2 h0, h0, fun h1 => ?_, h.zeroSign_ne_zero z hz⟩
    exact Finset.disjoint_left.1 hd hz ((h'.mem_iff z).2 ⟨hzU, h1⟩)
  have hZK' : ∀ z ∈ Z', z ∈ K ∧ s' z = 0 ∧ s z ≠ 0 ∧ zeroSign α f s' z ≠ 0 := fun z hz => by
    obtain ⟨hzU, h0⟩ := (h'.mem_iff z).1 hz
    refine ⟨by_contra fun hzK => ?_, h0, fun h1 => ?_, h'.zeroSign_ne_zero z hz⟩
    · exact (heq z ⟨hzU, hzK⟩).2 ((heq z ⟨hzU, hzK⟩).1.trans h0)
    · exact Finset.disjoint_left.1 hd ((h.mem_iff z).2 ⟨hzU, h1⟩) hz
  have key := sum_zeroSign_eq hα he (K := K) (s := s) (s' := s') (Y := ∅) (W' := 0)
    (fun z hz => hinj z (hKS hz)) (fun z hz => ⟨h.smooth z (hKU hz), h'.smooth z (hKU hz)⟩)
    (fun z hz => by
      filter_upwards [hU.mem_nhds (hKU hz)] with z' hz'
      exact ⟨h.apply_eq_zero z' hz', h'.apply_eq_zero z' hz'⟩) hZK hZK' hW hWK (by simp) fun z => ?_
  · simpa using key
  · refine ⟨fun h0 => .inr ?_, ?_⟩
    · by_cases hzK : z ∈ K
      · have hzU := hKU hzK
        rcases planeMap_eq_zero hα (h.apply_eq_zero z hzU) (h'.apply_eq_zero z hzU)
          (hinj z (hKS hzK)) ((hWK z hzK).self_of_nhds.symm.trans h0) with h1 | h1
        · exact .inl ((h.mem_iff z).2 ⟨hzU, h1⟩)
        · exact .inr ((h'.mem_iff z).2 ⟨hzU, h1⟩)
      exfalso
      by_cases hβz : β z = 0
      · simp [W, hβz] at h0
      have hzS : z ∈ tsupport β := subset_tsupport β hβz
      obtain ⟨hs, hne⟩ := heq z ⟨hS hzS, hzK⟩
      have h1 : (W z).re = β z * (⟪diffAt e (f z) (s z), diffAt e (f z) (s z)⟫ - 1) + 1 := by
        rw [← planeMap_re (α := α)]
        simp [W, w, ← hs]
      have h2 : 0 < ⟪diffAt e (f z) (s z), diffAt e (f z) (s z)⟫ :=
        real_inner_self_pos.2 fun h => hne (hinj z hzS (h.trans (map_zero _).symm))
      rw [h0, Complex.zero_re] at h1
      have h3 := hβ z
      have h4 : 0 < β z := lt_of_le_of_ne h3.1 (Ne.symm hβz)
      nlinarith [h3.2, mul_pos h4 h2]
    · rintro (h0 | h0 | h0)
      · simp at h0
      · rw [(hWK z (hZK z h0).1).self_of_nhds]
        simp [w, (hZK z h0).2.1, pairingMap]
      · rw [(hWK z (hZK' z h0).1).self_of_nhds]
        simp [w, (hZK' z h0).2.1]

end EmbeddedContact

end
