/-
Nearly vertical planes at the ends of a holomorphic curve are nearly tangent to it.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.FramedTube
import Canon.Lemmas.EmbeddedContact.Nearby.MetricBounds
import Canon.Lemmas.EmbeddedContact.Nearby.OrbitFunctions
import Canon.Lemmas.EmbeddedContact.Nearby.TangentPlanes
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalLimit

/-!
# Nearly vertical planes at an end

Near a puncture a holomorphic curve is close to the cylinder over a closed orbit.  The points of its
normal discs that are close to the orbit are close to the curve, and there nearly vertical planes
are nearly tangent to the curve.

## Main results

* `EmbeddedContact.eventually_norm_mfderiv_curveDeriv_le`: functions that vanish on the orbit have
  small derivatives along the curve.
* `EmbeddedContact.exists_forall_isNearlyTangent`: nearly vertical planes are nearly tangent.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Manifold3 Metric Set
open Function (Injective)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ} {C : Set M} {p : u.Domain} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a periodic function that vanishes on the axis is small in the direction of the
axis, near it. -/
private theorem eventually_norm_comp_lt {g : ℝ × ℂ → F} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t z, g (t + 1, z) = g (t, z)) (h0 : ∀ t, g (t, 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) in 𝓝 (0, cylinderMap), ∀ t : ℝ,
      ‖(fderiv ℝ g ((t, 0) + x.1)).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp x.2)‖ < ε := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  refine eventually_forall_of_periodic (fun t => ?_) fun x t => ?_
  · have h1 : Continuous fun x : ((ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ)) × ℝ =>
        ‖(fderiv ℝ g ((x.2, 0) + x.1.1)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp x.1.2)‖ := by fun_prop
    refine h1.continuousAt.eventually_lt_const ?_
    have h2 : fderiv ℝ g (t, 0) (1, 0) = 0 := by
      have h3 := (hg.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      exact h3.unique ((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq (.of_forall h0))
    have h3 : (fderiv ℝ g (t, 0)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp cylinderMap) = 0 := by
      refine ContinuousLinearMap.ext fun c => ?_
      have h4 : (cylinderMap c).2 = c.im • ((1 : ℝ), (0 : ℂ)) := by simp [cylinderMap]
      change fderiv ℝ g (t, 0) (cylinderMap c).2 = 0
      rw [h4, map_smul, h2, smul_zero]
    simpa only [Prod.fst_zero, add_zero, h3, norm_zero] using hε
  · have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (t, 0) + x.1) (1, 0)
    have h2 : (fun q => g (q + (1, 0))) = g := funext fun q => by
      rw [← hp q.1 q.2, show q + (1, 0) = (q.1 + 1, q.2) from Prod.ext rfl (add_zero _)]
    have h3 : ((t + 1, 0) : ℝ × ℂ) = (t, 0) + (1, 0) := by simp
    rw [h2] at h1
    simp only [h1, h3, add_right_comm]

/-- **Functions that vanish on the orbit** have small derivatives along the curve. -/
theorem eventually_norm_mfderiv_curveDeriv_le (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hY : IsSurfaceField u τ l Y)
    (hp : p ∈ u.punctures) (hC : u.IsEnd α p (τ p) C k) {P : M → F}
    (hP : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ P) (h0 : ∀ x ∈ C, P x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] p, ∀ a : ℂ, ‖(show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) P (u.map z).2)
      (curveDeriv u z (Y z * a)).2‖ ≤ ε * ‖a‖ := by
  have : T2Space u.Domain := hu.2.1
  have : IsManifold 𝓘(ℂ) ω u.Domain := hu.2.2.2.1
  obtain ⟨hm, γ, L, c, hγ, rfl, -, hW⟩ := hC
  obtain ⟨ψ, hψ, hψα, hψ0⟩ := exists_section_ne_zero hα (countable_singleton (range γ))
    (singleton_subset_iff.2 ⟨γ, L, hγ, rfl⟩)
  obtain ⟨Ψ, K, hK⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => hψ0 _ rfl _ (mem_range_self t)
  have hL : 0 < k * L := mul_pos (Nat.cast_pos.2 hm) hγ.1
  have hK' := hK.isTube.cover hm
  obtain ⟨U, R, h⟩ := exists_isEndLift (θ := c / (k * L)) (s := τ p) (p := p) hα hn hJ hu hL hγ.2.1
    hK' fun W hWd => (hW W hWd).mono fun r hr t => by
      rw [mul_add, mul_div_cancel₀ _ hL.ne', add_comm]
      exact hr t
  set Ψ' : ℝ × ℂ → M := fun p => Ψ (k * p.1, p.2)
  have h1 := eventually_norm_comp_lt (hP.comp hK'.contMDiff).contDiff
    (fun t z => congrArg P (hK'.map_add_one t z)) (fun t => by
      rw [Function.comp_apply, hK'.map_zero]
      exact h0 _ (mem_range_self _)) hε
  have ht : Tendsto (endCoordinate u p (τ p)) (𝓝[≠] p)
      (comap (fun ζ : ℂ => (τ p : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p (τ p))
  obtain ⟨R₁, hc, -⟩ := exists_isCoordinate_end hY hp (.of_forall fun _ => trivial)
  obtain ⟨a₀, ha₀⟩ := h.exists_tendsto
  have h2 : Tendsto (fun ζ : ℂ => ((U ζ).2 - (ζ.im + c / (k * L), 0), fderiv ℝ U ζ))
      (comap (fun ζ : ℂ => (τ p : ℤ) * ζ.re) atTop) (𝓝 (0, cylinderMap)) :=
    ((continuous_snd.tendsto' (0 : ℝ × ℝ × ℂ) 0 rfl).comp ha₀).prodMk_nhds h.tendsto_fderiv
  filter_upwards [ht.eventually (h2.eventually h1), ht.eventually
    (tendsto_comap.eventually (eventually_gt_atTop (max R R₁))), self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with z h3 hz hzp hzs a
  set ζ := endCoordinate u p (τ p) z
  have hzζ : endMap u p (τ p) ζ = z := endMap_endCoordinate (τ p) hzs hzp
  have hζ : R₁ < τ p * ζ.re := (le_max_right _ _).trans_lt hz
  have h4 := hc.mem_interior hζ
  set b := exp (2 * Real.pi * l p * ζ.im * I) with hb
  have hb1 : ‖b‖ = 1 := by
    rw [← norm_exp_ofReal_mul_I (2 * Real.pi * l p * ζ.im)]
    push_cast
    rfl
  have hb0 : conj b ≠ 0 := (map_ne_zero conj).2 (exp_ne_zero _)
  have hR : R < τ p * ζ.re := (le_max_left _ _).trans_lt hz
  have h5 := h.curveDeriv_eq ((hu.2.2.2.2.1.contMDiffAt
    (isOpen_punctured.mem_nhds h4)).mdifferentiableAt (by simp)) hc hζ hR hK'.contMDiff
      ((conj b)⁻¹ * a)
  rw [← hb, hzζ, show conj b * Y z * ((conj b)⁻¹ * a) = Y z * a by field_simp] at h5
  have h6 : (u.map z).2 = Ψ' (U ζ).2 := hzζ ▸ congrArg Prod.snd (h.map_endMap hR)
  have h7 := ((hP _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (U ζ).2
    ((hK'.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h8 := h3 (ζ.im + c / (k * L))
  rw [add_sub_cancel] at h8
  rw [h5, h6]
  refine (congrArg (fun L : ℝ × ℂ →L[ℝ] F => ‖L (fderiv ℝ U ζ ((conj b)⁻¹ * a)).2‖)
    h7.mfderiv).symm.le.trans ?_
  rw [mfderiv_eq_fderiv]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h8.le ((conj b)⁻¹ * a)).trans_eq ?_
  rw [norm_mul, norm_inv, norm_conj, hb1, inv_one, one_mul]

/-- A linear map of pairs that is small on the first factor and has a bounded right inverse is
large on the second factor. -/
private theorem norm_le_of_forall_eq {D : ℂ × ℂ →L[ℝ] ℂ} {B ε : ℝ} (hε : 0 ≤ ε)
    (hB : 2 * ε * B ≤ 1) {S : ℂ →L[ℝ] ℂ × ℂ} (hS : ∀ c, D (S c) = c ∧ ‖S c‖ ≤ B * ‖c‖)
    (h : ∀ a, ‖D (a, 0)‖ ≤ ε * ‖a‖) (b : ℂ) : ‖b‖ ≤ 2 * B * ‖D (0, b)‖ := by
  have h1 (c : ℂ) : ‖c‖ ≤ 2 * ‖D (0, (S c).2)‖ := by
    have h2 : D (S c) = D ((S c).1, 0) + D (0, (S c).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h3 := norm_add_le (D ((S c).1, 0)) (D (0, (S c).2))
    rw [← h2, (hS c).1] at h3
    have h4 : ‖D ((S c).1, 0)‖ ≤ ε * (B * ‖c‖) :=
      (h _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hS c).2) hε)
    nlinarith [norm_nonneg c]
  have h2 : Injective (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp S : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun c (hc : (S c).2 = 0) => norm_le_zero_iff.1 ?_
    simpa only [hc, Prod.mk_zero_zero, map_zero, norm_zero, mul_zero] using h1 c
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective.1 h2) b
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hS 1).2
  refine ((norm_snd_le (S c)).trans (hS c).2).trans ?_
  rw [mul_comm 2 B, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 c) hB0

/-- A plane in `ℂ × ℂ` close to the first factor is a graph. -/
private theorem exists_equiv_of_norm_le {S : ℂ →L[ℝ] ℂ × ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h0 : ∀ h, h ≠ 0 → S h ≠ 0) (h : ∀ h, ‖(S h).2‖ ≤ ρ * ‖(S h).1‖) :
    ∃ (A : ℂ ≃L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ), ‖L‖ ≤ ρ ∧ ∀ h, S h = (A h, L (A h)) := by
  have h1 : Injective (((ContinuousLinearMap.fst ℝ ℂ ℂ).comp S : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun c (hc : (S c).1 = 0) => not_imp_not.1 (h0 c) ?_
    have h2 := h c
    rw [hc, norm_zero, mul_zero] at h2
    exact Prod.ext hc (norm_le_zero_iff.1 h2)
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv
  have hA (c : ℂ) : A c = (S c).1 := rfl
  refine ⟨A, ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp S).comp (A.symm : ℂ →L[ℝ] ℂ),
    ContinuousLinearMap.opNorm_le_bound _ hρ fun c => ?_, fun c => Prod.ext rfl ?_⟩
  · have h2 := h (A.symm c)
    rwa [← hA, A.apply_symm_apply] at h2
  · simp

omit [T2Space M] [CompactSpace M] in
private theorem mem_reebOrbits_of_isEnd {s : ℤˣ} (h : u.IsEnd α p s C k) : C ∈ reebOrbits α :=
  let ⟨_, γ, T, _, hγ, h, _⟩ := h
  ⟨γ, T, hγ, h⟩

/-- An embedding of the manifold in a vector space with a component that vanishes on the orbit. -/
private theorem exists_orbitEmbedding (hα : IsContactForm o α) (hC : C ∈ reebOrbits α) :
    ∃ n : ℕ, let F := ℂ × EuclideanSpace ℝ (Fin n)
    ∃ ι : M → F, ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι ∧ Injective ι ∧
      (∀ x, Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) ∧ (∀ x ∈ C, (ι x).1 = 0) ∧
      ∃ B : ℝ, ∀ᶠ x in 𝓝ˢ C, ∃ L : ℂ →L[ℝ] Space, ∀ c,
        let v := (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x) (L c)
        v.1 = c ∧ ‖v‖ ≤ B * ‖c‖ := by
  obtain ⟨n, e, he, hi, hi'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨P, hP, hP0, B, hB⟩ := exists_orbitFunction hα hC he
  have h1 (x : M) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin n)) (fun x => (P x, e x)) x =
      (show Space →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P x).prod
        (show Space →L[ℝ] EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 3) (𝓡 n) e x) := by
    refine HasMFDerivAt.mfderiv ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((hP x).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      ((he x).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨n, fun x => (P x, e x), hP.prodMk_space he, fun x y h => hi.injective
    (congrArg Prod.snd h), fun x a b h => hi' x ?_, hP0, max 1 B, hB.mono fun x ⟨L, hL⟩ =>
      ⟨L, fun c => ?_⟩⟩
  · rw [h1] at h
    exact congrArg Prod.snd h
  · rw [h1]
    refine ⟨(hL c).1, max_le ?_ ((hL c).2.trans (by gcongr; exact le_max_right _ _))⟩
    exact (congrArg norm (hL c).1).trans_le
      (le_mul_of_one_le_left (norm_nonneg c) (le_max_left _ _))

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
private theorem mfderiv_fst {ι : M → ℂ × F} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × F) ∞ ι) (x : M) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (ι x).1) x = (ContinuousLinearMap.fst ℝ ℂ F).comp
      (show Space →L[ℝ] ℂ × F from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × F) ι x) :=
  (hasFDerivAt_fst.hasMFDerivAt.comp x ((hι x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

omit [T2Space M] [CompactSpace M] in
/-- Nearly vertical vectors are small in a component in which the Reeb vector is small. -/
private theorem norm_le_of_metricLength_le (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {x : M} {D : Space →L[ℝ] ℂ × F} {K δ η : ℝ} (hK : 0 ≤ K)
    (hD : ∀ ξ, ‖(ContinuousLinearMap.id ℝ ℝ).prodMap D ξ‖ ≤ K * metricLength α J x ξ)
    (hR : ‖(D (reebVector α x)).1‖ ≤ δ) {ξ : ℝ × Space} (hξ : metricLength α J x
      (0, ξ.2 - contactCovector α x ξ.2 • reebVector α x) ≤ η * metricLength α J x ξ) :
    ‖(D ξ.2).1‖ ≤ (K * η + δ) * metricLength α J x ξ := by
  set a := contactCovector α x ξ.2
  have h1 : |a| ≤ metricLength α J x ξ := by
    refine Real.abs_le_sqrt ?_
    rw [metricForm_apply, sq, add_left_comm]
    exact le_add_of_nonneg_right (add_nonneg (mul_self_nonneg _)
      ((isComplexPlane hα hJ x).form_structure_nonneg
        ((isStableStructure_of_isContactForm hα hJ).complex_field x) _))
  have h2 : ‖(D (ξ.2 - a • reebVector α x)).1‖ ≤ K * (η * metricLength α J x ξ) :=
    ((norm_fst_le _).trans (norm_snd_le _)).trans ((hD (0, ξ.2 - a • reebVector α x)).trans
      (mul_le_mul_of_nonneg_left hξ hK))
  have h3 : (D ξ.2).1 = (D (ξ.2 - a • reebVector α x)).1 + a • (D (reebVector α x)).1 := by
    rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, sub_add_cancel]
  have h4 : ‖a • (D (reebVector α x)).1‖ ≤ metricLength α J x ξ * δ := by
    rw [norm_smul]
    exact mul_le_mul h1 hR (norm_nonneg _) ((abs_nonneg a).trans h1)
  rw [h3]
  linarith [norm_add_le (D (ξ.2 - a • reebVector α x)).1 (a • (D (reebVector α x)).1)]

section Discs

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A) (hp : p ∈ u.punctures)
  (hC : u.IsEnd α p (τ p) C k)

include hα hn hJ hE hu hp hC

/-- In a component that vanishes on the orbit the curve has small derivatives. -/
private theorem eventually_norm_imageDeriv_le {ι : M → ℂ × F}
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × F) ∞ ι) (h0 : ∀ x ∈ C, (ι x).1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] p, ∀ a : ℂ, ‖(imageDeriv ι α J E u f Y z 0 (a, 0)).2.1‖ ≤ ε * ‖a‖ := by
  have h1 : ContDiff ℝ ∞ (Prod.fst : ℂ × F → ℂ) := contDiff_fst
  filter_upwards [eventually_norm_mfderiv_curveDeriv_le hα hn hJ hu.isCurve hu.isSurfaceField hp hC
    (h1.contMDiff.comp hι) h0 hε] with z hz a
  rw [imageDeriv_zero hE]
  exact (congrArg (fun L : Space →L[ℝ] ℂ => ‖L (curveDeriv u z (Y z * a)).2‖)
    (mfderiv_fst hι _)).symm.trans_le (hz a)

/-- In a component that measures the distance from the orbit the normal discs have large
derivatives. -/
private theorem exists_eventually_norm_le {ι : M → ℂ × F} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × F) ∞ ι)
    (hι' : ∀ x, Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × F) ι x)) (h0 : ∀ x ∈ C, (ι x).1 = 0) {B : ℝ}
    (hB : ∀ᶠ x in 𝓝ˢ C, ∃ L : ℂ →L[ℝ] Space, ∀ c,
      let v := (show Space →L[ℝ] ℂ × F from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × F) ι x) (L c)
      v.1 = c ∧ ‖v‖ ≤ B * ‖c‖) :
    ∃ K > 0, ∀ᶠ z in 𝓝[≠] p, ∀ b : ℂ, ‖b‖ ≤ K * ‖(imageDeriv ι α J E u f Y z 0 (0, b)).2.1‖ := by
  have : T2Space u.Domain := hu.isCurve.2.1
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hu hι
  obtain ⟨r', hr', hG⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  set K' := |K| * |B| + 1
  have hK' : 0 < K' := by positivity
  refine ⟨2 * K', by positivity, ?_⟩
  filter_upwards [(hC.tendsToEnd hα).near hB, eventually_norm_imageDeriv_le hα hn hJ hE hu hp hC
    hι h0 (ε := 1 / (2 * K')) (by positivity), eventually_mem_interior p] with z h1 h2 h3 b
  obtain ⟨L, hL⟩ := h1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨N, hN⟩ := (hG z h3 0 (by simpa using hr')).2
  have h4 := (hK z h3 0 (by simpa using hr)).2.2 hι'
  have h5 (c : ℂ) : imageDeriv ι α J E u f Y z 0 (N.symm (0, L c)) =
      (0, (show Space →L[ℝ] ℂ × F from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × F) ι (u.map z).2) (L c)) := by
    have h6 : normalDeriv α J E u f Y z 0 (N.symm (0, L c)) = (0, L c) := by
      rw [← hN]
      exact N.apply_symm_apply _
    have h7 : ((constantMove α J E u f 0).map z).2 = (u.map z).2 :=
      congrArg Prod.snd (congrFun (map_constantMove_zero hE) z)
    rw [imageDeriv, ContinuousLinearMap.comp_apply, h6, h7]
    rfl
  refine norm_le_of_forall_eq (D := ((ContinuousLinearMap.fst ℝ ℂ F).comp
    (.snd ℝ ℝ (ℂ × F))).comp (imageDeriv ι α J E u f Y z 0)) (ε := 1 / (2 * K')) (by positivity)
      (by field_simp; exact le_rfl) (S := (N.symm : ℝ × Space →L[ℝ] ℂ × ℂ).comp
        ((ContinuousLinearMap.inr ℝ ℝ Space).comp L)) (fun c => ⟨?_, ?_⟩) h2 b
  · exact (congrArg (fun x : ℝ × ℂ × F => x.2.1) (h5 c)).trans (hL c).1
  · refine (h4 _).trans ((congrArg (fun x : ℝ × ℂ × F => K * ‖x‖) (h5 c)).trans_le ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    calc K * _ ≤ |K| * (|B| * ‖c‖) := by
          gcongr
          exacts [le_abs_self K, (hL c).2.trans (by gcongr; exact le_abs_self B)]
      _ ≤ K' * ‖c‖ := by
          rw [← mul_assoc]
          gcongr
          exact (lt_add_one _).le

omit hp in
/-- Far out the small normal discs are near the orbit. -/
private theorem exists_eventually_mem {U : Set M} (hU : U ∈ 𝓝ˢ C) : ∃ r > 0, ∀ᶠ z in 𝓝[≠] p,
    ∀ w : ℂ, ‖w‖ < r → ((constantMove α J E u f w).map z).2 ∈ U := by
  have : T2Space u.Domain := hu.isCurve.2.1
  obtain ⟨n, e, he, hi, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  have hCc := isCompact_of_mem_reebOrbits hα (mem_reebOrbits_of_isEnd hC)
  obtain ⟨δ, hδ, h⟩ := (hCc.image he.continuous).exists_thickening_subset_open
    (hi.isClosedMap _ (isOpen_interior (s := U)).isClosed_compl).isOpen_compl (by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hy (hi.injective hyx ▸ subset_interior_iff_mem_nhdsSet.2 hU hx))
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_constantMove_sub_le hα hn hJ hE hu he
  have h1 : e ⁻¹' thickening (δ / 2) (e '' C) ∈ 𝓝ˢ C :=
    (isOpen_thickening.preimage he.continuous).mem_nhdsSet.2 fun x hx =>
      self_subset_thickening (half_pos hδ) _ (mem_image_of_mem e hx)
  refine ⟨min r (δ / 2 / (|K| + 1)), lt_min hr (by positivity), ?_⟩
  filter_upwards [(hC.tendsToEnd hα).near h1, eventually_mem_interior p] with z h2 h3 w hw
  have h4 := (norm_snd_le _).trans (hK z h3 w (hw.trans_le (min_le_left _ _)))
  obtain ⟨y, hy, h5⟩ := mem_thickening_iff.1 (h2 0 ⟨le_rfl, zero_le_one⟩)
  have h6 : K * ‖w‖ < δ / 2 := by
    have h7 := (lt_div_iff₀ (by positivity)).1 (hw.trans_le (min_le_right _ _))
    nlinarith [le_abs_self K, norm_nonneg w]
  refine interior_subset (not_not.1 fun h7 => h (mem_thickening_iff.2 ⟨y, hy, ?_⟩)
    (mem_image_of_mem e h7))
  refine (dist_triangle _ (e (u.map z).2) _).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_lt_add (h4.trans_lt h6) h5).trans_eq (add_halves δ)

/-- Points of the normal discs that are near the orbit are near the curve. -/
private theorem exists_eventually_norm_lt : ∃ r > 0, ∀ ρ > 0, ∃ V ∈ 𝓝ˢ C, ∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ,
    ‖w‖ < r → ((constantMove α J E u f w).map z).2 ∈ V → ‖w‖ < ρ := by
  have : T2Space u.Domain := hu.isCurve.2.1
  obtain ⟨n, ι, hι, -, hι', h0, B, hB⟩ := exists_orbitEmbedding hα
    (mem_reebOrbits_of_isEnd hC)
  obtain ⟨K, hK0, hK⟩ := exists_eventually_norm_le hα hn hJ hE hu hp hC hι hι' h0 hB
  obtain ⟨r, K', hr, hK'⟩ := exists_forall_norm_constantMove_sub_sub_le hα hn hJ hE hu hι
  refine ⟨min r (1 / (2 * K * (|K'| + 1))), lt_min hr (by positivity), fun ρ hρ => ?_⟩
  have h1 : {x | ‖(ι x).1‖ < ρ / (4 * K)} ∈ 𝓝ˢ C :=
    (isOpen_lt (continuous_fst.comp hι.continuous).norm
      continuous_const).mem_nhdsSet.2 fun x hx => by
      change ‖(ι x).1‖ < _
      rw [h0 x hx, norm_zero]
      positivity
  refine ⟨_, h1, ?_⟩
  filter_upwards [(hC.tendsToEnd hα).near h1, eventually_mem_interior p, hK]
    with z h2 h3 h4 w hw (h5 : _ < _)
  have h6 : ‖(ι (u.map z).2).1‖ < ρ / (4 * K) := h2 0 ⟨le_rfl, zero_le_one⟩
  have h7 := hK' z h3 w 0 (hw.trans_le (min_le_left _ _)) (by simpa using hr)
  rw [map_constantMove_zero hE, sub_zero, norm_zero, max_eq_left (norm_nonneg w), mul_assoc,
    ← sq] at h7
  replace h7 : ‖(ι ((constantMove α J E u f w).map z).2).1 - (ι (u.map z).2).1 -
      (imageDeriv ι α J E u f Y z 0 (0, w)).2.1‖ ≤ K' * ‖w‖ ^ 2 :=
    ((norm_fst_le _).trans (norm_snd_le _)).trans h7
  rw [norm_sub_rev] at h7
  have h8 := (norm_le_norm_sub_add _ _).trans (add_le_add h7 (norm_sub_le _ _))
  have h9 := (lt_div_iff₀ (by positivity)).1 (hw.trans_le (min_le_right _ _))
  have h10 := (lt_div_iff₀ (by positivity)).1 h5
  have h11 := (lt_div_iff₀ (by positivity)).1 h6
  have h12 := (h4 w).trans (mul_le_mul_of_nonneg_left h8 hK0.le)
  have h13 : K * (K' * ‖w‖ ^ 2) ≤ ‖w‖ / 2 := by
    have h14 := mul_nonneg hK0.le (norm_nonneg w)
    have h15 : K * K' * ‖w‖ ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self K') h14]
    nlinarith [norm_nonneg w]
  linarith

/-- Nearly vertical planes near the orbit are nearly tangent to the curve. -/
private theorem exists_eventually_isNearlyTangent {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > 0, ∃ V ∈ 𝓝ˢ C,
    ∃ η > 0, ∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ, ‖w‖ < r → ((constantMove α J E u f w).map z).2 ∈ V →
      ∀ (v : Parametrisation M) (ζ : v.Domain), v.map ζ = (constantMove α J E u f w).map z →
        IsNearlyVertical α J v η ζ → IsNearlyTangent α J E u f Y v ρ z w ζ := by
  have : T2Space u.Domain := hu.isCurve.2.1
  obtain ⟨n, ι, hι, -, hι', h0, B, hB⟩ := exists_orbitEmbedding hα
    (mem_reebOrbits_of_isEnd hC)
  obtain ⟨K₀, hK₀, hK⟩ := exists_eventually_norm_le hα hn hJ hE hu hp hC hι hι' h0 hB
  obtain ⟨r₁, K₁, hr₁, hK₁⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hu hι
  obtain ⟨r₂, hr₂, hG⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨K₂, hK₂⟩ := exists_forall_metricLength_le hα hJ hι hι'
  set K := max 1 (max K₁ K₂)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 < K := one_pos.trans_le hK1
  set σ := min ρ (1 / 2) with hσ
  have hσ0 : 0 < σ := lt_min hρ one_half_pos
  set c := σ / (4 * K₀) with hc
  have hc0 : 0 < c := by positivity
  have h1 : ContDiff ℝ ∞ (Prod.fst : ℂ × EuclideanSpace ℝ (Fin n) → ℂ) := contDiff_fst
  refine ⟨min (min r₁ r₂) (c / K), lt_min (lt_min hr₁ hr₂) (by positivity), _,
    eventually_norm_mfderiv_reebVector_lt hα (mem_reebOrbits_of_isEnd hC) (h1.contMDiff.comp hι) h0
      (δ := c / K ^ 2) (by positivity), c / K ^ 3, by positivity, ?_⟩
  filter_upwards [eventually_norm_imageDeriv_le hα hn hJ hE hu hp hC hι h0 hc0, hK,
    eventually_mem_interior p] with z h2 h3 h4 w hw (h5 : _ < _) v ζ hv hη
  have hw1 := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨N, hN⟩ := (hG z h4 w (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2
  obtain ⟨h6, h7, -⟩ := hK₁ z h4 w hw1
  let S : ℂ →L[ℝ] ℂ × ℂ := (N.symm : ℝ × Space →L[ℝ] ℂ × ℂ).comp (curveDeriv v ζ)
  have hS (h : ℂ) : normalDeriv α J E u f Y z w (S h) = curveDeriv v ζ h := by
    rw [← hN]
    exact N.apply_symm_apply _
  have hη' (h : ℂ) (hh : h ≠ 0) := hη h hh
  simp only [hv] at hη'
  suffices h8 : ∀ h, ‖(S h).2‖ ≤ σ * ‖(S h).1‖ by
    obtain ⟨A, L, hL, hA⟩ := exists_equiv_of_norm_le hσ0.le (fun h hh h9 => by
      have h10 := hη' h hh
      rw [← hS, h9, map_zero, show metricLength α J _ 0 = 0 by simp [metricLength], mul_zero] at h10
      exact h10.not_ge (Real.sqrt_nonneg _)) h8
    exact ⟨A, L, hL.trans (min_le_left _ _), fun h => by rw [← hA, hS]⟩
  intro h
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  set a := (S h).1 with ha
  set b := (S h).2 with hb
  have hab : S h = (a, b) := rfl
  set m := ‖(a, b)‖
  set x := ((constantMove α J E u f w).map z).2
  have h8 (ξ : ℝ × Space) :=
    (hK₂ x ξ).2.trans (mul_le_mul_of_nonneg_right hKK₂ (Real.sqrt_nonneg _))
  have h9 := norm_le_of_metricLength_le hα hJ hK0.le h8 (δ := c / K ^ 2) ?_ (hη' h hh).le
  · have h10 : imageDeriv ι α J E u f Y z w (a, b) = (ContinuousLinearMap.id ℝ ℝ).prodMap
        (show Space →L[ℝ] ℂ × EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 3) 𝓘(ℝ, _) ι x)
          (curveDeriv v ζ h) := by
      rw [← hS]
      rfl
    have h11 : metricLength α J x (curveDeriv v ζ h) ≤ K ^ 2 * m := by
      refine (hK₂ x _).1.trans ?_
      rw [← h10, sq, mul_assoc]
      exact mul_le_mul hKK₂ (ContinuousLinearMap.le_of_opNorm_le _ (h6.trans hKK₁) _)
        (norm_nonneg _) hK0.le
    have h12 : ‖(imageDeriv ι α J E u f Y z w (a, b)).2.1‖ ≤ 2 * c * m := by
      rw [h10]
      refine h9.trans ((mul_le_mul_of_nonneg_left h11 (by positivity)).trans_eq ?_)
      field_simp
      ring
    have h13 : ‖((imageDeriv ι α J E u f Y z w - imageDeriv ι α J E u f Y z 0) (a, b)).2.1‖ ≤
        c * m := by
      refine ((norm_fst_le _).trans (norm_snd_le _)).trans
        (ContinuousLinearMap.le_of_opNorm_le _ (h7.trans ?_) _)
      refine (mul_le_mul hKK₁ (hw.trans_le (min_le_right _ _)).le (norm_nonneg _)
        hK0.le).trans_eq ?_
      field_simp
    have h14 : (imageDeriv ι α J E u f Y z 0 (0, b)).2.1 =
        (imageDeriv ι α J E u f Y z w (a, b)).2.1 -
          ((imageDeriv ι α J E u f Y z w - imageDeriv ι α J E u f Y z 0) (a, b)).2.1 -
          (imageDeriv ι α J E u f Y z 0 (a, 0)).2.1 := by
      have h15 : imageDeriv ι α J E u f Y z 0 (a, b) =
          imageDeriv ι α J E u f Y z 0 (a, 0) + imageDeriv ι α J E u f Y z 0 (0, b) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      simp [h15]
    have h15 : ‖b‖ ≤ σ * m := by
      refine (h3 b).trans ?_
      have h16 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h12 h13))
        ((h2 a).trans (mul_le_mul_of_nonneg_left (norm_fst_le (a, b)) hc0.le)))
      rw [← h14] at h16
      refine (mul_le_mul_of_nonneg_left h16 hK₀.le).trans_eq ?_
      rw [hc]
      field_simp
      ring
    rcases le_total ‖a‖ ‖b‖ with h16 | h16
    · have h17 : m = ‖b‖ := max_eq_right h16
      have h18 : σ ≤ 1 / 2 := min_le_right _ _
      nlinarith [norm_nonneg a, norm_nonneg b]
    · rwa [show m = ‖a‖ from max_eq_left h16] at h15
  · exact (congrArg (fun L : Space →L[ℝ] ℂ => ‖L (reebVector α x)‖)
      (mfderiv_fst hι x)).symm.trans_le h5.le

/-- **Nearly vertical planes** at an end are nearly tangent to the curve: there the points of the
normal discs that are close to the orbit are close to the curve. -/
theorem exists_forall_isNearlyTangent {U : Set M} (hU : U ∈ 𝓝ˢ C) : ∃ r₁ > 0,
    (∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ, ‖w‖ < r₁ → ((constantMove α J E u f w).map z).2 ∈ U) ∧
    ∀ ρ > 0, ∃ V ∈ 𝓝ˢ C, ∃ η > 0, ∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ, ‖w‖ < r₁ →
      ((constantMove α J E u f w).map z).2 ∈ V → ‖w‖ < ρ ∧
        ∀ (v : Parametrisation M) (ζ : v.Domain), v.map ζ = (constantMove α J E u f w).map z →
          IsNearlyVertical α J v η ζ → IsNearlyTangent α J E u f Y v ρ z w ζ := by
  obtain ⟨r, hr, h1⟩ := exists_eventually_mem hα hn hJ hE hu hC hU
  obtain ⟨r', hr', h2⟩ := exists_eventually_norm_lt hα hn hJ hE hu hp hC
  refine ⟨min r r', lt_min hr hr', h1.mono fun z hz w hw => hz w (hw.trans_le (min_le_left _ _)),
    fun ρ hρ => ?_⟩
  obtain ⟨s, hs, V, hV, η, hη, h3⟩ := exists_eventually_isNearlyTangent hα hn hJ hE hu hp hC hρ
  obtain ⟨V', hV', h4⟩ := h2 (min ρ s) (lt_min hρ hs)
  refine ⟨V ∩ V', Filter.inter_mem hV hV', η, hη, ?_⟩
  filter_upwards [h3, h4] with z h5 h6 w hw hwV
  have h7 := h6 w (hw.trans_le (min_le_right _ _)) hwV.2
  exact ⟨h7.trans_le (min_le_left _ _), h5 w (h7.trans_le (min_le_right _ _)) hwV.1⟩

end Discs

end EmbeddedContact
