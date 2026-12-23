/-
Holomorphic curves in a symplectisation at great heights.
-/
import Canon.Lemmas.EmbeddedContact.Index.AcrossCylinder
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Curves far up

The points of a holomorphic curve at great heights are near the closed orbits at its ends, and there
discs across the cylinders over these orbits meet the curve as often as its ends run round them. So
the curve, moved down, tends to these cylinders.

## Main results

* `EmbeddedContact.Parametrisation.exists_mem_of_mem_limitSet`: the limits lie over the orbits at
  the ends.
* `EmbeddedContact.Parametrisation.eventually_hasIntersectionNumber`: intersections with discs.
* `EmbeddedContact.tendstoCurve_cylinderWeight`: the limit of the curve.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {γ : ℝ → M} {Ψ : ℝ × ℂ → M} {T : ℝ}

omit [T2Space M] in
/-- The disc across the cylinder over the orbit is positive. -/
theorem IsOrbitTube.intersectionSign_leafMap (h : IsOrbitTube α γ T Ψ) (hα : IsContactForm o α)
    (hγ : IsReebOrbit α γ T) {ϕ : ℝ → M → M} (hϕ : IsReebFlow α ϕ) :
    intersectionSign α (leafMap ϕ (0, γ 0)) (fun z : ℂ => ((0 : ℝ), Ψ (0, z))) 0 0 = 1 := by
  let L := Ends.modelDeriv Ψ (0, 0)
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (0, 0) L :=
    (h.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
  have h0 : Ψ (0, 0) = γ 0 := by simpa using h.map_zero 0
  -- the disc
  have h1 (v : ℂ) : pairDeriv (fun z : ℂ => ((0 : ℝ), Ψ (0, z))) 0 v = (0, L (0, v)) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z : ℂ => ((0 : ℝ), Ψ (0, z))) 0
        ((0 : ℂ →L[ℝ] ℝ).prod (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) :=
      (hasMFDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk
        (hL.comp (0 : ℂ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : ℂ)).hasMFDerivAt)
    rw [pairDeriv_eq_mfderiv h2.mdifferentiableAt]
    exact DFunLike.congr_fun h2.mfderiv v
  -- the cylinder
  obtain ⟨R, hR, h2⟩ := exists_curveDeriv_leafMap hϕ (0, γ 0) 0
  have h3 : R = T⁻¹ • L (1, 0) := by
    rw [Complex.zero_im, hϕ.2.1] at hR
    have h4 : HasFDerivAt (fun t : ℝ => ((T⁻¹ * t, 0) : ℝ × ℂ))
        ((T⁻¹ • ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul _).prodMk (hasFDerivAt_const _ _)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0
        (L.comp ((T⁻¹ • ContinuousLinearMap.id ℝ ℝ).prod 0)) := by
      have h6 : γ = Ψ ∘ fun t : ℝ => ((T⁻¹ * t, 0) : ℝ × ℂ) := funext fun t => by
        rw [comp_apply, h.map_zero, mul_inv_cancel_left₀ hγ.1.ne']
      rw [h6]
      refine HasMFDerivAt.comp (0 : ℝ) ?_ h4.hasMFDerivAt
      rwa [mul_zero]
    have h6 := (Reeb.existsUnique_isReebVector hα (γ 0)).unique hR (hγ.2.1.2 0)
    refine h6.trans ((DFunLike.congr_fun h5.mfderiv (1 : ℝ)).trans
      ((congrArg L ?_).trans (L.map_smul T⁻¹ (1, 0))))
    exact Prod.ext rfl (smul_zero _).symm
  have h4 (v : ℂ) : pairDeriv (leafMap ϕ (0, γ 0)) 0 v = (v.re, v.im • R) := h2 v
  have h5 := h.volume_pos 0
  rw [volume_line, h0] at h5
  have h6 : 0 < volume α (γ 0) ![(1, 0), (0, R), (0, L (0, 1)), (0, L (0, Complex.I))] := by
    rw [volume_line, h3]
    let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) (γ 0)
    exact lt_of_lt_of_eq (mul_pos (inv_pos.2 hγ.1) h5) (η.vecCons_smul _ _ _).symm
  rw [intersectionSign, h1, h1, h4, h4, leafMap_zero hϕ]
  simp [sign_pos h6]

section Ends

variable {u : Parametrisation M} {s : u.Domain → ℤˣ} {C : u.Domain → Set M} {k : u.Domain → ℕ}
  {σ : ℤˣ}

/-- The points of a curve at great heights are near the punctures at this end of the line. -/
theorem Parametrisation.exists_forall_mem_puncturedDisc [CompactSpace u.Domain]
    (hα : IsContactForm o α) (hu : ContinuousOn u.map u.interior)
    (h : ∀ z ∈ u.punctures, u.IsEnd α z (s z) (C z) (k z)) (σ : ℤˣ) {R : ℝ} (hR : 0 < R) :
    ∃ H : ℝ, ∀ w ∈ u.interior, H < (σ : ℤ) * (u.map w).1 →
      ∃ z ∈ u.punctures, s z = σ ∧ w ∈ puncturedDisc z R := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u.punctures, ∀ w ∈ puncturedDisc z r,
      0 < ((s z : ℤ) : ℝ) * (u.map w).1 := (Finset.eventually_all _).2 fun z hz =>
    eventually_forall_puncturedDisc (((h z hz).tendsToEnd hα).height 0 |>.mono fun w hw =>
      hw 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨r, hr, h1⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hR)).and h1).exists
  obtain ⟨H, hH⟩ := exists_forall_le_of_notMem_puncturedDisc (A := u.punctures) hr.1
    (f := fun w => ((σ : ℤ) : ℝ) * (u.map w).1)
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hu))
  refine ⟨max H 0, fun w hw hwH => ?_⟩
  by_contra! h2
  refine ((le_max_left H 0).trans_lt hwH).not_ge (hH w hw fun z hz hwz => ?_)
  exact h2 z hz (eq_of_pos_mul (h1 z hz w hwz) ((le_max_right H 0).trans_lt hwH))
    ⟨hwz.1, hwz.2.1, hwz.2.2.trans hr.2⟩

/-- Far up the points of a curve are near the orbits at its ends. -/
theorem Parametrisation.exists_forall_mem_of_mem_nhdsSet [CompactSpace u.Domain]
    (hα : IsContactForm o α) (hu : ContinuousOn u.map u.interior)
    (h : ∀ z ∈ u.punctures, u.IsEnd α z (s z) (C z) (k z)) {σ : ℤˣ} {N : Set M}
    (hN : ∀ z ∈ u.punctures, s z = σ → N ∈ 𝓝ˢ (C z)) :
    ∃ H : ℝ, ∀ w ∈ u.interior, H < (σ : ℤ) * (u.map w).1 → (u.map w).2 ∈ N := by
  have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ z ∈ u.punctures, s z = σ → ∀ w ∈ puncturedDisc z R,
      (u.map w).2 ∈ N := (Finset.eventually_all _).2 fun z hz => by
    by_cases hσ : s z = σ
    · exact (eventually_forall_puncturedDisc (((h z hz).tendsToEnd hα).near (hN z hz hσ))).mono
        fun R hR _ w hw => hR w hw 0 (left_mem_Icc.2 zero_le_one)
    · exact .of_forall fun R h2 => (hσ h2).elim
  obtain ⟨R, hR, h1⟩ := (eventually_mem_nhdsWithin.and h1).exists
  obtain ⟨H, hH⟩ := Parametrisation.exists_forall_mem_puncturedDisc hα hu h σ hR
  refine ⟨H, fun w hw hwH => ?_⟩
  obtain ⟨z, hz, hσ, hwz⟩ := hH w hw hwH
  exact h1 z hz hσ w hwz

open Classical in
/-- **The intersections far up** of a disc across the cylinder over a closed orbit with a curve. -/
theorem Parametrisation.eventually_hasIntersectionNumber [CompactSpace u.Domain] [T2Space u.Domain]
    [IsManifold 𝓘(ℂ) ω u.Domain] (hα : IsContactForm o α) (hu : ContinuousOn u.map u.interior)
    (h : ∀ z ∈ u.punctures, u.IsEnd α z (s z) (C z) (k z)) (hγ : IsReebOrbit α γ T)
    (hΨ : IsOrbitTube α γ T Ψ) {ρ δ : ℝ} {N : Set M} {κ η : M → ℂ} (hN : IsTubeChart γ Ψ ρ N κ η)
    (hδ : 0 < δ) (hδρ : δ < ρ) (hδC : ∀ z ∈ u.punctures, s z = σ → C z ≠ range γ →
      ∀ w ∈ closedBall (0 : ℂ) 1, Ψ (0, δ * w) ∉ C z) :
    ∀ᶠ a : ℝ in atTop, HasIntersectionNumber α (ball 0 1 ×ˢ u.interior)
      (fun z : ℂ => ((σ : ℤ) * a, Ψ (0, δ * z))) u.map
        (∑ z ∈ u.punctures with s z = σ ∧ C z = range γ, (k z : ℤ)) := by
  let K : Set M := (fun w : ℂ => Ψ (0, δ * w)) '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image
    (hΨ.contMDiff.continuous.comp (by fun_prop))
  have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ z ∈ u.punctures, s z = σ → C z ≠ range γ →
      ∀ w ∈ puncturedDisc z R, (u.map w).2 ∉ K := (Finset.eventually_all _).2 fun z hz => by
    by_cases hσ : s z = σ ∧ C z ≠ range γ
    · have h2 : Kᶜ ∈ 𝓝ˢ (C z) := hK.isClosed.isOpen_compl.mem_nhdsSet.2 fun y hy hyK => by
        obtain ⟨w, hw, rfl⟩ := hyK
        exact hδC z hz hσ.1 hσ.2 w hw hy
      exact (eventually_forall_puncturedDisc (((h z hz).tendsToEnd hα).near h2)).mono
        fun R hR _ _ w hw => hR w hw 0 (left_mem_Icc.2 zero_le_one)
    · exact .of_forall fun R h2 h3 => (hσ ⟨h2, h3⟩).elim
  have h2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ z ∈ u.punctures, s z = σ ∧ C z = range γ →
      ∀ᶠ a : ℝ in atTop, HasIntersectionNumber α (ball 0 1 ×ˢ puncturedDisc z R)
        (fun z : ℂ => ((σ : ℤ) * a, Ψ (0, δ * z))) u.map (k z) :=
    (Finset.eventually_all _).2 fun z hz => by
      by_cases hσ : s z = σ ∧ C z = range γ
      · have h3 := h z hz
        rw [hσ.1, hσ.2] at h3
        exact (hN.eventually_hasIntersectionNumber hα hΨ hγ hδ hδρ hu h3).mono fun R hR _ => hR
      · exact .of_forall fun R h2 => (hσ h2).elim
  have h3 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ z ∈ u.punctures, ∀ w ∈ puncturedDisc z R, w ∈ u.interior :=
    (Finset.eventually_all _).2 fun z hz => eventually_forall_puncturedDisc
      (nhdsNE_le_cofinite z u.punctures.finite_toSet.compl_mem_cofinite)
  obtain ⟨R, hR, h0, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_pairwiseDisjoint_puncturedDisc u.punctures).and (h1.and (h2.and h3)))).exists
  obtain ⟨H, hH⟩ := Parametrisation.exists_forall_mem_puncturedDisc hα hu h σ hR
  filter_upwards [eventually_gt_atTop H, (Finset.eventually_all _).2 fun z hz =>
    eventually_imp_distrib_left.2 (h2 z hz)] with a ha h2
  refine (HasIntersectionNumber.biUnion (s := {z ∈ u.punctures | s z = σ ∧ C z = range γ})
    (Ω := fun z => ball (0 : ℂ) 1 ×ˢ puncturedDisc z R) (fun z hz w hw hzw => ?_)
      fun z hz => ?_).mono (iUnion₂_subset fun z hz => prod_mono_right fun w hw => ?_)
        fun r hr he => ?_
  · exact (h0 (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hw).1 hzw).set_prod_right _ _
  · exact h2 z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  · exact h3 z (Finset.mem_filter.1 hz).1 w hw
  · have h4 : (σ : ℤ) * (u.map r.2).1 = a := by
      rw [← he]
      rcases Int.units_eq_one_or σ with h4 | h4 <;> simp [h4]
    obtain ⟨z, hz, hσ, hwz⟩ := hH r.2 hr.2 (ha.trans_eq h4.symm)
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, hσ, ?_⟩)) ⟨hr.1, hwz⟩
    by_contra h5
    exact h1 z hz hσ h5 r.2 hwz ⟨r.1, ball_subset_closedBall hr.1, congrArg Prod.snd he⟩

/-- The limits of a curve far up lie over the orbits at its ends. -/
theorem Parametrisation.exists_mem_of_mem_limitSet [CompactSpace u.Domain]
    (hα : IsContactForm o α) (hu : ContinuousOn u.map u.interior)
    (h : ∀ z ∈ u.punctures, u.IsEnd α z (s z) (C z) (k z)) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : ℝ × M} (hq : q ∈ limitSet fun n => raise (-((σ : ℤ) * a n)) '' u.image) :
    ∃ z ∈ u.punctures, s z = σ ∧ q.2 ∈ C z := by
  by_contra! hqC
  have hF : IsCompact (⋃ z ∈ u.punctures.filter (s · = σ), C z) :=
    Finset.isCompact_biUnion _ fun z hz => by
      obtain ⟨-, γ, T, -, hγ, hC, -⟩ := h z (Finset.mem_filter.1 hz).1
      exact isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, hC⟩
  obtain ⟨N, U, hN, hU, hFN, hqU, hd⟩ := SeparatedNhds.of_isCompact_isCompact hF
    (isCompact_singleton (x := q.2)) (disjoint_singleton_right.2 fun hqF => by
      obtain ⟨z, hz, hqz⟩ := mem_iUnion₂.1 hqF
      exact hqC z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2 hqz)
  obtain ⟨H, hH⟩ := Parametrisation.exists_forall_mem_of_mem_nhdsSet hα hu h (σ := σ)
    (N := N) fun z hz hσ => hN.mem_nhdsSet.2
      ((subset_biUnion_of_mem (u := C) (Finset.mem_filter.2 ⟨hz, hσ⟩)).trans hFN)
  have h1 : {q' : ℝ × M | (σ : ℤ) * q.1 - 1 < (σ : ℤ) * q'.1 ∧ q'.2 ∈ U} ∈ 𝓝 q :=
    (continuousAt_const.eventually_lt (continuous_const.mul continuous_fst).continuousAt
      (sub_one_lt _)).and
        (continuousAt_snd.eventually_mem (hU.mem_nhds (singleton_subset_iff.1 hqU)))
  obtain ⟨n, ⟨q', hq', hZ⟩, hn⟩ := ((hq _ h1).and_eventually
    (ha.eventually_gt_atTop (H - (σ : ℤ) * q.1 + 1))).exists
  rw [mem_image_raise_iff, neg_neg] at hZ
  obtain ⟨w, hw, hwq⟩ := hZ
  have h2 : ((σ : ℤ) : ℝ) * σ = 1 := by
    rcases Int.units_eq_one_or σ with h4 | h4 <;> simp [h4]
  have h4 : (σ : ℤ) * (u.map w).1 = (σ : ℤ) * q'.1 + a n := by
    rw [hwq, raise]
    linear_combination a n * h2
  have h3 := hH w hw (by linarith [hq'.1])
  rw [hwq] at h3
  exact disjoint_left.1 hd h3 hq'.2

end Ends

/-- **Far up and far down** a curve tends to the cylinders over its ends. -/
theorem tendstoCurve_cylinderWeight [CompactSpace M] {u : Parametrisation M}
    {X : M → ℝ × Space →L[ℝ] ℝ × Space} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {p m : Set M →₀ ℕ}
    (hpm : u.HasEnds α p m)
    {c : (ℂ → ℝ × M) → ℤ} (hc : IsIntersectionCount α u c) (hc' : IsDiscCount u.image c) (σ : ℤˣ)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoCurve α X univ (fun _ => u.image) (fun _ => c) (fun n => (σ : ℤ) * a n)
      (cylinderWeight (if σ = 1 then p else m)) := by
  classical
  obtain ⟨h1, h2, -, h4, hs, -⟩ := id hu
  obtain ⟨s, C, k, h, hp, hm⟩ := hpm
  obtain ⟨q, hq, hqσ⟩ : ∃ q, q = (if σ = 1 then p else m) ∧
      q = ∑ z ∈ u.punctures with s z = σ, Finsupp.single (C z) (k z) := by
    refine ⟨_, rfl, ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using hp
    · simpa using hm
  rw [← hq]
  have hqC (B : Set M) : q B = ∑ z ∈ u.punctures with s z = σ ∧ C z = B, k z := by
    rw [hqσ, Finsupp.finsetSum_apply, ← Finset.filter_filter, Finset.sum_filter (C · = B)]
    exact Finset.sum_congr rfl fun z _ => Finsupp.single_apply
  have hqs {B : Set M} : B ∈ q.support ↔ ∃ z ∈ u.punctures, s z = σ ∧ C z = B := by
    rw [Finsupp.mem_support_iff, hqC, Ne, Finset.sum_eq_zero_iff]
    push Not
    refine exists_congr fun z => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h3 => h3.1, fun h3 => ⟨h3, (h z h3.1).1.ne'⟩⟩
  have hqo : IsOrbitSet α q := fun B hB => by
    obtain ⟨z, hz, -, rfl⟩ := hqs.1 hB
    obtain ⟨-, γ, T, -, hγ, hC, -⟩ := h z hz
    exact ⟨γ, T, hγ, hC⟩
  have hS : ∀ x ∈ limitSet fun n => raise (-((σ : ℤ) * a n)) '' u.image, cylinderWeight q x ≠ 0 :=
    fun x hx => by
      obtain ⟨z, hz, hσ, hxz⟩ :=
        Parametrisation.exists_mem_of_mem_limitSet hα hs.continuousOn h ha hx
      exact cylinderWeight_ne_zero_iff.2 ⟨C z, hqs.2 ⟨z, hz, hσ, rfl⟩, hxz⟩
  have h3 := tendstoCurve_cylinderWeight_of_isRegularLimit hα hX
    (fun n => hc'.image_raise (-((σ : ℤ) * a n))) hqo hS fun B hB => ?_
  · have h5 (b : ℝ) (x : ℝ × M) : raise b (raise (-b) x) = x :=
      Prod.ext (neg_add_cancel_right x.1 b) rfl
    simpa [image_image, h5] using h3.image_raise fun n => (σ : ℤ) * a n
  obtain ⟨γ, T, hγ, rfl⟩ := hqo B hB
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα
  obtain ⟨Ψ, hΨ⟩ := exists_isOrbitTube_of_isReebOrbit hα hγ
  obtain ⟨ρ, N, κ, η, hN⟩ := hΨ.exists_isTubeChart hγ
  have h0 : Ψ (0, 0) = γ 0 := by simpa using hΨ.map_zero 0
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z : ℂ => ((0 : ℝ), Ψ (0, z)) :=
    contMDiff_const.prodMk (hΨ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)
  refine ⟨(0, γ 0), mem_range_self 0, leafMap ϕ (0, γ 0), fun z => (0, Ψ (0, z)),
    ⟨(isHolomorphicMap_leafMap hα hX hϕ _).1.mono (subset_univ _),
      fun z _ => (isHolomorphicMap_leafMap hα hX hϕ _).2 z (mem_univ z)⟩, leafMap_zero hϕ _,
    fun U hU => ?_, hD, congrArg _ h0, hΨ.intersectionSign_leafMap hα hγ hϕ, ?_⟩
  · have h5 := eventually_exists_leafMap_eq_of_cylinderWeight hα hϕ hqo hB
      (q₀ := (0, γ 0)) (mem_range_self 0) 0 hU
    rw [leafMap_zero hϕ] at h5
    exact h5.mono fun x hx hxZ => (hx (hS x hxZ)).2
  have h5 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ z ∈ u.punctures, s z = σ → C z ≠ range γ →
      ∀ w ∈ closedBall (0 : ℂ) 1, Ψ (0, δ * w) ∉ C z := (Finset.eventually_all _).2 fun z hz => by
    obtain ⟨-, γ', T', -, hγ', hC, -⟩ := h z hz
    by_cases hCγ : C z = range γ
    · exact .of_forall fun δ _ h6 => (h6 hCγ).elim
    · have h6 : γ 0 ∉ C z := fun h6 => hCγ
        (eq_of_mem_reebOrbits hα ⟨γ', T', hγ', hC⟩ ⟨γ, T, hγ, rfl⟩ h6 (mem_range_self 0))
      have h7 := (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
        (x₀ := (0 : ℝ)) (P := fun δ w => Ψ (0, δ * w) ∉ C z) fun w _ => by
          have h8 : Continuous fun r : ℝ × ℂ => Ψ (0, r.1 * r.2) :=
            hΨ.contMDiff.continuous.comp (by fun_prop)
          refine (h8.tendsto (0, w)).eventually ((isCompact_of_mem_reebOrbits hα
            ⟨γ', T', hγ', hC⟩).isClosed.isOpen_compl.mem_nhds ?_)
          simpa [h0] using h6
      exact h7.mono fun δ h8 _ _ => h8
  filter_upwards [nhdsWithin_le_nhds h5, Ioo_mem_nhdsGT hN.pos] with δ h5 hδ
  have hDδ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z : ℂ => ((0 : ℝ), Ψ (0, δ * z)) :=
    hD.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℂ => δ * z).contMDiff
  have h7 := eventually_forall_notMem_of_notMem_limitSet
    (Z := fun n => raise (-((σ : ℤ) * a n)) '' u.image) (isCompact_sphere (0 : ℂ) 1)
    hDδ.continuous fun z hz hZ => by
      obtain ⟨B, hB, hzB⟩ := cylinderWeight_ne_zero_iff.1 (hS _ hZ)
      obtain ⟨z', hz', hσ, rfl⟩ := hqs.1 hB
      by_cases hCγ : C z' = range γ
      · obtain ⟨t, ht⟩ := hCγ ▸ hzB
        have h9 : ‖δ * z‖ = δ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.1.le,
            mem_sphere_zero_iff_norm.1 hz, mul_one]
        have h10 := (hN.map_eq 0 (h9.trans_lt hδ.2)).2
        rw [← show γ t = Ψ (0, δ * z) from ht, (hN.map_orbit hΨ.map_zero hγ.1 t).2] at h10
        rw [← h10, norm_zero] at h9
        exact hδ.1.ne h9
      · exact h5 z' hz' hσ hCγ z (sphere_subset_closedBall hz) hzB
  filter_upwards [ha.eventually (Parametrisation.eventually_hasIntersectionNumber hα hs.continuousOn
    h hγ hΨ hN hδ.1 hδ.2 h5), h7] with n h6 h7
  have h9 : (fun z => raise ((σ : ℤ) * a n) (0, Ψ (0, δ * z))) =
      fun z : ℂ => ((σ : ℤ) * a n, Ψ (0, δ * z)) := funext fun z => Prod.ext (zero_add _) rfl
  have h8 := hc (fun z => raise ((σ : ℤ) * a n) (0, Ψ (0, δ * z)))
    (by rw [h9]; exact contMDiff_const.prodMk hDδ.snd)
    fun z hz hZ => h7 z (mem_sphere_zero_iff_norm.2 hz) (mem_image_raise_iff.2 (by rwa [neg_neg]))
  rw [h9] at h8
  simp only [neg_neg, h9]
  rw [hqC, Nat.cast_sum]
  exact h8.unique hα he (isOpen_ball.prod u.isOpen_interior)
    ((continuous_const.prodMk (hDδ.continuous.snd.comp continuous_fst)).continuousOn.prodMk
      (hs.continuousOn.comp continuousOn_snd fun r hr => hr.2)) h6

end EmbeddedContact
