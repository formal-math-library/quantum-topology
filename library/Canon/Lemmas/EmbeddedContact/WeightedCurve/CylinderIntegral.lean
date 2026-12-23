/-
Integrals over currents that tend to cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyHolomorphic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Leaves
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitIntegral
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PieceEnergy

/-!
# Integrals over cylinders

If a sequence of holomorphic currents tends to the cylinders over an orbit set, then the integrals
of the forms `u ds ∧ α`, where `u` is a function of the height, tend to those over the cylinders,
which see the action of the orbit set.

## Main results

* `EmbeddedContact.setIntegral_reebOrbit_eq`: functions with small support on a cylinder.
* `EmbeddedContact.tendsto_pieceIntegral_of_cylinderWeight`: the integrals converge.
-/

open scoped Manifold ContDiff Topology
open Complex Filter Function Metric Set MeasureTheory FarFloer.Taubes Manifold3

noncomputable section

namespace EmbeddedContact

/-- **Periodic functions** on the plane have the same integral over all strips. -/
theorem setIntegral_strip_eq {F : ℂ → ℝ} {T : ℝ} (hT : 0 < T) (hF : Periodic F (T * I))
    (a b : ℝ) : ∫ ζ in im ⁻¹' Ioc a (a + T), F ζ = ∫ ζ in im ⁻¹' Ioc b (b + T), F ζ := by
  have h (t : ℝ) : IsAddFundamentalDomain (AddSubgroup.zmultiples (T * I : ℂ))
      (im ⁻¹' Ioc t (t + T)) := by
    refine .mk' (measurable_im measurableSet_Ioc).nullMeasurableSet fun x => ?_
    have h1 : Injective fun n : ℤ => n • (T * I : ℂ) := fun n k h => by
      simpa [hT.ne'] using h
    have h2 : Bijective (codRestrict (fun n : ℤ => n • (T * I : ℂ))
        (AddSubgroup.zmultiples (T * I : ℂ)) fun n => ⟨n, rfl⟩) :=
      (Equiv.ofInjective _ h1).bijective
    refine h2.existsUnique_iff.2 ?_
    simpa [AddSubgroup.vadd_def, add_comm] using existsUnique_add_zsmul_mem_Ioc hT x.im t
  refine (h a).setIntegral_eq (h b) ?_
  rintro ⟨_, n, rfl⟩ x
  exact (congrArg F (add_comm _ _)).trans (hF.zsmul n x)

/-- Integrals of functions of the height. -/
theorem setIntegral_strip_re {T : ℝ} (hT : 0 < T) (u : ℝ → ℝ) :
    ∫ ζ in im ⁻¹' Ioc 0 T, u ζ.re = T * ∫ s, u s := by
  have h1 := volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding (fun p => u p.1 * 1) (univ ×ˢ Ioc 0 T)
  have h2 := setIntegral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume) u
    (fun _ => 1) univ (Ioc 0 T)
  rw [Measure.restrict_univ, setIntegral_one_eq_measureReal, Real.volume_real_Ioc_of_le hT.le,
    sub_zero, mul_comm] at h2
  have h3 : measurableEquivRealProd ⁻¹' univ ×ˢ Ioc 0 T = im ⁻¹' Ioc 0 T := by
    ext ζ
    simp
  simpa [h3] using h1.trans h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → M} {T : ℝ}

/-- **Functions with small support** on the cylinder over a closed orbit. -/
theorem setIntegral_reebOrbit_eq (hγ : IsReebOrbit α γ T) (ζ₀ : ℂ) {ρ : ℝ} (hρ : ρ ≤ T / 2)
    {g : ℝ × M → ℝ}
    (hg : ∀ p, g p ≠ 0 → p.2 ∈ range γ → ∃ ζ ∈ ball ζ₀ ρ, (ζ.re, γ ζ.im) = p) :
    ∫ ζ in im ⁻¹' Ioc 0 T, g (ζ.re, γ ζ.im) = ∫ ζ in ball ζ₀ ρ, g (ζ.re, γ ζ.im) := by
  have h1 := setIntegral_strip_eq (F := fun ζ => g (ζ.re, γ ζ.im)) hγ.1 (fun ζ => by
    simp [hγ.2.2.1 ζ.im]) 0 (ζ₀.im - T / 2)
  rw [zero_add] at h1
  have h2 {ζ : ℂ} (hζ : ζ ∈ ball ζ₀ ρ) : |ζ.im - ζ₀.im| < T / 2 :=
    (abs_im_le_norm (ζ - ζ₀)).trans_lt ((mem_ball_iff_norm.1 hζ).trans_le hρ)
  refine h1.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurable_im measurableSet_Ioc) (fun ζ hζ => ?_) fun ζ hζ => ?_)
  · have h3 := abs_lt.1 (h2 hζ)
    exact ⟨by linarith, by linarith⟩
  · by_contra h3
    obtain ⟨z, hz, h4⟩ := hg _ h3 (mem_range_self _)
    have h5 := abs_lt.1 (h2 hz)
    have h6 := eq_of_isReebOrbit hγ (congrArg Prod.snd h4) (abs_lt.2
      ⟨by linarith [hζ.1.2], by linarith [hζ.1.1]⟩)
    exact hζ.2 (Complex.ext (congrArg Prod.fst h4) h6 ▸ hz)

variable {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {ϕ : ℝ → M → M}

/-- The form `ds ∧ α` on the cylinder over a trajectory. -/
theorem tamingDensity_leafMap (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hϕ : IsReebFlow α ϕ) (x : ℝ × M) (δ : ℝ) (g : ℝ × M → ℝ) (z : ℂ) :
    tamingDensity α g 0 (fun z : ℂ => leafMap ϕ x (δ * z)) z =
      δ ^ 2 * g (leafMap ϕ x (δ * z)) := by
  obtain ⟨R, hR, h1⟩ := exists_curveDeriv_leafMap hϕ x (δ * z)
  have h2 (v : ℂ) : curveDeriv (planeMap ∅ fun z : ℂ => leafMap ϕ x (δ * z)) z v =
      ((δ * v).re, (δ * v).im • R) := by
    rw [← h1]
    have h2 := (isHolomorphicMap_leafMap hα hX hϕ x).curveDeriv_comp isOpen_univ (z := z)
      (θ := fun z => δ * z) (by fun_prop) (mem_univ _) v
    rwa [deriv_const_mul_id'] at h2
  have h3 : α (leafMap ϕ x (δ * z)).2 (fun _ => R) = 1 := hR.1
  have h4 : α (leafMap ϕ x (δ * z)).2 (fun _ => δ • R) = δ :=
    ((α (leafMap ϕ x (δ * z)).2).map_smul_univ (fun _ => δ) fun _ => R).trans (by simp [h3])
  simp [tamingDensity, tamingForm, h2, h4]
  ring

/-- **Functions with small support** on the cylinder over a closed orbit, near a point of it. -/
theorem setIntegral_reebOrbit_eq_leafMap [T2Space M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hϕ : IsReebFlow α ϕ) (hγ : IsReebOrbit α γ T) {x : ℝ × M}
    (hx : x.2 ∈ range γ) {δ r : ℝ} (hδ : 0 < δ) (hr : δ * r ≤ T / 2) {g : ℝ × M → ℝ}
    (hg : ∀ y, g y ≠ 0 → y.2 ∈ range γ → ∃ z ∈ ball 0 (δ * r), leafMap ϕ x z = y) :
    ∫ ζ in im ⁻¹' Ioc 0 T, g (ζ.re, γ ζ.im) =
      ∫ z in ball 0 r, tamingDensity α g 0 (fun z : ℂ => leafMap ϕ x (δ * z)) z := by
  obtain ⟨t₀, ht₀⟩ := hx
  have h1 (z : ℂ) : leafMap ϕ x z = ((⟨x.1, t₀⟩ + z : ℂ).re, γ (⟨x.1, t₀⟩ + z : ℂ).im) := by
    rw [leafMap, ← ht₀, flow_trajectory hα hϕ hγ.2.1]
    simp [add_comm]
  rw [setIntegral_reebOrbit_eq hγ ⟨x.1, t₀⟩ hr fun y hy hyγ => ?_]
  · rw [← (measurePreserving_add_left MeasureTheory.volume (⟨x.1, t₀⟩ : ℂ)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft _), preimage_add_ball, sub_self]
    simp only [← h1, tamingDensity_leafMap hα hX hϕ]
    rw [setIntegral_ball_comp_smul (fun z => g (leafMap ϕ x z)) hδ r, smul_eq_mul,
      ← integral_const_mul]
    simp only [real_smul]
  · obtain ⟨z, hz, rfl⟩ := hg y hy hyγ
    exact ⟨⟨x.1, t₀⟩ + z, by simpa using hz, (h1 z).symm⟩

/-- **Points of the cylinders** over an orbit set near a given point. -/
theorem eventually_exists_leafMap_eq_of_isOrbitSet [T2Space M] (hα : IsContactForm o α)
    (hϕ : IsReebFlow α ϕ) {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) (x : ℝ × M) {U : Set ℂ}
    (hU : U ∈ 𝓝 0) : ∀ᶠ y in 𝓝 x, ∀ C ∈ q.support, y.2 ∈ C →
      x.2 ∈ C ∧ ∃ z ∈ U, leafMap ϕ x z = y := by
  refine (Finset.eventually_all _).2 fun C hC => ?_
  by_cases h : x.2 ∈ C
  · have h1 := eventually_exists_leafMap_eq hα hϕ (hq C hC) h 0 hU
    rw [leafMap_zero hϕ] at h1
    exact h1.mono fun y hy hyC => ⟨h, hy hyC⟩
  · filter_upwards [(continuous_snd.tendsto x).eventually ((isCompact_of_mem_reebOrbits hα
      (hq C hC)).isClosed.isOpen_compl.mem_nhds h)] with y hy hyC using (hy hyC).elim

variable [T2Space M] [CompactSpace M] {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {N : ℕ → ℕ}
  {d : ∀ n, Fin (N n) → ℕ} {A : ∀ n, Fin (N n) → Set ℂ} {φ : ∀ n, Fin (N n) → ℂ → ℝ × M}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {L : ℝ}

/-- **Sequences of currents that tend to cylinders** over an orbit set: the integrals of forms
`u ds ∧ α`, where `u` is a function of the height, see its action. -/
theorem tendsto_pieceIntegral_of_cylinderWeight (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hX' : ∀ n, IsTamedStructure (α' n) (X' n))
    (hlim : TendstoStructure α X α' X')
    (ht : ∀ n, IsTiledCurrent (d n) (A n) (φ n) (α' n) (X' n) p m (Z n) (c n))
    (hL : ∀ n, action (α' n) p ≤ L) {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) {a : ℕ → ℝ}
    (hw : TendstoCurve α X univ Z c a (cylinderWeight q)) {u : ℝ → ℝ} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    Tendsto (fun n => pieceIntegral (d n) (A n) (φ n)
        (tamingDensity (α' n) (fun x => u (x.1 - a n)) 0)) atTop
      (𝓝 (action α q * ∫ s, u s)) := by
  classical
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα
  choose γ T hγ hγC using fun C : ↥q.support => hq C C.2
  obtain ⟨δ, hδT, hδ⟩ : ∃ δ, (∀ C, δ ≤ T C / 2) ∧ 0 < δ := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, δ ≤ T C / 2 := eventually_all.2 fun C =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (half_pos (hγ C).1))
    exact (h1.and self_mem_nhdsWithin).exists
  let Λ (g : ℝ × M → ℝ) : ℝ :=
    ∑ C : ↥q.support, q C * ∫ ζ in im ⁻¹' Ioc 0 (T C), g (ζ.re, γ C ζ.im)
  have h1 (x : ℝ × M) : ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ g : ℝ × M → ℝ, Continuous g → tsupport g ⊆ W →
      Tendsto (fun n => pieceIntegral (d n) (A n) (φ n)
        (tamingDensity (α' n) (g ∘ raise (-a n)) 0)) atTop (𝓝 (Λ g)) := by
    have h2 : leafMap ϕ x (δ * 0) = x := by rw [mul_zero, leafMap_zero hϕ]
    have h3 (U : Set ℂ) (hU : U ∈ 𝓝 0) : ∀ᶠ y in 𝓝 x, cylinderWeight q y ≠ 0 →
        cylinderWeight q y = cylinderWeight q x ∧ ∃ z ∈ U, leafMap ϕ x (δ * z) = y := by
      have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
      have h4 : {z : ℂ | z / δ ∈ U} ∈ 𝓝 0 :=
        (by fun_prop : Continuous fun z : ℂ => z / δ).continuousAt.preimage_mem_nhds (by simpa)
      filter_upwards [eventually_exists_leafMap_eq_of_isOrbitSet hα hϕ hq x h4] with y hy hy0
      obtain ⟨C, hC, hyC⟩ := cylinderWeight_ne_zero_iff.1 hy0
      obtain ⟨hxC, z, hz, rfl⟩ := hy C hC hyC
      refine ⟨?_, z / δ, hz, by rw [mul_div_cancel₀ _ hδ']⟩
      rw [cylinderWeight_eq hα hq (hq C hC) hxC, cylinderWeight_eq hα hq (hq C hC) hyC]
    have h4 : curveDeriv (planeMap ∅ fun z : ℂ => leafMap ϕ x (δ * z)) (0 : ℂ) ≠ 0 := fun h => by
      have h4 := tamingDensity_leafMap hα hX hϕ x δ 1 0
      exact (pow_pos hδ 2).ne (by simpa [tamingDensity, tamingForm, h] using h4)
    obtain ⟨r, hr, hr1, W, hW, h5⟩ := exists_tendsto_pieceIntegral hα.1 hX hX' hlim ht hL hw
      (ψ := fun z => leafMap ϕ x (δ * z)) ((isHolomorphicMap_leafMap hα hX hϕ x).comp isOpen_univ
        isOpen_ball (θ := fun z => δ * z) (by fun_prop) fun _ _ => mem_univ _) h4 (h2.symm ▸ h3)
    have h6 := eventually_exists_leafMap_eq_of_isOrbitSet hα hϕ hq x
      (ball_mem_nhds (0 : ℂ) (mul_pos hδ hr))
    refine ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem (h2 ▸ hW) h6),
      fun g hg hgW => ?_⟩
    have h7 := h5 g 0 hg continuous_zero (hgW.trans (interior_subset.trans inter_subset_left))
      (by simp)
    have h8 (C : ↥q.support) : ∫ ζ in im ⁻¹' Ioc 0 (T C), g (ζ.re, γ C ζ.im) =
        if x.2 ∈ (C : Set M) then
          ∫ z in ball 0 r, tamingDensity α g 0 (fun z : ℂ => leafMap ϕ x (δ * z)) z else 0 := by
      have h8 (y : ℝ × M) (hy : g y ≠ 0) := (interior_subset (hgW (subset_tsupport g hy))).2 C C.2
      split_ifs with h9
      · refine setIntegral_reebOrbit_eq_leafMap hα hX hϕ (hγ C) ((hγC C).symm ▸ h9) hδ
          ((mul_le_of_le_one_right hδ.le hr1.le).trans (hδT C)) fun y hy hyC => ?_
        exact (h8 y hy (hγC C ▸ hyC)).2
      · refine setIntegral_eq_zero_of_forall_eq_zero fun ζ _ => ?_
        by_contra hy
        exact h9 (h8 _ hy (hγC C ▸ mem_range_self ζ.im)).1
    have h9 : Λ g = cylinderWeight q x *
        ∫ z in ball 0 r, tamingDensity α g 0 (fun z : ℂ => leafMap ϕ x (δ * z)) z := by
      simp only [Λ, h8]
      rw [cylinderWeight, Finset.sum_filter, ← Finset.sum_coe_sort q.support, Nat.cast_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun C _ => ?_
      split_ifs <;> simp
    rw [h9]
    rw [h2] at h7
    exact h7
  choose W hWo hxW hW using h1
  have hK : IsCompact (tsupport u ×ˢ (univ : Set M)) := huc.isCompact.prod isCompact_univ
  obtain ⟨t, ht'⟩ := hK.elim_finite_subcover W hWo fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  obtain ⟨f, hf, hf1, -, hfc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i => W (t.equivFin.symm i)) (fun i => hWo _) hK (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht' hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩)
  have h1 (x : ℝ × M) : u x.1 = ∑ i, f i x * u x.1 := by
    by_cases hx : x.1 ∈ tsupport u
    · have h2 : ∑ i, f i x = 1 := by simpa using hf1 (x := x) ⟨hx, mem_univ _⟩
      rw [← Finset.sum_mul, h2, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hu' : Continuous fun x : ℝ × M => u x.1 := hu.comp continuous_fst
  have h2 (C : ↥q.support) : ∑ i, ∫ ζ in im ⁻¹' Ioc 0 (T C), f i (ζ.re, γ C ζ.im) * u ζ.re =
      T C * ∫ s, u s := by
    rw [← integral_finsetSum, ← setIntegral_strip_re (hγ C).1]
    · exact integral_congr_ae (.of_forall fun ζ => (h1 (ζ.re, γ C ζ.im)).symm)
    · have h2 : IsCompact (tsupport u ×ℂ Icc 0 (T C)) := Metric.isCompact_of_isClosed_isBounded
        ((isClosed_tsupport u).reProdIm isClosed_Icc) (huc.isCompact.isBounded.reProdIm
          isCompact_Icc.isBounded)
      have h3 := (contMDiff_trajectory hα (hγ C).2.1).continuous
      refine fun i _ => IntegrableOn.of_forall_sdiff_eq_zero ((Continuous.continuousOn
        (by fun_prop)).integrableOn_compact h2) (measurable_im measurableSet_Ioc) fun ζ hζ => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hζ.2 ⟨h, Ioc_subset_Icc_self hζ.1⟩, mul_zero]
  have h3 (n : ℕ) : pieceIntegral (d n) (A n) (φ n)
      (tamingDensity (α' n) (fun x => u (x.1 - a n)) 0) = ∑ i, pieceIntegral (d n) (A n) (φ n)
        (tamingDensity (α' n) ((fun x => f i x * u x.1) ∘ raise (-a n)) 0) := by
    have h3 (i) : Continuous fun x => f i x * u x.1 := (f i).continuous.mul hu'
    refine Eq.trans (congrArg _ (funext₂ fun ψ ζ => ?_)) (pieceIntegral_sum _ fun i _ j =>
      (ht n).integrableOn ((h3 i).comp
          (by fun_prop : Continuous fun x : ℝ × M => (x.1 + -a n, x.2)))
        (hasCompactSupport_comp_raise (hfc i).mul_right _) continuous_zero (C := 0) (by simp) j)
    have h3 (g : ℝ × M → ℝ) :
        tamingDensity (α' n) g 0 ψ ζ = g (ψ ζ) * tamingDensity (α' n) 1 0 ψ ζ :=
      (tamingDensity_eq g 0 ψ ζ).trans (by simp)
    simp only [h3 (_ ∘ _), ← Finset.sum_mul]
    rw [h3, sub_eq_add_neg]
    exact congrArg (· * _) (h1 (raise (-a n) (ψ ζ)))
  have h4 : action α q * ∫ s, u s = ∑ i, Λ fun x => f i x * u x.1 := by
    simp only [Λ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h2]
    rw [action, ← Finset.sum_coe_sort q.support, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← mul_assoc, ← hγC C, sInf_period_eq hα (hγ C)]
  simp only [h3, h4]
  exact tendsto_finsetSum _ fun i _ => hW _ _ ((f i).continuous.mul hu')
    ((tsupport_mul_subset_left ..).trans (hf i))

end EmbeddedContact
