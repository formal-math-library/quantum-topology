/-
A dual surface with a spherical component.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.FibreDual
import Canon.Lemmas.Checks.DualSurface.Duality
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeEuler

/-!
# A dual surface with a spherical component

In the product of the circle and a closed surface the slice `{1} × Σ_g` is dual to the class of the
projection to the circle.  So is the union of the slice and the boundary of a small ball off it,
which has a larger Euler characteristic.

## Main result

* `ComparisonTheorems.ThurstonNorm.exists_isDualSurface_eulerCharacteristic_eq`: the surface.
-/

open AlgebraicTopology Checks.DualSurface Manifold3 Metric Real Set Topology

namespace ComparisonTheorems.ThurstonNorm

/-- The angle `arcsin (Im z)` turns the right half of the circle twice as fast and stops the left
half. -/
theorem exp_arcsin_im (z : Circle) :
    (0 ≤ (z : ℂ).re → Circle.exp (arcsin (z : ℂ).im) = z) ∧
      ((z : ℂ).re ≤ 0 → z * Circle.exp (arcsin (z : ℂ).im) = Circle.exp π) := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have h2 : √(1 - (z : ℂ).im ^ 2) = |(z : ℂ).re| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  have h3 : sin (arcsin (z : ℂ).im) = (z : ℂ).im :=
    sin_arcsin (by nlinarith [sq_nonneg (z : ℂ).re]) (by nlinarith [sq_nonneg (z : ℂ).re])
  have h4 : ((Circle.exp (arcsin (z : ℂ).im) : Circle) : ℂ) = ⟨|(z : ℂ).re|, (z : ℂ).im⟩ := by
    refine Complex.ext ?_ ?_
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_arcsin, h2]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h3]
  refine ⟨fun h => Circle.ext ?_, fun h => Circle.ext ?_⟩
  · rw [h4, abs_of_nonneg h]
  · rw [Circle.coe_mul, h4, abs_of_nonpos h]
    refine Complex.ext ?_ ?_
    · simp
      linarith
    · simp
      ring

/-- The collar of the slice over `1` and of a sphere of the ball `j`. -/
noncomputable def sphereCollar {D : Type} (j : EuclideanSpace ℝ (Fin 3) → Circle × D) :
    (D ⊕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → Circle × D
  | (.inl y, r) => (Circle.exp (arctan r), y)
  | (.inr u, r) => j ((arctan r / π + 1 / 2) • (u : EuclideanSpace ℝ (Fin 3)))

variable {D : Type} [TopologicalSpace D] {j : EuclideanSpace ℝ (Fin 3) → Circle × D}

/-- The radii of the spheres of the collar lie between `0` and `1`. -/
theorem radius_mem (r : ℝ) : arctan r / π + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := neg_pi_div_two_lt_arctan r
  have h2 := arctan_lt_pi_div_two r
  have hpi := pi_pos
  constructor
  · have : -(1 / 2) < arctan r / π := by rw [lt_div_iff₀ hpi]; linarith
    linarith
  · have : arctan r / π < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
    linarith

/-- For a ball over the left half of the circle the collar is an open embedding. -/
theorem isOpenEmbedding_sphereCollar (hj : IsOpenEmbedding j) (hneg : ∀ v, ((j v).1 : ℂ).re < 0) :
    IsOpenEmbedding (sphereCollar j) := by
  have ha : IsOpenEmbedding arctan := by
    have := tanPartialHomeomorph.symm.isOpenEmbedding rfl
    rwa [coe_tanPartialHomeomorph_symm] at this
  have h1 : IsOpenEmbedding fun z : D × ℝ => (Circle.exp (arctan z.2), z.1) := by
    have h := isOpenEmbedding_exp_arctan (a := 0) one_pos one_le_two
    simp only [zero_add, one_mul] at h
    exact (h.prodMap (IsOpenEmbedding.id (X := D))).comp (Homeomorph.prodComm D ℝ).isOpenEmbedding
  have h2 : IsOpenEmbedding fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      j ((arctan z.2 / π + 1 / 2) • (z.1 : EuclideanSpace ℝ (Fin 3))) := by
    have h3 : IsOpenEmbedding fun r : ℝ =>
        (⟨arctan r / π + 1 / 2, (radius_mem r).1⟩ : Ioi (0 : ℝ)) :=
      .of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
        (((Homeomorph.addRight (1 / 2 : ℝ)).isOpenEmbedding.comp
          (Homeomorph.mulRight₀ (π⁻¹ : ℝ) (inv_ne_zero pi_ne_zero)).isOpenEmbedding).comp ha)
    exact hj.comp ((isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding).comp
      (IsOpenEmbedding.id.prodMap h3))
  have h4 : sphereCollar j = Sum.elim (fun z : D × ℝ => (Circle.exp (arctan z.2), z.1))
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        j ((arctan z.2 / π + 1 / 2) • (z.1 : EuclideanSpace ℝ (Fin 3)))) ∘
      Homeomorph.sumProdDistrib := by
    ext1 ⟨s, r⟩
    cases s <;> rfl
  rw [h4]
  refine (h1.sumElim h2 ?_).comp (Homeomorph.isOpenEmbedding _)
  refine h1.injective.sumElim h2.injective fun a b h => ?_
  have h5 := hneg ((arctan b.2 / π + 1 / 2) • (b.1 : EuclideanSpace ℝ (Fin 3)))
  rw [← h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h5
  exact h5.not_gt (cos_arctan_pos _)

/-- At height `0` the collar is an embedding of the surface and the sphere. -/
theorem isEmbedding_sphereCollar (hj : IsOpenEmbedding j) (hneg : ∀ v, ((j v).1 : ℂ).re < 0) :
    IsEmbedding fun s => sphereCollar j (s, 0) :=
  (isOpenEmbedding_sphereCollar hj hneg).isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The slice over `1` of the product of the circle and a compact surface, together with a small
sphere, is dual to the class of the projection to the circle. -/
theorem isDualSurface_range_sphereCollar [T2Space D] [CompactSpace D] (hj : IsOpenEmbedding j)
    (hneg : ∀ v, ((j v).1 : ℂ).re < 0) (x₀ : Circle × D) :
    IsDualSurface (projectionClass x₀) (range fun s => sphereCollar j (s, 0)) := by
  classical
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => -(2 * π * max 0 (1 - ‖v‖))
  have hcont : Continuous (Function.extend j h 0) := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨v, rfl⟩ := hx
      rw [← hj.continuousAt_iff, Function.extend_comp hj.injective]
      fun_prop
    · have h1 : IsClosed (j '' closedBall 0 1) :=
        ((isCompact_closedBall _ _).image hj.continuous).isClosed
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨v, _, hv⟩ => hx ⟨v, hv⟩] with y hy
      by_cases hy' : y ∈ range j
      · obtain ⟨v, rfl⟩ := hy'
        have h2 : 1 < ‖v‖ := not_le.1 fun h => hy ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
        rw [hj.injective.extend_apply]
        simp [h, max_eq_left (by linarith : 1 - ‖v‖ ≤ 0)]
      · exact (Function.extend_apply' h (0 : Circle × D → ℝ) y hy').symm
  let θ : Circle × D → ℝ := fun q => arcsin (q.1 : ℂ).im + Function.extend j h 0 q
  have hθ : Continuous θ := by fun_prop
  let f : C(Circle × D, Circle) := ⟨fun q => q.1 * Circle.exp (θ q), by fun_prop⟩
  have hpos : ∀ q : Circle × D, 0 ≤ (q.1 : ℂ).re → f q = q.1 * q.1 := fun q hq => by
    have h1 : q ∉ range j := fun ⟨v, hv⟩ => (hneg v).not_ge (by rwa [hv])
    show q.1 * Circle.exp (_ + _) = _
    rw [Function.extend_apply' _ _ _ h1, Pi.zero_apply, add_zero, (exp_arcsin_im q.1).1 hq]
  have hle : ∀ q : Circle × D, (q.1 : ℂ).re ≤ 0 →
      f q = Circle.exp (π + Function.extend j h 0 q) := fun q hq => by
    show q.1 * Circle.exp (_ + _) = _
    rw [Circle.exp_add, ← mul_assoc, (exp_arcsin_im q.1).2 hq, Circle.exp_add]
  have hcollar : ∀ s r, f (sphereCollar j (s, r)) = Circle.exp (2 * arctan r) := by
    rintro (y | u) r
    · refine (hpos (Circle.exp (arctan r), y) ?_).trans (by rw [two_mul, Circle.exp_add])
      show 0 ≤ ((Circle.exp (arctan r) : Circle) : ℂ).re
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact (cos_arctan_pos _).le
    · have hr := radius_mem r
      refine (hle _ (hneg _).le).trans (congrArg Circle.exp ?_)
      show π + Function.extend j h 0 (j _) = _
      rw [hj.injective.extend_apply]
      show π + -(2 * π * max 0 (1 - ‖_‖)) = _
      rw [norm_smul, norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        max_eq_right (by linarith [hr.2])]
      field_simp
      ring
  have hne : ∀ x, x ∉ range (fun s => sphereCollar j (s, 0)) → f x ≠ Circle.exp 0 := by
    intro x hx hfx
    rcases le_or_gt 0 (x.1 : ℂ).re with h0 | h0
    · rw [hpos x h0, Circle.exp_zero] at hfx
      refine hx ⟨.inl x.2, Prod.ext ?_ rfl⟩
      show Circle.exp (arctan 0) = x.1
      rw [arctan_zero, Circle.exp_zero]
      have h1 : (x.1 : ℂ) * x.1 = 1 := by exact_mod_cast congrArg Subtype.val hfx
      rcases mul_self_eq_one_iff.1 h1 with h2 | h2
      · exact Circle.ext h2.symm
      · rw [h2] at h0
        norm_num at h0
    · rw [hle x h0.le, Circle.exp_eq_exp] at hfx
      obtain ⟨k, hk⟩ := hfx
      have hpi := pi_pos
      by_cases hxj : x ∈ range j
      · obtain ⟨v, rfl⟩ := hxj
        rw [hj.injective.extend_apply] at hk
        change π + -(2 * π * max 0 (1 - ‖v‖)) = _ at hk
        have h1 : (1 : ℝ) - 2 * max 0 (1 - ‖v‖) = 2 * k :=
          mul_left_cancel₀ hpi.ne' (by linarith)
        have h2 : max 0 (1 - ‖v‖) ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg v])
        have h3 : 0 ≤ max 0 (1 - ‖v‖) := le_max_left _ _
        have h4 : k = 0 := by
          have h5 : (-1 : ℝ) < k := by linarith
          have h6 : (k : ℝ) < 1 := by linarith
          have h7 : -1 < k := by exact_mod_cast h5
          have h8 : k < 1 := by exact_mod_cast h6
          omega
        rw [h4, Int.cast_zero, mul_zero] at h1
        have h5 : ‖v‖ = 1 / 2 := by
          rcases max_choice 0 (1 - ‖v‖) with h | h <;> rw [h] at h1 <;> linarith
        refine hx ⟨.inr ⟨(2 : ℝ) • v, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, h5]
          norm_num
        · show j ((arctan 0 / π + 1 / 2) • (2 : ℝ) • v) = j v
          rw [arctan_zero, smul_smul]
          norm_num
      · rw [Function.extend_apply' _ _ _ hxj, Pi.zero_apply] at hk
        have h1 : (1 : ℝ) = 2 * k := mul_left_cancel₀ hpi.ne' (by linarith)
        have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
        omega
  have hc := isOpenEmbedding_sphereCollar hj hneg
  have hi := isEmbedding_sphereCollar hj hneg
  let e := hi.toHomeomorph
  refine isDualSurface_of_isDual (isCompact_range hi.continuous)
    ⟨fun z => sphereCollar j (e.symm z.1, z.2),
      ⟨hc.comp (e.symm.prodCongr (.refl ℝ)).isOpenEmbedding,
        fun s => congrArg Subtype.val (e.apply_symm_apply s)⟩, fun y q p n hn => ?_⟩
  refine Eq.trans (Circle.windingNumber_eq_of_homotopic_maps (f := ContinuousMap.fst) (g := f)
    ⟨{ toFun := fun z => z.2.1 * Circle.exp (z.1 * θ z.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun q => by simp
       map_one_left := fun q => by simp [f] }⟩ _) ?_
  refine Crosses.windingNumber_eq (a := 0) (ψ := fun r => 2 * arctan r) (by fun_prop)
    (fun r hr => ?_) (fun r hr => ?_) hne (fun s r => by rw [hcollar, zero_add]) q hn
  · exact ⟨mul_pos two_pos (arctan_pos.2 hr), by linarith [arctan_lt_pi_div_two r]⟩
  · exact ⟨by linarith [neg_pi_div_two_lt_arctan r],
      mul_neg_of_pos_of_neg two_pos (arctan_lt_zero.2 hr)⟩

/-- In the product of the circle and the closed surface of genus `g` the class of the projection to
the circle has a dual surface with a spherical component, so that its Euler characteristic is
`(2 - 2 g) + 2`. -/
theorem exists_isDualSurface_eulerCharacteristic_eq (g : ℕ) (x₀ : Circle × Surface.standard g) :
    ∃ S : Set (Circle × Surface.standard g), IsDualSurface (projectionClass x₀) S ∧
      (∃ c, Surface.HasChiMinus ↥S c) ∧ eulerCharacteristic ↥S = 2 - 2 * g + 2 := by
  have hD : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hD.compactSpace
  obtain ⟨Ψ, hΨ⟩ := hD.isPlanarAt_of_closed x₀.2
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 Ψ.open_target _ (Ψ.map_source hΨ)
  let B := OpenPartialHomeomorph.univBall (Ψ x₀.2) r
  have hB : IsOpenEmbedding fun v => Ψ.symm (B v) :=
    (B.trans Ψ.symm).isOpenEmbedding (eq_univ_of_forall fun v => ⟨by simp [B], hball (by
      rw [← OpenPartialHomeomorph.univBall_target _ hr]
      exact B.map_source (by simp [B]))⟩)
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let j : EuclideanSpace ℝ (Fin 3) → Circle × Surface.standard g := fun v =>
    (Circle.exp (π + 1 * arctan (L v).1), Ψ.symm (B (L v).2))
  have hj : IsOpenEmbedding j := ((isOpenEmbedding_exp_arctan one_pos one_le_two).prodMap hB).comp
    L.toHomeomorph.isOpenEmbedding
  have hneg : ∀ v, ((j v).1 : ℂ).re < 0 := fun v => by
    show ((Circle.exp (π + 1 * arctan (L v).1) : Circle) : ℂ).re < 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, one_mul, add_comm, cos_add_pi]
    exact neg_neg_of_pos (cos_arctan_pos _)
  have e := (isEmbedding_sphereCollar hj hneg).toHomeomorph
  let W : Bool → Set (Surface.standard g ⊕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun b =>
    cond b (range Sum.inl) (range Sum.inr)
  have hW : ∀ b, Surface.IsOfType ↥(W b) (cond b g 0) 0 0 := by
    rintro (_ | _)
    · exact (Surface.isOfType_of_homeomorph_standard
        (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)).of_homeomorph
          IsEmbedding.inr.toHomeomorph
    · exact hD.of_homeomorph IsEmbedding.inl.toHomeomorph
  have hopen : ∀ b, IsOpen (W b) := by
    rintro (_ | _)
    exacts [isOpen_range_inr, isOpen_range_inl]
  have hdisj : Pairwise fun a b => Disjoint (W a) (W b) := by
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, isCompl_range_inl_range_inr.disjoint.symm,
      isCompl_range_inl_range_inr.disjoint, (h rfl).elim]
  have hcov : ⋃ b, W b = univ := by
    rw [← union_eq_iUnion]
    exact range_inl_union_range_inr
  refine ⟨_, isDualSurface_range_sphereCollar hj hneg x₀, ⟨_, (Surface.hasChiMinus_of_fintype W _ _
    hopen hdisj hcov hW).of_homeomorph e⟩, ?_⟩
  obtain ⟨N, hN⟩ := (hW true).eulerCharacteristic_eq_of_compact.1
  obtain ⟨N', hN'⟩ := (hW false).eulerCharacteristic_eq_of_compact.1
  have hfin : ∀ b, IsHomologyFinite ↥(W b) (max N N') := by
    rintro (_ | _)
    exacts [hN'.mono (le_max_right _ _), hN.mono (le_max_left _ _)]
  rw [← eulerCharacteristic_eq_of_homeomorph e,
    eulerCharacteristic_eq_sum_of_parts W hopen hdisj hcov hfin, Fintype.sum_bool,
    (hW true).eulerCharacteristic_eq_of_compact.2, (hW false).eulerCharacteristic_eq_of_compact.2]
  simp

end ComparisonTheorems.ThurstonNorm
