import Canon.Bridge.Proofs.Manifold3.LensFilling
import Canon.Lemmas.Manifold3.LensClassification.AxisTube

/-!
# The exponent of a lift of a diffeomorphism of lens spaces

A diffeomorphism of lens spaces carries a core circle to a knot.  The second lens space without
the image of the circle `z = 0` is the sphere without the axis, so the complement of the knot is
a filling of the axis in a link of two components, and it is an open solid torus; hence the
exponent of the lift is fixed up to sign and inversion.

## Main result

* `Manifold3.LensClassification.modEq_of_smooth_lift`
-/

noncomputable section

open Set Metric Topology Canon
open scoped Manifold ContDiff

namespace Manifold3.LensClassification

open ComplexSphere

attribute [local instance] ComplexSphere.fact_finrank_real

/-- Circles `w u ^ (-m) = a` are invariant under `(z, w) ↦ (b z, b ^ m w)`. -/
theorem rot_mem_levelCircle {m : ℤ} {a : ℂ} (b : Circle)
    {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hx : x ∈ levelCircle m a) :
    rot b (b ^ m) x ∈ levelCircle m a := by
  obtain ⟨u, h0, h1⟩ := hx
  refine ⟨b * u, ?_, ?_⟩
  · rw [rot_zero, h0, Circle.coe_mul]; ring
  · rw [rot_one, h1, mul_zpow, Circle.coe_mul]; ring

/-- Circles `w u ^ (-m) = a` are compact. -/
theorem isCompact_levelCircle (m : ℤ) {a : ℂ} (ha : ‖a‖ < 1) : IsCompact (levelCircle m a) := by
  have h : levelCircle m a = range fun u : Circle => ComplexSphere.mk
      ((√(1 - ‖a‖ ^ 2) : ℝ) * (u : ℂ)) (a * ((u ^ m : Circle) : ℂ)) (by
        rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le)), sub_add_cancel]) := by
    ext x
    exact ⟨fun ⟨u, h0, h1⟩ => ⟨u, ext h0.symm h1.symm⟩, fun ⟨u, hu⟩ => hu ▸ ⟨u, rfl, rfl⟩⟩
  rw [h]
  refine isCompact_range (Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _)
  fin_cases i
  · exact continuous_const.mul continuous_subtype_val
  · exact continuous_const.mul
      (continuous_subtype_val.comp (continuous_zpow (G := Circle) m))

variable {X : Type*} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {ζ : Circle} {p : ℕ} {m : ℤ}

/-- Off the image of the circle `z = 0` a cyclic quotient of the sphere is the sphere without
this circle, by the folding map. -/
theorem exists_homeomorph_sphereFold (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : ↥(f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ ≃ₜ
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0},
      ∀ x (hx : f x ∈ (f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ),
        ((e ⟨f x, hx⟩).1 : EuclideanSpace ℂ (Fin 2)) = sphereFold p m x := by
  obtain ⟨e, he⟩ := exists_homeomorph_compl_image_circle hf hζ hp hfib
  refine ⟨e.trans complCircleHomeomorph.symm, fun x hx => ?_⟩
  have hx0 : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 :=
    fun h => hx ((apply_mem_image_circle_iff hfib x).2 h)
  obtain ⟨h₁, h₂⟩ := he x hx0 hx
  ext i
  fin_cases i
  · show ((√(1 - ‖((e ⟨f x, hx⟩).1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * ((e ⟨f x, hx⟩).2 : ℂ) = _
    rw [h₁, h₂, norm_mul, Circle.norm_coe, mul_one, ← norm_coord_zero_eq_sqrt, zpow_natCast,
      Circle.coe_pow]
    rfl
  · show ((e ⟨f x, hx⟩).1 : ℂ) = _
    rw [h₁, Circle.coe_zpow]
    rfl

/-- The complement of the image of a closed set and the axis in the sphere, seen in an open set
of a space which without `A` is the sphere without the axis. -/
theorem exists_homeomorph_compl_core {A : Set X}
    (e : ↥Aᶜ ≃ₜ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0})
    {U : TopologicalSpace.Opens X} {C : Set U} (hC : ∀ u : U, u ∈ C ↔ (u : X) ∈ A)
    {S : Set SphereThree}
    (hS : ∀ x, AxisLink.toThree x ∈ S ↔ ∀ h : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0,
      (e.symm ⟨x, h⟩ : X) ∉ U) :
    ∃ E : ↥Cᶜ ≃ₜ ↥Sᶜ, ∀ u : ↥Cᶜ,
      (E u : SphereThree) = AxisLink.toThree (e ⟨u.1, fun h => u.2 ((hC _).2 h)⟩).1 := by
  have hto : ∀ u : ↥Cᶜ, AxisLink.toThree (e ⟨u.1, fun h => u.2 ((hC _).2 h)⟩).1 ∈ Sᶜ := by
    intro u h
    have h' := (hS _).1 h (e ⟨u.1, fun h => u.2 ((hC _).2 h)⟩).2
    rw [Subtype.coe_eta, e.symm_apply_apply] at h'
    exact h' u.1.2
  have hne : ∀ y : ↥Sᶜ, (AxisLink.toThree.symm y : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := fun y h => by
    refine y.2 ?_
    have := (hS (AxisLink.toThree.symm y)).2 fun h' => absurd h h'
    rwa [AxisLink.toThree.apply_symm_apply] at this
  have hfrom : ∀ y : ↥Sᶜ, (e.symm ⟨_, hne y⟩ : X) ∈ U := fun y => by
    by_contra h
    refine y.2 ?_
    have := (hS (AxisLink.toThree.symm y)).2 fun _ => h
    rwa [AxisLink.toThree.apply_symm_apply] at this
  refine ⟨
    { toFun := fun u => ⟨_, hto u⟩
      invFun := fun y =>
        ⟨⟨_, hfrom y⟩, fun h => (e.symm ⟨_, hne y⟩).2 ((hC ⟨_, hfrom y⟩).1 h)⟩
      left_inv := fun u => by
        refine Subtype.ext (Subtype.ext ?_)
        simp only [AxisLink.toThree.symm_apply_apply, Subtype.coe_eta, e.symm_apply_apply]
      right_inv := fun y => by
        refine Subtype.ext ?_
        simp only [Subtype.coe_eta, e.apply_symm_apply, AxisLink.toThree.apply_symm_apply]
      continuous_toFun := (AxisLink.toThree.continuous.comp (continuous_subtype_val.comp
        (e.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _)))).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (e.symm.continuous.comp
        ((AxisLink.toThree.symm.continuous.comp continuous_subtype_val).subtype_mk _))).subtype_mk
          _).subtype_mk _ }, fun u => rfl⟩

/-- **The exponent of the lift.** Let a homeomorphism of `L(p, m)` and `L(p, m')`, `p ≥ 3`, be
covered by a diffeomorphism of the sphere which carries the rotation of the first to the `k`-th
power of that of the second.  Then `k` or `m' k` is `± 1` modulo `p`. -/
theorem modEq_of_smooth_lift {p : ℕ} (hp : 3 ≤ p) {m : ℕ} {m' k : ℤ}
    (hm : IsCoprime (p : ℤ) m) (hm' : IsCoprime (p : ℤ) m') (hk : IsCoprime (p : ℤ) k)
    (h : LensSpace p m ≃ₜ LensSpace p m')
    (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hH : ContMDiff (𝓡 3) (𝓡 3) ∞ H) (hH' : ContMDiff (𝓡 3) (𝓡 3) ∞ H.symm)
    (hlift : ∀ x, LensSpace.mk p m' (H x) = h (LensSpace.mk p m x))
    (hrot : ∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ (m : ℤ)) x) =
      rot (Circle.exp (2 * Real.pi / p) ^ k) (Circle.exp (2 * Real.pi / p) ^ (m' * k)) (H x)) :
    k ≡ 1 [ZMOD p] ∨ k ≡ -1 [ZMOD p] ∨ m' * k ≡ 1 [ZMOD p] ∨ m' * k ≡ -1 [ZMOD p] := by
  have hp0 : 0 < p := by omega
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp0.ne'
  have hfib := LensSpace.mk_eq_mk_iff p (m : ℤ)
  have hfib' := LensSpace.mk_eq_mk_iff p m'
  have hf : IsQuotientMap (LensSpace.mk p (m : ℤ)) := isQuotientMap_quotient_mk'
  have hf' : IsQuotientMap (LensSpace.mk p m') := isQuotientMap_quotient_mk'
  have : T2Space (LensSpace p m') := t2Space_of_cyclic hf' hζ.pow_eq_one hp0 hfib'
  let y₁ := ComplexSphere.mk 1 0 (by norm_num)
  obtain ⟨a, c, ha, hx₁, hc, hcpt, hcr, hc1, hmiss, hκ, hκd, hκp⟩ :=
    exists_smooth_curve hp0 m m' k rfl H hH hH' hrot (H.symm y₁)
  obtain ⟨eS, heS⟩ := exists_homeomorph_sphereFold hf' hζ hp0 hfib'
  have hA' : ∀ x, LensSpace.mk p m' x ∈ (LensSpace.mk p m' ''
      {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ ↔ (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 :=
    fun x => not_congr (apply_mem_image_circle_iff hfib' x)
  have hHc : ∀ t, LensSpace.mk p m' (H (c t)) ∈ (LensSpace.mk p m' ''
      {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ := fun t =>
    (hA' _).2 (hmiss _ (hcr.le (mem_range_self t)))
  have hκn : ∀ t, ‖sphereFold p m' (H (c t) : EuclideanSpace ℂ (Fin 2))‖ = 1 := fun t => by
    rw [← heS _ (hHc t)]; exact mem_sphere_zero_iff_norm.1 (Subtype.coe_prop _)
  let F : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun t => ⟨_, mem_sphere_zero_iff_norm.2 (hκn t)⟩, hκ.continuous.subtype_mk _⟩
  have hFS : ∀ t, F t = (eS ⟨_, hHc t⟩).1 := fun t => Subtype.ext (heS _ (hHc t)).symm
  have hF0 : ∀ t, (F t : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := fun t => by
    rw [hFS]; exact (eS _).2
  have hκ1 : ∀ t, ((F t : EuclideanSpace ℂ (Fin 2)) 0).re ≠ 1 := by
    intro t h1
    have hy₁ : LensSpace.mk p m' y₁ ∈ (LensSpace.mk p m' ''
        {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ :=
      (hA' _).2 (show (1 : ℂ) ≠ 0 from one_ne_zero)
    have heq : eS ⟨_, hHc t⟩ = eS ⟨_, hy₁⟩ := by
      refine Subtype.ext (AxisLink.toThree.injective ?_)
      rw [(AxisLink.toThree_eq_northPole_iff _).2 (hFS t ▸ h1),
        (AxisLink.toThree_eq_northPole_iff _).2 (by rw [heS]; simp [sphereFold, y₁])]
    have h2 : LensSpace.mk p (m : ℤ) (c t) = LensSpace.mk p (m : ℤ) (H.symm y₁) := h.injective (by
      rw [← hlift, ← hlift, H.apply_symm_apply]
      exact congrArg Subtype.val (eS.injective heq))
    obtain ⟨j, h0j, h1j⟩ := (hfib _ _).1 h2
    refine hx₁ ?_
    rw [← rot_eq_iff.2 ⟨h0j, h1j⟩, mul_comm (m : ℤ) j, zpow_mul]
    exact rot_mem_levelCircle _ (hcr.le (mem_range_self t))
  have hκi : ∀ s t, (F s : EuclideanSpace ℂ (Fin 2)) = F t → ∃ j : ℤ, t = s + j := by
    intro s t hst
    have hst' : eS ⟨_, hHc s⟩ = eS ⟨_, hHc t⟩ :=
      Subtype.ext ((hFS s).symm.trans ((Subtype.ext hst).trans (hFS t)))
    have h2 : LensSpace.mk p (m : ℤ) (c s) = LensSpace.mk p (m : ℤ) (c t) := h.injective (by
      rw [← hlift, ← hlift]
      exact congrArg Subtype.val (eS.injective hst'))
    obtain ⟨j, hj, -⟩ := (hfib _ _).1 h2
    rw [hcpt, hcpt] at hj
    have hr : ((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg a) ha two_ne_zero))).ne'
    have h3 : Circle.exp (2 * Real.pi / p * t) =
        Circle.exp ((j : ℝ) * (2 * Real.pi / p) + 2 * Real.pi / p * s) := by
      rw [Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul]
      refine Circle.ext (mul_left_cancel₀ hr ?_)
      rw [Circle.coe_mul]
      exact hj.trans (mul_left_comm _ _ _)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h3
    refine ⟨j + n * p, mul_left_cancel₀ (by positivity : 2 * Real.pi / (p : ℝ) ≠ 0) ?_⟩
    rw [hn]
    push_cast
    field_simp
    ring
  obtain ⟨L, K, A, hKA, hall, hLA, hLK, hLimage⟩ :=
    AxisLink.exists_link (γ := fun t => (F t : EuclideanSpace ℂ (Fin 2))) hκn hκ hκp hκd hκi hF0 hκ1
  -- the complement of the knot
  have hKM : LensSpace.mk p m' '' (H '' levelCircle (m : ℤ) a) =
      h '' (LensSpace.mk p (m : ℤ) '' levelCircle (m : ℤ) a) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => hlift x
  have hKMc : IsCompact (LensSpace.mk p m' '' (H '' levelCircle (m : ℤ) a)) :=
    ((isCompact_levelCircle _ ha).image H.continuous).image hf'.continuous
  let U : TopologicalSpace.Opens (LensSpace p m') := ⟨_, hKMc.isClosed.isOpen_compl⟩
  have hU : ∀ {y : LensSpace p m'}, y ∉ U ↔ ∃ t, LensSpace.mk p m' (H (c t)) = y := fun {y} => by
    refine not_not.trans ?_
    rw [← hcr, ← range_comp, ← range_comp]
    rfl
  obtain ⟨cs, -, -⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp0 m' hm'
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p m') := cs
  obtain ⟨eN⟩ := nonempty_homeomorph_compl_levelCircle hf hζ hp0 hfib hm ha
  let eU : U ≃ₜ Circle × ball (0 : ℂ) 1 :=
    ((Homeomorph.setCongr (show (U : Set (LensSpace p m')) =
      h '' (LensSpace.mk p (m : ℤ) '' levelCircle (m : ℤ) a)ᶜ by
        show (LensSpace.mk p m' '' (H '' levelCircle (m : ℤ) a))ᶜ = _
        rw [hKM, h.image_compl])).trans (h.image _).symm).trans eN
  -- the tube
  obtain ⟨k', j, hkj⟩ : ∃ k' j : ℤ, m' * k' + j * p = 1 := by
    obtain ⟨s, t, hst⟩ := hm'
    exact ⟨t, s, by linear_combination hst⟩
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := ((hKMc.isClosed.preimage hf'.continuous).isCompact).exists_forall_le'
    (f := fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖)
    (continuous_coord 0).norm.continuousOn (a := (0 : ℝ)) fun x hx => norm_pos_iff.2 <| by
      obtain ⟨t, ht⟩ := hU.1 (not_not.2 hx)
      exact (hA' x).1 (ht ▸ hHc t)
  obtain ⟨δ₂, hδ₂, hδ₂F⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le'
    (f := fun t => ‖(F t : EuclideanSpace ℂ (Fin 2)) 0‖)
    ((continuous_coord 0).comp F.continuous).norm.continuousOn (a := (0 : ℝ))
    fun t _ => norm_pos_iff.2 (hF0 t)
  obtain ⟨ε, G, hε, hεδ, hε1, hG, hGim, hGcore, hGtorus⟩ :=
    exists_tube_axis hf' hζ hp0 hfib' (k := k')
      (Int.modEq_iff_dvd.2 ⟨j, by linear_combination -hkj⟩) (lt_min hδ₁ hδ₂)
  have hGU : ∀ P, G P ∈ U := fun P => by
    obtain ⟨x, hx, hxG⟩ := hGim P
    rw [← hxG]
    intro hmem
    exact absurd (hδ₁U x hmem) (not_le.2 (hx.trans_le (min_le_left _ _)))
  let τ : SolidTorus → U := fun P => ⟨G (P.1, P.2), hGU _⟩
  have hτ : IsTube τ := ⟨fun P => ⟨G P, hGU P⟩,
    IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal hG, fun _ => rfl⟩
  have hcore : ∀ u : U, u ∈ tubeCore τ ↔
      (u : LensSpace p m') ∈ LensSpace.mk p m' '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0} := by
    intro u
    rw [← hGcore]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have hS : ∀ x, AxisLink.toThree x ∈ L.sphereImage ↔
      ∀ h : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0, (eS.symm ⟨x, h⟩ : LensSpace p m') ∉ U := by
    intro x
    rw [hLimage, AxisLink.toThree.injective.mem_set_image]
    refine ⟨?_, fun hx => ?_⟩
    · rintro (h0 | ⟨t, ht⟩) hx
      · exact absurd h0 hx
      · refine hU.2 ⟨t, congrArg Subtype.val (?_ : (⟨_, hHc t⟩ : ↥(_ : Set _)) = eS.symm ⟨x, hx⟩)⟩
        rw [eq_comm, Homeomorph.symm_apply_eq]
        exact Subtype.ext ((Subtype.ext ht.symm).trans (hFS t))
    · by_cases h0 : (x : EuclideanSpace ℂ (Fin 2)) 0 = 0
      · exact Or.inl h0
      obtain ⟨t, ht⟩ := hU.1 (hx h0)
      refine Or.inr ⟨t, ?_⟩
      have h' : eS ⟨_, hHc t⟩ = ⟨x, h0⟩ := by
        rw [show (⟨_, hHc t⟩ : ↥(_ : Set _)) = eS.symm ⟨x, h0⟩ from Subtype.ext ht,
          eS.apply_symm_apply]
      exact congrArg Subtype.val ((hFS t).trans (congrArg Subtype.val h'))
  obtain ⟨E, hE⟩ := exists_homeomorph_compl_core eS hcore hS
  -- the torus about the axis
  have hFper : Function.Periodic (fun t => (F t : EuclideanSpace ℂ (Fin 2))) 1 := hκp
  have hεK : ∀ t, ε < ‖(F t : EuclideanSpace ℂ (Fin 2)) 0‖ := fun t => by
    obtain ⟨s, hs, hts⟩ := hFper.exists_mem_Ico₀ one_pos t
    rw [hts]
    exact hεδ.trans_le ((min_le_right _ _).trans (hδ₂F s (Ico_subset_Icc_self hs)))
  have hTmem : ∀ P, AxisLink.toThree (AxisLink.axisTorus ε P) ∈ (L.sphereImage)ᶜ := by
    intro P hP
    have hn := AxisLink.norm_axisTorus_zero (r := ε) ⟨hε.le, hε1.le⟩ P
    rw [hLimage, AxisLink.toThree.injective.mem_set_image] at hP
    rcases hP with h0 | ⟨t, ht⟩
    · rw [h0, norm_zero] at hn
      exact hε.ne hn
    · rw [← ht] at hn
      exact (hεK t).ne' hn
  let T : C(Torus, ↥(L.sphereImage)ᶜ) := ⟨fun P => ⟨_, hTmem P⟩,
    (AxisLink.toThree.continuous.comp (AxisLink.continuous_axisTorus.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hET : ∀ u v, E (hτ.torusInCompl (u, v)) =
      T (u ^ j * v ^ (-m'), v ^ (p : ℤ) * u ^ k') := by
    intro u v
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨η, hη⟩ : ∃ η : Circle, η ^ (p : ℤ) = Circle.exp s := ⟨Circle.exp (s / p), by
      rw [zpow_natCast, ← Circle.exp_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp0.ne')]⟩
    rw [← hη]
    obtain ⟨x, hx0, hx1, hxG⟩ := hGtorus η v
    have hxA : LensSpace.mk p m' x ∈ (LensSpace.mk p m' ''
        {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ := (hA' x).2 (by
      rw [hx0]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') (Circle.coe_ne_zero _))
    refine Subtype.ext ((hE _).trans (congrArg AxisLink.toThree ?_))
    refine (congrArg (fun z => (eS z).1) (Subtype.ext (a2 := ⟨_, hxA⟩) hxG.symm)).trans ?_
    refine Subtype.ext ((heS x hxA).trans ?_)
    obtain ⟨f0, f1⟩ := sphereFold_axisTube hkj hε η v hx0 hx1
    obtain ⟨t0, t1⟩ := AxisLink.axisTorus_of_mem (r := ε) ⟨hε.le, hε1.le⟩
      ((η ^ (p : ℤ)) ^ j * v ^ (-m'), v ^ (p : ℤ) * (η ^ (p : ℤ)) ^ k')
    ext i
    fin_cases i
    · exact f0.trans t0.symm
    · exact f1.trans t1.symm
  have hT1 : (T 1).1 ≠ SphereThree.northPole := fun h' => by
    rw [show (T 1).1 = AxisLink.toThree (AxisLink.axisTorus ε 1) from rfl,
      AxisLink.toThree_eq_northPole_iff,
      (AxisLink.axisTorus_of_mem ⟨hε.le, hε1.le⟩ _).1] at h'
    simp at h'
    linarith
  -- the winding of the knot about the axis
  let u : C(ℝ, Circle) := ⟨fun t => RevolutionTorus.direction _
      (hmiss (c t) (hcr.le (mem_range_self t))), by
    refine Continuous.subtype_mk (((continuous_coord 0).comp (H.continuous.comp hc)).div
      (Complex.continuous_ofReal.comp ((continuous_coord 0).comp (H.continuous.comp hc)).norm)
      fun t => ?_) _
    simpa using hmiss (c t) (hcr.le (mem_range_self t))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (u 0)
  obtain ⟨β, ⟨-, hβ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts u 0 e₀ he₀
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ, β 1 = β 0 + k * (2 * Real.pi / p) + n₀ * (2 * Real.pi) := by
    have hu1 : u 1 = Circle.exp (2 * Real.pi / p) ^ k * u 0 := by
      have h1 : (H (c 1) : EuclideanSpace ℂ (Fin 2)) 0 =
          ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) *
            (H (c 0) : EuclideanSpace ℂ (Fin 2)) 0 := by
        rw [show c 1 = c (0 + 1) by rw [zero_add], hc1 0, hrot, rot_zero]
      ext
      show ((RevolutionTorus.direction _ (hmiss (c 1) (hcr.le (mem_range_self 1))) : Circle) : ℂ) =
        _ * ((RevolutionTorus.direction _ (hmiss (c 0) (hcr.le (mem_range_self 0))) : Circle) : ℂ)
      rw [RevolutionTorus.coe_direction, RevolutionTorus.coe_direction, h1, norm_mul,
        Circle.norm_coe, one_mul, mul_div_assoc]
    refine Circle.exp_eq_exp.1 ?_
    rw [Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul,
      show Circle.exp (β 1) = u 1 from congrFun hβ 1, hu1,
      show Circle.exp (β 0) = u 0 from congrFun hβ 0, mul_comm]
  let α : C(ℝ, ℝ) := ⟨fun t => p * β t / (2 * Real.pi), by fun_prop⟩
  have hα : ∀ t, Circle.exp (2 * Real.pi * α t) = RevolutionTorus.direction _ (hF0 t) := fun t => by
    show Circle.exp (2 * Real.pi * (p * β t / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), ← nsmul_eq_mul, Circle.exp_nsmul,
      show Circle.exp (β t) = u t from congrFun hβ t]
    ext
    have h0 := hmiss (c t) (hcr.le (mem_range_self t))
    show (((RevolutionTorus.direction _ h0) ^ p : Circle) : ℂ) =
      ((RevolutionTorus.direction _ (hF0 t) : Circle) : ℂ)
    rw [Circle.coe_pow, RevolutionTorus.coe_direction, RevolutionTorus.coe_direction]
    simp only [F, ContinuousMap.coe_mk, sphereFold, PiLp.toLp_apply, Matrix.cons_val_zero]
    have hne : (‖(H (c t) : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) ≠ 0 := by simpa using h0
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 h0), one_pow, mul_one, mul_div_cancel_left₀ _ hne]
  obtain ⟨d, hd, hℓ, hμK, hlK, hμA, hlA⟩ := AxisLink.angleHom_axisTorus hKA hLA (F := F) hLK hF0
    hα hε hε1 hεK (T := T) fun P => rfl
  have hℓ' : L.linkingNumber hKA = d * (k + p * n₀) := by
    have : (L.linkingNumber hKA : ℝ) = ((d * (k + p * n₀) : ℤ) : ℝ) := by
      rw [hℓ]
      simp only [α, ContinuousMap.coe_mk, hn₀]
      have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
      push_cast
      field_simp
      ring
    exact_mod_cast this
  have hd2 : d * d = 1 := by rcases Int.isUnit_iff.1 hd with rfl | rfl <;> rfl
  have hpℓ : IsCoprime (p : ℤ) (L.linkingNumber hKA) := by
    rw [hℓ']
    exact IsCoprime.mul_right ⟨0, d, by linear_combination hd2⟩ (hk.add_mul_left_right n₀)
  obtain ⟨b, hb, key⟩ := Link.modEq_of_solidTorus_filling hτ T (E := E) eU hKA hall hLA hp hkj
    hET hT1 hd hμK hlK hμA hlA hpℓ
  refine modEq_of_natAbs hb ?_ key
  rw [hℓ']
  rcases Int.isUnit_iff.1 hd with rfl | rfl
  · exact Or.inl (Int.modEq_iff_dvd.2 ⟨-n₀, by ring⟩)
  · exact Or.inr (Int.modEq_iff_dvd.2 ⟨n₀, by ring⟩)

end Manifold3.LensClassification

end
