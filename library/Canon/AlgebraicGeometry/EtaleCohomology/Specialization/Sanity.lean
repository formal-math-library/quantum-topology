import Canon.AlgebraicGeometry.EtaleCohomology.Specialization
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

universe u

open CategoryTheory Limits

noncomputable section

namespace HenselianLocalRing

/-- For a local ring `B` integral over a local ring `R`, `√(𝔪_R B) = 𝔪_B`: every prime of
`B` over `𝔪_R` is maximal, and `𝔪_B` lies over `𝔪_R`. -/
theorem radical_map_maximalIdeal_eq (R B : Type*) [CommRing R] [IsLocalRing R] [CommRing B]
    [IsLocalRing B] [Algebra R B] [Algebra.IsIntegral R B] :
    ((IsLocalRing.maximalIdeal R).map (algebraMap R B)).radical = IsLocalRing.maximalIdeal B := by
  have hc : (IsLocalRing.maximalIdeal B).comap (algebraMap R B) = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  refine le_antisymm ?_ ?_
  · rw [(IsLocalRing.maximalIdeal.isMaximal B).isPrime.radical_le_iff, Ideal.map_le_iff_le_comap,
      hc]
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hPp⟩ => ?_
    have hle : IsLocalRing.maximalIdeal R ≤ P.comap (algebraMap R B) :=
      Ideal.map_le_iff_le_comap.1 hP
    have hmax : (P.comap (algebraMap R B)).IsMaximal := by
      rw [← (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (Ideal.comap_ne_top _ hPp.ne_top) hle]
      infer_instance
    exact (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hmax)).ge

/-- The trivially valued field `ℝ` has trivial inertia in `ℂ / ℝ`: complex conjugation moves
the residue field `ℂ`. Catches the decomposition group (stabiliser of `√(𝔪_R B)`, here all of
`Gal(ℂ/ℝ)`) in place of the inertia group.
Catalogue: nt-def-inertia-group-4. -/
theorem extensionInertiaGroup_real_complex : extensionInertiaGroup ℝ ℝ ℂ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => AlgEquiv.ext fun z => ?_
  have hm :
      ((IsLocalRing.maximalIdeal ℝ).map
        (algebraMap ℝ (integralClosure ℝ ℂ))).radical = ⊥ := by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot, Ideal.radical_bot_of_isReduced]
  have h : σ • (⟨z, Algebra.IsIntegral.isIntegral z⟩ : integralClosure ℝ ℂ) -
      ⟨z, _⟩ ∈ (⊥ : Ideal (integralClosure ℝ ℂ)) :=
    hm ▸ hσ ⟨z, Algebra.IsIntegral.isIntegral z⟩
  simpa [AlgEquiv.smul_def] using congrArg Subtype.val (sub_eq_zero.1 (Ideal.mem_bot.1 h))

/-- When the integral closure `B` of `R` in `L` is local (`R` Henselian, `L/K` algebraic), the
inertia group is Mathlib's `Ideal.inertia` of the maximal ideal of `B`. Catches the
decomposition group, and a constant subgroup (`⊥` or `⊤`) that ignores `R`.
Catalogue: nt-def-inertia-group-4. -/
theorem extensionInertiaGroup_eq_inertia_maximalIdeal (R K L : Type*) [CommRing R]
    [HenselianLocalRing R] [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsLocalRing (integralClosure R L)] :
    extensionInertiaGroup R K L =
      Ideal.inertia Gal(L/K) (IsLocalRing.maximalIdeal (integralClosure R L)) := by
  rw [extensionInertiaGroup, radical_map_maximalIdeal_eq]

/-- For the trivially valued `ℝ`, `K^un` is the fixed field in `ℂ` of the trivial group. Catches
`K^un` taken as the fixed field of all of `Gal(L/K)` (that is, `K`).
Catalogue: nt-not-standard-local-field-notation-for-1-r-k-k-k-s-k-un-i-g-g-i-j. -/
theorem maxUnramifiedExtension_real_complex :
    maxUnramifiedExtension ℝ ℝ ℂ = IntermediateField.fixedField ⊥ := by
  rw [maxUnramifiedExtension, extensionInertiaGroup_real_complex]

/-- `i ∈ K^un` for the trivially valued `ℝ` inside `ℂ`: every extension of a trivially valued
field is unramified, so `K^un = ℂ`, not `K = ℝ`. Catches `K^un = K` (fixed field of the whole
Galois group, or of the decomposition group).
Catalogue: nt-not-standard-local-field-notation-for-1-r-k-k-k-s-k-un-i-g-g-i-j. -/
theorem I_mem_maxUnramifiedExtension : Complex.I ∈ maxUnramifiedExtension ℝ ℝ ℂ := by
  rw [maxUnramifiedExtension, extensionInertiaGroup_real_complex, IntermediateField.fixedField_bot]
  trivial

end HenselianLocalRing

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) {K Kbar : Type u}
  [Field K] [Field Kbar] [Algebra A K] [Algebra K Kbar] [Algebra A Kbar] [IsScalarTower A K Kbar]

/-- Unfolding: the action of `σ` is Mathlib's `pullback.map` of `𝟙 X` and `Spec σ`. -/
theorem geometricGenericFiberAction_eq_pullbackMap (σ : Gal(Kbar/K)) :
    f.geometricGenericFiberAction σ =
      pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingHom)) (𝟙 _)
        (by simp only [Category.id_comp, Category.comp_id])
        (by
          rw [Category.comp_id, ← Spec.map_comp]
          congr 1
          ext x
          simp only [ConcreteCategory.hom_ofHom, IsScalarTower.algebraMap_apply A K Kbar,
            RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, CommRingCat.hom_comp,
            RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgEquiv.commutes]) :=
  rfl

/-- Unfolding: specialized classes are fixed by inertia (the field `ρ_sp`, on the range). -/
theorem SpecializationData.mem_range_sp_fixed [HenselianLocalRing A] {ℓ : ℕ} [Fact ℓ.Prime]
    {i : ℕ} (D : f.SpecializationData K Kbar ℓ i) {y} (hy : y ∈ LinearMap.range D.sp) (σ) :
    D.ρ σ y = y := by
  obtain ⟨x, rfl⟩ := hy
  exact D.ρ_sp σ x

section VanishingPlumbing

variable [HenselianLocalRing A] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
  (T : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).TateTwist ℓ (n / 2 : ℕ))
  (ρ : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
    (T.rationalCohomology n))

/-- Unfolding: the space of vanishing cycles is Mathlib's `Coinvariants.ker`. -/
theorem inertiaVanishingCycleSpace_eq_ker :
    f.inertiaVanishingCycleSpace T ρ = Representation.Coinvariants.ker ρ :=
  rfl

/-- Unfolding: the trivialisation takes the value `1` at `δ = e⁻¹(1)`. -/
theorem inertiaVanishingCycle_apply
    (e : f.inertiaVanishingCycleSpace T ρ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (h : f.inertiaVanishingCycle T ρ e ∈ f.inertiaVanishingCycleSpace T ρ) :
    e ⟨f.inertiaVanishingCycle T ρ e, h⟩ = 1 := by
  simp only [inertiaVanishingCycle, Subtype.coe_eta, LinearEquiv.apply_symm_apply]

end VanishingPlumbing

/-- The identity of `Gal(K̄/K)` acts on `X_η̄` as the identity.
Catches an action twisted by a fixed non-identity automorphism.
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem geometricGenericFiberAction_one :
    f.geometricGenericFiberAction (1 : Gal(Kbar/K)) = 𝟙 _ := by
  have h : CommRingCat.ofHom (1 : Gal(Kbar/K)).toRingHom = 𝟙 _ := by ext; rfl
  simp only [geometricGenericFiberAction, h, Spec.map_id, pullback.map_id]

/-- `1 × Spec(στ) = (1 × Spec σ) ≫ (1 × Spec τ)`: `Spec` reverses composition. Catches
`1 × Spec σ⁻¹`, which reverses this order (the two differ for non-commuting `σ, τ`).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem geometricGenericFiberAction_mul (σ τ : Gal(Kbar/K)) :
    f.geometricGenericFiberAction (σ * τ) =
      f.geometricGenericFiberAction σ ≫ f.geometricGenericFiberAction τ := by
  have h : Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) := by
    rw [← Spec.map_comp]
    congr 1
  simp only [geometricGenericFiberAction, pullback.map_comp, Category.comp_id, h]

/-- The action is over `X`: it commutes with the projection `X_η̄ → X`. Catches an action that
moves the `X` factor.
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem geometricGenericFiberAction_fst (σ : Gal(Kbar/K)) :
    f.geometricGenericFiberAction σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  unfold geometricGenericFiberAction pullback.map
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- On the `Spec K̄` factor the action is `Spec σ`. Catches the identity (trivial action).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem geometricGenericFiberAction_snd (σ : Gal(Kbar/K)) :
    f.geometricGenericFiberAction σ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  unfold geometricGenericFiberAction pullback.map
  exact pullback.lift_snd _ _ _

/-- For `X = S = Spec ℝ`, `X_η̄ = Spec ℂ` and complex conjugation acts on it
non-trivially. Catches the trivial action `σ ↦ 𝟙` (and any action forgetting `σ`).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem geometricGenericFiberAction_conjAe_ne_id :
    geometricGenericFiberAction (𝟙 (Spec (.of ℝ))) (K := ℝ) (Kbar := ℂ) Complex.conjAe ≠
      𝟙 _ := by
  intro h
  have h1 := geometricGenericFiberAction_snd (𝟙 (Spec (.of ℝ))) (K := ℝ) (Kbar := ℂ)
    Complex.conjAe
  rw [h, Category.id_comp] at h1
  have h2 :
      Spec.map (CommRingCat.ofHom (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ).toRingHom) = 𝟙 _ := by
    rw [← cancel_epi (pullback.snd (𝟙 (Spec (.of ℝ)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))), ← h1, Category.comp_id]
  rw [← Spec.map_id, Spec.map_inj] at h2
  have h3 := congrArg (fun g => g.hom Complex.I) h2
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
    ConcreteCategory.hom_ofHom, RingHom.coe_coe, Complex.conjAe_coe, Complex.conj_I,
    CommRingCat.hom_id, RingHom.id_apply, Complex.ext_iff, Complex.neg_re, Complex.I_re, neg_zero,
    Complex.neg_im, Complex.I_im, true_and] at h3
  norm_num at h3

/-- Agreement with Mathlib's `pullback.map` at `X = S = Spec ℝ`, `K̄ = ℂ`: complex
conjugation acts on `Spec ℂ` as `pullback.map` of `𝟙` and `Spec conj`, a morphism that is not
the identity (`geometricGenericFiberAction_conjAe_ne_id`). Catches the trivial action. -/
theorem geometricGenericFiberAction_conjAe_eq_pullbackMap :
    geometricGenericFiberAction (𝟙 (Spec (.of ℝ))) (K := ℝ) (Kbar := ℂ) Complex.conjAe =
      pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom Complex.conjAe.toRingHom)) (𝟙 _)
        (by simp only [Category.comp_id])
        (by
          rw [Category.comp_id, ← Spec.map_comp]
          congr 1
          ext x
          simp only [ConcreteCategory.hom_ofHom, Complex.coe_algebraMap,
            RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, CommRingCat.hom_comp,
            RingHom.coe_comp, RingHom.coe_coe, Complex.conjAe_coe, Function.comp_apply,
            Complex.conj_ofReal]) :=
  geometricGenericFiberAction_eq_pullbackMap _ _

/-- Every `ℚ_ℓ`-linear map `Hⁱ(X_s, ℚ_ℓ) → Hⁱ(X_η̄, ℚ_ℓ)` is the `sp` of some
specialization data (with trivial inertia action). Catches a bijectivity law on `sp`, which
fails in degrees `n, n + 1` (Weil I, 4.3).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem exists_specializationData_sp [HenselianLocalRing A] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)
    (sp : ((pullback f (Spec.map (CommRingCat.ofHom
      (IsLocalRing.residue A)))).constantEllAdicSystem ℓ).rationalCohomology i →ₗ[ℚ_[ℓ]]
    ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).constantEllAdicSystem
      ℓ).rationalCohomology i) :
    ∃ D : f.SpecializationData K Kbar ℓ i, D.sp = sp :=
  ⟨⟨sp, 1, fun _ _ => rfl⟩, rfl⟩

/-- When `sp` is onto, inertia acts trivially on `Hⁱ(X_η̄, ℚ_ℓ)`: Weil I (4.3), for
`i ≠ n, n + 1` `sp` is an isomorphism and `I` acts trivially. Catches a carrier without the
law `ρ_sp` (then any `ρ` goes with `sp = id`).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem SpecializationData.ρ_eq_one_of_surjective [HenselianLocalRing A] {ℓ : ℕ}
    [Fact ℓ.Prime] {i : ℕ} (D : f.SpecializationData K Kbar ℓ i)
    (h : Function.Surjective D.sp) : D.ρ = 1 := by
  refine MonoidHom.ext fun σ => LinearMap.ext fun y => ?_
  rw [MonoidHom.one_apply, Module.End.one_apply]
  exact SpecializationData.mem_range_sp_fixed f D (LinearMap.range_eq_top.2 h ▸ trivial) σ

/-- Specialization data exist for `𝟙 : Spec ℚ → Spec ℚ`, `K̄ = ℚ̄`, `ℓ = 2`, `i = 0`:
`sp = 0` and trivial `ρ` (a degenerate inhabitant). Catches an unsatisfiable law.
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
theorem nonempty_specializationData_rat :
    Nonempty (SpecializationData (𝟙 (Spec (.of ℚ))) ℚ (AlgebraicClosure ℚ) 2 0) :=
  ⟨⟨0, 1, fun _ _ => rfl⟩⟩

/-- Specialization data over the trivially valued trait `S = Spec ℂ` (`s = η`): `X = S`,
`K = ℂ`, `K̄ = ℂ` as the residue field, so `X_s = X_η̄` and `sp` is the identity (the true
specialization map of the constant family over a point), with `ρ` the trivial action of the
trivial inertia group. A degenerate inhabitant: the trait is a point, not a Henselian DVR.
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
def specializationDataPoint :
    SpecializationData (𝟙 (Spec (.of ℂ))) ℂ (IsLocalRing.ResidueField ℂ) 2 0 where
  sp := LinearMap.id
  ρ := 1
  ρ_sp _ _ := rfl

variable [HenselianLocalRing A] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
  (T : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).TateTwist ℓ (n / 2 : ℕ))
  (ρ : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
    (T.rationalCohomology n))

/-- Without monodromy there are no vanishing cycles: for the trivial inertia action `E = 0`.
Catches `E` spanned by the images `σx` (the whole space) instead of the variations `σx - x`.
Catalogue: nt-def-vanishing-cycle-2. -/
theorem inertiaVanishingCycleSpace_one :
    f.inertiaVanishingCycleSpace T
      (1 : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
        (T.rationalCohomology n)) = ⊥ := by
  unfold inertiaVanishingCycleSpace Representation.Coinvariants.ker
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨⟨g, x⟩, rfl⟩
  simp only [Int.natCast_ediv, Nat.cast_ofNat, MonoidHom.one_apply, Module.End.one_apply,
    sub_self]

/-- Agreement with Mathlib's `Coinvariants.ker` at the trivial action: both are the span of
the `σx - x`, here `0`; the span of the images `σx` would be the whole space. Catches `E`
spanned by the images. -/
theorem inertiaVanishingCycleSpace_one_eq_ker :
    f.inertiaVanishingCycleSpace T
        (1 : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
          (T.rationalCohomology n)) =
      Representation.Coinvariants.ker
        (1 : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
          (T.rationalCohomology n)) :=
  inertiaVanishingCycleSpace_eq_ker f T 1

/-- Every variation `σx - x` lies in the space of vanishing cycles. Catches `E = 0` or the
invariants in place of the span of the variations.
Catalogue: nt-def-vanishing-cycle-2. -/
theorem sub_mem_inertiaVanishingCycleSpace (σ) (x : T.rationalCohomology n) :
    ρ σ x - x ∈ f.inertiaVanishingCycleSpace T ρ :=
  Representation.Coinvariants.sub_mem_ker (ρ := ρ) σ x

/-- The vanishing cycle `δ` spans the space of vanishing cycles. Catches `δ = 0`.
Catalogue: nt-def-vanishing-cycle-2. -/
theorem span_inertiaVanishingCycle
    (e : f.inertiaVanishingCycleSpace T ρ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Submodule.span ℚ_[ℓ] {f.inertiaVanishingCycle T ρ e} =
      f.inertiaVanishingCycleSpace T ρ := by
  refine le_antisymm ((Submodule.span_le).2 (Set.singleton_subset_iff.2 (e.symm 1).2))
    fun y hy => ?_
  have h : (⟨y, hy⟩ : f.inertiaVanishingCycleSpace T ρ) = e ⟨y, hy⟩ • e.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [Submodule.mem_span_singleton]
  exact ⟨e ⟨y, hy⟩, by rw [inertiaVanishingCycle, ← Submodule.coe_smul, ← h]⟩

/-- The generator `δ = e⁻¹(1)` of `E(ρ)` is never `0` (it exists only when `E(ρ)` is a
line). Catches
`δ = 0` as the value of the generator.
Catalogue: nt-def-vanishing-cycle-2. -/
theorem inertiaVanishingCycle_ne_zero
    (e : f.inertiaVanishingCycleSpace T ρ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    f.inertiaVanishingCycle T ρ e ≠ 0 := by
  intro h0
  have hmem : f.inertiaVanishingCycle T ρ e ∈ f.inertiaVanishingCycleSpace T ρ :=
    h0 ▸ Submodule.zero_mem _
  have h1 := inertiaVanishingCycle_apply f T ρ e hmem
  have h2 : (⟨f.inertiaVanishingCycle T ρ e, hmem⟩ : f.inertiaVanishingCycleSpace T ρ) = 0 :=
    Subtype.ext h0
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-- The Picard–Lefschetz shape: every variation `σx - x` is a multiple of `δ`. Catches
`δ = 0` whenever the monodromy is non-trivial.
Catalogue: nt-def-vanishing-cycle-2. -/
theorem exists_sub_eq_smul_inertiaVanishingCycle
    (e : f.inertiaVanishingCycleSpace T ρ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (σ)
    (x : T.rationalCohomology n) :
    ∃ c : ℚ_[ℓ], ρ σ x - x = c • f.inertiaVanishingCycle T ρ e := by
  have hx := sub_mem_inertiaVanishingCycleSpace f T ρ σ x
  rw [← span_inertiaVanishingCycle f T ρ e, Submodule.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, hc.symm⟩

end AlgebraicGeometry.Scheme.Hom

