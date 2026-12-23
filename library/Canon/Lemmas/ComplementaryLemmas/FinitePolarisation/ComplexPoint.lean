import Canon.Lemmas.ComplementaryLemmas.FinitePolarisation.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A sheaf that is stable over the rational point, but not over the geometric points

On the spectrum of the complex numbers, as a scheme over the real numbers, the structure sheaf is a
relatively semistable family. It is stable over the real point, but not over the complex one, where
the scheme has two points.
-/

open CategoryTheory Limits AlgebraicGeometry Scheme Modules TensorProduct

noncomputable section

namespace ComplementaryLemmas.FinitePolarisation

/-- The complex numbers over the real numbers. -/
abbrev complexToReal : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

instance : IsFinite complexToReal :=
  (IsFinite.SpecMap_iff _).2
    (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite ℝ ℂ)) : (algebraMap ℝ ℂ).Finite)

/-- **Over a geometric point the structure sheaf is not stable.** -/
theorem not_isSlopeStable_fibre {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Spec (.of ℝ)) {E : (pullback complexToReal s).Modules}
    (φ : E ≅ SheafOfModules.unit (pullback complexToReal s).ringCatSheaf) :
    ¬ ((polarisation complexToReal).fibre K s).IsSlopeStable E := by
  obtain ⟨σ, rfl⟩ := Spec.map_surjective s
  let _ : Algebra ℝ K := σ.hom.toAlgebra
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  let p := pullback.fst complexToReal (Spec.map σ)
  let q := pullback.snd complexToReal (Spec.map σ)
  have key (ε : K) (hε : ε * ε = -1) : ∃ r : Γ(pullback complexToReal (Spec.map σ), ⊤) →+*
      Γ(Spec (.of K), ⊤), r (constants p Complex.I) = constants (𝟙 _) ε ∧
        r (constants q j) = constants (𝟙 _) j := by
    let ι : ℂ →ₐ[ℝ] K := Complex.lift ⟨ε, hε⟩
    have hι : ι.toRingHom.comp (algebraMap ℝ ℂ) = σ.hom := ι.comp_algebraMap
    let δ : Spec (.of K) ⟶ pullback complexToReal (Spec.map σ) :=
      pullback.lift (Spec.map (CommRingCat.ofHom ι.toRingHom)) (𝟙 _) (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hι, Category.id_comp]
        rfl)
    refine ⟨δ.appTop.hom, (appTop_constants δ p _).trans ?_, (appTop_constants δ q j).trans ?_⟩
    · rw [show δ ≫ p = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom ι.toRingHom) from
        (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm, constants_comp_map]
      exact congrArg _ (Complex.liftAux_apply_I ε hε)
    · rw [show δ ≫ q = 𝟙 _ from pullback.lift_snd _ _ _]
  have hj' : j * j = -1 := (pow_two j).symm.trans hj
  have h2 : (2 : K) ≠ 0 := by
    have h := (map_ne_zero (algebraMap ℝ K)).2 (two_ne_zero (α := ℝ))
    rwa [map_ofNat] at h
  have hj₀ : j ≠ 0 := fun h => by simp [h] at hj'
  have hinj := (constants (𝟙 (Spec (.of K)))).injective
  refine not_isSlopeStable_of_mul_eq_zero q φ (Modules.pullbackUnitIso p)
    (a := constants p Complex.I - constants q j) (b := constants p Complex.I + constants q j)
    (fun h => ?_) (fun h => ?_) ?_
  · obtain ⟨r, hr, hr'⟩ := key (-j) (by rw [neg_mul_neg, hj'])
    have := congrArg r h
    rw [map_sub, hr, hr', map_zero, ← map_sub, ← map_zero (constants (𝟙 (Spec (.of K))))] at this
    exact mul_ne_zero h2 hj₀ (by linear_combination -hinj this)
  · obtain ⟨r, hr, hr'⟩ := key j hj'
    have := congrArg r h
    rw [map_add, hr, hr', map_zero, ← map_add, ← map_zero (constants (𝟙 (Spec (.of K))))] at this
    exact mul_ne_zero h2 hj₀ (by linear_combination hinj this)
  · have h₁ : constants p Complex.I * constants p Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have h₂ : constants q j * constants q j = -1 := by rw [← map_mul, hj', map_neg, map_one]
    linear_combination h₁ - h₂

/-- The vector spaces of functions on the fibres are two-dimensional. -/
theorem finrank_sections_fibre {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec (.of ℝ))
    {E : (pullback complexToReal s).Modules}
    (φ : E ≅ SheafOfModules.unit (pullback complexToReal s).ringCatSheaf) :
    Module.finrank K (Sections (pullback.snd complexToReal s) E) = 2 := by
  obtain ⟨σ, rfl⟩ := Spec.map_surjective s
  let _ : Algebra ℝ K := σ.hom.toAlgebra
  let e : pullback complexToReal (Spec.map σ) ≅ Spec (.of (TensorProduct ℝ ℂ K)) :=
    pullbackSpecIso ℝ ℂ K
  have : IsIso e.hom.appTop := inferInstanceAs (IsIso (e.hom.app ⊤))
  let r : TensorProduct ℝ ℂ K ≃+* Γ(pullback complexToReal (Spec.map σ), ⊤) :=
    ((Scheme.ΓSpecIso (.of (TensorProduct ℝ ℂ K))).symm ≪≫
      asIso e.hom.appTop).commRingCatIsoToRingEquiv
  have hr (c : K) : r (1 ⊗ₜ c) = constants (pullback.snd complexToReal (Spec.map σ)) c := by
    have h := congrArg (fun ψ => e.hom.appTop (ψ c)) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := K)).toRingHom))
    refine h.trans ((appTop_constants e.hom _ c).trans ?_)
    exact congrArg (fun q => constants q c) (pullbackSpecIso_hom_snd ℝ ℂ K)
  let l : Sections (pullback.snd complexToReal (Spec.map σ)) E ≃ₗ[K] TensorProduct ℝ K ℂ :=
    { ((functions φ).toAddEquiv.trans r.symm.toAddEquiv).trans
        (Algebra.TensorProduct.comm ℝ ℂ K).toAddEquiv with
      map_smul' := fun c x => by
        have h₁ : functions φ (c • x) = r (1 ⊗ₜ c) * functions φ x :=
          ((functions φ).map_smul _ _).trans (congrArg (· * functions φ x) (hr c).symm)
        change Algebra.TensorProduct.comm ℝ ℂ K (r.symm (functions φ (c • x))) =
          c • Algebra.TensorProduct.comm ℝ ℂ K (r.symm (functions φ x))
        rw [h₁, map_mul, map_mul, r.symm_apply_apply, Algebra.smul_def]
        rfl }
  rw [l.finrank_eq, Module.finrank_baseChange, Complex.finrank_real_complex]

variable {E : (pullback complexToReal (𝟙 (Spec (.of ℝ)))).Modules}
  (φ : E ≅ SheafOfModules.unit (pullback complexToReal (𝟙 (Spec (.of ℝ)))).ringCatSheaf)

/-- The fibres of the structure sheaf are structure sheaves. -/
def fibreIso {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of ℝ)) :
    (Modules.pullback (baseChangeMap complexToReal t rfl)).obj E ≅
      SheafOfModules.unit (pullback complexToReal (t ≫ 𝟙 _)).ringCatSheaf :=
  (Modules.pullback _).mapIso φ ≪≫ Modules.pullbackUnitIso _

include φ

/-- The structure sheaf is a relatively semistable family with Hilbert polynomial `2`. -/
theorem isRelativelySemistable : (polarisation complexToReal).IsRelativelySemistable
    (fun H => H.IsSlopeSemistable) (𝟙 _) (Polynomial.C 2) E := by
  refine ⟨⟨isFinitePresentation_of_coherent (coherent_of_iso φ), isStalkwiseFlatOver _ _,
    fun K _ t => ?_⟩, fun K _ _ t => ?_⟩
  · have h := finrank_sections_fibre _ (fibreIso φ t)
    change Polynomial.C _ = _
    rw [h, Nat.cast_ofNat]
  · have := isFinitePresentation_of_coherent (coherent_of_iso (fibreIso φ t))
    exact isSlopeSemistable _ (Modules.pullbackUnitIso _) _

/-- **The structure sheaf is stable over the rational point.** -/
theorem isSlopeStable_real : ((polarisation complexToReal).fibre ℝ (𝟙 _ ≫ 𝟙 _)).IsSlopeStable
    ((Modules.pullback (baseChangeMap complexToReal (𝟙 _) rfl)).obj E) :=
  isSlopeStable_fibre _ _ ((Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField ℂ)) (fibreIso φ _)

/-- **The structure sheaf is not a relatively stable family.** -/
theorem not_isRelativelySemistable (P : Polynomial ℚ) : ¬ (polarisation
    complexToReal).IsRelativelySemistable (fun H => H.IsSlopeStable) (𝟙 _) P E := fun h =>
  not_isSlopeStable_fibre _ (fibreIso φ _) (h.2 ℂ complexToReal)

end ComplementaryLemmas.FinitePolarisation
