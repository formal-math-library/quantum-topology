import Canon.ClassicalLanglands.AffineDeRham
import Canon.Lemmas.ClassicalLanglands.Acyclic.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Exponential.Contraction

/-!
# De Rham cohomology on affine space by global forms

The sheaf of `k`-modules attached to a module on a spectrum splits over basic opens, so the de
Rham complex of a D-module on affine space computes its hypercohomology by global forms. When one
constant vector field acts bijectively, Cartan's formula makes the global forms exact, so the de
Rham cohomology vanishes in all degrees.

## Main results

* `FirstOrder.splitsOnBasicOpens_moduleSheaf`
* `AffineDModule.isZero_deRhamCohomology_of_exact`
* `AffineDModule.isZero_deRhamCohomology_of_nabla_bijective`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite PrimeSpectrum AlgebraicGeometry
  AlgebraicGeometry.StructureSheaf

universe u

namespace FirstOrder

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

/-- The sheaf attached to a module on a spectrum splits over basic opens. -/
theorem splitsOnBasicOpens_moduleSheaf (A : ModuleCat.{u} R) :
    TopCat.Sheaf.SplitsOnBasicOpens (R := R) (moduleSheaf k A) :=
  TopCat.Sheaf.splitsOnBasicOpens_of_isLocalizedModule (R := R) _ A
    (structurePresheafInModuleCat R A) (fun _ => AddEquiv.refl _) (fun _ _ => rfl)
    (fun f => toOpenₗ R A (basicOpen f)) (fun f => by
      show IsLocalizedModule.Away f (toOpenₗ R A (basicOpen f))
      infer_instance) (fun _ _ => rfl)

/-- Global sections of the sheaf attached to a module are the module. -/
theorem bijective_toOpen_top (A : ModuleCat.{u} R) :
    Function.Bijective (toOpenₗ R A (⊤ : Opens (PrimeSpectrum R))) := by
  have h : IsLocalizedModule (Submonoid.powers (1 : R))
      (toOpenₗ R A (basicOpen (1 : R))) := inferInstance
  rw [basicOpen_one] at h
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · obtain ⟨⟨c, hc⟩, e⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (1 : R)) _).1 hab
    rw [Submonoid.powers_one, Submonoid.mem_bot] at hc
    simpa [Submonoid.smul_def, hc] using e
  · obtain ⟨⟨a, c, hc⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers (1 : R))
      (toOpenₗ R A (⊤ : Opens (PrimeSpectrum R))) y
    rw [Submonoid.powers_one, Submonoid.mem_bot] at hc
    exact ⟨a, by simpa [Submonoid.smul_def, hc] using e.symm⟩

end FirstOrder

namespace AffineDModule

open ClassicalLanglands

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ]
  (M : ModuleCat.{u} (WeylAlgebra k σ))

variable (k σ) in
/-- The space `Spec k[X_i]`. -/
abbrev spectrum : TopCat.{u} := AlgebraicGeometry.PrimeSpectrum.Top (MvPolynomial σ k)

/-- The terms in negative degrees vanish. -/
theorem isZero_deRhamSheafComplex_X {n : ℤ} (hn : n < 0) :
    IsZero ((deRhamSheafComplex M).X n) :=
  HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat n
    fun i (hi : (i : ℤ) = n) => by omega

/-- The extended differential on sections given by forms. -/
theorem sheafMap_deRhamDifferential_toOpen (p : ℕ) (U : Opens (spectrum k σ)) (ω : forms M p) :
    ((FirstOrder.sheafMap (deRhamDifferential M p) (isFirstOrder_deRhamDifferential M p)).hom.app
        (op U)).hom (toOpenₗ (MvPolynomial σ k) (forms M p) U ω) =
      toOpenₗ (MvPolynomial σ k) (forms M (p + 1)) U (deRhamDifferential M p ω) := by
  refine Subtype.ext (funext fun x => ?_)
  show FirstOrder.localizeAt _ _ x.1 (LocalizedModule.mk ω 1) = LocalizedModule.mk _ 1
  refine (FirstOrder.localize_mk ..).trans ?_
  rw [mul_one]
  exact congrArg (LocalizedModule.mk · 1) (by simp [FirstOrder.numerator, FirstOrder.commutator])

/-- The terms of the de Rham complex of sheaves split over basic opens. -/
theorem splitsOnBasicOpens_deRhamSheafComplex (i : ℤ) :
    TopCat.Sheaf.SplitsOnBasicOpens (R := MvPolynomial σ k) ((deRhamSheafComplex M).X i) := by
  rcases Int.lt_or_le i 0 with hi | hi
  · exact TopCat.Sheaf.splitsOnBasicOpens_of_isZero (isZero_deRhamSheafComplex_X M hi)
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have e : (deRhamSheafComplex M).X (p : ℤ) ≅ FirstOrder.moduleSheaf k (forms M p) :=
      HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl
    exact (FirstOrder.splitsOnBasicOpens_moduleSheaf k (forms M p)).of_retract e.hom e.inv
      e.hom_inv_id

/-- The identification of the `p`-th term with the sheaf of `p`-forms. -/
abbrev deRhamSheafComplexXIso (p : ℕ) :
    (deRhamSheafComplex M).X (p : ℤ) ≅ FirstOrder.moduleSheaf k (forms M p) :=
  HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl

/-- The differential of the de Rham complex of sheaves in those identifications. -/
theorem deRhamSheafComplex_d_eq (p : ℕ) :
    (deRhamSheafComplex M).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (deRhamSheafComplexXIso M p).hom ≫ FirstOrder.sheafMap (deRhamDifferential M p)
        (isFirstOrder_deRhamDifferential M p) ≫ (deRhamSheafComplexXIso M (p + 1)).inv :=
  (HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat rfl rfl).trans (by
    simp only [CochainComplex.of_d]; rfl)

/-- Global sections of a term of the de Rham complex of sheaves are the forms: through `e`, every
section is given by a form. -/
theorem exists_form_of_section {p : ℕ} {n : ℤ}
    (e : (deRhamSheafComplex M).X n ≅ FirstOrder.moduleSheaf k (forms M p))
    (s : (globalSections k (spectrum k σ)).obj ((deRhamSheafComplex M).X n)) :
    ∃ ω : forms M p, ((globalSections k (spectrum k σ)).map e.inv).hom
      (toOpenₗ (MvPolynomial σ k) (forms M p) (⊤ : Opens (spectrum k σ)) ω) = s := by
  obtain ⟨ω, hω⟩ := (FirstOrder.bijective_toOpen_top (forms M p)).2
    (((globalSections k (spectrum k σ)).map e.hom).hom s)
  exact ⟨ω, (congrArg ((globalSections k (spectrum k σ)).map e.inv).hom hω).trans
    (ConcreteCategory.congr_hom ((globalSections k (spectrum k σ)).mapIso e).hom_inv_id s)⟩

/-- The differential of the sheaves of forms on the forms defined globally. -/
theorem globalSections_d_form (p : ℕ) (ω : forms M p) :
    ((globalSections k (spectrum k σ)).map ((deRhamSheafComplex M).d (p : ℤ) ((p + 1 : ℕ) : ℤ))).hom
      (((globalSections k (spectrum k σ)).map (deRhamSheafComplexXIso M p).inv).hom
        (toOpenₗ (MvPolynomial σ k) (forms M p) (⊤ : Opens (spectrum k σ)) ω)) =
      ((globalSections k (spectrum k σ)).map (deRhamSheafComplexXIso M (p + 1)).inv).hom
        (toOpenₗ (MvPolynomial σ k) (forms M (p + 1)) (⊤ : Opens (spectrum k σ))
          (deRhamDifferential M p ω)) := by
  rw [← sheafMap_deRhamDifferential_toOpen M p ⊤ ω]
  change ((globalSections k (spectrum k σ)).map ((deRhamSheafComplexXIso M p).inv ≫ _)).hom _ = _
  rw [deRhamSheafComplex_d_eq M p, Iso.inv_hom_id_assoc, Functor.map_comp]
  rfl

/-- If the complex of global forms is exact and has no horizontal sections, all de Rham
cohomology vanishes. -/
theorem isZero_deRhamCohomology_of_exact
    (h0 : ∀ ω : forms M 0, deRhamDifferential M 0 ω = 0 → ω = 0)
    (hsucc : ∀ (p : ℕ) (ω : forms M (p + 1)), deRhamDifferential M (p + 1) ω = 0 →
      ∃ η, deRhamDifferential M p η = ω) (m : ℤ) :
    IsZero (deRhamCohomology M m) := by
  refine isZero_hypercohomology_of_splitsOnBasicOpens _
    (splitsOnBasicOpens_deRhamSheafComplex M) m ?_
  rcases Int.lt_or_le m 0 with hm | hm
  · exact ShortComplex.exact_of_isZero_X₂ _
      ((globalSections k (spectrum k σ)).map_isZero (isZero_deRhamSheafComplex_X M hm))
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [HomologicalComplex.exactAt_iff' _ ((p : ℤ) - 1) (p : ℤ) ((p + 1 : ℕ) : ℤ) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro s hs
  obtain ⟨ω, rfl⟩ := exists_form_of_section M (deRhamSheafComplexXIso M p) s
  have hω : deRhamDifferential M p ω = 0 := by
    have h := congrArg ((globalSections k (spectrum k σ)).map (deRhamSheafComplexXIso M (p + 1)).hom).hom
      ((globalSections_d_form M p ω).symm.trans hs)
    have e := fun x => ConcreteCategory.congr_hom
      ((globalSections k (spectrum k σ)).mapIso (deRhamSheafComplexXIso M (p + 1))).inv_hom_id x
    replace h := (e _).symm.trans (h.trans (map_zero _))
    exact (FirstOrder.bijective_toOpen_top _).1 (h.trans (map_zero _).symm)
  cases p with
  | zero =>
    refine ⟨0, ?_⟩
    rw [h0 ω hω, map_zero, map_zero]
    exact (map_zero _).symm
  | succ q =>
    obtain ⟨η, rfl⟩ := hsucc q ω hω
    have hq : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
    rw [hq]
    exact ⟨_, globalSections_d_form M q η⟩

/-- If some constant vector field acts bijectively, all de Rham cohomology vanishes. -/
theorem isZero_deRhamCohomology_of_nabla_bijective {v : σ → k}
    (hv : Function.Bijective (nabla M v)) (m : ℤ) : IsZero (deRhamCohomology M m) :=
  isZero_deRhamCohomology_of_exact M
    (fun _ h => DeRhamContraction.eq_zero_of_differential_eq_zero (nabla := nabla M) hv.1 h)
    (fun _ _ h => DeRhamContraction.exists_eq_differential (nabla := nabla M)
      (fun v w => LinearMap.ext fun m => nabla_comm M v w m) hv h) m

end AffineDModule

end
