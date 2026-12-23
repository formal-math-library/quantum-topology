import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Parameter
import Canon.ClassicalLanglands.CoadjointComodule.Sanity
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
noncomputable section

noncomputable section

universe u

open CategoryTheory Limits MvPolynomial TensorProduct AlgebraicGeometry
open AlgebraicGeometry.QuasiSmooth

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SingularSupportParameterSanity

theorem isSMulRegular_X_pow (e : ℕ) :
    IsSMulRegular (MvPolynomial (Fin 1) ℚ) (X 0 ^ e : MvPolynomial (Fin 1) ℚ) := by
  have h : (X 0 ^ e : MvPolynomial (Fin 1) ℚ) ≠ 0 := pow_ne_zero e (X_ne_zero 0)
  exact IsLeftRegular.isSMulRegular (mul_right_injective₀ h)

theorem isWeaklyRegular_X_pow (e : ℕ) : RingTheory.Sequence.IsWeaklyRegular
    (MvPolynomial (Fin 1) ℚ) (List.ofFn ![(X 0 ^ e : MvPolynomial (Fin 1) ℚ)]) := by
  rw [List.ofFn_succ, List.ofFn_zero]
  exact (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 (isSMulRegular_X_pow e)

/-- `𝔤𝔩₂(ℚ)`. -/
abbrev Gl2 := Matrix (Fin 2) (Fin 2) ℚ

theorem lie_e21_e12 :
    ⁅(!![0, 0; 1, 0] : Gl2), (!![0, 1; 0, 0] : Gl2)⁆ = (!![-1, 0; 0, 1] : Gl2) := by
  rw [Ring.lie_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `ℚ[x]/(x)`, a smooth point over `ℚ`. -/
def linearPresentation : SyntomicPresentation ℚ (Fin 1) 1 where
  f := ![X 0 ^ 1]
  isWeaklyRegular := isWeaklyRegular_X_pow 1
  flat := inferInstance

/-- `ℚ[x]/(x²)`, the first-order thickening of a point: syntomic, not smooth. -/
def squarePresentation : SyntomicPresentation ℚ (Fin 1) 1 where
  f := ![X 0 ^ 2]
  isWeaklyRegular := isWeaklyRegular_X_pow 2
  flat := inferInstance

/-- The evaluation `Sing(x²) → ℚ` at `x = 0`, `y = a`. -/
def evSq (a : ℚ) : SingRing squarePresentation.f →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim ![0] ![a])) fun r hr => by
    refine (RingHom.mem_ker).1 ((Ideal.span_le (I := RingHom.ker _)).2 ?_ hr)
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩) <;> simp [squarePresentation, Derivation.leibniz_pow]

/-- The point `(x, y) = (0, a)` of `Sing(x²)`. -/
def singPoint (a : ℚ) : PrimeSpectrum (SingRing squarePresentation.f) :=
  ⟨RingHom.ker (evSq a), RingHom.ker_isPrime _⟩

/-- The trivial group, with the functions `ℚ`, acting on `ĝ = ℚ`. -/
abbrev trivRep : RightComodule ℚ ℚ ℚ := RightComodule.trivialAlgebra ℚ ℚ ℚ

/-- `φ = E₁₂ ⊗ 1 ∈ 𝔤𝔩₂ ⊗ ℚ`. -/
def φE : Gl2 ⊗[ℚ] ℚ := !![0, 1; 0, 0] ⊗ₜ[ℚ] (1 : ℚ)

/-- Non-instance: the relation `0` is not a syntomic presentation (`0` is a zero divisor).
Catalogue: nt-def-derived-singular-locus-arinkin-gaitsgory-singular-support-sc. -/
theorem syntomicPresentation_f_ne_zero (P : SyntomicPresentation ℚ (Fin 1) 1) : P.f ≠ ![0] := by
  intro h
  have hP := P.isWeaklyRegular
  rw [h, List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hP
  exact one_ne_zero (hP (a₁ := (1 : MvPolynomial (Fin 1) ℚ)) (a₂ := 0) (by simp))

/-- Agreement with `Spec.map`: the points `(0, 0)` and `(0, 1)` of `Sing(x²)` (as `ℚ`-points
`Spec ℚ → Sing`) lie over the same point `x = 0` of `X`.
Catalogue: nt-def-derived-singular-locus-arinkin-gaitsgory-singular-support-sc. -/
theorem spec_map_evSq_comp_singLocus :
    Spec.map (CommRingCat.ofHom (evSq 0).toRingHom) ≫ squarePresentation.singLocus =
      Spec.map (CommRingCat.ofHom (evSq 1).toRingHom) ≫ squarePresentation.singLocus := by
  rw [SyntomicPresentation.singLocus, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_) <;>
    simp [evSq]

/-- `Sing(x²) → X` is not injective: over the singular point `x = 0` lie the zero
section `(0, 0)` and the nonzero singular codirection `(0, 1)`.
Catalogue: nt-def-derived-singular-locus-arinkin-gaitsgory-singular-support-sc. -/
theorem singLocus_square_not_injective :
    ¬ Function.Injective squarePresentation.singLocus.base := by
  intro h
  have hne : singPoint 0 ≠ singPoint 1 := fun h' => by
    have : Ideal.Quotient.mk _ (X (Sum.inr 0)) ∈ (singPoint 0).asIdeal := by
      simp [singPoint, evSq, RingHom.mem_ker]
    rw [h'] at this; simp [singPoint, evSq, RingHom.mem_ker] at this
  refine hne (h ?_)
  apply PrimeSpectrum.ext
  ext r
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  change evSq 0 (Ideal.Quotient.mk _ (rename Sum.inl r)) = 0 ↔
    evSq 1 (Ideal.Quotient.mk _ (rename Sum.inl r)) = 0
  simp [evSq, eval_rename, Sum.elim_comp_inl]

theorem algebraMap_linear_surjective :
    Function.Surjective (algebraMap ℚ (SingRing linearPresentation.f)) := by
  have key : (algebraMap ℚ (SingRing linearPresentation.f)).comp constantCoeff =
      Ideal.Quotient.mk _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · rw [RingHom.comp_apply, constantCoeff_C, ← MvPolynomial.algebraMap_eq,
        Ideal.Quotient.mk_algebraMap]
    symm
    simp only [RingHom.comp_apply, constantCoeff_X, map_zero]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ?_)
    rcases v with i | i <;> fin_cases i
    · exact Or.inl ⟨0, by simp [linearPresentation]⟩
    · exact Or.inr ⟨0, by simp [linearPresentation]⟩
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨constantCoeff r, congrArg (· r) key⟩

/-- Degenerate case (smooth): for `ℚ[x]/(x)` the map `Sing → X` is injective (`Sing` is the zero
section; `Sing(X) ≠ ∅` only over the non-smooth locus).
Catalogue: nt-def-derived-singular-locus-arinkin-gaitsgory-singular-support-sc. -/
theorem singLocus_linear_injective : Function.Injective linearPresentation.singLocus.base := by
  intro x y _
  exact PrimeSpectrum.comap_injective_of_surjective _ algebraMap_linear_surjective
    (Subsingleton.elim _ _)

section

variable {E : Type} [Category E] [Preadditive E] [HasShift E ℤ]

/-- Degenerate case: the zero object (perfect) has empty singular support.
Catalogue: nt-def-singular-support. -/
theorem singSupp_eq_empty_of_isZero {σ τ : Type} [Fintype τ] {f : τ → MvPolynomial σ ℚ}
    (d : CohomologicalOperators f E) (M : d.isCoh.FullSubcategory) (hM : IsZero M.obj) :
    d.singSupp M = ∅ := by
  let _ := d.endModule M.obj
  have : Subsingleton (GradedEnd M.obj) := ⟨fun a b => DFinsupp.ext fun n => hM.eq_of_src _ _⟩
  exact Module.support_eq_empty

/-- The zero-section point `(0, 0)` of `Sing(x²)` is nilpotent.
Catalogue: nt-def-nilpotent-singular-support. -/
theorem singPoint_zero_mem_nilpotentLocus :
    singPoint 0 ∈ nilpotentLocus squarePresentation.f trivRep ![LinearMap.id] := by
  intro p _
  have key : (evSq 0).comp (SymmetricAlgebra.lift (∑ j, (![(LinearMap.id : ℚ →ₗ[ℚ] ℚ)] j).smulRight
      (algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) (SingRing squarePresentation.f)
        (X (Sum.inr j))))) = (Algebra.ofId ℚ ℚ).comp SymmetricAlgebra.algebraMapInv := by
    ext
    simp [evSq, Ideal.Quotient.algebraMap_eq, SymmetricAlgebra.algebraMapInv_ι]
  have h1 := DFunLike.congr_fun key p
  show _ ∈ RingHom.ker (evSq 0)
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, map_sub, AlgHom.commutes, sub_eq_zero]
  exact h1

/-- The nonzero singular codirection `(0, 1)` of `Sing(x²)` is not nilpotent for the
trivial group (nilpotent cone `{0}`).
Catalogue: nt-def-nilpotent-singular-support. -/
theorem singPoint_one_not_mem_nilpotentLocus :
    singPoint 1 ∉ nilpotentLocus squarePresentation.f trivRep ![LinearMap.id] := by
  intro h
  have := h (SymmetricAlgebra.ι ℚ ℚ 1) (by simp)
  simp [singPoint, evSq, RingHom.mem_ker, Ideal.Quotient.algebraMap_eq,
    SymmetricAlgebra.algebraMapInv_ι] at this

/-- Degenerate case: the zero object has nilpotent singular support.
Catalogue: nt-def-nilpotent-singular-support. -/
theorem nilpotentSingSupp_of_isZero (d : CohomologicalOperators squarePresentation.f E)
    (M : d.isCoh.FullSubcategory) (hM : IsZero M.obj) :
    d.nilpotentSingSupp trivRep ![LinearMap.id] M := by
  simp only [CohomologicalOperators.nilpotentSingSupp, singSupp_eq_empty_of_isZero d M hM]
  exact Set.empty_subset _

/-- A coherent object of `Sing(x²)` supported at the zero codirection over `x = 0` has nilpotent
singular support.
Catalogue: nt-def-nilpotent-singular-support. -/
theorem nilpotentSingSupp_of_subset_singPoint_zero
    (d : CohomologicalOperators squarePresentation.f E) (M : d.isCoh.FullSubcategory)
    (hM : d.singSupp M ⊆ {singPoint 0}) :
    d.nilpotentSingSupp trivRep ![LinearMap.id] M :=
  hM.trans (Set.singleton_subset_iff.2 singPoint_zero_mem_nilpotentLocus)

end

section Adjoint

open HopfAlgebra FurtherNotions CoadjointComoduleSanity

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A representation as a comodule structure on its space. -/
def comoduleOf (V : FDComod k H) : RightComodule k H V where
  coact := V.coact
  coassoc := V.coassoc
  coact_counit := LinearMap.ext fun v => by simp [V.counit_apply v]

variable (k H) in
/-- The adjoint representation of an affine algebraic group on its Lie algebra. -/
def adjoint [Algebra.FiniteType k H] : RightComodule k H (PointDerivation k H) :=
  comoduleOf (adjointComodule k H)

/-- A polynomial takes its value at `0` modulo an ideal `I`. -/
theorem lift_sub_mem_iff {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A]
    [Algebra R A] (I : Ideal A) {θ : M →ₗ[R] A} {θ' : M →ₗ[R] A ⧸ I}
    (h : ∀ x, θ' x = Ideal.Quotient.mk I (θ x)) (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.lift θ (p - algebraMap R _ (SymmetricAlgebra.algebraMapInv p)) ∈ I ↔
      SymmetricAlgebra.lift θ' p = algebraMap R _ (SymmetricAlgebra.algebraMapInv p) := by
  have h1 : SymmetricAlgebra.lift θ' = (Ideal.Quotient.mkₐ R I).comp (SymmetricAlgebra.lift θ) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by simp [h])
  rw [h1, map_sub, AlgHom.commutes, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  rfl

/-- For the adjoint representation over a field a point `ξ` lies in the nilpotent locus exactly if
its covector `∑ⱼ yⱼ(ξ) e j` is nilpotent (`HopfAlgebra.IsNilpotentCoadjoint`).
Catalogue: nt-def-nilpotent-singular-support. -/
theorem mem_nilpotentLocus_iff_isNilpotentCoadjoint [Algebra.FiniteType k H] {σ τ : Type}
    [Fintype τ] {f : τ → MvPolynomial σ k} (e : τ → Module.Dual k (PointDerivation k H))
    (ξ : PrimeSpectrum (SingRing f)) :
    ξ ∈ nilpotentLocus f (adjoint k H) e ↔ IsNilpotentCoadjoint
      (∑ j, Ideal.Quotient.mk ξ.asIdeal
        (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X (Sum.inr j))) ⊗ₜ[k] e j) := by
  rw [isNilpotentCoadjoint_iff_factors]
  refine forall₂_congr fun p _ => lift_sub_mem_iff ξ.asIdeal (fun η => ?_) p
  simp only [coadjointValue, map_sum, LinearMap.sum_apply]
  rfl

variable {k : Type} [Field k] {σ : Type} {f : Unit → MvPolynomial σ k}

/-- For `SL₂` over any field, also a finite one, every point is nilpotent whose covector is a
multiple of the upper entry.
Catalogue: nt-def-nilpotent-singular-support. -/
theorem nilpotentLocus_upper :
    nilpotentLocus f (adjoint k (SpecialLinearFunctions k 2)) (fun _ => entryForm 0 1) =
      Set.univ :=
  Set.eq_univ_of_forall fun ξ => (mem_nilpotentLocus_iff_isNilpotentCoadjoint _ ξ).2 <| by
    rw [Fintype.sum_unique]
    exact isNilpotentCoadjoint_upper _

/-- For `SL₂` over any field, also a finite one, a point is not nilpotent whose covector is the
first diagonal entry.
Catalogue: nt-def-nilpotent-singular-support. -/
theorem not_mem_nilpotentLocus_diagonal (x : SingRing f →ₐ[k] k)
    (hx : x (algebraMap (MvPolynomial (σ ⊕ Unit) k) (SingRing f) (X (Sum.inr ()))) = 1) :
    (⟨RingHom.ker x, RingHom.ker_isPrime _⟩ : PrimeSpectrum (SingRing f)) ∉
      nilpotentLocus f (adjoint k (SpecialLinearFunctions k 2)) (fun _ => entryForm 0 0) := by
  rw [mem_nilpotentLocus_iff_isNilpotentCoadjoint, Fintype.sum_unique]
  refine fun h => diagonal_not_isNilpotentCoadjoint (k := k) ?_
  convert isNilpotentCoadjoint_map (Ideal.Quotient.liftₐ (RingHom.ker x) x fun a ha =>
    RingHom.mem_ker.1 ha) h using 1
  rw [LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[k] entryForm 0 0) hx.symm

end Adjoint

/-- Test (sign): in `𝔤𝔩₂` with `φ = E₁₂`, `d(E₂₁) = [E₂₁, E₁₂] = E₂₂ - E₁₁`.
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
theorem higgsDifferential_e21 :
    LieAlgebra.higgsDifferential (R := ℚ) (L := Gl2) (D := ℚ) φE !![0, 0; 1, 0] =
      (!![-1, 0; 0, 1] : Gl2) ⊗ₜ[ℚ] (1 : ℚ) := by
  simp [LieAlgebra.higgsDifferential, φE, LieAlgebra.ad_apply, lie_e21_e12]

/-- `E₁₂` centralizes `φ = E₁₂`: an infinitesimal automorphism, in `H^{-1}(ad(E, φ))`.
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
theorem higgsDifferential_e12 :
    LieAlgebra.higgsDifferential (R := ℚ) (L := Gl2) (D := ℚ) φE !![0, 1; 0, 0] = 0 := by
  simp [LieAlgebra.higgsDifferential, φE, LieAlgebra.ad_apply]

/-- Degree placement: `ad(E, φ)` vanishes in degree `1` (it lives in degrees `-1, 0`).
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
theorem deformationComplex_X_one :
    IsZero ((LieAlgebra.deformationComplex (R := ℚ) (L := Gl2) (D := ℚ) φE).X 1) :=
  HomologicalComplex.isZero_double_X _ _ 1 (by decide) (by decide)

/-- The differential `d (-1) 0` of `ad(E, φ)` for `φ = E₁₂` is `x ↦ [x, φ]` and is nonzero: it sends
`E₂₁` to `(E₂₂ - E₁₁) ⊗ 1 ≠ 0` (a complex placed in degrees `0, 1` has `d (-1) 0 = 0`).
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
theorem deformationComplex_d_neg_one_zero_ne_zero :
    (LieAlgebra.deformationComplex (R := ℚ) (L := Gl2) (D := ℚ) φE).d (-1) 0 ≠ 0 := by
  intro h
  rw [LieAlgebra.deformationComplex, HomologicalComplex.double_d _ _ (by decide)] at h
  have h' : ModuleCat.ofHom (LieAlgebra.higgsDifferential (R := ℚ) (L := Gl2) (D := ℚ) φE) = 0 := by
    simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using h
  have h'' := congrArg (fun g => TensorProduct.rid ℚ Gl2 (g.hom !![0, 0; 1, 0])) h'
  simp only [ModuleCat.hom_ofHom, higgsDifferential_e21, TensorProduct.rid_tmul, one_smul,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h''
  have := congrFun (congrFun h'' 0) 0
  simp at this

/-- Agreement with `HomologicalComplex.double` in degrees `-1, 0`.
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
theorem deformationComplex_eq_double :
    LieAlgebra.deformationComplex (R := ℚ) (L := Gl2) (D := ℚ) φE =
      HomologicalComplex.double
        (ModuleCat.ofHom (LieAlgebra.higgsDifferential (R := ℚ) (L := Gl2) (D := ℚ) φE))
        (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) := rfl

/-- Degree placement: the cotangent fibre vanishes in degree `-1` (degrees `0, 1`).
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem higgsCotangentComplex_X_neg_one :
    IsZero ((LieAlgebra.higgsCotangentComplex (R := ℚ) (L := Gl2) (D := ℚ) φE).X (-1)) :=
  HomologicalComplex.isZero_double_X _ _ (-1) (by decide) (by decide)

/-- The differential `d 0 1` of the cotangent fibre for `φ = E₁₂` is the transpose of `x ↦ [x, φ]`
and is nonzero: the functional `a ⊗ c ↦ c a₁₁` goes to `x ↦ [x, φ]₁₁`, which is `-1` at `E₂₁`
(a complex placed in degrees `-1, 0` has `d 0 1 = 0`).
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem higgsCotangentComplex_d_zero_one_ne_zero :
    (LieAlgebra.higgsCotangentComplex (R := ℚ) (L := Gl2) (D := ℚ) φE).d 0 1 ≠ 0 := by
  intro h
  rw [LieAlgebra.higgsCotangentComplex, HomologicalComplex.double_d _ _ (by decide)] at h
  have h' : ModuleCat.ofHom
      (LieAlgebra.higgsDifferential (R := ℚ) (L := Gl2) (D := ℚ) φE).dualMap = 0 := by
    simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using h
  let ℓ : Module.Dual ℚ (Gl2 ⊗[ℚ] ℚ) :=
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)).comp (TensorProduct.rid ℚ Gl2).toLinearMap
  have h'' := congrArg (fun g => g.hom ℓ !![0, 0; 1, 0]) h'
  simp only [ModuleCat.hom_ofHom, LinearMap.dualMap_apply, higgsDifferential_e21, ℓ,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul,
    Matrix.entryLinearMap_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h''
  simp at h''

/-- Agreement with `HomologicalComplex.double` of the transpose, in degrees `0, 1`.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem higgsCotangentComplex_eq_double :
    LieAlgebra.higgsCotangentComplex (R := ℚ) (L := Gl2) (D := ℚ) φE =
      HomologicalComplex.double
        (ModuleCat.ofHom (LieAlgebra.higgsDifferential (R := ℚ) (L := Gl2) (D := ℚ) φE).dualMap)
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) := rfl

section TwistedModels

open MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry.Scheme
open scoped MonObj

/-- `Spec ℤ`. -/
abbrev SZ : Scheme.{0} := Spec (.of ℤ)

/-- The affine scheme `Spec A` over `Spec ℤ`. -/
abbrev aff (A : Type) [CommRing A] : Over SZ :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ A)))

instance (A : Type) [CommRing A] : IsAffine (aff A).left := inferInstanceAs (IsAffine (Spec _))

/-- `T`-points of `Spec A` are ring maps `A → Γ(T, ⊤)`. -/
def ptEquiv (A : Type) [CommRing A] (T : Over SZ) :
    (T ⟶ aff A) ≃ (CommRingCat.of A ⟶ Γ(T.left, ⊤)) where
  toFun x := (Scheme.ΓSpecIso (.of A)).inv ≫ x.left.appTop
  invFun φ := Over.homMk (ΓSpec.adjunction.homEquiv T.left (op (.of A)) φ.op)
    (specZIsTerminal.hom_ext _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply ext_of_isAffine
    change ((ΓSpec.adjunction.homEquiv T.left (op (.of A)))
      ((Scheme.ΓSpecIso (.of A)).inv ≫ x.left.appTop).op).appTop = _
    rw [ΓSpec_adjunction_homEquiv_eq, Iso.hom_inv_id_assoc]
  right_inv φ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ

theorem ptEquiv_comp (A : Type) [CommRing A] {T' T : Over SZ} (f : T' ⟶ T) (x : T ⟶ aff A) :
    ptEquiv A T' (f ≫ x) = ptEquiv A T x ≫ f.left.appTop := by
  simp [ptEquiv]

variable {σ Idx : Type} (ps : Idx → MvPolynomial σ ℤ)

/-- `ℤ[x_σ]/(ps)`. -/
abbrev Qr := MvPolynomial σ ℤ ⧸ Ideal.span (Set.range ps)

/-- The coordinates of a `T`-point of `Spec ℤ[x_σ]/(ps)`. -/
def coord {T : Over SZ} (x : T ⟶ aff (Qr ps)) (i : σ) : Γ(T.left, ⊤) :=
  (ptEquiv _ T x).hom (Ideal.Quotient.mk _ (X i))

/-- The ring map `ℤ[x_σ]/(ps) → R` at a solution `v`. -/
def liftHom {R : CommRingCat.{0}} (v : σ → R) (hv : ∀ j, eval₂ (Int.castRingHom R) v (ps j) = 0) :
    CommRingCat.of (Qr ps) ⟶ R :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom R) v) fun a ha =>
    (RingHom.mem_ker).1 ((Ideal.span_le (I := RingHom.ker _)).2
      (by rintro _ ⟨j, rfl⟩; exact hv j) ha))

/-- The `T`-point with coordinates `v`. -/
def mkPt {T : Over SZ} (v : σ → Γ(T.left, ⊤))
    (hv : ∀ j, eval₂ (Int.castRingHom _) v (ps j) = 0) : T ⟶ aff (Qr ps) :=
  (ptEquiv _ T).symm (liftHom ps v hv)

theorem coord_mkPt {T : Over SZ} (v : σ → Γ(T.left, ⊤))
    (hv : ∀ j, eval₂ (Int.castRingHom _) v (ps j) = 0) : coord ps (mkPt ps v hv) = v := by
  funext i
  simp [coord, mkPt, liftHom]

theorem hom_comp_mk {R : CommRingCat.{0}} (φ : CommRingCat.of (Qr ps) ⟶ R) :
    φ.hom.comp (Ideal.Quotient.mk _) =
      eval₂Hom (Int.castRingHom R) fun i => φ.hom (Ideal.Quotient.mk _ (X i)) :=
  MvPolynomial.ringHom_ext (fun n => by simp) fun i => by simp

theorem coord_rel {T : Over SZ} (x : T ⟶ aff (Qr ps)) (j : Idx) :
    eval₂ (Int.castRingHom _) (coord ps x) (ps j) = 0 := by
  have h := DFunLike.congr_fun (hom_comp_mk ps (ptEquiv _ T x)) (ps j)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h
  have hc : coord ps x = fun i => (ptEquiv _ T x).hom (Ideal.Quotient.mk _ (X i)) := rfl
  rw [hc, ← h, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j)),
    map_zero]

theorem pt_ext {T : Over SZ} {x y : T ⟶ aff (Qr ps)} (h : ∀ i, coord ps x i = coord ps y i) :
    x = y := by
  apply (ptEquiv _ T).injective
  ext1
  apply Ideal.Quotient.ringHom_ext
  rw [hom_comp_mk, hom_comp_mk]
  congr 1
  funext i
  exact h i

theorem coord_comp {T' T : Over SZ} (f : T' ⟶ T) (x : T ⟶ aff (Qr ps)) (i : σ) :
    coord ps (f ≫ x) i = f.left.appTop.hom (coord ps x i) := by
  simp [coord, ptEquiv_comp]

/-- No relations. -/
abbrev noRel : Empty → MvPolynomial (Fin 2 × Fin 2) ℤ := Empty.elim

/-- `𝔤𝔩₂ = Spec ℤ[x₀₀, x₀₁, x₁₀, x₁₁]`. -/
abbrev gl2Sch : Over SZ := aff (Qr noRel)

/-- The matrix of a `T`-point of `𝔤𝔩₂`. -/
def matOf {T : Over SZ} (x : T ⟶ gl2Sch) : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤) :=
  Matrix.of fun i j => coord noRel x (i, j)

/-- The `T`-point of `𝔤𝔩₂` of a matrix. -/
def mkMat {T : Over SZ} (M : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) : T ⟶ gl2Sch :=
  mkPt noRel (fun ij => M ij.1 ij.2) fun e => e.elim

theorem matOf_mkMat {T : Over SZ} (M : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    matOf (mkMat M) = M := by
  ext i j
  simp [matOf, mkMat, coord_mkPt]

theorem matOf_comp {T' T : Over SZ} (f : T' ⟶ T) (x : T ⟶ gl2Sch) :
    matOf (f ≫ x) = (matOf x).map f.left.appTop.hom := by
  ext i j
  simp [matOf, coord_comp]

theorem gl2_ext {T : Over SZ} {x y : T ⟶ gl2Sch} (h : matOf x = matOf y) : x = y :=
  pt_ext _ fun ij => congrFun (congrFun h ij.1) ij.2

/-- The relation `det = 1`. -/
abbrev detRel : Unit → MvPolynomial (Fin 2 × Fin 2) ℤ :=
  fun _ => X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0) - 1

/-- `SL₂ = Spec ℤ[x₀₀, x₀₁, x₁₀, x₁₁]/(det - 1)`. -/
abbrev sl2Sch : Over SZ := aff (Qr detRel)

/-- `T`-points of `SL₂` are `SL₂(Γ(T, ⊤))`. -/
def slEquiv (T : Over SZ) : (T ⟶ sl2Sch) ≃ Matrix.SpecialLinearGroup (Fin 2) Γ(T.left, ⊤) where
  toFun x := ⟨Matrix.of fun i j => coord detRel x (i, j), by
    have h := coord_rel detRel x ()
    simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_one] at h
    rw [Matrix.det_fin_two]
    simpa [sub_eq_zero] using h⟩
  invFun g := mkPt detRel (fun ij => (g : Matrix (Fin 2) (Fin 2) _) ij.1 ij.2) fun _ => by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    simp [h]
  left_inv x := pt_ext _ fun ij => by simp [coord_mkPt]
  right_inv g := by
    ext i j
    simp [coord_mkPt]

/-- The presheaf of groups `T ↦ SL₂(Γ(T, ⊤))`. -/
def slFunctor : (Over SZ)ᵒᵖ ⥤ GrpCat.{0} where
  obj T := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.unop.left.appTop.hom)
  map_id T := by
    ext g i j
    simp
  map_comp f g := by
    ext x i j
    simp; rfl

/-- `SL₂` represents `T ↦ SL₂(Γ(T, ⊤))`. -/
def slRep : (slFunctor ⋙ forget _).RepresentableBy sl2Sch where
  homEquiv := slEquiv _
  homEquiv_comp f x := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact coord_comp detRel f x (i, j)

instance : GrpObj sl2Sch := GrpObj.ofRepresentableBy sl2Sch slFunctor slRep

theorem slEquiv_mul {T : Over SZ} (g h : T ⟶ sl2Sch) :
    slEquiv T (g * h) = slEquiv T g * slEquiv T h :=
  ((yonedaGrpObjIsoOfRepresentableBy sl2Sch slFunctor slRep).hom.app (op T)).hom.map_mul g h

theorem slEquiv_one {T : Over SZ} : slEquiv T 1 = 1 :=
  ((yonedaGrpObjIsoOfRepresentableBy sl2Sch slFunctor slRep).hom.app (op T)).hom.map_one

theorem slEquiv_inv {T : Over SZ} (g : T ⟶ sl2Sch) : slEquiv T g⁻¹ = (slEquiv T g)⁻¹ :=
  map_inv ((yonedaGrpObjIsoOfRepresentableBy sl2Sch slFunctor slRep).hom.app (op T)).hom g

theorem slEquiv_comp {T' T : Over SZ} (f : T' ⟶ T) (g : T ⟶ sl2Sch) :
    slEquiv T' (f ≫ g) = Matrix.SpecialLinearGroup.map f.left.appTop.hom (slEquiv T g) :=
  slRep.homEquiv_comp f g

/-- The matrix of a `T`-point of `SL₂`. -/
def slMat {T : Over SZ} (g : T ⟶ sl2Sch) : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤) :=
  (slEquiv T g : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤))

theorem slMat_comp {T' T : Over SZ} (f : T' ⟶ T) (g : T ⟶ sl2Sch) :
    slMat (f ≫ g) = (slMat g).map f.left.appTop.hom := by
  rw [slMat, slEquiv_comp]
  rfl

theorem slMat_mul {T : Over SZ} (g h : T ⟶ sl2Sch) : slMat (g * h) = slMat g * slMat h := by
  rw [slMat, slEquiv_mul, Matrix.SpecialLinearGroup.coe_mul, slMat, slMat]

theorem slMat_one {T : Over SZ} : slMat (1 : T ⟶ sl2Sch) = 1 := by
  rw [slMat, slEquiv_one, Matrix.SpecialLinearGroup.coe_one]

/-- Conjugation `x γ = γ⁻¹ x γ`, the right adjoint action of `SL₂` on `𝔤𝔩₂`. -/
def conjAct : gl2Sch ⊗ sl2Sch ⟶ gl2Sch :=
  mkMat (slMat (snd gl2Sch sl2Sch)⁻¹ * matOf (fst gl2Sch sl2Sch) * slMat (snd gl2Sch sl2Sch))

theorem matOf_lift_conjAct {T : Over SZ} (x : T ⟶ gl2Sch) (c : T ⟶ sl2Sch) :
    matOf (lift x c ≫ conjAct) = slMat c⁻¹ * matOf x * slMat c := by
  rw [conjAct, matOf_comp, matOf_mkMat, Matrix.map_mul, Matrix.map_mul, ← matOf_comp,
    ← slMat_comp, ← slMat_comp, lift_fst, GrpObj.comp_inv, lift_snd]

/-- The adjoint action of `SL₂` on `𝔤𝔩₂`. -/
instance conjRightAct : RightActObj sl2Sch gl2Sch where
  act := conjAct
  act_one x := gl2_ext (by rw [matOf_lift_conjAct, inv_one, slMat_one]; simp)
  act_mul x g h := gl2_ext (by
    rw [matOf_lift_conjAct, matOf_lift_conjAct, matOf_lift_conjAct, mul_inv_rev, slMat_mul,
      slMat_mul]
    simp [Matrix.mul_assoc])

/-- The trivial group scheme over `Spec ℤ`. -/
abbrev triv : Over SZ := 𝟙_ (Over SZ)

/-- The (trivial) action of the trivial group. -/
@[instance_reducible]
def trivModObj (X : Over SZ) : ModObj triv X where
  smul := snd _ _
  one_smul := by
    change η ▷ X ≫ snd _ _ = (λ_ X).hom
    rw [whiskerRight_snd, leftUnitor_hom]
  mul_smul := by
    change μ ▷ X ≫ snd _ _ = (α_ triv triv X).hom ≫ triv ◁ snd _ _ ≫ snd _ _
    rw [whiskerRight_snd, whiskerLeft_snd, associator_hom_snd_snd]

attribute [local instance] RightActObj.regular trivModObj

theorem isTorsor_triv : IsTorsor triv triv where
  isIso_shear := by
    refine ⟨⟨𝟙 _, ?_, ?_⟩⟩ <;>
      exact CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _)
  generate_mem_fpqcTopology := by
    have : IsSplitEpi triv.hom := IsSplitEpi.mk' ⟨η[triv].left, Over.w η[triv]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem SZ

attribute [local instance] isTorsor_triv

/-- `[t, x] ↦ x`: `𝟙 ×^{𝟙} X = X`. -/
def trivPi (X : Over SZ) : contractedProductPresheaf triv triv X ⟶ yoneda.obj X where
  app U := TypeCat.ofHom (Quot.lift (fun p => p.2) (by
    rintro p q ⟨g, -, h₂⟩
    rw [Hom.smul_def] at h₂
    exact h₂.trans (lift_snd _ _)))
  naturality U V f := by
    ext ⟨x⟩
    rfl

theorem trivPi_injective (X : Over SZ) (U : (Over SZ)ᵒᵖ) :
    Function.Injective ((trivPi X).app U) := by
  rintro ⟨s, x⟩ ⟨s', x'⟩ h
  change x = x' at h
  subst h
  refine Quot.sound ⟨toUnit _, toUnit_unique _ _, ?_⟩
  change x = toUnit _ • x
  rw [Hom.smul_def]
  exact (lift_snd _ _).symm

theorem trivPi_surjective (X : Over SZ) (U : (Over SZ)ᵒᵖ) :
    Function.Surjective ((trivPi X).app U) :=
  fun y => ⟨Quot.mk _ (toUnit _, y), rfl⟩

/-- `𝔤_D = 𝔤` for `D = 𝒪`. -/
def trivContracted (X : Over SZ) : ContractedProduct triv triv X where
  obj := X
  π := trivPi X
  isLocallyInjective := Presheaf.isLocallyInjective_of_injective _ _ (trivPi_injective X)
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _ (trivPi_surjective X)

/-- `[𝔤𝔩₂/SL₂]` over `Spec ℤ` for `D = 𝒪`: `G = SL₂` (not commutative) acting on `𝔤 = 𝔤𝔩₂` by
`x γ = γ⁻¹ x γ`; `L_D` is the trivial torsor, written for the trivial group (so `𝔤_D = 𝔤`,
`[t, x] ↦ x`), which for `D = 𝒪` gives the same `𝔤_D` with the same `G`-action as `𝔾_m`. -/
def twistedAdjointQuotientSL2 : TwistedAdjointQuotient sl2Sch triv triv gl2Sch where
  twist := trivContracted gl2Sch
  rightActObj := conjRightAct
  mk_act _ _ _ := rfl

/-- The lower unipotent `!![1, 0; 1, 1] ∈ SL₂`, not central. -/
def lowerUnipSL (T : Over SZ) : Matrix.SpecialLinearGroup (Fin 2) Γ(T.left, ⊤) :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The lower unipotent as a `T`-point. -/
def lowerUnip (T : Over SZ) : T ⟶ sl2Sch := (slEquiv T).symm (lowerUnipSL T)

/-- The central element `-1 ∈ SL₂`. -/
def negOneSL (T : Over SZ) : Matrix.SpecialLinearGroup (Fin 2) Γ(T.left, ⊤) :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

/-- `-1` as a `T`-point. -/
def negOne (T : Over SZ) : T ⟶ sl2Sch := (slEquiv T).symm (negOneSL T)

theorem slMat_lowerUnip (T : Over SZ) : slMat (lowerUnip T) = !![1, 0; 1, 1] := by
  rw [slMat, lowerUnip, Equiv.apply_symm_apply]
  rfl

theorem slMat_lowerUnip_inv (T : Over SZ) : slMat (lowerUnip T)⁻¹ = !![1, 0; -1, 1] := by
  rw [slMat, slEquiv_inv, lowerUnip, Equiv.apply_symm_apply, Matrix.SpecialLinearGroup.coe_inv]
  simp [lowerUnipSL, Matrix.adjugate_fin_two]

theorem slMat_negOne (T : Over SZ) : slMat (negOne T) = !![-1, 0; 0, -1] := by
  rw [slMat, negOne, Equiv.apply_symm_apply]
  rfl

theorem slMat_negOne_inv (T : Over SZ) : slMat (negOne T)⁻¹ = !![-1, 0; 0, -1] := by
  rw [slMat, slEquiv_inv, negOne, Equiv.apply_symm_apply, Matrix.SpecialLinearGroup.coe_inv]
  simp [negOneSL, Matrix.adjugate_fin_two]

/-- In `[𝔤𝔩₂/SL₂]` (`D = 𝒪`), `[1, E₁₂] γ = [1, γ⁻¹ E₁₂ γ] = !![1, 1; -1, -1]` for the
non-central `γ = !![1, 0; 1, 1]` (a trivial `G`-action on `𝔤_D` would leave `E₁₂`).
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem twistedAdjointQuotientSL2_act_lowerUnip_e12 (T : Over SZ) (t : T ⟶ triv) :
    matOf (lift ((twistedAdjointQuotientSL2.twist.π.app (op T)).hom
      (Quot.mk _ (t, mkMat !![0, 1; 0, 0]))) (lowerUnip T) ≫ RightActObj.act) =
      !![1, 1; -1, -1] := by
  change matOf (lift (mkMat _) (lowerUnip T) ≫ conjAct) = _
  rw [matOf_lift_conjAct, matOf_mkMat, slMat_lowerUnip, slMat_lowerUnip_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The central `-1 ∈ SL₂` acts trivially on `𝔤_D` (`(-1)⁻¹ x (-1) = x`).
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem twistedAdjointQuotientSL2_act_negOne (T : Over SZ) (t : T ⟶ triv) (x : T ⟶ gl2Sch) :
    lift ((twistedAdjointQuotientSL2.twist.π.app (op T)).hom (Quot.mk _ (t, x))) (negOne T) ≫
      RightActObj.act = (twistedAdjointQuotientSL2.twist.π.app (op T)).hom (Quot.mk _ (t, x)) := by
  change lift x (negOne T) ≫ conjAct = x
  apply gl2_ext
  have h : (!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [matOf_lift_conjAct, slMat_negOne, slMat_negOne_inv, h]
  simp

/-- The object `U ×_S SL₂ → 𝔤_D`, `(u, γ) ↦ γ⁻¹ E₁₂ γ`, of `[𝔤_D/G]` (the `U`-point `E₁₂`
through `q : 𝔤_D → [𝔤_D/G]`): its orbit map at `(1, γ)`, `γ = !![1, 0; 1, 1]`, is
`!![1, 1; -1, -1]`.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem twistedAdjointQuotientSL2_stack_orbit_lowerUnip (T : Over SZ) :
    matOf (lift (𝟙 T) (lowerUnip T) ≫
      (HomotopyOrbit.orbitPoint sl2Sch (mkMat (T := T) !![0, 1; 0, 0]) :
        twistedAdjointQuotientSL2.Stack).orbit) = !![1, 1; -1, -1] := by
  change matOf (lift (𝟙 T) (lowerUnip T) ≫
    lift (fst T sl2Sch ≫ mkMat !![0, 1; 0, 0]) (snd T sl2Sch) ≫ conjAct) = _
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, matOf_lift_conjAct,
    matOf_mkMat, slMat_lowerUnip, slMat_lowerUnip_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The same object of `[𝔤_D/G]`: at `(1, -1)` its orbit map is `E₁₂` (the centre fixes it).
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem twistedAdjointQuotientSL2_stack_orbit_negOne (T : Over SZ) :
    matOf (lift (𝟙 T) (negOne T) ≫
      (HomotopyOrbit.orbitPoint sl2Sch (mkMat (T := T) !![0, 1; 0, 0]) :
        twistedAdjointQuotientSL2.Stack).orbit) = !![0, 1; 0, 0] := by
  change matOf (lift (𝟙 T) (negOne T) ≫
    lift (fst T sl2Sch ≫ mkMat !![0, 1; 0, 0]) (snd T sl2Sch) ≫ conjAct) = _
  have h : (!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, matOf_lift_conjAct,
    matOf_mkMat, slMat_negOne, slMat_negOne_inv, h]
  simp

/-- The relation `ζ² = 1`. -/
abbrev muRel : Unit → MvPolynomial Unit ℤ := fun _ => X () ^ 2 - 1

/-- `μ₂ = Spec ℤ[ζ]/(ζ² - 1)`. -/
abbrev mu2 : Over SZ := aff (Qr muRel)

/-- `T`-points of `μ₂` are the square roots of unity of `Γ(T, ⊤)`. -/
def muEquiv (T : Over SZ) : (T ⟶ mu2) ≃ rootsOfUnity 2 Γ(T.left, ⊤) where
  toFun x := ⟨⟨coord muRel x (), coord muRel x (), by
      have h := coord_rel muRel x (); simp at h; linear_combination h, by
      have h := coord_rel muRel x (); simp at h; linear_combination h⟩, by
    rw [mem_rootsOfUnity]; ext
    have h := coord_rel muRel x (); simp at h; simp; linear_combination h⟩
  invFun u := mkPt muRel (fun _ => ((u : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))) fun _ => by
    have h := congrArg Units.val ((mem_rootsOfUnity 2 (u : Γ(T.left, ⊤)ˣ)).1 u.2)
    simp at h; simp [h]
  left_inv x := pt_ext _ fun _ => by simp [coord_mkPt]
  right_inv u := by ext; simp [coord_mkPt]

/-- The presheaf of groups `T ↦ μ₂(Γ(T, ⊤))`. -/
def muFunctor : (Over SZ)ᵒᵖ ⥤ GrpCat.{0} where
  obj T := GrpCat.of (rootsOfUnity 2 Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (restrictRootsOfUnity f.unop.left.appTop.hom 2)
  map_id T := by ext; simp
  map_comp f g := by ext; simp; rfl

/-- `μ₂` represents `T ↦ μ₂(Γ(T, ⊤))`. -/
def muRep : (muFunctor ⋙ forget _).RepresentableBy mu2 where
  homEquiv := muEquiv _
  homEquiv_comp f x := by
    apply Subtype.ext; apply Units.ext
    exact coord_comp muRel f x ()

instance : GrpObj mu2 := GrpObj.ofRepresentableBy mu2 muFunctor muRep

/-- The value `ζ ∈ Γ(T, ⊤)` of a `T`-point of `μ₂`. -/
def zeta {T : Over SZ} (z : T ⟶ mu2) : Γ(T.left, ⊤) := coord muRel z ()

theorem zeta_sq {T : Over SZ} (z : T ⟶ mu2) : zeta z * zeta z = 1 := by
  have h := coord_rel muRel z (); simp at h; rw [zeta]; linear_combination h

theorem zeta_mul {T : Over SZ} (g h : T ⟶ mu2) : zeta (g * h) = zeta g * zeta h := by
  have := congrArg (fun u : rootsOfUnity 2 Γ(T.left, ⊤) => ((u : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)))
    (((yonedaGrpObjIsoOfRepresentableBy mu2 muFunctor muRep).hom.app (op T)).hom.map_mul g h)
  exact this

theorem zeta_one {T : Over SZ} : zeta (1 : T ⟶ mu2) = 1 := by
  have := congrArg (fun u : rootsOfUnity 2 Γ(T.left, ⊤) => ((u : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)))
    (((yonedaGrpObjIsoOfRepresentableBy mu2 muFunctor muRep).hom.app (op T)).hom.map_one)
  exact this

theorem mu2_ext {T : Over SZ} {x y : T ⟶ mu2} (h : zeta x = zeta y) : x = y :=
  pt_ext _ fun _ => h

/-- `s² = -1`. -/
abbrev iRel : Unit → MvPolynomial Unit ℤ := fun _ => X () ^ 2 + 1

/-- `L = Spec ℤ[i]`, the `μ₂`-torsor of square roots of `-1`. -/
abbrev tors : Over SZ := aff (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ))

theorem monic_iPoly : (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ).Monic :=
  Polynomial.monic_X_pow_add_C 1 two_ne_zero

instance : Nontrivial (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ)) :=
  AdjoinRoot.nontrivial _ (by rw [Polynomial.degree_X_pow_add_C two_pos]; decide)

instance : Module.Free ℤ (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ)) :=
  .of_basis (AdjoinRoot.powerBasis' monic_iPoly).basis

/-- The coordinate `s` of a `T`-point of `L`. -/
def sOf {T : Over SZ} (t : T ⟶ tors) : Γ(T.left, ⊤) :=
  (ptEquiv _ T t).hom (AdjoinRoot.root _)

/-- The `T`-point `s` of `L`, for `s² = -1`. -/
def mkTors {T : Over SZ} (s : Γ(T.left, ⊤)) (hs : s ^ 2 + 1 = 0) : T ⟶ tors :=
  (ptEquiv _ T).symm (CommRingCat.ofHom (AdjoinRoot.lift (Int.castRingHom _) s (by simpa using hs)))

theorem sOf_mkTors {T : Over SZ} (s : Γ(T.left, ⊤)) (hs : s ^ 2 + 1 = 0) :
    sOf (mkTors s hs) = s := by
  simp [sOf, mkTors]

theorem sOf_sq {T : Over SZ} (t : T ⟶ tors) : sOf t ^ 2 + 1 = 0 := by
  have h := congrArg (ptEquiv _ T t).hom
    (AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ))
  simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, sOf] using h

theorem tors_ext {T : Over SZ} {x y : T ⟶ tors} (h : sOf x = sOf y) : x = y := by
  apply (ptEquiv _ T).injective
  ext1
  exact congrArg AlgHom.toRingHom (AdjoinRoot.algHom_ext (g₁ := (ptEquiv _ T x).hom.toIntAlgHom)
    (g₂ := (ptEquiv _ T y).hom.toIntAlgHom) h)

theorem sOf_comp {T' T : Over SZ} (f : T' ⟶ T) (x : T ⟶ tors) :
    sOf (f ≫ x) = f.left.appTop.hom (sOf x) := by
  simp [sOf, ptEquiv_comp]

theorem zeta_comp {T' T : Over SZ} (f : T' ⟶ T) (x : T ⟶ mu2) :
    zeta (f ≫ x) = f.left.appTop.hom (zeta x) := coord_comp muRel f x ()

/-- `s ζ`. -/
def torsAct : tors ⊗ mu2 ⟶ tors :=
  mkTors (sOf (fst tors mu2) * zeta (snd tors mu2)) (by
    linear_combination zeta (snd tors mu2) ^ 2 * sOf_sq (fst tors mu2) - zeta_sq (snd tors mu2))

theorem sOf_comp_torsAct {T : Over SZ} (f : T ⟶ tors ⊗ mu2) :
    sOf (f ≫ torsAct) = sOf (f ≫ fst tors mu2) * zeta (f ≫ snd tors mu2) := by
  rw [torsAct, sOf_comp, sOf_mkTors, map_mul, ← sOf_comp, ← zeta_comp]

theorem sOf_lift_torsAct {T : Over SZ} (t : T ⟶ tors) (z : T ⟶ mu2) :
    sOf (lift t z ≫ torsAct) = sOf t * zeta z := by
  rw [sOf_comp_torsAct, lift_fst, lift_snd]

instance torsRightAct : RightActObj mu2 tors where
  act := torsAct
  act_one t := tors_ext (by rw [sOf_lift_torsAct, zeta_one, mul_one])
  act_mul t g h := tors_ext (by
    rw [sOf_lift_torsAct, sOf_lift_torsAct, sOf_lift_torsAct, zeta_mul, mul_assoc])

theorem zeta_mkPt {T : Over SZ} (v : Unit → Γ(T.left, ⊤))
    (hv : ∀ j, eval₂ (Int.castRingHom _) v (muRel j) = 0) : zeta (mkPt muRel v hv) = v () := by
  rw [zeta, coord_mkPt]

/-- The inverse of the shear: `(s, s') ↦ (s, -s s')`. -/
def shearInv : tors ⊗ tors ⟶ tors ⊗ mu2 :=
  lift (fst tors tors) (mkPt muRel (fun _ => -(sOf (fst tors tors) * sOf (snd tors tors)))
    fun _ => by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      linear_combination sOf (snd tors tors) ^ 2 * sOf_sq (fst tors tors) -
        sOf_sq (snd tors tors))

theorem zeta_comp_shearInv_snd {T : Over SZ} (f : T ⟶ tors ⊗ tors) :
    zeta (f ≫ shearInv ≫ snd tors mu2) =
      -(sOf (f ≫ fst tors tors) * sOf (f ≫ snd tors tors)) := by
  rw [shearInv, lift_snd, zeta_comp, zeta_mkPt, map_neg, map_mul, ← sOf_comp, ← sOf_comp]

theorem isTorsor_tors : IsTorsor mu2 tors where
  isIso_shear := by
    refine ⟨⟨shearInv, ?_, ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp [shearInv]
      · apply mu2_ext
        rw [Category.assoc, zeta_comp_shearInv_snd, lift_fst, lift_snd, Category.id_comp]
        change -(sOf (fst tors mu2) * sOf (𝟙 _ ≫ torsAct)) = _
        rw [sOf_comp_torsAct, Category.id_comp, Category.id_comp]
        linear_combination (-zeta (snd tors mu2)) * sOf_sq (fst tors mu2)
    · apply CartesianMonoidalCategory.hom_ext
      · simp [shearInv]
      · apply tors_ext
        rw [Category.assoc, lift_snd, Category.id_comp]
        change sOf (shearInv ≫ torsAct) = _
        rw [sOf_comp_torsAct, ← Category.id_comp shearInv, Category.assoc, Category.assoc,
          zeta_comp_shearInv_snd]
        simp only [shearInv, Category.id_comp, lift_fst]
        linear_combination (-sOf (snd tors tors)) * sOf_sq (fst tors tors)
  generate_mem_fpqcTopology := by
    rw [fpqcTopology_eq_propQCTopology]
    have hf : Flat tors.hom := by
      change Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ _)))
      rw [Flat.SpecMap_iff]
      exact (RingHom.flat_algebraMap_iff).2 inferInstance
    have : Surjective tors.hom := ⟨by
      change Function.Surjective (Spec.map _).base
      exact PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
    exact Hom.generate_singleton_mem_propQCTopology _ hf

attribute [local instance] isTorsor_tors RightActObj.regular ModObj.regular

/-- `[t, x] ↦ t x`: `L ×^{μ₂} μ₂ = L`. -/
def torsPi : contractedProductPresheaf mu2 tors mu2 ⟶ yoneda.obj tors where
  app U := TypeCat.ofHom (Quot.lift (fun p => lift p.1 p.2 ≫ torsAct) (by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨g, h₁, h₂⟩
    change lift t x ≫ torsAct = lift t' x' ≫ torsAct
    have hs : g • x' = g * x' := rfl
    simp only at h₁ h₂
    rw [h₁, h₂, hs]
    exact RightActObj.act_mul t g x'))
  naturality U V f := by
    ext ⟨x⟩
    exact (comp_lift_assoc _ _ _ _).symm

theorem torsPi_bijective (U : (Over SZ)ᵒᵖ) : Function.Bijective (torsPi.app U) := by
  refine ⟨?_, fun y => ⟨Quot.mk _ (y, 1), RightActObj.act_one y⟩⟩
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  change lift t x ≫ torsAct = lift t' x' ≫ torsAct at h
  refine Quot.sound ⟨x * x'⁻¹, ?_, ?_⟩
  · have e := RightActObj.act_mul (M := mu2) (X := tors) t x x'⁻¹
    change t' = lift t (x * x'⁻¹) ≫ RightActObj.act
    rw [e]
    change t' = lift (lift t x ≫ torsAct) x'⁻¹ ≫ torsAct
    rw [h]
    change t' = lift (lift t' x' ≫ RightActObj.act) x'⁻¹ ≫ RightActObj.act
    rw [← RightActObj.act_mul, mul_inv_cancel, RightActObj.act_one]
  · change x = (x * x'⁻¹) * x'
    rw [inv_mul_cancel_right]

/-- `𝔤_D = L_D ×^{μ₂} μ₂ = L_D`. -/
def torsContracted : ContractedProduct mu2 tors mu2 where
  obj := tors
  π := torsPi
  isLocallyInjective :=
    Presheaf.isLocallyInjective_of_injective _ _ fun U => (torsPi_bijective U).1
  isLocallySurjective :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun U => (torsPi_bijective U).2

/-- `[𝔤_D/G]` for a non-trivial torsor over `Spec ℤ`: `Gm = μ₂ ⊂ 𝔾_m` with the fppf torsor
`L_D = Spec ℤ[i]` (square roots of `-1`, no `ℤ`-point), `𝔤 = μ₂` with `μ₂` acting by multiplication
on both sides, `G = μ₂`. Then `𝔤_D = L_D ×^{μ₂} μ₂ = L_D` (`[t, x] ↦ t x`) is not `𝔤`: it has no
`ℤ`-point. (A non-trivial twist by `𝔾_m` itself needs a base with non-trivial Picard group.) -/
def twistedAdjointQuotientMu2 : TwistedAdjointQuotient mu2 mu2 tors mu2 where
  twist := torsContracted
  rightActObj := torsRightAct
  mk_act t x g := (RightActObj.act_mul (X := tors) t x g).symm

/-- Test (the twist by `L_D`): no object of `[𝔤_D/G]` has a `ℤ`-point on its torsor, since its
orbit map would give a `ℤ`-point `s` of `L_D`, `s² = -1`. The untwisted `[𝔤/G] = [μ₂/μ₂]` has one,
`q(1)`.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
theorem twistedAdjointQuotientMu2_stack_isEmpty_tot (a : twistedAdjointQuotientMu2.Stack) :
    IsEmpty (𝟙_ (Over SZ) ⟶ a.tot) := by
  refine ⟨fun p => ?_⟩
  have h := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom (sOf_sq (p ≫ a.orbit))
  simp only [map_add, map_pow, map_one, map_zero] at h
  nlinarith [sq_nonneg ((Scheme.ΓSpecIso (.of ℤ)).hom.hom (sOf (p ≫ a.orbit)))]

end TwistedModels

/-- `5` is banal for `GL₂`, `q = 3`, `n = 1` (`5 ∤ 2`, `5 ∤ 8`).
Catalogue: nt-def-g-banal-prime. -/
theorem isBanalPrime_gl2_three_one_five : Nat.IsBanalPrime {1, 2} 3 1 5 :=
  ⟨Nat.prime_five, by decide, by decide⟩

/-- `2` is not banal for `GL₂`, `q = 3`, `n = 1` (`2 ∣ 3 - 1`).
Catalogue: nt-def-g-banal-prime. -/
theorem not_isBanalPrime_gl2_three_one_two : ¬ Nat.IsBanalPrime {1, 2} 3 1 2 :=
  fun h => h.2.2 1 (by simp) (by decide)

/-- The degree `n` matters: `5` is not banal for `GL₂`, `q = 3`, `n = 2` (`5 ∣ 3⁴ - 1`).
Catalogue: nt-def-g-banal-prime. -/
theorem not_isBanalPrime_gl2_three_two_five : ¬ Nat.IsBanalPrime {1, 2} 3 2 5 :=
  fun h => h.2.2 2 (by simp) (by decide)

/-- Non-instance: `ℓ = p` is never banal. `3 = p` for `q = 3` is not banal for `GL₂`, `n = 1`,
although `3` is prime and divides neither `3 - 1 = 2` nor `3² - 1 = 8` (FS, DHKM: `ℓ ≠ p`).
Catalogue: nt-def-g-banal-prime. -/
theorem not_isBanalPrime_gl2_three_one_three : ¬ Nat.IsBanalPrime {1, 2} 3 1 3 :=
  fun h => h.2.1 (dvd_refl 3)

/-- Non-instance: `9` divides neither `2` nor `8` but is not prime, so it is not banal.
Catalogue: nt-def-g-banal-prime. -/
theorem not_isBanalPrime_nine : ¬ Nat.IsBanalPrime {1, 2} 3 1 9 :=
  fun h => by
    rcases h.1.eq_one_or_self_of_dvd 3 (by decide) with h3 | h3 <;> omega

end SingularSupportParameterSanity

end
