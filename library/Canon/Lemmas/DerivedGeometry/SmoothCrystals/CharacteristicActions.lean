import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CoefficientsPullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicPrimes
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Covectors of modules over the operators on which an algebra acts

Let an algebra `A` act on a module over the differential operators of a smooth algebra `R` with
coordinates.  The module has covectors at the points of `A ⊗ R`, and along smooth maps those of the
inverse image are the pullbacks.

## Main definitions and results

* `DerivedGeometry.CoordinateSystem.IsCharacteristic`: the covectors.
* `DerivedGeometry.CoordinateSystem.isCharacteristic_of_exact`: exact sequences.
* `DerivedGeometry.CoordinateSystem.exists_isCharacteristic`: modules that are not zero.
* `DerivedGeometry.CoordinateSystem.isCharacteristic_inverseImage_iff`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ModuleCat

namespace ModuleCat

variable {k D A : Type*} [Field k] [Ring D] [Algebra k D] [CommRing A] [Algebra k A]
  {M : ModuleCat D} (α : A →ₐ[k] End M)

/-- The module over an algebra that acts on a module by endomorphisms. -/
abbrev actionModule : Module A M :=
  Module.compHom M ((endRingEquiv M).toRingHom.comp α.toRingHom)

theorem isScalarTower_actionModule :
    letI := actionModule α
    IsScalarTower k A M :=
  letI := actionModule α
  ⟨fun r a x => congrArg (fun f : End M => f.hom x) (map_smul α r a)⟩

theorem smulCommClass_actionModule :
    letI := actionModule α
    SMulCommClass A D M :=
  letI := actionModule α
  ⟨fun a d x => (α a).hom.map_smul d x⟩

end ModuleCat

attribute [local instance] TensorProduct.Algebra.module in
/-- Linear maps that commute with the action of an algebra are linear over the tensor product. -/
theorem LinearMap.map_tensor_smul {k A D M N : Type*} [CommRing k] [CommRing A] [Ring D]
    [Algebra k A] [Algebra k D] [AddCommGroup M] [Module k M] [Module A M] [Module D M]
    [IsScalarTower k A M] [IsScalarTower k D M] [SMulCommClass A D M] [AddCommGroup N] [Module k N]
    [Module A N] [Module D N] [IsScalarTower k A N] [IsScalarTower k D N] [SMulCommClass A D N]
    (f : M →ₗ[D] N) (hf : ∀ (a : A) x, f (a • x) = a • f x) (r : A ⊗[k] D) (x : M) :
    f (r • x) = r • f x := by
  induction r with
  | zero => simp
  | add r r' hr hr' => rw [add_smul, map_add, hr, hr', add_smul]
  | tmul a d =>
    refine (congrArg f (TensorProduct.Algebra.smul_def (R := k) a d x)).trans ?_
    rw [hf, map_smul]
    exact (TensorProduct.Algebra.smul_def (R := k) a d (f x)).symm

namespace DerivedGeometry.CoordinateSystem

attribute [local instance] TensorProduct.Algebra.module

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] {n : ℕ} (c : CoordinateSystem k R (Fin n))

omit [Algebra.Smooth k R] in
theorem differentialFrame_coeff_algebraMap (a : k) :
    c.differentialFrame.coeff (algebraMap k R a) = algebraMap k (differentialOperators k R) a :=
  (mulOperator (k := k) (A := R)).commutes a

/-- A covector at a point belongs to the characteristic variety of a module over the operators on
which an algebra acts. -/
def IsCharacteristic {M : ModuleCat.{u} (differentialOperators k R)} (α : A →ₐ[k] End M)
    {K : Type*} [CommRing K] [IsDomain K] (q : A ⊗[k] R →+* K) (η : Fin n → K) : Prop :=
  letI := ModuleCat.actionModule α
  haveI := ModuleCat.isScalarTower_actionModule α
  haveI := ModuleCat.smulCommClass_actionModule α
  (c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap A).IsCharacteristic M
    q η

omit [Algebra.Smooth k R] in
/-- Covectors may be extended to larger domains. -/
theorem isCharacteristic_comp_iff {M : ModuleCat.{u} (differentialOperators k R)}
    (α : A →ₐ[k] End M) {K L : Type*} [CommRing K] [IsDomain K] [CommRing L] [IsDomain L]
    {τ : K →+* L} (hτ : Function.Injective τ) (q : A ⊗[k] R →+* K) (η : Fin n → K) :
    c.IsCharacteristic α (τ.comp q) (τ ∘ η) ↔ c.IsCharacteristic α q η := by
  have h : PrimeSpectrum.comap (MvPolynomial.eval₂Hom (τ.comp q) (τ ∘ η)) ⊥ =
      PrimeSpectrum.comap (MvPolynomial.eval₂Hom q η) ⊥ := by
    have h₁ : MvPolynomial.eval₂Hom (τ.comp q) (τ ∘ η) = τ.comp (MvPolynomial.eval₂Hom q η) := by
      ext <;> simp
    rw [h₁]
    exact PrimeSpectrum.ext (RingHom.ker_comp_of_injective _ hτ)
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap A
  exact iff_of_eq (congrArg (· ∈ Φ.characteristicPrimes M) h)

/-- **Exact sequences** of modules on which an algebra acts: the covectors of the middle term. -/
theorem isCharacteristic_of_exact [IsNoetherianRing A]
    {S : ShortComplex (ModuleCat.{u} (differentialOperators k R))}
    (hS : S.Exact) {α₁ : A →ₐ[k] End S.X₁} {α₂ : A →ₐ[k] End S.X₂} {α₃ : A →ₐ[k] End S.X₃}
    (hf : ∀ a, α₁ a ≫ S.f = S.f ≫ α₂ a) (hg : ∀ a, α₂ a ≫ S.g = S.g ≫ α₃ a) {K : Type*}
    [CommRing K] [IsDomain K] {q : A ⊗[k] R →+* K} {η : Fin n → K}
    (h : c.IsCharacteristic α₂ q η) : c.IsCharacteristic α₁ q η ∨ c.IsCharacteristic α₃ q η := by
  let _ := ModuleCat.actionModule α₁
  have := ModuleCat.isScalarTower_actionModule α₁
  have := ModuleCat.smulCommClass_actionModule α₁
  let _ := ModuleCat.actionModule α₂
  have := ModuleCat.isScalarTower_actionModule α₂
  have := ModuleCat.smulCommClass_actionModule α₂
  let _ := ModuleCat.actionModule α₃
  have := ModuleCat.isScalarTower_actionModule α₃
  have := ModuleCat.smulCommClass_actionModule α₃
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing A _
  let f : S.X₁ →ₗ[A ⊗[k] differentialOperators k R] S.X₂ :=
    { S.f.hom with
      map_smul' := S.f.hom.map_tensor_smul fun a x => ConcreteCategory.congr_hom (hf a) x }
  let g : S.X₂ →ₗ[A ⊗[k] differentialOperators k R] S.X₃ :=
    { S.g.hom with
      map_smul' := S.g.hom.map_tensor_smul fun a x => ConcreteCategory.congr_hom (hg a) x }
  have h' : Function.Exact f g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS
  exact DifferentialFrame.characteristicPrimes_subset_of_exact f g h' h

/-- Isomorphic modules on which an algebra acts have the same covectors. -/
theorem isCharacteristic_congr [IsNoetherianRing A]
    {M N : ModuleCat.{u} (differentialOperators k R)} {α : A →ₐ[k] End M} {β : A →ₐ[k] End N}
    (e : M ≅ N) (he : ∀ a, α a ≫ e.hom = e.hom ≫ β a)
    {K : Type*} [CommRing K] [IsDomain K] {q : A ⊗[k] R →+* K} {η : Fin n → K} :
    c.IsCharacteristic α q η ↔ c.IsCharacteristic β q η := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ := ModuleCat.actionModule β
  have := ModuleCat.isScalarTower_actionModule β
  have := ModuleCat.smulCommClass_actionModule β
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing A _
  let f : M ≃ₗ[A ⊗[k] differentialOperators k R] N :=
    { e.toLinearEquiv with
      map_smul' := e.hom.hom.map_tensor_smul fun a x => ConcreteCategory.congr_hom (he a) x }
  exact iff_of_eq (congrArg (PrimeSpectrum.comap (MvPolynomial.eval₂Hom q η) ⊥ ∈ ·)
    f.characteristicPrimes_eq)

omit [Algebra.Smooth k R] in
open MvPolynomial in
/-- **A module that is not zero has a covector** with values in a field. -/
theorem exists_isCharacteristic {M : ModuleCat.{u} (differentialOperators k R)} [Nontrivial M]
    (α : A →ₐ[k] End M) : ∃ (K : Type u) (_ : Field K) (q : A ⊗[k] R →+* K) (η : Fin n → K),
      c.IsCharacteristic α q η := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap A
  obtain ⟨P, hP⟩ : (Φ.characteristicPrimes M).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, DifferentialFrame.characteristicPrimes_eq_empty_iff]
    exact not_subsingleton M
  let f := algebraMap (MvPolynomial (Fin n) (A ⊗[k] R)) P.asIdeal.ResidueField
  refine ⟨P.asIdeal.ResidueField, inferInstance, f.comp C, fun i => f (X i), ?_⟩
  have hf : eval₂Hom (f.comp C) (fun i => f (X i)) = f := by
    ext <;> simp
  have h : PrimeSpectrum.comap (eval₂Hom (f.comp C) fun i => f (X i)) ⊥ = P := by
    rw [hf]
    exact PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField P.asIdeal)
  exact (congrArg (· ∈ Φ.characteristicPrimes M) h).mpr hP

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

open SmoothCrystals

attribute [local instance] functionsModule

/-- **The covectors of the inverse image along a smooth map** of a module on which an algebra acts
are the pullbacks of those of the module. -/
theorem isCharacteristic_inverseImage_iff [Algebra.Smooth R S] [Algebra.Smooth k S]
    [IsNoetherianRing A] {m : ℕ} (e : CoordinateSystem k S (Fin m))
    {M : ModuleCat.{u} (differentialOperators k R)} {N : ModuleCat.{u} (differentialOperators k S)}
    (α : A →ₐ[k] End M) (β : A →ₐ[k] End N) (i : (inverseImage k R S).obj M ≅ N)
    (h : ∀ a, (inverseImage k R S).map (α a) ≫ i.hom = i.hom ≫ β a) {K : Type*} [CommRing K]
    [IsDomain K] (q : A ⊗[k] S →+* K) (ζ : Fin m → K) :
    e.IsCharacteristic β q ζ ↔ ∃ η : Fin n → K,
      (∀ i, ζ i = ∑ l, q (1 ⊗ₜ e.deriv i (algebraMap R S (c.coord l))) * η l) ∧
        c.IsCharacteristic α (q.comp (Algebra.TensorProduct.map (AlgHom.id k A)
          (IsScalarTower.toAlgHom k R S)).toRingHom) η := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ := ModuleCat.actionModule β
  have := ModuleCat.isScalarTower_actionModule β
  have := ModuleCat.smulCommClass_actionModule β
  have : IsNoetherianRing (A ⊗[k] S) := Algebra.FiniteType.isNoetherianRing A _
  obtain ⟨a, ha⟩ := c.exists_leftInverse_jacobian e
  let _ : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s y => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let iS : (inverseImage k R S).obj M ≃ₗ[S] N :=
    { i.toLinearEquiv with map_smul' := fun s y => i.hom.hom.map_smul (mulOperator s) y }
  have hu (r : R) (x : M) : inverseImageUnit S M (r • x) =
      (mulOperator (algebraMap R S r) : differentialOperators k S) • inverseImageUnit S M x :=
    Eq.trans (TensorProduct.tmul_smul r (1 : S) x) <| Eq.trans
      (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm
      (inducedAction_mulOperator M (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] x)).symm
  let ℓ : M →ₗ[R] N :=
    { i.hom.hom.toAddMonoidHom.comp (inverseImageUnit S M) with
      map_smul' := fun r x => (congrArg i.hom.hom (hu r x)).trans (i.hom.hom.map_smul _ _) }
  have hℓ : IsBaseChange S ℓ := .of_equiv ((inverseImageFunctions M).symm.trans iS) fun x => rfl
  refine DifferentialFrame.isCharacteristic_withCoefficients_pullback_iff (A := A)
    c.differentialFrame_coeff_algebraMap e.differentialFrame_coeff_algebraMap (fun r x => rfl)
    (fun b y => rfl) hℓ (fun b x => ?_) (fun j x => ?_) ha q ζ
  · exact ConcreteCategory.congr_hom (h b) (inverseImageUnit S M x)
  · refine (i.hom.hom.map_smul (e.derivOperator j) (inverseImageUnit S M x)).symm.trans
      ((congrArg i.hom.hom (derivOperator_smul_inverseImageUnit c e M j x)).trans ?_)
    exact (map_sum i.hom.hom _ _).trans (Finset.sum_congr rfl fun l _ => i.hom.hom.map_smul _ _)

end DerivedGeometry.CoordinateSystem

end
