/-
A retraction onto invariant functions and a translation function give a total integral.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Total integrals from retractions

Let `A` be a comodule algebra and `B` an algebra of invariants.  The coaction on the right
factor makes `A ⊗[B] A` a comodule algebra.  An equivariant algebra map `H → A ⊗[B] A` (the
point of the group by which two points with equal invariants differ) and a `B`-linear retraction
`A → B[1/g]` give a total integral on every equivariant localisation of `A` where `g` is a unit.

## Main results

* `RightComodule.IsAlgebraCoaction.rightFactorCoact`: the coaction on the right factor, as a map
  out of `A ⊗ A`.
* `RightComodule.IsAlgebraCoaction.exists_isTotalIntegral_of_retraction`: the integral.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

/-- A linear map that sends the translates of an algebra map by a fixed element to those of
another does so after tensoring. -/
theorem rTensor_mul_map {k H A R S : Type*} [Field k] [CommRing H] [Algebra k H] [CommRing A]
    [Algebra k A] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (E : R →ₗ[k] S)
    (x₀ : R) (y₀ : S) (r : A →ₐ[k] R) (ω : A →ₐ[k] S) (h : ∀ x, E (x₀ * r x) = y₀ * ω x)
    (w : A ⊗[k] H) :
    E.rTensor H ((x₀ ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map r (AlgHom.id k H) w) =
      (y₀ ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map ω (AlgHom.id k H) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [h]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

namespace IsAlgebraCoaction

variable {k H A A' : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) (B : Subalgebra k A)

/-- The left inclusion into `A ⊗[B] A` over the field. -/
abbrev leftFactor : A →ₐ[k] A ⊗[B] A := Algebra.TensorProduct.includeLeft (S := k)

/-- The right inclusion into `A ⊗[B] A` over the field. -/
abbrev rightFactor : A →ₐ[k] A ⊗[B] A := Algebra.TensorProduct.includeRight.restrictScalars k

/-- The two inclusions agree on the base. -/
theorem leftFactor_eq_rightFactor {a : A} (ha : a ∈ B) :
    leftFactor B a = rightFactor B a :=
  ((Algebra.TensorProduct.includeRight : A →ₐ[B] A ⊗[B] A).commutes ⟨a, ha⟩).symm

/-- The projection of the product onto the fibre product over the invariants. -/
def toFibreSquare : A ⊗[k] A →ₐ[k] A ⊗[B] A :=
  Algebra.TensorProduct.productMap (leftFactor B) (rightFactor B)

/-- The coaction on the right factor, read in the fibre product. -/
def rightFactorCoact : A ⊗[k] A →ₐ[k] (A ⊗[B] A) ⊗[k] H :=
  Algebra.TensorProduct.productMap (S := (A ⊗[B] A) ⊗[k] H)
    ((Algebra.TensorProduct.includeLeft : A ⊗[B] A →ₐ[k] (A ⊗[B] A) ⊗[k] H).comp (leftFactor B))
    ((Algebra.TensorProduct.map (rightFactor B) (AlgHom.id k H)).comp hP.algHom)

/-- The coaction on the right factor of a pure tensor. -/
theorem rightFactorCoact_tmul (a a' : A) : hP.rightFactorCoact B (a ⊗ₜ a') =
    (leftFactor B a ⊗ₜ[k] (1 : H)) *
      Algebra.TensorProduct.map (rightFactor B) (AlgHom.id k H) (P.coact a') :=
  rfl

variable (hB : ∀ a ∈ B, P.coact a = a ⊗ₜ 1)

include hP hB in
/-- A retraction onto the invariant functions and an equivariant translation function give a
total integral where the denominator is a unit. -/
theorem exists_isTotalIntegral_of_retraction (θ : H →ₐ[k] A ⊗[B] A)
    (hθ : ∀ h, ∃ z : A ⊗[k] A, toFibreSquare B z = θ h ∧ hP.rightFactorCoact B z =
      Algebra.TensorProduct.map θ (AlgHom.id k H) (comul h))
    {g : B} (ε : A →ₗ[B] Localization.Away g) (hε : ε 1 = 1)
    {Q : RightComodule k H A'} (hQ : Q.IsAlgebraCoaction) (ω : A →ₐ[k] A')
    (hω : P.IsEquivariant Q ω.toLinearMap) (hgu : IsUnit (ω (g : A))) :
    ∃ φ : H →ₗ[k] A', Q.IsTotalIntegral φ := by
  have hωδ : ∀ a, Q.coact (ω a) = Algebra.TensorProduct.map ω (AlgHom.id k H) (P.coact a) :=
    fun a ↦ (hω.apply a).symm
  let : Algebra B A' := (ω.comp B.val).toAlgebra
  have : IsScalarTower k B A' :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((ω.comp B.val).commutes x).symm
  have hBω : ∀ x : B, algebraMap B A' x = ω (x : A) := fun x ↦ rfl
  let ι : Localization.Away g →ₐ[B] A' :=
    IsLocalization.Away.liftAlgHom g (f := Algebra.ofId B A') hgu
  have hι : ∀ z, Q.coact (ι z) = ι z ⊗ₜ 1 := by
    have h : hQ.algHom.comp (ι.restrictScalars k) =
        (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H).comp (ι.restrictScalars k) := by
      apply IsLocalization.algHom_ext (Submonoid.powers g)
      refine AlgHom.ext fun x ↦ ?_
      change Q.coact (ι (algebraMap B _ x)) = ι (algebraMap B _ x) ⊗ₜ[k] (1 : H)
      rw [ι.commutes, hBω, hωδ, hB _ x.2, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact AlgHom.congr_fun h
  let ωB : A →ₐ[B] A' := { toRingHom := ω.toRingHom, commutes' := fun x ↦ (hBω x).symm }
  let E : A ⊗[B] A →ₗ[B] A' := TensorProduct.lift
    ((LinearMap.mul B A').compl₁₂ (ι.toLinearMap ∘ₗ ε) ωB.toLinearMap)
  have hE : ∀ a a', E (a ⊗ₜ a') = ι (ε a) * ω a' := fun a a' ↦ rfl
  have hEδ : ∀ z : A ⊗[k] A, Q.coact (E (toFibreSquare B z)) =
      (E.restrictScalars k).rTensor H (hP.rightFactorCoact B z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' =>
      have hlr : ∀ x, leftFactor B a * rightFactor B x = a ⊗ₜ[B] x := fun x ↦ by simp
      rw [toFibreSquare, Algebra.TensorProduct.productMap_apply_tmul, hlr, hE, hQ.coact_mul, hι,
        hωδ, rightFactorCoact_tmul]
      exact (rTensor_mul_map (E.restrictScalars k) _ _ (rightFactor B) ω
        (fun x ↦ by rw [LinearMap.restrictScalars_apply, hlr, hE]) _).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨E.restrictScalars k ∘ₗ θ.toLinearMap, ?_, ?_⟩
  · refine LinearMap.ext fun h ↦ ?_
    obtain ⟨z, hz, hz'⟩ := hθ h
    have h' := hEδ z
    rw [hz, hz'] at h'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_comp_apply]
    exact h'.symm
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.restrictScalars_apply,
      Algebra.TensorProduct.one_def, hE, hε, map_one, map_one, mul_one]

end IsAlgebraCoaction

end RightComodule
