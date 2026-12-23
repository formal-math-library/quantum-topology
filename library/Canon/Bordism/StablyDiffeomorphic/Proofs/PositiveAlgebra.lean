/-
The algebra of a pair of pants in a field theory.
-/
import Canon.Bordism.Dual
import Canon.Bordism.Monoidal
import Canon.Bordism.UnitaryTQFT.Positive
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum
import Canon.Lemmas.Bordism.MonoidalApply
import Canon.Lemmas.Bordism.TQFT
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite

/-!
# The algebra of a pair of pants in a field theory

A unit and a product `Y ⊔ Y → Y` in the bordism category which is commutative and invariant under
the cyclic permutation of three legs give a commutative algebra in every theory, a Frobenius algebra
when the product is related to its reverse by the Frobenius relation.  When the theory is unitary
with positive definite forms the product after the coproduct is injective, so the algebra is
separable, hence reduced and semisimple.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.isSemisimpleRing_of_separating`: a finite commutative
  algebra with a central element whose product is not a zero divisor is semisimple.
* `BordismB.HandleCalculus.RoundAlgebra.exists_commAlgebra`: the algebra of a theory.
* `BordismB.HandleCalculus.RoundAlgebra.exists_semisimpleAlgebra`: the algebra of a positive
  unitary theory.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- **A finite commutative algebra with a separating element is semisimple.** -/
theorem isSemisimpleRing_of_separating {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [Module.Finite k R] (e : R ⊗[k] R) (hc : ∀ a : R, (a ⊗ₜ[k] 1) * e = (1 ⊗ₜ[k] a) * e)
    (hi : ∀ a : R, a * Algebra.TensorProduct.lmul' k e = 0 → a = 0) : IsSemisimpleRing R := by
  set c := Algebra.TensorProduct.lmul' k e with hdef
  have hinj : Function.Injective (LinearMap.mulRight k c) :=
    (injective_iff_map_eq_zero _).2 fun a ha => hi a ha
  obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.1 hinj 1
  rw [LinearMap.mulRight_apply] at hd
  have hu : Algebra.FormallyUnramified k R := by
    refine Algebra.FormallyUnramified.iff_exists_tensorProduct.2
      ⟨(d ⊗ₜ[k] 1) * e, fun a => ?_, ?_⟩
    · rw [sub_mul, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, sub_eq_zero,
        show (d ⊗ₜ[k] a : R ⊗[k] R) = (d ⊗ₜ[k] 1) * (1 ⊗ₜ[k] a) by simp,
        show ((a * d) ⊗ₜ[k] 1 : R ⊗[k] R) = (d ⊗ₜ[k] 1) * (a ⊗ₜ[k] 1) by simp [mul_comm],
        mul_assoc, mul_assoc, hc]
    · rw [map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
      exact hd
  have : IsArtinianRing R := isArtinian_of_tower k inferInstance
  have : IsReduced R := Algebra.FormallyUnramified.isReduced_of_field k R
  exact IsArtinianRing.isSemisimpleRing_of_isReduced R

variable {m : ℕ} {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))
  {Y : ClosedOrientedManifold m} (w : 𝟙_ (ClosedOrientedManifold m) ⟶ Y) (p : Y ⊗ Y ⟶ Y)

/-- The comparison map on pairs. -/
def pair : Z.obj Y ⊗[k] Z.obj Y →ₗ[k] Z.obj (Y ⊗ Y) :=
  (μ Z.toFunctor Y Y).hom

/-- The product of a morphism `Y ⊔ Y → Y` in a theory. -/
def product : Z.obj Y →ₗ[k] Z.obj Y →ₗ[k] Z.obj Y :=
  (TensorProduct.mk k (Z.obj Y) (Z.obj Y)).compr₂ ((Z.map p).hom ∘ₗ pair Z)

/-- The vector of a morphism out of the empty manifold in a theory. -/
def vector : Z.obj Y :=
  (Z.map w).hom ((ε Z.toFunctor).hom (1 : k))

/-- The comparison map on pairs is bijective. -/
theorem bijective_pair : Function.Bijective (pair Z (Y := Y)) := by
  have := Z.isIso_μ Y Y
  exact ConcreteCategory.bijective_of_isIso (μ Z.toFunctor Y Y)

/-- A composite of a theory on elements. -/
theorem map_comp_apply {A B C : ClosedOrientedManifold m} (f : A ⟶ B) (g : B ⟶ C) (x : Z.obj A) :
    (Z.map (f ≫ g)).hom x = (Z.map g).hom ((Z.map f).hom x) :=
  congrArg (fun φ : Z.obj A ⟶ Z.obj C => φ.hom x) (Z.toFunctor.map_comp f g)

/-- The value of an inverse undoes the value. -/
theorem map_inv_apply {A B : ClosedOrientedManifold m} (e : A ≅ B) {x : Z.obj A} {y : Z.obj B}
    (h : (Z.map e.hom).hom x = y) : (Z.map e.inv).hom y = x := by
  rw [← h, ← map_comp_apply, e.hom_inv_id]
  exact congrArg (fun φ : Z.obj A ⟶ Z.obj A => φ.hom x) (Z.toFunctor.map_id A)

/-- A morphism with the identity adjoined on the right acts on the first factor. -/
theorem map_whiskerRight_pair {A B : ClosedOrientedManifold m} (f : A ⟶ B) (a : Z.obj A)
    (b : Z.obj Y) :
    (Z.map (f ▷ Y)).hom ((μ Z.toFunctor A Y).hom (a ⊗ₜ[k] b)) =
      (μ Z.toFunctor B Y).hom ((Z.map f).hom a ⊗ₜ[k] b) :=
  (TQFT.map_tensorHom_μ_apply Z f (𝟙 Y) a b).trans
    (congrArg (fun t => (μ Z.toFunctor B Y).hom ((Z.map f).hom a ⊗ₜ[k] t))
      (congrArg (fun φ : Z.obj Y ⟶ Z.obj Y => φ.hom b) (Z.toFunctor.map_id Y)))

/-- The unit law. -/
theorem product_vector_left (hunit : w ▷ Y ≫ p = (λ_ Y).hom) (b : Z.obj Y) :
    product Z p (vector Z w) b = b := by
  have h := congrArg (fun f => (Z.map f).hom
    ((μ Z.toFunctor (𝟙_ (ClosedOrientedManifold m)) Y).hom
      ((ε Z.toFunctor).hom (1 : k) ⊗ₜ[k] b))) hunit
  simp only [map_comp_apply, map_whiskerRight_pair] at h
  refine h.trans ?_
  rw [← TQFT.map_leftUnitor_inv_apply Z b, ← map_comp_apply, Iso.inv_hom_id]
  exact congrArg (fun φ : Z.obj Y ⟶ Z.obj Y => φ.hom b) (Z.toFunctor.map_id Y)

/-- Commutativity. -/
theorem product_comm (hcomm : (β_ Y Y).hom ≫ p = p) (a b : Z.obj Y) :
    product Z p a b = product Z p b a := by
  have h := congrArg (fun f => (Z.map f).hom ((μ Z.toFunctor Y Y).hom (a ⊗ₜ[k] b))) hcomm
  simp only [map_comp_apply, TQFT.map_braiding_μ_apply] at h
  exact h.symm

/-- The cyclic law. -/
theorem product_rotate
    (hrot : ((β_ (Y ⊗ Y) Y).hom ≫ (α_ Y Y Y).inv) ≫ p ▷ Y ≫ p = p ▷ Y ≫ p) (a b c : Z.obj Y) :
    product Z p (product Z p c a) b = product Z p (product Z p a b) c := by
  have h := congrArg (fun f => (Z.map f).hom ((μ Z.toFunctor (Y ⊗ Y) Y).hom
    ((μ Z.toFunctor Y Y).hom (a ⊗ₜ[k] b) ⊗ₜ[k] c))) hrot
  simp only [map_comp_apply, TQFT.map_braiding_μ_apply,
    map_inv_apply Z (α_ Y Y Y) (TQFT.map_associator_μ_apply Z c a b),
    map_whiskerRight_pair] at h
  exact h

section Algebra

variable (hunit : w ▷ Y ≫ p = (λ_ Y).hom) (hcomm : (β_ Y Y).hom ≫ p = p)
  (hrot : ((β_ (Y ⊗ Y) Y).hom ≫ (α_ Y Y Y).inv) ≫ p ▷ Y ≫ p = p ▷ Y ≫ p)

/-- A product with a unit which is commutative and invariant under the cyclic permutation of three
legs makes the value of a theory a commutative ring. -/
abbrev commRing : CommRing (Z.obj Y) :=
  { (inferInstance : AddCommGroup (Z.obj Y)) with
    mul := fun a b => product Z p a b
    one := vector Z w
    left_distrib := fun a b c => map_add (product Z p a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (product Z p) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (product Z p) a
    mul_zero := fun a => map_zero (product Z p a)
    mul_assoc := fun a b c =>
      (product_rotate Z p hrot b c a).trans (product_comm Z p hcomm (product Z p b c) a)
    one_mul := product_vector_left Z w p hunit
    mul_one := fun a => (product_comm Z p hcomm a _).trans (product_vector_left Z w p hunit a)
    mul_comm := product_comm Z p hcomm }

/-- The value of a theory with such a product is an algebra. -/
abbrev algebra : letI := commRing Z w p hunit hcomm hrot; Algebra k (Z.obj Y) :=
  letI := commRing Z w p hunit hcomm hrot
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (product Z p) r a b)
    fun r a b => map_smul (product Z p a) r b

include hunit hcomm hrot in
/-- **The algebra of a pair of pants.**  A unit and a product in the bordism category which is
commutative and invariant under the cyclic permutation of three legs give a commutative algebra in
every theory. -/
theorem exists_commAlgebra :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map w).hom (1 : k)) = 1 ∧
        ∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫ Z.map p).hom (x ⊗ₜ[k] y)) = φ x * φ y :=
  letI := commRing Z w p hunit hcomm hrot
  letI := algebra Z w p hunit hcomm hrot
  ⟨Z.obj Y, inferInstance, inferInstance, LinearEquiv.refl k _, rfl, fun _ _ => rfl⟩

end Algebra

/-- The reversed product is the product with the copairing in one factor. -/
theorem map_reverse_apply (hfrob : ((ρ_ Y).inv ≫ Y ◁ (w ≫ Hom.reverse p)) ≫
      ((α_ Y Y Y).inv ≫ p ▷ Y) = Hom.reverse p)
    {e : Z.obj Y ⊗[k] Z.obj Y}
    (he : pair Z e = (Z.map (Hom.reverse p : Y ⟶ Y ⊗ Y)).hom (vector Z w)) (a : Z.obj Y) :
    (Z.map (Hom.reverse p : Y ⟶ Y ⊗ Y)).hom a =
      pair Z ((product Z p a).rTensor (Z.obj Y) e) := by
  rw [← congrArg (fun f => (Z.map f).hom a) hfrob]
  have h1 : (Z.map (ρ_ Y).inv).hom a = (μ Z.toFunctor Y (𝟙_ (ClosedOrientedManifold m))).hom
      (a ⊗ₜ[k] (ε Z.toFunctor).hom 1) :=
    map_inv_apply Z _ ((TQFT.map_rightUnitor_μ_apply Z a 1).trans (one_smul k a))
  simp only [map_comp_apply, h1, TQFT.map_whiskerLeft_μ_apply]
  rw [show (Z.map (Hom.reverse p : Y ⟶ Y ⊗ Y)).hom ((Z.map w).hom ((ε Z.toFunctor).hom 1)) =
    pair Z e from he.symm]
  clear he
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.rTensor_tmul]
    refine (congrArg (Z.map (p ▷ Y)).hom
      (map_inv_apply Z (α_ Y Y Y) (TQFT.map_associator_μ_apply Z a x y))).trans ?_
    exact map_whiskerRight_pair Z p _ y
  | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]

end HandleCalculus.RoundAlgebra

namespace HandleCalculus.RoundAlgebra

open BordismB.Hom in
/-- The reverse of a commutative product is a cocommutative coproduct. -/
private theorem reverse_comp_braiding_aux {m : ℕ} {S : ClosedOrientedManifold m} {q : S ⊗ S ⟶ S}
    (h : (β_ S S).hom ≫ q = q) :
    (Hom.reverse q : S ⟶ S ⊗ S) ≫ (β_ S S).hom = Hom.reverse q := by
  have h' := congrArg Hom.reverse h
  rw [reverse_comp_eq, reverse_braiding_hom] at h'
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h'
  exact h'

variable {m : ℕ} (Z : TQFT m (ModuleCat.{0} ℂ)) {Y : ClosedOrientedManifold m}
  {w : 𝟙_ (ClosedOrientedManifold m) ⟶ Y} {p : Y ⊗ Y ⟶ Y}

/-- **The algebra of a positive unitary theory is semisimple.** -/
theorem exists_semisimpleAlgebra {h : ∀ S : ClosedOrientedManifold m,
      Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
    (hu : Z.IsPositiveUnitary h)
    (hunit : w ▷ Y ≫ p = (λ_ Y).hom) (hcomm : (β_ Y Y).hom ≫ p = p)
    (hrot : ((β_ (Y ⊗ Y) Y).hom ≫ (α_ Y Y Y).inv) ≫ p ▷ Y ≫ p = p ▷ Y ≫ p)
    (hfrob : ((ρ_ Y).inv ≫ Y ◁ (w ≫ Hom.reverse p)) ≫ ((α_ Y Y Y).inv ≫ p ▷ Y) =
      Hom.reverse p) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (φ : Z.obj Y ≃ₗ[ℂ] R),
      φ ((ε Z.toFunctor ≫ Z.map w).hom (1 : ℂ)) = 1 ∧
        (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫ Z.map p).hom (x ⊗ₜ[ℂ] y)) = φ x * φ y) ∧
        IsSemisimpleRing R := by
  have hone : ∀ b : Z.obj Y, product Z p (vector Z w) b = b := product_vector_left Z w p hunit
  let iR : CommRing (Z.obj Y) := commRing Z w p hunit hcomm hrot
  let iA : Algebra ℂ (Z.obj Y) := algebra Z w p hunit hcomm hrot
  refine ⟨Z.obj Y, iR, iA, LinearEquiv.refl ℂ _, rfl, fun x y => rfl, ?_⟩
  obtain ⟨e, he⟩ := (bijective_pair Z (Y := Y)).2
    ((Z.map (Hom.reverse p : Y ⟶ Y ⊗ Y)).hom (vector Z w))
  have hrev := map_reverse_apply Z w p hfrob he
  have hmul : ∀ (a : Z.obj Y) (t : Z.obj Y ⊗[ℂ] Z.obj Y),
      (product Z p a).rTensor (Z.obj Y) t = (a ⊗ₜ[ℂ] (1 : Z.obj Y)) * t := fun a t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add u v hu hv => rw [map_add, hu, hv, mul_add]
  have hswap : ∀ t : Z.obj Y ⊗[ℂ] Z.obj Y,
      pair Z (Algebra.TensorProduct.comm ℂ (Z.obj Y) (Z.obj Y) t) =
        (Z.map (β_ Y Y).hom).hom (pair Z t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.comm_tmul]
      exact (TQFT.map_braiding_μ_apply Z x y).symm
    | add u v hu hv => simp only [map_add, hu, hv]
  have hsym : ∀ a : Z.obj Y, Algebra.TensorProduct.comm ℂ (Z.obj Y) (Z.obj Y)
      ((a ⊗ₜ[ℂ] (1 : Z.obj Y)) * e) = (a ⊗ₜ[ℂ] (1 : Z.obj Y)) * e := fun a => by
    refine (bijective_pair Z (Y := Y)).1 ?_
    rw [hswap, ← hmul, ← hrev, ← map_comp_apply, reverse_comp_braiding_aux hcomm]
  have hcent : ∀ a : Z.obj Y,
      (a ⊗ₜ[ℂ] (1 : Z.obj Y)) * e = ((1 : Z.obj Y) ⊗ₜ[ℂ] a) * e := fun a => by
    have h1 := hsym 1
    rw [← Algebra.TensorProduct.one_def, one_mul] at h1
    rw [← hsym a, map_mul, h1, Algebra.TensorProduct.comm_tmul]
  have hlm : ∀ t : Z.obj Y ⊗[ℂ] Z.obj Y,
      Algebra.TensorProduct.lmul' ℂ t = (Z.map p).hom (pair Z t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.lmul'_apply_tmul]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  have : Module.Finite ℂ (Z.obj Y) := TQFT.finite_obj Z Y
  refine isSemisimpleRing_of_separating e hcent fun a ha => ?_
  set t : Z.obj (Y ⊗ Y) := (Z.map (Hom.reverse p : Y ⟶ Y ⊗ Y)).hom a with ht
  have h0 : (Z.map p).hom t = 0 := by
    rw [ht, hrev a, ← hlm, hmul, map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    exact ha
  have ht0 : t = 0 := by
    by_contra hne
    have h1 := hu.re_pos _ t hne
    have h2 : h Y ((Z.map p).hom t) a = h (Y ⊗ Y) t t := hu.map_reverse p t a
    rw [h0, LinearMap.map_zero₂] at h2
    rw [← h2, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  by_contra hne
  have h1 := hu.re_pos Y a hne
  have h2 : h Y ((Z.map p).hom (pair Z (vector Z w ⊗ₜ[ℂ] a))) a =
      h (Y ⊗ Y) (pair Z (vector Z w ⊗ₜ[ℂ] a)) t := hu.map_reverse p _ a
  rw [ht0, map_zero, show (Z.map p).hom (pair Z (vector Z w ⊗ₜ[ℂ] a)) = a from hone a] at h2
  rw [h2, Complex.zero_re] at h1
  exact lt_irrefl _ h1

end HandleCalculus.RoundAlgebra

end BordismB
