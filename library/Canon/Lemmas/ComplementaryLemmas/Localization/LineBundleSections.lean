import Canon.Lemmas.ComplementaryLemmas.Localization.EquivariantOperators
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subquotient

/-!
# Sections of line bundles on a homogeneous space

Let `G` be an affine group, given by its regular functions, and `B` a subgroup. Compatible actions
of the differential operators on `G` and of `B` on a vector space make it a module over the
equivariant operators. The main example are the sections of the line bundle on `G/B` of a character
of `B`: they are the regular functions on `G`, on which `B` acts by right translation and by the
character.

## Main definitions and results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `ofActions`: the module of compatible actions.
* `lineBundle`: the line bundle of a character.
* `isAlgebraic_lineBundle`: the derivative of the action of `B` on its sections.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

section OfActions

variable {V : Type u} [AddCommGroup V] [Module k V] (f : S.Operators →ₐ[k] Module.End k V)
  (ρ : Representation k B V) (h : ∀ b P, f (b • P) * ρ b = ρ b * f P)

/-- The module over the equivariant operators that is given by compatible actions of the
differential operators and of `B`. -/
def ofActions : ModuleCat.{u} (S.EquivariantOperators B) :=
  (ModuleCat.restrictScalars (SkewMonoidAlgebra.liftNCRingHom (f : S.Operators →+* Module.End k V) ρ
    (h _ _))).obj (.of (Module.End k V) V)

theorem liftNC_ofOperator_mul_ofGroup (P : S.Operators) (b : B) :
    SkewMonoidAlgebra.liftNCRingHom (f : S.Operators →+* Module.End k V) ρ (h _ _)
      (SkewMonoidAlgebra.single b P) = f P * ρ b :=
  SkewMonoidAlgebra.liftNC_single _ _ b P

/-- A vector as an element of the module. -/
def toOfActions : V ≃ₗ[k] ofActions f ρ h where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    have e := liftNC_ofOperator_mul_ofGroup f ρ h (algebraMap k _ c) 1
    rw [AlgHom.commutes, map_one, mul_one] at e
    exact (LinearMap.congr_fun e x).symm

theorem translation_ofActions (b : B) (x : V) :
    translation (ofActions f ρ h) b (toOfActions f ρ h x) = toOfActions f ρ h (ρ b x) := by
  have e := liftNC_ofOperator_mul_ofGroup f ρ h 1 b
  rw [map_one, one_mul] at e
  exact LinearMap.congr_fun e x

theorem operator_ofActions (P : S.Operators) (x : V) :
    operator (ofActions f ρ h) P (toOfActions f ρ h x) = toOfActions f ρ h (f P x) := by
  have e := liftNC_ofOperator_mul_ofGroup f ρ h P 1
  rw [map_one, mul_one] at e
  exact LinearMap.congr_fun e x

/-- The action of `B` on the module of compatible actions is algebraic with a given derivative if
the action that it is made from is so. -/
theorem isAlgebraic_ofActions_iff {χ : Module.Dual k (PointDerivation k (S.restrict B).Ring)} :
    (S.restrict B).IsAlgebraic (translation (ofActions f ρ h)) (fun η ↦
      operator (ofActions f ρ h) (S.rightField B η) + χ η • (1 : Module.End k (ofActions f ρ h))) ↔
      (S.restrict B).IsAlgebraic ρ fun η ↦ f (S.rightField B η) + χ η • (1 : Module.End k V) := by
  have hρ (b : B) (x : V) := (translation_ofActions f ρ h b x).symm
  have hf (η : PointDerivation k (S.restrict B).Ring) (x : V) :
      toOfActions f ρ h ((f (S.rightField B η) + χ η • (1 : Module.End k V)) x) =
        (operator (ofActions f ρ h) (S.rightField B η) + χ η • 1 : Module.End k (ofActions f ρ h))
          (toOfActions f ρ h x) := by
    rw [LinearMap.add_apply, map_add, LinearMap.add_apply, operator_ofActions, LinearMap.smul_apply,
      map_smul]
    rfl
  let e := toOfActions f ρ h
  exact ⟨fun H ↦ IsAlgebraic.of_injective H e.toLinearMap e.injective hρ hf,
    fun H ↦ IsAlgebraic.of_surjective H e.toLinearMap e.surjective hρ hf⟩

end OfActions

variable (S) (ν : B →* kˣ)

/-- The right translation of functions by the elements of `B`, times a character. -/
def twistedTranslation : Representation k B S.Ring where
  toFun b := (ν b : k) • (S.rightTranslation b).toLinearMap
  map_one' := by
    rw [map_one, Units.val_one, one_smul, OneMemClass.coe_one, map_one]
    rfl
  map_mul' b b' := by
    rw [map_mul, Units.val_mul, Subgroup.coe_mul, map_mul]
    ext f
    simp [mul_smul, smul_comm (ν b' : k)]

/-- The line bundle on `G/B` of the character `ν`: its sections on `G` are the regular functions,
and `b` acts by the right translation times `ν(b)`. -/
def lineBundle : ModuleCat.{u} (S.EquivariantOperators B) :=
  ofActions (Algebra.diffOp k S.Ring).val (twistedTranslation S ν) fun b P ↦ by
    ext f
    change S.rightTranslation b (P.1 ((S.rightTranslation b).symm
      ((ν b : k) • S.rightTranslation b f))) = (ν b : k) • S.rightTranslation b (P.1 f)
    rw [map_smul, AlgEquiv.symm_apply_apply, map_smul, map_smul]

/-- The derivative at the unit of a regular character of `B`. -/
def characterDerivative (hν : (fun b ↦ (ν b : k)) ∈ (S.restrict B).toSubalgebra) :
    Module.Dual k (PointDerivation k (S.restrict B).Ring) :=
  (PointDerivation.toForm k (S.restrict B).Ring).flip ⟨_, hν⟩

/-- The derivative of the action of `B` on the sections of the line bundle of a character is the sum
of the vector fields of the translations and the derivative of the character. -/
theorem isAlgebraic_lineBundle (hν : (fun b ↦ (ν b : k)) ∈ (S.restrict B).toSubalgebra) :
    (S.restrict B).IsAlgebraic (translation (lineBundle S ν)) fun η ↦
      operator (lineBundle S ν) (S.rightField B η) +
        characterDerivative S ν hν η • (1 : Module.End k (lineBundle S ν)) := by
  refine (isAlgebraic_ofActions_iff _ _ _).2 (isAlgebraic_iff_forall_exists_sum.2 fun f ↦ ?_)
  obtain ⟨n, a, c, h⟩ := exists_eq_sum_tmul (Coalgebra.comul (R := k) f)
  have key (y x : G) : S.eval (y * x) f = ∑ i, S.eval y (a i) * S.eval x (c i) := by
    rw [← eval₂_comul, h, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ eval₂_tmul ..
  let r : S.Ring →ₐ[k] (S.restrict B).Ring := comap B.subtype (comp_subtype_mem S B)
  let ν' : (S.restrict B).Ring := ⟨_, hν⟩
  refine ⟨n, fun i ↦ ν' * r (c i), a, fun b ↦ Ring.ext fun y ↦ ?_, fun η ↦ ?_⟩
  · refine (map_smul (S.eval y) (ν b : k) (S.rightTranslation b f)).trans ?_
    refine (congrArg ((ν b : k) • ·) (key y b)).trans ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_mul, smul_eq_mul, smul_eq_mul, mul_comm (S.eval y _), ← mul_assoc]
    rfl
  · have e1 : ((Algebra.diffOp k S.Ring).val (S.rightField B η)) f =
        ∑ i, PointDerivation.toForm k _ η (r (c i)) • a i := by
      change TensorProduct.rid k S.Ring ((PointDerivation.toForm k S.Ring
        (subgroupDifferential S B η)).lTensor S.Ring (Coalgebra.comul f)) = _
      rw [h, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        rfl
    have e2 : f = ∑ i, S.eval 1 (c i) • a i := Ring.ext fun y ↦ by
      rw [← mul_one y, key, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_one, mul_comm]
    have e3 (i : Fin n) : PointDerivation.toForm k _ η (ν' * r (c i)) =
        PointDerivation.toForm k _ η (r (c i)) + characterDerivative S ν hν η * S.eval 1 (c i) := by
      have h1 : Coalgebra.counit (R := k) ν' = 1 :=
        congrArg Units.val (map_one ν)
      rw [PointDerivation.toForm_mul, h1, one_mul]
      rfl
    refine (congrArg₂ (· + ·) e1 (congrArg (characterDerivative S ν hν η • ·) e2)).trans ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [e3, add_smul, mul_smul]

end ComplementaryLemmas.RegularFunctions
