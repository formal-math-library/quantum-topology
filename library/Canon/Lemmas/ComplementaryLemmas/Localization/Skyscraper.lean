import Canon.Lemmas.ComplementaryLemmas.Localization.LineBundle
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Finite

/-!
# Modules over the differential operators on a finite group

A differential operator on a finite group is the multiplication by a function. So an element of the
group gives a module, on which an operator acts by the value of this function.

## Main definitions and results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `diffOp_apply`: an operator is the multiplication by a function.
* `skyscraper`: the module of an element.
* `eq_one_of_iso_skyscraper`: it is not isomorphic to its translates.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas

/-- A differential operator commutes with idempotent functions. -/
theorem diffOpOrderLT_apply_idempotent {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {e : A}
    (he : e * e = e) {n : ℕ} {P : A →ₗ[k] A} (hP : P ∈ Algebra.diffOpOrderLT (AlgHom.id k A) n)
    (f : A) : P (e * f) = e * P f := by
  induction n generalizing P f with
  | zero =>
    rw [(Submodule.mem_bot _).1 hP]
    simp
  | succ n ih =>
    have h := ih (hP e) f
    simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.id_apply, ← mul_assoc, he] at h
    linear_combination (1 - 2 * e) * h + (P f * (2 * e + 1) - 4 * P (e * f)) * he

theorem diffOp_apply_idempotent {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {e : A}
    (he : e * e = e) (P : Algebra.diffOp k A) (f : A) : P.1 (e * f) = e * P.1 f := by
  refine Submodule.iSup_induction _ (motive := fun P ↦ P (e * f) = e * P f) P.2
    (fun _ _ h ↦ diffOpOrderLT_apply_idempotent he h f) (by simp) fun P Q hP hQ ↦ ?_
  rw [LinearMap.add_apply, hP, hQ, LinearMap.add_apply, mul_add]

namespace RegularFunctions

/-- For the trivial subgroup every module is one over twisted differential operators. -/
theorem isTwisted_bot {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G}
    (χ : Module.Dual k (PointDerivation k (S.restrict ⊥).Ring))
    (M : ModuleCat.{u} (S.EquivariantOperators ⊥)) : S.isTwisted ⊥ χ M := by
  refine isAlgebraic_iff_forall_exists_sum.2 fun x ↦
    ⟨1, fun _ ↦ 1, fun _ ↦ x, fun b ↦ ?_, fun η ↦ ?_⟩
  · rw [Subsingleton.elim b 1, map_one, Fin.sum_univ_one, map_one, one_smul]
    rfl
  · have h : S.rightField ⊥ 0 = 0 := Subtype.ext <| LinearMap.ext fun f ↦ by
      change Published3.invariantDerivation k S.Ring (subgroupDifferential S ⊥ 0) f = 0
      rw [map_zero, map_zero, Derivation.zero_apply]
    have h0 : operator M (0 : S.Operators) = 0 := by rw [operator, map_zero, map_zero]
    rw [Subsingleton.elim η 0, h, h0, map_zero, map_zero, zero_smul, add_zero]
    simp

variable {k G : Type u} [Field k] [Group G] [Finite G] (S : RegularFunctions k G)

/-- A differential operator on a finite group is the multiplication by a function. -/
theorem diffOp_apply (P : Algebra.diffOp k S.Ring) (f : S.Ring) : P.1 f = f * P.1 1 := by
  classical
  refine Ring.ext fun x ↦ ?_
  obtain ⟨e, he⟩ := S.exists_eval_eq (Pi.single x 1)
  have hx : S.eval x e = 1 := (he x).trans (Pi.single_eq_same _ _)
  have hf (g : S.Ring) : e * g = S.eval x g • e := Ring.ext fun y ↦ by
    obtain rfl | hy := eq_or_ne y x
    · simp [mul_comm]
    · simp [he, hy]
  have h (g : S.Ring) : S.eval x (P.1 (e * g)) = S.eval x (P.1 g) := by
    rw [diffOp_apply_idempotent (by rw [hf, hx, one_smul]), map_mul, hx, one_mul]
  rw [← h f, hf, map_smul, map_smul, ← mul_one e, h 1, map_mul, smul_eq_mul]

/-- The value of a differential operator on a finite group at an element. -/
def value (x : G) : S.Operators →ₐ[k] k :=
  AlgHom.ofLinearMap (S.eval x ∘ₗ LinearMap.applyₗ 1 ∘ₗ (Algebra.diffOp k S.Ring).val.toLinearMap)
    (map_one (S.eval x)) fun P Q ↦ by
      refine (congrArg (S.eval x) (S.diffOp_apply P (Q.1 1))).trans ?_
      exact (map_mul (S.eval x) _ _).trans (mul_comm _ _)

/-- The module of an element `x` of a finite group: a differential operator acts by its value at
`x`. -/
def skyscraper (x : G) : ModuleCat.{u} (S.EquivariantOperators ⊥) :=
  ofActions (V := k) ((Algebra.lsmul k k k).comp (S.value x)) 1 fun b P ↦ by
    rw [Subsingleton.elim b 1, one_smul]
    rfl

theorem operator_skyscraper (x : G) (P : S.Operators) (v : S.skyscraper x) :
    operator (S.skyscraper x) P v = S.value x P • v := by
  obtain ⟨v, rfl⟩ := (toOfActions _ _ _).surjective v
  exact (operator_ofActions _ _ _ P v).trans (map_smul (toOfActions _ _ _) _ _)

/-- The module of an element is not isomorphic to its pull-back along a translation. -/
theorem eq_one_of_iso_skyscraper {x w : G} {N : ModuleCat.{u} (S.EquivariantOperators ⊥)}
    (e : N ≃+ S.skyscraper x) (he : ∀ P v, e (operator N P v) = operator _ (w⁻¹ • P) (e v))
    (i : N ≅ S.skyscraper x) : w = 1 := by
  classical
  by_contra hw
  obtain ⟨ε, hε⟩ := S.exists_eval_eq (Pi.single x 1)
  let P : S.Operators := Algebra.mulDiffOp k S.Ring ε
  have h1 : S.value x P = 1 :=
    (congrArg (S.eval x) (mul_one ε)).trans ((hε x).trans (Pi.single_eq_same _ _))
  have h2 : S.value x (w⁻¹ • P) = 0 := by
    have h : w⁻¹ • P = Algebra.mulDiffOp k S.Ring (S.rightTranslation w⁻¹ ε) :=
      Subtype.ext <| LinearMap.ext fun f ↦ by
        change S.rightTranslation w⁻¹ (ε * (S.rightTranslation w⁻¹).symm f) = _
        rw [map_mul, AlgEquiv.apply_symm_apply]
        rfl
    rw [h]
    refine (congrArg (S.eval x) (mul_one (S.rightTranslation w⁻¹ ε))).trans ((hε _).trans ?_)
    exact Pi.single_eq_of_ne (by simpa using hw) _
  let v : N := e.symm (toOfActions _ _ _ (1 : k))
  have hv : operator N P v = v := i.toLinearEquiv.injective <| by
    refine (map_operator i.hom P v).trans ((operator_skyscraper S x P _).trans ?_)
    rw [h1, one_smul]
    rfl
  have h0 := he P v
  rw [hv, operator_skyscraper, h2, zero_smul] at h0
  exact one_ne_zero ((toOfActions _ _ _).injective
    ((e.apply_symm_apply _).symm.trans (h0.trans (map_zero _).symm)))

end RegularFunctions

end ComplementaryLemmas
