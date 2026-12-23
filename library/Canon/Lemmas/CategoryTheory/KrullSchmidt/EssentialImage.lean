/-
Retracts of values of an additive functor that are values themselves.
-/
import Canon.Lemmas.CategoryTheory.SumRetract
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The essential image of an additive functor

Let `F` be an additive functor out of a linear category over a field in which idempotents split and
all endomorphisms are algebraic. A retract of a value of `F` whose idempotent is the value of an
endomorphism is again a value of `F`: the endomorphism need not be idempotent, but a polynomial in
it is, and has the same value.

## Main results

* `Supplements.exists_isIdempotentElem_of_isAlgebraic`: idempotents lift to algebraic elements.
* `Supplements.isAlgebraic_of_nil`: algebras that are finite-dimensional modulo nilpotent elements
  are algebraic.
* `Supplements.exists_iso_obj_of_retract`: the retracts.
* `Supplements.exists_iso_obj_of_isSumRetract`: retracts of sums of a family.
-/

open CategoryTheory CategoryTheory.Limits Idempotents

namespace Supplements

section Ring

open Polynomial

/-- An algebraic element with an idempotent image has the image of an idempotent. -/
theorem exists_isIdempotentElem_of_isAlgebraic {k A B : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring B] (φ : A →+* B) {y : A} (hy : IsAlgebraic k y) (hφ : IsIdempotentElem (φ y)) :
    ∃ e : A, IsIdempotentElem e ∧ φ e = φ y := by
  obtain ⟨p, hp0, hp⟩ := hy
  obtain ⟨q, hq, hq0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  set a := p.rootMultiplicity 0
  rw [C_0, sub_zero] at hq hq0
  obtain ⟨u, v, huv⟩ := (((irreducible_X (R := k)).coprime_iff_not_dvd).2 hq0).pow_left (m := a + 1)
  have h0 : aeval y (q * X ^ (a + 1)) = 0 := by
    rw [pow_succ', mul_left_comm, mul_comm q, ← hq, map_mul, hp, mul_zero]
  have h1 : aeval y (u * X ^ (a + 1)) + aeval y (v * q) = 1 := by rw [← map_add, huv, map_one]
  have hpow : ∀ b : ℕ, φ y ^ (b + 1) = φ y := fun b => hφ.pow_succ_eq b
  refine ⟨aeval y (u * X ^ (a + 1)), ?_, ?_⟩
  · have h2 : aeval y (u * X ^ (a + 1)) * aeval y (v * q) = 0 := by
      rw [← map_mul, show u * X ^ (a + 1) * (v * q) = u * v * (q * X ^ (a + 1)) by ring, map_mul,
        h0, mul_zero]
    have h3 := congrArg (aeval y (u * X ^ (a + 1)) * ·) h1
    rw [IsIdempotentElem]
    simpa only [mul_add, h2, add_zero, mul_one] using h3
  · have h2 : φ (aeval y (u * X ^ (a + 1))) * φ y = φ (aeval y (u * X ^ (a + 1))) := by
      rw [map_mul, aeval_X_pow, map_mul, map_pow, hpow, mul_assoc, hφ]
    have h3 : φ (aeval y (v * q)) * φ y = 0 := by
      rw [← hpow a, ← map_pow, ← map_mul, ← aeval_X_pow (R := k), ← map_mul, mul_assoc, map_mul, h0,
        mul_zero, map_zero]
    have h4 := congrArg (φ · * φ y) h1
    simpa only [map_add, map_one, add_mul, h2, h3, add_zero, one_mul] using h4

/-- In an algebra over a field that is finite-dimensional modulo a space of nilpotent elements, all
elements are algebraic. -/
theorem isAlgebraic_of_nil {k A : Type*} [Field k] [Ring A] [Algebra k A] (J : Submodule k A)
    (hJ : ∀ x ∈ J, IsNilpotent x) [FiniteDimensional k (A ⧸ J)] (y : A) : IsAlgebraic k y := by
  obtain ⟨p, hp, hpJ⟩ : ∃ p : k[X], p ≠ 0 ∧ aeval y p ∈ J := by
    by_contra! h
    refine Polynomial.not_finite (R := k) (Module.Finite.of_injective
      (J.mkQ ∘ₗ (aeval y).toLinearMap) ((injective_iff_map_eq_zero _).2 fun p hp => ?_))
    by_contra h0
    exact h p h0 ((Submodule.Quotient.mk_eq_zero J).1 hp)
  obtain ⟨N, hN⟩ := hJ _ hpJ
  exact ⟨p ^ N, pow_ne_zero N hp, by rw [map_pow, hN]⟩

end Ring

section Functor

variable {D C : Type*} [Category* D] [Preadditive D] [Category* C] [Preadditive C] (F : D ⥤ C)
  [F.Additive] (k : Type*) [Field k] [Linear k D] [IsIdempotentComplete D]

/-- A retract of a value of `F` whose idempotent is the value of an algebraic endomorphism is a
value of `F`. -/
theorem exists_iso_obj_of_retract {X : C} {Z : D} (a : X ⟶ F.obj Z) (b : F.obj Z ⟶ X)
    (hab : a ≫ b = 𝟙 X) {y : End Z} (hy : F.map y = b ≫ a) (hyk : IsAlgebraic k y) :
    ∃ Z', Nonempty (F.obj Z' ≅ X) := by
  let φ : End Z →+* End (F.obj Z) :=
    { F.mapEnd Z with map_zero' := F.map_zero Z Z, map_add' := fun _ _ => F.map_add }
  obtain ⟨e, he, hφe⟩ := exists_isIdempotentElem_of_isAlgebraic φ hyk (by
    change F.map y ≫ F.map y = F.map y
    rw [hy, Category.assoc, reassoc_of% hab])
  replace hφe : F.map e = b ≫ a := hφe.trans hy
  obtain ⟨Z', i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Z e he
  refine ⟨Z', ⟨F.map i ≫ b, a ≫ F.map p, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc b, ← hφe, ← hpi, ← F.map_comp, ← F.map_comp]
    rw [Category.assoc, hip, Category.comp_id, hip, F.map_id]
  · rw [Category.assoc, ← Category.assoc (F.map p), ← F.map_comp, hpi, hφe, Category.assoc, hab,
      Category.comp_id, hab]

/-- A retract of a sum of members of a family is a value of `F` if the members are retracts of
values of `F` in such a way that all morphisms between them come from morphisms between those
values. -/
theorem exists_iso_obj_of_isSumRetract [HasFiniteBiproducts D]
    (hD : ∀ (Z : D) (y : End Z), IsAlgebraic k y) {ι : Type*} {W : ι → C} {Z : ι → D}
    (a : ∀ i, W i ⟶ F.obj (Z i)) (b : ∀ i, F.obj (Z i) ⟶ W i) (hab : ∀ i, a i ≫ b i = 𝟙 (W i))
    (hF : ∀ i j (ρ : W i ⟶ W j), ∃ f, F.map f = b i ≫ ρ ≫ a j) {X : C} (hX : IsSumRetract W X) :
    ∃ Z', Nonempty (F.obj Z' ≅ X) := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := hX
  choose f hf using fun t t' => hF (σ t) (σ t') (v t ≫ u t')
  let i := biproduct.ι fun t => Z (σ t)
  let p := biproduct.π fun t => Z (σ t)
  refine exists_iso_obj_of_retract F k (∑ t, u t ≫ a (σ t) ≫ F.map (i t))
    (∑ t, F.map (p t) ≫ b (σ t) ≫ v t) ?_ (y := ∑ t, ∑ t', p t ≫ f t t' ≫ i t') ?_ (hD _ _)
  · rw [← huv, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single t]
    · simp only [Category.assoc]
      rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp, reassoc_of% hab]
    · intro t' _ h
      simp only [Category.assoc]
      rw [← F.map_comp_assoc, biproduct.ι_π_ne _ h.symm, F.map_zero, zero_comp, comp_zero,
        comp_zero]
    · simp
  · simp only [F.map_sum, F.map_comp, hf, Preadditive.sum_comp, Preadditive.comp_sum,
      Category.assoc]
    exact Finset.sum_comm

end Functor

section Extension

variable {D C : Type*} [Category* D] [Preadditive D] [Category* C] [Preadditive C]

/-- A summand of a sum of members of a family comes from the idempotent completion of the source of
an additive functor `G` if the members are retracts of values of `G` in such a way that all
morphisms between them come from morphisms between those values. -/
theorem exists_iso_extension_obj (k : Type*) [Field k] [Linear k (Karoubi D)]
    [HasFiniteBiproducts (Karoubi D)] (hD : ∀ (Z : Karoubi D) (y : End Z), IsAlgebraic k y)
    (G : D ⥤ C) [G.Additive] {ι : Type*} {W : ι → C} {Z : ι → D} (i : ∀ j, W j ⟶ G.obj (Z j))
    (p : ∀ j, G.obj (Z j) ⟶ W j) (hip : ∀ j, i j ≫ p j = 𝟙 (W j))
    (hG : ∀ j l (η : W j ⟶ W l), ∃ f, G.map f = p j ≫ η ≫ i l) {X : Karoubi C}
    (hX : IsSumRetract (fun j => (toKaroubi C).obj (W j)) X) :
    ∃ Z', Nonempty (((functorExtension₂ D C).obj G).obj Z' ≅ X) := by
  have : ((functorExtension₂ D C).obj G).Additive := ⟨Karoubi.Hom.ext G.map_add⟩
  let e := (functorExtension₂CompWhiskeringLeftToKaroubiIso D C).app G
  refine exists_iso_obj_of_isSumRetract ((functorExtension₂ D C).obj G) k hD
    (fun j => (toKaroubi C).map (i j) ≫ e.inv.app (Z j))
    (fun j => e.hom.app (Z j) ≫ (toKaroubi C).map (p j)) (fun j => ?_) (fun j l ρ => ?_) hX
  · rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, hip,
      CategoryTheory.Functor.map_id]
  · obtain ⟨η, rfl⟩ := (toKaroubi C).map_surjective ρ
    obtain ⟨f, hf⟩ := hG j l η
    refine ⟨(toKaroubi D).map f, (NatIso.naturality_2 e f).symm.trans ?_⟩
    change _ ≫ (toKaroubi C).map (G.map f) ≫ _ = _
    rw [hf, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]

end Extension

end Supplements
