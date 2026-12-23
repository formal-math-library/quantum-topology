/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The Grothendieck ring through multiplicities

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Definitions 1.5.8 and 4.5.2) define the
Grothendieck ring as the free abelian group on the isomorphism classes `Xᵢ` of simple objects, with
the class `[X] = ∑ᵢ [X : Xᵢ] Xᵢ` of an object and the product `Xᵢ Xⱼ = ∑ₗ [Xᵢ ⊗ Xⱼ : Xₗ] Xₗ`.  This
file proves that `TensorCat.GrothendieckRing` with `TensorCat.GrothendieckRing.mk` is that ring.

## Main results

* `Checks.exists_basis_repr_mk`: the classes of the simple objects form a basis, and the coordinates
  of `[X]` are the multiplicities in `X`.
* `Checks.existsUnique_grothendieckRingEquiv`: every ring with a basis indexed by the simple objects
  and the product of the source is the Grothendieck ring, in a unique way.
* `Checks.mk_eq_mk_iff_compositionMultiplicity`: two objects have the same class exactly when they
  have the same composition factors.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory Module TensorCat
  TensorCat.GrothendieckRing

universe v u

namespace Checks

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Weighted Jordan–Hölder series keep their weights along additive maps. -/
theorem compositionValue_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] {φ : C → A}
    {ψ : C → B} (f : A →+ B) (h : ∀ S : C, Simple S → f (φ S) = ψ S) {X : C} {a : A}
    (hX : CompositionValue φ X a) : CompositionValue ψ X (f a) := by
  induction hX with
  | zero X hX => rw [map_zero]; exact .zero X hX
  | step i p w hi hp _ hZ ih => rw [map_add, h _ hZ]; exact .step i p w hi hp ih hZ

open Classical in
/-- The class of a simple object in the free abelian group on the classes of simple objects, and
zero for the other objects. -/
noncomputable def simpleGenerator (S : C) : SimpleClass C →₀ ℤ :=
  if _h : Simple S then Finsupp.single (SimpleClass.mk S) 1 else 0

/-- The generator of a simple object is its class. -/
theorem simpleGenerator_of_simple (S : C) [h : Simple S] :
    simpleGenerator S = Finsupp.single (SimpleClass.mk S) 1 :=
  dif_pos h

/-- Isomorphic simple objects have the same generator. -/
theorem simpleGenerator_congr {S T : C} (_ : Simple S) (_ : Simple T) (e : S ≅ T) :
    simpleGenerator S = simpleGenerator T := by
  rw [simpleGenerator_of_simple, simpleGenerator_of_simple,
    (SimpleClass.mk_eq_mk_iff S T).2 ⟨e⟩]

/-- The coordinates of the generator of a simple object are zero and one. -/
theorem simpleGenerator_apply (S : C) [Simple S] (l : SimpleClass C) :
    simpleGenerator S l = isoIndicator l.out S := by
  classical
  rw [simpleGenerator_of_simple, Finsupp.single_apply, isoIndicator, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  rw [← SimpleClass.mk_eq_mk_iff, SimpleClass.mk_out]

/-- The formal sum `∑ᵢ [X : Xᵢ] Xᵢ` of the simple objects with their multiplicities in `X`. -/
noncomputable def factorSum (X : C) : SimpleClass C →₀ ℤ :=
  compositionWeight simpleGenerator X

/-- A simple object is its only composition factor. -/
theorem factorSum_of_simple (S : C) [Simple S] :
    factorSum S = Finsupp.single (SimpleClass.mk S) 1 := by
  rw [factorSum, compositionWeight_eq simpleGenerator_congr (.of_simple _ S),
    simpleGenerator_of_simple]

/-- The coordinates of the formal sum are the multiplicities. -/
theorem factorSum_apply {X : C} (hX : HasFiniteLength X) (l : SimpleClass C) :
    factorSum X l = compositionMultiplicity X l.out := by
  obtain ⟨a, ha⟩ := (hasFiniteLength_iff_exists_compositionValue simpleGenerator X).1 hX
  rw [factorSum, compositionWeight_eq simpleGenerator_congr ha]
  exact CompositionValue.unique
    (fun _ _ e => congrArg Nat.cast (isoIndicator_congr l.out e))
    (compositionValue_map (Finsupp.applyAddHom l) (fun S _ => simpleGenerator_apply S l) ha)
    (compositionValue_map (Nat.castAddMonoidHom ℤ) (fun _ _ => rfl)
      (compositionValue_compositionMultiplicity
        (exists_isJordanHolderSeries_of_compositionValue ha) l.out))

/-- The formal sum of the composition factors is additive on short exact sequences. -/
theorem factorSum_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h : HasFiniteLength S.X₂) : factorSum S.X₂ = factorSum S.X₁ + factorSum S.X₃ :=
  compositionWeight_shortExact simpleGenerator_congr hS
    ((hasFiniteLength_iff_exists_compositionValue simpleGenerator S.X₂).1 h)

end Abelian

section Monoidal

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- The class of an object of finite length is the sum of the classes of the simple objects with
their multiplicities. -/
theorem mk_eq_linearCombination_factorSum {X : C} (hX : HasFiniteLength X) :
    (mk X : GrothendieckRing C) =
      Finsupp.linearCombination ℤ (fun l : SimpleClass C => mk l.out) (factorSum X) := by
  obtain ⟨a, ha⟩ := (hasFiniteLength_iff_exists_compositionValue simpleGenerator X).1 hX
  rw [factorSum, compositionWeight_eq simpleGenerator_congr ha]
  clear hX
  induction ha with
  | zero X hX => rw [map_zero, mk_eq_zero_of_isZero hX]
  | @step _ _ Z _ i p w hi hp _ hZ ih =>
    rw [mk_eq_add_of_mono_of_isColimit i p w hp.some, ih, map_add, simpleGenerator_of_simple,
      Finsupp.linearCombination_single, one_smul,
      mk_eq_of_iso (SimpleClass.nonempty_out_mk_iso Z).some]

variable [MonoidalPreadditive C] [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)] [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

/-- The classes of the simple objects are a basis of the Grothendieck ring, and the coordinates of
the class of an object are its multiplicities. -/
theorem exists_basis_repr_mk (hC : ∀ X : C, HasFiniteLength X) :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), (∀ l, b l = mk l.out) ∧
      ∀ (X : C) (l : SimpleClass C), b.repr (mk X) l = compositionMultiplicity X l.out := by
  obtain ⟨m, hm⟩ := exists_addMonoidHom_of_shortExact (factorSum : C → _)
    (fun X Y ⟨e⟩ => compositionWeight_of_iso e) fun S hS U V => by
      have := comp_preservesFiniteLimits (tensorLeft U) (tensorRight V)
      have := comp_preservesFiniteColimits (tensorLeft U) (tensorRight V)
      exact factorSum_shortExact (hS.map_of_exact (tensorLeft U ⋙ tensorRight V)) (hC _)
  let n := Finsupp.linearCombination ℤ fun l : SimpleClass C => (mk l.out : GrothendieckRing C)
  have h₁ : n.toAddMonoidHom.comp m = AddMonoidHom.id _ := addMonoidHom_ext fun X =>
    (congrArg n (hm X)).trans (mk_eq_linearCombination_factorSum (hC X)).symm
  have h₂ : m.toIntLinearMap ∘ₗ n = LinearMap.id := by
    ext l : 2
    simp [n, hm, factorSum_of_simple]
  exact ⟨.ofRepr (.ofLinearMap m.toIntLinearMap n h₂
      (LinearMap.ext fun y => DFunLike.congr_fun h₁ y)),
    fun l => (Finsupp.linearCombination_single ..).trans (one_smul ..),
    fun X l => (DFunLike.congr_fun (hm X) l).trans (factorSum_apply (hC X) l)⟩

/-- A ring with a basis indexed by the isomorphism classes of simple objects and the product
`Xᵢ Xⱼ = ∑ₗ [Xᵢ ⊗ Xⱼ : Xₗ] Xₗ` is the Grothendieck ring, by a unique isomorphism that sends the
class of `X` to `∑ₗ [X : Xₗ] Xₗ`. -/
theorem existsUnique_grothendieckRingEquiv (hC : ∀ X : C, HasFiniteLength X) {R : Type*} [Ring R]
    (x : Basis (SimpleClass C) ℤ R)
    (hx : ∀ i j l, x.repr (x i * x j) l = compositionMultiplicity (i.out ⊗ j.out) l.out) :
    ∃! e : GrothendieckRing C ≃+* R,
      ∀ (X : C) (l : SimpleClass C), x.repr (e (mk X)) l = compositionMultiplicity X l.out := by
  obtain ⟨b, hb, hb'⟩ := exists_basis_repr_mk hC
  let E : GrothendieckRing C ≃ₗ[ℤ] R := b.repr.trans x.repr.symm
  have hE : ∀ y, x.repr (E y) = b.repr y := fun y => x.repr.apply_symm_apply _
  have hmul : (LinearMap.mul ℤ (GrothendieckRing C)).compr₂ E.toLinearMap =
      (LinearMap.mul ℤ R).compl₁₂ E.toLinearMap E.toLinearMap := by
    refine LinearMap.ext_basis b b fun i j => x.repr.injective (Finsupp.ext fun l => ?_)
    have hi : ∀ i, E (b i) = x i := fun i => x.repr.injective (by rw [hE, b.repr_self, x.repr_self])
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearEquiv.coe_coe, hE, hi, hx]
    rw [hb, hb, ← mk_tensor, hb']
  refine ⟨{ E with map_mul' := fun y z => LinearMap.congr_fun₂ hmul y z }, fun X l => ?_,
    fun e he => ?_⟩
  · exact (DFunLike.congr_fun (hE _) l).trans (hb' X l)
  · refine RingEquiv.toRingHom_injective (ringHom_ext fun X => x.repr.injective ?_)
    exact Finsupp.ext fun l => (he X l).trans ((DFunLike.congr_fun (hE _) l).trans (hb' X l)).symm

/-- Two objects have the same class exactly when every simple object has the same multiplicity in
both. -/
theorem mk_eq_mk_iff_compositionMultiplicity (hC : ∀ X : C, HasFiniteLength X) (X Y : C) :
    (mk X : GrothendieckRing C) = mk Y ↔
      ∀ l : SimpleClass C, compositionMultiplicity X l.out = compositionMultiplicity Y l.out := by
  obtain ⟨b, -, hb⟩ := exists_basis_repr_mk hC
  rw [← b.repr.injective.eq_iff, Finsupp.ext_iff]
  exact forall_congr' fun l => by rw [hb, hb, Nat.cast_inj]

end Monoidal

end Checks
