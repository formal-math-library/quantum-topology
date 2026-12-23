import Canon.CobordismGeneral.Algebras.Proofs.Examples
import Canon.CobordismGeneral.Algebras.Proofs.HomAssembly
import Canon.CobordismGeneral.Algebras.Proofs.MoritaEquivalence
import Canon.CobordismGeneral.Algebras.Proofs.Small
import Canon.CobordismGeneral.Algebras.Proofs.Theories
import Canon.HigherCat.ZeroTruncated
import Mathlib.Algebra.Polynomial.Basis

/-!
# The theorem on algebras from a model and its completion

A symmetric monoidal 2-fold Segal space of algebras, with a completion, gives the theorem on
framed theories in algebras once its objects, spaces of arrows, equivalences and fully dualizable
objects are identified.

## Main results

* `CobordismGeneral.Algebras.algebras_framedTheories_of_model`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Morita
open HigherCat.NUpleSimplicialSpace
open scoped TensorProduct Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

/-- The algebras of at most countable dimension. -/
abbrev CountableAlgebra (k : Type) [Field k] : Type 1 :=
  {A : Alg2.{0} k // Module.rank k A.carrier ≤ ℵ₀}

/-- The theorem on framed theories in algebras follows from a model `X` with labelled objects
whose completion `C` has the stated spaces of arrows, units, products and fully dualizable
objects. Morita equivalence then follows from the spaces of arrows. -/
theorem algebras_framedTheories_of_model
    {X C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (i : X ⟶ C)
    (hC : IsSymmetricMonoidalComplete C) (hi : ∀ m, IsCompletion (i.app m))
    (obj₀ : Alg2.{0} k → (X.obj (1 : ℕ)).Obj)
    (hsurj : ∀ x, ∃ A : Alg2.{0} k,
      Module.rank k A.carrier ≤ ℵ₀ ∧ IsEquivalentObj (X.obj (1 : ℕ)) x (obj₀ A))
    (hdiscrete : ∀ A B : CountableAlgebra k, ∀ f g : ((C.obj (1 : ℕ)).homSpace
        (objMap (i.app (1 : ℕ)) (obj₀ A.1)) (objMap (i.app (1 : ℕ)) (obj₀ B.1))).Obj,
      IsHomotopicallyDiscrete (((C.obj (1 : ℕ)).homSpace (objMap (i.app (1 : ℕ)) (obj₀ A.1))
        (objMap (i.app (1 : ℕ)) (obj₀ B.1))).homSpace f g).core)
    (hmap : ∀ A B : CountableAlgebra k,
      (hoCat.map (homSpaceMap (i.app (1 : ℕ)) (obj₀ A.1) (obj₀ B.1))).IsEquivalence)
    (Φ₀ : ∀ A B : CountableAlgebra k, hoCat ((X.obj (1 : ℕ)).homSpace (obj₀ A.1) (obj₀ B.1)) ≌
      ObjectProperty.FullSubcategory (C := A.1 ⟶ B.1)
        (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀))
    (hid : ∀ A : CountableAlgebra k, Nonempty
      (((Φ₀ A A).functor.obj (hoCat.mk ((X.obj (1 : ℕ)).idHom (obj₀ A.1)))).obj ≅ 𝟙 A.1))
    (hcomp : ∀ (A B D : CountableAlgebra k)
      (t : ((X.obj (1 : ℕ)).compSpace (obj₀ A.1) (obj₀ B.1) (obj₀ D.1)).Obj),
      Nonempty (((Φ₀ A D).functor.obj (hoCat.mk (objMap
          ((X.obj (1 : ℕ)).compComposite (obj₀ A.1) (obj₀ B.1) (obj₀ D.1)) t))).obj ≅
        ((Φ₀ A B).functor.obj (hoCat.mk (objMap
            ((X.obj (1 : ℕ)).compFirst (obj₀ A.1) (obj₀ B.1) (obj₀ D.1)) t))).obj ≫
          ((Φ₀ B D).functor.obj (hoCat.mk (objMap
            ((X.obj (1 : ℕ)).compSecond (obj₀ A.1) (obj₀ B.1) (obj₀ D.1)) t))).obj))
    (hunit : TensorCat.IsUnitObj C (m := (1 : ℕ)) (objMap (i.app (1 : ℕ)) (obj₀ ⟨k⟩)))
    (htensor : ∀ A B : CountableAlgebra k, TensorCat.IsTensorObj C
      (objMap (i.app (1 : ℕ)) (obj₀ A.1)) (objMap (i.app (1 : ℕ)) (obj₀ B.1))
      (objMap (i.app (1 : ℕ)) (obj₀ ⟨A.1.carrier ⊗[k] B.1.carrier⟩)))
    (hnec : ∀ A : CountableAlgebra k,
      IsFullyDualizable C (objMap (i.app (1 : ℕ)) (obj₀ A.1)) → ∃ B : Alg2.{0} k,
        Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
          IsEquivalentObj (X.obj (1 : ℕ)) (obj₀ A.1) (obj₀ B))
    (hsuff : ∀ B : Alg2.{0} k, Module.Finite k B.carrier →
      Frobenius.IsSeparableAlgebra k B.carrier →
        IsFullyDualizable C (objMap (i.app (1 : ℕ)) (obj₀ B))) :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      IsSymmetricMonoidalComplete C ∧
      ∃ obj : Alg2.{0} k → (C.obj (1 : ℕ)).Obj,
        (∀ x : (C.obj (1 : ℕ)).Obj, ∃ A : Alg2.{0} k,
          Module.rank k A.carrier ≤ ℵ₀ ∧ IsEquivalentObj (C.obj (1 : ℕ)) x (obj A)) ∧
        (∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
          ∀ f g : ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj,
            IsHomotopicallyDiscrete
              (((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace f g).core) ∧
        (∃ Φ : ∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
            (hoCat ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)) ≌
              ObjectProperty.FullSubcategory (C := A ⟶ B)
                (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀)),
          (∀ A (hA : Module.rank k A.carrier ≤ ℵ₀) a,
            IsIdentityArrow (C.obj (1 : ℕ)) a →
              Nonempty (((Φ A A hA hA).functor.obj a).obj ≅ 𝟙 A)) ∧
          ∀ A B D (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀)
            (hD : Module.rank k D.carrier ≤ ℵ₀) a b c,
            IsCompositeArrow (C.obj (1 : ℕ)) a b c →
              Nonempty (((Φ A D hA hD).functor.obj c).obj ≅
                ((Φ A B hA hB).functor.obj a).obj ≫ ((Φ B D hB hD).functor.obj b).obj)) ∧
        TensorCat.IsUnitObj C (m := (1 : ℕ)) (obj ⟨k⟩) ∧
        (∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
          TensorCat.IsTensorObj C (obj A) (obj B) (obj ⟨A.carrier ⊗[k] B.carrier⟩)) ∧
        (∀ A : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ →
          (IsFullyDualizable C (obj A) ↔ ∃ B : Alg2.{0} k,
            Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
              Nonempty (Bicategory.Equivalence A B))) ∧
        (∃ e : SSet.π₀ (symmMonoidalFun (PBordFrGamma 2 2) C).core ≃
            Quot fun B B' : {B : Alg2.{0} k //
                Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier} =>
              Nonempty (Bicategory.Equivalence B.1 B'.1),
          ∀ Z B, e (SSet.π₀.mk Z) = Quot.mk _ B ↔
            IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj B.1)) ∧
        (∃ Z, IsEquivalentObj (C.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨k × k⟩)) ∧
        ∀ Z,
          ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨Polynomial k⟩) ∧
            ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨DualNumber k⟩) := by
  let obj := fun A : Alg2.{0} k => objMap (i.app (1 : ℕ)) (obj₀ A)
  have eqv := equivalence_isEquivalentObj (hC.1.1 (1 : ℕ))
  have hfin : ∀ B : Alg2.{0} k, Module.Finite k B.carrier → Module.rank k B.carrier ≤ ℵ₀ :=
    fun B hB => (Module.rank_lt_aleph0 k B.carrier).le
  obtain ⟨Φ, hΦid, hΦcomp⟩ := exists_homEquivalences (hi (1 : ℕ))
    (fun A : CountableAlgebra k => obj₀ A.1) hmap Φ₀
    (fun A => ⟨𝟙 A.1, A.2⟩)
    (fun A B D p q => ⟨p.obj ≫ q.obj,
      rank_bimoduleTensor_le_aleph0 p.obj.str q.obj.str p.property q.property⟩)
    (fun A B D p p' q q' e f => ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      (Bicategory.whiskerRightIso ((ObjectProperty.ι _).mapIso e) q.obj ≪≫
        Bicategory.whiskerLeftIso p'.obj ((ObjectProperty.ι _).mapIso f))⟩)
    (fun A => ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (hid A).some⟩)
    (fun A B D t => ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (hcomp A B D t).some⟩)
  have hequiv' : ∀ A B : CountableAlgebra k, IsEquivalentObj (C.obj (1 : ℕ)) (obj A.1) (obj B.1) ↔
      Nonempty (Bicategory.Equivalence A.1 B.1) := fun A B =>
    isEquivalentObj_iff_nonempty_equivalence (hC.2 (1 : ℕ)) obj
      (fun P Q hP hQ => Φ ⟨P, hP⟩ ⟨Q, hQ⟩)
      (fun P hP a ha => ⟨(ObjectProperty.ι _).mapIso (hΦid ⟨P, hP⟩ a ha).some⟩)
      (fun P Q R hP hQ hR a b c h =>
        ⟨(ObjectProperty.ι _).mapIso (hΦcomp ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨R, hR⟩ a b c h).some⟩) A.2 B.2
  have hsurj' : ∀ x, ∃ A : Alg2.{0} k,
      Module.rank k A.carrier ≤ ℵ₀ ∧ IsEquivalentObj (C.obj (1 : ℕ)) x (obj A) := fun x => by
    obtain ⟨y, hy⟩ := (hi (1 : ℕ)).2.2.1 x
    obtain ⟨A, hA, hyA⟩ := hsurj y
    exact ⟨A, hA, eqv.trans (eqv.symm hy) (isEquivalentObj_objMap (i.app (1 : ℕ)) hyA)⟩
  have hfd : ∀ A : CountableAlgebra k, IsFullyDualizable C (obj A.1) ↔ ∃ B : Alg2.{0} k,
      Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
        Nonempty (Bicategory.Equivalence A.1 B) := fun A =>
    ⟨fun h => by
        obtain ⟨B, hB, hs, he⟩ := hnec A h
        exact ⟨B, hB, hs, (hequiv' A ⟨B, hfin B hB⟩).1 (isEquivalentObj_objMap _ he)⟩,
      fun ⟨B, hB, hs, he⟩ => IsFullyDualizable.of_isEquivalentObj hC.1 (hsuff B hB hs)
        (eqv.symm ((hequiv' A ⟨B, hfin B hB⟩).2 he))⟩
  have hfd' : ∀ x, IsFullyDualizable C x ↔
      ∃ B : {B : Alg2.{0} k // Module.Finite k B.carrier ∧
        Frobenius.IsSeparableAlgebra k B.carrier},
        IsEquivalentObj (C.obj (1 : ℕ)) x (obj B.1) := fun x => by
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := hsurj' x
      obtain ⟨B, hB, hs, he⟩ := (hfd ⟨A, hA⟩).1
        (IsFullyDualizable.of_isEquivalentObj hC.1 hx hxA)
      exact ⟨⟨B, hB, hs⟩, eqv.trans hxA ((hequiv' ⟨A, hA⟩ ⟨B, hfin B hB⟩).2 he)⟩
    · rintro ⟨⟨B, hB, hs⟩, hxB⟩
      exact IsFullyDualizable.of_isEquivalentObj hC.1
        ((hfd ⟨B, hfin B hB⟩).2 ⟨B, hB, hs, ⟨Bicategory.Equivalence.id B⟩⟩) (eqv.symm hxB)
  have hexists := fun x => exists_evalPoint_iff_isFullyDualizable C hC x
  refine ⟨C, hC, obj, hsurj', fun A B hA hB => hdiscrete ⟨A, hA⟩ ⟨B, hB⟩,
    ⟨fun A B hA hB => Φ ⟨A, hA⟩ ⟨B, hB⟩, ?_, ?_⟩, hunit,
    fun A B hA hB => htensor ⟨A, hA⟩ ⟨B, hB⟩, fun A hA => hfd ⟨A, hA⟩, ?_, ?_, ?_⟩
  · intro A hA a ha
    exact ⟨(ObjectProperty.ι _).mapIso (hΦid ⟨A, hA⟩ a ha).some⟩
  · intro A B D hA hB hD a b c h
    exact ⟨(ObjectProperty.ι _).mapIso (hΦcomp ⟨A, hA⟩ ⟨B, hB⟩ ⟨D, hD⟩ a b c h).some⟩
  · exact exists_theoryClassEquiv hC obj _ _
      (fun a b => hequiv' ⟨a.1, hfin _ a.2.1⟩ ⟨b.1, hfin _ b.2.1⟩) hfd'
  · exact (hexists _).2 ((hfd ⟨⟨k × k⟩, hfin _ (inferInstanceAs (Module.Finite k (k × k)))⟩).2
      (exists_equivalence_prod k))
  · have hP : Module.rank k (Polynomial k) ≤ ℵ₀ :=
      rank_le_aleph0_of_basis (Polynomial.basisMonomials k)
    have hD : Module.rank k (DualNumber k) ≤ ℵ₀ := rank_prod_le_aleph0
      (rank_self_le_aleph0 (k := k)) (rank_self_le_aleph0 (k := k))
    intro Z
    exact ⟨fun h => not_exists_equivalence_polynomial k
        ((hfd ⟨⟨Polynomial k⟩, hP⟩).1 ((hexists _).1 ⟨Z, h⟩)),
      fun h => not_exists_equivalence_dualNumber k
        ((hfd ⟨⟨DualNumber k⟩, hD⟩).1 ((hexists _).1 ⟨Z, h⟩))⟩

end CobordismGeneral.Algebras
