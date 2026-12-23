import Canon.CobordismGeneral.Algebras
import Canon.CobordismGeneral.Algebras.Proofs.BimoduleRank
import Canon.CobordismGeneral.Algebras.Proofs.Completion
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KanEdge
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Equivalent objects and Morita equivalent algebras

In a complete 2-fold Segal space two objects are equivalent exactly when morphisms between them,
one in each direction, have the two identities as composites up to isomorphism.  If the
categories of morphisms between labelled objects are those of bimodules of at most countable
dimension, identities being regular bimodules and composition the relative tensor product, the
objects of two algebras are therefore equivalent exactly when the algebras are Morita equivalent.

## Main results

* `CobordismGeneral.Algebras.isEquivalentObj_iff_nonempty_iso`: equivalence of objects of a
  complete Segal space is isomorphism in its homotopy category.
* `CobordismGeneral.Algebras.isEquivalentObj_iff_exists_inverse_arrows`.
* `CobordismGeneral.Algebras.isEquivalentObj_iff_nonempty_equivalence`: the criterion for
  algebras.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Cardinal

namespace CobordismGeneral.Algebras

section General

variable {n : ℕ}

/-- Classes of morphisms in both directions that are the sides of witnesses for the two identities
make two objects equivalent. -/
theorem isEquivalentObj_of_witnesses {Y : NUpleSimplicialSpace.{u} (n + 1)} {a b : Y.Obj}
    (f : (Y.homSpace a b).Obj) (g : (Y.homSpace b a).Obj) (t : (Y.compSpace a b a).Obj)
    (t' : (Y.compSpace b a b).Obj)
    (h1 : Quot.mk (IsEquivalentObj (Y.homSpace a b)) (objMap (Y.compFirst a b a) t) = Quot.mk _ f)
    (h2 : Quot.mk (IsEquivalentObj (Y.homSpace b a)) (objMap (Y.compSecond a b a) t) =
      Quot.mk _ g)
    (h3 : Quot.mk (IsEquivalentObj (Y.homSpace a a)) (objMap (Y.compComposite a b a) t) =
      Quot.mk _ (Y.idHom a))
    (h1' : Quot.mk (IsEquivalentObj (Y.homSpace b a)) (objMap (Y.compFirst b a b) t') =
      Quot.mk _ g)
    (h2' : Quot.mk (IsEquivalentObj (Y.homSpace a b)) (objMap (Y.compSecond b a b) t') =
      Quot.mk _ f)
    (h3' : Quot.mk (IsEquivalentObj (Y.homSpace b b)) (objMap (Y.compComposite b a b) t') =
      Quot.mk _ (Y.idHom b)) : IsEquivalentObj Y a b :=
  ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩

variable {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- In a complete fold Segal space composable morphisms have a composite. -/
theorem exists_isCompositeArrow (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    (f : hoCat (X.homSpace x y)) (g : hoCat (X.homSpace y z)) :
    ∃ h, IsCompositeArrow X f g h := by
  obtain ⟨t, h1, h2⟩ := exists_compWitness (isCompleteSegalSpace_zeroSlice hX).1 f.as g.as
  exact ⟨hoCat.mk (objMap (X.compComposite x y z) t), t,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX x y) _ _).2 h1,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX y z) _ _).2 h2,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX x z) _ _).2 rfl⟩

/-- Being a composite is unchanged when the composite is replaced by an equivalent morphism. -/
theorem isCompositeArrow_of_isEquivalentObj (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    {f : hoCat (X.homSpace x y)} {g : hoCat (X.homSpace y z)} {h h' : hoCat (X.homSpace x z)}
    (hh : IsCompositeArrow X f g h) (e : IsEquivalentObj (X.homSpace x z) h.as h'.as) :
    IsCompositeArrow X f g h' := by
  obtain ⟨t, h1, h2, h3⟩ := hh
  exact ⟨t, h1, h2, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x z) h3 e⟩

/-- Two objects of a complete fold Segal space are equivalent exactly when there are morphisms
between them, one in each direction, that have the two identities as composites. -/
theorem isEquivalentObj_iff_exists_inverse_arrows (hX : IsCompleteNFoldSegal X) (x y : X.Obj) :
    IsEquivalentObj X x y ↔
      ∃ (f : hoCat (X.homSpace x y)) (g : hoCat (X.homSpace y x)),
        IsCompositeArrow X f g (hoCat.mk (X.idHom x)) ∧
          IsCompositeArrow X g f (hoCat.mk (X.idHom y)) := by
  have e : ∀ (a b : X.Obj) (p q : (X.homSpace a b).Obj),
      Quot.mk (IsEquivalentObj (X.homSpace a b)) p = Quot.mk _ q →
        IsEquivalentObj (X.homSpace a b) p q := fun a b p q h => by
    have hc := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX a b)
    exact (hc p q).2 (congrArg (Quot.lift (fun c : (X.homSpace a b).Obj => SSet.π₀.mk c)
      fun c d hcd => (hc c d).1 hcd) h)
  constructor
  · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
    obtain ⟨f, rfl⟩ := Quot.exists_rep u
    obtain ⟨g, rfl⟩ := Quot.exists_rep v
    exact ⟨hoCat.mk f, hoCat.mk g, ⟨t, e _ _ _ _ h1, e _ _ _ _ h2, e _ _ _ _ h3⟩,
      ⟨t', e _ _ _ _ h1', e _ _ _ _ h2', e _ _ _ _ h3'⟩⟩
  · rintro ⟨f, g, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
    exact isEquivalentObj_of_witnesses f.as g.as t t' (Quot.sound h1) (Quot.sound h2)
      (Quot.sound h3) (Quot.sound h1') (Quot.sound h2') (Quot.sound h3')

end General

/-- Two objects of a complete Segal space are equivalent exactly when they are isomorphic in its
homotopy category. -/
theorem isEquivalentObj_iff_nonempty_iso {Y : NUpleSimplicialSpace.{u} 1}
    (hY : IsCompleteNFoldSegal Y) (a b : Y.Obj) :
    IsEquivalentObj Y a b ↔ Nonempty (hoCat.mk a ≅ hoCat.mk b) := by
  constructor
  · intro h
    have : SSet.KanComplex (Y.obj (op (zeroIndex 1))) := hY.2.1 (zeroIndex 1)
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (Y.obj (op (zeroIndex 1)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY a b).1 h)
    exact hoCat.nonempty_iso_of_edge e
  · rintro ⟨φ⟩
    have hS : IsSegalSpace Y.zeroSlice := (isCompleteSegalSpace_zeroSlice hY).1
    obtain ⟨f, hf⟩ := hoCat.exists_homMk_eq hS φ.hom
    obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq hS φ.inv
    obtain ⟨t, h1, h2⟩ := exists_compWitness hS f g
    obtain ⟨t', h1', h2'⟩ := exists_compWitness hS g f
    have c1 := hoCat.class_eq_of_π₀_mk_eq h1
    have c2 := hoCat.class_eq_of_π₀_mk_eq h2
    have c1' := hoCat.class_eq_of_π₀_mk_eq h1'
    have c2' := hoCat.class_eq_of_π₀_mk_eq h2'
    have h3 : hoCat.homMk (objMap (Y.compComposite a b a) t) = hoCat.homMk (Y.idHom a) := by
      rw [← hoCat.homMk_comp, hoCat.homMk_congr c1, hoCat.homMk_congr c2, hf, hg,
        φ.hom_inv_id, hoCat.homMk_idHom]
    have h3' : hoCat.homMk (objMap (Y.compComposite b a b) t') = hoCat.homMk (Y.idHom b) := by
      rw [← hoCat.homMk_comp, hoCat.homMk_congr c1', hoCat.homMk_congr c2', hf, hg,
        φ.inv_hom_id, hoCat.homMk_idHom]
    exact isEquivalentObj_of_witnesses f g t t' c1 c2
      (hoCat.class_eq_of_π₀_mk_eq (hoCat.π₀_mk_eq_of_homMk_eq hS h3)) c1' c2'
      (hoCat.class_eq_of_π₀_mk_eq (hoCat.π₀_mk_eq_of_homMk_eq hS h3'))

/-- Being a composite is unchanged when the composite is replaced by an isomorphic morphism. -/
theorem isCompositeArrow_of_iso {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X)
    {x y z : X.Obj} {f : hoCat (X.homSpace x y)} {g : hoCat (X.homSpace y z)}
    {h h' : hoCat (X.homSpace x z)} (hh : IsCompositeArrow X f g h) (φ : h ≅ h') :
    IsCompositeArrow X f g h' :=
  isCompositeArrow_of_isEquivalentObj hX hh
    ((isEquivalentObj_iff_nonempty_iso (isCompleteNFoldSegal_homSpace hX x z) h.as h'.as).2 ⟨φ⟩)

open Morita in
/-- If the morphisms between labelled objects of a complete 2-fold Segal space are the bimodules
of at most countable dimension, with regular bimodules as identities and relative tensor products
as composites, the objects of two algebras of at most countable dimension are equivalent exactly
when the algebras are Morita equivalent. -/
theorem isEquivalentObj_iff_nonempty_equivalence {k : Type} [Field k]
    {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    (obj : Alg2.{0} k → X.Obj)
    (Φ : ∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
      (hoCat (X.homSpace (obj A) (obj B)) ≌
        ObjectProperty.FullSubcategory (C := A ⟶ B)
          (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀)))
    (hid : ∀ A (hA : Module.rank k A.carrier ≤ ℵ₀) a, IsIdentityArrow X a →
      Nonempty (((Φ A A hA hA).functor.obj a).obj ≅ 𝟙 A))
    (hcomp : ∀ A B D (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀)
      (hD : Module.rank k D.carrier ≤ ℵ₀) a b c, IsCompositeArrow X a b c →
        Nonempty (((Φ A D hA hD).functor.obj c).obj ≅
          ((Φ A B hA hB).functor.obj a).obj ≫ ((Φ B D hB hD).functor.obj b).obj))
    {A B : Alg2.{0} k} (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀) :
    IsEquivalentObj X (obj A) (obj B) ↔ Nonempty (Bicategory.Equivalence A B) := by
  have hidA : ∀ A (hA : Module.rank k A.carrier ≤ ℵ₀),
      Nonempty (((Φ A A hA hA).functor.obj (hoCat.mk (X.idHom (obj A)))).obj ≅ 𝟙 A) :=
    fun A hA => hid A hA _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX _ _) _ _).2 rfl)
  rw [isEquivalentObj_iff_exists_inverse_arrows hX]
  constructor
  · rintro ⟨f, g, hfg, hgf⟩
    obtain ⟨η⟩ := hcomp A B A hA hB hA f g _ hfg
    obtain ⟨ε⟩ := hcomp B A B hB hA hB g f _ hgf
    obtain ⟨iA⟩ := hidA A hA
    obtain ⟨iB⟩ := hidA B hB
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (iA.symm ≪≫ η) (ε.symm ≪≫ iB)⟩
  · rintro ⟨e⟩
    let M : ObjectProperty.FullSubcategory (C := A ⟶ B)
        (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀) :=
      ⟨e.hom, rank_hom_le_aleph0 hA e⟩
    let N : ObjectProperty.FullSubcategory (C := B ⟶ A)
        (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀) :=
      ⟨e.inv, rank_inv_le_aleph0 hB e⟩
    refine ⟨(Φ A B hA hB).inverse.obj M, (Φ B A hB hA).inverse.obj N, ?_, ?_⟩
    all_goals
      obtain ⟨h, hh⟩ := exists_isCompositeArrow hX _ _
    on_goal 1 =>
      refine isCompositeArrow_of_iso hX hh ((Φ A A hA hA).functor.preimageIso
        (ObjectProperty.isoMk _
        ((hcomp A B A hA hB hA _ _ _ hh).some ≪≫
          Bicategory.whiskerRightIso ((ObjectProperty.ι _).mapIso
            ((Φ A B hA hB).counitIso.app M)) _ ≪≫
          Bicategory.whiskerLeftIso M.obj ((ObjectProperty.ι _).mapIso
            ((Φ B A hB hA).counitIso.app N)) ≪≫
          e.unit.symm ≪≫ (hidA A hA).some.symm)))
    refine isCompositeArrow_of_iso hX hh ((Φ B B hB hB).functor.preimageIso (ObjectProperty.isoMk _
      ((hcomp B A B hB hA hB _ _ _ hh).some ≪≫
        Bicategory.whiskerRightIso ((ObjectProperty.ι _).mapIso
          ((Φ B A hB hA).counitIso.app N)) _ ≪≫
        Bicategory.whiskerLeftIso N.obj ((ObjectProperty.ι _).mapIso
          ((Φ A B hA hB).counitIso.app M)) ≪≫
        e.counit ≪≫ (hidA B hB).some.symm)))

end CobordismGeneral.Algebras
