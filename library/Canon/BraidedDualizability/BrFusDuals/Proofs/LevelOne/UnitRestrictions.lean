/-
Units and counits of paired central algebras restricted to the two factors.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Membership

/-!
# Units and counits restricted to the factors

Let `F` and `G` be 1-morphisms of `BrFus` paired by an equivalence `h`. A composite `P` of `F`
and `G` acts on the category of `F` by multiplication from both sides, and this is a 2-morphism
from the identity to `P`, the unit. Restricted along `c ↦ c ⊠ 𝟙` and along `d ↦ 𝟙 ⊠ d` it is
free of rank one on the unit object. The counit has the same two properties on the left.

* `BraidedDualizability.LevelOne.exists_unit_restrictions`: the unit.
* `BraidedDualizability.LevelOne.exists_counit_restrictions`: the counit.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] endofunctorMonoidalCategory CentralAlg.leftAction
  CentralAlg.rightAction

namespace BraidedDualizability.LevelOne

variable {k : Type u} [Field k]

section Sections

variable {C D E : Type*} [Category C] [Category D] [Category E] (T : C ⥤ D ⥤ E)

/-- A functor of pairs restricted to the first factor. -/
def sectLUncurryIso (d : D) :
    Prod.sectL C d ⋙ Functor.uncurry.obj T ≅ T.flip.obj d :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {c c'} f => by
    change ((T.map f).app d ≫ (T.obj c').map (𝟙 d)) ≫ 𝟙 _ = 𝟙 _ ≫ (T.map f).app d
    simp

/-- A functor of pairs restricted to the second factor. -/
def sectRUncurryIso (c : C) :
    Prod.sectR c D ⋙ Functor.uncurry.obj T ≅ T.obj c :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {d d'} f => by
    change ((T.map (𝟙 c)).app d ≫ (T.obj c).map f) ≫ 𝟙 _ = 𝟙 _ ≫ (T.obj c).map f
    simp

end Sections

section Values

open Functor.OplaxMonoidal

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C : Canon.CentralAlgebra A B}
  {D : Canon.CentralAlgebra B A} (h : Canon.CentralAlgebra.MopPairing C D)

/-- The value at the unit object of the action of a pair, as a functor of the pair. -/
noncomputable abbrev pairValue : C.carrier × D.carrier ⥤ C.carrier :=
  h.pairAction ⋙ ObjectProperty.ι _ ⋙ (evaluation C.carrier C.carrier).obj (𝟙_ C.carrier)

/-- The pair `(c, 𝟙)` sends the unit object to `c`. -/
noncomputable def pairValueFst :
    Prod.sectL C.carrier (𝟙_ D.carrier) ⋙ pairValue h ≅ 𝟭 C.carrier :=
  let e : (h.functor.obj (𝟙_ D.carrier)).unmop ⊗ 𝟙_ C.carrier ≅ 𝟙_ C.carrier :=
    ρ_ _ ≪≫ (Functor.Monoidal.εIso h.functor).symm.unmop
  NatIso.ofComponents (fun c => whiskerRightIso e c ≪≫ λ_ c) fun {c c'} f => by
    change ((h.functor.map (𝟙 _)).unmop ▷ 𝟙_ C.carrier ⊗ₘ f) ≫ e.hom ▷ c' ≫ (λ_ c').hom =
      (e.hom ▷ c ≫ (λ_ c).hom) ≫ f
    rw [CategoryTheory.Functor.map_id, unmop_id, id_whiskerRight, id_tensorHom,
      whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- The pair `(𝟙, d)` sends the unit object to the image of `d`. -/
noncomputable def pairValueSnd :
    Prod.sectR (𝟙_ C.carrier) D.carrier ⋙ pairValue h ≅
      h.functor ⋙ unmopFunctor C.carrier :=
  NatIso.ofComponents (fun _ => ρ_ _ ≪≫ ρ_ _) fun {d d'} f => by
    change ((h.functor.map f).unmop ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        (ρ_ _).hom ≫ (ρ_ _).hom = ((ρ_ _).hom ≫ (ρ_ _).hom) ≫ (h.functor.map f).unmop
    rw [tensorHom_id, rightUnitor_naturality_assoc, rightUnitor_naturality, Category.assoc]

/-- The value at the unit object of the action of a pair from the left, as a functor of the
pair. -/
noncomputable abbrev copairValue : D.carrier × C.carrier ⥤ C.carrier :=
  h.copairAction ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _ ⋙
    (evaluation C.carrier C.carrier).obj (𝟙_ C.carrier)

/-- The pair `(d, 𝟙)` sends the unit object to the image of `d`. -/
noncomputable def copairValueFst :
    Prod.sectL D.carrier (𝟙_ C.carrier) ⋙ copairValue h ≅
      h.functor ⋙ unmopFunctor C.carrier :=
  NatIso.ofComponents (fun _ => whiskerRightIso (ρ_ _) _ ≪≫ λ_ _) fun {d d'} f => by
    change ((𝟙 (𝟙_ C.carrier)) ▷ 𝟙_ C.carrier ⊗ₘ (h.functor.map f).unmop) ≫
        (ρ_ _).hom ▷ _ ≫ (λ_ _).hom = ((ρ_ _).hom ▷ _ ≫ (λ_ _).hom) ≫ (h.functor.map f).unmop
    rw [id_whiskerRight, id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality,
      Category.assoc]

/-- The pair `(𝟙, c)` sends the unit object to `c`. -/
noncomputable def copairValueSnd :
    Prod.sectR (𝟙_ D.carrier) C.carrier ⋙ copairValue h ≅ 𝟭 C.carrier :=
  let e : (h.functor.obj (𝟙_ D.carrier)).unmop ≅ 𝟙_ C.carrier :=
    (Functor.Monoidal.εIso h.functor).symm.unmop
  NatIso.ofComponents (fun c => whiskerLeftIso (c ⊗ 𝟙_ C.carrier) e ≪≫ ρ_ _ ≪≫ ρ_ c)
    fun {c c'} f => by
      change (f ▷ 𝟙_ C.carrier ⊗ₘ (h.functor.map (𝟙 _)).unmop) ≫
          (c' ⊗ 𝟙_ C.carrier) ◁ e.hom ≫ (ρ_ _).hom ≫ (ρ_ c').hom =
        ((c ⊗ 𝟙_ C.carrier) ◁ e.hom ≫ (ρ_ _).hom ≫ (ρ_ c).hom) ≫ f
      rw [CategoryTheory.Functor.map_id, unmop_id, tensorHom_id, ← whisker_exchange_assoc,
        rightUnitor_naturality_assoc, rightUnitor_naturality]
      simp

end Values

variable {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
  (h : Canon.CentralAlgebra.MopPairing (alg F.1) (alg G.1)) [h.functor.IsEquivalence]

include hS h

/-- The unit of paired 1-morphisms of `BrFus` is free on the unit object along both factors of
the composite. -/
theorem exists_unit_restrictions {P : S.One X X} (cP : CentralAlg.Composite F.1 G.1 P.1) :
    ∃ (M : S.Two ⟨CentralAlg.regular X.1, S.one_regular X.2⟩ P) (m : M.1.carrier),
      (cP.balanced.functor.flip.obj (𝟙_ G.1.carrier) ⋙
          (MonoidalRightAction.curriedAction P.1.carrier M.1.carrier).flip.obj m).IsEquivalence ∧
        (cP.balanced.functor.obj (𝟙_ F.1.carrier) ⋙
          (MonoidalRightAction.curriedAction P.1.carrier
            M.1.carrier).flip.obj m).IsEquivalence := by
  obtain ⟨E, _, α, _, hE, -⟩ := h.exists_rightExtension (algComposition cP)
  let M : CenteredBimod (CentralAlg.regular X.1) P.1 :=
    centeredBack (C := CentralAlg.regular X.1) (D := P.1)
      ((regularIso X.1).source (h.unit E α hE))
  have hM : S.two M :=
    two_of_eq hS (C := ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) (D := P) F M rfl
  let a : F.1.carrier × G.1.carrier ⥤ (alg F.1).carrier :=
    (algComposition cP).proj ⋙ E ⋙ ObjectProperty.ι _ ⋙
      (evaluation (alg F.1).carrier (alg F.1).carrier).obj (𝟙_ (alg F.1).carrier)
  let i : a ≅ pairValue h := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _
  have := (MonoidalOpposite.unmopEquiv (alg F.1).carrier).isEquivalence_functor
  have : (h.functor ⋙ unmopFunctor (alg F.1).carrier).IsEquivalence :=
    inferInstanceAs
      (h.functor ⋙ (MonoidalOpposite.unmopEquiv (alg F.1).carrier).functor).IsEquivalence
  refine ⟨⟨M, hM⟩, 𝟙_ (alg F.1).carrier, ?_, ?_⟩
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      ((pairValueFst h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (sectLUncurryIso cP.balanced.functor _) _)
      CategoryTheory.Equivalence.refl.isEquivalence_functor
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      ((pairValueSnd h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (sectRUncurryIso cP.balanced.functor _) _)
      this

/-- The counit of paired 1-morphisms of `BrFus` is free on the unit object along both factors of
the composite. -/
theorem exists_counit_restrictions {Q : S.One Y Y} (cQ : CentralAlg.Composite G.1 F.1 Q.1) :
    ∃ (M : S.Two Q ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩) (m : M.1.carrier),
      (cQ.balanced.functor.flip.obj (𝟙_ F.1.carrier) ⋙
          (MonoidalLeftAction.curriedAction Q.1.carrier M.1.carrier).flip.obj m).IsEquivalence ∧
        (cQ.balanced.functor.obj (𝟙_ G.1.carrier) ⋙
          (MonoidalLeftAction.curriedAction Q.1.carrier M.1.carrier).flip.obj m).IsEquivalence := by
  obtain ⟨E, _, α, _, hE, -⟩ := h.exists_leftExtension (algComposition cQ)
  let M : CenteredBimod Q.1 (CentralAlg.regular Y.1) :=
    centeredBack (C := Q.1) (D := CentralAlg.regular Y.1)
      ((regularIso Y.1).target (h.counit E α hE))
  have hM : S.two M :=
    two_of_eq hS (C := Q) (D := ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩) F M rfl
  let a : G.1.carrier × F.1.carrier ⥤ (alg F.1).carrier :=
    (algComposition cQ).proj ⋙ E ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _ ⋙
      (evaluation (alg F.1).carrier (alg F.1).carrier).obj (𝟙_ (alg F.1).carrier)
  let i : a ≅ copairValue h := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _
  have := (MonoidalOpposite.unmopEquiv (alg F.1).carrier).isEquivalence_functor
  have : (h.functor ⋙ unmopFunctor (alg F.1).carrier).IsEquivalence :=
    inferInstanceAs
      (h.functor ⋙ (MonoidalOpposite.unmopEquiv (alg F.1).carrier).functor).IsEquivalence
  refine ⟨⟨M, hM⟩, 𝟙_ (alg F.1).carrier, ?_, ?_⟩
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      ((copairValueFst h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (sectLUncurryIso cQ.balanced.functor _) _)
      this
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      ((copairValueSnd h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (sectRUncurryIso cQ.balanced.functor _) _)
      CategoryTheory.Equivalence.refl.isEquivalence_functor

end BraidedDualizability.LevelOne
