/-
The legs and values of strict diagrams of chains, in the homotopy category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.WitnessTransformations

/-!
# Legs of strict diagrams

At a morphism of the indexing category the arrow between the values of a strict diagram of chains
is the class of the edge that the diagram takes there, in the replacement. An endomorphism of a
diagram is evaluated after a map of spaces by applying the map to its value.

## Main results

* `HigherFusion.SplitColimits.legClass_ofNatTrans`, `chainArrow_app_ofNatTrans`
* `HigherFusion.SplitColimits.evalChain_map_postcomp`
* `HigherFusion.SplitColimits.exists_split_of_leg`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (objMap)

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

variable {B : Type} [SmallCategory B] {Y Z : NUpleSimplicialSpace.{0} 2}

/-- The value of a strict diagram is the unit at its value. -/
theorem value_functorObj_ofNatTrans (α : chainShape B ⟶ Y) {b : Fin 2 → SimplexCategory}
    (σ : ((chainShape B).obj (op b)) _⦋0⦌) (g : b ⟶ zeroIndex 2) :
    value (functorObj (coherentNat.ofNatTrans α)) σ g =
      ((Canon.InjectiveReplacement.unit Y).app (op b)).app (op ⦋0⦌)
        ((α.app (op b)).app (op ⦋0⦌) σ) := by
  have e : functorObj (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (fst (chainShape B) _ ≫ α) :=
    coherentNat.precomp_ofNatTrans (fst _ _) α
  rw [e]
  refine (congrArg (fun φ : ((chainShape B ⊗ _) ⋙ tensorRight Δ[0] ⟶ replaced Y) =>
      (φ.app (op b)).app (op ⦋0⦌) (valuePoint σ g))
    (Condensation.coherentNatIso_ofNatTrans (fst (chainShape B) _ ≫ α))).trans ?_
  rfl

/-- Classes of equal edges between equal objects. -/
theorem homOfEdge_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {x y x' y' : X.Obj}
    {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h : e = e') (hx : x = x') (hy : y = y')
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y)
    (hs' : edgeSource X.zeroSlice e' = X.objZero x')
    (ht' : edgeTarget X.zeroSlice e' = X.objZero y') :
    hoCat.homOfEdge e hs ht = eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homOfEdge e' hs' ht' ≫
      eqToHom (congrArg hoCat.mk hy).symm := by
  subst h hx hy
  simp

/-- The value of a diagram at an object, as a point of the replacement. -/
theorem objMap_evalChain_ofNatTrans (α : chainShape B ⟶ Y) (j : B) {a : Y.Obj}
    (ha : (α.app (op (zeroIndex 2))).app (op ⦋0⦌)
      (((pointChain j).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) = a) :
    objMap (evalChain j Y) (functorObj (coherentNat.ofNatTrans α)) =
      objMap (Canon.InjectiveReplacement.unit Y) a :=
  (objMap_evalPointed_ofNatTrans (pointChain j) α).trans (congrArg (objMap _) ha)

/-- **The leg of a strict diagram** is the class of its edge at the morphism. -/
theorem legClass_ofNatTrans (α : chainShape B ⟶ Y) {i j : B} (f : i ⟶ j) {a b : Y.Obj}
    (e : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (he : (α.app (op (edgeIndex ⦋1⦌))).app (op ⦋0⦌) (arrowChain f) = e)
    (hs : edgeSource Y.zeroSlice e = Y.objZero a) (ht : edgeTarget Y.zeroSlice e = Y.objZero b)
    (ha : objMap (evalChain i Y) (functorObj (coherentNat.ofNatTrans α)) =
      objMap (Canon.InjectiveReplacement.unit Y) a)
    (hb : objMap (evalChain j Y) (functorObj (coherentNat.ofNatTrans α)) =
      objMap (Canon.InjectiveReplacement.unit Y) b) :
    legClass f (functorObj (coherentNat.ofNatTrans α)) =
      eqToHom ((congrArg hoCat.mk ha).trans (hoCat.map_obj_mk _ _).symm) ≫
        (hoCat.map (Canon.InjectiveReplacement.unit Y)).map (hoCat.homOfEdge e hs ht) ≫
        eqToHom ((congrArg hoCat.mk hb).trans (hoCat.map_obj_mk _ _).symm).symm := by
  rw [map_homOfEdge]
  exact homOfEdge_eq ((value_functorObj_ofNatTrans α (arrowChain f) _).trans (congrArg _ he)) ha hb
    _ _ _ _

/-- The leg of a strict diagram, as a value of the transformation of evaluations. -/
theorem chainArrow_app_ofNatTrans (hY : IsCompleteNFoldSegal Y) (α : chainShape B ⟶ Y) {i j : B}
    (f : i ⟶ j) {a b : Y.Obj} (e : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (he : (α.app (op (edgeIndex ⦋1⦌))).app (op ⦋0⦌) (arrowChain f) = e)
    (hs : edgeSource Y.zeroSlice e = Y.objZero a) (ht : edgeTarget Y.zeroSlice e = Y.objZero b)
    (ha : objMap (evalChain i Y) (functorObj (coherentNat.ofNatTrans α)) =
      objMap (Canon.InjectiveReplacement.unit Y) a)
    (hb : objMap (evalChain j Y) (functorObj (coherentNat.ofNatTrans α)) =
      objMap (Canon.InjectiveReplacement.unit Y) b) :
    (chainArrow hY f).app (hoCat.mk (functorObj (coherentNat.ofNatTrans α))) =
      eqToHom (map_obj_mk_eq ha) ≫
        (hoCat.map (Canon.InjectiveReplacement.unit Y)).map (hoCat.homOfEdge e hs ht) ≫
          eqToHom (map_obj_mk_eq hb).symm :=
  legClass_ofNatTrans α f e he hs ht ha hb

/-- An endomorphism of a diagram, evaluated after a map of spaces. -/
theorem evalChain_map_postcomp (β : Y ⟶ Z) (j : B) {D : CoherentMap (chainShape B) Y} {w : Y.Obj}
    (hw : objMap (evalChain j Y) (functorObj D) = objMap (Canon.InjectiveReplacement.unit Y) w)
    {φ : hoCat.mk (functorObj D) ⟶ hoCat.mk (functorObj D)} {v : hoCat.mk w ⟶ hoCat.mk w}
    (hφ : (hoCat.map (evalChain j Y)).map φ = eqToHom (map_obj_mk_eq hw) ≫
      (hoCat.map (Canon.InjectiveReplacement.unit Y)).map v ≫ eqToHom (map_obj_mk_eq hw).symm) :
    ∃ e, (hoCat.map (evalChain j Z)).map
        ((hoCat.map (coherentHom.map (𝟭 _) rfl (𝟙 (chainShape B)) β :
          coherentHom (𝟭 _) (chainShape B) Y ⟶ coherentHom (𝟭 _) (chainShape B) Z)).map φ) =
      eqToHom e ≫ (hoCat.map (Canon.InjectiveReplacement.unit Z)).map ((hoCat.map β).map v) ≫
        eqToHom e.symm := by
  have k₂ := Functor.congr_hom ((hoCat.map_comp _ (evalChain j Z)).symm.trans
    ((congrArg hoCat.map (evalPointed_naturality (pointChain j) β)).trans
      (hoCat.map_comp (evalChain j Y) (Canon.InjectiveReplacement.map β)))) φ
  have k₁ := Functor.congr_hom ((hoCat.map_comp (Canon.InjectiveReplacement.unit Y)
    (Canon.InjectiveReplacement.map β)).symm.trans
      ((congrArg hoCat.map (Canon.InjectiveReplacement.unit_map β)).trans
        (hoCat.map_comp β (Canon.InjectiveReplacement.unit Z)))) v
  simp only [Functor.comp_map] at k₁ k₂
  refine ⟨?_, ?_⟩
  · refine (Functor.congr_obj ((hoCat.map_comp _ (evalChain j Z)).symm.trans
      ((congrArg hoCat.map (evalPointed_naturality (pointChain j) β)).trans
        (hoCat.map_comp (evalChain j Y) (Canon.InjectiveReplacement.map β)))) _).trans ?_
    refine (congrArg (hoCat.map (Canon.InjectiveReplacement.map β)).obj
      (map_obj_mk_eq hw)).trans ?_
    exact Functor.congr_obj ((hoCat.map_comp (Canon.InjectiveReplacement.unit Y)
      (Canon.InjectiveReplacement.map β)).symm.trans
        ((congrArg hoCat.map (Canon.InjectiveReplacement.unit_map β)).trans
          (hoCat.map_comp β (Canon.InjectiveReplacement.unit Z)))) _
  · rw [k₂, hφ, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, k₁]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- An idempotent that a split epimorphism carries to one of its target splits there if it does
after two equivalences. -/
theorem exists_split_of_leg {A C W : Type*} [Category A] [Category C] [Category W] (Φ : A ⥤ W)
    [Φ.IsEquivalence] (G : C ⥤ W) {a g : A} (f : a ⟶ g) {σ : g ⟶ a} (hσ : σ ≫ f = 𝟙 g)
    {e : a ⟶ a} {E : g ⟶ g} (he : e ≫ f = f ≫ E) {x₀ x₁ : C} (π : x₀ ⟶ x₁) (ι : x₁ ⟶ x₀)
    (hι : ι ≫ π = 𝟙 x₁) (t : Φ.obj g ≅ G.obj x₀)
    (h : Φ.map e ≫ Φ.map f ≫ t.hom = Φ.map f ≫ t.hom ≫ G.map (π ≫ ι)) :
    ∃ (c : A) (π' : g ⟶ c) (ι' : c ⟶ g), ι' ≫ π' = 𝟙 c ∧ π' ≫ ι' = E := by
  obtain ⟨c, ⟨k⟩⟩ : ∃ c, Nonempty (Φ.obj c ≅ G.obj x₁) := ⟨_, ⟨Φ.objObjPreimageIso _⟩⟩
  refine ⟨c, Φ.preimage (t.hom ≫ G.map π ≫ k.inv), Φ.preimage (k.hom ≫ G.map ι ≫ t.inv),
    Φ.map_injective ?_, Φ.map_injective ?_⟩
  · simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← G.map_comp_assoc, hι]
    simp
  · have h' := congrArg (Φ.map σ ≫ ·) ((h.symm.trans (by rw [← Category.assoc, ← Φ.map_comp, he,
      Φ.map_comp, Category.assoc])) : Φ.map f ≫ t.hom ≫ G.map (π ≫ ι) = Φ.map f ≫ Φ.map E ≫ t.hom)
    simp only [← Category.assoc, ← Φ.map_comp, hσ, Φ.map_id, Category.id_comp] at h'
    rw [← cancel_mono t.hom, ← h']
    simp

end HigherFusion.SplitColimits
