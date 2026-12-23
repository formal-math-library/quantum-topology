/-
Colimits of bar resolutions, as diagrams on the intervals and as simplicial objects.
-/
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.ModulePairs
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramComposition
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramSpace
import Canon.Lemmas.FurtherNotions.FusionTensor.Intervals

/-!
# Colimits of bar resolutions

The intervals are the opposite of the simplex category, so the colimits of a diagram on them are
those of the simplicial object it gives.

* `HigherFusion.SplitColimits.isColimitCocone_precomp_iff`: colimits do not depend on the shape up
  to isomorphism.
* `HigherFusion.SplitColimits.exists_isColimitOf_of_simplicialObject`: a diagram on the intervals
  has a colimit if its simplicial object has one.
* `HigherFusion.FusEmbedding.exists_isColimitOf_of_isBarDiagram`: bar resolutions have colimits in a
  fusion tensor cocomplete target.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

namespace HigherFusion

namespace SplitColimits

/-- Restriction of transformations along an isomorphism is an isomorphism. -/
theorem isIso_precomp {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{0}} (α : F' ⟶ F) [IsIso α]
    (G : D ⥤ SSet.{0}) : IsIso (coherentNat.precomp α G) :=
  ⟨coherentNat.precomp (inv α) G,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

section Transfer

variable {J J' K K' Y : NUpleSimplicialSpace.{0} 2}

/-- Restriction along a map of shapes, at a level. -/
theorem coherentHom_restrict_app {S T : NUpleSimplicialSpace.{0} 2} (k : S ⟶ T)
    (L : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (coherentHom.map (𝟭 _) rfl k (𝟙 Y) : coherentHom (𝟭 _) T Y ⟶ coherentHom (𝟭 _) S Y).app L =
      coherentNat.precomp (k ▷ (NUpleSimplicialSpace.cell.{0} 2).obj L.unop) Y :=
  (coherentHom_map_app_eq k (𝟙 Y) L).trans (by rw [coherentNat.postcomp_id, Category.comp_id])

/-- Restriction along a map of shapes, at an object. -/
theorem objMap_restrict {S T : NUpleSimplicialSpace.{0} 2} (k : S ⟶ T) (D : CoherentMap T Y) :
    objMap (coherentHom.map (𝟭 _) rfl k (𝟙 Y)) (functorObj D) =
      functorObj ((coherentNat.precomp k Y).app (op ⦋0⦌) D) :=
  (objMap_coherentHom_map k (𝟙 Y) D).trans (by rw [coherentNat.postcomp_id]; rfl)

/-- **Colimits do not depend on the shape up to isomorphism.** -/
theorem isColimitCocone_precomp_iff (hY : IsCompleteNFoldSegal Y) (e : K ≅ J) (e' : K' ≅ J')
    {i : J ⟶ J'} {j : K ⟶ K'} (w : j ≫ e'.hom = e.hom ≫ i) (c : CoherentMap J' Y) :
    IsColimitCocone i c ↔ IsColimitCocone j ((coherentNat.precomp e'.hom Y).app (op ⦋0⦌) c) := by
  have hwe : ∀ {S T : NUpleSimplicialSpace.{0} 2} (k : S ≅ T) L,
      IsWeakEquivalence ((coherentHom.map (𝟭 _) rfl k.hom (𝟙 Y) :
        coherentHom (𝟭 _) T Y ⟶ coherentHom (𝟭 _) S Y).app L) := fun k L => by
    rw [coherentHom_restrict_app]
    exact @isWeakEquivalence_of_isIso _ _ _ (isIso_precomp _ Y)
  have hcomp : ∀ {S T U : NUpleSimplicialSpace.{0} 2} (k : S ⟶ T) (l : T ⟶ U),
      (coherentHom.map (𝟭 _) rfl l (𝟙 Y) : coherentHom (𝟭 _) U Y ⟶ coherentHom (𝟭 _) T Y) ≫
        coherentHom.map (𝟭 _) rfl k (𝟙 Y) = coherentHom.map (𝟭 _) rfl (k ≫ l) (𝟙 Y) := by
    intro S T U k l
    refine NatTrans.ext (funext fun L => ?_)
    refine (congrArg₂ (· ≫ ·) (coherentHom_restrict_app l L) (coherentHom_restrict_app k L)).trans
      (Eq.trans ?_ (coherentHom_restrict_app (k ≫ l) L).symm)
    exact (coherentNat.precomp_comp _ _ _).symm.trans
      (congrArg (fun t => coherentNat.precomp t Y) (comp_whiskerRight k l _).symm)
  let r : coherentHom (𝟭 _) J' Y ⟶ coherentHom (𝟭 _) J Y := coherentHom.map (𝟭 _) rfl i (𝟙 Y)
  let r' : coherentHom (𝟭 _) K' Y ⟶ coherentHom (𝟭 _) K Y := coherentHom.map (𝟭 _) rfl j (𝟙 Y)
  let a : coherentHom (𝟭 _) J' Y ⟶ coherentHom (𝟭 _) K' Y := coherentHom.map (𝟭 _) rfl e'.hom (𝟙 Y)
  let b : coherentHom (𝟭 _) J Y ⟶ coherentHom (𝟭 _) K Y := coherentHom.map (𝟭 _) rfl e.hom (𝟙 Y)
  have sq : r ≫ b = a ≫ r' := (hcomp e.hom i).trans ((congrArg (fun t =>
    (coherentHom.map (𝟭 _) rfl t (𝟙 Y) : coherentHom (𝟭 _) J' Y ⟶ _)) w.symm).trans
      (hcomp j e'.hom).symm)
  have hw : ∀ D : CoherentMap J' Y, objMap b (objMap r (functorObj D)) =
      objMap r' (functorObj ((coherentNat.precomp e'.hom Y).app (op ⦋0⦌) D)) := fun D =>
    (congrArg (fun t : _ ⟶ _ => objMap t (functorObj D)) sq).trans
      (congrArg (objMap r') (objMap_restrict e'.hom D))
  exact forall_congr' fun q =>
    isDwyerKanEquivalence_homSpaceMapOfEq_iff_of (@isDwyerKanEquivalence_iff_of_levelwise 1) sq
      (isNFoldSegal_coherentHom hY J') (isNFoldSegal_coherentHom hY J)
      (isNFoldSegal_coherentHom hY K') (isNFoldSegal_coherentHom hY K) (hwe e') (hwe e)
      rfl rfl (objMap_restrict e'.hom c)
      ((objMap_restrict e'.hom _).trans
        (congrArg functorObj (ModulePairs.precomp_constDiagram e'.hom q)))
      (hw c) ((hw _).trans (congrArg (fun t => objMap r' (functorObj t))
        (ModulePairs.precomp_constDiagram e'.hom q))) rfl rfl

/-- A diagram has a colimit if it has one over an isomorphic shape. -/
theorem exists_isColimitOf_of_precomp (hY : IsCompleteNFoldSegal Y) (e : K ≅ J) (e' : K' ≅ J')
    {i : J ⟶ J'} {j : K ⟶ K'} (w : j ≫ e'.hom = e.hom ≫ i) {D : CoherentMap J Y}
    (h : ∃ c, IsColimitOf j ((coherentNat.precomp e.hom Y).app (op ⦋0⦌) D) c) :
    ∃ c, IsColimitOf i D c := by
  obtain ⟨c, hD, hc⟩ := h
  have back : ∀ {S T : NUpleSimplicialSpace.{0} 2} (k : S ≅ T) (φ : CoherentMap S Y),
      (coherentNat.precomp k.hom Y).app (op ⦋0⦌) ((coherentNat.precomp k.inv Y).app (op ⦋0⦌) φ) =
        φ := fun k φ => by
    rw [ModulePairs.precomp_precomp, k.hom_inv_id, coherentNat.precomp_id]
    rfl
  refine ⟨(coherentNat.precomp e'.inv Y).app (op ⦋0⦌) c, ?_,
    (isColimitCocone_precomp_iff hY e e' w _).2 (by rwa [back])⟩
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    ((ModulePairs.π₀_precomp_congr e.inv hD).trans (congrArg SSet.π₀.mk (back e.symm D)))
  rw [ModulePairs.precomp_precomp, ModulePairs.precomp_precomp]
  refine congrArg (fun t => (coherentNat.precomp t Y).app (op ⦋0⦌) c) ?_
  rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]

end Transfer

section Categories

variable {A B : Type} [SmallCategory A] [SmallCategory B]

/-- Isomorphic categories have isomorphic shapes of chains. -/
def chainShapeIso (F : A ⥤ B) (G : B ⥤ A) (h : F ⋙ G = 𝟭 A) (h' : G ⋙ F = 𝟭 B) :
    chainShape A ≅ chainShape B where
  hom := chainShapeMap F
  inv := chainShapeMap G
  hom_inv_id := (rfl : _ = chainShapeMap (F ⋙ G)).trans (by rw [h]; rfl)
  inv_hom_id := (rfl : _ = chainShapeMap (G ⋙ F)).trans (by rw [h']; rfl)

/-- Inverse functors stay inverse when terminal objects are added. -/
theorem withTerminal_map_comp {F : A ⥤ B} {G : B ⥤ A} (h : F ⋙ G = 𝟭 A) :
    WithTerminal.map F ⋙ WithTerminal.map G = 𝟭 _ := by
  have h₁ : WithTerminal.map F ⋙ WithTerminal.map G = WithTerminal.map (F ⋙ G) :=
    CategoryTheory.Functor.hext (fun X => by cases X <;> rfl) fun X Y f => by
      cases X <;> cases Y
      · rfl
      · rfl
      · exact (f : PEmpty).elim
      · rfl
  have h₂ : WithTerminal.map (𝟭 A) = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun X => by cases X <;> rfl) fun X Y f => by
      cases X <;> cases Y
      · rfl
      · rfl
      · exact (f : PEmpty).elim
      · rfl
  rw [h₁, h, h₂]

end Categories

open FusEmbedding.IsFusionTensorCocomplete in
/-- **Colimits on the intervals are colimits of simplicial objects.** A diagram on the intervals has
a colimit if its simplicial object has one. -/
theorem exists_isColimitOf_of_simplicialObject {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {D : CoherentMap (chainShape BarIndex) Y}
    (h : ∃ c, IsColimitOf (chainShapeMap (WithTerminal.incl (C := SimplexCategoryᵒᵖ)))
      (simplicialObject D) c) :
    ∃ c, IsColimitOf barConeIncl D c :=
  exists_isColimitOf_of_precomp hY
    (chainShapeIso intervals FurtherNotions.simplices FurtherNotions.intervals_comp_simplices
      FurtherNotions.simplices_comp_intervals)
    (chainShapeIso (WithTerminal.map intervals) (WithTerminal.map FurtherNotions.simplices)
      (withTerminal_map_comp FurtherNotions.intervals_comp_simplices)
      (withTerminal_map_comp FurtherNotions.simplices_comp_intervals)) rfl h

end SplitColimits

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}

/-- In a fusion tensor cocomplete target the bar resolutions over a fusion category have
colimits. -/
theorem exists_isColimitOf_of_isBarDiagram (h : E.IsFusionTensorCocomplete)
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) {x y : (C.obj (1 : ℕ)).Obj}
    {M : CoherentMap leftModuleShape (C.obj (1 : ℕ))}
    {N : CoherentMap rightModuleShape (C.obj (1 : ℕ))}
    {D : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)}
    (hD : IsBarDiagram C (E.IsFusionAlgebra Φ) x y M N D) : ∃ c, IsColimitOf barConeIncl D c := by
  have hC := E.isPart.1.2 (1 : ℕ)
  have eq := fun a b => isEquivalentObj_iff_of_isCompleteNFoldSegal hC a b
  obtain ⟨α, hα, hp⟩ := ModulePairs.exists_isModulePair_of_isBarDiagram
    (fun e hz => (eq _ _).2 (e.trans ((eq _ _).1 hz))) hD
  exact SplitColimits.exists_isColimitOf_of_simplicialObject (isCompleteNFoldSegal_homSpace hC x y)
    (h.2 Φ hΦ α x y M N D hα hp ⟨hΦ, hD⟩).1

end FusEmbedding

end HigherFusion
