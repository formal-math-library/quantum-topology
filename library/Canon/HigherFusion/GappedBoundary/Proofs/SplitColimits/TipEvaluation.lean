import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CellLevels
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramSpace
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.HomBijection
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Main

/-!
# Evaluation of diagrams of chains

A diagram on the chains of a category is evaluated at an object through the constant chains at
it, in the replacement of the target. At a terminal object this is an equivalence on the arrows
into a constant diagram, so bijective on the morphisms of the homotopy categories; with a
colimit cocone so is restriction to its base.

## Main definitions

* `HigherFusion.SplitColimits.evalChain j`

## Main results

* `HigherFusion.SplitColimits.evalChain_restrict`
* `HigherFusion.SplitColimits.bijective_evalChain_map`
* `HigherFusion.SplitColimits.bijective_restrict_map`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.NUpleSimplicialSpace (homSpaceMap objMap)

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- Evaluation of diagrams at a point of their shape, cell by cell. -/
def evalCells {S : NUpleSimplicialSpace.{0} 2} (p : 𝟙_ _ ⟶ S) (X : NUpleSimplicialSpace.{0} 2) :
    coherentHom (𝟭 _) S X ⟶ cellMaps (Canon.InjectiveReplacement.obj X) where
  app k := (Bridge.coherentNatIso (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k.unop) X).hom ≫
    mapSpace.precomp ((λ_ ((NUpleSimplicialSpace.cell.{0} 2).obj k.unop)).inv ≫ p ▷ _) _
  naturality k k' f := by
    let α := (NUpleSimplicialSpace.cell.{0} 2).map f.unop
    change coherentNat.precomp (S ◁ α) X ≫ (Bridge.coherentNatIso _ X).hom ≫ _ =
      ((Bridge.coherentNatIso _ X).hom ≫ _) ≫ mapSpace.precomp α _
    rw [← Category.assoc, Bridge.precomp_coherentNatIso, Category.assoc, Category.assoc,
      ← mapSpace.precomp_comp, ← mapSpace.precomp_comp, leftUnitor_inv_naturality_assoc,
      Category.assoc, whisker_exchange]

/-- Evaluation of diagrams at a point of their shape. -/
def evalPointed {S : NUpleSimplicialSpace.{0} 2} (p : 𝟙_ _ ⟶ S)
    (X : NUpleSimplicialSpace.{0} 2) :
    coherentHom (𝟭 _) S X ⟶ Canon.InjectiveReplacement.obj X :=
  evalCells p X ≫ cellLevel

/-- Evaluation after restriction is evaluation at the image of the point. -/
theorem evalPointed_restrict {S' S : NUpleSimplicialSpace.{0} 2} (p : 𝟙_ _ ⟶ S') (i : S' ⟶ S)
    (X : NUpleSimplicialSpace.{0} 2) :
    (coherentHom.map (𝟭 _) rfl i (𝟙 X) :
        coherentHom (𝟭 _) S X ⟶ coherentHom (𝟭 _) S' X) ≫ evalPointed p X =
      evalPointed (p ≫ i) X := by
  rw [evalPointed, evalPointed, ← Category.assoc]
  refine congrArg (· ≫ cellLevel) (NatTrans.ext (funext fun K => ?_))
  refine (congrArg (· ≫ (evalCells p X).app K) (coherentHom_map_app i K)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Bridge.precomp_coherentNatIso _ X)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (mapSpace.precomp_comp _ _ _).symm.trans (congrArg (mapSpace.precomp · _) ?_)
  rw [comp_whiskerRight, Category.assoc]

variable {X : NUpleSimplicialSpace.{0} 2}

/-- The replacement of a complete 2-fold Segal space is one. -/
theorem isCompleteNFoldSegal_replacement (hX : IsCompleteNFoldSegal X) :
    IsCompleteNFoldSegal (Canon.InjectiveReplacement.obj X) :=
  Bridge.isCompleteNFoldSegal_of_canon (canon_isCompleteNFoldSegalSpace_replacement hX).1

/-- Evaluation of diagrams on the point is a levelwise weak equivalence. -/
theorem isWeakEquivalence_evalPointed {S : NUpleSimplicialSpace.{0} 2} (p : 𝟙_ _ ⟶ S) [IsIso p]
    (hX : IsCompleteNFoldSegal X) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((evalPointed p X).app K) := by
  have : IsIso ((evalCells p X).app K) :=
    have : IsIso (mapSpace.precomp ((λ_ ((NUpleSimplicialSpace.cell.{0} 2).obj K.unop)).inv ≫
        p ▷ _) (Canon.InjectiveReplacement.obj X)) :=
      inferInstanceAs (IsIso ((mapSpace.functor _).map
        ((λ_ ((NUpleSimplicialSpace.cell.{0} 2).obj K.unop)).inv ≫ p ▷ _).op))
    IsIso.comp_isIso' (Iso.isIso_hom _) this
  exact (isWeakEquivalence_of_isIso ((evalCells p X).app K)).comp
    (isWeakEquivalence_cellLevel
      (Canon.InjectiveReplacement.isInjectivelyFibrant fun k => hX.2.1 k.unop)
      (isCompleteNFoldSegal_replacement hX).1 K)

variable {B : Type} [SmallCategory B]

/-- The constant chains at an object. -/
def pointChain (j : B) : 𝟙_ (NUpleSimplicialSpace.{0} 2) ⟶ chainShape B where
  app b :=
    { app := fun _ => ↾fun _ => (Functor.const _).obj j
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := by
    refine SSet.hom_ext fun m => ?_
    ext
    rfl

/-- Constant chains go to constant chains. -/
theorem pointChain_map {B' : Type} [SmallCategory B'] (F : B ⥤ B') (j : B) :
    pointChain j ≫ chainShapeMap F = pointChain (F.obj j) := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    (F.map_id j).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

instance : IsIso (pointChain (⟨⟨⟩⟩ : Discrete PUnit.{1})) := by
  have : ∀ b, IsIso ((pointChain (⟨⟨⟩⟩ : Discrete PUnit.{1})).app b) := fun b => by
    have : ∀ m, IsIso (((pointChain (⟨⟨⟩⟩ : Discrete PUnit.{1})).app b).app m) := fun m =>
      (isIso_iff_bijective _).2 ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
        fun y => ⟨PUnit.unit, CategoryTheory.Functor.ext
          (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- **Evaluation at an object.** -/
abbrev evalChain (j : B) (X : NUpleSimplicialSpace.{0} 2) :
    coherentHom (𝟭 _) (chainShape B) X ⟶ Canon.InjectiveReplacement.obj X :=
  evalPointed (pointChain j) X

/-- Evaluation after restriction along a functor is evaluation at the image. -/
theorem evalChain_restrict {B' : Type} [SmallCategory B'] (F : B ⥤ B') (j : B) :
    (coherentHom.map (𝟭 _) rfl (chainShapeMap F) (𝟙 X) :
        coherentHom (𝟭 _) (chainShape B') X ⟶ coherentHom (𝟭 _) (chainShape B) X) ≫
      evalChain j X = evalChain (F.obj j) X := by
  rw [evalPointed_restrict, pointChain_map]

variable (hX : IsCompleteNFoldSegal X)

include hX

/-- The levels of a space of diagrams are Kan complexes. -/
theorem kanComplex_coherentHom (S : NUpleSimplicialSpace.{0} 2)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((coherentHom (𝟭 _) S X).obj K) :=
  Bridge.kanComplex_coherentNat _ fun L => hX.2.1 L.unop

/-- **Evaluation at a terminal object.** On the arrows into a constant diagram it is an
equivalence. -/
theorem isDwyerKanEquivalence_evalChain {t : B} (ht : IsTerminal t)
    (c : CoherentMap (chainShape B) X) (x : X.Obj) :
    IsDwyerKanEquivalence (homSpaceMap (evalChain t X) (functorObj c)
      (functorObj (constDiagram (chainShape B) X x))) := by
  obtain ⟨hS, hG⟩ := canon_isCompleteNFoldSegalSpace_replacement hX
  obtain ⟨ĉ, hĉ⟩ := mapSpace.ofHom_surjective (vertexImage c)
  let F : Discrete PUnit.{1} ⥤ B := Functor.fromPUnit t
  have h₁ := isDwyerKanEquivalence_restriction hX (chainShapeMap F) c ĉ (congrArg _ hĉ)
    (fun q k => Canon.IsWeakEquivalence.of_rlp
      ((restrictsTrivially_terminal (isRightFibration_arrowSource q hG
        (isNUpleSegalSpace_replacement hX)) hG F ht).rlp_restrictOver _)) x
  let e : coherentHom (𝟭 _) (chainShape (Discrete PUnit.{1})) X ⟶ _ :=
    evalChain (⟨⟨⟩⟩ : Discrete PUnit.{1}) X
  have h₂ : ∀ y y', IsDwyerKanEquivalence (homSpaceMap e y y') := fun y y' =>
    isDwyerKanEquivalence_of_levels _ (kanComplex_homSpace_obj (kanComplex_coherentHom hX _) _ _)
      (kanComplex_homSpace_obj hG.kanComplex_obj _ _) fun K =>
        isWeakEquivalence_homSpaceMapOfEq_app e rfl rfl (kanComplex_coherentHom hX _)
          hG.kanComplex_obj (isWeakEquivalence_evalPointed _ hX) K
  have h := h₁.comp_of_isNFoldSegal (h₂ _ _)
    ((isCompleteNFoldSegal_replacement hX).1.homSpace _ _)
  rw [← NUpleSimplicialSpace.homSpaceMap_comp] at h
  have he : evalChain t X = (coherentHom.map (𝟭 _) rfl (chainShapeMap F) (𝟙 X) :
      coherentHom (𝟭 _) (chainShape B) X ⟶ _) ≫ e :=
    (evalChain_restrict F (⟨⟨⟩⟩ : Discrete PUnit.{1})).symm
  rw [he]
  exact h

/-- Evaluation at a terminal object is bijective on the morphisms into a constant diagram. -/
theorem bijective_evalChain_map {t : B} (ht : IsTerminal t)
    (c : CoherentMap (chainShape B) X) (x : X.Obj) :
    Function.Bijective ((hoCat.map (evalChain t X)).map :
      (hoCat.mk (functorObj c) ⟶ hoCat.mk (functorObj (constDiagram (chainShape B) X x))) → _) :=
  bijective_hoCat_map_map (isNFoldSegal_coherentHom hX _)
    (isCompleteNFoldSegal_replacement hX).1
    (canon_isCompleteNFoldSegalSpace_replacement hX).2.kanComplex_obj _
    (isDwyerKanEquivalence_evalChain hX ht c x)

/-- Restriction along a colimit cocone is bijective on the morphisms into a constant diagram. -/
theorem bijective_restrict_map {S' S : NUpleSimplicialSpace.{0} 2} {i : S' ⟶ S}
    {c : CoherentMap S X} (hc : IsColimitCocone i c) (x : X.Obj) :
    Function.Bijective ((hoCat.map (coherentHom.map (𝟭 _) rfl i (𝟙 X) :
        coherentHom (𝟭 _) S X ⟶ coherentHom (𝟭 _) S' X)).map :
      (hoCat.mk (functorObj c) ⟶ hoCat.mk (functorObj (constDiagram S X x))) → _) :=
  bijective_hoCat_map_map (isNFoldSegal_coherentHom hX _) (isNFoldSegal_coherentHom hX _)
    (kanComplex_coherentHom hX _) _ (hc x)

end HigherFusion.SplitColimits
