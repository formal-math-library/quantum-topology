import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramComposition
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipEvaluation

/-!
# The legs of a colimit cocone

Constant diagrams form a functor out of the homotopy category. A colimit cocone has a tip and a
morphism from its base to the constant diagram at the tip, through which every morphism from the
base to a constant diagram factors uniquely.

## Main definitions

* `HigherFusion.SplitColimits.constantDiagrams hY S`

## Main results

* `HigherFusion.SplitColimits.exists_colimit_leg`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace (objMap)

namespace HigherFusion.SplitColimits

/-- Constant diagrams, as a functor of homotopy categories. -/
def constantDiagrams {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)} (hY : IsCompleteNFoldSegal Y)
    (S : NUpleSimplicialSpace.{0} (n + 1)) :
    hoCat Y ⥤ hoCat (coherentHom (𝟭 _) S Y) :=
  pointDiagrams hY ⋙ hoCat.map (restrictDiagrams (toPoint S) Y)

section

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)} (hY : IsCompleteNFoldSegal Y)
  {S S' : NUpleSimplicialSpace.{0} (n + 1)}

/-- The functor sends an object to its constant diagram. -/
theorem nonempty_constantDiagrams_iso (y : Y.Obj) :
    Nonempty ((constantDiagrams hY S).obj (hoCat.mk y) ≅
      hoCat.mk (functorObj (constDiagram S Y y))) := by
  obtain ⟨i⟩ := nonempty_pointDiagrams_iso hY y
  refine ⟨(hoCat.map _).mapIso i ≪≫ eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk ?_))⟩
  refine (objMap_coherentHom_map _ _ _).trans (congrArg functorObj ?_)
  rw [coherentNat.postcomp_id, constDiagram, coherentNat.precomp_ofNatTrans]
  exact congrArg coherentNat.ofNatTrans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pointMap Y y)
      (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))))

/-- Restrictions of diagrams compose. -/
theorem restrictDiagrams_comp {S'' : NUpleSimplicialSpace.{0} (n + 1)} (i : S' ⟶ S)
    (j : S'' ⟶ S') :
    restrictDiagrams i Y ≫ restrictDiagrams j Y = restrictDiagrams (j ≫ i) Y := by
  refine NatTrans.ext (funext fun K => ?_)
  rw [NatTrans.comp_app, coherentHom_map_app_eq, coherentHom_map_app_eq, coherentHom_map_app_eq,
    coherentNat.postcomp_id, coherentNat.postcomp_id, comp_whiskerRight,
    coherentNat.precomp_comp]
  simp only [Category.comp_id]
  rfl

/-- Constant diagrams restrict to constant diagrams. -/
def constantDiagramsRestrictIso (i : S' ⟶ S) :
    constantDiagrams hY S ⋙ hoCat.map (restrictDiagrams i Y) ≅ constantDiagrams hY S' :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso ((hoCat.map_comp _ _).symm.trans
    (congrArg hoCat.map ((restrictDiagrams_comp (toPoint S) i).trans
      (congrArg (fun a => restrictDiagrams a Y)
        (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))))))

include hY in
/-- Constant diagrams on the point are an equivalence. -/
theorem isEquivalence_pointDiagrams : (pointDiagrams hY).IsEquivalence := by
  have kY : ∀ l, SSet.KanComplex (Y.obj l) := hY.1.kanComplex_level
  have := isEquivalence_map_of_levels (pointEval Y) (isCompleteNFoldSegal_pointDiagrams hY).1.1
    (isCompleteNFoldSegal_pointDiagrams hY).2.1 (isWeakEquivalence_pointEval_app hY)
  have := isEquivalence_map_of_levels (Canon.InjectiveReplacement.unit Y) hY.1
    (isCompleteNFoldSegal_pointDiagrams hY).2.1 fun l => (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y l)
  rw [pointDiagrams]
  infer_instance

end

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) {J : Type}
  [SmallCategory J]

omit hY in
/-- The constant chains at an object map isomorphically to the point. -/
theorem isIso_pointChain_toPoint (j : J) : IsIso (pointChain j ≫ toPoint (chainShape J)) := by
  have : ∀ K, IsIso ((pointChain j ≫ toPoint (chainShape J)).app K) := fun K => by
    have : ∀ m, IsIso (((pointChain j ≫ toPoint (chainShape J)).app K).app m) := fun m =>
      (isIso_iff_bijective _).2 ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
        fun y => ⟨PUnit.unit, SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Evaluation of constant diagrams at an object is an equivalence. -/
theorem isEquivalence_constantDiagrams_evalChain (j : J) :
    (constantDiagrams hY (chainShape J) ⋙ hoCat.map (evalChain j Y)).IsEquivalence := by
  have := isEquivalence_pointDiagrams hY
  have hpt := isIso_pointChain_toPoint j
  have := isEquivalence_map_of_levels (evalPointed (pointChain j ≫ toPoint (chainShape J)) Y)
    (isCompleteNFoldSegal_pointDiagrams hY).1.1 (isCompleteNFoldSegal_replacement hY).1
    (isWeakEquivalence_evalPointed _ hY)
  exact Functor.isEquivalence_of_iso
    (Functor.isoWhiskerLeft (pointDiagrams hY) (eqToIso ((congrArg hoCat.map
      (evalPointed_restrict (pointChain j) (toPoint (chainShape J)) Y).symm).trans
        (hoCat.map_comp (restrictDiagrams (toPoint (chainShape J)) Y) (evalChain j Y)))) ≪≫
      (Functor.associator _ _ _).symm)

/-- **The leg of a colimit cocone.** There are a tip and a morphism from the cocone to the
constant diagram at it which is invertible at the tip; through its restriction every morphism
from the base to a constant diagram factors uniquely. -/
theorem exists_colimit_leg {c : CoherentMap (chainShape (WithTerminal J)) Y}
    (hc : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c) :
    ∃ (x : hoCat Y) (lam : hoCat.mk (functorObj c) ⟶
        (constantDiagrams hY (chainShape (WithTerminal J))).obj x),
      IsIso ((hoCat.map (evalChain WithTerminal.star Y)).map lam) ∧
      ∀ y : hoCat Y, Function.Bijective fun τ : x ⟶ y =>
        ((hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)).map lam ≫
          (constantDiagramsRestrictIso hY _).hom.app x) ≫
            (constantDiagrams hY (chainShape J)).map τ := by
  let ev := hoCat.map (evalChain (WithTerminal.star : WithTerminal J) Y)
  let res := hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)
  let K := constantDiagrams hY (chainShape (WithTerminal J))
  have := isEquivalence_constantDiagrams_evalChain hY (WithTerminal.star : WithTerminal J)
  have hev : ∀ y, Function.Bijective (ev.map : (hoCat.mk (functorObj c) ⟶ K.obj y) → _) ∧
      Function.Bijective (res.map : (hoCat.mk (functorObj c) ⟶ K.obj y) → _) := fun y => by
    obtain ⟨y, rfl⟩ : ∃ y' : Y.Obj, hoCat.mk y' = y := ⟨y.as, rfl⟩
    obtain ⟨i⟩ := nonempty_constantDiagrams_iso hY (S := chainShape (WithTerminal J)) y
    have key : ∀ {A : Type} [Category.{0} A]
        (F : hoCat (coherentHom (𝟭 _) (chainShape (WithTerminal J)) Y) ⥤ A),
        Function.Bijective (F.map : (hoCat.mk (functorObj c) ⟶ hoCat.mk (functorObj
          (constDiagram (chainShape (WithTerminal J)) Y y))) → _) →
        Function.Bijective (F.map : (hoCat.mk (functorObj c) ⟶ K.obj (hoCat.mk y)) → _) :=
      fun F h => by
        have e : (F.map : (hoCat.mk (functorObj c) ⟶ K.obj (hoCat.mk y)) → _) =
            (fun g => g ≫ F.map i.inv) ∘ F.map ∘ (fun f => f ≫ i.hom) := funext fun f =>
          ((congrArg F.map (((Category.assoc f i.hom i.inv).trans
            (congrArg (f ≫ ·) i.hom_inv_id)).trans (Category.comp_id f))).symm.trans
              (F.map_comp _ _))
        rw [e]
        exact ((F.mapIso i).symm.homToEquiv.bijective).comp (h.comp i.homToEquiv.bijective)
    refine ⟨key ev ?_, key res ?_⟩
    · exact bijective_evalChain_map hY (IsTerminal.ofUniqueHom
        (fun _ => WithTerminal.starTerminal.from _)
          fun _ _ => WithTerminal.starTerminal.hom_ext _ _) c y
    · exact bijective_restrict_map hY hc y
  obtain ⟨x, ⟨θ⟩⟩ : ∃ x, Nonempty (ev.obj (hoCat.mk (functorObj c)) ≅ (K ⋙ ev).obj x) :=
    ⟨_, ⟨((K ⋙ ev).objObjPreimageIso _).symm⟩⟩
  obtain ⟨lam, hlam⟩ := (hev x).1.surjective θ.hom
  refine ⟨x, lam, by rw [hlam]; infer_instance, fun y => ?_⟩
  have h₁ : Function.Bijective fun τ : x ⟶ y => lam ≫ K.map τ := by
    refine ((hev y).1.of_comp_iff' _).1 ?_
    have e : ev.map ∘ (fun τ : x ⟶ y => lam ≫ K.map τ) =
        (fun g => θ.hom ≫ g) ∘ (K ⋙ ev).map := by
      funext τ
      simp [← hlam]
    rw [e]
    exact θ.homFromEquiv.symm.bijective.comp
      (Functor.FullyFaithful.ofFullyFaithful (K ⋙ ev)).homEquiv.bijective
  have e : (fun τ : x ⟶ y => (res.map lam ≫ (constantDiagramsRestrictIso hY _).hom.app x) ≫
      (constantDiagrams hY (chainShape J)).map τ) =
      (fun g => g ≫ (constantDiagramsRestrictIso hY _).hom.app y) ∘ res.map ∘
        fun τ => lam ≫ K.map τ := by
    funext τ
    simp only [Function.comp, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) ((constantDiagramsRestrictIso hY _).hom.naturality τ).symm
  rw [e]
  exact ((((constantDiagramsRestrictIso hY _).app y)).homToEquiv.bijective).comp
    ((hev y).2.comp h₁)

end HigherFusion.SplitColimits
