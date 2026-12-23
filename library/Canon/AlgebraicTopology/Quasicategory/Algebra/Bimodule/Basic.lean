import Canon.CategoryTheory.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.BarConstruction
import Canon.AlgebraicTopology.Quasicategory.Algebra.ModuleOperad


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C O O' : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})

abbrev dependentSections {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) : SSet.{u} :=
  fiberwiseSections π r q

def dependentSections.proj {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) :
    dependentSections π r q ⟶ B where
  app _ := ↾fun p => p.1.1
  naturality _ _ _ := rfl

def dependentSections.inertPreserving {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S)
    (IY : Y _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) : (dependentSections π r q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun p => ∀ (a : ⦋1⦌ ⟶ ⦋0⦌) y c, IY y → p.1.2 ⦋1⦌ a y = some c → IC c

abbrev IsSemiInertOver (f : O _⦋1⦌) : Prop :=
  IsSemiInertArrow pO f

abbrev modOperadSemiInertArrows : ((ihom Δ[1]).obj O).Subcomplex :=
  semiInertArrowCategory pO

abbrev semiInertEval (i : Fin 2) : (semiInertArrowCategory pO : SSet.{u}) ⟶ O :=
  semiInertArrowCategory.eval pO i

abbrev operadNullArrows : (semiInertArrowCategory pO : SSet.{u}).Subcomplex :=
  nullArrows pO

variable (q : C ⟶ O)

abbrev relativeAlgebras : (relativeFunctorSpace (𝟙 O) q).Subcomplex :=
  algSections pO q

abbrev moduleOperadBar : (modObjectsTilde pO q).Subcomplex :=
  modObjects pO q

abbrev moduleOperad : ((modObjects pO q : SSet.{u}) ⊗ (algSections pO q : SSet.{u})).Subcomplex :=
  modObjectsOperad pO q

abbrev moduleOperadProj : (moduleOperad pO q : SSet.{u}) ⟶ O :=
  (moduleOperad pO q).ι ≫ fst _ _ ≫ (modObjects pO q).ι ≫ fiberwiseSections.proj _ _ q

abbrev moduleOperadOver (A : (relativeAlgebras pO q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber ((moduleOperad pO q).ι ≫ snd _ _) A

abbrev commModuleOperad (q : C ⟶ finPointedNerve.{u}) := moduleOperad (𝟙 _) q

abbrev commModuleOperadOver (q : C ⟶ finPointedNerve.{u})
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌) := moduleOperadOver (𝟙 _) q A

abbrev commModuleCategory (q : C ⟶ finPointedNerve.{u})
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (pullback.fst _ _ ≫ moduleOperadProj (𝟙 _) q : commModuleOperadOver q A ⟶ _)
    (finStarVertex 1)

structure ModuleOperadComparison (pO' : O' ⟶ finPointedNerve.{u}) (f : O' ⟶ O) where
  arrowMap : (semiInertArrowCategory pO' : SSet.{u}) ⟶ (semiInertArrowCategory pO : SSet.{u})
  arrowMap_ι : arrowMap ≫ (semiInertArrowCategory pO).ι =
    (semiInertArrowCategory pO').ι ≫ (ihom Δ[1]).map f
  map : pullback (moduleOperadProj pO q) f ⟶ (moduleOperad pO' (pullback.snd q f) : SSet.{u})
  map_proj : map ≫ moduleOperadProj pO' _ = pullback.snd _ _
  map_value (n z k a y c) : (map.app n z).1.1.1.1.2 k a y = some c →
    ((pullback.fst (moduleOperadProj pO q) f).app n z).1.1.1.1.2 k a (arrowMap.app _ y) =
      some ((pullback.fst q f).app _ c)
  map_algebra (n z) : uncurry (yonedaEquiv.symm ((algSections.toFun (pullback.snd q f)).app n
      (map.app n z).1.2.1)) ≫ pullback.fst q f =
    (f ▷ _) ≫ uncurry (yonedaEquiv.symm ((algSections.toFun q).app n
      ((pullback.fst (moduleOperadProj pO q) f).app n z).1.2.1))

structure ModuleToLeftModule (q : C ⟶ finPointedNerve.{u}) where
  toFun : fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1) ⟶
    (leftModuleObjects (pullback.snd q lmProj) : SSet.{u})
  toFun_module (M y c) : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _ y) =
      finStarEdge (𝟙 (FinPointed.of 1)) →
      ((pullback.fst _ _ : fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1) ⟶
        (commModuleOperad q : SSet.{u})).app _ M).1.1.1.1.2 _ (𝟙 _) y = some c →
    (pullback.fst q lmProj).app _ ((relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app _
      (toFun.app _ M))).app _ (lmVertex (LM.ofColor .m))) = c
  toFun_algebra (M y c) : y ∈ (operadNullArrows (𝟙 _)).obj _ →
      (semiInertEval (𝟙 _) 1).app _ y = finStarVertex 1 →
      ((pullback.fst _ _ : fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1) ⟶
        (commModuleOperad q : SSet.{u})).app _ M).1.1.1.1.2 _ (𝟙 _) y = some c →
    (pullback.fst q lmProj).app _ ((relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app _
      (toFun.app _ M))).app _ (lmVertex (LM.ofColor .a))) = c
  toFun_action (M a y c) : (semiInertEval (𝟙 _) 1).app _ y = lmProj.app _ (lmEdge (LM.act 1)) →
      edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _
        ((semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}).δ 1 y)) =
        finStarEdge (FinPointed.ofPartial fun _ : Fin 1 => (some 1 : Option (Fin 2))) →
      edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _
        ((semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}).δ 0 y)) =
        finStarEdge (𝟙 (FinPointed.of 1)) →
      ((pullback.fst _ _ : fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1) ⟶
        (commModuleOperad q : SSet.{u})).app _ M).1.1.1.1.2 ⦋1⦌ a y = some c →
    (pullback.fst q lmProj).app _ ((relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app _
      (toFun.app _ M))).app _ (lmEdge (LM.act 1))) = c
  toFun_assoc (A M) : ((pullback.fst _ _ : fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1) ⟶
        (commModuleOperad q : SSet.{u})).app _ M).1.2 = A →
    assToLM ≫ relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app _ (toFun.app _ M)) ≫
      pullback.fst q lmProj =
      assProj ≫ relativeFunctorSpace.toHom ((relativeAlgebras (𝟙 _) q).ι.app _ A)

variable {M P O'' : SSet.{u}}

structure BimoduleReversal (p : M ⟶ finPointedNerve.{u}) (col : Fin 2 → (assNerve.{u} ⟶ M))
    (c : M _⦋0⦌) where
  rev : M ⟶ M
  rev_p : rev ≫ p = p
  rev_rev : rev ≫ rev = 𝟙 M
  rev_inert (e) : IsInertOver p e → IsInertOver p (rev.app _ e)
  col_rev (i : Fin 2) : col i ≫ rev = assReverse ≫ col i.rev
  rev_c : rev.app _ c = c

def BimoduleReversal.reverse {p : M ⟶ finPointedNerve.{u}} {col : Fin 2 → (assNerve.{u} ⟶ M)}
    {c : M _⦋0⦌} (R : BimoduleReversal p col c) (q : C ⟶ finPointedNerve.{u}) :
    (operadAlgebras p q : SSet.{u}) ⟶ (operadAlgebras p q : SSet.{u}) :=
  edgePreservingFunctors.restrict q R.rev R.rev_p R.rev_inert

def algebraTensorOperad (pO' : O' ⟶ finPointedNerve.{u}) (f : O ⊗ O' ⟶ O'')
    (pO'' : O'' ⟶ finPointedNerve.{u}) (q : C ⟶ O'') :
    (dependentSections (fst O O') f q).Subcomplex :=
  dependentSections.inertPreserving _ _ q (fun e => IsInertOver pO' ((snd O O').app _ e))
    (IsInertOver (q ≫ pO''))

abbrev algebraTensorProj (pO' : O' ⟶ finPointedNerve.{u}) (f : O ⊗ O' ⟶ O'')
    (pO'' : O'' ⟶ finPointedNerve.{u}) (q : C ⟶ O'') :
    (algebraTensorOperad pO' f pO'' q : SSet.{u}) ⟶ O :=
  (algebraTensorOperad pO' f pO'' q).ι ≫ dependentSections.proj _ _ q

end SSet
