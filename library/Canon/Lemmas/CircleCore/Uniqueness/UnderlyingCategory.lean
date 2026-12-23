/-
The category that underlies the value of a strict model at a closed 1-manifold.
-/
import Canon.Lemmas.CircleCore.Scalars.ModelScalars
import Canon.Lemmas.CircleCore.Uniqueness.CircleValues
import Canon.Lemmas.FurtherTheory.FusionLoops.UnitArrow

/-!
# Values of strict models as 1-morphisms of the part

A strict model of a theory sends a closed 1-manifold to a 1-morphism from the unit to itself. The
2-morphisms from the identity to it form the category that underlies the value of the theory.

## Main results

* `AdditionalLemmas.CircleCore.isUnderlyingCategory_of_isStrictModel`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion TensorCat
open FurtherTheory.FusionLoops.HigherFusion (IsUnitMultiple.map exists_multiples_equivalence_target)
open HigherFusion.FusEmbedding.IsCircleValue (IsLinear)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- In a complete fold Segal space two 1-morphisms are equivalent if they lie in one component. -/
theorem isEquivalentObj_arrows_iff {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (p q : (X.curry _⦋1⦌).Obj) :
    IsEquivalentObj (X.curry _⦋1⦌) p q ↔ SSet.π₀.mk p = SSet.π₀.mk q :=
  FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    ⟨hX.1.curry_obj ⦋1⦌, fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj ⦋1⦌⟩ p q

variable {C R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj} {j : E.part ⟶ R} {f : PBordFrGamma 3 3 ⟶ R}
  {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B]

/-- **The category that underlies the value of a strict model**: let `p` be a 1-dimensional bordism
whose value in the model is a 1-morphism `k'` from the unit to itself. A category linearly
equivalent to the 2-morphisms from the identity to `k'` underlies the value of the theory at `p`. -/
theorem isUnderlyingCategory_of_isStrictModel (hm : IsStrictModel T j f)
    {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u) {x : (R.obj (1 : ℕ)).Obj}
    (hx : objMap (j.app (1 : ℕ)) u = x) {k k' : ((R.obj (1 : ℕ)).homSpace x x).Obj}
    (hk : (R.obj (1 : ℕ)).idHom x = k)
    {p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌}
    (hp : objMap (homSpaceArrow _ x x) k' = ((f.app (1 : ℕ)).app _).app (op ⦋0⦌) p)
    (V : hoCat (((R.obj (1 : ℕ)).homSpace x x).homSpace k k') ⥤ B) [V.IsEquivalence]
    (hV : IsLinear E j V) : E.IsUnderlyingCategory B
      ((symmMonoidalFun.evalAt C (op arrowLevel) p).app (op ⦋0⦌) (imageTheory E.partι T)) := by
  subst hx
  rw [← objMap_homSpaceMap_idHom] at hk
  subst hk
  have hR := hm.isSymmetricMonoidalComplete
  have hP := E.isPart.2.1.2.1
  have kj := hm.weakEquivalence
  obtain ⟨w, hw⟩ := (isDwyerKanEquivalence_homSpaceMap E j hm.kanComplex kj u u).1 k'
  refine ⟨u, w, hu, ?_, ?_⟩
  · have ev {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ D')
        (T : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
        (symmMonoidalFun.evalAt D' (op arrowLevel) p).app (op ⦋0⦌) (imageTheory ι T) =
          objMap ((curryMap (ι.app (1 : ℕ))).app (op ⦋1⦌))
            ((symmMonoidalFun.evalAt D (op arrowLevel) p).app (op ⦋0⦌) T) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) T)
        (show symmMonoidalFun.postcomp (PBordFrGamma 3 3) ι ≫
          symmMonoidalFun.evalAt D' (op arrowLevel) p =
            symmMonoidalFun.evalAt D (op arrowLevel) p ≫ (ι.app (1 : ℕ)).app (op arrowLevel) from
          coherentNat.postcomp_evalAt _ _ _)
    rw [ev]
    refine isEquivalentObj_objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))
      ((isEquivalentObj_arrows_iff (hP.2 (1 : ℕ)) _ _).2
        ((kj (1 : ℕ) (op arrowLevel)).bijective_mapπ₀.1 ?_))
    have h₁ := (isEquivalentObj_arrows_iff (hR.2 (1 : ℕ)) _ _).1
      (isEquivalentObj_objMap (homSpaceArrow (R.obj (1 : ℕ)) _ _) hw)
    have h₂ := (SSet.mapπ₀_mk (symmMonoidalFun.evalAt R (op arrowLevel) p) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) hm.component).trans (SSet.mapπ₀_mk _ _))
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine Eq.trans ?_ ((h₁.trans ?_).trans (h₂.symm.trans (congrArg SSet.π₀.mk (ev j T))))
    · exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) w)
        (homSpaceMap_app_comp_fst (j.app (1 : ℕ)) u u (op (zeroIndex 2)))).symm
    · exact congrArg SSet.π₀.mk (hp.trans (symmMonoidalFun.evalAt_ofNatTrans f _ _).symm)
  · obtain ⟨S, _, hS⟩ := exists_multiples_equivalence_target hR
      (f := objMap (homSpaceMap (j.app (1 : ℕ)) u u) ((E.part.obj (1 : ℕ)).idHom u)) hw
    have := isEquivalence_map_twoHomImage (fun K => (hP.2 (1 : ℕ)).2.1 K.unop) (hm.kanComplex _)
      (kj (1 : ℕ)) (hR.2 (1 : ℕ)).1 ((E.part.obj (1 : ℕ)).idHom u) w
    exact ⟨hoCat.map (twoHomImage (j.app (1 : ℕ)) _ w) ⋙ S ⋙ V, inferInstance,
      fun z _ _ _ _ ⟨_, φ, hφ, H⟩ => hV z φ _ _ hφ (hS _ _ _ (IsUnitMultiple.map j H))⟩

end AdditionalLemmas.CircleCore

end
