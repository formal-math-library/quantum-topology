import Canon.HigherCat.LoopGamma
import Canon.Lemmas.CobordismProgram.HalfDualizable.TwoObjectsSegal
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Maps of full sub-(∞,2)-categories on two objects

A map of 2-uple simplicial spaces induces a map of the full sub-(∞,2)-categories on two objects and
on their images.  It takes an arrow with labelled ends to the image of the arrow, and it is a
levelwise weak equivalence if the given map is one.

## Main definitions

* `CobordismProgram.twoObjectsMap f h`: the induced map.

## Main results

* `CobordismProgram.twoObjectsMap_labelledArrow`: labelled arrows.
* `CobordismProgram.isWeakEquivalence_twoObjectsMap`: levelwise weak equivalences.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMapOfEq)

noncomputable section

namespace CobordismProgram

variable {Y Y' : NUpleSimplicialSpace.{0} (1 + 1)} (f : Y ⟶ Y') {a : Fin 2 → Y.Obj}
  {a' : Fin 2 → Y'.Obj} (h : ∀ p, objMap f (a p) = a' p)

include h in
/-- A map takes the chosen points to the points of the images of the objects. -/
theorem labelPoints_comp :
    labelPoints Y a ≫ ((splitFirst 1).map f).app (op ⦋0⦌) = labelPoints Y' a' := by
  obtain rfl : objMap f ∘ a = a' := funext h
  refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun i => ?_))
  refine (NatTrans.naturality_apply (f.app _) _ _).trans (congrArg _ ?_)
  exact congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (a i))
    (f.naturality (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op)

/-- A map commutes with the maps to the vertices. -/
theorem uncurry_vertexMaps_comp :
    Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj Y)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map f).app (op ⦋0⦌))) =
      Functor.uncurry.map ((splitFirst 1).map f) ≫
        Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj Y')) :=
  (Functor.uncurry.map_comp _ _).symm.trans ((congrArg Functor.uncurry.map
    ((vertexMaps 1).naturality ((splitFirst 1).map f)).symm).trans
      (Functor.uncurry.map_comp _ _))

include h in
/-- A map commutes with the powers of the chosen points. -/
theorem uncurry_labelPowers_comp :
    Functor.uncurry.map ((vertexPowers 1).map (labelPoints Y a)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map f).app (op ⦋0⦌))) =
      𝟙 _ ≫ Functor.uncurry.map ((vertexPowers 1).map (labelPoints Y' a')) :=
  ((Functor.uncurry.map_comp _ _).symm.trans (congrArg Functor.uncurry.map
    (((vertexPowers 1).map_comp _ _).symm.trans
      (congrArg (vertexPowers 1).map (labelPoints_comp f h))))).trans (Category.id_comp _).symm

/-- A map of 2-uple simplicial spaces as a map of full sub-(∞,2)-categories on two objects, the
images of the objects being given. -/
def twoObjectsMap : twoObjects Y a ⟶ twoObjects Y' a' :=
  Functor.whiskerRight (Functor.curry.map (hoPullbackFunctor.map
    (Functor.uncurry.map ((splitFirst 1).map f))
    (𝟙 _)
    (Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map f).app (op ⦋0⦌))))
    (uncurry_vertexMaps_comp f) (uncurry_labelPowers_comp f h))) _

/-- At every bidegree the induced map is one of homotopy fibre products. -/
theorem twoObjectsMap_app_app (i j : SimplexCategoryᵒᵖ) :
    ((twoObjectsMap f h).app i).app j =
      hoPullback.map
        (f := (((vertexMaps 1).app ((splitFirst 1).obj Y)).app i).app
          (op fun _ : Fin 1 => j.unop))
        (g := (((vertexPowers 1).map (labelPoints Y a)).app i).app (op fun _ : Fin 1 => j.unop))
        (f' := (((vertexMaps 1).app ((splitFirst 1).obj Y')).app i).app
          (op fun _ : Fin 1 => j.unop))
        (g' := (((vertexPowers 1).map (labelPoints Y' a')).app i).app (op fun _ : Fin 1 => j.unop))
        ((((splitFirst 1).map f).app i).app (op fun _ : Fin 1 => j.unop)) (𝟙 _)
        ((vertexPower.obj i).map
          ((((splitFirst 1).map f).app (op ⦋0⦌)).app (op fun _ : Fin 1 => j.unop)))
        (NatTrans.congr_app (uncurry_vertexMaps_comp f) (i, op fun _ : Fin 1 => j.unop))
        (NatTrans.congr_app (uncurry_labelPowers_comp f h) (i, op fun _ : Fin 1 => j.unop)) :=
  rfl

/-! ### Labelled arrows -/

/-- Two ways around a square of maps of homotopy fibre products agree on points. -/
theorem hoPullback_map_map_apply {A B C A₁ B₁ C₁ A₂ B₂ C₂ A' B' C' : SSet.{0}}
    {f : A ⟶ C} {g : B ⟶ C} {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    {α : A ⟶ A₁} {β : B ⟶ B₁} {γ : C ⟶ C₁} {hf : f ≫ γ = α ≫ f₁} {hg : g ≫ γ = β ≫ g₁}
    {α₁ : A₁ ⟶ A'} {β₁ : B₁ ⟶ B'} {γ₁ : C₁ ⟶ C'} {hf₁ : f₁ ≫ γ₁ = α₁ ≫ f'}
    {hg₁ : g₁ ≫ γ₁ = β₁ ≫ g'}
    {δ : A ⟶ A₂} {ε : B ⟶ B₂} {ζ : C ⟶ C₂} {hδ : f ≫ ζ = δ ≫ f₂} {hε : g ≫ ζ = ε ≫ g₂}
    {δ₁ : A₂ ⟶ A'} {ε₁ : B₂ ⟶ B'} {ζ₁ : C₂ ⟶ C'} {hδ₁ : f₂ ≫ ζ₁ = δ₁ ≫ f'}
    {hε₁ : g₂ ≫ ζ₁ = ε₁ ≫ g'} (hα : α ≫ α₁ = δ ≫ δ₁) (hβ : β ≫ β₁ = ε ≫ ε₁)
    (hγ : γ ≫ γ₁ = ζ ≫ ζ₁) (z : (hoPullback f g) _⦋0⦌) :
    (hoPullback.map α₁ β₁ γ₁ hf₁ hg₁).app (op ⦋0⦌) ((hoPullback.map α β γ hf hg).app (op ⦋0⦌) z) =
      (hoPullback.map δ₁ ε₁ ζ₁ hδ₁ hε₁).app (op ⦋0⦌)
        ((hoPullback.map δ ε ζ hδ hε).app (op ⦋0⦌) z) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.map_comp,
    hoPullback.map_comp, hoPullback.map_congr _ _ hα hβ hγ]

/-- The image of an object of the truncation, as an object. -/
theorem objMap_ofTruncObj (z : ((truncation 1 1).obj Y).Obj) :
    objMap f (ofTruncObj Y z) = ofTruncObj Y' (objMap ((truncation 1 1).map f) z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) (f.naturality (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1))))

/-- The induced map takes an arrow with labelled ends to its image, with the same labels. -/
theorem twoObjectsMap_labelledArrow {x : Fin 2 → ((truncation 1 1).obj Y).Obj}
    {x' : Fin 2 → ((truncation 1 1).obj Y').Obj}
    (h : ∀ p, objMap ((truncation 1 1).map f) (x p) = x' p) (i j : Fin 2)
    (u : (((truncation 1 1).obj Y).homSpace (x i) (x j)).Obj) :
    (((twoObjectsMap f (a := fun p => ofTruncObj Y (x p)) (a' := fun p => ofTruncObj Y' (x' p))
        fun p => (objMap_ofTruncObj f (x p)).trans (congrArg _ (h p))).app (op ⦋1⦌)).app
          (op ⦋0⦌)).app (op ⦋0⦌) (labelledArrow Y x i j u) =
      labelledArrow Y' x' i j
        (objMap (homSpaceMapOfEq ((truncation 1 1).map f) (h i) (h j)) u) := by
  unfold labelledArrow
  rw [twoObjectsMap_app_app]
  refine hoPullback_map_map_apply
    (hδ := NatTrans.congr_app (show _ ≫ (_ ⊗ₘ _) = (NUpleSimplicialSpace.curryMap
      ((truncation 1 1).map f)).app (op ⦋1⦌) ≫ _ by ext : 1 <;> simp) (op (zeroIndex 0)))
    (hε := NatTrans.congr_app (show _ ≫ (_ ⊗ₘ _) = 𝟙 _ ≫ _ by
      rw [← h i, ← h j]; ext : 1 <;> simp [NUpleSimplicialSpace.objPoint_comp_curryMap])
        (op (zeroIndex 0))) ?_ ?_ ?_ u
  · exact f.naturality (levelRelabel ⦋1⦌).op
  · rfl
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => funext fun v => ?_)
    have h := fun z => congrArg (fun t => (ConcreteCategory.hom (t.app d)) z)
      (f.naturality (levelRelabel ⦋0⦌).op)
    revert v
    exact Fin.forall_fin_two.2 ⟨h q.1, h q.2⟩

/-! ### Weak equivalences -/

variable (kY : ∀ M, SSet.KanComplex (Y.obj M))

include kY

/-- The levels of the full sub-(∞,2)-category on two objects are Kan complexes if those of the
2-uple simplicial space are. -/
theorem kanComplex_twoObjects (a : Fin 2 → Y.Obj) (i j : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((twoObjects Y a).obj i).obj j) :=
  have := kanComplex_labels
  have := kY (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))
  @kanComplex_hoPullback _ _ _ _ _ (kY (op ((consFunctor 1).obj (i.unop, fun _ => j.unop))))
    (kanComplex_vertexPower i ((SimplicialObject.const Type).obj (Fin 2)))
    (kanComplex_vertexPower i (Y.obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))))

/-- A levelwise weak equivalence induces one of full sub-(∞,2)-categories on two objects. -/
theorem isWeakEquivalence_twoObjectsMap (kY' : ∀ M, SSet.KanComplex (Y'.obj M))
    (hf : ∀ M, IsWeakEquivalence (f.app M)) (i j : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((twoObjectsMap f h).app i).app j) := by
  have := kanComplex_labels
  have k := kanComplex_vertexPower i ((SimplicialObject.const Type).obj (Fin 2))
  have := kY (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))
  have := kY' (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))
  exact @isWeakEquivalence_hoPullback_map_of_isWeakEquivalence _ _ _ _ _ _ _ _ _ _ _ _ _
    (hf (op ((consFunctor 1).obj (i.unop, fun _ => j.unop)))) (isWeakEquivalence_id _)
    ((hf (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))).vertexPower_map i)
    (NatTrans.congr_app (uncurry_vertexMaps_comp f) (i, op fun _ : Fin 1 => j.unop))
    (NatTrans.congr_app (uncurry_labelPowers_comp f h) (i, op fun _ : Fin 1 => j.unop))
    (kY (op ((consFunctor 1).obj (i.unop, fun _ => j.unop)))) k
    (kanComplex_vertexPower i (Y.obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))))
    (kY' (op ((consFunctor 1).obj (i.unop, fun _ => j.unop)))) k
    (kanComplex_vertexPower i (Y'.obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))))

end CobordismProgram
