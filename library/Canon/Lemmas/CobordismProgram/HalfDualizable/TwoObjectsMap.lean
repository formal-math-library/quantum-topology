import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.HigherCat.TrivialFibrationAdjoints
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Right adjoints along levelwise trivial fibrations

A map of 2-uple simplicial spaces induces a map between the full sub-(∞,2)-category on two objects
and the one on their images, and this map sends labelled arrows to labelled arrows.  If the given
map lifts against monomorphisms at every level, so does the induced one.  Adjoint pairs are
preserved and reflected by such maps, so right adjoints with fixed ends are as well.

## Main definitions

* `CobordismProgram.twoObjectsMap`: the map of full sub-(∞,2)-categories on two objects.

## Main results

* `CobordismProgram.rlp_twoObjectsMap`: it lifts against monomorphisms when the given map does.
* `CobordismProgram.isRightAdjointArrow_map_iff`: maps that lift against monomorphisms at every
  level preserve and reflect right adjoints with fixed ends.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  MorphismProperty
open HigherCat.NUpleSimplicialSpace (truncation objMap curryMap objPoint objPoint_comp_curryMap
  homSpaceMapOfEq)

noncomputable section

namespace CobordismProgram

variable {X X' : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ X')

/-- Labelled points go to labelled points. -/
theorem labelPoints_comp {x : Fin 2 → X.Obj} {x' : Fin 2 → X'.Obj}
    (h : ∀ p, objMap φ (x p) = x' p) :
    labelPoints X x ≫ ((splitFirst 1).map φ).app (op ⦋0⦌) = labelPoints X' x' := by
  refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun i => ?_))
  have e := congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (x i))
    (φ.naturality (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op)
  refine (congrArg (fun t => (ConcreteCategory.hom t)
    ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) (x i)))
    ((φ.app (op ((consFunctor 1).obj (⦋0⦌, k.unop)))).naturality
      (SimplexCategory.const d.unop ⦋0⦌ 0).op)).trans ?_
  refine congrArg ((X'.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))).map
    (SimplexCategory.const d.unop ⦋0⦌ 0).op) (e.trans ?_)
  exact congrArg ((X'.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)) (h i)

/-- Vertices and maps. -/
theorem uncurry_vertexMaps_comp :
    Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map φ).app (op ⦋0⦌))) =
      Functor.uncurry.map ((splitFirst 1).map φ) ≫
        Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X')) :=
  (Functor.map_comp _ _ _).symm.trans ((congrArg Functor.uncurry.map
    ((vertexMaps 1).naturality ((splitFirst 1).map φ)).symm).trans (Functor.map_comp _ _ _))

/-- Powers of labelled points and maps. -/
theorem uncurry_labelPoints_comp {x : Fin 2 → X.Obj} {x' : Fin 2 → X'.Obj}
    (h : ∀ p, objMap φ (x p) = x' p) :
    Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map φ).app (op ⦋0⦌))) =
      𝟙 _ ≫ Functor.uncurry.map ((vertexPowers 1).map (labelPoints X' x')) :=
  (Functor.map_comp _ _ _).symm.trans ((congrArg Functor.uncurry.map
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ (labelPoints_comp φ h)))).trans
      (Category.id_comp _).symm)

/-- The map of full sub-(∞,2)-categories on two objects and on their images. -/
def twoObjectsMap {x : Fin 2 → X.Obj} {x' : Fin 2 → X'.Obj} (h : ∀ p, objMap φ (x p) = x' p) :
    twoObjects X x ⟶ twoObjects X' x' :=
  Functor.whiskerRight (Functor.curry.map (hoPullbackFunctor.map _ _ _
    (uncurry_vertexMaps_comp φ) (uncurry_labelPoints_comp φ h))) _

/-- Powers of a map that lifts against monomorphisms do. -/
theorem rlp_vertexPower_map {A B : SSet.{0}} {p : A ⟶ B} (hp : (monomorphisms SSet.{0}).rlp p)
    (a : SimplexCategoryᵒᵖ) : (monomorphisms SSet.{0}).rlp ((vertexPower.obj a).map p) := by
  intro K L i hi
  refine ⟨fun {s t} sq => ?_⟩
  have := hp i hi
  have sqv : ∀ v, CommSq (s ≫ vertexPower.π a A v) i p (t ≫ vertexPower.π a B v) := fun v =>
    ⟨by rw [Category.assoc, ← vertexPower.map_π, sq.w_assoc]⟩
  refine CommSq.HasLift.mk' ⟨vertexPower.lift a fun v => (sqv v).lift,
    vertexPower.hom_ext fun v => ?_, vertexPower.hom_ext fun v => ?_⟩
  · rw [Category.assoc, vertexPower.lift_π, (sqv v).fac_left]
  · rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, (sqv v).fac_right]

/-- Maps of levelwise homotopy fibre products lift against monomorphisms when the maps of the
three diagrams do. -/
theorem rlp_hoPullbackFunctor_map {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{0}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (hα : ∀ j, (monomorphisms SSet.{0}).rlp (α.app j))
    (hβ : ∀ j, (monomorphisms SSet.{0}).rlp (β.app j))
    (hγ : ∀ j, (monomorphisms SSet.{0}).rlp (γ.app j)) (h₁ : f ≫ γ = α ≫ f')
    (h₂ : g ≫ γ = β ≫ g') (j : J) :
    (monomorphisms SSet.{0}).rlp ((hoPullbackFunctor.map α β γ h₁ h₂).app j) :=
  hoPullback.rlp_monomorphisms_map _ _ _ (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app]) (hα j) (hβ j) (hγ j)

/-- If the map of targets lifts against monomorphisms at every level, so does the map of full
sub-(∞,2)-categories. -/
theorem rlp_twoObjectsMap (hφ : ∀ M, (monomorphisms SSet.{0}).rlp (φ.app M)) {x : Fin 2 → X.Obj}
    {x' : Fin 2 → X'.Obj} (h : ∀ p, objMap φ (x p) = x' p) (a b : SimplexCategoryᵒᵖ) :
    (monomorphisms SSet.{0}).rlp (((twoObjectsMap φ h).app a).app b) :=
  rlp_hoPullbackFunctor_map (α := Functor.uncurry.map ((splitFirst 1).map φ)) (β := 𝟙 _)
    (γ := Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map φ).app (op ⦋0⦌))))
    (fun _ => hφ _) (fun _ => TrivialFibration.rlp_id _) (fun k => rlp_vertexPower_map (hφ _) k.1)
    (uncurry_vertexMaps_comp φ) (uncurry_labelPoints_comp φ h) (a, op fun _ : Fin 1 => b.unop)

/-- The object of an object of the truncation is natural. -/
theorem objMap_ofTruncObj {y : ((truncation 1 1).obj X).Obj} {y' : ((truncation 1 1).obj X').Obj}
    (h : objMap ((truncation 1 1).map φ) y = y') :
    objMap φ (ofTruncObj X y) = ofTruncObj X' y' := by
  subst h
  exact congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) y) (φ.naturality (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1))))

/-- Two composites of maps of homotopy fibre products agree when their components do. -/
theorem hoPullback_map_map_app {A B C A₁ B₁ C₁ A₂ B₂ C₂ A' B' C' : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C}
    {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    {α₁ : A ⟶ A₁} {β₁ : B ⟶ B₁} {γ₁ : C ⟶ C₁} {α₂ : A ⟶ A₂} {β₂ : B ⟶ B₂} {γ₂ : C ⟶ C₂}
    {α₁' : A₁ ⟶ A'} {β₁' : B₁ ⟶ B'} {γ₁' : C₁ ⟶ C'} {α₂' : A₂ ⟶ A'} {β₂' : B₂ ⟶ B'}
    {γ₂' : C₂ ⟶ C'} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈}
    (hα : α₁ ≫ α₁' = α₂ ≫ α₂') (hβ : β₁ ≫ β₁' = β₂ ≫ β₂') (hγ : γ₁ ≫ γ₁' = γ₂ ≫ γ₂')
    (v : (hoPullback f g) _⦋0⦌) :
    (hoPullback.map (f := f₁) (g := g₁) (f' := f') (g' := g') α₁' β₁' γ₁' h₁ h₂).app (op ⦋0⦌)
        ((hoPullback.map α₁ β₁ γ₁ h₃ h₄).app (op ⦋0⦌) v) =
      (hoPullback.map (f := f₂) (g := g₂) α₂' β₂' γ₂' h₅ h₆).app (op ⦋0⦌)
        ((hoPullback.map α₂ β₂ γ₂ h₇ h₈).app (op ⦋0⦌) v) :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) v)
    ((hoPullback.map_comp α₁ β₁ γ₁ h₃ h₄ α₁' β₁' γ₁' h₁ h₂).trans
      ((hoPullback.map_congr _ _ hα hβ hγ).trans
        (hoPullback.map_comp α₂ β₂ γ₂ h₇ h₈ α₂' β₂' γ₂' h₅ h₆).symm))

/-- Labelled arrows are natural. -/
theorem twoObjectsMap_labelledArrow {x : Fin 2 → ((truncation 1 1).obj X).Obj}
    {x' : Fin 2 → ((truncation 1 1).obj X').Obj}
    (h : ∀ p, objMap ((truncation 1 1).map φ) (x p) = x' p) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((twoObjectsMap φ fun p => objMap_ofTruncObj φ (h p)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (labelledArrow X x i j f) =
      labelledArrow X' x' i j (objMap (homSpaceMapOfEq
        ((truncation 1 1).map φ) (h i) (h j)) f) := by
  refine hoPullback_map_map_app (h₁ := congr_app (uncurry_vertexMaps_comp φ) _)
    (h₂ := congr_app (uncurry_labelPoints_comp φ fun p => objMap_ofTruncObj φ (h p)) _)
    (h₇ := ?_) (h₈ := ?_) ?_ ?_ ?_ f
  · refine congr_app (?_ : lift _ _ ≫ (_ ⊗ₘ _) =
      (curryMap ((truncation 1 1).map φ)).app _ ≫ lift _ _) _
    ext : 1 <;> simp
  · refine congr_app (?_ : lift (objPoint _ (x i)) (objPoint _ (x j)) ≫ _ = 𝟙 _ ≫ lift _ _) _
    rw [← h i, ← h j]
    ext : 1 <;> simp [objPoint_comp_curryMap]
  · exact φ.naturality (levelRelabel ⦋1⦌).op
  · rfl
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => funext fun v => ?_)
    have e := fun z => congrArg (fun t => (ConcreteCategory.hom (t.app d)) z)
      (φ.naturality (levelRelabel ⦋0⦌).op)
    revert v
    exact Fin.forall_fin_two.2 ⟨e q.1, e q.2⟩

/-- **A map of targets that lifts against monomorphisms at every level preserves and reflects right
adjoints with fixed ends.** -/
theorem isRightAdjointArrow_map_iff (hφ : ∀ M, (monomorphisms SSet.{0}).rlp (φ.app M))
    {a b : ((truncation 1 1).obj X).Obj} {a' b' : ((truncation 1 1).obj X').Obj}
    (ha : objMap ((truncation 1 1).map φ) a = a') (hb : objMap ((truncation 1 1).map φ) b = b')
    (f : (((truncation 1 1).obj X).homSpace a b).Obj)
    (g : (((truncation 1 1).obj X).homSpace b a).Obj) :
    IsRightAdjointArrow X' (objMap (homSpaceMapOfEq ((truncation 1 1).map φ) ha hb) f)
        (objMap (homSpaceMapOfEq ((truncation 1 1).map φ) hb ha) g) ↔
      IsRightAdjointArrow X f g := by
  have h : ∀ p, objMap ((truncation 1 1).map φ) (![a, b] p) = ![a', b'] p :=
    Fin.forall_fin_two.2 ⟨ha, hb⟩
  refine Iff.trans ?_ (TrivialFibration.isAdjointPair_iff
    (rlp_twoObjectsMap φ hφ fun p => objMap_ofTruncObj φ (h p)) _ _)
  rw [twoObjectsMap_labelledArrow φ h 0 1 f, twoObjectsMap_labelledArrow φ h 1 0 g]
  rfl

end CobordismProgram
