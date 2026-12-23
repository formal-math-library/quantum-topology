import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.ZeroSheaf

/-!
# Data for families that restrict, and for families that do not

Constant families of sheaves as maps of two variables, the category with two objects and one map
between them, and the functor on it that sends that map to the collapse of a pointed set with one
position.

## Main definitions and results

* `DerivedGeometry.uncurry_const_family`
* `DerivedGeometry.twoObjects`, `DerivedGeometry.collapseIndex`,
  `DerivedGeometry.collapsingPair`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- The map of two variables of a constant family. -/
theorem uncurry_const_family {K E Y : SSet.{u}} (F : K ⟶ E) :
    MonoidalClosed.uncurry (SSet.const (X := Y) (homVertexEquiv K E F)) = fst K Y ≫ F := by
  have h : homVertexEquiv K E F =
      SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ F)) := by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have h' : SSet.const (X := Y) (homVertexEquiv K E F) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ MonoidalClosed.curry (fst K Δ[0] ≫ F) := by
    rw [h]
    ext d y
    refine ((NatTrans.naturality_apply (MonoidalClosed.curry (fst K Δ[0] ≫ F)) _ _).symm.trans ?_)
    exact congrArg (ConcreteCategory.hom ((MonoidalClosed.curry (fst K Δ[0] ≫ F)).app d))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
  rw [h', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_fst_assoc]

/-- The category with two objects and one map between them that is not an identity. -/
structure twoObjects : Type 1 where
  /-- The object, as `0` or `1`. -/
  val : Fin 2
  deriving DecidableEq

instance instCategoryTwoObjects : Category.{0} twoObjects where
  Hom a b := PLift (a.val ≤ b.val)
  id a := ⟨le_refl a.val⟩
  comp f g := ⟨le_trans f.down g.down⟩

/-- The map between the two objects. -/
abbrev twoObjects.arrow : op (⟨1⟩ : twoObjects) ⟶ op (⟨0⟩ : twoObjects) :=
  Quiver.Hom.op (⟨zero_le_one' (Fin 2)⟩ : (⟨0⟩ : twoObjects) ⟶ ⟨1⟩)

/-- The functor that keeps one position on the identities and collapses it on the other map. -/
def collapseIndex : twoObjectsᵒᵖ ⥤ FinPtd.{1} where
  obj _ := FinPtd.of 1
  map {a b} _ := if a.unop = b.unop then 𝟙 _ else (fun _ => none : FinPtd.of.{1} 1 ⟶ FinPtd.of 1)
  map_id a := if_pos rfl
  map_comp {a b c} f g := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨⟨c⟩⟩ := c
    have hf : b ≤ a := f.unop.down
    have hg : c ≤ b := g.unop.down
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- The functor to pairs of an object and a pointed finite set given by `collapseIndex`. -/
abbrev collapsingPair : twoObjectsᵒᵖ ⥤ twoObjectsᵒᵖ × FinPtd.{1} :=
  (𝟭 twoObjectsᵒᵖ).prod' collapseIndex

/-- The collapse is not the identity. -/
theorem collapseIndex_arrow_ne :
    collapseIndex.map twoObjects.arrow ≠ 𝟙 (FinPtd.of.{1} 1) := by
  intro h
  have h0 : (op (⟨1⟩ : twoObjects)).unop ≠ (op (⟨0⟩ : twoObjects)).unop := by decide
  have h2 : collapseIndex.map twoObjects.arrow =
      (fun _ => none : FinPtd.of.{1} 1 ⟶ FinPtd.of 1) := rfl
  have h1 := congrFun (h2.symm.trans h) (0 : Fin 1)
  exact Option.some_ne_none _ h1.symm

end DerivedGeometry

end
