import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairCategory
import Canon.Lemmas.InfinityCat.CoherentHomotopyCoCartesian
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# The correspondence of the pairs over the interval

The coherent nerve of the subcategory of pairs with a fixed member lies over the nerve of the
order with two elements, pairs over the first and one-member families over the second, and maps
to the operad of presentable quasicategories injectively.

## Main definitions

* `FieldTheoryResults.SurfaceTFT.PairCategory.side V`: the functor to the order with two elements.
* `FieldTheoryResults.SurfaceTFT.PairCategory.Correspondence V`: the coherent nerve, with
  `FieldTheoryResults.SurfaceTFT.PairCategory.toInterval V` and
  `FieldTheoryResults.SurfaceTFT.PairCategory.toOperad V`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat InfinityCat.PresentableFamily

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

variable (V : PresentableObj.{w, u})

/-- The order with two elements, with objects in the universe of the correspondence and maps in
that of its mapping objects. -/
abbrev Side : Type (u + 1) :=
  InducedCategory (ULift.{u} (Fin 2)) fun s : ULift.{u + 1} (Fin 2) => ULift.up.{u} s.down

/-- There is at most one map between two sides. -/
theorem side_hom_subsingleton {s t : Side.{u}} : Subsingleton (s ⟶ t) :=
  ⟨fun _ _ => InducedCategory.Hom.ext (Subsingleton.elim _ _)⟩

/-- The side of an object: `0` for the pairs, `1` for the families with one member. -/
def sideOf : PresentableObj.{w, u} ⊕ PresentableObj.{w, u} → Side.{u} :=
  Sum.elim (fun _ => ⟨0⟩) fun _ => ⟨1⟩

/-- A member goes from a side to a later one. -/
theorem sideOf_le {x y : (subcategory V).Obj} {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom x y : SSet.{u}).obj d) : (sideOf x).down ≤ (sideOf y).down := by
  obtain ⟨v, hv⟩ := v
  rcases x with A | A <;> rcases y with B | B
  · exact le_rfl
  · exact Fin.zero_le (1 : Fin 2)
  · exact False.elim hv
  · exact le_rfl

/-- The functor to the order with two elements. -/
def side : (subcategory V).Obj ⥤ Side.{u} where
  obj := sideOf
  map {_ _} f :=
    InducedCategory.homMk (homOfLE (ULift.up_le.2 (sideOf_le V (d := op ⦋0⦌) ⟨_, f.2⟩)))
  map_id _ := side_hom_subsingleton.elim _ _
  map_comp _ _ := side_hom_subsingleton.elim _ _

/-- The functor to the order with two elements is constant on edges. -/
theorem isConstantOnEdges_side : CoherentNerve.IsConstantOnEdges (side V) :=
  fun _ _ _ => side_hom_subsingleton.elim _ _

/-- The coherent nerve of the pairs with a fixed member. -/
abbrev Correspondence : SSet.{u + 1} :=
  SimplicialNerve (subcategory V).Obj

/-- The map to the interval. -/
def toInterval : Correspondence V ⟶ nerve Side.{u} where
  app d := ↾fun S => CoherentNerve.toNerveApp (isConstantOnEdges_side V) d.unop.len S
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun S =>
    CoherentNerve.toNerveApp_naturality (isConstantOnEdges_side V) g.unop S

/-- The map to the operad of presentable quasicategories. -/
def toOperad : Correspondence V ⟶ PrLTensor.{w, u} :=
  CoherentNerve.mapOfEnriched (subcategory V).inclusion

/-- The family of an object determines it. -/
theorem familyOf_injective : Function.Injective (familyOf V) := by
  rintro (A | A) (B | B) h
  · exact congrArg Sum.inl (congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 2))
  · exact absurd (congrArg (fun X : PresentableFamily.subcategory.{w, u}.Obj => X.1) h)
      (show (2 : ℕ) ≠ 1 by decide)
  · exact absurd (congrArg (fun X : PresentableFamily.subcategory.{w, u}.Obj => X.1) h)
      (show (1 : ℕ) ≠ 2 by decide)
  · exact congrArg Sum.inr (congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1))

/-- The inclusion of the subcategory is injective on mapping objects. -/
theorem inclusion_map_injective (x y : (subcategory V).Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (((subcategory V).inclusion.map x y).app d) :=
  fun _ _ h => Subtype.ext h

/-- The map to the operad is injective. -/
theorem toOperad_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((toOperad V).app d) :=
  CoherentNerve.comp_injective (G := (subcategory V).inclusion) (familyOf_injective V)
    (inclusion_map_injective V)

end FieldTheoryResults.SurfaceTFT.PairCategory
