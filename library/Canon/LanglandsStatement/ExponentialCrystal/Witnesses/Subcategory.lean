import Canon.InfinityCat.SimplicialSubcategory
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# Maps to the coherent nerve of a simplicial subcategory

A map to the coherent nerve of a simplicial category, with objects of a simplicial subcategory over
the vertices, comes from the subcategory when all its values on chains of paths do.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CoherentNerve

namespace InfinityCat.SimplicialSubcategory

variable {C O : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  (P : SimplicialSubcategory C O)

theorem inclusion_injective (x y : P.Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((P.inclusion.map x y).app d) :=
  fun _ _ e => Subtype.ext e

/-- Diagrams in a simplicial subcategory with the same objects are equal when they are in the
ambient category. -/
theorem eq_of_comp_inclusion_eq {J : Type u} [LinearOrder J]
    {T T' : EnrichedFunctor SSet.{u} (SimplicialThickening J) P.Obj} (hobj : T.obj = T'.obj)
    (h : T.comp SSet P.inclusion = T'.comp SSet P.inclusion) : T = T' := by
  obtain ⟨obj, map, hid, hcomp⟩ := T
  obtain ⟨obj', map', hid', hcomp'⟩ := T'
  obtain rfl : obj = obj' := hobj
  obtain rfl : map = map' := by
    funext i j
    ext d s
    exact P.inclusion_injective _ _ d (ConcreteCategory.congr_hom
      (congr_app (congrFun₂ (eq_of_heq (EnrichedFunctor.mk.inj h).2) i j) d) s)
  rfl

/-- A map whose values on chains of paths are members comes from the subcategory. -/
theorem exists_comp_mapOfEnriched_eq {K : SSet.{u + 1}} (A : K ⟶ SimplicialNerve C)
    (o : K _⦋0⦌ → O)
    (ho : ∀ (d : SimplexCategoryᵒᵖ) (σ : K.obj d) (a : ULift.{u} (Fin (d.unop.len + 1))),
      (A.app d σ).obj ⟨a⟩ = P.obj (o (K.map (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ)))
    (h : ∀ (d : SimplexCategoryᵒᵖ) (σ : K.obj d) (a b : ULift.{u} (Fin (d.unop.len + 1)))
      (e : SimplexCategoryᵒᵖ) (s : (Chains a b).obj e),
      sCast (ho d σ a) (ho d σ b) (((A.app d σ).map ⟨a⟩ ⟨b⟩).app e s) ∈ (P.hom _ _).obj e) :
    ∃ F : K ⟶ SimplicialNerve P.Obj, F ≫ mapOfEnriched P.inclusion = A ∧
      ∀ (d : SimplexCategoryᵒᵖ) (σ : K.obj d) (a : ULift.{u} (Fin (d.unop.len + 1))),
        (F.app d σ).obj ⟨a⟩ = o (K.map (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ) := by
  choose T hT hTA using fun (d : SimplexCategoryᵒᵖ) (σ : K.obj d) =>
    exists_comp_eq_with_obj (G := P.inclusion) P.inclusion_injective (A.app d σ) _
      (ho d σ) fun a b e s => ⟨⟨_, h d σ a b e s⟩, rfl⟩
  refine ⟨{ app := fun d => ↾(T d)
            naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun σ => ?_ }, ?_, hT⟩
  · refine P.eq_of_comp_inclusion_eq (funext fun a => (hT d' _ a.as).trans ?_) ?_
    · refine Eq.trans ?_ (hT d σ _).symm
      refine congrArg o ((Functor.map_comp_apply K _ _ σ).symm.trans ?_)
      exact congrArg (fun φ => K.map φ σ) rfl
    · exact (hTA d' _).trans ((NatTrans.naturality_apply A θ σ).trans
        (congrArg ((SimplicialNerve C).map θ) (hTA d σ)).symm)
  · exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (hTA d))

end InfinityCat.SimplicialSubcategory
