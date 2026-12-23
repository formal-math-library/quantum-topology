import Canon.HigherCat.Gamma
import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.IsoNerveSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The 2-uple simplicial space of a simplicial category

A simplicial category `G`, thought of as the chains of 1-morphisms of a bicategory with the
2-morphisms between chains with the same objects, gives a 2-uple simplicial space whose level
`(p, q)` is the nerve of the groupoid of the chains of `q` arrows of `G p` and their
isomorphisms, that is, the level `q` of the classification diagram of `G p`.

Its levels are Kan complexes, it is a Segal space in the second direction, and it is globular as
soon as every arrow of `G 0` is an isomorphism. So the only further condition for a 2-fold Segal
space is the Segal condition in the first direction.

## Main definitions

* `CobordismGeneral.Algebras.doubleNerveFunctor`: the construction, as a functor.
* `CobordismGeneral.Algebras.doubleNerve G`: its value at `G`.
* `CobordismGeneral.Algebras.gammaDoubleNerve G`: the construction applied value by value to a
  functor from Segal's category to simplicial categories.

## Main results

* `CobordismGeneral.Algebras.kanComplex_doubleNerve_obj`
* `CobordismGeneral.Algebras.isSegalSpace_doubleNerve_slice_one`
* `CobordismGeneral.Algebras.isNFoldSegal_doubleNerve`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismGeneral.Algebras

/-- The 2-uple simplicial space of a simplicial category, as a functor: classification diagrams
in every degree, read with the degree as the first direction and the length of the chains as
the second. -/
def doubleNerveFunctor :
    (SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) ⥤ NUpleSimplicialSpace.{max u v} 2 :=
  (Functor.whiskeringRight _ _ _).obj isoNerveFunctor ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      ((pairIndexFunctor (0 : Fin 2) 1).op ⋙ (prodOpEquiv SimplexCategory).functor)

/-- The 2-uple simplicial space of a simplicial category `G`: its level `(p, q)` is the level
`q` of the classification diagram of `G p`. -/
abbrev doubleNerve (G : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) : NUpleSimplicialSpace.{max u v} 2 :=
  doubleNerveFunctor.obj G

/-- The functor from Segal's category to 2-uple simplicial spaces of a functor from Segal's
category to simplicial categories, value by value. -/
abbrev gammaDoubleNerve (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) :
    SegalGamma ⥤ NUpleSimplicialSpace.{max u v} 2 :=
  G ⋙ doubleNerveFunctor

variable (G : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- The levels of the 2-uple simplicial space of a simplicial category are Kan complexes. -/
theorem kanComplex_doubleNerve_obj (k : Fin 2 → SimplexCategory) :
    SSet.KanComplex ((doubleNerve G).obj (op k)) :=
  kanComplex_isoNerve_obj _ _

/-- The slice in the second direction is the classification diagram of one of the categories. -/
def doubleNerveSliceOneIso (k : Fin 2 → SimplexCategory) :
    (doubleNerve G).slice 1 k ≅ isoNerve (G.obj (op (k 0))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} θ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (isoNerveMap (G.map (𝟙 (op (k 0)))).toFunctor).app a ≫
      (isoNerve (G.obj (op (k 0)))).map θ = (isoNerve (G.obj (op (k 0)))).map θ
    rw [G.map_id]
    exact Category.id_comp _

/-- The slice in the first direction: the groupoids of chains of a fixed length. -/
def doubleNerveSliceZeroIso (k : Fin 2 → SimplexCategory) :
    (doubleNerve G).slice 0 k ≅
      G ⋙ isoNerveFunctor ⋙ (evaluation _ _).obj (op (k 1)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} θ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (isoNerveMap (G.map θ).toFunctor).app (op (k 1)) ≫
      (isoNerve (G.obj b)).map (𝟙 (op (k 1))) = (isoNerveMap (G.map θ).toFunctor).app (op (k 1))
    rw [(isoNerve (G.obj b)).map_id]
    exact Category.comp_id _

/-- In the second direction the space is a Segal space, for every value of the first index. -/
theorem isSegalSpace_doubleNerve_slice_one (k : Fin 2 → SimplexCategory) :
    IsSegalSpace ((doubleNerve G).slice 1 k) :=
  (isSegalSpace_isoNerve _).of_iso (doubleNerveSliceOneIso G k).symm

/-- When every arrow of `G 0` is an isomorphism, the space is globular: behind an index `0` it
is essentially constant. -/
theorem isEssentiallyConstant_doubleNerve_freeze (hG : IsGroupoid (G.obj (op ⦋0⦌)))
    (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ doubleNerve G) := by
  intro l
  fin_cases i
  · change IsWeakEquivalence ((isoNerveMap (G.map (𝟙 (op ⦋0⦌))).toFunctor).app _ ≫
      (isoNerve (G.obj (op ⦋0⦌))).map ((l 1).const ⦋0⦌ 0).op)
    rw [G.map_id]
    erw [Category.id_comp]
    exact isWeakEquivalence_isoNerve_map _ _
  · change IsWeakEquivalence ((isoNerveMap (G.map (𝟙 (op (k 0)))).toFunctor).app _ ≫
      (isoNerve (G.obj (op (k 0)))).map (𝟙 (op ⦋0⦌)))
    rw [G.map_id, (isoNerve (G.obj (op (k 0)))).map_id]
    erw [Category.id_comp]
    exact isWeakEquivalence_id _

/-- A simplicial category whose category of objects is a groupoid and whose groupoids of chains
of each length satisfy the Segal condition gives a 2-fold Segal space. -/
theorem isNFoldSegal_doubleNerve (hG : IsGroupoid (G.obj (op ⦋0⦌)))
    (hSegal : ∀ q : SimplexCategoryᵒᵖ,
      IsSegalSpace (G ⋙ isoNerveFunctor ⋙ (evaluation _ _).obj q)) :
    IsNFoldSegal (doubleNerve G) := by
  refine ⟨fun i k => ?_, isEssentiallyConstant_doubleNerve_freeze G hG⟩
  fin_cases i
  · exact (hSegal _).of_iso (doubleNerveSliceZeroIso G k).symm
  · exact isSegalSpace_doubleNerve_slice_one G k

/-- An object of the 2-uple simplicial space given by an object of `G 0`. -/
def doubleNervePoint (a : G.obj (op ⦋0⦌)) : (doubleNerve G).Obj :=
  isoNervePoint a

/-- Every object comes from exactly one object of `G 0`. -/
theorem bijective_doubleNervePoint : Function.Bijective (doubleNervePoint G) :=
  ⟨isoNervePoint_injective, fun x => ⟨isoNerveObj x, isoNervePoint_isoNerveObj x⟩⟩

variable {G}

/-- A map of simplicial categories sends the object of `a` to the object of its image. -/
theorem doubleNerveFunctor_map_doubleNervePoint {G' : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}}
    (η : G ⟶ G') (a : G.obj (op ⦋0⦌)) :
    ((doubleNerveFunctor.map η).app (op (zeroIndex 2))).app (op ⦋0⦌) (doubleNervePoint G a) =
      doubleNervePoint G' ((η.app (op ⦋0⦌)).toFunctor.obj a) :=
  isoNerveMap_app_isoNervePoint _ _

end CobordismGeneral.Algebras
