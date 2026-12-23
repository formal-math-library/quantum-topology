import Canon.HigherCat.DwyerKan.Witnesses.CompleteReflect
import Canon.HigherCat.MoritaGamma.Sanity
import Canon.Lemmas.HigherCat.MoritaRows
import Canon.Lemmas.InfinityCat.PointedObjectsElements

/-!
# Pointed objects and pointed Morita categories of a commutative monoid

A commutative monoid `M` is a symmetric monoidal infinity-category without morphisms other
than identities: the nerve of the category of elements of the functor `{*, 1, …, n} ↦ M^n`.
Its unit object is the unit of `M`, and the unit is its only pointed object, so the pointed
objects form the trivial symmetric monoidal infinity-category.  Hence the pointed Morita
category of `M`, for every number of multiplications, is the point, although `M` itself, the
Morita category with no multiplication, has as many objects as `M` has elements.

## Main statements

* `HigherCat.isPointedObjects_monoidUnitSection`: the pointed objects of `M`.
* `HigherCat.not_isPointedObjects_id_monoid`: `M` is not its own pointed objects.
* `HigherCat.isPointedMoritaGamma_monoid_const_point`: the pointed Morita category of `M` is
  the point.
* `HigherCat.not_isMoritaRows_monoid_const_point`: the Morita `Γ`-object of `M` with no
  multiplication is not the point.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat InfinityCat.SymmetricMonoidalSanity NUpleSimplicialSpace

variable (M : Type u) [CommMonoid M]

/-- The maps of the functor of a commutative monoid `M` on pointed finite sets carry a family
of units of `M` to a family of units. -/
theorem monoidFunctor_map_one {m n : FinPtd.{u}} (f : m ⟶ n) :
    (monoidFunctor M).map f (fun _ => 1) = fun _ => 1 :=
  funext fun j => (Finset.prod_const_one : ∏ i with f i = some j, (1 : M) = 1)

/-- The functor from pointed finite sets to the category of elements of a commutative monoid
`M` that sends `{*, 1, …, n}` to the family of `n` units of `M`. -/
def monoidUnitSection : FinPtd.{u} ⥤ (monoidFunctor M).Elements :=
  elementsSection (monoidFunctor M) (fun _ _ => 1) (monoidFunctor_map_one M)

/-- The pointed objects of the symmetric monoidal infinity-category of a commutative monoid
`M` form the trivial symmetric monoidal infinity-category, the identity of `N(Fin_*)`, with
the families of units as forgetful functor: the unit of `M` is the only pointed object. -/
theorem isPointedObjects_monoidUnitSection :
    IsPointedObjects (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) (𝟙 NFin.{u})
      (nerveMap (monoidUnitSection M)) :=
  isPointedObjects_nerveMap_elementsSection (monoidFunctor M) (fun _ _ => 1)
    (monoidFunctor_map_one M)

/-- The symmetric monoidal infinity-category of a commutative monoid `M` with two different
elements is not its own symmetric monoidal infinity-category of pointed objects: an element
other than the unit has no pointing. -/
theorem not_isPointedObjects_id_monoid {x y : M} (hxy : x ≠ y) :
    ¬ IsPointedObjects (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M)))
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) (𝟙 _) :=
  not_isPointedObjects_id_nerveMap_π (monoidFunctor M)
    (x := fun _ => x) (y := fun _ => y) fun h => hxy (congrFun h 0)

/-- The powers of the symmetric monoidal infinity-category of a commutative monoid `M`, with
discrete levels, are presented by the rows constant at `M`: a symmetric monoidal
`(∞, 1)`-category whose objects at `⟨k⟩` are the families of `k` elements of `M`. -/
theorem isRowPresentation_monoid :
    IsRowPresentation (m := 0) (constRows 0 (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))))
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) :=
  isRowPresentation_of_isAlgRows (fun _ => isSymmetricMonoidal_monoid M)
    ((isAlgRows_constRows_zero_iff _ 0 _).2 (isAlgGamma_discreteSpace_deltaPower _
      (exists_partialOrder_iso_deltaPower_elements (monoidFunctor M))))

/-- The pointed Morita category of a commutative monoid `M`, for every number `n` of
multiplications, is the point: the unit of `M` is the only pointed object, and it has exactly
one algebra structure. -/
theorem isPointedMoritaGamma_monoid_const_point (n : ℕ) :
    IsPointedMoritaGamma (m := 0)
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) :=
  ⟨_, _, _, constRows 0 (𝟙 NFin.{u}), (Functor.const _).map (nerveMap (monoidUnitSection M)),
    isRowPresentation_monoid M, fun _ => isPointedObjects_monoidUnitSection M,
    isMoritaRows_id_const_point n 0⟩

/-- For a commutative monoid `M` with two different elements, the constant `Γ`-object at the
point is not a Morita `Γ`-object, with no multiplication, of the rows constant at `M`: the
Morita category with no multiplication is `M` itself, with discrete levels, and different
elements of `M` are not equivalent objects.  So the Morita category of `M` differs from its
pointed Morita category. -/
theorem not_isMoritaRows_monoid_const_point {x y : M} (hxy : x ≠ y) :
    ¬ IsMoritaRows (m := 0) (constRows 0 (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M)))) 0
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1 + 0) (Δ[0] : SSet.{u}))) := fun h => by
  have hpt := h.isCompleteNFoldSegal_obj (1 : ℕ)
  have hD := MoritaGammaSanity.isCompleteNFoldSegal_obj_of_isMoritaGamma _
    (MoritaGammaSanity.isMoritaGamma_monoid_zero M) (1 : ℕ)
  obtain ⟨-, Y, i, hY, hi⟩ := h
  obtain ⟨e⟩ := MoritaGammaSanity.isAlgGamma_nonempty_iso _
    (isAlgGamma_discreteSpace_deltaPower _
      (exists_partialOrder_iso_deltaPower_elements (monoidFunctor M)))
    ((isAlgRows_constRows_zero_iff _ 0 Y).1 hY)
  obtain ⟨ev, -⟩ := exists_vertexEquiv_deltaPower (monoidFunctor M)
  obtain ⟨P, _, ⟨eP⟩⟩ := exists_partialOrder_iso_deltaPower_elements (monoidFunctor M) (1 : ℕ)
  have hg : IsDwyerKanEquivalence (e.hom.app (1 : ℕ) ≫ i.app (1 : ℕ)) :=
    IsDwyerKanEquivalence.isIso_comp (e.hom.app (1 : ℕ)) (hi (1 : ℕ)).2.2
  have key : ∀ a b : (discreteSpace.obj (deltaPower (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 (1 : ℕ) : SSet.{u})).Obj,
      a = b := fun a b => by
    have h0 : objMap (e.hom.app (1 : ℕ) ≫ i.app (1 : ℕ)) a =
        objMap (e.hom.app (1 : ℕ) ≫ i.app (1 : ℕ)) b :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have h1 : IsEquivalentObj (discreteSpace.obj _) a b :=
      hg.isEquivalentObj_of_map hD hpt (h0 ▸ IsEquivalentObj.refl _ _)
    have h2 : IsEquivalentObj (discreteSpace.obj (nerve P))
        (nerveEquiv.symm (nerveEquiv (eP.inv.app (op ⦋0⦌) a)))
        (nerveEquiv.symm (nerveEquiv (eP.inv.app (op ⦋0⦌) b))) :=
      IsEquivalentObj.map (discreteSpace.map eP.inv) h1
    have h3 := nerveEquiv.injective ((isEquivalentObj_nerve_partialOrder_iff _ _).1 h2)
    have h4 := congrArg (eP.hom.app (op ⦋0⦌)) h3
    have h5 : ∀ c, eP.hom.app (op ⦋0⦌) (eP.inv.app (op ⦋0⦌) c) = c := fun c =>
      congrFun (congrArg (fun φ => (φ.app (op ⦋0⦌) : _ → _)) eP.inv_hom_id) c
    exact (h5 a).symm.trans (h4.trans (h5 b))
  exact hxy (congrFun ((ev (1 : ℕ)).symm.injective
    (key ((ev (1 : ℕ)).symm fun _ => x) ((ev (1 : ℕ)).symm fun _ => y))) ⟨0, Nat.one_pos⟩)

end HigherCat
