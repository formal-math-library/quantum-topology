import Canon.Lemmas.ComplementaryLemmas.TCPresentation.Delooping

/-!
# Products of arrows read one level up

In the `Γ`-object of a commutative monoid `M` with one object the arrows are the elements of `M`.
Read in the space of all arrows, as the presentations of the 3-category of finite tensor categories
read their morphisms, the arrow `z` is a monoidal product of `x` and `y` exactly when `z = x + y`.

## Main result

* `ComplementaryLemmas.TCPresentation.isTensorObj_homSpaceArrow_iff`.
-/

namespace ComplementaryLemmas.TCPresentation

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.deloopGamma TensorCat
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

universe w

variable {M : Type w} [AddCommMonoid M]

/-- Two arrows of a value of the `Γ`-object of a commutative monoid with one object agree in the
space of all arrows exactly when they have the same tuple. -/
theorem objMap_homSpaceArrow_eq_iff {m : ℕ}
    {x y x' y' : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj}
    (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj)
    (v : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x' y').Obj) :
    objMap (homSpaceArrow _ x y) u = objMap (homSpaceArrow _ x' y') v ↔
      homEquiv M m x y u = homEquiv M m x' y' v := by
  obtain rfl : x = x' := (instUniqueObj M m).instSubsingleton.elim x x'
  obtain rfl : y = y' := (instUniqueObj M m).instSubsingleton.elim y y'
  let N := nerve (SingleObj (Multiplicative (Fin m → M)))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : discreteSpace.homObjEquiv N x y u = discreteSpace.homObjEquiv N x y v :=
      SSet.Edge.ext (show discreteSpace.homEdge N x y u = discreteSpace.homEdge N x y v from h)
    rw [(discreteSpace.homObjEquiv N x y).injective h1]
  · rw [(homEquiv M m x y).injective h]

/-- A morphism of `Γ` acts on the space of all arrows by pushing the tuples of arrows forward. -/
theorem objMap_arrowsFunctor_map {m k : SegalGamma} (f : m ⟶ k)
    {x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj}
    (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj) :
    objMap ((deloopGamma.obj (AddCommMonCat.of M) ⋙ arrowsFunctor 0).map f)
        (objMap (homSpaceArrow _ x y) u) =
      objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap ((deloopGamma.obj (AddCommMonCat.of M)).map f) x y) u) := by
  have h := discreteSpace.homObjEquiv_homSpaceMap
    (N := nerve (SingleObj (Multiplicative (Fin m → M))))
    (M := nerve (SingleObj (Multiplicative (Fin k → M)))) x y
    (nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M)) (Multiplicative (Fin k → M))
      (gammaPushHom f.hom.toFun))) u
  exact (congrArg SSet.Edge.edge h).symm

/-- Every object of the space of all arrows is an arrow. -/
theorem exists_objMap_homSpaceArrow_eq {m : SegalGamma}
    (p : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ arrowsFunctor 0).obj m).Obj) :
    ∃ u, objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj m) (point M m)
      (point M m)) u = p := by
  let N := nerve (SingleObj (Multiplicative (Fin m → M)))
  let e : N.Edge (point M m) (point M m) := SSet.Edge.mk p
    ((instUniqueObj M m).instSubsingleton.elim _ _) ((instUniqueObj M m).instSubsingleton.elim _ _)
  refine ⟨(discreteSpace.homObjEquiv N _ _).symm e, ?_⟩
  exact congrArg SSet.Edge.edge ((discreteSpace.homObjEquiv N _ _).apply_symm_apply e)

/-- In the `Γ`-object of a commutative monoid with one object the arrow `z`, read in the space of
all arrows, is a monoidal product of the arrows `x` and `y` exactly when `z = x + y`. -/
theorem isTensorObj_homSpaceArrow_iff (x y z : M) :
    IsTensorObj (deloopGamma.obj (AddCommMonCat.of M) ⋙ arrowsFunctor 0)
      (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
        (deloopGamma.arrow M x))
      (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
        (deloopGamma.arrow M y))
      (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
        (deloopGamma.arrow M z)) ↔ z = x + y := by
  have key : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj (2 : ℕ)).homSpace (point M 2)
        (point M 2)).Obj) (a : M),
      IsEquivalentObj ((deloopGamma.obj (AddCommMonCat.of M) ⋙ arrowsFunctor 0).obj (1 : ℕ))
          (objMap ((deloopGamma.obj (AddCommMonCat.of M) ⋙ arrowsFunctor 0).map f)
            (objMap (homSpaceArrow _ _ _) u))
          (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
            (deloopGamma.arrow M a)) ↔
        gammaPush f.hom.toFun (homEquiv M 2 _ _ u) 0 = a := by
    intro f u a
    rw [objMap_arrowsFunctor_map]
    refine Iff.trans ⟨fun h => congrArg (π₀DiscreteEquiv _) h, fun h => congrArg SSet.π₀.mk h⟩
      ((objMap_homSpaceArrow_eq_iff _ _).trans ?_)
    rw [homEquiv_arrow, homEquiv_map, funext_iff]
    exact ⟨fun h => h 0, fun h j => by rwa [Subsingleton.elim j 0]⟩
  constructor
  · rintro ⟨p, h₁, h₂, h₃⟩
    obtain ⟨u, rfl⟩ := exists_objMap_homSpaceArrow_eq p
    have e₁ := (key (SegalGamma.segalMorphism 2 0) u x).1 h₁
    have e₂ := (key (SegalGamma.segalMorphism 2 1) u y).1 h₂
    have e₃ := (key foldMorphism u z).1 h₃
    rw [← e₁, ← e₂, ← e₃, gammaPush_fold_eq_add, gammaPush_segalMorphism, gammaPush_segalMorphism]
  · rintro rfl
    obtain ⟨u, hu⟩ := (homEquiv M 2 (point M 2) (point M 2)).surjective ![x, y]
    refine ⟨objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (2 : ℕ)) _ _) u,
      (key (SegalGamma.segalMorphism 2 0) u x).2 ?_, (key (SegalGamma.segalMorphism 2 1) u y).2 ?_,
      (key foldMorphism u (x + y)).2 ?_⟩
    · rw [hu, gammaPush_segalMorphism]
      rfl
    · rw [hu, gammaPush_segalMorphism]
      rfl
    · rw [hu, gammaPush_fold_eq_add]
      rfl

end ComplementaryLemmas.TCPresentation
