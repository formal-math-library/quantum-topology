import Canon.HigherCat.ArrowSpace

/-!
# Identities, composition and induced maps in spaces of arrows

For an (n+1)-uple simplicial space `X` the space of arrows `X.homSpace x y` between two objects
carries the identity arrows, and composition is recorded by the n-uple simplicial spaces of
composition witnesses, formed from `X_{2, •}` in the way the spaces of arrows are formed from
`X_{1, •}`. A map of (n+1)-uple simplicial spaces induces maps of spaces of arrows.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.idHom X x`: the identity arrow of an object.
* `HigherCat.NUpleSimplicialSpace.compSpace X x y z`, with its three face maps `compFirst`,
  `compSecond`, `compComposite` and the degenerate witness `idComp`.
* `HigherCat.NUpleSimplicialSpace.homSpaceMap f x y`: the map induced on spaces of arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The identity arrow of an object `x`, as an object of the space of arrows from `x` to `x`:
the degenerate point of `X_{1, 0, …, 0}` on `x`, with constant paths. -/
noncomputable def idHom (x : X.Obj) : (X.homSpace x x).Obj :=
  SSet.yonedaEquiv (hoPullback.lift
    (a := (X.objPoint x).app (op (zeroIndex n)) ≫ (X.curry.σ 0).app (op (zeroIndex n)))
    (b := 𝟙 Δ[0]) (by
      have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
        fun j => Subsingleton.elim _ _
      have h' : X.objPoint x ≫ X.curry.σ 0 ≫
          lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
          lift (X.objPoint x) (X.objPoint x) := by
        ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun t => t.app (op (zeroIndex n))) h').trans (Category.id_comp _).symm)))

/-- The n-uple simplicial space of composition witnesses over three objects `x`, `y`, `z`: its
level `k` is the homotopy fibre, over the degenerate images of `x`, `y`, `z`, of the map
`X_{2, k} ⟶ X_{0, k} × X_{0, k} × X_{0, k}` sending a triangle to its three vertices. -/
noncomputable def compSpace (x y z : X.Obj) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
    (lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z)))

/-- The composition witness for the identity arrow of `x` composed with itself: the doubly
degenerate point of `X_{2, 0, …, 0}` on `x`, with constant paths. -/
noncomputable def idComp (x : X.Obj) : (X.compSpace x x x).Obj :=
  SSet.yonedaEquiv (hoPullback.lift
    (a := (X.objPoint x).app (op (zeroIndex n)) ≫
      (X.curry.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app (op (zeroIndex n)))
    (b := 𝟙 Δ[0]) (by
      have h : ∀ j : Fin 3, SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 =
          𝟙 ⦋0⦌ := fun j => Subsingleton.elim _ _
      have h' : X.objPoint x ≫ X.curry.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op ≫
          lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
            (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
              (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) =
          lift (X.objPoint x) (lift (X.objPoint x) (X.objPoint x)) := by
        ext : 1
        · simp [← Functor.map_comp, ← op_comp, h]
        · ext : 1 <;> simp [← Functor.map_comp, ← op_comp, h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun t => t.app (op (zeroIndex n))) h').trans (Category.id_comp _).symm)))

/-- The first arrow of a composition witness: the edge of the triangle from vertex `0` to
vertex `1`. -/
noncomputable def compFirst (x y z : X.Obj) : X.compSpace x y z ⟶ X.homSpace x y :=
  hoPullbackFunctor.map (X.curry.δ 2) (𝟙 _) (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (by
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The second arrow of a composition witness: the edge of the triangle from vertex `1` to
vertex `2`. -/
noncomputable def compSecond (x y z : X.Obj) : X.compSpace x y z ⟶ X.homSpace y z :=
  hoPullbackFunctor.map (X.curry.δ 0) (𝟙 _) (snd _ _)
    (by
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The composite arrow of a composition witness: the edge of the triangle from vertex `0` to
vertex `2`. -/
noncomputable def compComposite (x y z : X.Obj) : X.compSpace x y z ⟶ X.homSpace x z :=
  hoPullbackFunctor.map (X.curry.δ 1) (𝟙 _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (by
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The first arrow of the degenerate composition witness on `x` is the identity arrow. -/
theorem compFirst_idComp (x : X.Obj) :
    ((X.compFirst x x x).app (op (zeroIndex n))).app (op ⦋0⦌) (X.idComp x) = X.idHom x := by
  unfold idComp idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((X.compFirst x x x).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [compFirst, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, ← NatTrans.comp_app]
    congr 2
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp, ← op_comp]
    congr 2
    exact Subsingleton.elim _ _
  · exact Category.comp_id _

/-- The second arrow of the degenerate composition witness on `x` is the identity arrow. -/
theorem compSecond_idComp (x : X.Obj) :
    ((X.compSecond x x x).app (op (zeroIndex n))).app (op ⦋0⦌) (X.idComp x) = X.idHom x := by
  unfold idComp idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((X.compSecond x x x).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [compSecond, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, ← NatTrans.comp_app]
    congr 2
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp, ← op_comp]
    congr 2
    exact Subsingleton.elim _ _
  · exact Category.comp_id _

/-- The composite arrow of the degenerate composition witness on `x` is the identity arrow. -/
theorem compComposite_idComp (x : X.Obj) :
    ((X.compComposite x x x).app (op (zeroIndex n))).app (op ⦋0⦌) (X.idComp x) = X.idHom x := by
  unfold idComp idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((X.compComposite x x x).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [compComposite, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, ← NatTrans.comp_app]
    congr 2
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp, ← op_comp]
    congr 2
    exact Subsingleton.elim _ _
  · exact Category.comp_id _

variable {X} {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The image of an object under a map of n-uple simplicial spaces. -/
abbrev objMap {m : ℕ} {X Y : NUpleSimplicialSpace.{u} m} (f : X ⟶ Y) (x : X.Obj) : Y.Obj :=
  (f.app (op (zeroIndex m))).app (op ⦋0⦌) x

/-- A map of (n+1)-uple simplicial spaces, as a map of simplicial objects in n-uple simplicial
spaces. -/
def curryMap (f : X ⟶ Y) : X.curry ⟶ Y.curry :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ f))

/-- A map of (n+1)-uple simplicial spaces carries the degenerate images of an object to those
of its image. -/
theorem objPoint_comp_curryMap (f : X ⟶ Y) (x : X.Obj) :
    X.objPoint x ≫ (curryMap f).app (op ⦋0⦌) = Y.objPoint (objMap f x) := by
  ext k : 2
  refine (SSet.const_comp
    ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
    (f.app (op ((consFunctor n).obj (⦋0⦌, k.unop))))).trans ?_
  congr 1
  exact congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op)

/-- The map induced by a map `f` of (n+1)-uple simplicial spaces on the spaces of arrows between
two objects and between their images. -/
noncomputable def homSpaceMap (f : X ⟶ Y) (x y : X.Obj) :
    X.homSpace x y ⟶ Y.homSpace (objMap f x) (objMap f y) :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋1⦌)) (𝟙 _)
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌))
    (by ext : 1 <;> simp)
    (by ext : 1 <;> simp [objPoint_comp_curryMap])

variable (X)

/-- The identity map of an (n+1)-uple simplicial space is the identity map of the associated
simplicial object in n-uple simplicial spaces. -/
theorem curryMap_id : curryMap (𝟙 X) = 𝟙 X.curry := by
  ext a k : 4
  rfl

/-- The identity map induces the identity map on the space of arrows between two objects. -/
theorem homSpaceMap_id (x y : X.Obj) : homSpaceMap (𝟙 X) x y = 𝟙 (X.homSpace x y) := by
  ext k : 2
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  have h := hoPullback.map_id
    (f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
    (g := (lift (X.objPoint x) (X.objPoint y)).app k)
  refine Eq.trans ?_ h
  congr 1

end NUpleSimplicialSpace

end HigherCat
