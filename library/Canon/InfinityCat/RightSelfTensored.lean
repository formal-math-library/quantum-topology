import Canon.InfinityCat.LeftModuleObject

/-!
# A monoidal infinity-category acting on itself from the right

`InfinityCat.selfTensored p` records the action of a monoidal infinity-category on itself from
the left: the marked entry of a family is the last one.  Here the marked entry is the first
one, which gives the action from the right.

## Main definitions

* `InfinityCat.rightSelfTensored p`: the infinity-category of the right action of `p` on itself,
  with `rightSelfTensored.toOperad p` forgetting the marked entry and
  `rightSelfTensored.source p` keeping it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace DeltaN

/-- The functor of `Δ¹` that sends `[n]` to `[n + 1]`, the interval with a further first vertex,
which every morphism fixes. -/
def addMarkedFirst : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 where
  obj X := of fun k => SimplexCategory.addBottom.obj (X.shape k)
  map f := fun k => SimplexCategory.addBottom.map (f k)
  map_id X := funext fun k => SimplexCategory.addBottom.map_id (X.shape k)
  map_comp f g := funext fun k => SimplexCategory.addBottom.map_comp (f k) (g k)

/-- The inclusion of `[n]` into `[n + 1]` that leaves out the further first vertex, natural in
`[n]`. -/
def skipMarkedFirst : 𝟭 (DeltaN.{u} 1) ⟶ addMarkedFirst where
  app X := fun k => SimplexCategory.δ (0 : Fin ((X.shape k).len + 2))
  naturality X Y f := funext fun k => by
    ext i : 3
    change ((0 : Fin ((Y.shape k).len + 2)).succAbove ((f k).toOrderHom i)) =
      (SimplexCategory.addBottom.map (f k)).toOrderHom
        ((0 : Fin ((X.shape k).len + 2)).succAbove i)
    rw [Fin.succAbove_zero, Fin.succAbove_zero]
    rfl

end DeltaN

namespace NDelta

/-- The map that sends a vertex `[n]` of `N(Δᵒᵖ)` to the edge from `[n + 1]` to `[n]` that
forgets the marked first vertex. -/
noncomputable def markedFirstArrow :
    NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫
      nerveHomotopy (NatTrans.op DeltaN.skipMarkedFirst : DeltaN.addMarkedFirst.op ⟶ 𝟭 _))

end NDelta

variable {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)

/-- The simplices of edges of `C` that lie over the forgetting of a marked first entry.  For a
simplicial set `K` over `N(Δᵒᵖ)`, the maps from `K` to this one over `N(Δᵒᵖ)` are the maps
`Δ¹ × K ⟶ C` over `NDelta.markedFirstArrow`. -/
noncomputable def _root_.FurtherNotions.arrowsOverMarkedFirst :
    ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex where
  obj Δ := {h | ((ihom (Δ[1] : SSet.{u})).map p).app Δ h =
    (arrowEnd C 1 ≫ p ≫ NDelta.markedFirstArrow).app Δ h}
  map {U V} f h hh := by
    change ((ihom (Δ[1] : SSet.{u})).map p).app V _ = _
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg _ hh

/-- The simplicial set of the action of `p : C ⟶ N(Δᵒᵖ)` on itself from the right, over `N(Δᵒᵖ)`
by the image of the target.  An object over `[n]` is a `p`-coCartesian edge from a family of `n + 1`
objects over `[n + 1]` to the family of its last `n` members, the first one being the marked entry;
a higher simplex is a simplex of such edges.  For a monoidal `p` it is an infinity-category.

See more: lurie-ha p.518 ; lurie-ha p.507 ; lurie-ha p.512
Convention: the map to N(Δᵒᵖ) is p of the target. The source writes out left actions, the marked entry last; for right ones it is first. O⊗ is C⊗ ×_Assoc⊗ RM⊗, so C acts on itself, read on p : C⊗ ×_Assoc⊗ N(Δᵒᵖ) → N(Δᵒᵖ), any map: maps over γ are maps into C over d⁰, and inert is p-coCartesian. -/
noncomputable def rightSelfTensored : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  coCartesianArrows p ⊓ FurtherNotions.arrowsOverMarkedFirst p

namespace rightSelfTensored

/-- The map to `C` that forgets the marked entry. -/
noncomputable def toOperad : (rightSelfTensored p : SSet.{u}) ⟶ C :=
  (rightSelfTensored p).ι ≫ arrowEnd C 1

/-- The map to `C` that sends an object over `[n]` to its family over `[n + 1]`, the marked
entry first. -/
noncomputable def source : (rightSelfTensored p : SSet.{u}) ⟶ C :=
  (rightSelfTensored p).ι ≫ arrowEnd C 0

/-- The map to `N(Δᵒᵖ)`. -/
noncomputable def toBase : (rightSelfTensored p : SSet.{u}) ⟶ NDelta.{u} 1 :=
  toOperad p ≫ p

end rightSelfTensored

end InfinityCat
