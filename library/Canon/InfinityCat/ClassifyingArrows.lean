import Canon.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.HoArrow
import Canon.InfinityCat.GammaClassifyingDiagram

/-!
# Values of a field theory read in an infinity-category

When the value at `⟨1⟩` of the target of a field theory maps to the classifying diagram of an
infinity-category `X`, the values at objects are objects of `X` and the values at closed
morphisms, loops at a unit, are endomorphisms in `X`, up to homotopy.

## Main definitions

* `InfinityCat.classifyingSegalSpace.vertexOf φ x`: the object of `X` to which `x` goes.
* `InfinityCat.classifyingSegalSpace.IsEdgeValue φ Z p o e`: the endomorphism `e` is the value of
  `Z` at the closed morphism `p`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace InfinityCat.classifyingSegalSpace

variable {X : SSet.{u}}

/-- The object of `X` to which a map to its classifying diagram sends an object: the objects of
the classifying diagram are the vertices of `X`.

See more: rezk-model-homotopy-theory p.8
Convention: a vertex of the core of Fun(Δ⁰, X) is read as a vertex of X by Yoneda. -/
noncomputable def vertexOf {A : NUpleSimplicialSpace.{u} 1}
    (φ : A ⟶ classifyingSegalSpace.obj X) (x : A.Obj) : X _⦋0⦌ :=
  SSet.yonedaEquiv ((homVertexEquiv _ _).symm (objMap φ x).1)

/-- The endomorphism `e` of an object of `X` *is the value of `Z` at the closed morphism `p`*: some
arrow at the image of the unit `o` is, as a loop with constant paths, the value of `Z` at `p`, and
`φ` sends it to `e`.

See more: ben-zvi-francis-nadler-integral-transforms p.43 ; lurie-classification-tft-cobordism-hypothesis p.4
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: false unless p is closed; e runs between exactly the images of o; where the levels form a fibrant Segal space every loop is equivalent to one with constant paths, so only homotopic endomorphisms are identified. -/
def IsEdgeValue {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (φ : A.obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X) (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌) (o : (A.obj (0 : ℕ)).Obj)
    {m : X _⦋0⦌} (e : SSet.Edge m m) : Prop :=
  ∃ (g : ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (A.obj (1 : ℕ)).zeroSlice g =
      (A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))
    (ht : edgeTarget (A.obj (1 : ℕ)).zeroSlice g =
      (A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ))),
    symmMonoidalFun.IsLoopValue 1 (n := 0) Z p o
        (mapSpace.point (A.obj (1 : ℕ)).zeroSlice g hs ht) ∧
      e.edge = SSet.yonedaEquiv ((homVertexEquiv _ _).symm
        ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) g).1)

end InfinityCat.classifyingSegalSpace
