import Canon.CobordismProgram.FreeBoundary
import Canon.HigherCat.Adjoints
import Canon.HigherCat.Looping
import Canon.HigherFusion.GappedBoundary.BoundaryTheory.HalfInterval
import Canon.TensorCat.TC.Presentation

/-!
# Values of a boundary theory on closed manifolds

A boundary theory of a framed field theory `F` of dimension `n + 1` is an extension of `F` to the
framed bordisms with free boundary (`HigherBord.IsFramedBoundaryTheory`).  It assigns to an
`n`-framed bordism `M` its value at the product of `M` with the half-interval whose one end is
free: the component at `M` of the transformation from the trivial theory to the truncation of `F`.
At the point this is the boundary condition, a 1-morphism from the unit to the value of `F`; at a
closed manifold of dimension `k` it is a `(k + 1)`-morphism from the unit to the value of `F` at
the manifold.  A boundary theory of a 3-dimensional theory is nonzero when one of these values,
at a nonempty closed 2-framed manifold of dimension 1 or 2, is nonzero.

## Main definitions

* `HigherFusion.IsClosedCell k q`: the framed bordism `q` is a nonempty closed manifold seen as a
  `k`-morphism from the empty bordism to itself.
* `HigherFusion.IsBoundaryValue Zb f`: the value at the point of the boundary theory `Zb` is `f`.
* `HigherFusion.IsNonzeroTwoMorphism X p`, `HigherFusion.IsNonzeroThreeMorphism X p`: nonzero
  cells, read without a linear structure.
* `HigherFusion.IsNonzeroBoundaryTheory Zb`: the boundary theory `Zb` is nonzero.
-/

open CategoryTheory Simplicial Opposite Bundle

namespace HigherFusion

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram

noncomputable section

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The vertex `q` of the level `K` of the `n`-framed bordisms is a nonempty closed manifold of
dimension `k`, regarded as a `k`-morphism from the empty bordism to itself: `k` is at most `n`,
the level has one step in the first `k` directions and none in the others, the manifold is not
empty, and in each of the first `k` directions it lies strictly between the two intervals, so
that all its sources and targets are empty.  In the remaining directions the manifold is thickened
by lines, so that its framing is a trivialisation of the tangent bundle stabilised to rank `n`.

See more: freed-teleman-gapped-boundary-3d p.8
See more: lurie-classification-tft-cobordism-hypothesis p.14
Convention: closed n-framed k-manifolds are the k-morphisms of the bordisms of Calaque and Scheimbauer whose faces are empty on the nose; nonempty is part of the notion. -/
def IsClosedCell (k : ℕ) (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) : Prop :=
  k ≤ n ∧ (∀ i : Fin n, (K i).len = if (i : ℕ) < k then 1 else 0) ∧
    (q.1.2 0).Nonempty ∧
      ∀ z ∈ q.1.2 0, ∀ i : Fin n, (i : ℕ) < k →
        (q.1.1 i).b 0 (ExtSimplex.vertex 0) < z.1.1.2.1 i ∧
          z.1.1.2.1 i < (q.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)

/-- The value at the point of the boundary theory `Zb` of a field theory of dimension `n + 1` is,
up to paths of its two ends, the arrow `f` of the target from `x` to `y`: the value of `Zb` at the
standard framed half-interval is equivalent to `f` in the space of arrows, so that in a complete
target the ends move by equivalences.  For a boundary theory of `F` the object `x` is then a unit
and, in dimension three, `y` is equivalent to the value of `F` at the point.  No identification of
`y` with that value is fixed, so this determines the boundary condition up to the self-equivalences
of the unit and of the value of `F` at the point.

See more: freed-teleman-gapped-boundary-3d p.7
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: β(+) is the value on the interval with one free end, up to equivalence in the space of arrows, moving both ends, as a boundary theory fixes no identification of its bulk with F; C is any small Γ-object; equivalence is transitive when C⟨1⟩ is a Segal space. -/
def IsBoundaryValue {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj) {x y : (C.obj (1 : ℕ)).Obj}
    (f : ((C.obj (1 : ℕ)).homSpace x y).Obj) : Prop :=
  IsEquivalentObj ((NUpleSimplicialSpace.curry (C.obj (1 : ℕ))).obj (op ⦋1⦌))
    ((symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n)).app (op ⦋0⦌) Zb)
    (objMap (TensorCat.TCPresentation.homSpaceArrow _ x y) f)

section Nonzero

open TensorCat TensorCat.TCPresentation

variable (X : NUpleSimplicialSpace.{0} 3)

/-- The 2-morphism `p` of the 3-uple simplicial space `X`, a vertex of the level `(1, 1, 0)`, is
nonzero: it is, up to equivalence, a 2-morphism `θ` between two 1-morphisms with the same ends,
and `θ` has a 3-endomorphism that is not its identity.  In a category enriched in vector spaces
an object is nonzero exactly when it has an endomorphism other than the identity, the zero one.

See more: freed-teleman-gapped-boundary-3d p.8
Convention: the source's nonzero object of a linear category is read without linear structure, as an object with a nonidentity endomorphism; the ends may move by equivalences; meant for Segal objects, where equivalence is transitive. -/
def IsNonzeroTwoMorphism (p : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj) : Prop :=
  ∃ (a b : X.Obj) (f g : (oneHom X a b).Obj) (θ : (twoHom X f g).Obj),
    IsEquivalentObj ((X.curry _⦋1⦌).curry _⦋1⦌) (objMap (doubleArrowMap X f g) θ) p ∧
      ∃ η : ((twoHom X f g).homSpace θ θ).Obj,
        ¬ IsEquivalentObj ((twoHom X f g).homSpace θ θ) η ((twoHom X f g).idHom θ)

/-- The 3-morphism `p` of the 3-uple simplicial space `X`, a vertex of the level `(1, 1, 1)`, is
nonzero: it is, up to equivalence, a 3-morphism `v` between two 2-morphisms with the same ends,
and some 3-endomorphism `s` of the source of `v` has a composite with `v` other than `v`.  For a
morphism `v` of a category enriched in vector spaces, `v ∘ s = v` for every endomorphism `s` of
the source holds exactly for `v = 0`.

See more: freed-teleman-gapped-boundary-3d p.8
Convention: the source's nonzero vector is read without linear structure, as a 3-morphism that some endomorphism of its source moves; the ends may move by equivalences; meant for Segal objects, where composites exist and are unique. -/
def IsNonzeroThreeMorphism (p : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) : Prop :=
  ∃ (a b : X.Obj) (f g : (oneHom X a b).Obj) (θ θ' : (twoHom X f g).Obj)
    (v : ((twoHom X f g).homSpace θ θ').Obj),
    IsEquivalentObj (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌)
        (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (doubleArrowMap X f g) θ θ') v)) p ∧
      ∃ s : ((twoHom X f g).homSpace θ θ).Obj, ¬ IsCompositeArrow (twoHom X f g) s v v

end Nonzero

/-- The boundary theory `Zb` of a 3-dimensional framed field theory with values in `C` is
**nonzero**: for some nonempty closed 2-framed manifold `M` of dimension 1 or 2 the value of
`Zb` at `M × [0, 1)` is nonzero.  For a curve `M` this value is a 2-morphism from the unit, an
object of the category assigned to `M`; for a surface it is a 3-morphism from the unit, a vector
of the vector space assigned to `M`.

The boundary theory is a transformation of functors on the 2-framed bordisms, so `M` is 2-framed:
along the free end of `M × [0, 1)` the frame is one of `M` followed by the inward vector.  Since `M`
has any framing, another place of this vector gives the same notion when `C` is a Segal object.  The
connected closed surfaces among these `M` are tori.  Remark 1.24 (3) of the source also speaks of the
value of `β` at surfaces of higher genus; these have no 2-framing, so no free boundary of a framed
bordism is such a surface, and they do not occur here.

See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.7
Convention: M is 2-framed, as β is a transformation of functors on Bord₂^fr (1.22), where coloured boundaries are 2-framed (A.34); nonzero is read without linear structure, in linear categories the usual notion (proved); β(M) is the value at M × I, I's vector last (A.35), for Segal C any place; C is any small Γ-object of 3-uple simplicial spaces, meant for Segal C; nonzero is as for IsNonzeroTwoMorphism and IsNonzeroThreeMorphism; C is small as the bordisms and the library's cobordism hypothesis are. -/
def IsNonzeroBoundaryTheory {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) : Prop :=
  (∃ (q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 1)))) _⦋0⦌)
      (p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌),
    IsClosedCell 1 q ∧ IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0) ∧
      IsNonzeroTwoMorphism (C.obj (1 : ℕ))
        ((symmMonoidalFun.evalAt C (op (loopIndex 2 (zeroIndex 1))) p).app (op ⦋0⦌) Zb)) ∨
  ∃ (q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌),
    IsClosedCell 2 q ∧ IsTimesHalfInterval 2 (Fin.last 2) q p.1.1.1 (p.1.1.2 0) ∧
      IsNonzeroThreeMorphism (C.obj (1 : ℕ))
        ((symmMonoidalFun.evalAt C (op (loopIndex 3 (zeroIndex 0))) p).app (op ⦋0⦌) Zb)

end

end HigherFusion
