/-
The oriented bordism group of a topological space.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The oriented bordism group of a space

A singular manifold of dimension `d` in a topological space `X` is a closed oriented manifold `M`
of dimension `d` with a continuous map `M → X`.  Two singular manifolds `f : M → X` and
`g : N → X` are bordant when there is an oriented bordism from `M` to `N` with a continuous map
to `X` which restricts to `f` and to `g` on the two ends.  Being bordant is an equivalence
relation, and its classes form an abelian group `Ω_d(X)`: the sum of two classes is the class of
the disjoint union, the zero is the class of the empty manifold, and the negative of a class is
the class of the same map on the manifold with the opposite orientation.

## Main definitions

* `BordismB.IsBordantMap f g`: the maps `f : M → X` and `g : N → X` are bordant.
* `BordismB.sumMap f g`: the map `M ⊔ N → X` made of `f` and `g`.
* `BordismB.emptyMap X d`: the map from the empty manifold of dimension `d` to `X`.
* `BordismB.BordantMapClass X d`: the set of bordism classes of maps to `X`, with its structure
  of an abelian group.
* `BordismB.SingularBordismGroup X d`: the oriented bordism group `Ω_d(X)`.
* `BordismB.SingularBordismGroup.mk f`: the class in `Ω_d(X)` of the map `f : M → X`.

## Main results

* `BordismB.IsBordantMap.refl`, `symm`, `trans`: being bordant is an equivalence relation.
* `BordismB.IsBordantMap.sum`, `reverse`: disjoint unions of bordant maps are bordant, and so are
  bordant maps on the manifolds with the opposite orientations.
* `BordismB.IsBordantMap.of_diffeo`: a map and its composite with an orientation-preserving
  diffeomorphism are bordant.
* `BordismB.IsBordantMap.reverse_sum_self`: a map on `M` reversed together with the same map on
  `M` is bordant to the map on the empty manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

universe u

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

/-- The continuous maps `f : M → X` and `g : N → X` from two closed oriented manifolds of
dimension `d` are bordant: there are an oriented bordism `W` from `M` to `N` and a continuous map
`F : W → X` which is `f` on the incoming boundary and `g` on the outgoing boundary of `W`. -/
def IsBordantMap {M N : ClosedOrientedManifold d} (f : C(M.carrier, X)) (g : C(N.carrier, X)) :
    Prop :=
  ∃ (W : BordismB M N) (F : C(W.carrier, X)),
    (∀ x, F (W.inCollar (Manifold.halfLineMk 0, x)) = f x) ∧
      ∀ y, F (W.outCollar (Manifold.halfLineMk 0, y)) = g y

/-- The map `M ⊔ N → X` which is `f` on `M` and `g` on `N`. -/
def sumMap {M N : ClosedOrientedManifold d} (f : C(M.carrier, X)) (g : C(N.carrier, X)) :
    C((M.sum N).carrier, X) :=
  ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩

/-- The map from the empty manifold of dimension `d` to `X`. -/
def emptyMap (X : Type u) [TopologicalSpace X] (d : ℕ) :
    C((ClosedOrientedManifold.empty d).carrier, X) :=
  ⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩

/-- The projection of the cylinder `[0, 1] × M` over a closed oriented manifold onto `M`. -/
def cylinderSnd (M : ClosedOrientedManifold d) : C((cylinder M).carrier, M.carrier) :=
  ⟨fun p => (cylinderDiffeomorph M p).2, (cylinderDiffeomorph M).continuous.snd⟩

/-- The projection of the cylinder sends a point of the collar of the incoming end to its
coordinate in `M`. -/
theorem cylinderSnd_inCollar (M : ClosedOrientedManifold d)
    (p : EuclideanHalfSpace 1 × M.carrier) : cylinderSnd M ((cylinder M).inCollar p) = p.2 :=
  rfl

/-- The projection of the cylinder sends a point of the collar of the outgoing end to its
coordinate in `M`. -/
theorem cylinderSnd_outCollar (M : ClosedOrientedManifold d)
    (p : EuclideanHalfSpace 1 × M.carrier) : cylinderSnd M ((cylinder M).outCollar p) = p.2 :=
  rfl

namespace IsBordantMap

variable {M N P M' N' : ClosedOrientedManifold d}

/-- Every map is bordant to itself, by the cylinder and the projection onto the manifold. -/
theorem refl (f : C(M.carrier, X)) : IsBordantMap f f :=
  ⟨cylinder M, f.comp (cylinderSnd M), fun _ => rfl, fun _ => rfl⟩

/-- Being bordant is symmetric: the bordism with the opposite orientation and the same map. -/
theorem symm {f : C(M.carrier, X)} {g : C(N.carrier, X)} (h : IsBordantMap f g) :
    IsBordantMap g f := by
  obtain ⟨W, F, hf, hg⟩ := h
  exact ⟨W.reverse, F, hg, hf⟩

/-- Being bordant is transitive: two bordisms with a common end are glued, and so are the maps
on them, which agree on the common end. -/
theorem trans {f : C(M.carrier, X)} {g : C(N.carrier, X)} {k : C(P.carrier, X)}
    (h : IsBordantMap f g) (h' : IsBordantMap g k) : IsBordantMap f k := by
  obtain ⟨W, F, hf, hg⟩ := h
  obtain ⟨W', F', hg', hk⟩ := h'
  exact ⟨glue W W',
    ⟨GluedSpace.desc F F' fun y => (hg y).trans (hg' y).symm,
      GluedSpace.continuous_desc _ F.continuous F'.continuous⟩, hf, hk⟩

/-- The disjoint unions of bordant maps are bordant. -/
theorem sum {f : C(M.carrier, X)} {g : C(N.carrier, X)} {f' : C(M'.carrier, X)}
    {g' : C(N'.carrier, X)} (h : IsBordantMap f g) (h' : IsBordantMap f' g') :
    IsBordantMap (sumMap f f') (sumMap g g') := by
  obtain ⟨W, F, hf, hg⟩ := h
  obtain ⟨W', F', hf', hg'⟩ := h'
  refine ⟨W.sum W', ⟨Sum.elim F F', F.continuous.sumElim F'.continuous⟩, ?_, ?_⟩
  · rintro (x | x)
    · exact hf x
    · exact hf' x
  · rintro (y | y)
    · exact hg y
    · exact hg' y

/-- A map composed with an orientation-preserving diffeomorphism is bordant to the map. -/
theorem of_diffeo (φ : M.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.carrier)
    (hφ : M.orientation.Preserves N.orientation φ) (g : C(N.carrier, X)) :
    IsBordantMap (g.comp ⟨φ, φ.continuous⟩) g :=
  ⟨ofDiffeo φ hφ, (g.comp ⟨φ, φ.continuous⟩).comp (cylinderSnd M), fun _ => rfl,
    fun y => congrArg g (φ.apply_symm_apply y)⟩

/-- Bordant maps are still bordant after the orientations of both manifolds are reversed. -/
theorem reverse {f : C(M.carrier, X)} {g : C(N.carrier, X)} (h : IsBordantMap f g) :
    IsBordantMap (M := M.reverse) (N := N.reverse) f g := by
  obtain ⟨W, F, hf, hg⟩ := h
  exact ⟨W.mate.reverse, F, hf, hg⟩

/-- A map on `M` with the opposite orientation together with the same map on `M` is bordant to
the map on the empty manifold: the cylinder with both ends incoming. -/
theorem reverse_sum_self (f : C(M.carrier, X)) :
    IsBordantMap (sumMap (M := M.reverse) (N := M) f f) (emptyMap X d) := by
  refine ⟨(cylinder M).bendOut, f.comp (cylinderSnd M), ?_, fun y => isEmptyElim y⟩
  rintro (x | x)
  · rfl
  · rfl

/-- The maps made of three maps on the two bracketings of a disjoint union of three manifolds
are bordant. -/
theorem sumMap_assoc (f : C(M.carrier, X)) (g : C(N.carrier, X)) (k : C(P.carrier, X)) :
    IsBordantMap (sumMap (sumMap f g) k) (sumMap f (sumMap g k)) := by
  have h := of_diffeo (sumAssoc M N P) (preserves_sumAssoc M N P) (sumMap f (sumMap g k))
  have h' : (sumMap f (sumMap g k)).comp ⟨sumAssoc M N P, (sumAssoc M N P).continuous⟩ =
      sumMap (sumMap f g) k := by
    ext ((x | x) | x) <;> rfl
  rwa [h'] at h

/-- The map made of the map on the empty manifold and of `f` is bordant to `f`. -/
theorem emptyMap_sumMap (f : C(M.carrier, X)) : IsBordantMap (sumMap (emptyMap X d) f) f := by
  have h := of_diffeo (emptySum M) (preserves_emptySum M) f
  have h' : f.comp ⟨emptySum M, (emptySum M).continuous⟩ = sumMap (emptyMap X d) f := by
    ext (x | x)
    · exact isEmptyElim x
    · rfl
  rwa [h'] at h

/-- The maps made of two maps on `M ⊔ N` and on `N ⊔ M` are bordant. -/
theorem sumMap_comm (f : C(M.carrier, X)) (g : C(N.carrier, X)) :
    IsBordantMap (sumMap f g) (sumMap g f) := by
  have h := of_diffeo (sumComm M N) (preserves_sumComm M N) (sumMap g f)
  have h' : (sumMap g f).comp ⟨sumComm M N, (sumComm M N).continuous⟩ = sumMap f g := by
    ext (x | x) <;> rfl
  rwa [h'] at h

end IsBordantMap

/-- The relation of being bordant on the pairs `(M, f)` of a closed oriented manifold `M` of
dimension `d` and a continuous map `f : M → X`: an equivalence relation. -/
def bordantMapSetoid (X : Type u) [TopologicalSpace X] (d : ℕ) :
    Setoid (Σ M : ClosedOrientedManifold d, C(M.carrier, X)) where
  r a b := IsBordantMap a.2 b.2
  iseqv := ⟨fun a => IsBordantMap.refl a.2, IsBordantMap.symm, IsBordantMap.trans⟩

/-- The set of bordism classes of the pairs `(M, f)` of a closed oriented manifold `M` of
dimension `d` and a continuous map `f : M → X`. -/
def BordantMapClass (X : Type u) [TopologicalSpace X] (d : ℕ) : Type (max 1 u) :=
  Quotient (bordantMapSetoid X d)

namespace BordantMapClass

/-- The sum of two bordism classes: the class of the map made of the two maps on the disjoint
union of the manifolds. -/
instance : Add (BordantMapClass X d) :=
  ⟨Quotient.map₂ (fun a b => ⟨a.1.sum b.1, sumMap a.2 b.2⟩) fun _ _ h _ _ h' => h.sum h'⟩

/-- The zero bordism class: the class of the map on the empty manifold. -/
instance : Zero (BordantMapClass X d) :=
  ⟨Quotient.mk _ ⟨ClosedOrientedManifold.empty d, emptyMap X d⟩⟩

/-- The negative of a bordism class: the class of the same map on the manifold with the opposite
orientation. -/
instance : Neg (BordantMapClass X d) :=
  ⟨Quotient.map (fun a => ⟨a.1.reverse, a.2⟩) fun _ _ h => h.reverse⟩

/-- The bordism classes of maps to `X` form an abelian group: the sum of the classes of `(M, f)`
and `(N, g)` is the class of the map made of `f` and `g` on the disjoint union `M ⊔ N`, the zero
is the class of the map on the empty manifold, and the negative of the class of `(M, f)` is the
class of `f` on `M` with the opposite orientation. -/
instance addCommGroup : AddCommGroup (BordantMapClass X d) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun a b c =>
    Quotient.sound (IsBordantMap.sumMap_assoc a.2 b.2 c.2)
  zero_add a := Quotient.inductionOn a fun a => Quotient.sound (IsBordantMap.emptyMap_sumMap a.2)
  add_zero a := Quotient.inductionOn a fun a => Quotient.sound
    ((IsBordantMap.sumMap_comm a.2 (emptyMap X d)).trans (IsBordantMap.emptyMap_sumMap a.2))
  neg_add_cancel a := Quotient.inductionOn a fun a =>
    Quotient.sound (IsBordantMap.reverse_sum_self a.2)
  add_comm a b := Quotient.inductionOn₂ a b fun a b =>
    Quotient.sound (IsBordantMap.sumMap_comm a.2 b.2)
  nsmul := nsmulRec
  zsmul := zsmulRec

end BordantMapClass

/-- The **oriented bordism group** `Ω_d(X)` of the topological space `X`, an abelian group.  Its
elements are the bordism classes of the pairs `(M, f)` of a closed oriented manifold `M` of
dimension `d`, possibly empty, and a continuous map `f : M → X`, two pairs being in one class
when the maps are bordant.  The sum of the classes of `(M, f)` and `(N, g)` is the class of the
map made of `f` and `g` on the disjoint union `M ⊔ N`, the zero is the class of the empty
manifold, and the negative of the class of `(M, f)` is the class of `f` on `M` with the opposite
orientation.

See more: standard textbooks
Convention: a bordism from `M` to `N` is a `BordismB M N`, whose boundary, oriented by the outward normal first, is `M` reversed together with `N`; with the opposite orientation of the bordism this is the source's `M + (−N)`, so the two relations of being bordant agree. -/
def SingularBordismGroup (X : Type u) [TopologicalSpace X] (d : ℕ) : AddCommGrpCat.{max 1 u} :=
  AddCommGrpCat.of (BordantMapClass X d)

namespace SingularBordismGroup

/-- The class in the oriented bordism group of `X` of a continuous map from a closed oriented
manifold to `X`. -/
def mk {M : ClosedOrientedManifold d} (f : C(M.carrier, X)) : SingularBordismGroup X d :=
  Quotient.mk (bordantMapSetoid X d) ⟨M, f⟩

end SingularBordismGroup

end BordismB
