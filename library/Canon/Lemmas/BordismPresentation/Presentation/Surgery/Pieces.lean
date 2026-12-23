/-
The elementary pieces of cobordisms of closed surfaces and their circles.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.HandleClasses
import Canon.Surface.CrossOnce
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Data.Option.Basic

/-!
# Elementary pieces and their circles

A morphism of the category of closed surfaces is an elementary piece when it is the class of a
handle of index `0`, `1`, `2` or `3` attached to a cylinder.  A piece of index one carries its
belt circle in the outgoing surface, the boundary of the middle disc of the handle, and a piece
of index two the belt circle of the reversed handle in the incoming surface.  These circles are
used only up to free homotopy and reversal.

## Main definitions

* `BordismPresentation.Surgery.SameCircle γ γ'`: free homotopy up to reversal.
* `BordismPresentation.Surgery.IsBelt x γ`: `x` is the class of a handle of index one with belt
  circle `γ`.
* `BordismPresentation.Surgery.Piece x`: the structures of an elementary piece on `x`, with
  `Piece.index`, `Piece.inCircle` and `Piece.outCircle`.
* `BordismPresentation.Surgery.Carried x s t`: circles of the two ends homotopic in the bordism.
* `BordismPresentation.Surgery.Apart s t`, `BordismPresentation.Surgery.CrossesOnce s t`:
  positions of two circles of one surface.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

section Circles

variable {X : Type*} [TopologicalSpace X]

/-- Two circles are the same when they are freely homotopic, possibly after reversing one. -/
def SameCircle (γ γ' : C(Circle, X)) : Prop :=
  γ.Homotopic γ' ∨ γ.Homotopic (γ'.comp (Homeomorph.inv Circle))

/-- Reversing twice gives the circle back. -/
theorem comp_inv_comp_inv (γ : C(Circle, X)) :
    (γ.comp (Homeomorph.inv Circle : C(Circle, Circle))).comp
      (Homeomorph.inv Circle : C(Circle, Circle)) = γ :=
  ContinuousMap.ext fun u => congrArg γ (inv_inv u)

namespace SameCircle

/-- A circle is the same as itself. -/
theorem refl (γ : C(Circle, X)) : SameCircle γ γ :=
  .inl (.refl γ)

/-- Being the same circle is symmetric. -/
theorem symm {γ γ' : C(Circle, X)} (h : SameCircle γ γ') : SameCircle γ' γ := by
  rcases h with h | h
  · exact .inl h.symm
  · refine .inr ?_
    simpa only [comp_inv_comp_inv] using
      (h.symm.comp (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle))))

/-- Being the same circle is transitive. -/
theorem trans {γ γ' γ'' : C(Circle, X)} (h : SameCircle γ γ') (h' : SameCircle γ' γ'') :
    SameCircle γ γ'' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (h.trans h')
  · exact .inr (h.trans h')
  · exact .inr (h.trans
      (h'.comp (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle)))))
  · refine .inl (h.trans ?_)
    simpa only [comp_inv_comp_inv] using
      (h'.comp (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle))))

/-- A continuous map carries the same circles to the same circles. -/
theorem map {Y : Type*} [TopologicalSpace Y] {γ γ' : C(Circle, X)} (h : SameCircle γ γ')
    (g : C(X, Y)) : SameCircle (g.comp γ) (g.comp γ') := by
  rcases h with h | h
  · exact .inl ((ContinuousMap.Homotopic.refl g).comp h)
  · exact .inr ((ContinuousMap.Homotopic.refl g).comp h)

end SameCircle

end Circles

/-- The unit circle as the boundary of the closed unit disc. -/
def discBoundary (u : Circle) : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨Complex.orthonormalBasisOneI.repr (u : ℂ), by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact (Circle.norm_coe u).le⟩

variable {L M N L' M' : ClosedOrientedManifold 2}

/-- The morphism `x` is the class of a handle of index one whose middle disc has the boundary
circle `γ`, the belt circle, on the outgoing end. -/
def IsBelt (x : L ⟶ M) (γ : C(Circle, M.carrier)) : Prop :=
  ∃ (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
    (c : L.carrier × I → W.carrier)
    (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
    x = Hom.mk W ∧ Handle.IsDiscPair d ∧ Handle.IsEndCylinder W c ∧ Continuous h ∧
    Function.Injective h ∧ range c ∪ range h = univ ∧
    (∀ z, h (0, z) = c (d false z, 1)) ∧ (∀ z, h (1, z) = c (d true z, 1)) ∧
    (∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1) ∧
    ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)

/-- A piece of index one is the class of a handle of index one. -/
theorem IsBelt.handleClasses {x : L ⟶ M} {γ : C(Circle, M.carrier)} (h : IsBelt x γ) :
    Generation.handleClasses x := by
  obtain ⟨W, d, c, k, hx, hd, hc, hk, hki, hu, h0, h1, hm, -⟩ := h
  exact ⟨W, hx, .inr ⟨d, hd, c, k, hc, hk, hki, hu, h0, h1, hm⟩⟩

/-- The morphism `x` is the class of a handle of index zero. -/
def IsBirth (x : L ⟶ M) : Prop :=
  ∃ W : BordismB L M, x = Hom.mk W ∧ Handle.IsZeroHandle W

/-- The ways in which a morphism is an elementary piece: a handle of one of the four indices,
the belt circles of those of index one and two being given. -/
inductive Piece (x : L ⟶ M) : Type
  /-- A handle of index zero. -/
  | zero (h : IsBirth x)
  /-- A handle of index one, with its belt circle in the outgoing surface. -/
  | one (γ : C(Circle, M.carrier)) (h : IsBelt x γ)
  /-- A handle of index two, with the belt circle of the reversed handle. -/
  | two (γ : C(Circle, L.carrier)) (h : IsBelt (Hom.reverse x : M ⟶ L) γ)
  /-- A handle of index three. -/
  | three (h : IsBirth (Hom.reverse x : M ⟶ L))

namespace Piece

variable {x : L ⟶ M}

/-- The index of an elementary piece. -/
def index : Piece x → ℕ
  | .zero _ => 0
  | .one _ _ => 1
  | .two _ _ => 2
  | .three _ => 3

/-- The circle of a piece in its incoming surface, present for index two. -/
def inCircle : Piece x → Option C(Circle, L.carrier)
  | .two γ _ => some γ
  | _ => none

/-- The circle of a piece in its outgoing surface, present for index one. -/
def outCircle : Piece x → Option C(Circle, M.carrier)
  | .one γ _ => some γ
  | _ => none

/-- The index is at most three. -/
theorem index_le_three : ∀ p : Piece x, p.index ≤ 3
  | .zero _ | .one _ _ | .two _ _ | .three _ => by simp [index]

end Piece

/-- A circle of the incoming and one of the outgoing surface are carried into one another by a
morphism when they are homotopic, up to reversal, in a bordism of its class; absent circles are
carried into absent ones. -/
def Carried (x : L ⟶ M) (s : Option C(Circle, L.carrier)) (t : Option C(Circle, M.carrier)) :
    Prop :=
  Option.Rel
    (fun a b => ∃ W : BordismB L M, x = Hom.mk W ∧ SameCircle (W.inEnd.comp a) (W.outEnd.comp b))
    s t

/-- Two circles of a surface are apart when they are the same as two disjoint simple ones. -/
def Apart {X : Type*} [TopologicalSpace X] (s t : Option C(Circle, X)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ t, ∃ a' b' : C(Circle, X), SameCircle a a' ∧ SameCircle b b' ∧
    Topology.IsEmbedding a' ∧ Topology.IsEmbedding b' ∧ Disjoint (range a') (range b')

/-- Two circles of a surface cross once when they are the same as two simple ones which do. -/
def CrossesOnce {X : Type*} [TopologicalSpace X] (s t : Option C(Circle, X)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ t, ∃ a' b' : C(Circle, X), SameCircle a a' ∧ SameCircle b b' ∧
    Topology.IsEmbedding a' ∧ Topology.IsEmbedding b' ∧ Surface.CrossOnce (range a') (range b')

/-- Being apart is symmetric. -/
theorem Apart.symm {X : Type*} [TopologicalSpace X] {s t : Option C(Circle, X)}
    (h : Apart s t) : Apart t s := fun b hb a ha => by
  obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := h a ha b hb
  exact ⟨b', a', h2, h1, h4, h3, h5.symm⟩

end BordismPresentation.Surgery
