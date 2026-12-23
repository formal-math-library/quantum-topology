/-
Bordisms drawn over subsets of oriented manifolds.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundModel

/-!
# Drawn bordisms

A bordism is drawn over a subset `S` of an oriented manifold when it is a domain of the manifold
with image `S` and with given parametrisations of its ends.  The drawing determines the class of
the bordism, so classes of bordisms are computed with subsets: an embedding carries a drawing
along, disjoint drawings give the disjoint union, and drawings which meet along a band compose.

## Main definitions

* `BordismB.IsDrawn o W S a b`: the bordism `W` is drawn over `S`, with ends `a` and `b`.

## Main results

* `BordismB.IsDrawn.mk_eq_mk`, `map`, `sum`, `comp`: the calculus.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {A B A' B' : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}

/-- The bordism `W` is a domain of `X` with image `S`, whose ends are parametrised by `a` and
`b`. -/
def IsDrawn (o : Manifold.Orientation I X) (W : BordismB A B) (S : Set X) (a : A.carrier → X)
    (b : B.carrier → X) : Prop :=
  ∃ ι : W.carrier → X, IsDomain o W ι ∧ range ι = S ∧ (∀ x, ι (W.inEnd x) = a x) ∧
    ∀ y, ι (W.outEnd y) = b y

namespace IsDrawn

variable {W W' : BordismB A B} {S S' : Set X} {a : A.carrier → X} {b : B.carrier → X}

/-- Bordisms drawn alike have the same class. -/
theorem mk_eq_mk (h : IsDrawn o W S a b) (h' : IsDrawn o W' S a b) : Hom.mk W = Hom.mk W' := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  obtain ⟨ι', hι', hr', ha', hb'⟩ := h'
  exact Hom.mk_eq_mk (hι.equiv hι' (hr.trans hr'.symm) (fun x => (ha x).trans (ha' x).symm)
    fun y => (hb y).trans (hb' y).symm)

/-- Equal data draw the same. -/
theorem congr (h : IsDrawn o W S a b) (hS : S = S') {a' : A.carrier → X} {b' : B.carrier → X}
    (ha : a = a') (hb : b = b') : IsDrawn o W S' a' b' := by
  subst hS ha hb
  exact h

/-- An orientation-preserving embedding of a neighbourhood carries a drawing along. -/
theorem map {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type} [TopologicalSpace X₂]
    [ChartedSpace H₂ X₂] [IsManifold I₂ 1 X₂] {o₂ : Manifold.Orientation I₂ X₂}
    (h : IsDrawn o W S a b) {F : X → X₂} {U : Set X} (hU : IsOpen U) (hS : S ⊆ U)
    (hFi : InjOn F U) (hF : ∀ x ∈ U, IsLocalDiffeomorphAt I I₂ ∞ F x ∧ o.PreservesAt o₂ F x) :
    IsDrawn o₂ W (F '' S) (F ∘ a) (F ∘ b) := by
  obtain ⟨ι, hι, rfl, ha, hb⟩ := h
  exact ⟨F ∘ ι, hι.comp_left_on hU hS hFi hF, range_comp F ι, fun x => congrArg F (ha x),
    fun y => congrArg F (hb y)⟩

/-- Drawings over disjoint subsets draw the disjoint union. -/
theorem sum [T2Space X] {V : BordismB A' B'} {a' : A'.carrier → X} {b' : B'.carrier → X}
    (h : IsDrawn o W S a b) (h' : IsDrawn o V S' a' b') (hd : Disjoint S S') :
    IsDrawn o (W.sum V) (S ∪ S') (Sum.elim a a') (Sum.elim b b') := by
  obtain ⟨ι, hι, rfl, ha, hb⟩ := h
  obtain ⟨κ, hκ, rfl, ha', hb'⟩ := h'
  refine ⟨Sum.elim ι κ, hι.sum hκ hd, Set.Sum.elim_range _ _, fun x => ?_, fun y => ?_⟩
  · rw [inEnd_sum]
    rcases x with x | x
    exacts [ha x, ha' x]
  · rw [outEnd_sum]
    rcases y with y | y
    exacts [hb y, hb' y]

/-- Relabelling the incoming end. -/
theorem relabelIn (h : IsDrawn o W S a b) (φ : A'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A.carrier)
    (hφ : A'.orientation.Preserves A.orientation φ) :
    IsDrawn o (W.relabelIn φ hφ) S (a ∘ φ) b := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  exact ⟨ι, hι, hr, fun x => ha (φ x), hb⟩

/-- Relabelling the outgoing end. -/
theorem relabelOut (h : IsDrawn o W S a b) (φ : B.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ B'.carrier)
    (hφ : B.orientation.Preserves B'.orientation φ) :
    IsDrawn o (W.relabelOut φ hφ) S a (b ∘ φ.symm) := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  exact ⟨ι, hι, hr, ha, fun y => hb (φ.symm y)⟩

/-- Bending the incoming end to the outgoing side. -/
theorem bendIn (h : IsDrawn o W S a b) :
    IsDrawn o W.bendIn S isEmptyElim (Sum.elim b a : (B.sum A.reverse).carrier → X) := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  refine ⟨ι, hι, hr, fun x => isEmptyElim x, fun y => ?_⟩
  rcases y with y | y
  exacts [hb y, ha y]

/-- Bending the outgoing end to the incoming side. -/
theorem bendOut (h : IsDrawn o W S a b) :
    IsDrawn o W.bendOut S (Sum.elim b a : (B.reverse.sum A).carrier → X) isEmptyElim := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  refine ⟨ι, hι, hr, fun y => ?_, fun x => isEmptyElim x⟩
  rcases y with y | y
  exacts [hb y, ha y]

end IsDrawn

/-- **Drawings which meet along a band compose to the union.** -/
theorem IsDrawn.comp {A B C : ClosedOrientedManifold 3} [T2Space X] [BoundarylessManifold I X]
    {W : BordismB A B} {V : BordismB B C} {S S' : Set X} {a : A.carrier → X} {b : B.carrier → X}
    {c : C.carrier → X} (h : IsDrawn o W S a b) (h' : IsDrawn o V S' b c)
    {β : ℝ × B.carrier → X} (hβ : HandleCalculus.RoundAlgebra.IsBand o β)
    (h0 : ∀ y, β (0, y) = b y) (hs : ∀ p, β p ∈ S ↔ p.1 ≤ 0) (hs' : ∀ p, β p ∈ S' ↔ 0 ≤ p.1)
    (hmeet : S ∩ S' ⊆ range b) :
    ∃ U : BordismB A C, (Hom.mk W).comp (Hom.mk V) = Hom.mk U ∧ IsDrawn o U (S ∪ S') a c := by
  obtain ⟨ι, hι, rfl, ha, hb⟩ := h
  obtain ⟨κ, hκ, rfl, hb', hc⟩ := h'
  obtain ⟨U, η, hU, hη, hηr, hηi, hηo⟩ := HandleCalculus.RoundAlgebra.exists_isDomain_comp hι hκ
    hβ.1 hβ.2.1 hβ.2.2 hs hs' (fun y => (hb y).trans (h0 y).symm)
    (fun y => (hb' y).trans (h0 y).symm) (by
      refine hmeet.trans ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨y, h0 y⟩)
  exact ⟨U, hU, η, hη, hηr, fun x => (hηi x).trans (ha x), fun y => (hηo y).trans (hc y)⟩

end BordismB
