/-
Arrows at the crossings and the edge maps of the odd Khovanov cube.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Khovanov.LadybugFace
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The edge maps of odd Khovanov homology

Odd Khovanov homology puts the exterior algebra on the circles of a smoothing at each vertex of
the cube of resolutions, where Khovanov's theory puts a symmetric one.  The map of an edge that
splits a circle then depends on an order of the two new circles, which an arrow at the crossing
provides.

## Main definitions

* `OddKhovanov.Arrows D`: the choices of an arrow at every crossing of the diagram `D`.
* `OddKhovanov.CircleExterior R D s`: the exterior algebra on the circles of the state `s`.
* `OddKhovanov.mergeQuotientEquiv R e h`: the identification of the free module on the circles
  after a split, modulo `a₁ - a₂`, with that on the circles before.
* `OddKhovanov.collapseHom R e h`: the map of the merge that undoes the split along an edge.
* `OddKhovanov.splitDifference R a e`: the element `a₁ - a₂` of a split.
* `OddKhovanov.edgeMap R a e`: the map of the edge `e` of the cube.
-/

noncomputable section

namespace OddKhovanov

open Diagram

universe u

/-- The edges of the cube of resolutions of `D`: a state together with a crossing that has the
0-smoothing in it.  The edge goes from the state to the state in which that crossing has the
1-smoothing and the others are kept.

See more: ors-odd-khovanov-homology p.5
Convention: an edge is given by its initial state `e.1.1` and the crossing `e.1.2` that changes along it. -/
abbrev Edge (D : PD) : Type :=
  {p : (Fin D.numCrossings → Bool) × Fin D.numCrossings // p.1 p.2 = false}

/-- The state at which an edge starts.

See more: ors-odd-khovanov-homology p.5 -/
abbrev Edge.source {D : PD} (e : Edge D) : D.State := e.1.1

/-- The crossing that changes along an edge. -/
abbrev Edge.crossing {D : PD} (e : Edge D) : D.Crossing := e.1.2

/-- The state at which an edge ends: the crossing of the edge gets the 1-smoothing and the other
crossings keep theirs.

See more: ors-odd-khovanov-homology p.5 -/
abbrev Edge.target {D : PD} (e : Edge D) : D.State := Function.update e.1.1 e.1.2 true

/-- A choice of arrow at every crossing of a diagram: an oriented segment that joins the two
strands of the 0-resolution of the crossing.  These two strands are the one through the dart
`(c, 0)` and the one through the dart `(c, 2)`, so an arrow at `c` is recorded by saying which of
them is its tail.

See more: ors-odd-khovanov-homology p.5
Convention: `false` means that the tail of the arrow at `c` is on the strand through the dart `(c, 0)` and the head on the strand through `(c, 2)`; `true` means the opposite arrow. -/
abbrev Arrows (D : PD) : Type := D.Crossing → Bool

namespace Arrows

variable {D : PD} (a : Arrows D) (c : D.Crossing)

/-- A dart on the strand of the 0-resolution at which the arrow at `c` starts. -/
def tail : D.Dart := (c, if a c then 2 else 0)

/-- A dart on the strand of the 0-resolution at which the arrow at `c` ends. -/
def head : D.Dart := (c, if a c then 0 else 2)

/-- A dart on the strand of the 1-resolution at which the arrow at `c`, turned a quarter turn
counterclockwise, starts.  The quarter turn takes each dart to the next one counterclockwise, and
the two darts of a strand of the 0-resolution to the two darts of a strand of the
1-resolution.

See more: ors-odd-khovanov-homology p.4
Convention: the direction is recorded by a dart on the strand at the tail, namely the next dart counterclockwise after the dart that records the tail of the arrow. -/
def turnedTail : D.Dart := D.rot (a.tail c)

/-- A dart on the strand of the 1-resolution at which the turned arrow at `c` ends.

See more: ors-odd-khovanov-homology p.4 -/
def turnedHead : D.Dart := D.rot (a.head c)

end Arrows

/-- The circle of the state `t` through the first dart of a circle of the state `s`; a component
without crossings stays itself.  When the change from `s` to `t` merges circles, this sends each
circle to the circle into which it goes.  When it splits a circle, this sends that circle to one
of its parts and is a section of the map in the other direction. -/
def circleTransfer (D : PD) (s t : D.State) : D.Circle s → D.Circle t :=
  Sum.elim (fun d => D.dartCircle t d.1) (D.loopCircle t)

/-- The exterior algebra `Λ* V(D_s)` over `R` of the free module `V(D_s)` with the circles of the
state `s` as a basis.  The circle `C` is the element `ExteriorAlgebra.ι R (Finsupp.single C 1)`.

See more: ors-odd-khovanov-homology p.3 -/
abbrev CircleExterior (R : Type u) [CommRing R] (D : PD) (s : D.State) : Type u :=
  ExteriorAlgebra R (D.Circle s →₀ R)

/-- The element of degree one of the exterior algebra given by the circle through a dart. -/
def circleGen (R : Type u) [CommRing R] (D : PD) (s : D.State) (d : D.Dart) :
    CircleExterior R D s :=
  ExteriorAlgebra.ι R (Finsupp.single (D.dartCircle s d) 1)

/-- The map of exterior algebras induced by `circleTransfer`. -/
def transferHom (R : Type u) [CommRing R] (D : PD) (s t : D.State) :
    CircleExterior R D s →ₐ[R] CircleExterior R D t :=
  ExteriorAlgebra.map (Finsupp.lmapDomain R R (circleTransfer D s t))

/-- An edge splits a circle when the two strands of the 0-resolution of its crossing, the one
through the dart `0` and the one through the dart `2`, lie on one circle at its source; otherwise
it merges two circles.

See more: ors-odd-khovanov-homology p.3
Convention: the edge is that of a planar code, where every edge is a merge or a split. -/
def Edge.IsSplit {D : PD} (e : Edge D) : Prop :=
  D.dartCircle e.source (e.crossing, 0) = D.dartCircle e.source (e.crossing, 2)

instance {D : PD} (e : Edge D) : Decidable e.IsSplit :=
  inferInstanceAs (Decidable (_ = _))

/-- The vector `a₁ - a₂` of `V` at the end of an edge: the circle through the dart `1` of its
crossing minus the circle through the dart `3`.  These darts are on the two strands of the
1-resolution, so where the edge splits a circle these are the two new circles. -/
def newCircleDiff (R : Type u) [CommRing R] {D : PD} (e : Edge D) : D.Circle e.target →₀ R :=
  Finsupp.single (D.dartCircle e.target (e.crossing, 1)) 1 -
    Finsupp.single (D.dartCircle e.target (e.crossing, 3)) 1

/-- At a split, the circle through a dart at the target goes to the circle through that dart. -/
theorem circleTransfer_dartCircle_of_isSplit {D : PD} (e : Edge D) (h : e.IsSplit) (d : D.Dart) :
    circleTransfer D e.target e.source (D.dartCircle e.target d) = D.dartCircle e.source d := by
  rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
    ⟨hne, -, -⟩ | ⟨-, -, hiff⟩
  · exact absurd h hne
  · exact (hiff _ _).2 (Or.inl ((D.dartCircle_eq_iff_circleSetoid _ _ _).2
      (Setoid.symm' _ (D.circleSetoid_circleRoot _ d))))

/-- A circle at the start of a split, taken to a part and back, is itself. -/
theorem circleTransfer_comp_of_isSplit {D : PD} (e : Edge D) (h : e.IsSplit) :
    circleTransfer D e.target e.source ∘ circleTransfer D e.source e.target = id := by
  funext C
  rcases D.exists_eq_dartCircle_or_eq_loopCircle e.source C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact (circleTransfer_dartCircle_of_isSplit e h _).trans
      ((D.dartCircle_eq_iff_circleSetoid _ _ _).2
        (Setoid.symm' _ (D.circleSetoid_circleRoot _ d)))
  · rfl

/-- A merge of the two new circles of a split kills their difference. -/
theorem span_newCircleDiff_le_ker (R : Type u) [CommRing R] {D : PD} (e : Edge D)
    (h : e.IsSplit) :
    Submodule.span R {newCircleDiff R e} ≤
      LinearMap.ker (Finsupp.lmapDomain R R (circleTransfer D e.target e.source)) := by
  have hq : ∀ i, D.dartCircle e.source (e.crossing, i) = D.dartCircle e.source (e.crossing, 0) :=
    fun i => (KhovanovB.LadybugFace.dartCircle_eq_or e.source e.crossing i).elim id
      (fun h' => h'.trans (Eq.symm h))
  refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  simp only [LinearMap.mem_ker, newCircleDiff, map_sub, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, circleTransfer_dartCircle_of_isSplit e h]
  rw [hq 1, hq 3, sub_self]

/-- Modulo the difference of the two new circles of a split, a circle at the target is the part
of its merged circle that the transfer chooses. -/
theorem mkQ_transfer_transfer (R : Type u) [CommRing R] {D : PD} (e : Edge D) (h : e.IsSplit)
    (C : D.Circle e.target) :
    (Submodule.span R {newCircleDiff R e}).mkQ (Finsupp.single
        (circleTransfer D e.source e.target (circleTransfer D e.target e.source C)) 1) =
      (Submodule.span R {newCircleDiff R e}).mkQ (Finsupp.single C 1) := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle e.target C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  swap
  · rfl
  rw [circleTransfer_dartCircle_of_isSplit e h,
    show circleTransfer D e.source e.target (D.dartCircle e.source d) =
      D.dartCircle e.target (D.circleRoot e.source d) from rfl]
  rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
    ⟨hne, -, -⟩ | ⟨-, -, hiff⟩
  · exact absurd h hne
  rcases (hiff _ _).1 ((D.dartCircle_eq_iff_circleSetoid e.source _ _).2
      (D.circleSetoid_circleRoot e.source d)) with heq | ⟨h₁, h₂⟩
  · rw [show D.dartCircle e.target d = _ from heq]
  · have h13 : (Submodule.span R {newCircleDiff R e}).mkQ
        (Finsupp.single (D.dartCircle e.target (e.crossing, 1)) 1) =
        (Submodule.span R {newCircleDiff R e}).mkQ
          (Finsupp.single (D.dartCircle e.target (e.crossing, 3)) 1) :=
      (Submodule.Quotient.eq _).2 (Submodule.subset_span rfl)
    have h02 : ∀ i : ZMod 4, i = 0 ∨ i = 2 → (Submodule.span R {newCircleDiff R e}).mkQ
        (Finsupp.single (D.dartCircle e.target (e.crossing, i)) 1) =
        (Submodule.span R {newCircleDiff R e}).mkQ
          (Finsupp.single (D.dartCircle e.target (e.crossing, 1)) 1) := by
      intro i hi
      have key : (i + 1 = 1 ∨ i + 1 = 3) ∧ (i - 1 = 1 ∨ i - 1 = 3) := by
        rcases hi with rfl | rfl <;> decide
      have hs := D.dartCircle_smooth e.target (e.crossing, i)
      unfold PD.smooth at hs
      split_ifs at hs
      · rcases key.1 with k | k <;> rw [k] at hs <;> rw [← hs]
        exact h13.symm
      · rcases key.2 with k | k <;> rw [k] at hs <;> rw [← hs]
        exact h13.symm
    have aux : ∀ x, D.dartCircle e.target x = D.dartCircle e.target (e.crossing, 0) ∨
        D.dartCircle e.target x = D.dartCircle e.target (e.crossing, 2) →
        (Submodule.span R {newCircleDiff R e}).mkQ (Finsupp.single (D.dartCircle e.target x) 1) =
        (Submodule.span R {newCircleDiff R e}).mkQ
          (Finsupp.single (D.dartCircle e.target (e.crossing, 1)) 1) := by
      rintro x (hx | hx) <;> rw [hx]
      · exact h02 0 (Or.inl rfl)
      · exact h02 2 (Or.inr rfl)
    exact (aux _ h₂).trans (aux _ h₁).symm

/-- The natural identification `V(S₁)/(a₁ - a₂) ≅ V(S₂)` at the merge cobordism that undoes an
edge `e` at which a circle splits.  `V(S₁)` is the free module on the circles at the target of
`e`, `a₁` and `a₂` are the two of them at its crossing, and `V(S₂)` is the free module on the
circles at its source; the class of the circle through a dart is the circle through that dart.

See more: ors-odd-khovanov-homology p.3 -/
def mergeQuotientEquiv (R : Type u) [CommRing R] {D : PD} (e : Edge D) (h : e.IsSplit) :
    ((D.Circle e.target →₀ R) ⧸ Submodule.span R {newCircleDiff R e}) ≃ₗ[R]
      (D.Circle e.source →₀ R) :=
  LinearEquiv.ofLinearMap
    ((Submodule.span R {newCircleDiff R e}).liftQ
      (Finsupp.lmapDomain R R (circleTransfer D e.target e.source))
      (span_newCircleDiff_le_ker R e h))
    ((Submodule.span R {newCircleDiff R e}).mkQ ∘ₗ
      Finsupp.lmapDomain R R (circleTransfer D e.source e.target))
    (by rw [← LinearMap.comp_assoc, Submodule.liftQ_mkQ, ← Finsupp.lmapDomain_comp,
      circleTransfer_comp_of_isSplit e h, Finsupp.lmapDomain_id])
    (by
      refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun C r => ?_)
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
      congr 1
      simpa [Finsupp.mapDomain_single] using mkQ_transfer_transfer R e h C)

/-- The map `F_M` of a merge cobordism `M : S₁ → S₂`, for the merge that undoes an edge `e` at
which a circle splits: `S₁` consists of the circles at the target of `e` and `S₂` of those at its
source, and `M` joins the two circles `a₁`, `a₂` of `S₁` at the crossing of `e`.  It is the algebra
map induced by the projection `V(S₁) → V(S₁)/(a₁ - a₂)` followed by the natural identification of
this quotient with `V(S₂)`.

See more: ors-odd-khovanov-homology p.3
Convention: the merge cobordism is given by the edge that it undoes, together with the proof that this edge splits a circle. -/
def collapseHom (R : Type u) [CommRing R] {D : PD} (e : Edge D)
    (h : e.IsSplit) :
    CircleExterior R D e.target →ₐ[R] CircleExterior R D e.source :=
  ExteriorAlgebra.map ((mergeQuotientEquiv R e h).toLinearMap ∘ₗ Submodule.mkQ _)

/-- The element `a₁ - a₂` of a split: the circle at the tail of the turned arrow at the crossing of
the edge minus the circle at its head, in the exterior algebra at the target.

See more: ors-odd-khovanov-homology p.4 -/
def splitDifference (R : Type u) [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    CircleExterior R D e.target :=
  circleGen R D e.target (a.turnedTail e.crossing) -
    circleGen R D e.target (a.turnedHead e.crossing)

/-- The map `F_e` of an edge `e` of the cube of resolutions, from the exterior algebra on the
circles at its source to that at its target.

If the strands of the crossing of `e` lie on two circles at the source, the edge merges them into
one, and `F_e` is the algebra map that sends both to the merged circle and fixes the other
circles.  Otherwise the edge splits one circle into the circle `a₁` at the tail of the turned
arrow and the circle `a₂` at its head, and `F_e ω = (a₁ - a₂) ∧ ω'`, where `ω'` is a preimage of
`ω` under the algebra map that sends `a₁` and `a₂` to the circle that is split and fixes the other
circles.  The value does not depend on the preimage; the one used here is the image of `ω` under
`circleTransfer`.

See more: ors-odd-khovanov-homology p.3
See more: ors-odd-khovanov-homology p.4
Convention: the arrow is turned a quarter turn counterclockwise; every edge of a planar code merges two circles or splits one, so no further case occurs; any commutative ring of coefficients is allowed, the source's being ℤ. -/
def edgeMap (R : Type u) [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    CircleExterior R D e.source →ₗ[R] CircleExterior R D e.target :=
  if e.IsSplit then
    LinearMap.mulLeft R (splitDifference R a e) ∘ₗ
      (transferHom R D e.source e.target).toLinearMap
  else (transferHom R D e.source e.target).toLinearMap

end OddKhovanov
