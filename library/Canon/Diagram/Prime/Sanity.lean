/-
Tests of prime link diagrams.
-/
import Canon.Diagram.Prime
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Diagram.FaceWalk
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Sphere

/-!
# Tests of prime diagrams

* Prime: the standard diagrams of the trefoils, the Hopf link, the figure-eight knot and the knot
  `8_19`; the diagrams of the unknot with one crossing; every diagram without crossings.
* Not prime: the connected sum of two trefoil diagrams, where the curve crosses the two arcs that
  join the summands; the trefoil with a curl and the chain of curls, where it goes around a curl;
  two curls side by side, where no two arcs lie between the same two regions but the two pieces
  are separated by a curve pushed across an arc.
* A diagram drawn in the plane is prime exactly when every simple closed curve that crosses it
  transversally in two points, neither of them a crossing, has a side without crossings.  The curves
  may be taken in the plane or in the sphere, through the pole too.  Every plane diagram has a code,
  and every code is drawn by a plane diagram, so this decides about all of them.
* In a prime diagram any two crossings are joined by a chain of arcs, a crossing with a curl is
  the only crossing, and a prime diagram with at least two crossings has no isthmus; the sum of
  the two trefoil diagrams has no isthmus either and is not prime.
* Being prime does not depend on which strands pass over, on the numbering of the crossings, nor
  on the components without crossings.
-/

namespace Diagram

namespace PD

namespace PrimeSanity

open LinkPoly

/-! ### Prime diagrams -/

/-- The standard diagrams of the two trefoils, of the Hopf link and of the figure-eight knot are
prime. -/
theorem standard_isPrime :
    HomflyExample.trefoilLeft.IsPrime ∧ HomflyExample.trefoilRight.IsPrime ∧
      HomflyExample.hopf.IsPrime ∧ HomflyExample.figureEight.IsPrime := by
  decide

/-- The standard diagram of the knot `8_19` is prime. -/
theorem knot819_isPrime : HomflyExample.knot819.IsPrime := by
  decide +kernel

/-- The diagrams of the unknot with one crossing are prime: a curve that crosses them twice has
the crossing on one side only. -/
theorem kink_isPrime : HomflyExample.kinkPos.IsPrime ∧ HomflyExample.kinkNeg.IsPrime := by
  decide

/-- A diagram without crossings is prime. -/
theorem isPrime_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) : D.IsPrime :=
  ⟨by rw [D.numPieces_eq_zero_iff.2 h]; exact Nat.zero_le 1,
    fun d => (Fin.cast h d.1).elim0⟩

/-- Circles without crossings form a prime diagram. -/
theorem loops_isPrime (k : ℕ) : (HomflyExample.loops k).IsPrime :=
  isPrime_of_numCrossings_eq_zero _ rfl

/-! ### Diagrams that are not prime -/

/-- The connected sum of the two trefoil diagrams is not prime. -/
theorem squareKnot_not_isPrime : ¬ Example.squareKnot.IsPrime := by
  decide +kernel

/-- In the connected sum of the two trefoil diagrams the two arcs that join the summands, the arc
from the first crossing of the one trefoil to the second crossing of the other and the arc from
the first crossing of the other to the second crossing of the one, lie between the same two
regions. -/
theorem squareKnot_sameCycle :
    Example.squareKnot.edge (⟨0, by decide⟩, 0) = (⟨4, by decide⟩, 3) ∧
      Example.squareKnot.edge (⟨3, by decide⟩, 0) = (⟨1, by decide⟩, 3) ∧
      Example.squareKnot.nextCorner.SameCycle (⟨0, by decide⟩, 0) (⟨3, by decide⟩, 0) ∧
      Example.squareKnot.nextCorner.SameCycle (⟨4, by decide⟩, 3) (⟨1, by decide⟩, 3) := by
  decide +kernel

/-- The trefoil with a curl is not prime: a curve around the curl has the crossing of the curl on
one side and the three other crossings on the other side. -/
theorem curledTrefoil_not_isPrime : ¬ Example.curledTrefoil.IsPrime := by
  decide +kernel

/-- The chain of three curls and the diagram of the unknot with two crossings are not prime. -/
theorem curlChain_not_isPrime :
    ¬ Example.curlChain.IsPrime ∧ ¬ HomflyExample.twoCrossingUnknot.IsPrime := by
  decide +kernel

/-- Two curls side by side do not form a prime diagram, although no two of their arcs lie between
the same two regions: the diagram is in two pieces, each with a crossing. -/
theorem twoCurls_not_isPrime :
    ¬ Example.twoCurls.IsPrime ∧
      ∀ d d' : Example.twoCurls.Dart, Example.twoCurls.nextCorner.SameCycle d d' →
        Example.twoCurls.nextCorner.SameCycle (Example.twoCurls.edge d)
          (Example.twoCurls.edge d') → d' = d := by
  decide

/-- The connected sum of the two trefoil diagrams has no isthmus: a reduced diagram need not be
prime. -/
theorem squareKnot_isIsthmusFree : Example.squareKnot.IsIsthmusFree := by
  decide +kernel

/-! ### Simple closed curves -/

section Curves

open Set Metric
open scoped ContDiff

/-- Every plane diagram has a code, so that the next theorems are about all plane diagrams. -/
theorem exists_presents_plane {n : ℕ} (D : PlaneDiagram n) :
    ∃ (P : PD) (o : P.Orientation), P.Presents o D :=
  exists_presents D

/-- Every code is drawn by a plane diagram, so that the next theorems are about all codes. -/
theorem exists_plane_presents (P : PD) :
    ∃ (o : P.Orientation) (n : ℕ) (D : PlaneDiagram n), P.Presents o D := by
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨n, L, D, hD, -⟩ := P.exists_isDiagramOf o
  exact ⟨o, n, D, hD⟩

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}

/-- **The definition by curves in the sphere**: a plane diagram is prime exactly when every smooth
simple closed curve in the sphere that crosses it transversally in exactly two points, neither of
them a crossing, has a side without crossings. -/
theorem isPrime_iff_forall_sphereCurve (h : P.Presents o D) :
    P.IsPrime ↔ ∀ C : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContDiff ℝ ∞ (fun t => (C t : EuclideanSpace ℝ (Fin 3))) →
      Function.Periodic C (2 * Real.pi) →
      (∀ t, deriv (fun t => (C t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) →
      (∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      (toTwoSphere '' (⋃ i, range (D i)) ∩ range C).ncard = 2 →
      (∀ i s t, toTwoSphere (D i s) = C t → D i s ∉ D.crossings ∧ LinearIndependent ℝ
        ![deriv (fun s => (toTwoSphere (D i s) : EuclideanSpace ℝ (Fin 3))) s,
          deriv (fun t => (C t : EuclideanSpace ℝ (Fin 3))) t]) →
      ∃ x ∉ range C, Disjoint (connectedComponentIn (range C)ᶜ x) (toTwoSphere '' D.crossings) :=
  FurtherNotions.PrimeDiagram.isPrime_iff_forall_sphereCurve h

/-- **The definition by curves in the plane**, where a smooth simple closed curve is a plane diagram
of one component without crossings. -/
theorem isPrime_iff_forall_curve (h : P.Presents o D) :
    P.IsPrime ↔ ∀ C : PlaneDiagram 1, C.crossings = ∅ →
      ((⋃ i, range (D i)) ∩ range (C 0)).ncard = 2 →
      (∀ i s t, D i s = C 0 t → D i s ∉ D.crossings ∧
        LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) →
      ∃ x ∉ range (C 0), Disjoint (connectedComponentIn (range (C 0))ᶜ x) D.crossings :=
  FurtherNotions.PrimeDiagram.isPrime_iff_forall_curve h

/-- In a prime diagram every simple closed curve, smooth or not, that meets the diagram in at most
two points, neither of them a crossing, has a side without crossings. -/
theorem IsPrime.exists_disjoint (hP : P.IsPrime) (h : P.Presents o D)
    {γ : _root_.Circle → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ) (hinj : Function.Injective γ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : (⋃ i, range (D i)) ∩ range γ ⊆ {p, q})
    (hc : Disjoint (range γ) D.crossings) :
    ∃ x ∉ range γ, Disjoint (connectedComponentIn (range γ)ᶜ x) D.crossings :=
  FurtherNotions.PrimeDiagram.exists_disjoint_of_isPrime h hP hγ hinj hpq hc

end Curves

/-! ### Properties -/

/-- In a prime diagram any two crossings are joined by a chain of arcs. -/
theorem IsPrime.reflTransGen_adj {D : PD} (h : D.IsPrime) (c c' : D.Crossing) :
    Relation.ReflTransGen D.Adj c c' := by
  have hpos : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  exact D.reachable_of_numPieces_eq_one (le_antisymm h.1 hpos) c c'

/-- In a prime diagram a crossing with a curl, an arc that joins two neighbouring darts of the
crossing, has a second curl on the other two darts. -/
theorem IsPrime.edge_add_two {D : PD} (h : D.IsPrime) {c : D.Crossing} {i : ZMod 4}
    (hl : D.edge (c, i) = (c, i + 1)) : D.edge (c, i + 2) = (c, i + 3) := by
  have h1 : D.nextCorner.SameCycle (c, i + 2) (D.edge (c, i + 3)) := by
    refine Equiv.Perm.SameCycle.symm ⟨2, ?_⟩
    change D.rot (D.edge (D.rot (D.edge (D.edge (c, i + 3))))) = (c, i + 2)
    rw [D.edge_edge]
    change D.rot (D.edge (c, i + 3 + 1)) = (c, i + 2)
    rw [show i + 3 + 1 = i from (by decide : ∀ i : ZMod 4, i + 3 + 1 = i) i, hl]
    change (c, i + 1 + 1) = (c, i + 2)
    rw [show i + 1 + 1 = i + 2 from (by decide : ∀ i : ZMod 4, i + 1 + 1 = i + 2) i]
  have h2 : D.nextCorner.SameCycle (D.edge (c, i + 2)) (D.edge (D.edge (c, i + 3))) := by
    refine ⟨1, ?_⟩
    rw [D.edge_edge]
    change D.rot (D.edge (D.edge (c, i + 2))) = (c, i + 3)
    rw [D.edge_edge]
    change (c, i + 2 + 1) = (c, i + 3)
    rw [show i + 2 + 1 = i + 3 from (by decide : ∀ i : ZMod 4, i + 2 + 1 = i + 3) i]
  have h3 := h.2 (c, i + 2) (D.edge (c, i + 3)) h1 h2
  rw [← h3, D.edge_edge]

/-- A prime diagram with a curl at a crossing has no other crossing: it is a diagram of the unknot
with one crossing, together with components without crossings. -/
theorem IsPrime.numCrossings_eq_one {D : PD} (h : D.IsPrime) {c : D.Crossing} {i : ZMod 4}
    (hl : D.edge (c, i) = (c, i + 1)) : D.numCrossings = 1 := by
  have hl' : D.edge (c, i + 1) = (c, i) := by rw [← hl, D.edge_edge]
  have h2 : D.edge (c, i + 2) = (c, i + 3) := IsPrime.edge_add_two h hl
  have h3 : D.edge (c, i + 3) = (c, i + 2) := by rw [← h2, D.edge_edge]
  have hadj : ∀ x, D.Adj c x → x = c := by
    rintro x ⟨j, rfl⟩
    have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
      have : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
      exact this i j
    rcases hj with rfl | rfl | rfl | rfl
    · rw [hl]
    · rw [hl']
    · rw [h2]
    · rw [h3]
  have hall : ∀ x, Relation.ReflTransGen D.Adj c x → x = c := by
    intro x hx
    induction hx with
    | refl => rfl
    | tail _ hbx ih => exact hadj _ (ih ▸ hbx)
  have hsub : ∀ x : D.Crossing, x = c := fun x => hall x (IsPrime.reflTransGen_adj h c x)
  have hcard : Fintype.card D.Crossing = 1 :=
    Fintype.card_eq_one_iff.2 ⟨c, hsub⟩
  rwa [Fintype.card_fin] at hcard

/-- In a prime diagram the two sides of an arc are different regions. -/
theorem IsPrime.not_sameCycle_edge {D : PD} (h : D.IsPrime) (d : D.Dart) :
    ¬ D.nextCorner.SameCycle d (D.edge d) := fun hs =>
  D.edge_ne d (h.2 d (D.edge d) hs (by rw [D.edge_edge]; exact hs.symm))

/-- A prime diagram with at least two crossings is reduced: none of its crossings is an isthmus.
If two opposite corners at a crossing lie in one region, the two arcs that leave the crossing on
either side of a corner between them lie between the same two regions. -/
theorem IsPrime.isIsthmusFree {D : PD} (h : D.IsPrime) (h2 : 2 ≤ D.numCrossings) :
    D.IsIsthmusFree := by
  have hstep : ∀ d : D.Dart, D.nextCorner (D.edge d) = D.rot d := fun d => by
    change D.rot (D.edge (D.edge d)) = D.rot d
    rw [D.edge_edge]
  have hadj : ∀ (c : D.Crossing) (i : ZMod 4), ¬ D.nextCorner.SameCycle (c, i) (c, i + 1) := by
    intro c i hs
    have h1 : D.nextCorner.SameCycle (c, i) (D.nextCorner (D.edge (c, i))) := by
      rw [hstep]
      exact hs
    exact IsPrime.not_sameCycle_edge h (c, i) (Equiv.Perm.sameCycle_apply_right.1 h1)
  rintro c ⟨i, j, hij, hs⟩
  have hj : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 :=
    (by decide : ∀ i j : ZMod 4, i ≠ j → j = i + 1 ∨ j = i + 2 ∨ i = j + 1) i j hij
  rcases hj with rfl | rfl | rfl
  · exact hadj c i hs
  · have h1 : D.nextCorner.SameCycle (c, i) (D.edge (c, i + 1)) := by
      refine Equiv.Perm.sameCycle_apply_right.1 ?_
      rw [hstep]
      change D.nextCorner.SameCycle (c, i) (c, i + 1 + 1)
      rw [show i + 1 + 1 = i + 2 from (by decide : ∀ i : ZMod 4, i + 1 + 1 = i + 2) i]
      exact hs
    have h3 : D.nextCorner.SameCycle (D.edge (c, i)) (D.edge (D.edge (c, i + 1))) := by
      rw [D.edge_edge]
      exact ⟨1, hstep (c, i)⟩
    have h4 : D.edge (c, i) = (c, i + 1) := by
      rw [← h.2 (c, i) (D.edge (c, i + 1)) h1 h3, D.edge_edge]
    have h5 := IsPrime.numCrossings_eq_one h h4
    omega
  · exact hadj c j hs.symm

/-- Whether a diagram is prime does not depend on which strands pass over. -/
theorem isPrime_mirror (D : PD) : D.mirror.IsPrime ↔ D.IsPrime := by
  unfold IsPrime
  rw [D.mirror_numPieces]
  exact Iff.rfl

/-- Being prime does not depend on the numbering of the crossings and of their darts. -/
theorem isPrime_congr {D D' : PD} (h : D.Iso D') : D.IsPrime ↔ D'.IsPrime := by
  have key : ∀ {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4},
      D.IsIsoVia D' e r → D'.IsPrime → D.IsPrime := by
    intro D D' e r hv hp
    refine ⟨hv.numPieces_eq ▸ hp.1, fun d d' h1 h2 => ?_⟩
    have h1' := (hv.sameCycle_faceWalk_dartEquiv d d').2 h1
    have h2' := (hv.sameCycle_faceWalk_dartEquiv (D.edge d) (D.edge d')).2 h2
    rw [← hv.edge_dartEquiv, ← hv.edge_dartEquiv] at h2'
    exact hv.dartEquiv.injective (hp.2 _ _ h1' h2')
  obtain ⟨e, r, hv⟩ := (iso_iff D D').1 h
  exact ⟨key hv.symm, key hv⟩

/-- Components without crossings do not matter. -/
theorem isPrime_loops_add (D : PD) (k : ℕ) :
    PD.IsPrime { D with loops := D.loops + k } ↔ D.IsPrime := by
  have h : PD.numPieces { D with loops := D.loops + k } = D.numPieces := by
    unfold numPieces
    exact congrArg Finset.card (Finset.image_congr fun c _ => D.ball_loops_add k c _)
  unfold IsPrime
  rw [h]
  exact Iff.rfl

end PrimeSanity

end PD

end Diagram
