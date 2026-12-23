import Canon.FockGoncharov.Atlas.Sanity
import Canon.FockGoncharov.CanonicalA
import Canon.FockGoncharov.PositiveSpace.Sanity
import Canon.FockGoncharov.RibbonGraph.Sanity
import Canon.Lemmas.FockGoncharov.MatrixValue
import Canon.Lemmas.FockGoncharov.StepProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the integral tropical points of the `A`-space and the canonical map `I_A`

The coordinate of the lamination of a tropical point on an edge is shown to be half the total
weight of its curves through the edge, for every ribbon graph, and the reconstruction of the
curves from the coordinates is shown to work: the strands along the edges are joined at the
vertices into closed curves, so that the search for the closed path of a strand always succeeds.
On the sphere with three punctures every lamination is a union of loops around the punctures and
its canonical function is a monomial, also for negative weights. On the once-punctured torus the
lamination with coordinates `(1, 1, 0)` is the closed curve along the first two edges with
weight two, its canonical function is computed, and the curve with weight four is seen to give
the trace of the fourth power of the monodromy, not the square of the trace of the square. On
two disjoint once-punctured tori the canonical function of the union of two closed curves that
are not isotopic, with the weights two and four, is the product of the canonical functions of
the two curves; the same holds on a connected surface, the torus with two punctures, for two
disjoint closed curves that are not isotopic and whose strands run side by side along one edge.
For every ribbon graph, adding loops of weight `t` around all the holes multiplies the canonical
function by the `t`-th power of the product of the coordinates; the loops around all the holes
alone give this power, which is an extremal element of the `X`-space for its whole atlas, a case
of Conjecture 12.2 of the source on every surface. The factor of a curve in the canonical
function does not depend on the strand or on the direction from which the curve is read.

The next sections are about the tropical points themselves. A point is determined by its
coordinates in the chart of the graph, which may be any integers; its coordinates in two charts
that differ by a flip are related by the formula (12.5) of the source, which is an involution
and the tropical limit of the flip of the `A`-space; the tropical horocycle length of a hole is
minus the weight of the loop around the hole, and the involutions of the holes change the signs
of these weights. Coordinates in flipped and rescaled charts are computed on the torus and on
the sphere with three punctures. Finally the coordinates of a tropical point in a chart are
shown to be the tropical values, at the point, of the coordinates of that chart of the atlas of
the `A`-space: the tropical transition maps are the tropicalizations of the transition maps. It
follows that the weight of the loop around a hole is the same in all the charts joined by flips.
For every ribbon graph the canonical function of the loop around a single hole is the power of
the product of the coordinates along the face path of the hole; this product is the square of
the eigenvalue, on the framing line, of the monodromy around the hole, as Definition 12.4 of the
source asks, and the involution of the hole turns the loop into the loop of the opposite weight,
whose canonical function is the inverse.

Three sections then prove parts of Theorem 12.2 of the source in the chart of the graph,
for every ribbon graph and every tropical point. The canonical function is a Laurent polynomial
with natural coefficients in the coordinates of that chart, it has a positive value at every
point with positive rational coordinates, computed by the same products of matrices of numbers,
and so it is never the zero function. Its highest term is the monomial of the coordinates of the
tropical point: the function is this monomial times a polynomial with natural coefficients and
constant term `1` in the inverses of the coordinates.

The next section deduces from the highest terms that the canonical functions of the tropical
points are linearly independent over the integers, for every ribbon graph: the maps `I_A` and
`I_A⁺` of Conjecture 12.2 of the source are injective.

The last sections prove that the canonical function does not depend on the chart in which it is
computed, for every ribbon graph, every tropical point and every edge `k` that is not a loop.
The curves of the tropical point are the same in the chart of the graph flipped at `k`: a curve
is cut into its passes between the strands that run along edges other than `k`, and each pass
before the flip corresponds to a pass after the flip through the same two strands. The
monodromies along corresponding passes, in the coordinates before and after the flip, are
conjugate by diagonal matrices up to a scalar, which is not `1` only for a pass that crosses
the quadrilateral of `k`; the scalars of all the crossings make up for the change of the
monomial of the coordinates of the tropical point. So the value of the canonical function of the
point in the flipped chart, at the flipped coordinates, is its value in the chart of the graph
(`value_flipped`). It follows that the canonical function is a Laurent polynomial with natural
coefficients in the coordinates of every chart of the atlas of the `X`-space
(`canonicalA_mem_goodPositive_xAtlas`): statement 1 of Theorem 12.2 of the source in all
charts, which says that the map `I_A⁺` of Conjecture 12.2 takes its values in the positive good
Laurent polynomials of the `X`-space.

The very last section compares the canonical function with Definition 12.4 of the source. The
variables `X_e` are the cross-ratio coordinates of framed local systems; at every such system,
given by matrices along the edges of the graph and a line at every hole, the canonical function
has the value that the definition gives: the product of the traces of the powers of the
monodromies around the curves and of the powers of the eigenvalues around the holes
(`value_sq_eq_monodromy`). On the once-punctured torus the function of the lamination `(1, 1, 0)`
is the trace of the square of the monodromy around a curve that does not meet the third edge, so
it does not depend on the coordinate of this edge (`weightTwo_value_eq_trace`).
-/

namespace FockGoncharov

namespace CanonicalASanity

open TrivalentRibbonGraph RibbonGraphSanity

section General

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- Turning right, coming back along the same edge and turning left leads back to the first
edge, run in the opposite direction. -/
theorem left_otherEnd_right (d : E × Bool) : Γ.left (otherEnd (Γ.right d)) = otherEnd d := by
  simp [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, otherEnd_otherEnd]

/-- Turning right, coming back along the same edge and turning right again leads to the edge
reached from the first one by a left turn: the three edges at a vertex. -/
theorem right_otherEnd_right (d : E × Bool) : Γ.right (otherEnd (Γ.right d)) = Γ.left d := by
  have h := Γ.rot_rot_rot (Γ.left d)
  rw [rot_left] at h
  simp only [TrivalentRibbonGraph.right, Equiv.Perm.coe_mul, Function.comp_apply,
    otherEnd_otherEnd]
  exact h

/-- The weights through the two corners on either side of an edge at one of its ends add up to
twice the coordinate of the edge: every curve through the edge turns left or right there. -/
theorem corner_add_corner [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ) (d : E × Bool) :
    l.corner d + l.corner (otherEnd (Γ.right d)) = 2 * l.coord d.1 := by
  unfold ATropicalPoint.corner
  rw [left_otherEnd_right, right_otherEnd_right]
  have h1 : (otherEnd (Γ.right d)).1 = (Γ.right d).1 := rfl
  have h2 : (otherEnd d).1 = d.1 := rfl
  rw [h1, h2]
  ring

variable [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The lamination `ATropicalPoint.ofCoord a` has the coordinates `a` in the chart of `Γ`. -/
@[simp]
theorem coord_ofCoord (a : E → ℤ) : (ATropicalPoint.ofCoord a : ATropicalPoint Γ).coord = a :=
  rfl

/-- The loop around a hole passes through every corner of the hole. -/
theorem loopWeight_le_corner (d : E × Bool) : l.loopWeight d ≤ l.corner d := by
  have h : d ∈ Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d := by simp
  exact Finset.inf'_le l.corner h

/-- The weight of the loop around a hole does not depend on the oriented edge of its face path
from which it is read. -/
theorem loopWeight_eq_of_hole_eq {d d' : E × Bool} (h : Γ.hole d' = Γ.hole d) :
    l.loopWeight d' = l.loopWeight d := by
  unfold ATropicalPoint.loopWeight
  exact Finset.inf'_congr _ (by rw [h]) fun _ _ => rfl

/-- The number of strands that turn left after `d` is the weight through the corner minus the
weight of the loop around the hole, and this difference is not negative. -/
theorem bundle_eq (d : E × Bool) : (l.bundle d : ℤ) = l.corner d - l.loopWeight d :=
  Int.toNat_of_nonneg (sub_nonneg.2 (loopWeight_le_corner l d))

/-- **The coordinate of an edge is half the total weight of the curves through it.** The number
of strands along the edge, plus the weights of the loops around the holes on its two sides, is
twice the coordinate. -/
theorem width_add_loopWeight (d : E × Bool) :
    (l.width d : ℤ) + l.loopWeight d + l.loopWeight (otherEnd d) = 2 * l.coord d.1 := by
  have h1 := bundle_eq l d
  have h2 := bundle_eq l (otherEnd (Γ.right d))
  have h3 : l.loopWeight (otherEnd (Γ.right d)) = l.loopWeight (otherEnd d) :=
    loopWeight_eq_of_hole_eq l (by rw [← left_otherEnd_right (Γ := Γ) d, hole_left])
  have h4 := corner_add_corner l d
  unfold ATropicalPoint.width
  push_cast
  rw [h1, h2, h3]
  linarith

/-- The same strands run along an edge, whichever end it is seen from. -/
theorem width_otherEnd (d : E × Bool) : l.width (otherEnd d) = l.width d := by
  have h1 := width_add_loopWeight l d
  have h2 := width_add_loopWeight l (otherEnd d)
  rw [otherEnd_otherEnd] at h2
  have h3 : (otherEnd d).1 = d.1 := rfl
  rw [h3] at h2
  exact_mod_cast (by linarith : (l.width (otherEnd d) : ℤ) = l.width d)

/-- The strands are the curves that do not surround a hole: at some corner of every hole no
strand turns left, so no strand runs all the way around the hole. -/
theorem exists_bundle_eq_zero (d : E × Bool) :
    ∃ d', Γ.hole d' = Γ.hole d ∧ l.bundle d' = 0 := by
  have hne : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).Nonempty := ⟨d, by simp⟩
  obtain ⟨d', hd', h⟩ := Finset.exists_mem_eq_inf' hne l.corner
  have hd : Γ.hole d' = Γ.hole d := (Finset.mem_filter.1 hd').2
  refine ⟨d', hd, ?_⟩
  have h5 : l.loopWeight d' = l.corner d' := by
    rw [loopWeight_eq_of_hole_eq l hd]
    exact h
  unfold ATropicalPoint.bundle
  rw [h5, sub_self]
  rfl

/-- A lamination without strands, a union of loops around holes, has a monomial as its canonical
function: the product of the powers of the eigenvalues of the loops. -/
theorem canonicalA_of_strands_eq_empty (h : l.strands = ∅) :
    canonicalA Γ l = ∏ e, coord e ^ l.coord e := by
  unfold canonicalA ATropicalPoint.value
  rw [h]
  simp

/-- A lamination in which no strand turns left anywhere has no strands. -/
theorem strands_eq_empty_of_bundle (h : ∀ d, l.bundle d = 0) : l.strands = ∅ := by
  unfold ATropicalPoint.strands ATropicalPoint.width
  refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.1 hs
  simp [h] at hd

/-- The empty lamination, with all coordinates zero, has the constant function `1` as its
canonical function. -/
theorem canonicalA_zero : canonicalA Γ (.ofCoord 0 : ATropicalPoint Γ) = 1 := by
  have hb : ∀ d, (.ofCoord 0 : ATropicalPoint Γ).bundle d = 0 := by
    intro d
    have h1 := bundle_eq (.ofCoord 0 : ATropicalPoint Γ) d
    have h2 := loopWeight_le_corner (.ofCoord 0 : ATropicalPoint Γ) d
    obtain ⟨d', hd', h0⟩ := exists_bundle_eq_zero (.ofCoord 0 : ATropicalPoint Γ) d
    have h3 := bundle_eq (.ofCoord 0 : ATropicalPoint Γ) d'
    rw [h0, loopWeight_eq_of_hole_eq _ hd'] at h3
    have hc : ∀ d, (.ofCoord 0 : ATropicalPoint Γ).corner d = 0 := fun d => by
      simp [ATropicalPoint.corner]
    rw [hc] at h1 h3
    have h4 : ((.ofCoord 0 : ATropicalPoint Γ).bundle d : ℤ) = 0 := by
      push_cast at h3
      linarith
    exact_mod_cast h4
  rw [canonicalA_of_strands_eq_empty _ (strands_eq_empty_of_bundle _ hb)]
  simp

end General

section Reconstruction

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- Turning left, coming back along the same edge and turning right leads back to the first
edge, run in the opposite direction. -/
theorem right_otherEnd_left (d : E × Bool) : Γ.right (otherEnd (Γ.left d)) = otherEnd d := by
  simp [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, otherEnd_otherEnd]

/-- A point that is moved by a map which sends a finite set into itself injectively returns to
its place, within as many steps as the set has elements. -/
theorem exists_iterate_eq_of_injOn {α : Type*} {f : α → α} {S : Finset α}
    (hf : ∀ s ∈ S, f s ∈ S) (hinj : Set.InjOn f S) {s : α} (hs : s ∈ S) :
    ∃ n, n < S.card ∧ f^[n + 1] s = s := by
  have hmem : ∀ i : ℕ, ∀ a ∈ S, f^[i] a ∈ S := by
    intro i
    induction i with
    | zero => exact fun a ha => ha
    | succ i ih => exact fun a ha => ih (f a) (hf a ha)
  have hcancel : ∀ i : ℕ, ∀ a ∈ S, ∀ b ∈ S, f^[i] a = f^[i] b → a = b := by
    intro i
    induction i with
    | zero => exact fun a _ b _ h => h
    | succ i ih => exact fun a ha b hb h => hinj ha hb (ih (f a) (hf a ha) (f b) (hf b hb) h)
  obtain ⟨i, hi, j, hj, hij, h⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S)
      (f := fun i => f^[i] s) (by simp) (fun i _ => hmem i s hs)
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j : ℕ, i < j → j < S.card + 1 → f^[i] s = f^[j] s →
      ∃ n, n < S.card ∧ f^[n + 1] s = s := by
    intro i j hij hj h
    refine ⟨j - i - 1, by omega, ?_⟩
    have h1 : j = i + (j - i - 1 + 1) := by omega
    rw [h1, Function.iterate_add_apply] at h
    exact (hcancel i s hs _ (hmem _ s hs) h).symm
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact key i j h' hj h
  · exact key j i h' hi h.symm

/-- The search for the closed path of a point succeeds when the point returns within the given
number of steps, and the path found begins with the oriented edge of the point. -/
theorem closedRoute_eq_some {S : Type*} [DecidableEq S] (next : S → S) (dart : S → E × Bool)
    (s₀ : S) : ∀ (n : ℕ) (s : S) (k : ℕ), k < n → next^[k + 1] s = s₀ →
      ∃ r, closedRoute next dart s₀ n s = some (dart s :: r)
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, s, k, hk, h => by
    rw [closedRoute]
    split_ifs with h1
    · exact ⟨[], rfl⟩
    · cases k with
      | zero => exact absurd h h1
      | succ k =>
        obtain ⟨r, hr⟩ := closedRoute_eq_some next dart s₀ n (next s) k (by omega) h
        exact ⟨dart (next s) :: r, by rw [hr]; rfl⟩

/-- When the search for the closed path of a point succeeds, the point returns within the given
number of steps. -/
theorem closedRoute_some_imp {S : Type*} [DecidableEq S] (next : S → S) (dart : S → E × Bool)
    (s₀ : S) : ∀ (n : ℕ) (s : S) (r : List (E × Bool)),
      closedRoute next dart s₀ n s = some r → ∃ k < n, next^[k + 1] s = s₀
  | 0, _, _, h => by simp [closedRoute] at h
  | n + 1, s, r, h => by
    rw [closedRoute] at h
    split_ifs at h with h1
    · exact ⟨0, Nat.succ_pos n, h1⟩
    · obtain ⟨r', hr', -⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k, hk, hk'⟩ := closedRoute_some_imp next dart s₀ n (next s) r' hr'
      exact ⟨k + 1, by omega, hk'⟩

variable [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The strands along an oriented edge are the positions below the number of strands. -/
theorem mem_strands (s : (E × Bool) × ℕ) : s ∈ l.strands ↔ s.2 < l.width s.1 := by
  unfold ATropicalPoint.strands
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨d, j, hj, rfl⟩
    exact hj
  · intro h
    exact ⟨s.1, s.2, h, rfl⟩

/-- The strands along the edge reached from `d` by a left turn: those that come from the third
edge at the vertex and those that come from `d`. -/
theorem width_left (d : E × Bool) :
    l.width (Γ.left d) = l.bundle (otherEnd (Γ.left d)) + l.bundle d := by
  rw [← width_otherEnd]
  unfold ATropicalPoint.width
  rw [right_otherEnd_left, otherEnd_otherEnd]

/-- The strands along the edge reached from `d` by a right turn: those that come from `d` and
those that come from the third edge at the vertex. -/
theorem width_right (d : E × Bool) :
    l.width (Γ.right d) = l.bundle (otherEnd (Γ.right d)) + l.bundle (otherEnd (Γ.left d)) := by
  rw [← width_otherEnd]
  unfold ATropicalPoint.width
  rw [right_otherEnd_right]

/-- The strand that follows a strand is a strand: the positions stay within the edges. -/
theorem next_mem_strands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : l.next s ∈ l.strands := by
  rw [mem_strands] at hs ⊢
  have h1 := width_left l s.1
  have h2 := width_right l s.1
  have h3 : l.width s.1 = l.bundle s.1 + l.bundle (otherEnd (Γ.right s.1)) := rfl
  unfold ATropicalPoint.next
  split_ifs with h
  · show s.2 < l.width (Γ.left s.1)
    omega
  · show l.width (Γ.right s.1) + s.2 - l.width s.1 < l.width (Γ.right s.1)
    omega

/-- Different strands are followed by different strands: the curves do not merge. -/
theorem next_injOn : Set.InjOn l.next l.strands := by
  have mixed : ∀ s t : (E × Bool) × ℕ, s.2 < l.bundle s.1 → ¬ t.2 < l.bundle t.1 →
      (Γ.left s.1, s.2) ≠ (Γ.right t.1, l.width (Γ.right t.1) + t.2 - l.width t.1) := by
    intro s t h1 h2 hst
    have h0 : Γ.left s.1 = Γ.right t.1 := (Prod.mk.inj hst).1
    have h3 : t.1 = otherEnd (Γ.right s.1) := by
      apply Γ.right.injective
      rw [right_otherEnd_right]
      exact h0.symm
    have h4 : s.2 = l.width (Γ.right t.1) + t.2 - l.width t.1 := (Prod.mk.inj hst).2
    have h5 : l.width (Γ.right t.1) = l.bundle (otherEnd (Γ.left s.1)) + l.bundle s.1 := by
      rw [← h0, width_left]
    have h6 : l.width t.1 =
        l.bundle (otherEnd (Γ.right s.1)) + l.bundle (otherEnd (Γ.left s.1)) := by
      rw [h3, width_otherEnd, width_right]
    rw [h3] at h2
    omega
  intro s hs t ht hst
  rw [Finset.mem_coe, mem_strands] at hs ht
  unfold ATropicalPoint.next at hst
  split_ifs at hst with h1 h2 h2
  · exact Prod.ext (Γ.left.injective (Prod.mk.inj hst).1) (Prod.mk.inj hst).2
  · exact absurd hst (mixed s t h1 h2)
  · exact absurd hst.symm (mixed t s h2 h1)
  · have h3 : s.1 = t.1 := Γ.right.injective (Prod.mk.inj hst).1
    have h4 : l.width (Γ.right s.1) + s.2 - l.width s.1 =
        l.width (Γ.right t.1) + t.2 - l.width t.1 := (Prod.mk.inj hst).2
    have h5 := width_right l s.1
    have h6 : l.width s.1 = l.bundle s.1 + l.bundle (otherEnd (Γ.right s.1)) := rfl
    rw [← h3] at h4 h2
    exact Prod.ext h3 (by omega)

/-- **The search for the closed path of a strand succeeds.** Every strand returns to itself
within as many steps as there are strands, so that the path of a strand is a closed path through
its oriented edge and the value given when the search fails is not used. -/
theorem route_eq_cons {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ∃ r, l.route s = s.1 :: r := by
  obtain ⟨n, hn, h⟩ :=
    exists_iterate_eq_of_injOn (fun t ht => next_mem_strands l ht) (next_injOn l) hs
  obtain ⟨r, hr⟩ := closedRoute_eq_some l.next Prod.fst s _ s n hn h
  exact ⟨r, by unfold ATropicalPoint.route; rw [hr]; rfl⟩

/-- The path of a strand is not empty. -/
theorem route_ne_nil {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : l.route s ≠ [] := by
  obtain ⟨r, hr⟩ := route_eq_cons l hs
  rw [hr]
  exact List.cons_ne_nil _ _

end Reconstruction

section Pants

/-- On the sphere with three punctures the two corners of a hole carry the same weight. -/
theorem pants_corner_left (l : ATropicalPoint pants) (d : Fin 3 × Bool) :
    l.corner (pants.left d) = l.corner d := by
  unfold ATropicalPoint.corner
  have h1 : pants.left (pants.left d) = d := (pants_left_left d).1
  have h2 : (pants.right (pants.left d)).1 = (pants.right d).1 := by
    revert d
    decide
  rw [h1, h2]
  ring

/-- The face path of a hole of the sphere with three punctures has two oriented edges. -/
theorem pants_hole_eq (d d' : Fin 3 × Bool) (h : pants.hole d' = pants.hole d) :
    d' = d ∨ d' = pants.left d := by
  revert d d'
  decide

/-- On the sphere with three punctures the weight of the loop around a hole is the weight
through either of its corners. -/
theorem pants_loopWeight_eq_corner (l : ATropicalPoint pants) (d : Fin 3 × Bool) :
    l.loopWeight d = l.corner d := by
  apply le_antisymm (loopWeight_le_corner l d)
  unfold ATropicalPoint.loopWeight
  apply Finset.le_inf'
  intro d' hd'
  rcases pants_hole_eq d d' (Finset.mem_filter.1 hd').2 with rfl | rfl
  · exact le_rfl
  · exact (pants_corner_left l d).ge

/-- The weight of the loop around the hole between the edges `0` and `1` of the sphere with
three punctures, in terms of the coordinates: the sum of the coordinates of the two edges around
the hole minus the coordinate of the third edge. -/
theorem pants_loopWeight (l : ATropicalPoint pants) :
    l.loopWeight (0, false) = l.coord 0 + l.coord 1 - l.coord 2 := by
  rw [pants_loopWeight_eq_corner]
  unfold ATropicalPoint.corner
  have h1 : pants.left (0, false) = (1, true) := by decide
  have h2 : pants.right (0, false) = (2, true) := by decide
  rw [h1, h2]

/-- On the sphere with three punctures every lamination is a union of loops around the
punctures: there are no strands. -/
theorem pants_strands (l : ATropicalPoint pants) : l.strands = ∅ :=
  strands_eq_empty_of_bundle l fun d => by
    unfold ATropicalPoint.bundle
    rw [pants_loopWeight_eq_corner, sub_self]
    rfl

/-- On the sphere with three punctures the canonical function of every lamination is the
monomial with the coordinates of the lamination as exponents: a product of powers of the
eigenvalues of the monodromies around the punctures. -/
theorem pants_canonicalA (l : ATropicalPoint pants) :
    canonicalA pants l = ∏ e, coord e ^ l.coord e :=
  canonicalA_of_strands_eq_empty l (pants_strands l)

/-- Loops around holes may have negative weights: on the sphere with three punctures there is a
lamination in which the loops around the three punctures all have the weight `-2`. -/
theorem exists_loopWeight_neg : ∃ l : ATropicalPoint pants, ∀ d, l.loopWeight d = -2 := by
  refine ⟨.ofCoord ![-2, -2, -2], fun d => ?_⟩
  rw [pants_loopWeight_eq_corner]
  revert d
  decide

/-- Loops around holes may have negative weights: the loop of weight `-2` around the hole
between the edges `0` and `1` of the sphere with three punctures is a lamination with negative
coordinates, and its canonical function is the inverse of a monomial. -/
theorem exists_coord_neg : ∃ l : ATropicalPoint pants, l.coord 0 < 0 ∧
    l.loopWeight (0, false) = -2 ∧ canonicalA pants l = (coord 0)⁻¹ * (coord 1)⁻¹ := by
  refine ⟨.ofCoord ![-1, -1, 0], by decide, ?_, ?_⟩
  · rw [pants_loopWeight]
    decide
  · rw [pants_canonicalA, Fin.prod_univ_three]
    simp [zpow_neg]

/-- A loop around a hole with a positive weight has positive coordinates: the lamination on the
sphere with three punctures with the coordinates `(1, 1, 0)` is the loop of weight `2` around
the hole between the edges `0` and `1`, with half its weight on each of the two edges along
which it runs; the loops around the other two holes have the weight `0`, and the canonical
function is `X₀ X₁`, the square of the eigenvalue of the monodromy around the hole. -/
theorem pants_loop : (.ofCoord ![1, 1, 0] : ATropicalPoint pants).loopWeight (0, false) = 2 ∧
    (.ofCoord ![1, 1, 0] : ATropicalPoint pants).loopWeight (1, false) = 0 ∧
    (.ofCoord ![1, 1, 0] : ATropicalPoint pants).loopWeight (2, false) = 0 ∧
    canonicalA pants (.ofCoord ![1, 1, 0]) = coord 0 * coord 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pants_loopWeight_eq_corner]
    decide
  · rw [pants_loopWeight_eq_corner]
    decide
  · rw [pants_loopWeight_eq_corner]
    decide
  · rw [pants_canonicalA, Fin.prod_univ_three]
    simp

end Pants

section Torus

/-- The once-punctured torus has one hole. -/
theorem torus_hole_eq (d d' : Fin 3 × Bool) : torus.hole d' = torus.hole d := by
  revert d d'
  decide

/-- On the once-punctured torus the number of strands of a lamination along an edge is even:
a single closed curve of weight one that runs once along an edge has a half-integer coordinate
there and is not among these laminations. -/
theorem torus_even_width (l : ATropicalPoint torus) (d : Fin 3 × Bool) : Even (l.width d) := by
  have h := width_add_loopWeight l d
  rw [loopWeight_eq_of_hole_eq l (torus_hole_eq d (otherEnd d))] at h
  have h2 : Even (l.width d : ℤ) := ⟨l.coord d.1 - l.loopWeight d, by linarith⟩
  exact (Int.even_coe_nat _).1 h2

/-- The lamination on the once-punctured torus with the coordinates `(1, 1, 0)`. -/
def weightTwo : ATropicalPoint torus := .ofCoord ![1, 1, 0]

/-- The lamination with the coordinates `(1, 1, 0)` is the closed curve that runs along the
edges `0` and `1`, with weight two: there are two strands along each of these edges, in each
direction, and the path of a strand is the closed path along the two edges. -/
theorem weightTwo_route : weightTwo.strands.card = 8 ∧
    weightTwo.route ((0, true), 0) = [(0, true), (1, false)] ∧
    weightTwo.mult ((0, true), 0) = 2 := by
  decide

/-- The product of the values of a function over the image of a map that is constant. -/
theorem prod_image_of_forall_eq {α β M : Type*} [DecidableEq β] [CommMonoid M] {s : Finset α}
    {f : α → β} (g : β → M) {b : β} (hs : s.Nonempty) (h : ∀ a ∈ s, f a = b) :
    ∏ q ∈ s.image f, g q = g b := by
  have h1 : s.image f = {b} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact h a ha
    · rintro rfl
      obtain ⟨a, ha⟩ := hs
      exact ⟨a, ha, h a ha⟩
  rw [h1, Finset.prod_singleton]

/-- The product of the values of a function over the image of a map with two values. -/
theorem prod_image_of_forall_eq_or {α β M : Type*} [DecidableEq β] [CommMonoid M] {s : Finset α}
    {f : α → β} (g : β → M) {b c : β} (hbc : b ≠ c) (hb : ∃ a ∈ s, f a = b)
    (hc : ∃ a ∈ s, f a = c) (h : ∀ a ∈ s, f a = b ∨ f a = c) :
    ∏ q ∈ s.image f, g q = g b * g c := by
  have h1 : s.image f = {b, c} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact h a ha
    · rintro (rfl | rfl)
      exacts [hb, hc]
  rw [h1, Finset.prod_pair hbc]

/-- The matrix of a closed path along two oriented edges. -/
theorem loopMatrix_pair {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E)
    (L R : E × Bool → Matrix (Fin 2) (Fin 2) K) (d d' : E × Bool) :
    loopMatrix Γ L R [d, d'] =
      (if d' = Γ.left d then L d else R d) * (if d = Γ.left d' then L d' else R d') := by
  simp [loopMatrix, pathMatrix]

/-- The canonical function of the closed curve along the edges `0` and `1` of the once-punctured
torus with weight two, at the point with coordinates `x`: the monomial `x 0 * x 1` times the
trace of the square of the monodromy. It is a Laurent polynomial with positive coefficients,
its highest term is the monomial of the coordinates of the lamination and its lowest term is the
inverse of that monomial. -/
theorem weightTwo_value {K : Type*} [Field K] (x : Fin 3 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    weightTwo.value x = x 0 * x 1 + 2 * x 1 + x 1 / x 0 + 2 / x 0 + 1 / (x 0 * x 1) := by
  have hs : weightTwo.strands.Nonempty := Finset.card_pos.1 (by rw [weightTwo_route.1]; decide)
  have hR : ∀ s ∈ weightTwo.strands,
      routeClass (weightTwo.route s) = routeClass [((0 : Fin 3), true), (1, false)] := by
    decide
  have hM : ∀ s ∈ weightTwo.strands, weightTwo.mult s = 2 := by decide
  have hL : ∀ s ∈ weightTwo.strands, weightTwo.route s = [(0, true), (1, false)] ∨
      weightTwo.route s = [(1, false), (0, true)] ∨ weightTwo.route s = [(0, false), (1, true)] ∨
      weightTwo.route s = [(1, true), (0, false)] := by
    decide
  have key : ∀ s ∈ weightTwo.strands,
      (routeClass (weightTwo.route s),
        Matrix.trace (loopMatrix torus (xLeftStep x) (xRightStep x) (weightTwo.route s) ^
          weightTwo.mult s)) =
      (routeClass [((0 : Fin 3), true), (1, false)],
        1 + 2 * (x 0)⁻¹ + (x 0)⁻¹ ^ 2 + 2 * (x 0)⁻¹ ^ 2 * (x 1)⁻¹ +
          (x 0)⁻¹ ^ 2 * (x 1)⁻¹ ^ 2) := by
    intro s hs
    rw [hR s hs, hM s hs]
    congr 1
    rcases hL s hs with h | h | h | h <;> rw [h, loopMatrix_pair]
    · rw [if_neg (by decide), if_pos (by decide)]
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · rw [if_neg (by decide), if_pos (by decide)]
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
  have h2 := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hs key
  unfold ATropicalPoint.value
  rw [h2, Fin.prod_univ_three]
  simp only [weightTwo, coord_ofCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_one, zpow_zero, mul_one]
  field_simp

/-- The variables of the field of rational functions are not zero. -/
theorem coord_ne_zero {E : Type*} (e : E) : (coord e : FractionRing (MvPolynomial E ℤ)) ≠ 0 := by
  unfold coord
  rw [Ne, ← map_zero (algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)))]
  exact fun h => MvPolynomial.X_ne_zero e
    (IsFractionRing.injective (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) h)

/-- The canonical function, in the coordinates `X₀, X₁, X₂` of the chart of the theta graph, of
the closed curve of weight two along the edges `0` and `1` of the once-punctured torus. -/
theorem torus_canonicalA : canonicalA torus weightTwo =
    coord 0 * coord 1 + 2 * coord 1 + coord 1 / coord 0 + 2 / coord 0 +
      1 / (coord 0 * coord 1) :=
  weightTwo_value coord (coord_ne_zero 0) (coord_ne_zero 1)

/-- At the point with all coordinates `1` the monodromy of the curve along the edges `0` and `1`
has trace `3`, and the curve with weight two has the value `7`, the trace of the square. -/
theorem weightTwo_value_one : weightTwo.value (fun _ => (1 : ℚ)) = 7 := by
  rw [weightTwo_value _ one_ne_zero one_ne_zero]
  norm_num

/-- The lamination on the once-punctured torus with the coordinates `(2, 2, 0)`: the closed curve
along the edges `0` and `1` with weight four. -/
def weightFour : ATropicalPoint torus := .ofCoord ![2, 2, 0]

/-- A curve of weight four gives the trace of the fourth power of the monodromy, and not the
product of the functions of two curves of weight two: at the point with all coordinates `1` the
monodromy has trace `3` and determinant `1`, its fourth power has trace `47`, while the square
of the trace of its square is `49`. -/
theorem weightFour_value_one : weightFour.value (fun _ => (1 : ℚ)) = 47 ∧
    weightFour.value (fun _ => (1 : ℚ)) ≠ weightTwo.value (fun _ => (1 : ℚ)) ^ 2 := by
  have hs : weightFour.strands.Nonempty := Finset.card_pos.1 (by decide)
  have hR : ∀ s ∈ weightFour.strands,
      routeClass (weightFour.route s) = routeClass [((0 : Fin 3), true), (1, false)] := by
    decide
  have hM : ∀ s ∈ weightFour.strands, weightFour.mult s = 4 := by decide
  have hL : ∀ s ∈ weightFour.strands, weightFour.route s = [(0, true), (1, false)] ∨
      weightFour.route s = [(1, false), (0, true)] ∨
      weightFour.route s = [(0, false), (1, true)] ∨
      weightFour.route s = [(1, true), (0, false)] := by
    decide
  have key : ∀ s ∈ weightFour.strands,
      (routeClass (weightFour.route s),
        Matrix.trace (loopMatrix torus (xLeftStep fun _ => (1 : ℚ)) (xRightStep fun _ => (1 : ℚ))
          (weightFour.route s) ^ weightFour.mult s)) =
      (routeClass [((0 : Fin 3), true), (1, false)], 47) := by
    intro s hs
    rw [hR s hs, hM s hs]
    congr 1
    rcases hL s hs with h | h | h | h <;> rw [h, loopMatrix_pair]
    · rw [if_neg (by decide), if_pos (by decide)]
      norm_num [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
    · rw [if_pos (by decide), if_neg (by decide)]
      norm_num [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
    · rw [if_neg (by decide), if_pos (by decide)]
      norm_num [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
    · rw [if_pos (by decide), if_neg (by decide)]
      norm_num [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
  have h2 := fun inst => @prod_image_of_forall_eq _ _ ℚ inst _ _ _ (fun p => p.2) _ hs key
  have h47 : weightFour.value (fun _ => (1 : ℚ)) = 47 := by
    unfold ATropicalPoint.value
    rw [h2]
    simp
  refine ⟨h47, ?_⟩
  rw [h47, weightTwo_value_one]
  norm_num

/-- The canonical function of the closed curve along the edges `0` and `1` of the once-punctured
torus with weight four, at the point with coordinates `x` of any field: the square of the
function of the curve with weight two, minus two. The monodromy `M` has determinant
`(x 0 * x 1)⁻¹`, so that `tr (M ^ 4) = (tr (M ^ 2)) ^ 2 - 2 * (x 0 * x 1)⁻¹ ^ 2`. -/
theorem weightFour_value {K : Type*} [Field K] (x : Fin 3 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    weightFour.value x = weightTwo.value x ^ 2 - 2 := by
  have hs : weightFour.strands.Nonempty := Finset.card_pos.1 (by decide)
  have hR : ∀ s ∈ weightFour.strands,
      routeClass (weightFour.route s) = routeClass [((0 : Fin 3), true), (1, false)] := by
    decide
  have hM : ∀ s ∈ weightFour.strands, weightFour.mult s = 4 := by decide
  have hL : ∀ s ∈ weightFour.strands, weightFour.route s = [(0, true), (1, false)] ∨
      weightFour.route s = [(1, false), (0, true)] ∨
      weightFour.route s = [(0, false), (1, true)] ∨
      weightFour.route s = [(1, true), (0, false)] := by
    decide
  have key : ∀ s ∈ weightFour.strands,
      (routeClass (weightFour.route s),
        Matrix.trace (loopMatrix torus (xLeftStep x) (xRightStep x)
          (weightFour.route s) ^ weightFour.mult s)) =
      (routeClass [((0 : Fin 3), true), (1, false)],
        (1 + 2 * (x 0)⁻¹ + (x 0)⁻¹ ^ 2 + 2 * (x 0)⁻¹ ^ 2 * (x 1)⁻¹ +
          (x 0)⁻¹ ^ 2 * (x 1)⁻¹ ^ 2) ^ 2 - 2 * ((x 0)⁻¹ * (x 1)⁻¹) ^ 2) := by
    intro s hs
    rw [hR s hs, hM s hs]
    congr 1
    rcases hL s hs with h | h | h | h <;> rw [h, loopMatrix_pair]
    · rw [if_neg (by decide), if_pos (by decide)]
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
    · rw [if_neg (by decide), if_pos (by decide)]
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
  have h2 := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hs key
  rw [weightTwo_value x h0 h1]
  unfold ATropicalPoint.value
  rw [h2, Fin.prod_univ_three]
  simp only [weightFour, coord_ofCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_zero, mul_one]
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
  field_simp

/-- **A product of two canonical functions is a combination of canonical functions with
coefficients in `ℕ`**, on an example: on the once-punctured torus the square of the canonical
function of the closed curve along the edges `0` and `1` with weight two is the canonical
function of the same curve with weight four plus twice the canonical function of the empty
lamination. -/
theorem canonicalA_weightTwo_sq : canonicalA torus weightTwo ^ 2 =
    canonicalA torus weightFour + 2 * canonicalA torus (.ofCoord 0 : ATropicalPoint torus) := by
  rw [canonicalA_zero]
  unfold canonicalA
  rw [weightFour_value coord (coord_ne_zero 0) (coord_ne_zero 1)]
  ring

end Torus

section TwoTori

/-- The lamination on the disjoint union of two once-punctured tori with the coordinates
`(1, 1, 0, 2, 2, 0)`: on each torus the closed curve along its first two edges, with weight two
on the first torus and weight four on the second. -/
def twoCurves : ATropicalPoint twoThetas := .ofCoord ![1, 1, 0, 2, 2, 0]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(1, 1, 0, 2, 2, 0)` has twenty-four strands, and they
lie on two closed curves that are not isotopic, one on each torus, the first with weight two and
the second with weight four. -/
theorem twoCurves_route : twoCurves.strands.card = 24 ∧
    twoCurves.route ((0, true), 0) = [(0, true), (1, false)] ∧
    twoCurves.mult ((0, true), 0) = 2 ∧
    twoCurves.route ((3, true), 0) = [(3, true), (4, false)] ∧
    twoCurves.mult ((3, true), 0) = 4 ∧
    routeClass [((0 : Fin 6), true), (1, false)] ≠
      routeClass [((3 : Fin 6), true), (4, false)] := by
  decide

set_option maxRecDepth 100000 in
/-- **The canonical map is multiplicative on unions of curves that are not isotopic, each with
its own weight**, on an example: the canonical function of the union of the closed curve of
weight two on one once-punctured torus and the closed curve of weight four on another is the
product of the canonical functions of the two curves, each at the point with the coordinates of
its torus. -/
theorem twoCurves_value {K : Type*} [Field K] (x : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0)
    (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) :
    twoCurves.value x = weightTwo.value ![x 0, x 1, x 2] * weightFour.value ![x 3, x 4, x 5] := by
  obtain ⟨-, -, -, -, -, hne0⟩ := twoCurves_route
  have hL : ∀ s ∈ twoCurves.strands,
      (routeClass (twoCurves.route s) = routeClass [((0 : Fin 6), true), (1, false)] ∧
        twoCurves.mult s = 2 ∧
        (twoCurves.route s = [(0, true), (1, false)] ∨
        twoCurves.route s = [(1, false), (0, true)] ∨
        twoCurves.route s = [(0, false), (1, true)] ∨
        twoCurves.route s = [(1, true), (0, false)])) ∨
      (routeClass (twoCurves.route s) = routeClass [((3 : Fin 6), true), (4, false)] ∧
        twoCurves.mult s = 4 ∧
        (twoCurves.route s = [(3, true), (4, false)] ∨
        twoCurves.route s = [(4, false), (3, true)] ∨
        twoCurves.route s = [(3, false), (4, true)] ∨
        twoCurves.route s = [(4, true), (3, false)])) := by
    decide
  have key : ∀ s ∈ twoCurves.strands,
      (routeClass (twoCurves.route s),
        Matrix.trace (loopMatrix twoThetas (xLeftStep x) (xRightStep x) (twoCurves.route s) ^
          twoCurves.mult s)) =
      (routeClass [((0 : Fin 6), true), (1, false)],
        1 + 2 * (x 0)⁻¹ + (x 0)⁻¹ ^ 2 + 2 * (x 0)⁻¹ ^ 2 * (x 1)⁻¹ +
          (x 0)⁻¹ ^ 2 * (x 1)⁻¹ ^ 2) ∨
      (routeClass (twoCurves.route s),
        Matrix.trace (loopMatrix twoThetas (xLeftStep x) (xRightStep x) (twoCurves.route s) ^
          twoCurves.mult s)) =
      (routeClass [((3 : Fin 6), true), (4, false)],
        (1 + 2 * (x 3)⁻¹ + (x 3)⁻¹ ^ 2 + 2 * (x 3)⁻¹ ^ 2 * (x 4)⁻¹ +
          (x 3)⁻¹ ^ 2 * (x 4)⁻¹ ^ 2) ^ 2 - 2 * ((x 3)⁻¹ * (x 4)⁻¹) ^ 2) := by
    intro s hs
    rcases hL s hs with ⟨hR, hM, h | h | h | h⟩ | ⟨hR, hM, h | h | h | h⟩
    · left
      rw [hM, hR, h, loopMatrix_pair, if_neg (by decide), if_pos (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · left
      rw [hM, hR, h, loopMatrix_pair, if_pos (by decide), if_neg (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · left
      rw [hM, hR, h, loopMatrix_pair, if_neg (by decide), if_pos (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · left
      rw [hM, hR, h, loopMatrix_pair, if_pos (by decide), if_neg (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
      ring
    · right
      rw [hM, hR, h, loopMatrix_pair, if_neg (by decide), if_pos (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
    · right
      rw [hM, hR, h, loopMatrix_pair, if_pos (by decide), if_neg (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
    · right
      rw [hM, hR, h, loopMatrix_pair, if_neg (by decide), if_pos (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
    · right
      rw [hM, hR, h, loopMatrix_pair, if_pos (by decide), if_neg (by decide)]
      congr 1
      simp [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two]
      ring
  have hne : (routeClass [((0 : Fin 6), true), (1, false)],
        1 + 2 * (x 0)⁻¹ + (x 0)⁻¹ ^ 2 + 2 * (x 0)⁻¹ ^ 2 * (x 1)⁻¹ +
          (x 0)⁻¹ ^ 2 * (x 1)⁻¹ ^ 2) ≠
      (routeClass [((3 : Fin 6), true), (4, false)],
        (1 + 2 * (x 3)⁻¹ + (x 3)⁻¹ ^ 2 + 2 * (x 3)⁻¹ ^ 2 * (x 4)⁻¹ +
          (x 3)⁻¹ ^ 2 * (x 4)⁻¹ ^ 2) ^ 2 - 2 * ((x 3)⁻¹ * (x 4)⁻¹) ^ 2) :=
    fun h => hne0 (Prod.ext_iff.1 h).1
  have hb : ∃ s ∈ twoCurves.strands,
      (routeClass (twoCurves.route s),
        Matrix.trace (loopMatrix twoThetas (xLeftStep x) (xRightStep x) (twoCurves.route s) ^
          twoCurves.mult s)) =
      (routeClass [((0 : Fin 6), true), (1, false)],
        1 + 2 * (x 0)⁻¹ + (x 0)⁻¹ ^ 2 + 2 * (x 0)⁻¹ ^ 2 * (x 1)⁻¹ +
          (x 0)⁻¹ ^ 2 * (x 1)⁻¹ ^ 2) := by
    have hs : ((((0 : Fin 6), true), 0) : (Fin 6 × Bool) × ℕ) ∈ twoCurves.strands := by decide
    refine ⟨_, hs, ?_⟩
    have hA : routeClass (twoCurves.route ((0, true), 0)) ≠
        routeClass [((3 : Fin 6), true), (4, false)] := by
      decide
    rcases key _ hs with h | h
    · exact h
    · exact absurd (Prod.ext_iff.1 h).1 hA
  have hc : ∃ s ∈ twoCurves.strands,
      (routeClass (twoCurves.route s),
        Matrix.trace (loopMatrix twoThetas (xLeftStep x) (xRightStep x) (twoCurves.route s) ^
          twoCurves.mult s)) =
      (routeClass [((3 : Fin 6), true), (4, false)],
        (1 + 2 * (x 3)⁻¹ + (x 3)⁻¹ ^ 2 + 2 * (x 3)⁻¹ ^ 2 * (x 4)⁻¹ +
          (x 3)⁻¹ ^ 2 * (x 4)⁻¹ ^ 2) ^ 2 - 2 * ((x 3)⁻¹ * (x 4)⁻¹) ^ 2) := by
    have hs : ((((3 : Fin 6), true), 0) : (Fin 6 × Bool) × ℕ) ∈ twoCurves.strands := by decide
    refine ⟨_, hs, ?_⟩
    have hB : routeClass (twoCurves.route ((3, true), 0)) ≠
        routeClass [((0 : Fin 6), true), (1, false)] := by
      decide
    rcases key _ hs with h | h
    · exact absurd (Prod.ext_iff.1 h).1 hB
    · exact h
  have h2 := fun inst => @prod_image_of_forall_eq_or _ _ K inst _ _ _
    (fun p => p.2) _ _ hne hb hc key
  rw [weightFour_value _ (by simpa using h3) (by simpa using h4),
    weightTwo_value _ (by simpa using h0) (by simpa using h1),
    weightTwo_value _ (by simpa using h3) (by simpa using h4)]
  unfold ATropicalPoint.value
  rw [h2]
  simp only [Fin.prod_univ_six, twoCurves, coord_ofCoord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_one,
    zpow_zero, mul_one, Matrix.cons_val_three, Matrix.cons_val_four]
  rw [show (![1, 1, 0, 2, 2, 0] : Fin 6 → ℤ) 5 = 0 from rfl, zpow_zero, mul_one,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
  field_simp

/-- The canonical function, in the coordinates of the chart of two disjoint theta graphs, of the
union of the closed curve of weight two on the first torus and the closed curve of weight four
on the second: the product of the Laurent polynomial that `torus_canonicalA` gives for the first
curve and of the square minus two of the same polynomial in the coordinates of the second
torus. -/
theorem canonicalA_twoCurves : canonicalA twoThetas twoCurves =
    (coord 0 * coord 1 + 2 * coord 1 + coord 1 / coord 0 + 2 / coord 0 +
      1 / (coord 0 * coord 1)) *
    ((coord 3 * coord 4 + 2 * coord 4 + coord 4 / coord 3 + 2 / coord 3 +
      1 / (coord 3 * coord 4)) ^ 2 - 2) := by
  unfold canonicalA
  rw [twoCurves_value coord (coord_ne_zero 0) (coord_ne_zero 1) (coord_ne_zero 3)
    (coord_ne_zero 4), weightFour_value _ (by simpa using coord_ne_zero (3 : Fin 6))
    (by simpa using coord_ne_zero (4 : Fin 6)), weightTwo_value _
    (by simpa using coord_ne_zero (0 : Fin 6)) (by simpa using coord_ne_zero (1 : Fin 6)),
    weightTwo_value _ (by simpa using coord_ne_zero (3 : Fin 6))
    (by simpa using coord_ne_zero (4 : Fin 6))]
  simp

end TwoTori

section Peripheral

variable {E : Type*} {Γ : TrivalentRibbonGraph E} [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The lamination `l` together with the loops around all the holes, each with the weight `t`:
every coordinate grows by `t`, because an edge has a hole on each of its two sides. -/
def addLoops (t : ℤ) : ATropicalPoint Γ := .ofCoord fun e => l.coord e + t

/-- In the lamination `addLoops l t` the weight through every corner is the weight in `l` plus
`t`. -/
theorem addLoops_corner (t : ℤ) (d : E × Bool) : (addLoops l t).corner d = l.corner d + t := by
  unfold ATropicalPoint.corner addLoops
  simp only [coord_ofCoord]
  ring

/-- In the lamination `addLoops l t` the weight of the loop around every hole is the weight in
`l` plus `t`. -/
theorem addLoops_loopWeight (t : ℤ) (d : E × Bool) :
    (addLoops l t).loopWeight d = l.loopWeight d + t := by
  have hne : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).Nonempty := ⟨d, by simp⟩
  apply le_antisymm
  · obtain ⟨d', hd', h⟩ := Finset.exists_mem_eq_inf' hne l.corner
    have h1 : (addLoops l t).loopWeight d ≤ (addLoops l t).corner d' := Finset.inf'_le _ hd'
    have h2 : l.loopWeight d = l.corner d' := h
    rw [addLoops_corner] at h1
    rw [h2]
    exact h1
  · unfold ATropicalPoint.loopWeight
    apply Finset.le_inf'
    intro d' hd'
    rw [addLoops_corner]
    exact add_le_add_left (Finset.inf'_le l.corner hd') t

/-- The lamination `addLoops l t` has as many strands turning left at each corner as `l`. -/
theorem addLoops_bundle (t : ℤ) : (addLoops l t).bundle = l.bundle := by
  funext d
  unfold ATropicalPoint.bundle
  rw [addLoops_corner, addLoops_loopWeight, add_sub_add_right_eq_sub]

/-- The lamination `addLoops l t` has as many strands along each edge as `l`. -/
theorem addLoops_width (t : ℤ) : (addLoops l t).width = l.width := by
  funext d
  unfold ATropicalPoint.width
  rw [addLoops_bundle]

/-- The lamination `addLoops l t` has the same curves not surrounding a hole as `l`. -/
theorem addLoops_strands (t : ℤ) : (addLoops l t).strands = l.strands := by
  unfold ATropicalPoint.strands
  rw [addLoops_width]

/-- The strands of `addLoops l t` follow one another as those of `l`. -/
theorem addLoops_next (t : ℤ) : (addLoops l t).next = l.next := by
  funext s
  unfold ATropicalPoint.next
  rw [addLoops_bundle, addLoops_width]

/-- The strands of `addLoops l t` have the same closed paths as those of `l`. -/
theorem addLoops_route (t : ℤ) : (addLoops l t).route = l.route := by
  funext s
  unfold ATropicalPoint.route
  rw [addLoops_next, addLoops_strands]

/-- The curves of `addLoops l t` that do not surround a hole have the same weights as in `l`. -/
theorem addLoops_mult (t : ℤ) : (addLoops l t).mult = l.mult := by
  funext s
  unfold ATropicalPoint.mult
  rw [addLoops_route, addLoops_strands]

/-- **Loops around the holes contribute the powers of their eigenvalues, multiplicatively.**
The canonical function of `l` together with the loops of weight `t` around all the holes is the
canonical function of `l` times the `t`-th power of the product of all the coordinates, which is
the product of the eigenvalues of the monodromies around the holes. -/
theorem addLoops_value {K : Type*} [Field K] (t : ℤ) (x : E → K) (hx : ∀ e, x e ≠ 0) :
    (addLoops l t).value x = (∏ e, x e) ^ t * l.value x := by
  unfold ATropicalPoint.value
  rw [addLoops_route, addLoops_mult, addLoops_strands]
  have h : ∏ e, x e ^ (addLoops l t).coord e = (∏ e, x e ^ l.coord e) * (∏ e, x e) ^ t := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => zpow_add₀ (hx e) _ _
  rw [h]
  ring

/-- The canonical function of a lamination together with the loops of weight `t` around all the
holes, in the coordinates of the chart of `Γ`. -/
theorem canonicalA_addLoops (t : ℤ) :
    canonicalA Γ (addLoops l t) = (∏ e, coord e) ^ t * canonicalA Γ l :=
  addLoops_value l t coord coord_ne_zero

/-- The loop of weight `t` around the hole of the once-punctured torus has the value `1` at the
points that come from the `A`-space, where the monodromy around the hole is unipotent: at the
point with the coordinates `(a 1 / a 2) ^ 2`, `(a 2 / a 0) ^ 2`, `(a 0 / a 1) ^ 2` the product of
the coordinates, the eigenvalue of the loop, is `1`. -/
theorem torus_loop_value_p {K : Type*} [Field K] (t : ℤ) (a : Fin 3 → K) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    (.ofCoord fun _ => t : ATropicalPoint torus).value
      ![(a 1 / a 2) ^ 2, (a 2 / a 0) ^ 2, (a 0 / a 1) ^ 2] = 1 := by
  have hz : (.ofCoord fun _ => t : ATropicalPoint torus) =
      addLoops (.ofCoord 0 : ATropicalPoint torus) t := by
    unfold addLoops
    simp
  have hx : ∀ e, (![(a 1 / a 2) ^ 2, (a 2 / a 0) ^ 2, (a 0 / a 1) ^ 2] : Fin 3 → K) e ≠ 0 := by
    intro e
    fin_cases e <;> simp [h0, h1, h2]
  have hs : (.ofCoord 0 : ATropicalPoint torus).strands = ∅ := by decide
  have hv : (.ofCoord 0 : ATropicalPoint torus).value
      ![(a 1 / a 2) ^ 2, (a 2 / a 0) ^ 2, (a 0 / a 1) ^ 2] = 1 := by
    unfold ATropicalPoint.value
    rw [hs]
    simp
  rw [hz, addLoops_value _ _ _ hx, hv, mul_one, Fin.prod_univ_three]
  have h : (a 1 / a 2) ^ 2 * (a 2 / a 0) ^ 2 * (a 0 / a 1) ^ 2 = 1 := by
    field_simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [h, one_zpow]

end Peripheral

section Loops

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The lamination with the same coordinate `t` on all the edges, the loops of weight `t` around
all the holes, has no other curve. -/
theorem strands_const (t : ℤ) : (.ofCoord fun _ => t : ATropicalPoint Γ).strands = ∅ := by
  refine strands_eq_empty_of_bundle _ fun d => ?_
  have hc : ∀ d, (.ofCoord fun _ => t : ATropicalPoint Γ).corner d = t := fun d => by
    simp [ATropicalPoint.corner, ATropicalPoint.ofCoord]
  have h1 := bundle_eq (.ofCoord fun _ => t : ATropicalPoint Γ) d
  have h2 := loopWeight_le_corner (.ofCoord fun _ => t : ATropicalPoint Γ) d
  obtain ⟨d', hd', h0⟩ := exists_bundle_eq_zero (.ofCoord fun _ => t : ATropicalPoint Γ) d
  have h3 := bundle_eq (.ofCoord fun _ => t : ATropicalPoint Γ) d'
  rw [h0, loopWeight_eq_of_hole_eq _ hd', hc] at h3
  rw [hc] at h1 h2
  omega

/-- The canonical function of the loops of weight `t` around all the holes is the `t`-th power
of the product of all the coordinates. -/
theorem canonicalA_const (t : ℤ) :
    canonicalA Γ (.ofCoord fun _ => t : ATropicalPoint Γ) = (∏ e, coord e) ^ t := by
  rw [canonicalA_of_strands_eq_empty _ (strands_const Γ t), ← Finset.prod_zpow]
  rfl

/-- **A case of Conjecture 12.2 of the source on every surface.** For every ribbon graph the
canonical function of the loops of weight `t` around all the holes is an extremal element of
the `X`-space, for its whole atlas: it is the same Laurent monomial in every chart. -/
theorem canonicalA_const_mem_extremal (t : ℤ) :
    canonicalA Γ (.ofCoord fun _ => t : ATropicalPoint Γ) ∈ extremal (xAtlas Γ) := by
  rw [canonicalA_const]
  have hmem : (∏ e, coord e : FractionRing (MvPolynomial E ℤ)) ^ t ∈
      goodPositive (xAtlas Γ) := by
    rw [goodPositive_eq (PositiveSpaceSanity.isPositiveAtlas_xAtlas Γ), Subsemiring.mem_iInf]
    intro w
    rw [← AtlasSanity.prod_xAtlas Γ w, ← Finset.prod_zpow]
    exact prod_mem fun e _ => zpow_mem_closure _ e t
  refine PositiveSpaceSanity.mem_extremal_of_value (xAtlas Γ)
    (PositiveSpaceSanity.isPositiveAtlas_xAtlas Γ) [] (AtlasSanity.xAtlas_nil Γ) hmem ?_
  have h1 : HasPositiveValue (fun _ : E => (1 : ℚ)) ((∏ e, coord e) ^ t)
      ((∏ _e : E, (1 : ℚ)) ^ t) :=
    (HasPositiveValue.prod fun e _ => hasPositiveValue_X e one_pos).zpow t
  simpa using h1

end Loops

section Classes

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E)
  (L R : E × Bool → Matrix (Fin 2) (Fin 2) K)

/-- The matrix of a path is the product of the matrices of its two parts. -/
theorem pathMatrix_append (r₁ : List (E × Bool)) (d : E × Bool) (r₂ : List (E × Bool)) :
    pathMatrix Γ L R (r₁ ++ d :: r₂) =
      pathMatrix Γ L R (r₁ ++ [d]) * pathMatrix Γ L R (d :: r₂) := by
  induction r₁ with
  | nil => simp [pathMatrix]
  | cons a r₁ ih =>
    cases r₁ with
    | nil => simp [pathMatrix]
    | cons b r₁ =>
      simp only [List.cons_append, pathMatrix] at ih ⊢
      rw [ih, mul_assoc]

/-- The traces of the powers of a product of two matrices do not depend on the order of the
factors. -/
theorem trace_mul_pow_comm (A B : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    Matrix.trace ((A * B) ^ n) = Matrix.trace ((B * A) ^ n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

/-- The traces of the powers of the matrix of a closed path do not change when the path is read
from its second oriented edge. -/
theorem trace_loopMatrix_rotate_one (r : List (E × Bool)) (n : ℕ) :
    Matrix.trace (loopMatrix Γ L R (r.rotate 1) ^ n) = Matrix.trace (loopMatrix Γ L R r ^ n) := by
  match r with
  | [] => rfl
  | [d] => simp
  | d :: d' :: r =>
    have h1 : loopMatrix Γ L R (d :: d' :: r) =
        (if d' = Γ.left d then L d else R d) * pathMatrix Γ L R (d' :: r ++ [d]) := by
      simp [loopMatrix, pathMatrix]
    have h2 : loopMatrix Γ L R ((d :: d' :: r).rotate 1) =
        pathMatrix Γ L R (d' :: r ++ [d]) * (if d' = Γ.left d then L d else R d) := by
      have h3 : (d :: d' :: r).rotate 1 = d' :: r ++ [d] := by simp [List.rotate_cons_succ]
      have h4 : (d' :: r ++ [d]) ++ (d' :: r ++ [d]).take 1 = (d' :: r) ++ d :: [d'] := by simp
      rw [h3, loopMatrix, h4, pathMatrix_append]
      simp [pathMatrix]
    rw [h1, h2, trace_mul_pow_comm]

/-- The traces of the powers of the matrix of a closed path do not depend on the oriented edge
from which the path is read. -/
theorem trace_loopMatrix_of_isRotated {r r' : List (E × Bool)} (h : r ~r r') (n : ℕ) :
    Matrix.trace (loopMatrix Γ L R r' ^ n) = Matrix.trace (loopMatrix Γ L R r ^ n) := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate, trace_loopMatrix_rotate_one, ih]

end Classes

section Reversal

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E) (x : E → K)

/-- The oriented edge `d'` is reached from the oriented edge `d` by a left or a right turn: the
steps of a path on the graph without backtracking. -/
def IsTurn (Γ : TrivalentRibbonGraph E) (d d' : E × Bool) : Prop :=
  d' = Γ.left d ∨ d' = Γ.right d

omit [DecidableEq E] in
/-- The left turn and the right turn lead to different oriented edges. -/
theorem left_ne_right (d : E × Bool) : Γ.left d ≠ Γ.right d := by
  intro h
  have h1 : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
  rw [h, right_apply] at h1
  exact rot_rot_ne Γ (otherEnd d) h1

omit [DecidableEq E] in
/-- A left turn run backwards is not a left turn. -/
theorem otherEnd_ne_left_otherEnd_left (a : E × Bool) :
    otherEnd a ≠ Γ.left (otherEnd (Γ.left a)) := by
  intro h
  have h1 : Γ.rot (Γ.left (otherEnd (Γ.left a))) = otherEnd (otherEnd (Γ.left a)) :=
    rot_left Γ _
  rw [← h, otherEnd_otherEnd] at h1
  have h2 : Γ.rot (Γ.left a) = otherEnd a := rot_left Γ a
  rw [← h1] at h2
  exact rot_rot_ne Γ (otherEnd a) h2

/-- The diagonal factor of the monodromy along an oriented edge. -/
def diagStep (x : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, (x d.1)⁻¹]

/-- A step of a path and the same step run backwards: their matrices are the diagonal factors of
their first edges times a unipotent matrix and its transpose. -/
theorem step_rev {a b : E × Bool} (h : b = Γ.left a ∨ b = Γ.right a) :
    ∃ T : Matrix (Fin 2) (Fin 2) K,
      (if b = Γ.left a then xLeftStep x a else xRightStep x a) = diagStep x a * T ∧
      (if otherEnd a = Γ.left (otherEnd b) then xLeftStep x (otherEnd b)
        else xRightStep x (otherEnd b)) = diagStep x b * T.transpose := by
  have hb : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  have hU : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K).transpose = !![1, 0; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hV : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K).transpose = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rcases h with rfl | rfl
  · refine ⟨!![1, 1; 0, 1], ?_, ?_⟩
    · rw [if_pos rfl]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xLeftStep, diagStep]
    · rw [if_neg (otherEnd_ne_left_otherEnd_left Γ a), hU]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xRightStep, diagStep, hb]
  · refine ⟨!![1, 0; 1, 1], ?_, ?_⟩
    · rw [if_neg (left_ne_right Γ a).symm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xRightStep, diagStep]
    · rw [if_pos (left_otherEnd_right a).symm, hV]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xLeftStep, diagStep, hb]

/-- The matrix of a path run backwards, in terms of the transpose of the matrix of the path. -/
theorem pathMatrix_reverse (a : E × Bool) (p : List (E × Bool))
    (hp : List.IsChain (IsTurn Γ) (a :: p)) :
    pathMatrix Γ (xLeftStep x) (xRightStep x) ((a :: p).reverse.map otherEnd) * diagStep x a =
      diagStep x ((a :: p).getLast (List.cons_ne_nil a p)) *
        (pathMatrix Γ (xLeftStep x) (xRightStep x) (a :: p)).transpose := by
  induction p generalizing a with
  | nil => simp [pathMatrix]
  | cons b p ih =>
    obtain ⟨hab, hp'⟩ := List.isChain_cons_cons.1 hp
    obtain ⟨T, h1, h2⟩ := step_rev Γ x hab
    have h3 : (a :: b :: p).reverse.map otherEnd =
        (p.reverse.map otherEnd) ++ otherEnd b :: [otherEnd a] := by simp
    have h4 : (b :: p).reverse.map otherEnd = p.reverse.map otherEnd ++ [otherEnd b] := by simp
    have h5 : pathMatrix Γ (xLeftStep x) (xRightStep x) [otherEnd b, otherEnd a] =
        diagStep x b * T.transpose := by
      simp [pathMatrix, h2]
    have h6 : pathMatrix Γ (xLeftStep x) (xRightStep x) (a :: b :: p) =
        diagStep x a * T * pathMatrix Γ (xLeftStep x) (xRightStep x) (b :: p) := by
      simp [pathMatrix, h1]
    have hD : (diagStep x a).transpose = diagStep x a := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagStep]
    rw [h3, pathMatrix_append, ← h4, h5, h6, List.getLast_cons (List.cons_ne_nil b p),
      Matrix.transpose_mul, Matrix.transpose_mul, hD, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ih b hp']

/-- **The monodromy along a closed curve has the same traces of powers in both directions.**
For coordinates that are not zero, the traces of the powers of the matrix of a closed path on
the graph do not change when the path is run backwards. -/
theorem trace_loopMatrix_reverse (hx : ∀ e, x e ≠ 0) (r : List (E × Bool))
    (hr : List.IsChain (IsTurn Γ) (r ++ r.take 1)) (n : ℕ) :
    Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (r.reverse.map otherEnd) ^ n) =
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) r ^ n) := by
  cases r with
  | nil => rfl
  | cons d r =>
    have h1 : (d :: r).reverse.map otherEnd = (otherEnd d :: r.reverse.map otherEnd).rotate 1 := by
      simp [List.rotate_cons_succ]
    have h2 : loopMatrix Γ (xLeftStep x) (xRightStep x) (otherEnd d :: r.reverse.map otherEnd) =
        pathMatrix Γ (xLeftStep x) (xRightStep x) ((d :: (r ++ [d])).reverse.map otherEnd) := by
      unfold loopMatrix
      congr 1
      simp
    have h3 := pathMatrix_reverse Γ x d (r ++ [d]) (by simpa using hr)
    have hlast : (d :: (r ++ [d])).getLast (List.cons_ne_nil _ _) = d := by simp
    rw [hlast] at h3
    have h4 : loopMatrix Γ (xLeftStep x) (xRightStep x) (d :: r) =
        pathMatrix Γ (xLeftStep x) (xRightStep x) (d :: (r ++ [d])) := by
      unfold loopMatrix
      simp
    let u : (Matrix (Fin 2) (Fin 2) K)ˣ :=
      ⟨diagStep x d, !![1, 0; 0, x d.1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [diagStep, hx d.1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [diagStep, hx d.1]⟩
    have h5 : pathMatrix Γ (xLeftStep x) (xRightStep x) ((d :: (r ++ [d])).reverse.map otherEnd) =
        (u : Matrix (Fin 2) (Fin 2) K) *
          (pathMatrix Γ (xLeftStep x) (xRightStep x) (d :: (r ++ [d]))).transpose *
            ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
      have h6 : (u : Matrix (Fin 2) (Fin 2) K) = diagStep x d := rfl
      rw [h6, ← h3, mul_assoc, ← h6, Units.mul_inv, mul_one]
    rw [h1, trace_loopMatrix_rotate_one, h2, h4, h5, Units.conj_pow, Matrix.trace_units_conj,
      ← Matrix.transpose_pow, Matrix.trace_transpose]

end Reversal

section StrandClasses

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The closed path found by the search, when the point returns for the first time after
`P + 1` steps: the oriented edges of the `P + 1` points met. -/
theorem closedRoute_eq_map {S : Type*} [DecidableEq S] (next : S → S) (dart : S → E × Bool)
    (s₀ : S) : ∀ (n : ℕ) (s : S) (P : ℕ), P < n → next^[P + 1] s = s₀ →
      (∀ k < P, next^[k + 1] s ≠ s₀) →
      closedRoute next dart s₀ n s = some ((List.range (P + 1)).map fun i => dart (next^[i] s))
  | 0, _, _, hP, _, _ => absurd hP (Nat.not_lt_zero _)
  | n + 1, s, P, hP, h, hmin => by
    rw [closedRoute]
    split_ifs with h1
    · cases P with
      | zero => rfl
      | succ P => exact absurd h1 (hmin 0 (Nat.succ_pos P))
    · cases P with
      | zero => exact absurd h h1
      | succ P =>
        rw [closedRoute_eq_map next dart s₀ n (next s) P (by omega) h
          (fun k hk => hmin (k + 1) (by omega)), List.range_succ_eq_map (n := P + 1)]
        simp [List.map_map, Function.comp_def]

variable [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The strands that follow a strand are strands. -/
theorem iterate_mem_strands (k : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next^[k] s ∈ l.strands := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => exact ih (next_mem_strands l hs)

/-- Every strand has a first return to itself. -/
theorem exists_period {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ∃ P, P < l.strands.card ∧ l.next^[P + 1] s = s ∧ ∀ k < P, l.next^[k + 1] s ≠ s := by
  classical
  have h := exists_iterate_eq_of_injOn (fun t ht => next_mem_strands l ht) (next_injOn l) hs
  have h' : ∃ n, l.next^[n + 1] s = s := ⟨h.choose, h.choose_spec.2⟩
  exact ⟨Nat.find h', lt_of_le_of_lt (Nat.find_min' h' h.choose_spec.2) h.choose_spec.1,
    Nat.find_spec h', fun k hk => Nat.find_min h' hk⟩

/-- The closed path of a strand: the oriented edges of the strands met up to its first
return. -/
theorem route_eq_map {s : (E × Bool) × ℕ} {P : ℕ} (hP : P < l.strands.card)
    (h : l.next^[P + 1] s = s) (hmin : ∀ k < P, l.next^[k + 1] s ≠ s) :
    l.route s = (List.range (P + 1)).map fun i => (l.next^[i] s).1 := by
  unfold ATropicalPoint.route
  rw [closedRoute_eq_map l.next Prod.fst s _ s P hP h hmin]
  rfl

/-- The strand after a strand returns to itself for the first time after as many steps. -/
theorem period_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {P : ℕ}
    (h : l.next^[P + 1] s = s) (hmin : ∀ k < P, l.next^[k + 1] s ≠ s) :
    l.next^[P + 1] (l.next s) = l.next s ∧ ∀ k < P, l.next^[k + 1] (l.next s) ≠ l.next s := by
  refine ⟨?_, fun k hk heq => hmin k hk ?_⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h]
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at heq
    exact next_injOn l (Finset.mem_coe.2 (iterate_mem_strands l (k + 1) hs))
      (Finset.mem_coe.2 hs) heq

/-- The closed path of the strand after a strand is the same closed path, read from its second
oriented edge. -/
theorem route_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.route (l.next s) = (l.route s).rotate 1 := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l hs
  obtain ⟨h', hmin'⟩ := period_next l hs h hmin
  rw [route_eq_map l hP h hmin, route_eq_map l hP h' hmin']
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← Function.iterate_succ_apply]
    rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · have h4 : i = P := by omega
      rw [h4, Nat.mod_self, h]
      rfl

/-- The closed path of the `k`-th strand after a strand is the same closed path, read from its
`k`-th oriented edge. -/
theorem route_iterate (k : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.route (l.next^[k] s) = (l.route s).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', route_next l (iterate_mem_strands l k hs), ih,
      List.rotate_rotate]

/-- At least as many strands follow the closed path of the strand after `s` as follow the closed
path of `s`. -/
theorem mult_le_mult_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.mult s ≤ l.mult (l.next s) := by
  unfold ATropicalPoint.mult
  apply Finset.card_le_card_of_injOn l.next
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    exact ⟨next_mem_strands l hu.1, by rw [route_next l hu.1, route_next l hs, hu.2]⟩
  · exact (next_injOn l).mono fun u hu => Finset.mem_coe.2 (Finset.mem_filter.1 hu).1

/-- The weight of a curve can be read from any of its strands in the same direction. -/
theorem mult_iterate (k : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.mult (l.next^[k] s) = l.mult s := by
  have hle : ∀ (k : ℕ) {s : (E × Bool) × ℕ}, s ∈ l.strands → l.mult s ≤ l.mult (l.next^[k] s) := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hs => (mult_le_mult_next l hs).trans (ih (next_mem_strands l hs))
  obtain ⟨P, -, h, -⟩ := exists_period l hs
  have h1 : l.next^[P + 1] s = l.next^[P + 1 + k * P] (l.next^[k] s) := by
    rw [← Function.iterate_add_apply]
    have h2 : P + 1 + k * P + k = (P + 1) * (k + 1) := by ring
    rw [h2, Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from h),
      h]
  have h3 := hle (P + 1 + k * P) (iterate_mem_strands l k hs)
  rw [← h1, h] at h3
  exact le_antisymm h3 (hle k hs)

/-- Strands whose closed paths differ only in the oriented edge from which they are read lie on
curves of the same weight. -/
theorem mult_eq_of_isRotated {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands)
    (h : l.route s ~r l.route t) : l.mult s = l.mult t := by
  obtain ⟨k, hk⟩ := h
  rw [← route_iterate l k hs] at hk
  rw [← mult_iterate l k hs]
  unfold ATropicalPoint.mult
  rw [hk]

/-- The same strand run in the opposite direction. -/
def srev (s : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  (otherEnd s.1, l.width s.1 - 1 - s.2)

/-- A strand run in the opposite direction is a strand. -/
theorem srev_mem_strands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : srev l s ∈ l.strands := by
  rw [mem_strands] at hs ⊢
  show l.width s.1 - 1 - s.2 < l.width (otherEnd s.1)
  rw [width_otherEnd]
  omega

/-- A strand run in the opposite direction twice is the strand itself. -/
theorem srev_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : srev l (srev l s) = s := by
  rw [mem_strands] at hs
  refine Prod.ext (otherEnd_otherEnd s.1) ?_
  show l.width (otherEnd s.1) - 1 - (l.width s.1 - 1 - s.2) = s.2
  rw [width_otherEnd]
  omega

/-- The curves can be followed backwards: the strand after a strand, run in the opposite
direction, is followed by the first strand run in the opposite direction. -/
theorem next_srev_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next (srev l (l.next s)) = srev l s := by
  obtain ⟨d, j⟩ := s
  have hj : j < l.width d := (mem_strands l _).1 hs
  have hw : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  by_cases h : j < l.bundle d
  · have h1 : l.next (d, j) = (Γ.left d, j) := if_pos h
    have h2 := width_left l d
    have h3 : ¬ (l.width (Γ.left d) - 1 - j < l.bundle (otherEnd (Γ.left d))) := by omega
    rw [h1]
    refine (if_neg h3).trans (Prod.ext (right_otherEnd_left d) ?_)
    show l.width (Γ.right (otherEnd (Γ.left d))) + (l.width (Γ.left d) - 1 - j) -
      l.width (otherEnd (Γ.left d)) = l.width d - 1 - j
    rw [right_otherEnd_left, width_otherEnd, width_otherEnd]
    omega
  · have h1 : l.next (d, j) = (Γ.right d, l.width (Γ.right d) + j - l.width d) := if_neg h
    have h2 := width_right l d
    have h3 : l.width (Γ.right d) - 1 - (l.width (Γ.right d) + j - l.width d) <
        l.bundle (otherEnd (Γ.right d)) := by omega
    rw [h1]
    refine (if_pos h3).trans (Prod.ext (left_otherEnd_right d) ?_)
    show l.width (Γ.right d) - 1 - (l.width (Γ.right d) + j - l.width d) = l.width d - 1 - j
    omega

/-- Following a curve for `n` steps, turning round and following it for `n` steps leads back to
the first strand, run in the opposite direction. -/
theorem next_iterate_srev (n : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next^[n] (srev l (l.next^[n] s)) = srev l s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (next_mem_strands l hs)]
    exact next_srev_next l hs

/-- A strand run in the opposite direction returns to itself for the first time after as many
steps as the strand. -/
theorem period_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {P : ℕ}
    (h : l.next^[P + 1] s = s) (hmin : ∀ k < P, l.next^[k + 1] s ≠ s) :
    l.next^[P + 1] (srev l s) = srev l s ∧ ∀ k < P, l.next^[k + 1] (srev l s) ≠ srev l s := by
  have key : ∀ {t : (E × Bool) × ℕ}, t ∈ l.strands → ∀ m, l.next^[m] t = t →
      l.next^[m] (srev l t) = srev l t := by
    intro t ht m hm
    have h1 := next_iterate_srev l m ht
    rwa [hm] at h1
  refine ⟨key hs _ h, fun k hk heq => hmin k hk ?_⟩
  have h1 := key (srev_mem_strands l hs) _ heq
  rwa [srev_srev l hs] at h1

/-- The closed path of a strand run in the opposite direction is the closed path of the strand
run backwards, up to the oriented edge from which it is read. -/
theorem route_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    (l.route (srev l s)).rotate 1 = (l.route s).reverse.map otherEnd := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l hs
  obtain ⟨h', hmin'⟩ := period_srev l hs h hmin
  rw [route_eq_map l hP h hmin, route_eq_map l hP h' hmin']
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_reverse, List.length_range] at h2
    have hi : l.next^[(i + 1) % (P + 1)] (srev l s) = srev l (l.next^[P - i] s) := by
      rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
      · rw [Nat.mod_eq_of_lt h3]
        have h4 := next_iterate_srev l (i + 1) (iterate_mem_strands l (P - i) hs)
        rw [← Function.iterate_add_apply] at h4
        have h5 : i + 1 + (P - i) = P + 1 := by omega
        rw [h5, h] at h4
        exact h4
      · have h4 : i = P := by omega
        rw [h4, Nat.mod_self, Nat.sub_self]
        rfl
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
      List.length_range]
    rw [hi]
    have h6 : P + 1 - 1 - i = P - i := by omega
    rw [h6]
    rfl

/-- A curve has the same weight read from its strands in either direction. -/
theorem mult_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : l.mult (srev l s) = l.mult s := by
  have hle : ∀ {u : (E × Bool) × ℕ}, u ∈ l.strands → l.mult u ≤ l.mult (srev l u) := by
    intro u hu
    unfold ATropicalPoint.mult
    apply Finset.card_le_card_of_injOn (srev l)
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      refine ⟨srev_mem_strands l hv.1, List.rotate_injective 1 ?_⟩
      show (l.route (srev l v)).rotate 1 = (l.route (srev l u)).rotate 1
      rw [route_srev l hv.1, route_srev l hu, hv.2]
    · intro v hv w hw hvw
      have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1
      have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).1
      rw [← srev_srev l hv', ← srev_srev l hw', hvw]
  have h1 := hle (srev_mem_strands l hs)
  rw [srev_srev l hs] at h1
  exact le_antisymm h1 (hle hs)

/-- The closed path of a strand is a closed path on the graph without backtracking: every
oriented edge, the first one after the last one included, is reached from the one before it by a
left or a right turn. -/
theorem isChain_route {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    List.IsChain (IsTurn Γ) (l.route s ++ (l.route s).take 1) := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l hs
  have h1 : l.route s ++ (l.route s).take 1 =
      (List.range (P + 2)).map fun i => (l.next^[i] s).1 := by
    rw [route_eq_map l hP h hmin, List.range_succ (n := P + 1), List.map_append]
    congr 1
    rw [List.range_succ_eq_map]
    simp [h]
  rw [h1, List.isChain_map, List.isChain_range_succ]
  intro m _
  rw [Function.iterate_succ_apply']
  unfold IsTurn ATropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The factor of a curve in the canonical function does not depend on the strand from which
the curve is read.** Two strands whose closed paths are the same up to the oriented edge from
which they are read and up to the direction lie on curves of the same weight, and for
coordinates that are not zero the monodromies along their closed paths have the same traces of
powers. -/
theorem mult_trace_eq_of_routeClass_eq {K : Type*} [Field K] (x : E → K) (hx : ∀ e, x e ≠ 0)
    {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands) (ht : t ∈ l.strands)
    (h : routeClass (l.route s) = routeClass (l.route t)) :
    l.mult s = l.mult t ∧ ∀ n : ℕ,
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ n) =
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route t) ^ n) := by
  unfold routeClass at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Cycle.coe_eq_coe] at h
    exact ⟨mult_eq_of_isRotated l hs h, fun n => (trace_loopMatrix_of_isRotated Γ _ _ h n).symm⟩
  · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
    have h1 : l.route (srev l t) ~r (l.route t).reverse.map otherEnd := ⟨1, route_srev l ht⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [mult_eq_of_isRotated l hs (h.trans h1.symm), mult_srev l ht]
    · exact (trace_loopMatrix_of_isRotated Γ _ _ h n).symm.trans
        (trace_loopMatrix_reverse Γ x hx _ (isChain_route l ht) n)

/-- The factors of the canonical function of a lamination, in the coordinates of the chart of
`Γ`, are attached to the curves: two strands with the same closed path, up to the oriented edge
from which it is read and up to the direction, give the same trace. -/
theorem canonicalA_trace_eq_of_routeClass_eq {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands)
    (ht : t ∈ l.strands) (h : routeClass (l.route s) = routeClass (l.route t)) :
    Matrix.trace (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (l.route s) ^ l.mult s) =
      (Matrix.trace (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (l.route t) ^ l.mult t) :
        FractionRing (MvPolynomial E ℤ)) := by
  obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l coord coord_ne_zero hs ht h
  rw [h1]
  exact h2 _

/-- The canonical function of a lamination all of whose strands lie on parallel copies of one
closed curve: the monomial of the coordinates times the trace of the power of the monodromy
along the curve, read from any strand. -/
theorem value_of_forall_routeClass_eq {K : Type*} [Field K] (x : E → K) (hx : ∀ e, x e ≠ 0)
    {s₀ : (E × Bool) × ℕ} (hs₀ : s₀ ∈ l.strands)
    (h : ∀ s ∈ l.strands, routeClass (l.route s) = routeClass (l.route s₀)) :
    l.value x = (∏ e, x e ^ l.coord e) *
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s₀) ^ l.mult s₀) := by
  have key : ∀ s ∈ l.strands,
      (routeClass (l.route s),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)) =
      (routeClass (l.route s₀),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s₀) ^ l.mult s₀)) := by
    intro s hs
    obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l x hx hs hs₀ (h s hs)
    rw [h s hs, h1, h2]
  have h2 := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ ⟨s₀, hs₀⟩ key
  unfold ATropicalPoint.value
  rw [h2]

/-- The canonical function of a lamination whose strands lie on the parallel copies of two
closed curves that are not isotopic: the monomial of the coordinates times the product of the
two traces, one for each curve, each read from any strand of the curve. -/
theorem value_of_forall_routeClass_eq_or {K : Type*} [Field K] (x : E → K) (hx : ∀ e, x e ≠ 0)
    {s₁ s₂ : (E × Bool) × ℕ} (hs₁ : s₁ ∈ l.strands) (hs₂ : s₂ ∈ l.strands)
    (hne : routeClass (l.route s₁) ≠ routeClass (l.route s₂))
    (h : ∀ s ∈ l.strands, routeClass (l.route s) = routeClass (l.route s₁) ∨
      routeClass (l.route s) = routeClass (l.route s₂)) :
    l.value x = (∏ e, x e ^ l.coord e) *
      (Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s₁) ^ l.mult s₁) *
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s₂) ^ l.mult s₂)) := by
  have key : ∀ s ∈ l.strands,
      (routeClass (l.route s),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)) =
      (routeClass (l.route s₁),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s₁) ^ l.mult s₁)) ∨
      (routeClass (l.route s),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)) =
      (routeClass (l.route s₂),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s₂) ^ l.mult s₂)) := by
    intro s hs
    rcases h s hs with h' | h'
    · obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l x hx hs hs₁ h'
      left
      rw [h', h1, h2]
    · obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l x hx hs hs₂ h'
      right
      rw [h', h1, h2]
  have h2 := fun inst => @prod_image_of_forall_eq_or _ _ K inst _ _ _ (fun p => p.2) _ _
    (fun h => hne (Prod.ext_iff.1 h).1) ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ key
  unfold ATropicalPoint.value
  rw [h2]

end StrandClasses

section FourSteps

/-- The lamination on the once-punctured torus with the coordinates `(2, 1, 1)`. -/
def fourSteps : ATropicalPoint torus := .ofCoord ![2, 1, 1]

set_option maxRecDepth 100000 in
/-- The lamination with the coordinates `(2, 1, 1)` is one closed curve with weight two that
runs along the edge `0` twice and along the edges `1` and `2` once: its closed path has four
steps, two right turns followed by two left turns. -/
theorem fourSteps_route : fourSteps.strands.card = 16 ∧
    fourSteps.route ((2, true), 0) = [(2, true), (0, false), (1, true), (0, false)] ∧
    fourSteps.mult ((2, true), 0) = 2 ∧
    ∀ s ∈ fourSteps.strands,
      routeClass (fourSteps.route s) = routeClass (fourSteps.route ((2, true), 0)) := by
  decide

/-- The value of the canonical function of the curve `(2, 1, 1)` on the once-punctured torus at
the point with the coordinates `(2, 1, 1)`. The monodromy along the curve is the product of the
matrices of its four steps in the order of the path; the product in the opposite order has
another trace of the square. -/
theorem fourSteps_value_at : fourSteps.value (![2, 1, 1] : Fin 3 → ℚ) = 47 := by
  obtain ⟨hcard, hr, hm, hR⟩ := fourSteps_route
  have hx : ∀ e, (![2, 1, 1] : Fin 3 → ℚ) e ≠ 0 := by
    intro e
    fin_cases e <;> simp
  have hs0 : ((2, true), 0) ∈ fourSteps.strands := by decide
  have key : ∀ s ∈ fourSteps.strands,
      (routeClass (fourSteps.route s),
        Matrix.trace (loopMatrix torus (xLeftStep (![2, 1, 1] : Fin 3 → ℚ)) (xRightStep ![2, 1, 1])
          (fourSteps.route s) ^ fourSteps.mult s)) =
      (routeClass (fourSteps.route ((2, true), 0)), 47 / 4) := by
    intro s hs
    obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq fourSteps _ hx hs hs0 (hR s hs)
    rw [hR s hs, h1, h2, hr, hm]
    congr 1
    have c1 : ((0 : Fin 3), false) ≠ torus.left (2, true) := by decide
    have c2 : ((1 : Fin 3), true) ≠ torus.left (0, false) := by decide
    have c3 : ((0 : Fin 3), false) = torus.left (1, true) := by decide
    have c4 : ((2 : Fin 3), true) = torus.left (0, false) := by decide
    simp only [loopMatrix, pathMatrix, List.take, List.cons_append, List.nil_append]
    rw [if_neg c1, if_neg c2, if_pos c3, if_pos c4]
    norm_num [xLeftStep, xRightStep, pow_succ, Matrix.trace_fin_two, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  have h2 := fun inst => @prod_image_of_forall_eq _ _ ℚ inst _ _ _ (fun p => p.2) _ ⟨_, hs0⟩ key
  unfold ATropicalPoint.value
  rw [h2, Fin.prod_univ_three]
  norm_num [fourSteps, coord_ofCoord, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

end FourSteps

section TwicePuncturedTorus

/-- The rotation of the ribbon graph `torusTwo`. -/
def torusTwoRot : Fin 6 × Bool → Fin 6 × Bool
  | (0, false) => (3, false)
  | (3, false) => (2, false)
  | (2, false) => (0, false)
  | (1, false) => (4, false)
  | (4, false) => (3, true)
  | (3, true) => (1, false)
  | (0, true) => (5, false)
  | (5, false) => (4, true)
  | (4, true) => (0, true)
  | (1, true) => (2, true)
  | (2, true) => (5, true)
  | (5, true) => (1, true)

/-- A trivalent ribbon graph on the torus with two punctures: the graph dual to the
triangulation of a square with opposite sides identified, one puncture at the corners and one at
the centre, by the two sides of the square, the edges `0` (horizontal) and `1` (vertical), and
the four segments from the centre to the corners, the edges `2`, `3`, `4`, `5`
counterclockwise from the lower left corner. -/
def torusTwo : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := torusTwoRot
      invFun := fun d => torusTwoRot (torusTwoRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The graph `torusTwo` is connected. -/
theorem torusTwo_isConnected : torusTwo.IsConnected := by
  have key : ∀ d : Fin 6 × Bool,
      Relation.ReflTransGen (fun a b => b = torusTwo.rot a ∨ b = otherEnd a) (0, false) d := by
    have h : ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 3 ∧ ∃ ε, ε < 2 ∧ ∃ j', j' < 3 ∧
        ∃ ε', ε' < 2 ∧ (torusTwo.rot ^ j') ((otherEnd ^ ε') ((torusTwo.rot ^ j)
          ((otherEnd ^ ε) ((torusTwo.rot ^ i) (0, false))))) = d := by decide
    intro d
    obtain ⟨i, -, j, -, ε, -, j', -, ε', -, rfl⟩ := h d
    exact reach_rot_pow torusTwo j' (reach_otherEnd_pow torusTwo ε' (reach_rot_pow torusTwo j
      (reach_otherEnd_pow torusTwo ε (reach_rot_pow torusTwo i Relation.ReflTransGen.refl))))
  exact ⟨⟨0⟩, fun d d' => (reach_symm torusTwo (key d)).trans (key d')⟩

/-- The hole on the left of each oriented edge of `torusTwo`: `0` is the puncture at the
corners of the square and `1` the puncture at its centre. -/
def torusTwoFace : Fin 6 × Bool → Fin 2
  | (2, true) => 1
  | (3, false) => 1
  | (4, false) => 1
  | (5, false) => 1
  | _ => 0

/-- The vertex of each edge end of `torusTwo`: the lower, right, upper and left triangle of the
square. -/
def torusTwoVertex : Fin 6 × Bool → Fin 4
  | (0, false) => 0
  | (3, false) => 0
  | (2, false) => 0
  | (1, false) => 1
  | (4, false) => 1
  | (3, true) => 1
  | (0, true) => 2
  | (5, false) => 2
  | (4, true) => 2
  | (1, true) => 3
  | (2, true) => 3
  | (5, true) => 3

/-- The graph `torusTwo` has two holes. -/
theorem torusTwo_card_hole : Nat.card torusTwo.Hole = 2 :=
  card_quotient_sameCycle torusTwo.left torusTwoFace (by decide) (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 6 × Bool, torusTwoFace a = torusTwoFace b →
          ∃ m, m < 8 ∧ (torusTwo.left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- The graph `torusTwo` has four vertices. -/
theorem torusTwo_card_vertices :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid torusTwo.rot)) = 4 :=
  card_quotient_sameCycle torusTwo.rot torusTwoVertex (by decide) (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 6 × Bool, torusTwoVertex a = torusTwoVertex b →
          ∃ m, m < 3 ∧ (torusTwo.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- The surface of the graph `torusTwo` is the torus with two punctures: it is connected, of
genus one, with two holes. -/
theorem torusTwo_hasGenus : (toCombinatorialMapB torusTwo).HasGenus 1 :=
  hasGenus_of_card torusTwo torusTwo_isConnected 1 (by
    rw [torusTwo_card_vertices, torusTwo_card_hole, Nat.card_fin]
    norm_num)

/-- The lamination on the twice-punctured torus with the coordinates `(0, 1, 1, 1, 0, 0)`: the
closed curve of weight two that crosses the square below its centre. -/
def lowerLoop : ATropicalPoint torusTwo := .ofCoord ![0, 1, 1, 1, 0, 0]

/-- The lamination on the twice-punctured torus with the coordinates `(0, 1, 0, 0, 1, 1)`: the
closed curve of weight two that crosses the square above its centre. -/
def upperLoop : ATropicalPoint torusTwo := .ofCoord ![0, 1, 0, 0, 1, 1]

/-- The lamination on the twice-punctured torus with the coordinates `(0, 2, 1, 1, 1, 1)`, the
sums of the coordinates of `lowerLoop` and `upperLoop`. -/
def twoLoops : ATropicalPoint torusTwo := .ofCoord ![0, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
/-- The lamination `twoLoops` is the union of the two closed curves of `lowerLoop` and
`upperLoop`, each with weight two. Both run along the edge `1`, where the lamination has four
strands in each direction: the two on the left of the oriented edge `(1, false)` belong to the
upper curve and the two on the right to the lower curve. -/
theorem twoLoops_route : twoLoops.strands.card = 24 ∧ twoLoops.width (1, false) = 4 ∧
    twoLoops.route ((1, false), 1) = [(1, false), (5, true), (4, true)] ∧
    twoLoops.route ((1, false), 2) = [(1, false), (2, true), (3, false)] ∧
    twoLoops.mult ((1, false), 1) = 2 ∧ twoLoops.mult ((1, false), 2) = 2 := by
  decide

/-- The two closed curves of `twoLoops` are not isotopic: their closed paths on the graph are
different, also up to the first oriented edge and the direction. Each of the two annuli between
the curves contains a puncture. -/
theorem twoLoops_routeClass_ne : routeClass [((1 : Fin 6), false), (5, true), (4, true)] ≠
    routeClass [((1 : Fin 6), false), (2, true), (3, false)] := by
  decide

set_option maxRecDepth 100000 in
/-- The laminations `lowerLoop` and `upperLoop` are single closed curves of weight two, with
the closed paths of the two curves of `twoLoops`. -/
theorem lowerLoop_route : lowerLoop.strands.card = 12 ∧
    lowerLoop.route ((1, false), 0) = [(1, false), (2, true), (3, false)] ∧
    lowerLoop.mult ((1, false), 0) = 2 ∧ upperLoop.strands.card = 12 ∧
    upperLoop.route ((1, false), 0) = [(1, false), (5, true), (4, true)] ∧
    upperLoop.mult ((1, false), 0) = 2 := by
  decide

/-- The monodromy along a closed path of three oriented edges. -/
theorem loopMatrix_triple {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E)
    (L R : E × Bool → Matrix (Fin 2) (Fin 2) K) (d d' d'' : E × Bool) :
    loopMatrix Γ L R [d, d', d''] =
      (if d' = Γ.left d then L d else R d) * ((if d'' = Γ.left d' then L d' else R d') *
        (if d = Γ.left d'' then L d'' else R d'')) := by
  simp [loopMatrix, pathMatrix]

set_option maxRecDepth 100000 in
/-- The canonical function of the lower closed curve of weight two on the twice-punctured torus:
the monomial of its coordinates times the trace of the square of the monodromy, which is the
square of the trace minus twice the determinant. -/
theorem lowerLoop_value {K : Type*} [Field K] (x : Fin 6 → K) (hx : ∀ e, x e ≠ 0) :
    lowerLoop.value x = x 1 * x 2 * x 3 *
      (1 + (x 3)⁻¹ + (x 1)⁻¹ * (x 3)⁻¹ + (x 1)⁻¹ * (x 2)⁻¹ * (x 3)⁻¹) ^ 2 - 2 := by
  obtain ⟨-, hr, hm, -, -, -⟩ := lowerLoop_route
  have hs : (((1 : Fin 6), false), 0) ∈ lowerLoop.strands := by decide
  have hall : ∀ s ∈ lowerLoop.strands, routeClass (lowerLoop.route s) =
      routeClass (lowerLoop.route ((1, false), 0)) := by decide
  rw [value_of_forall_routeClass_eq lowerLoop x hx hs hall, hr, hm, loopMatrix_triple,
    if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  simp only [Fin.prod_univ_six, lowerLoop, coord_ofCoord]
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
  field_simp
  ring

set_option maxRecDepth 100000 in
/-- The canonical function of the upper closed curve of weight two on the twice-punctured
torus. -/
theorem upperLoop_value {K : Type*} [Field K] (x : Fin 6 → K) (hx : ∀ e, x e ≠ 0) :
    upperLoop.value x = x 1 * x 4 * x 5 *
      (1 + (x 5)⁻¹ + (x 1)⁻¹ * (x 5)⁻¹ + (x 1)⁻¹ * (x 4)⁻¹ * (x 5)⁻¹) ^ 2 - 2 := by
  obtain ⟨-, -, -, -, hr, hm⟩ := lowerLoop_route
  have hs : (((1 : Fin 6), false), 0) ∈ upperLoop.strands := by decide
  have hall : ∀ s ∈ upperLoop.strands, routeClass (upperLoop.route s) =
      routeClass (upperLoop.route ((1, false), 0)) := by decide
  rw [value_of_forall_routeClass_eq upperLoop x hx hs hall, hr, hm, loopMatrix_triple,
    if_pos (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Fin.prod_univ_six, upperLoop, coord_ofCoord]
  have h1 := hx 1
  have h4 := hx 4
  have h5 := hx 5
  simp [xLeftStep, xRightStep, pow_two, Matrix.trace_fin_two]
  field_simp
  ring

set_option maxRecDepth 100000 in
/-- **The canonical map is multiplicative on unions of curves that are not isotopic, on a
connected surface.** On the twice-punctured torus the canonical function of the union of the
lower and the upper closed curve, each of weight two, is the product of the canonical functions
of the two curves. The strands of the two curves run side by side along the edge `1`. -/
theorem twoLoops_value {K : Type*} [Field K] (x : Fin 6 → K) (hx : ∀ e, x e ≠ 0) :
    twoLoops.value x = lowerLoop.value x * upperLoop.value x := by
  obtain ⟨-, -, hr₁, hr₂, hm₁, hm₂⟩ := twoLoops_route
  have hne := twoLoops_routeClass_ne
  obtain ⟨-, hr, hm, -, hr', hm'⟩ := lowerLoop_route
  have hs₁ : (((1 : Fin 6), false), 1) ∈ twoLoops.strands := by decide
  have hs₂ : (((1 : Fin 6), false), 2) ∈ twoLoops.strands := by decide
  have hall : ∀ s ∈ twoLoops.strands,
      routeClass (twoLoops.route s) = routeClass (twoLoops.route ((1, false), 1)) ∨
      routeClass (twoLoops.route s) = routeClass (twoLoops.route ((1, false), 2)) := by
    decide
  have hs : (((1 : Fin 6), false), 0) ∈ lowerLoop.strands := by decide
  have hlow : ∀ s ∈ lowerLoop.strands, routeClass (lowerLoop.route s) =
      routeClass (lowerLoop.route ((1, false), 0)) := by decide
  have hs' : (((1 : Fin 6), false), 0) ∈ upperLoop.strands := by decide
  have hup : ∀ s ∈ upperLoop.strands, routeClass (upperLoop.route s) =
      routeClass (upperLoop.route ((1, false), 0)) := by decide
  rw [value_of_forall_routeClass_eq_or twoLoops x hx hs₁ hs₂ (by rw [hr₁, hr₂]; exact hne) hall,
    value_of_forall_routeClass_eq lowerLoop x hx hs hlow,
    value_of_forall_routeClass_eq upperLoop x hx hs' hup, hr₁, hr₂, hm₁, hm₂, hr, hm, hr', hm']
  simp only [Fin.prod_univ_six, twoLoops, lowerLoop, upperLoop, coord_ofCoord]
  simp
  ring

/-- The canonical function of the union of the two closed curves on the twice-punctured torus,
in the coordinates of the chart of `torusTwo`, is the product of the canonical functions of the
two curves. -/
theorem canonicalA_twoLoops :
    canonicalA torusTwo twoLoops = canonicalA torusTwo lowerLoop * canonicalA torusTwo upperLoop :=
  twoLoops_value coord coord_ne_zero

/-- At the point with all coordinates `1` each of the two curves of weight two has the value
`14`, the square of the trace `4` of its monodromy minus two, and their union has the value
`196`. -/
theorem twoLoops_value_one : lowerLoop.value (fun _ => (1 : ℚ)) = 14 ∧
    upperLoop.value (fun _ => (1 : ℚ)) = 14 ∧ twoLoops.value (fun _ => (1 : ℚ)) = 196 := by
  have h : ∀ e : Fin 6, (fun _ => (1 : ℚ)) e ≠ 0 := fun _ => one_ne_zero
  rw [twoLoops_value _ h, lowerLoop_value _ h, upperLoop_value _ h]
  norm_num

end TwicePuncturedTorus

section Flip

/-- The lamination `weightTwo` of the once-punctured torus in the chart of the theta graph
flipped at the edge `2`: its coordinates there are `(1, 1, 2)`, by the rule
`a₂ ↦ max (a₀ + a₀, a₁ + a₁) - a₂` for the flip of laminations. -/
def weightTwoFlip : ATropicalPoint (torus.flip 2) := .ofCoord ![1, 1, 2]

set_option maxRecDepth 100000 in
/-- On the flipped graph the curve of `weightTwo` runs along the edges `0, 2, 1, 2`, with weight
two. -/
theorem weightTwoFlip_route : weightTwoFlip.strands.card = 16 ∧
    weightTwoFlip.route ((0, false), 0) = [(0, false), (2, false), (1, true), (2, false)] ∧
    weightTwoFlip.mult ((0, false), 0) = 2 := by
  decide

set_option maxRecDepth 100000 in
/-- The value of the lamination with coordinates `(1, 1, 2)` on the flipped graph. -/
theorem weightTwoFlip_value {K : Type*} [Field K] (y : Fin 3 → K) (hy : ∀ e, y e ≠ 0) :
    weightTwoFlip.value y = y 0 * y 1 * y 2 ^ 2 *
      Matrix.trace ((xRightStep y (0, false) * xRightStep y (2, false) * xLeftStep y (1, true) *
        xLeftStep y (2, false)) ^ 2) := by
  have hs0 : (((0 : Fin 3), false), 0) ∈ weightTwoFlip.strands := by decide
  have hR : ∀ s ∈ weightTwoFlip.strands, routeClass (weightTwoFlip.route s) =
      routeClass (weightTwoFlip.route ((0, false), 0)) := by
    decide
  have key : ∀ s ∈ weightTwoFlip.strands,
      (routeClass (weightTwoFlip.route s),
        Matrix.trace (loopMatrix (torus.flip 2) (xLeftStep y) (xRightStep y)
          (weightTwoFlip.route s) ^ weightTwoFlip.mult s)) =
      (routeClass (weightTwoFlip.route ((0, false), 0)),
        Matrix.trace ((xRightStep y (0, false) * xRightStep y (2, false) * xLeftStep y (1, true) *
          xLeftStep y (2, false)) ^ 2)) := by
    intro s hs
    obtain ⟨hm, ht⟩ := mult_trace_eq_of_routeClass_eq weightTwoFlip y hy hs hs0 (hR s hs)
    rw [hR s hs, hm, ht, weightTwoFlip_route.2.2, weightTwoFlip_route.2.1]
    congr 3
    simp only [loopMatrix, pathMatrix, List.take, List.cons_append, List.nil_append]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos (by decide)]
    simp [mul_assoc]
  have h2 := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ ⟨_, hs0⟩ key
  unfold ATropicalPoint.value
  rw [h2, Fin.prod_univ_three]
  simp only [weightTwoFlip, coord_ofCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_one]
  norm_cast

/-- The coordinates of the chart of the theta graph of the torus flipped at the edge `2`. -/
theorem xFlip_torus_two {K : Type*} [Field K] (x : Fin 3 → K) :
    xFlip torus 2 x 0 = x 0 * ((1 + x 2) * (1 + x 2)) ∧
      xFlip torus 2 x 1 = x 1 * ((1 + (x 2)⁻¹)⁻¹ * (1 + (x 2)⁻¹)⁻¹) ∧
      xFlip torus 2 x 2 = (x 2)⁻¹ := by
  have hl : ¬ torus.IsLoop 2 := by decide
  have hp : torus.rot (2, false) = (0, false) := by decide
  have hr : torus.rot (2, true) = (0, true) := by decide
  have hq : torus.rot (0, false) = (1, false) := by decide
  have hs : torus.rot (0, true) = (1, true) := by decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [xFlip, if_neg hl] <;> simp [hp, hr, hq, hs]

/-- **The canonical function does not depend on the graph**, on an example: the lamination
`weightTwo` of the once-punctured torus has the coordinates `(1, 1, 2)` on the theta graph
flipped at the edge `2`, and its canonical function computed there, at the coordinates of the
flipped chart, is the canonical function computed on the theta graph. -/
theorem weightTwo_flip {K : Type*} [Field K] (x : Fin 3 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0)
    (h2 : x 2 ≠ 0) (h3 : 1 + x 2 ≠ 0) :
    weightTwoFlip.value (xFlip torus 2 x) = weightTwo.value x := by
  obtain ⟨e0, e1, e2⟩ := xFlip_torus_two x
  have hw : 1 + (x 2)⁻¹ = (1 + x 2) / x 2 := by
    field_simp
    ring
  have h4 : 1 + (x 2)⁻¹ ≠ 0 := by
    rw [hw]
    exact div_ne_zero h3 h2
  have hy : ∀ e, xFlip torus 2 x e ≠ 0 := by
    intro e
    fin_cases e
    · show xFlip torus 2 x 0 ≠ 0
      rw [e0]
      exact mul_ne_zero h0 (mul_ne_zero h3 h3)
    · show xFlip torus 2 x 1 ≠ 0
      rw [e1]
      exact mul_ne_zero h1 (mul_ne_zero (inv_ne_zero h4) (inv_ne_zero h4))
    · show xFlip torus 2 x 2 ≠ 0
      rw [e2]
      exact inv_ne_zero h2
  have hu : (1 + (x 2)⁻¹)⁻¹ = x 2 / (1 + x 2) := by rw [hw, inv_div]
  rw [hu] at e1
  rw [weightTwoFlip_value _ hy, weightTwo_value x h0 h1]
  simp only [xLeftStep, xRightStep, e0, e1, e2, pow_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- The same at a rational point: both sides are `848 / 105`. -/
theorem weightTwo_flip_at :
    weightTwoFlip.value (xFlip torus 2 (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ)) = 848 / 105 ∧
      weightTwo.value (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ) = 848 / 105 := by
  have h0 : (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ) 0 ≠ 0 := by norm_num
  have h1 : (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ) 1 ≠ 0 := by norm_num
  have h2 : (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ) 2 ≠ 0 := by
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h3 : 1 + (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ) 2 ≠ 0 := by
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hv : weightTwo.value (![2 / 3, 5 / 7, 3] : Fin 3 → ℚ) = 848 / 105 := by
    rw [weightTwo_value _ h0 h1]
    norm_num
  exact ⟨(weightTwo_flip _ h0 h1 h2 h3).trans hv, hv⟩

/-- **The canonical function `I_A` does not depend on the chart**, on an example: the canonical
function of the lamination `weightTwo`, computed on the theta graph flipped at the edge `2` and
read in the chart `xAtlas torus [2]` of the flipped graph, is `canonicalA torus weightTwo`. -/
theorem canonicalA_weightTwo_flip :
    weightTwoFlip.value (xAtlas torus [2]) = canonicalA torus weightTwo :=
  weightTwo_flip coord (coord_ne_zero 0) (coord_ne_zero 1) (coord_ne_zero 2)
    (AtlasSanity.SubtractionFree.add .one (.coord 2)).ne_zero

end Flip

section TropicalFlip

open FlipSanity AtlasSanity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- At a loop the coordinates of a tropical point do not change. -/
theorem tropAFlip_of_isLoop (h : Γ.IsLoop k) (a : E → ℤ) : tropAFlip Γ k a = a :=
  if_pos h

/-- The formula (12.5) of the source: the new coordinate of the flipped edge is the greater of
the two sums of the coordinates of opposite edges around it, minus the old coordinate. -/
theorem tropAFlip_self (h : ¬ Γ.IsLoop k) (a : E → ℤ) :
    tropAFlip Γ k a k = max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
      (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) - a k := by
  rw [tropAFlip, if_neg h, Function.update_self]

/-- The coordinates of the other edges do not change. -/
theorem tropAFlip_of_ne (a : E → ℤ) (e : E) (he : e ≠ k) : tropAFlip Γ k a e = a e := by
  by_cases h : Γ.IsLoop k
  · rw [tropAFlip_of_isLoop Γ k h]
  · rw [tropAFlip, if_neg h, Function.update_of_ne he]

/-- A second flip at the same edge gives the first coordinates back. -/
theorem tropAFlip_tropAFlip (a : E → ℤ) : tropAFlip (Γ.flip k) k (tropAFlip Γ k a) = a := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  obtain ⟨hp, hq, hr, hs'⟩ := fst_ne_of_not_isLoop Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [tropAFlip_self _ _ h', r1, r2, r4, r5, tropAFlip_of_ne Γ e a _ hp,
      tropAFlip_of_ne Γ e a _ hq, tropAFlip_of_ne Γ e a _ hr, tropAFlip_of_ne Γ e a _ hs',
      tropAFlip_self _ _ h]
    omega
  · rw [tropAFlip_of_ne _ _ _ _ he, tropAFlip_of_ne _ _ _ _ he]

/-- **The tropical flip is the tropical limit of the flip of the `A`-space.** At the point with
the coordinates `t ^ a e`, for a real number `t ≥ 1`, every coordinate of the flipped chart lies
between `t ^ a' e` and `2 * t ^ a' e`, where `a'` is the image of `a` under the tropical flip:
the logarithm to the base `t` of the coordinate differs from `a' e` by at most `log 2 / log t`,
which tends to zero when `t` grows. -/
theorem zpow_tropAFlip_le_aFlip (a : E → ℤ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : K} (ht : 1 ≤ t) (e : E) :
    t ^ tropAFlip Γ k a e ≤ aFlip Γ k (fun e => t ^ a e) e ∧
      aFlip Γ k (fun e => t ^ a e) e ≤ 2 * t ^ tropAFlip Γ k a e := by
  have t0 : 0 < t := lt_of_lt_of_le one_pos ht
  have pos : ∀ n : ℤ, 0 < t ^ n := fun n => zpow_pos t0 n
  by_cases he : e = k ∧ ¬ Γ.IsLoop k
  · obtain ⟨rfl, h⟩ := he
    rw [tropAFlip_self Γ e h, aFlip, if_neg h, Function.update_self, ← zpow_add₀ t0.ne',
      ← zpow_add₀ t0.ne', zpow_sub₀ t0.ne']
    have m1 := zpow_le_zpow_right₀ ht (le_max_left (a (Γ.rot (e, false)).1 + a (Γ.rot (e, true)).1)
      (a (Γ.rot (Γ.rot (e, false))).1 + a (Γ.rot (Γ.rot (e, true))).1))
    have m2 := zpow_le_zpow_right₀ ht (le_max_right (a (Γ.rot (e, false)).1 + a (Γ.rot (e, true)).1)
      (a (Γ.rot (Γ.rot (e, false))).1 + a (Γ.rot (Γ.rot (e, true))).1))
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff_of_pos_right (pos _)]
      rcases max_cases (a (Γ.rot (e, false)).1 + a (Γ.rot (e, true)).1)
        (a (Γ.rot (Γ.rot (e, false))).1 + a (Γ.rot (Γ.rot (e, true))).1) with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm]
        exact le_add_of_nonneg_right (pos _).le
      · rw [hm]
        exact le_add_of_nonneg_left (pos _).le
    · rw [← mul_div_assoc, div_le_div_iff_of_pos_right (pos _)]
      linarith
  · have h1 : tropAFlip Γ k a e = a e := by
      by_cases hl : Γ.IsLoop k
      · rw [tropAFlip_of_isLoop Γ k hl]
      · exact tropAFlip_of_ne Γ k a e fun h => he ⟨h, hl⟩
    have h2 : aFlip Γ k (fun e => t ^ a e) e = t ^ a e := by
      by_cases hl : Γ.IsLoop k
      · rw [aFlip_of_isLoop Γ k hl]
      · exact aFlip_of_ne Γ k _ e fun h => he ⟨h, hl⟩
    rw [h1, h2]
    exact ⟨le_rfl, by linarith [pos (a e)]⟩

/-- The coordinates in the chart after one more flip are obtained from those in the chart before
by the tropical rule for the flip of the graph that was reached. -/
theorem tropAChart_concat (a : E → ℤ) (w : List E) :
    tropAChart Γ a (w ++ [k]) = tropAFlip (flips Γ w) k (tropAChart Γ a w) := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons j w ih => exact ih (Γ.flip j) (tropAFlip Γ j a)

end TropicalFlip

section TropicalPoint

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- Rescaling at no hole changes nothing. -/
theorem tropTwist_empty (a : E → ℤ) : tropTwist Γ ∅ a = a := by
  funext e
  simp [tropTwist]

variable (l : ATropicalPoint Γ)

/-- A tropical point is determined by its coordinates in the chart of `Γ`. -/
theorem ofCoord_coord : ATropicalPoint.ofCoord l.coord = l := by
  obtain ⟨a, ch, h⟩ := l
  obtain rfl : ch = fun c => tropAChart Γ (tropTwist Γ c.1 a) c.2 := funext h
  rfl

/-- The coordinates in the chart of `Γ` identify the tropical points with the families of
integers on the edges, as the coordinates of any chart of a positive space do for its points
with values in a semifield. -/
theorem coord_bijective :
    Function.Bijective (ATropicalPoint.coord : ATropicalPoint Γ → E → ℤ) :=
  ⟨fun l l' h => by rw [← ofCoord_coord l, ← ofCoord_coord l', h], fun a => ⟨.ofCoord a, rfl⟩⟩

/-- The first chart of the atlas is the chart of `Γ`. -/
theorem chart_empty_nil : l.chart (∅, []) = l.coord := by
  rw [l.chart_eq]
  exact tropTwist_empty l.coord

/-- **The coordinates of a tropical point in two charts that differ by a flip are related by the
tropical flip**, the formula (12.5) of the source, for the graph of the first of the two
charts. -/
theorem chart_concat (σ : Finset Γ.Hole) (w : List E) (k : E) :
    l.chart (σ, w ++ [k]) = tropAFlip (flips Γ w) k (l.chart (σ, w)) := by
  rw [l.chart_eq, l.chart_eq]
  exact tropAChart_concat Γ k _ w

/-- Two flips at the same edge, one after the other, lead back to the same coordinates. -/
theorem chart_flip_flip (σ : Finset Γ.Hole) (w : List E) (k : E) :
    l.chart (σ, w ++ [k, k]) = l.chart (σ, w) := by
  have h1 : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  have h2 : flips Γ (w ++ [k]) = (flips Γ w).flip k := by simp [flips]
  rw [h1, chart_concat, chart_concat, h2, tropAFlip_tropAFlip]

/-- The formula (12.14) of the source with the sign of this file: the tropical horocycle length
of a hole is minus the weight of the loop of the lamination around the hole. For one loop of
weight `w` around a hole the two coordinates at every corner of the hole are `w / 2`, the third
is `0`, and the tropical horocycle length is `- w`. -/
theorem tropHorocycle_eq_neg_loopWeight (d : E × Bool) :
    tropHorocycle Γ l.coord d = - l.loopWeight d := by
  have hne : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).Nonempty := ⟨d, by simp⟩
  have hc : ∀ d', l.coord (Γ.right d').1 - l.coord d'.1 - l.coord (Γ.left d').1 =
      - l.corner d' := by
    intro d'
    unfold ATropicalPoint.corner
    ring
  unfold tropHorocycle ATropicalPoint.loopWeight
  simp only [hc]
  refine le_antisymm (Finset.sup'_le _ _ fun d' hd' => neg_le_neg (Finset.inf'_le _ hd')) ?_
  obtain ⟨d', hd', h⟩ := Finset.exists_mem_eq_inf' hne l.corner
  rw [h]
  exact Finset.le_sup' (fun d' => - l.corner d') hd'

omit l in
/-- The tropical horocycle length of a hole does not depend on the oriented edge of its face
path from which it is read. -/
theorem tropHorocycle_eq_of_hole_eq (a : E → ℤ) {d d' : E × Bool}
    (h : Γ.hole d' = Γ.hole d) : tropHorocycle Γ a d' = tropHorocycle Γ a d := by
  unfold tropHorocycle
  exact Finset.sup'_congr _ (by rw [h]) fun _ _ => rfl

omit l in
/-- To the coordinate of an edge the tropical rescaling adds one term for the hole on each of
its two sides. -/
theorem tropTwist_fst (σ : Finset Γ.Hole) (a : E → ℤ) (d : E × Bool) :
    tropTwist Γ σ a d.1 = a d.1 + (if Γ.hole d ∈ σ then tropHorocycle Γ a d else 0) +
      (if Γ.hole (otherEnd d) ∈ σ then tropHorocycle Γ a (otherEnd d) else 0) := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · exact add_right_comm _ _ _

omit l in
/-- **The tropical involution of a hole changes the sign of the tropical horocycle length of
that hole** and keeps those of the other holes, as the involution of the `A`-space inverts the
horocycle length. -/
theorem tropHorocycle_tropTwist (σ : Finset Γ.Hole) (a : E → ℤ) (d : E × Bool) :
    tropHorocycle Γ (tropTwist Γ σ a) d =
      if Γ.hole d ∈ σ then - tropHorocycle Γ a d else tropHorocycle Γ a d := by
  obtain ⟨g, hg⟩ : ∃ g : E × Bool → ℤ,
      ∀ x, g x = if Γ.hole x ∈ σ then tropHorocycle Γ a x else 0 := ⟨_, fun _ => rfl⟩
  have hgc : ∀ {x y : E × Bool}, Γ.hole x = Γ.hole y → g x = g y := by
    intro x y h
    rw [hg, hg, h, tropHorocycle_eq_of_hole_eq a h]
  have tw : ∀ x : E × Bool, tropTwist Γ σ a x.1 = a x.1 + g x + g (otherEnd x) := by
    intro x
    rw [tropTwist_fst, hg, hg]
  have hne : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).Nonempty := ⟨d, by simp⟩
  have key : tropHorocycle Γ (tropTwist Γ σ a) d = tropHorocycle Γ a d + -2 * g d := by
    unfold tropHorocycle
    refine Eq.trans (Finset.sup'_congr _ rfl fun d' hd' => ?_)
      (Finset.apply_sup'_eq_sup'_comp hne (· + -2 * g d)
        fun x y => (max_add_add_right x y _).symm).symm
    have hd : Γ.hole d' = Γ.hole d := (Finset.mem_filter.1 hd').2
    rw [tw (Γ.right d'), tw d', tw (Γ.left d'), hgc (hole_otherEnd_right Γ d'),
      hgc (hole_otherEnd_left Γ d'), hgc (hole_left Γ d'), ← hgc hd]
    simp only [Function.comp_apply]
    ring
  rw [key, hg]
  split_ifs <;> ring

omit l in
/-- The tropical involutions of the holes are involutions: the same rescaling twice gives the
first coordinates back. -/
theorem tropTwist_tropTwist (σ : Finset Γ.Hole) (a : E → ℤ) :
    tropTwist Γ σ (tropTwist Γ σ a) = a := by
  funext e
  simp only [tropTwist, tropHorocycle_tropTwist]
  split_ifs <;> ring

/-- **The involutions of the holes act on the laminations by changing the signs of the weights
of the loops around the holes**: the lamination with the coordinates of `l` in the chart
rescaled at the holes of `σ` has the loops around the holes of `σ` with the opposite weights,
and the other loops with the same weights. -/
theorem loopWeight_chart (σ : Finset Γ.Hole) (d : E × Bool) :
    (ATropicalPoint.ofCoord (l.chart (σ, [])) : ATropicalPoint Γ).loopWeight d =
      if Γ.hole d ∈ σ then - l.loopWeight d else l.loopWeight d := by
  rw [show l.chart (σ, []) = tropTwist Γ σ l.coord from l.chart_eq (σ, [])]
  have h1 := tropHorocycle_eq_neg_loopWeight
    (ATropicalPoint.ofCoord (tropTwist Γ σ l.coord) : ATropicalPoint Γ) d
  have h2 := tropHorocycle_eq_neg_loopWeight l d
  rw [coord_ofCoord, tropHorocycle_tropTwist, h2] at h1
  split_ifs at h1 ⊢ <;> omega

/-- The involutions of the holes are involutions on the tropical points: the point whose
coordinates in the chart of `Γ` are those of `l` in the chart rescaled at the holes of `σ` has
in the chart rescaled at the holes of `σ` the coordinates of `l` in the chart of `Γ`. -/
theorem chart_chart_twist (σ : Finset Γ.Hole) :
    (ATropicalPoint.ofCoord (l.chart (σ, [])) : ATropicalPoint Γ).chart (σ, []) = l.coord := by
  rw [ATropicalPoint.chart_eq, coord_ofCoord, l.chart_eq]
  exact tropTwist_tropTwist σ l.coord

end TropicalPoint

section TropicalExamples

/-- The formula (12.5) of the source on the once-punctured torus: in the chart of the graph
flipped at the edge `2` the closed curve of weight two along the edges `0` and `1`, with the
coordinates `(1, 1, 0)`, has the coordinates `(1, 1, max (1 + 1) (1 + 1) - 0) = (1, 1, 2)`,
those of the point `weightTwoFlip` with which the canonical function is computed on the flipped
graph. -/
theorem weightTwo_chart : weightTwo.chart (∅, [2]) = weightTwoFlip.coord := by
  decide

/-- The coordinates of the tropical point `(2, 1, 1)` of the once-punctured torus in the charts
reached by flipping the edge `2`, then the edge `0`, then the edge `1`: the flipped coordinate
becomes twice the greater of the two others minus itself. -/
theorem fourSteps_chart : fourSteps.chart (∅, [2]) = ![2, 1, 3] ∧
    fourSteps.chart (∅, [2, 0]) = ![4, 1, 3] ∧ fourSteps.chart (∅, [2, 0, 1]) = ![4, 7, 3] := by
  decide

/-- On the sphere with three punctures the loop of weight two around one puncture, with the
coordinates `(1, 1, 0)`, has the coordinates `(-1, -1, 0)` in the chart rescaled at that
puncture, the coordinates of the loop of weight `-2`; the rescaling at another puncture does not
change its coordinates. -/
theorem pants_loop_chart :
    (ATropicalPoint.ofCoord ![1, 1, 0] : ATropicalPoint pants).chart
      ({pants.hole (0, false)}, []) = ![-1, -1, 0] ∧
    (ATropicalPoint.ofCoord ![1, 1, 0] : ATropicalPoint pants).chart
      ({pants.hole (1, false)}, []) = ![1, 1, 0] := by
  decide

/-- On the once-punctured torus the closed curve of weight two along the edges `0` and `1` has
no loop around the puncture, and its coordinates do not change in the chart rescaled at the
puncture; the loop of weight one around the puncture, with the coordinates `(1, 1, 1)`, has the
coordinates `(-1, -1, -1)` there. -/
theorem torus_chart_univ : weightTwo.chart (Finset.univ, []) = ![1, 1, 0] ∧
    (ATropicalPoint.ofCoord ![1, 1, 1] : ATropicalPoint torus).chart (Finset.univ, []) =
      ![-1, -1, -1] := by
  decide

/-- A family of coordinate vectors that the tropical transition maps do not carry into one
another is not a tropical point: no point of the `A`-space of the once-punctured torus has the
coordinates `(1, 1, 0)` both in the chart of the graph and in the chart flipped at the
edge `2`. -/
theorem not_exists_chart_eq_coord :
    ¬ ∃ l : ATropicalPoint torus, l.coord = ![1, 1, 0] ∧ l.chart (∅, [2]) = ![1, 1, 0] := by
  rintro ⟨l, h1, h2⟩
  rw [l.chart_eq, h1] at h2
  revert h2
  decide

end TropicalExamples

section PantsDuality

/-- **The duality conjecture of Fock and Goncharov holds for the `X`-space of the sphere with
three punctures.** The additive extension of `I_A` is a bijection from the formal sums of
laminations onto the good positive Laurent polynomials, its linear extension is a bijection from
the formal combinations with integer coefficients onto the good Laurent polynomials, and `I_A`
is a bijection from the laminations onto the extremal elements. -/
theorem pants_duality :
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalA pants)) Set.univ
      (goodPositive (xAtlas pants)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalA pants)) Set.univ
      (goodLaurent (xAtlas pants)) ∧
    Set.BijOn (canonicalA pants) Set.univ (extremal (xAtlas pants)) := by
  have hφ : Function.Bijective (ATropicalPoint.coord : ATropicalPoint pants → Fin 3 → ℤ) :=
    coord_bijective
  have hv : canonicalA pants = (fun m : Fin 3 → ℤ =>
      ∏ e, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ m e) ∘ ATropicalPoint.coord :=
    funext pants_canonicalA
  have hmap : ∀ (R : Type) [Semiring R], Set.BijOn
      (Finsupp.mapDomain ATropicalPoint.coord : (ATropicalPoint pants →₀ R) → (Fin 3 → ℤ) →₀ R)
      Set.univ Set.univ := fun R _ =>
    Set.bijOn_univ.2
      ⟨Finsupp.mapDomain_injective hφ.1, Finsupp.mapDomain_surjective hφ.2⟩
  rw [hv]
  refine ⟨?_, ?_, ?_⟩
  · have h := (PositiveSpaceSanity.bijOn_monomial_goodPositive_xAtlas pants pants_card_hole).comp
      (hmap ℕ)
    refine h.congr fun c _ => ?_
    rw [Function.comp_apply, Finsupp.linearCombination_mapDomain]
  · have h := (PositiveSpaceSanity.bijOn_monomial_goodLaurent_xAtlas pants pants_card_hole).comp
      (hmap ℤ)
    refine h.congr fun c _ => ?_
    rw [Function.comp_apply, Finsupp.linearCombination_mapDomain]
  · exact (PositiveSpaceSanity.bijOn_monomial_extremal_xAtlas pants pants_card_hole).comp
      (Set.bijOn_univ.2 hφ)

end PantsDuality

section TropicalLimit

open FlipSanity AtlasSanity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {n : E → ℤ}
  {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}

/-- **The tropical flip is the tropicalization of the flip of the `A`-space.** If the rational
functions `a e` have the tropical values `m e` at a point, then the functions obtained from
them by the flip (12.10) have the tropical values obtained from `m` by the flip (12.5). -/
theorem hasTropicalValue_tropAFlip (ha : ∀ e, HasTropicalValue n (a e) (m e)) (e : E) :
    HasTropicalValue n (aFlip Γ k a e) (tropAFlip Γ k m e) := by
  by_cases h : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h]
    exact ha e
  · rw [tropAFlip, if_neg h]
    exact hasTropicalValue_aFlip Γ k ha h e

/-- The tropical transition map along a sequence of flips is the tropicalization of the
transition map of the `A`-space along it. -/
theorem hasTropicalValue_tropAChart (ha : ∀ e, HasTropicalValue n (a e) (m e)) (w : List E)
    (e : E) : HasTropicalValue n (aChart Γ a w e) (tropAChart Γ m w e) := by
  induction w generalizing Γ a m with
  | nil => exact ha e
  | cons j w ih => exact ih (Γ.flip j) fun e => hasTropicalValue_tropAFlip Γ j ha e

variable [Fintype E]

/-- The tropical horocycle length of a hole is the tropicalization of its horocycle length. -/
theorem hasTropicalValue_tropHorocycle (ha : ∀ e, HasTropicalValue n (a e) (m e))
    (d : E × Bool) :
    HasTropicalValue n (horocycleLength Γ a (Γ.hole d)) (tropHorocycle Γ m d) := by
  have h := hasTropicalValue_horocycleLength Γ ha (Γ.hole d)
    ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, rfl⟩⟩
  simp only [← sub_sub] at h
  exact h

/-- The tropical rescaling at a set of holes is the tropicalization of the involutions of
these holes. -/
theorem hasTropicalValue_tropTwist (ha : ∀ e, HasTropicalValue n (a e) (m e))
    (σ : Finset Γ.Hole) (e : E) :
    HasTropicalValue n (twist Γ σ a e) (tropTwist Γ σ m e) :=
  ((ha e).mul ((hasTropicalValue_tropHorocycle Γ ha _).ite hasTropicalValue_one)).mul
    ((hasTropicalValue_tropHorocycle Γ ha _).ite hasTropicalValue_one)

variable {Γ}

/-- **A tropical point is the family of the tropical values of the coordinates of the
`A`-space**: the coordinate of the edge `e` in the chart `c` of the atlas, a rational function
without subtraction of the coordinates of the chart of `Γ`, has at the point `l.coord` the
tropical value `l.chart c e`. So the transition maps of the tropical points are the
tropicalizations of the transition maps of the atlas `extendedChart Γ`. -/
theorem hasTropicalValue_chart (l : ATropicalPoint Γ) (c : Finset Γ.Hole × List E) (e : E) :
    HasTropicalValue l.coord (extendedChart Γ c e) (l.chart c e) := by
  rw [l.chart_eq, extendedChart_eq]
  exact hasTropicalValue_tropAChart Γ
    (fun e => hasTropicalValue_tropTwist Γ (fun e => hasTropicalValue_coord e) c.1 e) c.2 e

/-- The coordinates of a tropical point in a chart are the only tropical values of the
coordinates of the chart at the point. -/
theorem hasTropicalValue_iff_eq_chart (l : ATropicalPoint Γ) (c : Finset Γ.Hole × List E)
    (e : E) (t : ℤ) : HasTropicalValue l.coord (extendedChart Γ c e) t ↔ t = l.chart c e :=
  ⟨fun h => h.unique (hasTropicalValue_chart l c e), fun h => h ▸ hasTropicalValue_chart l c e⟩

end TropicalLimit

section LoopWeights

open FlipSanity AtlasSanity

variable {E : Type*} [DecidableEq E] [Fintype E] (Γ : TrivalentRibbonGraph E)

/-- The tropical horocycle length of a hole is the same in all the charts joined by flips, as
the horocycle length is the same function in all of them: here `d'` is an oriented edge of the
graph reached by the flips of `w` that has on its left the hole on the left of `d`. -/
theorem tropHorocycle_tropAChart (m : E → ℤ) (w : List E) (d d' : E × Bool)
    (h : flipsHole Γ w (Γ.hole d) = (flips Γ w).hole d') :
    tropHorocycle (flips Γ w) (tropAChart Γ m w) d' = tropHorocycle Γ m d := by
  have h1 := hasTropicalValue_tropHorocycle (flips Γ w) (n := m)
    (fun e => hasTropicalValue_tropAChart Γ (fun e => hasTropicalValue_coord e) w e) d'
  rw [← h, horocycleLength_aChart Γ coord (fun e => SubtractionFree.coord e) w] at h1
  exact h1.unique (hasTropicalValue_tropHorocycle Γ (fun e => hasTropicalValue_coord e) d)

variable {Γ}

/-- **The weight of the loop around a hole does not depend on the chart**: the lamination with
the coordinates of `l` in the chart reached by the flips of `w`, on the graph of that chart, has
around every hole the loop of the same weight as `l`. -/
theorem loopWeight_chart_flips (l : ATropicalPoint Γ) (w : List E) (d d' : E × Bool)
    (h : flipsHole Γ w (Γ.hole d) = (flips Γ w).hole d') :
    (ATropicalPoint.ofCoord (l.chart (∅, w)) : ATropicalPoint (flips Γ w)).loopWeight d' =
      l.loopWeight d := by
  have hc : l.chart (∅, w) = tropAChart Γ l.coord w := by
    rw [l.chart_eq, tropTwist_empty]
  have h1 := tropHorocycle_eq_neg_loopWeight
    (ATropicalPoint.ofCoord (l.chart (∅, w)) : ATropicalPoint (flips Γ w)) d'
  have h2 := tropHorocycle_eq_neg_loopWeight l d
  rw [coord_ofCoord] at h1
  rw [hc] at h1 ⊢
  rw [tropHorocycle_tropAChart Γ _ w d d' h, h2] at h1
  omega

/-- After one flip the loop around the hole on the left of an oriented edge other than the
flipped one has the same weight. -/
theorem loopWeight_chart_flip (l : ATropicalPoint Γ) (k : E) (d : E × Bool) (hd : d.1 ≠ k) :
    (ATropicalPoint.ofCoord (l.chart (∅, [k])) : ATropicalPoint (Γ.flip k)).loopWeight d =
      l.loopWeight d :=
  loopWeight_chart_flips l [k] d d (flipHole_hole Γ k d hd)

end LoopWeights

section HoleLoops

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The lamination that consists of the loop of weight `2 * t` around the hole `h`: the
coordinate of an edge is `t` times the number of its sides that face the hole. -/
def holeLoop (h : Γ.Hole) (t : ℤ) : ATropicalPoint Γ :=
  .ofCoord fun e =>
    t * ((if Γ.hole (e, false) = h then 1 else 0) + if Γ.hole (e, true) = h then 1 else 0)

variable {Γ}

/-- The coordinate of the loop around a hole on the edge of an oriented edge, read from the two
sides of that oriented edge. -/
theorem holeLoop_coord_fst (h : Γ.Hole) (t : ℤ) (d : E × Bool) :
    (holeLoop Γ h t).coord d.1 =
      t * ((if Γ.hole d = h then 1 else 0) + if Γ.hole (otherEnd d) = h then 1 else 0) := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · show t * _ = t * _
    rw [add_comm]
    rfl

/-- The loop around the hole `h` passes once through every corner of `h` and through no other
corner. -/
theorem holeLoop_corner (h : Γ.Hole) (t : ℤ) (d : E × Bool) :
    (holeLoop Γ h t).corner d = if Γ.hole d = h then 2 * t else 0 := by
  unfold ATropicalPoint.corner
  rw [holeLoop_coord_fst, holeLoop_coord_fst, holeLoop_coord_fst, hole_left,
    ← hole_otherEnd_right Γ d, hole_otherEnd_left]
  split_ifs <;> ring

/-- The lamination `holeLoop Γ h t` has the loop of weight `2 * t` around the hole `h` and no
loop around any other hole. -/
theorem holeLoop_loopWeight (h : Γ.Hole) (t : ℤ) (d : E × Bool) :
    (holeLoop Γ h t).loopWeight d = if Γ.hole d = h then 2 * t else 0 := by
  obtain ⟨d', hd', h0⟩ := exists_bundle_eq_zero (holeLoop Γ h t) d
  have h1 := bundle_eq (holeLoop Γ h t) d'
  rw [h0, loopWeight_eq_of_hole_eq _ hd', holeLoop_corner, hd'] at h1
  push_cast at h1
  linarith

/-- The lamination `holeLoop Γ h t` has no other curve than the loop around `h`. -/
theorem holeLoop_strands (h : Γ.Hole) (t : ℤ) : (holeLoop Γ h t).strands = ∅ := by
  refine strands_eq_empty_of_bundle _ fun d => ?_
  have h1 := bundle_eq (holeLoop Γ h t) d
  rw [holeLoop_corner, holeLoop_loopWeight, sub_self] at h1
  exact_mod_cast h1

/-- **The canonical function of a loop around a hole**: for the loop of weight `2 * t` around
the hole `h` it is the `t`-th power of the product of the coordinates of the oriented edges of
the face path of `h`; an edge with the hole on both sides occurs twice. -/
theorem canonicalA_holeLoop (h : Γ.Hole) (t : ℤ) :
    canonicalA Γ (holeLoop Γ h t) =
      (∏ d ∈ Finset.univ.filter fun d : E × Bool => Γ.hole d = h, coord d.1) ^ t := by
  rw [canonicalA_of_strands_eq_empty _ (holeLoop_strands h t), Finset.prod_filter,
    Fintype.prod_prod_type, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool]
  show coord e ^ (t * _) = _
  by_cases h1 : Γ.hole (e, true) = h <;> by_cases h2 : Γ.hole (e, false) = h <;>
    simp [h1, h2, mul_zpow, zpow_mul, pow_two]

/-- **The involution of a hole turns the loop around the hole into the loop of the opposite
weight**: the coordinates of the loop of weight `2 * t` around `h` in the chart rescaled at `h`
are the coordinates of the loop of weight `- 2 * t` in the chart of `Γ`. -/
theorem holeLoop_chart (h : Γ.Hole) (t : ℤ) :
    (holeLoop Γ h t).chart ({h}, []) = (holeLoop Γ h (-t)).coord := by
  rw [ATropicalPoint.chart_eq]
  funext e
  show tropTwist Γ {h} (holeLoop Γ h t).coord e = _
  unfold tropTwist
  rw [tropHorocycle_eq_neg_loopWeight, tropHorocycle_eq_neg_loopWeight, holeLoop_loopWeight,
    holeLoop_loopWeight]
  simp only [Finset.mem_singleton]
  show t * _ + _ + _ = -t * _
  split_ifs <;> ring

/-- **The loop of the opposite weight has the inverse function.** The involution of a hole of
the `X`-space exchanges the two eigenvalues of the monodromy around the hole, which are inverse
to each other, and on the tropical points of the `A`-space it changes the sign of the weight of
the loop (`holeLoop_chart`): so the canonical function of a loop around a hole is fixed by the
choice of the eigenvalue on the framing line up to this symmetry. -/
theorem canonicalA_holeLoop_neg (h : Γ.Hole) (t : ℤ) :
    canonicalA Γ (holeLoop Γ h (-t)) = (canonicalA Γ (holeLoop Γ h t))⁻¹ := by
  rw [canonicalA_holeLoop, canonicalA_holeLoop, zpow_neg]

section FacePath

variable (Γ)

/-- The face path of the hole on the left of the oriented edge `d`: the oriented edges met from
`d` by turning left at every vertex, once around the hole. -/
noncomputable def facePath (d : E × Bool) : List (E × Bool) :=
  List.iterate Γ.left d (Function.minimalPeriod Γ.left d)

variable {Γ}

omit [DecidableEq E] in
/-- The face path returns to its first oriented edge after finitely many left turns. -/
theorem minimalPeriod_left_pos (d : E × Bool) : 0 < Function.minimalPeriod Γ.left d := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos Γ.left) ?_
  show (Γ.left)^[orderOf Γ.left] d = d
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

omit [DecidableEq E] in
/-- The oriented edges of the face path of a hole are the oriented edges that have the hole on
their left. -/
theorem mem_facePath (d d' : E × Bool) : d' ∈ facePath Γ d ↔ Γ.hole d' = Γ.hole d := by
  unfold facePath
  rw [List.mem_iterate, hole_eq_iff]
  constructor
  · rintro ⟨m, -, rfl⟩
    refine Equiv.Perm.SameCycle.symm ⟨m, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  · intro h
    obtain ⟨i, hi⟩ := h.symm.exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod Γ.left d, Nat.mod_lt _ (minimalPeriod_left_pos d), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, ← hi, Equiv.Perm.coe_pow]

omit [Fintype E] [DecidableEq E] in
/-- The face path of a hole runs along every oriented edge at most once. -/
theorem nodup_facePath (d : E × Bool) : (facePath Γ d).Nodup := by
  unfold facePath
  rw [← List.range_map_iterate]
  refine (List.nodup_range).map_on fun i hi j hj h => ?_
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (List.mem_range.1 hi)
    (List.mem_range.1 hj)).1 h

variable {K : Type*} [Field K]

omit [Fintype E] in
/-- The monodromy along a path that turns left at every vertex is upper triangular: the line of
the first basis vector is kept, with the eigenvalue `1`, and the other entry on the diagonal is
the product of the inverses of the coordinates of the edges of the path, the last one left
out. -/
theorem pathMatrix_iterate_left (x : E → K) (d : E × Bool) (n : ℕ) :
    pathMatrix Γ (xLeftStep x) (xRightStep x) (List.iterate Γ.left d (n + 1)) 1 0 = 0 ∧
    pathMatrix Γ (xLeftStep x) (xRightStep x) (List.iterate Γ.left d (n + 1)) 0 0 = 1 ∧
    pathMatrix Γ (xLeftStep x) (xRightStep x) (List.iterate Γ.left d (n + 1)) 1 1 =
      ((List.iterate Γ.left d n).map fun d' => (x d'.1)⁻¹).prod := by
  induction n generalizing d with
  | zero => simp [List.iterate, pathMatrix]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Γ.left d)
    have hM : pathMatrix Γ (xLeftStep x) (xRightStep x) (List.iterate Γ.left d (n + 1 + 1)) =
        xLeftStep x d * pathMatrix Γ (xLeftStep x) (xRightStep x)
          (List.iterate Γ.left (Γ.left d) (n + 1)) := by
      simp [List.iterate, pathMatrix]
    rw [hM]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, xLeftStep]
    simp [List.iterate]

/-- **The monodromy around a hole.** Along the face path of a hole, once around the hole, the
monodromy of the framed local system is upper triangular: it keeps the line of the first basis
vector, which is the framing line at the hole, with the eigenvalue `1`, and its other eigenvalue
is the inverse of the product of the coordinates of the oriented edges of the face path. -/
theorem loopMatrix_facePath (x : E → K) (d : E × Bool) :
    loopMatrix Γ (xLeftStep x) (xRightStep x) (facePath Γ d) 1 0 = 0 ∧
    loopMatrix Γ (xLeftStep x) (xRightStep x) (facePath Γ d) 0 0 = 1 ∧
    loopMatrix Γ (xLeftStep x) (xRightStep x) (facePath Γ d) 1 1 =
      (∏ d' ∈ Finset.univ.filter fun d' : E × Bool => Γ.hole d' = Γ.hole d, x d'.1)⁻¹ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (minimalPeriod_left_pos (Γ := Γ) d).ne'
  have hr : facePath Γ d ++ (facePath Γ d).take 1 = List.iterate Γ.left d (n + 1 + 1) := by
    have h1 : (Γ.left)^[n + 1] d = d := by
      rw [← hn]
      exact Function.iterate_minimalPeriod
    unfold facePath
    rw [hn, List.iterate_add Γ.left d (n + 1) 1, h1]
    simp [List.iterate]
  have hp : ((List.iterate Γ.left d (n + 1)).map fun d' => (x d'.1)⁻¹).prod =
      (∏ d' ∈ Finset.univ.filter fun d' : E × Bool => Γ.hole d' = Γ.hole d, x d'.1)⁻¹ := by
    have h2 : (Finset.univ.filter fun d' : E × Bool => Γ.hole d' = Γ.hole d) =
        (facePath Γ d).toFinset := by
      ext d'
      simp [mem_facePath]
    rw [h2, List.prod_toFinset _ (nodup_facePath d), List.prod_inv, List.map_map]
    unfold facePath
    rw [hn]
    rfl
  unfold loopMatrix
  rw [hr, ← hp]
  exact pathMatrix_iterate_left x d (n + 1)

/-- **The loop around a hole gives the eigenvalue of the monodromy on the framing line**, as in
Definition 12.4 of the source. Let `M` be the monodromy once around the hole on the left of `d`,
along its face path. It keeps the framing line, and `M 0 0 ^ 2 / M.det` is the square of its
eigenvalue on this line once `M` is divided by a square root of its determinant, so as to lie
in `SL₂`. The canonical function of the loop of weight `2 * t` around the hole is the `t`-th
power of this square. -/
theorem canonicalA_holeLoop_eq_eigenvalue (d : E × Bool) (t : ℤ) :
    canonicalA Γ (holeLoop Γ (Γ.hole d) t) =
      (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (facePath Γ d) 0 0 ^ 2 /
        (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (facePath Γ d)).det) ^ t := by
  obtain ⟨h1, h2, h3⟩ := loopMatrix_facePath (Γ := Γ)
    (coord : E → FractionRing (MvPolynomial E ℤ)) d
  rw [canonicalA_holeLoop, Matrix.det_fin_two, h1, h2, h3]
  simp

end FacePath

end HoleLoops

section Positivity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {K : Type*} [Field K]

/-- The product of the matrices of the steps of a path has its entries in every semiring that
contains the entries of the matrices of the steps. -/
theorem pathMatrix_mem (S : Subsemiring K) {stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K}
    (hL : ∀ d, stepL d ∈ S.matrix) (hR : ∀ d, stepR d ∈ S.matrix) (r : List (E × Bool)) :
    pathMatrix Γ stepL stepR r ∈ S.matrix := by
  induction r with
  | nil => exact one_mem _
  | cons d r ih =>
    cases r with
    | nil => exact one_mem _
    | cons d' r =>
      rw [pathMatrix]
      refine mul_mem ?_ ih
      split_ifs
      · exact hL d
      · exact hR d

omit [DecidableEq E] in
/-- A matrix with two rows and two columns whose four entries belong to a semiring. -/
theorem mem_matrix_of (S : Subsemiring K) {a b c d : K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) : !![a, b; c, d] ∈ S.matrix := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

omit [DecidableEq E] in
/-- The trace of a matrix with entries in a semiring belongs to the semiring. -/
theorem trace_mem (S : Subsemiring K) {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ S.matrix) :
    M.trace ∈ S :=
  sum_mem fun i _ => hM i i

omit [DecidableEq E] in
/-- The entries of the matrices of a left turn and of a right turn are `0`, `1` and inverses of
coordinates. -/
theorem xStep_mem (x : E → K) (d : E × Bool) :
    xLeftStep x d ∈ (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).matrix ∧
      xRightStep x d ∈
        (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).matrix := by
  have h : (x d.1)⁻¹ ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) :=
    Subsemiring.subset_closure (Or.inr ⟨d.1, rfl⟩)
  exact ⟨mem_matrix_of _ (one_mem _) (one_mem _) (zero_mem _) h,
    mem_matrix_of _ (one_mem _) (zero_mem _) h h⟩

variable [Fintype E] (l : ATropicalPoint Γ)

/-- The value of the canonical function of a tropical point is a sum of Laurent monomials in
the coordinates of the point at which it is taken. -/
theorem value_mem_closure (x : E → K) :
    l.value x ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) := by
  classical
  refine mul_mem (prod_mem fun e _ => zpow_mem_closure x e _) (prod_mem fun p hp => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
  have h : loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s ∈
      (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).matrix :=
    pow_mem (pathMatrix_mem Γ _ (fun d => (xStep_mem x d).1) (fun d => (xStep_mem x d).2) _) _
  exact trace_mem _ h

/-- **Theorem 12.2 of the source, statement 2, in the chart of the graph.** For every ribbon
graph and every tropical point of the `A`-space, the canonical function is a Laurent polynomial
with natural coefficients in the coordinates of the chart of the graph: a good positive Laurent
polynomial for the atlas that has this chart alone. -/
theorem canonicalA_mem_goodPositive :
    canonicalA Γ l ∈ goodPositive fun _ : Unit => xAtlas Γ [] := by
  unfold goodPositive
  split_ifs
  · rw [Subsemiring.mem_iInf]
    intro _
    exact value_mem_closure Γ l coord
  · exact Subsemiring.mem_top _

end Positivity

section Values

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {v : E → ℚ}

/-- The product of the matrices of the steps of a path, for matrices of rational functions and
for the matrices of their values. -/
theorem matrixValue_pathMatrix
    {stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial E ℤ))}
    {stepL' stepR' : E × Bool → Matrix (Fin 2) (Fin 2) ℚ}
    (hL : ∀ d, MatrixValue v (stepL d) (stepL' d)) (hR : ∀ d, MatrixValue v (stepR d) (stepR' d))
    (r : List (E × Bool)) :
    MatrixValue v (pathMatrix Γ stepL stepR r) (pathMatrix Γ stepL' stepR' r) := by
  induction r with
  | nil => exact MatrixValue.one
  | cons d r ih =>
    cases r with
    | nil => exact MatrixValue.one
    | cons d' r =>
      rw [pathMatrix, pathMatrix]
      refine MatrixValue.mul ?_ ih
      split_ifs
      · exact hL d
      · exact hR d

omit [DecidableEq E] in
/-- The matrices of a left turn and of a right turn at a point with positive coordinates. -/
theorem matrixValue_xStep (hv : ∀ e, 0 < v e) (d : E × Bool) :
    MatrixValue v (xLeftStep coord d) (xLeftStep v d) ∧
      MatrixValue v (xRightStep coord d) (xRightStep v d) := by
  have h : HasPositiveValue v (coord d.1)⁻¹ (v d.1)⁻¹ := (hasPositiveValue_X d.1 (hv d.1)).inv
  exact ⟨MatrixValue.of hasPositiveValue_one (Or.inr hasPositiveValue_one) (Or.inl ⟨rfl, rfl⟩) h,
    MatrixValue.of hasPositiveValue_one (Or.inl ⟨rfl, rfl⟩) (Or.inr h) h⟩

variable [Fintype E] (l : ATropicalPoint Γ)

/-- **The canonical function is defined and positive on the positive part of the `X`-space.**
At every point with positive rational coordinates in the chart of the graph, the rational
function `canonicalA Γ l` has a value, this value is given by the same products of matrices of
numbers, and it is positive. -/
theorem hasPositiveValue_canonicalA (hv : ∀ e, 0 < v e) :
    HasPositiveValue v (canonicalA Γ l) (l.value v) := by
  classical
  obtain ⟨u, hu, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => routeClass (l.route s)) (l.strands : Set ((E × Bool) × ℕ))
    (l.strands.image fun s => routeClass (l.route s)) (by
      rw [Finset.coe_image]
      exact Set.surjOn_image _ _)
  have hu' : u ⊆ l.strands := fun s hs => hu hs
  have e1 := fun dec => prod_image_pair dec (s := l.strands) (u := u)
    (fun s => routeClass (l.route s))
    (fun s => Matrix.trace
      (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (l.route s) ^ l.mult s))
    (fun a ha b hb hab => canonicalA_trace_eq_of_routeClass_eq l ha hb hab) hu' hinj himg
  have e2 := fun dec => prod_image_pair dec (s := l.strands) (u := u)
    (fun s => routeClass (l.route s))
    (fun s => Matrix.trace (loopMatrix Γ (xLeftStep v) (xRightStep v) (l.route s) ^ l.mult s))
    (fun a ha b hb hab => by
      obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l v (fun e => (hv e).ne') ha hb hab
      rw [h1]
      exact h2 _) hu' hinj himg
  unfold canonicalA ATropicalPoint.value
  rw [e1, e2]
  refine (HasPositiveValue.prod fun e _ => (hasPositiveValue_X e (hv e)).zpow _).mul
    (HasPositiveValue.prod fun s _ => ?_)
  exact ((matrixValue_pathMatrix Γ (fun d => (matrixValue_xStep hv d).1)
    (fun d => (matrixValue_xStep hv d).2) _).pow _).hasPositiveValue_trace

/-- The canonical function of a tropical point of the `A`-space is not zero. -/
theorem canonicalA_ne_zero : canonicalA Γ l ≠ 0 :=
  (hasPositiveValue_canonicalA Γ l (v := fun _ => 1) fun _ => one_pos).ne_zero

/-- The value of the canonical function at a point with positive rational coordinates is
positive. -/
theorem value_pos (hv : ∀ e, 0 < v e) : 0 < l.value v :=
  (hasPositiveValue_canonicalA Γ l hv).pos

end Values

section HighestTerm

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {K : Type*} [Field K]

/-- The element `f` is a polynomial with natural coefficients and constant term `1` in the
inverses of the coordinates `x`. -/
def IsOneAddLower (x : E → K) (f : K) : Prop :=
  ∃ p : MvPolynomial E ℕ, MvPolynomial.constantCoeff p = 1 ∧
    f = MvPolynomial.eval₂Hom (Nat.castRingHom K) (fun e => (x e)⁻¹) p

/-- The entries of the matrix `M` are polynomials with natural coefficients in the inverses of
the coordinates `x`, with the constant term `1` in the upper left corner and `0` in the lower
row. -/
def IsTopOne (x : E → K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ N : Matrix (Fin 2) (Fin 2) (MvPolynomial E ℕ),
    (∀ i j, M i j = MvPolynomial.eval₂Hom (Nat.castRingHom K) (fun e => (x e)⁻¹) (N i j)) ∧
      MvPolynomial.constantCoeff (N 0 0) = 1 ∧ MvPolynomial.constantCoeff (N 1 0) = 0 ∧
        MvPolynomial.constantCoeff (N 1 1) = 0

omit [DecidableEq E] in
/-- The product of two such matrices is such a matrix. -/
theorem IsTopOne.mul {x : E → K} {M M' : Matrix (Fin 2) (Fin 2) K} (h : IsTopOne x M)
    (h' : IsTopOne x M') : IsTopOne x (M * M') := by
  obtain ⟨N, hN, h00, h10, h11⟩ := h
  obtain ⟨N', hN', h00', h10', h11'⟩ := h'
  refine ⟨N * N', fun i j => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, map_add, map_mul,
      map_mul, hN, hN, hN', hN']
  · rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, h00, h00', h10', mul_zero,
      add_zero, mul_one]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, h10, h11, zero_mul,
      zero_mul, add_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, h10, h11, zero_mul,
      zero_mul, add_zero]

omit [DecidableEq E] in
/-- The positive powers of such a matrix are such matrices. -/
theorem IsTopOne.pow {x : E → K} {M : Matrix (Fin 2) (Fin 2) K} (h : IsTopOne x M) (n : ℕ) :
    IsTopOne x (M ^ (n + 1)) := by
  induction n with
  | zero => rwa [zero_add, pow_one]
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

omit [DecidableEq E] in
/-- The trace of such a matrix has the constant term `1`. -/
theorem IsTopOne.isOneAddLower_trace {x : E → K} {M : Matrix (Fin 2) (Fin 2) K}
    (h : IsTopOne x M) : IsOneAddLower x M.trace := by
  obtain ⟨N, hN, h00, -, h11⟩ := h
  refine ⟨N 0 0 + N 1 1, ?_, ?_⟩
  · rw [map_add, h00, h11, add_zero]
  · rw [Matrix.trace_fin_two, map_add, hN, hN]

omit [DecidableEq E] in
/-- The matrices of a left turn and of a right turn are such matrices. -/
theorem isTopOne_xStep (x : E → K) (d : E × Bool) :
    IsTopOne x (xLeftStep x d) ∧ IsTopOne x (xRightStep x d) := by
  refine ⟨⟨!![1, 1; 0, MvPolynomial.X d.1], fun i j => ?_, ?_, ?_, ?_⟩,
    ⟨!![1, 0; MvPolynomial.X d.1, MvPolynomial.X d.1], fun i j => ?_, ?_, ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [xLeftStep]
  · simp
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;> simp [xRightStep]
  · simp
  · simp
  · simp

/-- The product of the matrices of the steps of a path with at least one step. -/
theorem isTopOne_pathMatrix (x : E → K) (r : List (E × Bool)) (d d' : E × Bool) :
    IsTopOne x (pathMatrix Γ (xLeftStep x) (xRightStep x) (d :: d' :: r)) := by
  induction r generalizing d d' with
  | nil =>
    have h : pathMatrix Γ (xLeftStep x) (xRightStep x) [d'] = 1 := rfl
    rw [pathMatrix, h, mul_one]
    split_ifs
    · exact (isTopOne_xStep x d).1
    · exact (isTopOne_xStep x d).2
  | cons d'' r ih =>
    rw [pathMatrix]
    refine IsTopOne.mul ?_ (ih d' d'')
    split_ifs
    · exact (isTopOne_xStep x d).1
    · exact (isTopOne_xStep x d).2

omit [DecidableEq E] in
/-- The product of two polynomials with constant term `1` in the inverses of the coordinates. -/
theorem IsOneAddLower.mul {x : E → K} {f g : K} (hf : IsOneAddLower x f)
    (hg : IsOneAddLower x g) : IsOneAddLower x (f * g) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p * q, by rw [map_mul, hp, hq, mul_one], by rw [map_mul]⟩

variable [Fintype E] (l : ATropicalPoint Γ)

/-- The trace of the monodromy along a curve of the lamination, taken with its weight, is a
polynomial with natural coefficients and constant term `1` in the inverses of the coordinates. -/
theorem isOneAddLower_trace (x : E → K) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    IsOneAddLower x
      (Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)) := by
  obtain ⟨r, hr⟩ := route_eq_cons l hs
  have hm : l.mult s ≠ 0 := by
    unfold ATropicalPoint.mult
    exact Finset.card_ne_zero.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h : IsTopOne x (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s)) := by
    unfold loopMatrix
    rw [hr]
    cases r with
    | nil => exact isTopOne_pathMatrix Γ x [] _ _
    | cons d' r => exact isTopOne_pathMatrix Γ x _ _ _
  rw [hn]
  exact (h.pow n).isOneAddLower_trace

/-- The value of the canonical function is the monomial of the coordinates of the tropical point
times a polynomial with natural coefficients and constant term `1` in the inverses of the
coordinates. -/
theorem value_eq_monomial_mul (x : E → K) :
    ∃ f, IsOneAddLower x f ∧ l.value x = (∏ e, x e ^ l.coord e) * f := by
  classical
  refine ⟨_, ?_, rfl⟩
  refine Finset.prod_induction _ (IsOneAddLower x) (fun _ _ => IsOneAddLower.mul)
    ⟨1, map_one _, (map_one _).symm⟩ fun p hp => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
  exact isOneAddLower_trace Γ l x hs

/-- **Theorem 12.2 of the source, statement 1, the highest term.** For every ribbon graph and
every tropical point `l` of the `A`-space, the canonical function is the monomial
`∏ X_e ^ l.coord e` times a polynomial with natural coefficients and constant term `1` in the
inverses of the coordinates of the chart of the graph. -/
theorem canonicalA_eq_monomial_mul :
    ∃ p : MvPolynomial E ℕ, MvPolynomial.constantCoeff p = 1 ∧
      canonicalA Γ l = (∏ e, coord e ^ l.coord e) *
        MvPolynomial.eval₂Hom (Nat.castRingHom (FractionRing (MvPolynomial E ℤ)))
          (fun e => (coord e)⁻¹) p := by
  obtain ⟨f, ⟨p, hp, rfl⟩, h⟩ := value_eq_monomial_mul Γ l coord
  exact ⟨p, hp, h⟩

end HighestTerm

section Independence

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

omit [DecidableEq E] in
/-- The inverses of the variables of the field of rational functions are algebraically
independent. -/
theorem algebraicIndependent_inv_coord :
    AlgebraicIndependent ℤ fun e : E => (coord e : FractionRing (MvPolynomial E ℤ))⁻¹ :=
  algebraicIndependent_of_isPositiveIn fun e S hS _ _ _ hinv => by
    have h := hinv _ (hS e)
    rwa [inv_inv] at h

/-- **The canonical map `I_A` is injective.** For every ribbon graph the canonical functions of
the tropical points of the `A`-space are linearly independent over the integers. In a
combination of them, take a point whose sum of coordinates is the largest: its highest term,
the monomial of its coordinates, occurs in the canonical function of no other point of the
combination, so its coefficient is zero. -/
theorem linearIndependent_canonicalA : LinearIndependent ℤ (canonicalA Γ) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  have hS : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  choose P hP0 hP using fun l : ATropicalPoint Γ => canonicalA_eq_monomial_mul Γ l
  let M : E → ℤ := fun e => ∑ l ∈ c.support, |l.coord e|
  have hMle : ∀ l ∈ c.support, ∀ e, l.coord e ≤ M e := fun l hl e =>
    le_trans (le_abs_self _) (Finset.single_le_sum (fun i _ => abs_nonneg (i.coord e)) hl)
  let δ : ATropicalPoint Γ → E →₀ ℕ := fun l =>
    Finsupp.equivFunOnFinite.symm fun e => (M e - l.coord e).toNat
  have hδ : ∀ l e, δ l e = (M e - l.coord e).toNat := fun l e => rfl
  let φ : MvPolynomial E ℤ →ₐ[ℤ] FractionRing (MvPolynomial E ℤ) :=
    MvPolynomial.aeval fun e : E => (coord e : FractionRing (MvPolynomial E ℤ))⁻¹
  have hφ : Function.Injective φ := algebraicIndependent_inv_coord
  have key : ∀ l ∈ c.support,
      (∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ (-M e)) * canonicalA Γ l =
        φ (MvPolynomial.monomial (δ l) 1 * MvPolynomial.map (Nat.castRingHom ℤ) (P l)) := by
    intro l hl
    have h1 : φ (MvPolynomial.map (Nat.castRingHom ℤ) (P l)) =
        MvPolynomial.eval₂Hom (Nat.castRingHom (FractionRing (MvPolynomial E ℤ)))
          (fun e => (coord e)⁻¹) (P l) := by
      simp only [φ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.coe_eval₂Hom]
      congr 1
      exact RingHom.ext fun n => by simp
    have h2 : φ (MvPolynomial.monomial (δ l) 1) =
        ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ (-M e) * coord e ^ l.coord e := by
      simp only [φ, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [hδ, ← zpow_add₀ (coord_ne_zero e), inv_pow, ← zpow_natCast, ← zpow_neg,
        Int.toNat_of_nonneg (sub_nonneg.2 (hMle l hl e))]
      congr 1
      ring
    rw [map_mul, h1, h2, hP l, Finset.prod_mul_distrib]
    ring
  have hsum : ∑ l ∈ c.support, MvPolynomial.C (c l) *
      (MvPolynomial.monomial (δ l) 1 * MvPolynomial.map (Nat.castRingHom ℤ) (P l)) = 0 := by
    apply hφ
    have h1 : (∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ (-M e)) *
        Finsupp.linearCombination ℤ (canonicalA Γ) c = 0 := by
      rw [hc, mul_zero]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum] at h1
    rw [map_zero, map_sum, ← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, ← key l hl, zsmul_eq_mul]
    simp only [eq_intCast, map_intCast]
    ring
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image c.support (fun l => ∑ e, l.coord e) hS
  have hcoeff := congrArg (MvPolynomial.coeff (δ l₀)) hsum
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single l₀] at hcoeff
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul', if_pos le_rfl, tsub_self,
      one_mul, ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map, hP0, map_one,
      mul_one] at hcoeff
    exact Finsupp.mem_support_iff.1 hl₀ hcoeff
  · intro l hl hne'
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul', if_neg, mul_zero]
    intro hle
    apply hne'
    have h1 : ∀ e, l₀.coord e ≤ l.coord e := by
      intro e
      have h2 := hle e
      rw [hδ, hδ] at h2
      have h3 := hMle l hl e
      have h4 := hMle l₀ hl₀ e
      omega
    have h2 := hmax l hl
    have h3 : ∑ e, (l.coord e - l₀.coord e) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h4 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h1 e
      omega
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sub_nonneg.2 (h1 e)).1 h3
    refine (coord_bijective (Γ := Γ)).1 (funext fun e => ?_)
    have h6 := h5 e (Finset.mem_univ e)
    omega
  · intro h
    exact absurd hl₀ h

/-- The canonical functions of the tropical points of the `A`-space are linearly independent
with natural coefficients as well: the map `I_A⁺` of the source is injective. -/
theorem linearIndependent_nat_canonicalA : LinearIndependent ℕ (canonicalA Γ) :=
  (linearIndependent_canonicalA Γ).restrict_scalars fun a b h => by
    simpa using h

/-- Different tropical points of the `A`-space have different canonical functions. -/
theorem canonicalA_injective : Function.Injective (canonicalA Γ) :=
  (linearIndependent_canonicalA Γ).injective

end Independence

section FlipStrands

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The tropical point `l` in the chart of the graph flipped at the edge `k`: the tropical point
of the flipped graph whose coordinates are those of `l` changed by the tropical flip. -/
def flipped (l : ATropicalPoint Γ) (k : E) : ATropicalPoint (Γ.flip k) :=
  .ofCoord (tropAFlip Γ k l.coord)

/-- The coordinates of the flipped point are the coordinates of the point in the chart reached
by the flip. -/
theorem flipped_coord (l : ATropicalPoint Γ) (k : E) :
    (flipped l k).coord = l.chart (∅, [k]) := by
  have h := chart_concat l ∅ [] k
  rw [chart_empty_nil] at h
  exact h.symm

/-- The loop around the hole on the left of an oriented edge other than the flipped one has the
same weight in the flipped chart. -/
theorem loopWeight_flipped (l : ATropicalPoint Γ) (k : E) (d : E × Bool) (hd : d.1 ≠ k) :
    (flipped l k).loopWeight d = l.loopWeight d := by
  have h := loopWeight_chart_flip l k d hd
  rwa [← flipped_coord] at h

/-- The same number of strands runs along an edge other than the flipped one in the flipped
chart. -/
theorem width_flipped (l : ATropicalPoint Γ) (k : E) (d : E × Bool) (hd : d.1 ≠ k) :
    (flipped l k).width d = l.width d := by
  have h1 := width_add_loopWeight l d
  have h2 := width_add_loopWeight (flipped l k) d
  have hd' : (otherEnd d).1 ≠ k := hd
  rw [loopWeight_flipped l k d hd, loopWeight_flipped l k _ hd'] at h2
  have h3 : (flipped l k).coord d.1 = l.coord d.1 := tropAFlip_of_ne Γ k l.coord d.1 hd
  rw [h3] at h2
  exact_mod_cast (by linarith : ((flipped l k).width d : ℤ) = l.width d)

/-- The strands along the edges other than the flipped one are the same in the flipped chart. -/
theorem mem_strands_flipped (l : ATropicalPoint Γ) (k : E) (s : (E × Bool) × ℕ)
    (hs : s.1.1 ≠ k) : s ∈ (flipped l k).strands ↔ s ∈ l.strands := by
  rw [mem_strands, mem_strands, width_flipped l k s.1 hs]

/-- The strand at which the curve through the strand `s` next runs along an edge other than `k`:
the strand that follows `s`, or the one after it when that one runs along `k`. -/
def nextOff (l : ATropicalPoint Γ) (k : E) (s : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  if (l.next s).1.1 = k then l.next (l.next s) else l.next s

/-- The oriented edges along which the curve through the strand `s` runs from `s` to
`nextOff l k s`, both included: two of them, or three when the curve runs along `k` in
between. -/
def passDarts (l : ATropicalPoint Γ) (k : E) (s : (E × Bool) × ℕ) : List (E × Bool) :=
  if (l.next s).1.1 = k then [s.1, (l.next s).1, (l.next (l.next s)).1] else [s.1, (l.next s).1]

omit [Fintype E] in
/-- The paths before and after the flip of the edge `k` that correspond to each other. Let the
ends at the two vertices of `k` be `(k, false), p, q` and `(k, true), r, s` counterclockwise.
`FlipPass Γ k d e ρ ρ'` says that `ρ` is a path of `Γ` and `ρ'` a path of `Γ.flip k` from the
oriented edge `d`, not along `k`, to the oriented edge `e`, of this kind: either `d` arrives at
one of the four ends `p, q, r, s` and `e` is another of them, and the paths run along `k` in
between, or not, as listed; or `d` arrives at another vertex, and both paths are the turn from
`d` to `e`. -/
inductive FlipPass (Γ : TrivalentRibbonGraph E) (k : E) :
    E × Bool → E × Bool → List (E × Bool) → List (E × Bool) → Prop
  | away (d e : E × Bool) (hd : d.1 ≠ k) (hp : otherEnd d ≠ Γ.rot (k, false))
      (hq : otherEnd d ≠ Γ.rot (Γ.rot (k, false))) (hr : otherEnd d ≠ Γ.rot (k, true))
      (hs : otherEnd d ≠ Γ.rot (Γ.rot (k, true))) (he : e = Γ.left d ∨ e = Γ.right d) :
      FlipPass Γ k d e [d, e] [d, e]
  | pq (d : E × Bool) (h : otherEnd d = Γ.rot (k, false)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, false))) [d, Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))]
  | ps (d : E × Bool) (h : otherEnd d = Γ.rot (k, false)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, true))) [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, Γ.rot (Γ.rot (k, true))]
  | pr (d : E × Bool) (h : otherEnd d = Γ.rot (k, false)) :
      FlipPass Γ k d (Γ.rot (k, true)) [d, (k, false), Γ.rot (k, true)]
        [d, (k, true), Γ.rot (k, true)]
  | qp (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, false))) :
      FlipPass Γ k d (Γ.rot (k, false)) [d, Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)]
  | qs (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, false))) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, true))) [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))]
  | qr (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, false))) :
      FlipPass Γ k d (Γ.rot (k, true)) [d, (k, false), Γ.rot (k, true)] [d, Γ.rot (k, true)]
  | rs (d : E × Bool) (h : otherEnd d = Γ.rot (k, true)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, true))) [d, Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))]
  | rq (d : E × Bool) (h : otherEnd d = Γ.rot (k, true)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, false))) [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, Γ.rot (Γ.rot (k, false))]
  | rp (d : E × Bool) (h : otherEnd d = Γ.rot (k, true)) :
      FlipPass Γ k d (Γ.rot (k, false)) [d, (k, true), Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)]
  | sr (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, true))) :
      FlipPass Γ k d (Γ.rot (k, true)) [d, Γ.rot (k, true)] [d, (k, true), Γ.rot (k, true)]
  | sq (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, true))) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, false))) [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))]
  | sp (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, true))) :
      FlipPass Γ k d (Γ.rot (k, false)) [d, (k, true), Γ.rot (k, false)] [d, Γ.rot (k, false)]

omit [Fintype E] [DecidableEq E] in
/-- The turns of an oriented edge that arrives at the edge end `y`, which lies between the ends
`x` and `z` at its vertex: the left turn leads to `x` and the right turn to `z`. -/
theorem left_right_of_rot (Γ : TrivalentRibbonGraph E) {x y z : E × Bool} (hx : Γ.rot x = y)
    (hz : Γ.rot y = z) : Γ.left (otherEnd y) = x ∧ Γ.right (otherEnd y) = z := by
  refine ⟨(left_eq_iff Γ _ _).2 ?_, ?_⟩
  · rw [hx, otherEnd_otherEnd]
  · rw [right_apply, otherEnd_otherEnd, hz]

/-- The number of strands that arrive at the edge end `y` and turn left, to the end `x` before
`y` at the vertex, as an integer: the coordinates of the edges of `y` and `x`, minus the
coordinate of the third edge at the vertex and the weight of the loop on the left of `x`. -/
theorem bundle_of_rot (l : ATropicalPoint Γ) {x y z : E × Bool} (hx : Γ.rot x = y)
    (hz : Γ.rot y = z) :
    (l.bundle (otherEnd y) : ℤ) =
      l.coord y.1 + l.coord x.1 - l.coord z.1 - l.loopWeight x := by
  obtain ⟨h1, h2⟩ := left_right_of_rot Γ hx hz
  have h3 := bundle_eq l (otherEnd y)
  have h4 : l.loopWeight x = l.loopWeight (otherEnd y) := by
    rw [← h1]
    exact loopWeight_eq_of_hole_eq l (hole_left Γ _)
  rw [h3, h4]
  unfold ATropicalPoint.corner
  rw [h1, h2]
  rfl

/-- The strands along an edge, counted at its end `y`: those that arrive at `y` and turn left,
and those that arrive at the next end of the vertex and turn left. -/
theorem width_eq_bundle_add_bundle (l : ATropicalPoint Γ) (y : E × Bool) :
    l.width y = l.bundle (otherEnd y) + l.bundle (otherEnd (Γ.rot y)) := by
  rw [← width_otherEnd]
  unfold ATropicalPoint.width
  rw [right_apply, otherEnd_otherEnd]

/-- The strand that follows a strand arriving at the edge end `y`, which lies between the ends
`x` and `z` at its vertex. -/
theorem next_of_rot (l : ATropicalPoint Γ) {x y z : E × Bool} (hx : Γ.rot x = y)
    (hz : Γ.rot y = z) (j : ℕ) :
    l.next (otherEnd y, j) =
      if j < l.bundle (otherEnd y) then (x, j) else (z, l.width z + j - l.width y) := by
  obtain ⟨h1, h2⟩ := left_right_of_rot Γ hx hz
  unfold ATropicalPoint.next
  simp only [h1, h2, width_otherEnd]

/-- The next strand off the edge `k` and the path to it, when the strand that follows is not
along `k`. -/
theorem nextOff_of_ne (l : ATropicalPoint Γ) (k : E) {s x : (E × Bool) × ℕ}
    (h : l.next s = x) (hx : x.1.1 ≠ k) :
    nextOff l k s = x ∧ passDarts l k s = [s.1, x.1] := by
  subst h
  exact ⟨if_neg hx, if_neg hx⟩

/-- The next strand off the edge `k` and the path to it, when the strand that follows is along
`k`. -/
theorem nextOff_of_eq (l : ATropicalPoint Γ) (k : E) {s x y : (E × Bool) × ℕ}
    (h : l.next s = x) (hx : x.1.1 = k) (hy : l.next x = y) :
    nextOff l k s = y ∧ passDarts l k s = [s.1, x.1, y.1] := by
  subst h hy
  exact ⟨if_pos hx, if_pos hx⟩

omit [Fintype E] in
/-- The vertices of the flipped graph, read from either end `u` of the flipped edge: with the
ends `u, p, q` and `otherEnd u, r, s` at the two vertices of the edge, the flipped graph has
the vertices `u, q, r` and `otherEnd u, s, p`. -/
theorem flip_rot_of_fst_eq (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    (u : E × Bool) (hu : u.1 = k) :
    (Γ.flip k).rot u = Γ.rot (Γ.rot u) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot u)) = Γ.rot (otherEnd u) ∧
    (Γ.flip k).rot (Γ.rot (otherEnd u)) = u ∧
    (Γ.flip k).rot (otherEnd u) = Γ.rot (Γ.rot (otherEnd u)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (otherEnd u))) = Γ.rot u ∧
    (Γ.flip k).rot (Γ.rot u) = otherEnd u := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ e h
  cases b
  · exact ⟨f1, f2, f3, f4, f5, f6⟩
  · exact ⟨f4, f5, f6, f1, f2, f3⟩

omit [Fintype E] [DecidableEq E] in
/-- The four other ends at the two vertices of an edge that is not a loop, read from either end
`u` of the edge, are ends of other edges. -/
theorem fst_ne_of_fst_eq (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    (u : E × Bool) (hu : u.1 = k) :
    (Γ.rot u).1 ≠ k ∧ (Γ.rot (Γ.rot u)).1 ≠ k ∧ (Γ.rot (otherEnd u)).1 ≠ k ∧
      (Γ.rot (Γ.rot (otherEnd u))).1 ≠ k := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  obtain ⟨h1, h2, h3, h4⟩ := fst_ne_of_not_isLoop Γ e h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h4, h1, h2⟩

/-- The coordinate of the flipped edge in the flipped chart, read from either end `u` of the
edge: with the old coordinate it adds up to the greater of the two sums of the coordinates of
opposite sides of the quadrilateral. -/
theorem flipped_coord_add (l : ATropicalPoint Γ) (k : E) (h : ¬ Γ.IsLoop k) (u : E × Bool)
    (hu : u.1 = k) :
    (flipped l k).coord k + l.coord k =
      max (l.coord (Γ.rot u).1 + l.coord (Γ.rot (otherEnd u)).1)
        (l.coord (Γ.rot (Γ.rot u)).1 + l.coord (Γ.rot (Γ.rot (otherEnd u))).1) := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  have h0 : (flipped l e).coord e = _ := tropAFlip_self Γ e h l.coord
  cases b
  · change _ = max (l.coord (Γ.rot (e, false)).1 + l.coord (Γ.rot (e, true)).1)
      (l.coord (Γ.rot (Γ.rot (e, false))).1 + l.coord (Γ.rot (Γ.rot (e, true))).1)
    omega
  · change _ = max (l.coord (Γ.rot (e, true)).1 + l.coord (Γ.rot (e, false)).1)
      (l.coord (Γ.rot (Γ.rot (e, true))).1 + l.coord (Γ.rot (Γ.rot (e, false))).1)
    omega

/-- The coordinates of the edges other than the flipped one are the same in the flipped
chart. -/
theorem flipped_coord_of_ne (l : ATropicalPoint Γ) (k : E) (e : E) (he : e ≠ k) :
    (flipped l k).coord e = l.coord e :=
  tropAFlip_of_ne Γ k l.coord e he

/-- The curves near a flipped edge, at one of its two vertices: if `Γ` has the vertices
`u, p, q` and `v, r, t` at the ends `u` and `v` of the edge `k`, if `Γ'` has the vertices
`u, q, r` and `v, t, p`, and if `l'` is a tropical point of `Γ'` with the coordinates and the
loop weights of `l` off `k` and the flipped coordinate on `k`, then a position on the edge
arriving at `p`, and one on the edge arriving at `q`, comes to the same next position off `k`
for `l` and for `l'`, along paths of one of three kinds each, so that every property `C` of the
last oriented edge and the two paths that holds for the three kinds holds for them. -/
theorem flipPass_of_rot {Γ' : TrivalentRibbonGraph E} (l : ATropicalPoint Γ)
    (l' : ATropicalPoint Γ') (k : E) {u v p q r t : E × Bool} (hu : u.1 = k)
    (hv : otherEnd u = v) (hp : p.1 ≠ k) (hq : q.1 ≠ k) (hr : r.1 ≠ k) (ht : t.1 ≠ k)
    (r1 : Γ.rot u = p) (r2 : Γ.rot p = q) (r3 : Γ.rot q = u)
    (r4 : Γ.rot v = r) (r5 : Γ.rot r = t) (r6 : Γ.rot t = v)
    (f1 : Γ'.rot u = q) (f2 : Γ'.rot q = r) (f3 : Γ'.rot r = u)
    (f4 : Γ'.rot v = t) (f5 : Γ'.rot t = p) (f6 : Γ'.rot p = v)
    (ha : ∀ e, e ≠ k → l'.coord e = l.coord e)
    (hA : l'.coord k + l.coord k =
      max (l.coord p.1 + l.coord r.1) (l.coord q.1 + l.coord t.1))
    (hw : ∀ d : E × Bool, d.1 ≠ k → l'.loopWeight d = l.loopWeight d) (j : ℕ) :
    (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
      C t [otherEnd p, u, t] [otherEnd p, t] → C r [otherEnd p, u, r] [otherEnd p, v, r] →
      C q [otherEnd p, q] [otherEnd p, v, q] →
      C (nextOff l k (otherEnd p, j)).1 (passDarts l k (otherEnd p, j))
          (passDarts l' k (otherEnd p, j)) ∧
        nextOff l' k (otherEnd p, j) = nextOff l k (otherEnd p, j)) ∧
    (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
      C p [otherEnd q, p] [otherEnd q, u, p] → C t [otherEnd q, u, t] [otherEnd q, u, t] →
      C r [otherEnd q, u, r] [otherEnd q, r] →
      C (nextOff l k (otherEnd q, j)).1 (passDarts l k (otherEnd q, j))
          (passDarts l' k (otherEnd q, j)) ∧
        nextOff l' k (otherEnd q, j) = nextOff l k (otherEnd q, j)) := by
  have hvk : v.1 = k := by
    rw [← hv]
    exact hu
  have ov : otherEnd v = u := by rw [← hv, otherEnd_otherEnd]
  -- the loops around the four holes at the edge
  have w1 : l.loopWeight u = l.loopWeight t := by
    have h := loopWeight_eq_of_hole_eq l (hole_left Γ u)
    rw [← ov, (left_right_of_rot Γ r6 r4).1, ov] at h
    exact h.symm
  have w3 : l.loopWeight v = l.loopWeight q := by
    have h := loopWeight_eq_of_hole_eq l (hole_left Γ v)
    rw [← hv, (left_right_of_rot Γ r3 r1).1, hv] at h
    exact h.symm
  have w2 : l'.loopWeight u = l.loopWeight p := by
    have h := loopWeight_eq_of_hole_eq l' (hole_left Γ' u)
    rw [← ov, (left_right_of_rot Γ' f6 f4).1, ov, hw p hp] at h
    exact h.symm
  have w4 : l'.loopWeight v = l.loopWeight r := by
    have h := loopWeight_eq_of_hole_eq l' (hole_left Γ' v)
    rw [← hv, (left_right_of_rot Γ' f3 f1).1, hv, hw r hr] at h
    exact h.symm
  -- the numbers of strands through the six corners, before and after
  have b1 := bundle_of_rot l r1 r2
  have b2 := bundle_of_rot l r2 r3
  have b3 := bundle_of_rot l r3 r1
  have b4 := bundle_of_rot l r4 r5
  have b5 := bundle_of_rot l r5 r6
  have b6 := bundle_of_rot l r6 r4
  have c1 := bundle_of_rot l' f1 f2
  have c2 := bundle_of_rot l' f2 f3
  have c3 := bundle_of_rot l' f3 f1
  have c4 := bundle_of_rot l' f4 f5
  have c5 := bundle_of_rot l' f5 f6
  have c6 := bundle_of_rot l' f6 f4
  rw [hu, w1] at b1
  rw [hu] at b2
  rw [hv, hu] at b3
  rw [hvk, w3] at b4
  rw [hvk] at b5
  rw [ov, hvk] at b6
  rw [ha _ hq, ha _ hr, hu, w2] at c1
  rw [ha _ hq, ha _ hr, hu, hw q hq] at c2
  rw [hv, ha _ hq, ha _ hr, hu, hw r hr] at c3
  rw [ha _ hp, ha _ ht, hvk, w4] at c4
  rw [ha _ hp, ha _ ht, hvk, hw t ht] at c5
  rw [ov, ha _ hp, ha _ ht, hvk, hw p hp] at c6
  -- the numbers of strands along the edges
  have dp := width_eq_bundle_add_bundle l p
  have dq := width_eq_bundle_add_bundle l q
  have du := width_eq_bundle_add_bundle l u
  have dr := width_eq_bundle_add_bundle l r
  have dt := width_eq_bundle_add_bundle l t
  have dv := width_eq_bundle_add_bundle l v
  have dp' := width_eq_bundle_add_bundle l' p
  have dq' := width_eq_bundle_add_bundle l' q
  have du' := width_eq_bundle_add_bundle l' u
  have dr' := width_eq_bundle_add_bundle l' r
  have dt' := width_eq_bundle_add_bundle l' t
  have dv' := width_eq_bundle_add_bundle l' v
  rw [r2] at dp
  rw [r3, hv] at dq
  rw [r1, hv] at du
  rw [r5] at dr
  rw [r6, ov] at dt
  rw [r4, ov] at dv
  rw [f6, ov] at dp'
  rw [f2] at dq'
  rw [f1, hv] at du'
  rw [f3, hv] at dr'
  rw [f5] at dt'
  rw [f4, ov] at dv'
  -- the strands that follow the strands along `k`
  have nu : ∀ i, l.next (u, i) =
      if i < l.bundle u then (t, i) else (r, l.width r + i - l.width v) := by
    intro i
    have h := next_of_rot l r6 r4 i
    rwa [ov] at h
  have nu' : ∀ i, l'.next (u, i) =
      if i < l'.bundle u then (p, i) else (t, l'.width t + i - l'.width v) := by
    intro i
    have h := next_of_rot l' f6 f4 i
    rwa [ov] at h
  have nv' : ∀ i, l'.next (v, i) =
      if i < l'.bundle v then (r, i) else (q, l'.width q + i - l'.width u) := by
    intro i
    have h := next_of_rot l' f3 f1 i
    rwa [hv] at h
  have np := next_of_rot l r1 r2 j
  have np' := next_of_rot l' f5 f6 j
  have nq := next_of_rot l r2 r3 j
  have nq' := next_of_rot l' f1 f2 j
  -- from here on only the arithmetic matters
  clear w1 w2 w3 w4 ha hw
  generalize l.width p = dP, l.width q = dQ, l.width u = dU at *
  generalize l.width r = dR, l.width t = dT, l.width v = dV at *
  generalize l'.width p = dP', l'.width q = dQ', l'.width u = dU' at *
  generalize l'.width r = dR', l'.width t = dT', l'.width v = dV' at *
  generalize l.bundle (otherEnd p) = bP, l.bundle (otherEnd q) = bQ, l.bundle u = bU at *
  generalize l.bundle (otherEnd r) = bR, l.bundle (otherEnd t) = bT, l.bundle v = bV at *
  generalize l'.bundle (otherEnd p) = bP', l'.bundle (otherEnd q) = bQ', l'.bundle u = bU' at *
  generalize l'.bundle (otherEnd r) = bR', l'.bundle (otherEnd t) = bT', l'.bundle v = bV' at *
  generalize l.loopWeight t = W1, l.loopWeight p = W2 at *
  generalize l.loopWeight q = W3, l.loopWeight r = W4 at *
  generalize l.coord p.1 = aP, l.coord q.1 = aQ, l.coord r.1 = aR, l.coord t.1 = aT at *
  generalize l.coord k = aK, l'.coord k = aK' at *
  refine ⟨fun C hCt hCr hCq => ?_, fun C hCp hCt hCr => ?_⟩
  · have n1 := np
    have n1' := np'
    by_cases h1 : j < bP
    · rw [if_pos h1] at n1
      have n2 := nu j
      by_cases h2 : j < bU
      · rw [if_pos h2] at n2
        have h3 : j < bP' := by omega
        rw [if_pos h3] at n1'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_ne l' k n1' ht
        rw [e1, e2, e1', e2']
        exact ⟨hCt, rfl⟩
      · rw [if_neg h2] at n2
        have h3 : ¬ j < bP' := by omega
        rw [if_neg h3] at n1'
        have n2' := nv' (dV' + j - dP')
        have h4 : dV' + j - dP' < bV' := by omega
        rw [if_pos h4] at n2'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hvk n2'
        rw [e1, e2, e1', e2']
        have h5 : dV' + j - dP' = dR + j - dV := by omega
        exact ⟨hCr, congrArg (Prod.mk r) h5⟩
    · rw [if_neg h1] at n1
      have h3 : ¬ j < bP' := by omega
      rw [if_neg h3] at n1'
      have n2' := nv' (dV' + j - dP')
      have h4 : ¬ dV' + j - dP' < bV' := by omega
      rw [if_neg h4] at n2'
      obtain ⟨e1, e2⟩ := nextOff_of_ne l k n1 hq
      obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hvk n2'
      rw [e1, e2, e1', e2']
      have h5 : dQ' + (dV' + j - dP') - dU' =
          dQ + j - dP := by omega
      exact ⟨hCq, congrArg (Prod.mk q) h5⟩
  · have n1 := nq
    have n1' := nq'
    by_cases h1 : j < bQ
    · rw [if_pos h1] at n1
      have h3 : j < bQ' := by omega
      rw [if_pos h3] at n1'
      have n2' := nu' j
      have h4 : j < bU' := by omega
      rw [if_pos h4] at n2'
      obtain ⟨e1, e2⟩ := nextOff_of_ne l k n1 hp
      obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hu n2'
      rw [e1, e2, e1', e2']
      exact ⟨hCp, rfl⟩
    · rw [if_neg h1] at n1
      have n2 := nu (dU + j - dQ)
      by_cases h2 : dU + j - dQ < bU
      · rw [if_pos h2] at n2
        have h3 : j < bQ' := by omega
        rw [if_pos h3] at n1'
        have n2' := nu' j
        have h4 : ¬ j < bU' := by omega
        rw [if_neg h4] at n2'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hu n2'
        rw [e1, e2, e1', e2']
        have h5 : dT' + j - dV' = dU + j - dQ := by omega
        exact ⟨hCt, congrArg (Prod.mk t) h5⟩
      · rw [if_neg h2] at n2
        have h3 : ¬ j < bQ' := by omega
        rw [if_neg h3] at n1'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_ne l' k n1' hr
        rw [e1, e2, e1', e2']
        have h5 : dR' + j - dQ' =
            dR + (dU + j - dQ) - dV := by omega
        exact ⟨hCr, congrArg (Prod.mk r) h5⟩

/-- The curves of a tropical point are the same in the flipped chart, for every position along
an edge other than the flipped one: the statement of `flipPass_passDarts` without the
hypothesis that the position is that of a strand, which is not needed. -/
theorem flipPass_passDarts_of_fst_ne (l : ATropicalPoint Γ) (k : E) (hk : ¬ Γ.IsLoop k)
    {s : (E × Bool) × ℕ} (hsk : s.1.1 ≠ k) :
    FlipPass Γ k s.1 (nextOff l k s).1 (passDarts l k s) (passDarts (flipped l k) k s) ∧
      nextOff (flipped l k) k s = nextOff l k s := by
  obtain ⟨d, j⟩ := s
  change d.1 ≠ k at hsk
  have key : ∀ u : E × Bool, u.1 = k →
      (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
        C (Γ.rot (Γ.rot (otherEnd u)))
          [otherEnd (Γ.rot u), u, Γ.rot (Γ.rot (otherEnd u))]
          [otherEnd (Γ.rot u), Γ.rot (Γ.rot (otherEnd u))] →
        C (Γ.rot (otherEnd u)) [otherEnd (Γ.rot u), u, Γ.rot (otherEnd u)]
          [otherEnd (Γ.rot u), otherEnd u, Γ.rot (otherEnd u)] →
        C (Γ.rot (Γ.rot u)) [otherEnd (Γ.rot u), Γ.rot (Γ.rot u)]
          [otherEnd (Γ.rot u), otherEnd u, Γ.rot (Γ.rot u)] →
        C (nextOff l k (otherEnd (Γ.rot u), j)).1 (passDarts l k (otherEnd (Γ.rot u), j))
            (passDarts (flipped l k) k (otherEnd (Γ.rot u), j)) ∧
          nextOff (flipped l k) k (otherEnd (Γ.rot u), j) =
            nextOff l k (otherEnd (Γ.rot u), j)) ∧
      (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
        C (Γ.rot u) [otherEnd (Γ.rot (Γ.rot u)), Γ.rot u]
          [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot u] →
        C (Γ.rot (Γ.rot (otherEnd u)))
          [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))]
          [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))] →
        C (Γ.rot (otherEnd u)) [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (otherEnd u)]
          [otherEnd (Γ.rot (Γ.rot u)), Γ.rot (otherEnd u)] →
        C (nextOff l k (otherEnd (Γ.rot (Γ.rot u)), j)).1
            (passDarts l k (otherEnd (Γ.rot (Γ.rot u)), j))
            (passDarts (flipped l k) k (otherEnd (Γ.rot (Γ.rot u)), j)) ∧
          nextOff (flipped l k) k (otherEnd (Γ.rot (Γ.rot u)), j) =
            nextOff l k (otherEnd (Γ.rot (Γ.rot u)), j)) := by
    intro u hu
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := flip_rot_of_fst_eq Γ k hk u hu
    obtain ⟨hp, hq, hr, ht⟩ := fst_ne_of_fst_eq Γ k hk u hu
    exact flipPass_of_rot l (flipped l k) k hu rfl hp hq hr ht rfl rfl (Γ.rot_rot_rot u) rfl
      rfl (Γ.rot_rot_rot _) g1 g2 g3 g4 g5 g6 (flipped_coord_of_ne l k)
      (flipped_coord_add l k hk u hu) (loopWeight_flipped l k) j
  have hd : ∀ y : E × Bool, otherEnd d = y → d = otherEnd y := by
    rintro y rfl
    exact (otherEnd_otherEnd d).symm
  by_cases h1 : otherEnd d = Γ.rot (k, false)
  · obtain rfl := hd _ h1
    exact (key (k, false) rfl).1 (FlipPass Γ k _) (FlipPass.ps _ h1) (FlipPass.pr _ h1)
      (FlipPass.pq _ h1)
  by_cases h2 : otherEnd d = Γ.rot (Γ.rot (k, false))
  · obtain rfl := hd _ h2
    exact (key (k, false) rfl).2 (FlipPass Γ k _) (FlipPass.qp _ h2) (FlipPass.qs _ h2)
      (FlipPass.qr _ h2)
  by_cases h3 : otherEnd d = Γ.rot (k, true)
  · obtain rfl := hd _ h3
    exact (key (k, true) rfl).1 (FlipPass Γ k _) (FlipPass.rq _ h3) (FlipPass.rp _ h3)
      (FlipPass.rs _ h3)
  by_cases h4 : otherEnd d = Γ.rot (Γ.rot (k, true))
  · obtain rfl := hd _ h4
    exact (key (k, true) rfl).2 (FlipPass Γ k _) (FlipPass.sr _ h4) (FlipPass.sq _ h4)
      (FlipPass.sp _ h4)
  -- away from the flipped edge nothing changes
  obtain ⟨e1, n1, e2, n2⟩ := flip_left_of_ne Γ k d hsk h1 h2 h3 h4
  have hb : (flipped l k).bundle d = l.bundle d := by
    have b := bundle_eq l d
    have b' := bundle_eq (flipped l k) d
    unfold ATropicalPoint.corner at b b'
    rw [e1, e2, flipped_coord_of_ne l k _ hsk, flipped_coord_of_ne l k _ n1,
      flipped_coord_of_ne l k _ n2, loopWeight_flipped l k d hsk] at b'
    exact_mod_cast b'.trans b.symm
  have hw1 := width_flipped l k d hsk
  have hw2 := width_flipped l k (Γ.right d) n2
  have hn : (flipped l k).next (d, j) = l.next (d, j) := by
    unfold ATropicalPoint.next
    simp only [e1, e2, hb, hw1, hw2]
  have hne : (l.next (d, j)).1.1 ≠ k := by
    unfold ATropicalPoint.next
    split_ifs
    · exact n1
    · exact n2
  obtain ⟨a1, a2⟩ := nextOff_of_ne l k rfl hne
  obtain ⟨a1', a2'⟩ := nextOff_of_ne (flipped l k) k hn hne
  rw [a1, a2, a1', a2']
  refine ⟨FlipPass.away d _ hsk h1 h2 h3 h4 ?_, rfl⟩
  unfold ATropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The curves of a tropical point are the same in the flipped chart.** For an edge
`k` that is not a loop, the curve through a strand along another edge comes to the same next
strand along an edge other than `k` before and after the flip, and its paths to that strand
before and after the flip correspond as `FlipPass` lists. -/
theorem flipPass_passDarts (l : ATropicalPoint Γ) (k : E) (hk : ¬ Γ.IsLoop k)
    {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (hsk : s.1.1 ≠ k) :
    FlipPass Γ k s.1 (nextOff l k s).1 (passDarts l k s) (passDarts (flipped l k) k s) ∧
      nextOff (flipped l k) k s = nextOff l k s := by
  -- the hypothesis `hs` is not needed: the lemma before holds for every position
  have _ := hs
  exact flipPass_passDarts_of_fst_ne l k hk hsk

end FlipStrands

section ClassProduct

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The product of the values of a function over the strands of the curve through the strand
`s`, once around the curve in the direction of `s`. -/
def orbitProd {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M) (s : (E × Bool) × ℕ) : M :=
  ((List.range (l.route s).length).map fun i => φ (l.next^[i] s)).prod

omit [Fintype E] [DecidableEq E] in
/-- Two closed paths have the same class exactly when one is the other, or the other run
backwards, read from another oriented edge. -/
theorem routeClass_eq_iff (r r' : List (E × Bool)) :
    routeClass r = routeClass r' ↔ r ~r r' ∨ r ~r r'.reverse.map otherEnd := by
  unfold routeClass
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl (Cycle.coe_eq_coe.1 h)
    · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
      exact Or.inr h
  · rintro (h | h)
    · have e : (r : Cycle (E × Bool)) = r' := Cycle.coe_eq_coe.2 h
      exact Or.inl ⟨e, by rw [e]⟩
    · have e : (r : Cycle (E × Bool)) = (r'.reverse.map otherEnd : List (E × Bool)) :=
        Cycle.coe_eq_coe.2 h
      refine Or.inr ⟨by rw [Cycle.reverse_coe, Cycle.map_coe]; exact e, ?_⟩
      rw [e, Cycle.reverse_coe, Cycle.map_coe]
      congr 1
      simp [List.map_reverse, Function.comp_def, otherEnd_otherEnd]

/-- Strands with the same closed path run along the same oriented edge. -/
theorem fst_eq_of_route_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands) (hv : v ∈ l.strands)
    (h : l.route u = l.route v) : u.1 = v.1 := by
  obtain ⟨r, hr⟩ := route_eq_cons l hu
  obtain ⟨r', hr'⟩ := route_eq_cons l hv
  rw [hr, hr'] at h
  exact (List.cons.inj h).1

/-- Strands with the same closed path run along the same oriented edges at every step of their
curves. -/
theorem fst_iterate_eq_of_route_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : l.route u = l.route v) (i : ℕ) :
    (l.next^[i] u).1 = (l.next^[i] v).1 :=
  fst_eq_of_route_eq l (iterate_mem_strands l i hu) (iterate_mem_strands l i hv)
    (by rw [route_iterate l i hu, route_iterate l i hv, h])

/-- Two strands along one oriented edge that take the same turn keep their distance: the
positions of the strands that follow them differ by as much as their own positions. -/
theorem snd_next_sub_snd_next {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands) (hv : v ∈ l.strands)
    (h0 : u.1 = v.1) (h1 : (l.next u).1 = (l.next v).1) :
    ((l.next u).2 : ℤ) - (l.next v).2 = (u.2 : ℤ) - v.2 := by
  obtain ⟨d, a⟩ := u
  obtain ⟨d', b⟩ := v
  obtain rfl : d = d' := h0
  have ha : a < l.width d := (mem_strands l _).1 hu
  have hb : b < l.width d := (mem_strands l _).1 hv
  have hw : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  have h2 := width_right l d
  by_cases hA : a < l.bundle d <;> by_cases hB : b < l.bundle d
  · have e1 : l.next (d, a) = (Γ.left d, a) := if_pos hA
    have e2 : l.next (d, b) = (Γ.left d, b) := if_pos hB
    rw [e1, e2]
  · have e1 : l.next (d, a) = (Γ.left d, a) := if_pos hA
    have e2 : l.next (d, b) = (Γ.right d, l.width (Γ.right d) + b - l.width d) := if_neg hB
    rw [e1, e2] at h1
    exact absurd h1 (left_ne_right Γ d)
  · have e1 : l.next (d, a) = (Γ.right d, l.width (Γ.right d) + a - l.width d) := if_neg hA
    have e2 : l.next (d, b) = (Γ.left d, b) := if_pos hB
    rw [e1, e2] at h1
    exact absurd h1.symm (left_ne_right Γ d)
  · have e1 : l.next (d, a) = (Γ.right d, l.width (Γ.right d) + a - l.width d) := if_neg hA
    have e2 : l.next (d, b) = (Γ.right d, l.width (Γ.right d) + b - l.width d) := if_neg hB
    rw [e1, e2]
    show ((l.width (Γ.right d) + a - l.width d : ℕ) : ℤ) -
      ((l.width (Γ.right d) + b - l.width d : ℕ) : ℤ) = (a : ℤ) - b
    omega

/-- Two strands with the same closed path keep their distance all along their curves. -/
theorem snd_iterate_sub_of_route_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : l.route u = l.route v) (i : ℕ) :
    ((l.next^[i] u).2 : ℤ) - (l.next^[i] v).2 = (u.2 : ℤ) - v.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := fst_iterate_eq_of_route_eq l hu hv h (i + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1 ⊢
    rw [← ih]
    exact snd_next_sub_snd_next l (iterate_mem_strands l i hu) (iterate_mem_strands l i hv)
      (fst_iterate_eq_of_route_eq l hu hv h i) h1

/-- **A curve of a lamination does not run several times around one closed
path**: a strand met from the strand `s` along its curve that has the closed path of `s` is `s`
itself. -/
theorem eq_of_route_iterate_eq {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (n : ℕ)
    (h : l.route (l.next^[n] s) = l.route s) : l.next^[n] s = s := by
  have ht := iterate_mem_strands l n hs
  have h1 : (l.next^[n] s).1 = s.1 := fst_eq_of_route_eq l ht hs h
  have key : ∀ q : ℕ, (l.next^[q * n] s).1 = s.1 ∧
      ((l.next^[q * n] s).2 : ℤ) = s.2 + q * (((l.next^[n] s).2 : ℤ) - s.2) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : l.next^[(q + 1) * n] s = l.next^[q * n] (l.next^[n] s) := by
        rw [Nat.succ_mul, Function.iterate_add_apply]
      rw [e]
      refine ⟨(fst_iterate_eq_of_route_eq l ht hs h (q * n)).trans ih.1, ?_⟩
      have h2 := snd_iterate_sub_of_route_eq l ht hs h (q * n)
      push_cast
      linarith [ih.2]
  have hlt : ∀ q : ℕ, ((l.next^[q * n] s).2 : ℤ) < l.width s.1 := by
    intro q
    have h3 := (mem_strands l _).1 (iterate_mem_strands l (q * n) hs)
    rw [(key q).1] at h3
    exact_mod_cast h3
  have hδ : ((l.next^[n] s).2 : ℤ) - s.2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h3 := (key (s.2 + 1)).2
      have h4 : (0 : ℤ) ≤ ((l.next^[(s.2 + 1) * n] s).2 : ℤ) := Int.natCast_nonneg _
      have h5 : ((s.2 + 1 : ℕ) : ℤ) * (((l.next^[n] s).2 : ℤ) - s.2) ≤
          ((s.2 + 1 : ℕ) : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      push_cast at h3 h5
      linarith
    · have h3 := (key (l.width s.1)).2
      have h4 := hlt (l.width s.1)
      have h5 : ((l.width s.1 : ℕ) : ℤ) * 1 ≤
          ((l.width s.1 : ℕ) : ℤ) * (((l.next^[n] s).2 : ℤ) - s.2) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      have h6 : (0 : ℤ) ≤ (s.2 : ℤ) := Int.natCast_nonneg _
      linarith
  exact Prod.ext h1 (by omega)

/-- The strand that follows a strand does not run back along the same edge. -/
theorem fst_next_ne_otherEnd (u : (E × Bool) × ℕ) : (l.next u).1 ≠ otherEnd u.1 := by
  unfold ATropicalPoint.next
  split_ifs
  · intro h
    have h1 : Γ.rot (Γ.left u.1) = otherEnd u.1 := rot_left Γ u.1
    have h2 : Γ.left u.1 = otherEnd u.1 := h
    rw [h2] at h1
    exact Γ.rot_ne _ h1
  · intro h
    have h2 : Γ.right u.1 = otherEnd u.1 := h
    rw [right_apply] at h2
    exact Γ.rot_ne _ h2

/-- A strand that returns to itself after `N` steps, run in the opposite direction and followed
for `k` steps, is the strand `k` steps before the return, run in the opposite direction. -/
theorem iterate_srev_of_iterate_eq {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {N : ℕ}
    (hN : l.next^[N] s = s) {k : ℕ} (hk : k ≤ N) :
    l.next^[k] (srev l s) = srev l (l.next^[N - k] s) := by
  have h1 := next_iterate_srev l k (iterate_mem_strands l (N - k) hs)
  rw [← Function.iterate_add_apply l.next k (N - k) s, Nat.add_sub_cancel' hk, hN] at h1
  exact h1

/-- **No curve of a lamination is isotopic to itself run backwards**: the
closed path of a strand is not its own reverse, from whichever oriented edge it is read. -/
theorem not_isRotated_route_reverse {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ¬ (l.route s ~r (l.route s).reverse.map otherEnd) := by
  rintro ⟨c, hc⟩
  obtain ⟨P, -, hper, -⟩ := exists_period l hs
  have hsr := srev_mem_strands l hs
  have h1 : l.route (l.next^[c] s) = l.route (l.next (srev l s)) := by
    rw [route_iterate l c hs, hc, route_next l hsr, route_srev l hs]
  have h2 := fst_iterate_eq_of_route_eq l (iterate_mem_strands l c hs)
    (next_mem_strands l hsr) h1
  have star : ∀ i ≤ P, (l.next^[i + c] s).1 = otherEnd (l.next^[P - i] s).1 := by
    intro i hi
    have h3 := h2 i
    rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply,
      iterate_srev_of_iterate_eq l hs hper (by omega : i + 1 ≤ P + 1)] at h3
    have h4 : P + 1 - (i + 1) = P - i := by omega
    rw [h4] at h3
    exact h3
  have hred : ∀ i, l.next^[i + c] s = l.next^[i + c % (P + 1)] s := by
    intro i
    have h5 : i + c = i + c % (P + 1) + (P + 1) * (c / (P + 1)) := by
      rw [add_assoc, Nat.mod_add_div]
    rw [h5, Function.iterate_add_apply,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from hper)]
  have hc' : c % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (P - c % (P + 1))
  · have h5 := star m (by omega)
    rw [hred, show m + c % (P + 1) = P - m by omega] at h5
    exact otherEnd_ne _ h5.symm
  · have h5 := star (m + 1) (by omega)
    rw [hred, show m + 1 + c % (P + 1) = P - (m + 1) + 1 by omega,
      Function.iterate_succ_apply'] at h5
    exact fst_next_ne_otherEnd l _ h5

/-- The strands met from a strand before its curve closes up have different closed paths: the
closed path of a curve, read from two of its oriented edges, is read in two different ways. -/
theorem eq_of_route_iterate_eq_route_iterate {b : (E × Bool) × ℕ} (hb : b ∈ l.strands)
    {j j' : ℕ} (hj : j < (l.route b).length) (hj' : j' < (l.route b).length)
    (h : l.route (l.next^[j] b) = l.route (l.next^[j'] b)) : j = j' := by
  wlog hle : j ≤ j' generalizing j j'
  · exact (this hj' hj h.symm (by omega)).symm
  obtain ⟨P, hP, hper, hmin⟩ := exists_period l hb
  have hlen : (l.route b).length = P + 1 := by
    rw [route_eq_map l hP hper hmin]
    simp
  rw [hlen] at hj hj'
  have e0 : l.next^[j' - j] (l.next^[j] b) = l.next^[j'] b := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  have e1 : l.next^[j' - j] (l.next^[j] b) = l.next^[j] b :=
    eq_of_route_iterate_eq l (iterate_mem_strands l j hb) (j' - j) (by rw [e0, h])
  have e2 : l.next^[j' - j] b = b := by
    have e3 := congrArg (l.next^[P + 1 - j]) e1
    have e4 : l.next^[P + 1 - j] (l.next^[j] b) = b := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ P + 1), hper]
    have e5 : l.next^[P + 1 - j] (l.next^[j' - j] (l.next^[j] b)) = l.next^[j' - j] b := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show P + 1 - j + (j' - j) + j = j' - j + (P + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [e4, e5] at e3
    exact e3
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, j' - j = k + 1 := ⟨j' - j - 1, by omega⟩
  rw [hk] at e2
  exact hmin k (by omega) e2

/-- The product of a function that depends only on the closed path of a strand over the strands
whose closed path is that of the strand `b`, read from any of its oriented edges: the product
once around the curve of `b`, to the power of the number of curves parallel to it. -/
theorem prod_filter_isRotated_route {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M)
    (hφ : ∀ s ∈ l.strands, ∀ t ∈ l.strands, l.route s = l.route t → φ s = φ t)
    {b : (E × Bool) × ℕ} (hb : b ∈ l.strands) :
    ∏ t ∈ l.strands.filter fun t => l.route t ~r l.route b, φ t =
      orbitProd l φ b ^ l.mult b := by
  have hunion : (l.strands.filter fun t => l.route t ~r l.route b) =
      (Finset.range (l.route b).length).biUnion fun j =>
        l.strands.filter fun t => l.route t = l.route (l.next^[j] b) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨ht, hrot⟩
      obtain ⟨j, hj⟩ := hrot.symm
      refine ⟨j % (l.route b).length,
        Nat.mod_lt _ (List.length_pos_iff.2 (route_ne_nil l hb)), ht, ?_⟩
      rw [route_iterate l _ hb, List.rotate_mod, hj]
    · rintro ⟨j, -, ht, hj⟩
      refine ⟨ht, ?_⟩
      rw [hj, route_iterate l j hb]
      have hrot : l.route b ~r (l.route b).rotate j := ⟨j, rfl⟩
      exact hrot.symm
  rw [hunion, Finset.prod_biUnion]
  · have hinner : ∀ j ∈ Finset.range (l.route b).length,
        ∏ t ∈ l.strands.filter (fun t => l.route t = l.route (l.next^[j] b)), φ t =
          φ (l.next^[j] b) ^ l.mult b := by
      intro j _
      rw [Finset.prod_eq_pow_card (b := φ (l.next^[j] b))]
      · rw [← mult_iterate l j hb]
        rfl
      · intro t ht
        rw [Finset.mem_filter] at ht
        exact hφ t ht.1 _ (iterate_mem_strands l j hb) ht.2
    rw [Finset.prod_congr rfl hinner, Finset.prod_pow, orbitProd,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  · intro j hj j' hj' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    rw [Finset.mem_filter] at ht ht'
    exact hne (eq_of_route_iterate_eq_route_iterate l hb (Finset.mem_range.1 hj)
      (Finset.mem_range.1 hj') (ht.2.symm.trans ht'.2))

/-- **The strands of a class of parallel curves.** Let `φ` be a function on
the strands with values in a commutative monoid that depends only on the closed path of the
strand. The product of `φ` over the strands of the curves parallel to the curve of the strand
`a`, in both directions, is the product of `φ` once around the curve of `a` in each of the two
directions, to the power of the number of these curves. -/
theorem prod_filter_routeClass {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M)
    (hφ : ∀ s ∈ l.strands, ∀ t ∈ l.strands, l.route s = l.route t → φ s = φ t)
    {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    ∏ t ∈ l.strands.filter fun t => routeClass (l.route t) = routeClass (l.route a), φ t =
      (orbitProd l φ a * orbitProd l φ (srev l a)) ^ l.mult a := by
  have hsa := srev_mem_strands l ha
  have hrev : l.route (srev l a) ~r (l.route a).reverse.map otherEnd := ⟨1, route_srev l ha⟩
  have hfilter : (l.strands.filter fun t => routeClass (l.route t) = routeClass (l.route a)) =
      (l.strands.filter fun t => l.route t ~r l.route a) ∪
        (l.strands.filter fun t => l.route t ~r l.route (srev l a)) := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro t _
    rw [routeClass_eq_iff]
    exact or_congr Iff.rfl ⟨fun h => h.trans hrev.symm, fun h => h.trans hrev⟩
  rw [hfilter, Finset.prod_union, prod_filter_isRotated_route l φ hφ ha,
    prod_filter_isRotated_route l φ hφ hsa, mult_srev l ha, mul_pow]
  rw [Finset.disjoint_filter]
  intro t _ h1 h2
  exact not_isRotated_route_reverse l ha ((h1.symm.trans h2).trans hrev)

end ClassProduct

section FlipMatrices

open FlipSanity AtlasSanity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {K : Type*} [Field K]

/-- The factor by which the flip at `k` multiplies the coordinate of an edge on account of its
end `d`: `1 + x k` when `d` follows an end of `k` counterclockwise, `(1 + (x k)⁻¹)⁻¹` when it
precedes one, and `1` for all other ends. -/
def flipFactor (x : E → K) (d : E × Bool) : K :=
  if d = Γ.rot (k, false) ∨ d = Γ.rot (k, true) then 1 + x k
  else if d = Γ.rot (Γ.rot (k, false)) ∨ d = Γ.rot (Γ.rot (k, true)) then (1 + (x k)⁻¹)⁻¹
  else 1

/-- The diagonal matrix that relates the monodromies before and after the flip at `k` at the
oriented edge `d`. -/
def flipGauge (x : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, (flipFactor Γ k x d)⁻¹]

/-- The scalar by which the flip at `k` multiplies the monodromy of a path from `d` that runs
along `k` before and after the flip: such a path crosses the quadrilateral. -/
def flipScalar (x : E → K) (d : E × Bool) (ρ ρ' : List (E × Bool)) : K :=
  if ρ.length = 3 ∧ ρ'.length = 3 then
    if otherEnd d = Γ.rot (k, false) ∨ otherEnd d = Γ.rot (k, true) then (1 + (x k)⁻¹)⁻¹
    else 1 + x k
  else 1

/-- A factor counted once for an end on the edge of `d` is the product of the factors counted
for `d` and for its other end. -/
theorem ite_fst_eq_mul (c d : E × Bool) (u : K) :
    (if c.1 = d.1 then u else 1) =
      (if d = c then u else 1) * (if otherEnd d = c then u else 1) := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := c
  by_cases he : e' = e
  · subst he
    cases b <;> cases b' <;> simp [otherEnd]
  · have he' : e ≠ e' := fun h => he h.symm
    simp [otherEnd, he, he']

/-- The factor of an edge end is the product of one factor for each of the four ends next to
the two ends of `k`. -/
theorem flipFactor_eq_mul (hk : ¬ Γ.IsLoop k) (x : E → K) (d : E × Bool) :
    flipFactor Γ k x d =
      ((if d = Γ.rot (k, false) then 1 + x k else 1) *
        (if d = Γ.rot (k, true) then 1 + x k else 1)) *
      ((if d = Γ.rot (Γ.rot (k, false)) then (1 + (x k)⁻¹)⁻¹ else 1) *
        (if d = Γ.rot (Γ.rot (k, true)) then (1 + (x k)⁻¹)⁻¹ else 1)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  unfold flipFactor
  by_cases h1 : d = Γ.rot (k, false)
  · subst h1
    simp [hpq, hpr, hps]
  by_cases h2 : d = Γ.rot (k, true)
  · subst h2
    simp [hpr.symm, hqr.symm, hrs]
  by_cases h3 : d = Γ.rot (Γ.rot (k, false))
  · subst h3
    simp [hpq.symm, hqr, hqs]
  by_cases h4 : d = Γ.rot (Γ.rot (k, true))
  · subst h4
    simp [hps.symm, hqs.symm, hrs.symm]
  simp [h1, h2, h3, h4]

/-- The flip multiplies the coordinate of an edge other than `k` by one
factor for each of its two ends. -/
theorem xFlip_fst (hk : ¬ Γ.IsLoop k) (x : E → K) (d : E × Bool) (hd : d.1 ≠ k) :
    xFlip Γ k x d.1 = x d.1 * flipFactor Γ k x d * flipFactor Γ k x (otherEnd d) := by
  rw [flipFactor_eq_mul Γ k hk, flipFactor_eq_mul Γ k hk]
  simp only [xFlip, if_neg hk, if_neg hd]
  rw [ite_fst_eq_mul (Γ.rot (k, false)) d, ite_fst_eq_mul (Γ.rot (k, true)) d,
    ite_fst_eq_mul (Γ.rot (Γ.rot (k, false))) d, ite_fst_eq_mul (Γ.rot (Γ.rot (k, true))) d]
  ring

/-- The factor of an edge end is not zero when `x k` and `1 + x k` are not zero. -/
theorem flipFactor_ne_zero (x : E → K) (hx : x k ≠ 0) (hx1 : 1 + x k ≠ 0) (d : E × Bool) :
    flipFactor Γ k x d ≠ 0 := by
  have h2 : 1 + (x k)⁻¹ ≠ 0 := by
    intro h
    apply hx1
    have h' : (1 + (x k)⁻¹) * x k = 0 := by rw [h, zero_mul]
    rw [add_mul, one_mul, inv_mul_cancel₀ hx] at h'
    rw [add_comm]
    exact h'
  unfold flipFactor
  split_ifs
  · exact hx1
  · exact inv_ne_zero h2
  · exact one_ne_zero

/-- The inverse of the diagonal matrix of an edge end. -/
theorem flipGauge_inv (x : E → K) (hx : x k ≠ 0) (hx1 : 1 + x k ≠ 0) (d : E × Bool) :
    (flipGauge Γ k x d)⁻¹ = !![1, 0; 0, flipFactor Γ k x d] := by
  apply Matrix.inv_eq_right_inv
  have h := flipFactor_ne_zero Γ k x hx hx1 d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipGauge, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- Two `2 × 2` matrices with the same entries are equal. -/
theorem matrix_fin_two_congr {α : Type*} {a b c d a' b' c' d' : α} (h₁ : a = a') (h₂ : b = b')
    (h₃ : c = c') (h₄ : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h₁, h₂, h₃, h₄]

/-- A left turn away from the flipped edge: the step matrix in the flipped coordinates is the
conjugate of the step matrix. -/
theorem flipMatrix_left (T gi : K) :
    !![1, 1; 0, T * gi] = !![1, 0; 0, gi] * !![1, 1; 0, T] * !![1, 0; 0, 1] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_ <;> ring

/-- A right turn away from the flipped edge: the step matrix in the flipped coordinates is the
conjugate of the step matrix. -/
theorem flipMatrix_right (T gi : K) :
    !![1, 0; T * gi, T * gi] = !![1, 0; 0, gi] * !![1, 0; T, T] * !![1, 0; 0, 1] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_ <;> ring

/-- Two right turns along the new edge after the flip against one right turn before it. -/
theorem flipMatrix_pq (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 0; T * gi * (1 + X)⁻¹, T * gi * (1 + X)⁻¹] * !![1, 0; X, X] =
      !![1, 0; 0, gi] * !![1, 0; T, T] * !![1, 0; 0, (1 + X⁻¹)⁻¹] := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · ring
  · field_simp
    ring
  · field_simp
    ring

/-- One left turn after the flip against two left turns along the old edge before it. -/
theorem flipMatrix_ps (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 1; 0, T * gi * (1 + X)⁻¹] =
      !![1, 0; 0, gi] * (!![1, 1; 0, T] * !![1, 1; 0, X⁻¹]) * !![1, 0; 0, (1 + X⁻¹)⁻¹] := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · field_simp
    ring
  · ring
  · field_simp
    ring

/-- A right and a left turn along the new edge after the flip against a left and a right turn
along the old edge before it. -/
theorem flipMatrix_pr (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 0; T * gi * (1 + X)⁻¹, T * gi * (1 + X)⁻¹] * !![1, 1; 0, X] =
      (1 + X⁻¹)⁻¹ • (!![1, 0; 0, gi] * (!![1, 1; 0, T] * !![1, 0; X⁻¹, X⁻¹]) *
        !![1, 0; 0, 1 + X]) := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty,
    smul_eq_mul]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Two left turns along the new edge after the flip against one left turn before it. -/
theorem flipMatrix_qp (T gi X : K) (hX : X ≠ 0) :
    !![1, 1; 0, T * gi * (1 + X⁻¹)] * !![1, 1; 0, X] =
      !![1, 0; 0, gi] * !![1, 1; 0, T] * !![1, 0; 0, 1 + X] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · field_simp
    ring

/-- A left and a right turn along the new edge after the flip against a right and a left turn
along the old edge before it. -/
theorem flipMatrix_qs (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 1; 0, T * gi * (1 + X⁻¹)] * !![1, 0; X, X] =
      (1 + X) • (!![1, 0; 0, gi] * (!![1, 0; T, T] * !![1, 1; 0, X⁻¹]) *
        !![1, 0; 0, (1 + X⁻¹)⁻¹]) := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty,
    smul_eq_mul]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- One right turn after the flip against two right turns along the old edge before it. -/
theorem flipMatrix_qr (T gi X : K) (hX : X ≠ 0) :
    !![1, 0; T * gi * (1 + X⁻¹), T * gi * (1 + X⁻¹)] =
      !![1, 0; 0, gi] * (!![1, 0; T, T] * !![1, 0; X⁻¹, X⁻¹]) * !![1, 0; 0, 1 + X] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · field_simp
    ring

/-- **The monodromies along corresponding paths before and after a flip.**
For an edge `k` that is not a loop and coordinates `x` with `x k` and `1 + x k` not zero, the
monodromy in the flipped coordinates along the path `ρ'` of the flipped graph is the monodromy
along the corresponding path `ρ`, conjugated by the diagonal matrices of its first and last
oriented edge and multiplied by a scalar, which is `1` unless the path crosses the
quadrilateral. -/
theorem pathMatrix_flipPass (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : x k ≠ 0) (hx1 : 1 + x k ≠ 0)
    {d e : E × Bool} {ρ ρ' : List (E × Bool)} (h : FlipPass Γ k d e ρ ρ') :
    pathMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x)) (xRightStep (xFlip Γ k x)) ρ' =
      flipScalar Γ k x d ρ ρ' • (flipGauge Γ k x d *
        pathMatrix Γ (xLeftStep x) (xRightStep x) ρ * (flipGauge Γ k x e)⁻¹) := by
  obtain ⟨⟨hpq, -, hps, hqr, -, hrs⟩, ⟨hap, haq, har, -⟩, ⟨hbp, -, hbr, hbs⟩⟩ := ends_ne Γ k hk
  obtain ⟨f1, f2, -, f4, f5, -⟩ := flip_rot Γ k hk
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k hk
  obtain ⟨kp, kq, kr, ks⟩ := fst_ne_of_not_isLoop Γ k hk
  have hX := xFlip_self Γ k hk x
  have fp : flipFactor Γ k x (Γ.rot (k, false)) = 1 + x k := if_pos (Or.inl rfl)
  have fr : flipFactor Γ k x (Γ.rot (k, true)) = 1 + x k := if_pos (Or.inr rfl)
  have fq : flipFactor Γ k x (Γ.rot (Γ.rot (k, false))) = (1 + (x k)⁻¹)⁻¹ := by
    simp [flipFactor, hpq.symm, hqr]
  have fs : flipFactor Γ k x (Γ.rot (Γ.rot (k, true))) = (1 + (x k)⁻¹)⁻¹ := by
    simp [flipFactor, hps.symm, hrs.symm]
  rw [flipGauge_inv Γ k x hx hx1]
  cases h
  case away d e hd hp hq hr hs he =>
    obtain ⟨e1, -, -, -⟩ := flip_left_of_ne Γ k d hd hp hq hr hs
    have hsc : flipScalar Γ k x d [d, e] [d, e] = 1 := if_neg (by simp)
    have fo : flipFactor Γ k x (otherEnd d) = 1 := by simp [flipFactor, hp, hq, hr, hs]
    have hda : otherEnd d ≠ (k, false) := fun h => hd (congrArg Prod.fst h)
    have hdb : otherEnd d ≠ (k, true) := fun h => hd (congrArg Prod.fst h)
    rw [hsc]
    rcases he with rfl | rfl
    · have hy := rot_left Γ d
      have fe : flipFactor Γ k x (Γ.left d) = 1 := by
        have n1 : Γ.left d ≠ Γ.rot (k, false) := fun h => hq (by rw [← hy, h])
        have n2 : Γ.left d ≠ Γ.rot (Γ.rot (k, false)) := fun h =>
          hda (by rw [← hy, h, Γ.rot_rot_rot])
        have n3 : Γ.left d ≠ Γ.rot (k, true) := fun h => hs (by rw [← hy, h])
        have n4 : Γ.left d ≠ Γ.rot (Γ.rot (k, true)) := fun h =>
          hdb (by rw [← hy, h, Γ.rot_rot_rot])
        simp [flipFactor, n1, n2, n3, n4]
      simp only [pathMatrix, e1, if_true, mul_one, one_smul, xLeftStep, flipGauge,
        xFlip_fst Γ k hk x d hd, fo, fe, mul_inv]
      exact flipMatrix_left _ _
    · have hlr : Γ.right d ≠ Γ.left d := (left_ne_right Γ d).symm
      have fe : flipFactor Γ k x (Γ.right d) = 1 := by
        have n1 : Γ.right d ≠ Γ.rot (k, false) := fun h => hda (Γ.rot.injective h)
        have n2 : Γ.right d ≠ Γ.rot (Γ.rot (k, false)) := fun h => hp (Γ.rot.injective h)
        have n3 : Γ.right d ≠ Γ.rot (k, true) := fun h => hdb (Γ.rot.injective h)
        have n4 : Γ.right d ≠ Γ.rot (Γ.rot (k, true)) := fun h => hr (Γ.rot.injective h)
        simp [flipFactor, n1, n2, n3, n4]
      simp only [pathMatrix, e1, hlr, if_false, mul_one, one_smul, xRightStep, flipGauge,
        xFlip_fst Γ k hk x d hd, fo, fe, mul_inv]
      exact flipMatrix_right _ _
  case pq d h =>
    have hd : d.1 ≠ k := fun e => kp (by rw [← h]; exact e)
    have hl : Γ.left d = (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, true)) :=
      (left_eq_iff _ _ _).2 (f5.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb', haq.symm, hbs, hqr, if_false, mul_one, one_smul,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fp, fq, hX, mul_inv, inv_inv]
    exact flipMatrix_pq _ _ _ hx hx1
  case ps d h =>
    have hd : d.1 ≠ k := fun e => kp (by rw [← h]; exact e)
    have hl : Γ.left d = (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, true)) :=
      (left_eq_iff _ _ _).2 (f5.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, Γ.rot (Γ.rot (k, true))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fp, fs, mul_inv]
    exact flipMatrix_ps _ _ _ hx hx1
  case pr d h =>
    have hd : d.1 ≠ k := fun e => kp (by rw [← h]; exact e)
    have hl : Γ.left d = (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, true)) :=
      (left_eq_iff _ _ _).2 (f5.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (k, true)]
        [d, (k, true), Γ.rot (k, true)] = (1 + (x k)⁻¹)⁻¹ := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_pos (Or.inl h)]
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, lb', hrs, hbs, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fp, fr, hX, mul_inv, inv_inv]
    exact flipMatrix_pr _ _ _ hx hx1
  case qp d h =>
    have hd : d.1 ≠ k := fun e => kq (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, false) :=
      (left_eq_iff _ _ _).2 (f1.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la', if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fq, fp, hX, mul_inv, inv_inv]
    exact flipMatrix_qp _ _ _ hx
  case qs d h =>
    have hd : d.1 ≠ k := fun e => kq (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, false) :=
      (left_eq_iff _ _ _).2 (f1.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))] = 1 + x k := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_neg (by rw [h]; simp [hpq.symm, hqr])]
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, la', hap, hps.symm, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fq, fs, hX, mul_inv, inv_inv]
    exact flipMatrix_qs _ _ _ hx hx1
  case qr d h =>
    have hd : d.1 ≠ k := fun e => kq (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, false) :=
      (left_eq_iff _ _ _).2 (f1.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (k, true)]
        [d, Γ.rot (k, true)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, hap, hrs, har.symm, if_false, mul_one, one_smul, xRightStep,
      flipGauge, xFlip_fst Γ k hk x d hd, h, fq, fr, mul_inv, inv_inv]
    exact flipMatrix_qr _ _ _ hx
  case rs d h =>
    have hd : d.1 ≠ k := fun e => kr (by rw [← h]; exact e)
    have hl : Γ.left d = (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, false)) :=
      (left_eq_iff _ _ _).2 (f2.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la', hbs.symm, haq, hps.symm, if_false, mul_one, one_smul,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fr, fs, hX, mul_inv, inv_inv]
    exact flipMatrix_pq _ _ _ hx hx1
  case rq d h =>
    have hd : d.1 ≠ k := fun e => kr (by rw [← h]; exact e)
    have hl : Γ.left d = (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, false)) :=
      (left_eq_iff _ _ _).2 (f2.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, Γ.rot (Γ.rot (k, false))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fr, fq, mul_inv]
    exact flipMatrix_ps _ _ _ hx hx1
  case rp d h =>
    have hd : d.1 ≠ k := fun e => kr (by rw [← h]; exact e)
    have hl : Γ.left d = (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, false)) :=
      (left_eq_iff _ _ _).2 (f2.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)] = (1 + (x k)⁻¹)⁻¹ := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_pos (Or.inr h)]
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, la', hpq, haq, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fr, fp, hX, mul_inv, inv_inv]
    exact flipMatrix_pr _ _ _ hx hx1
  case sr d h =>
    have hd : d.1 ≠ k := fun e => ks (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, true) :=
      (left_eq_iff _ _ _).2 (f4.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (k, true)]
        [d, (k, true), Γ.rot (k, true)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb', if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fs, fr, hX, mul_inv, inv_inv]
    exact flipMatrix_qp _ _ _ hx
  case sq d h =>
    have hd : d.1 ≠ k := fun e => ks (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, true) :=
      (left_eq_iff _ _ _).2 (f4.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))] = 1 + x k := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_neg (by rw [h]; simp [hps.symm, hrs.symm])]
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, lb', hbr, hqr, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fs, fq, hX, mul_inv, inv_inv]
    exact flipMatrix_qs _ _ _ hx hx1
  case sp d h =>
    have hd : d.1 ≠ k := fun e => ks (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, true) :=
      (left_eq_iff _ _ _).2 (f4.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (k, false)]
        [d, Γ.rot (k, false)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, hbr, hpq, hbp.symm, if_false, mul_one, one_smul, xRightStep,
      flipGauge, xFlip_fst Γ k hk x d hd, h, fs, fp, mul_inv, inv_inv]
    exact flipMatrix_qr _ _ _ hx

end FlipMatrices


section FlipOrbit

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (k : E)

/-- The strands of the curve through the strand `s` from `s` up to the strand `nextOff l k s`,
which is not included: `s` alone, or `s` and the strand along `k` that follows it. -/
def passStrands (s : (E × Bool) × ℕ) : List ((E × Bool) × ℕ) :=
  if (l.next s).1.1 = k then [s, l.next s] else [s]

/-- The strand at which a curve next runs along an edge other than `k` is a
strand. -/
theorem nextOff_mem_strands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    nextOff l k s ∈ l.strands := by
  unfold nextOff
  split_ifs
  · exact next_mem_strands l (next_mem_strands l hs)
  · exact next_mem_strands l hs

/-- For an edge `k` that is not a loop, the strand that follows a strand along `k` runs along
another edge. -/
theorem fst_next_ne (hk : ¬ Γ.IsLoop k) {s : (E × Bool) × ℕ} (hs : s.1.1 = k) :
    (l.next s).1.1 ≠ k := by
  unfold ATropicalPoint.next
  split_ifs
  · exact fst_left_ne Γ k hk s.1 hs
  · rw [right_apply]
    exact (fst_ne_of_fst_eq Γ k hk s.1 hs).2.2.1

/-- For an edge `k` that is not a loop, `nextOff` leads to a strand along another
edge. -/
theorem fst_nextOff_ne (hk : ¬ Γ.IsLoop k) (s : (E × Bool) × ℕ) : (nextOff l k s).1.1 ≠ k := by
  unfold nextOff
  split_ifs with h
  · exact fst_next_ne l k hk h
  · exact h

/-- The iterates of `nextOff` from a strand are strands. -/
theorem nextOff_iterate_mem_strands (n : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    (nextOff l k)^[n] s ∈ l.strands := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih (nextOff_mem_strands l k hs)

/-- For an edge `k` that is not a loop, the iterates of `nextOff` from a strand along
another edge run along other edges. -/
theorem fst_nextOff_iterate_ne (hk : ¬ Γ.IsLoop k) (n : ℕ) {s : (E × Bool) × ℕ}
    (hs : s.1.1 ≠ k) : ((nextOff l k)^[n] s).1.1 ≠ k := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact fst_nextOff_ne l k hk _

/-- A pass that does not run along `k`: if `j` steps of `nextOff` from the strand `b` are `n`
steps of its curve, with the strands of the passes, and the strand after these runs along another
edge, then `j + 1` steps of `nextOff` are `n + 1` steps of the curve, with the strands of the
passes. -/
theorem nextOff_iterate_succ_of_ne {b : (E × Bool) × ℕ} {j n : ℕ}
    (hj : (nextOff l k)^[j] b = l.next^[n] b)
    (hL : (List.range n).map (fun i => l.next^[i] b) =
      (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b))
    (h : (l.next^[n + 1] b).1.1 ≠ k) :
    (nextOff l k)^[j + 1] b = l.next^[n + 1] b ∧
      (List.range (n + 1)).map (fun i => l.next^[i] b) =
        (List.range (j + 1)).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  rw [Function.iterate_succ_apply'] at h
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', hj, nextOff, if_neg h, Function.iterate_succ_apply']
  · rw [List.range_succ, List.range_succ, List.map_append, List.flatMap_append, hL,
      List.flatMap_singleton, hj, passStrands, if_neg h]
    rfl

/-- A pass that runs along `k`: if `j` steps of `nextOff` from the strand `b` are `n` steps of
its curve, with the strands of the passes, and the strand after these runs along `k`, then
`j + 1` steps of `nextOff` are `n + 2` steps of the curve, with the strands of the passes. -/
theorem nextOff_iterate_succ_of_eq {b : (E × Bool) × ℕ} {j n : ℕ}
    (hj : (nextOff l k)^[j] b = l.next^[n] b)
    (hL : (List.range n).map (fun i => l.next^[i] b) =
      (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b))
    (h : (l.next^[n + 1] b).1.1 = k) :
    (nextOff l k)^[j + 1] b = l.next^[n + 2] b ∧
      (List.range (n + 2)).map (fun i => l.next^[i] b) =
        (List.range (j + 1)).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  rw [Function.iterate_succ_apply'] at h
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', hj, nextOff, if_pos h, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  · rw [List.range_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.flatMap_append, hL, List.flatMap_singleton, hj, passStrands, if_pos h,
      List.append_assoc]
    simp [Function.iterate_succ_apply']

/-- The strand reached from a strand `b` by `j` steps of `nextOff` lies on the curve of `b`, at
least `j` steps after `b`, and the strands of the curve before it are the strands of the `j`
passes. -/
theorem exists_next_iterate_eq_nextOff_iterate (j : ℕ) (b : (E × Bool) × ℕ) :
    ∃ n, j ≤ n ∧ (nextOff l k)^[j] b = l.next^[n] b ∧
      (List.range n).map (fun i => l.next^[i] b) =
        (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨n, hjn, hj, hL⟩ := ih
    by_cases h : (l.next^[n + 1] b).1.1 = k
    · exact ⟨n + 2, by omega, nextOff_iterate_succ_of_eq l k hj hL h⟩
    · exact ⟨n + 1, by omega, nextOff_iterate_succ_of_ne l k hj hL h⟩

/-- For an edge `k` that is not a loop, a strand off `k` on the curve of a strand `b` off `k` is
reached from `b` by steps of `nextOff`, and the strands of the curve before it are the strands of
the passes. -/
theorem exists_nextOff_iterate_eq_next_iterate (hk : ¬ Γ.IsLoop k) {b : (E × Bool) × ℕ}
    (hb : b.1.1 ≠ k) (n : ℕ) (hn : (l.next^[n] b).1.1 ≠ k) :
    ∃ j, (nextOff l k)^[j] b = l.next^[n] b ∧
      (List.range n).map (fun i => l.next^[i] b) =
        (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨0, rfl, rfl⟩
    by_cases h : (l.next^[n] b).1.1 = k
    · rcases n with _ | n
      · exact absurd h hb
      have h' : (l.next^[n] b).1.1 ≠ k := fun h' =>
        fst_next_ne l k hk h' (Function.iterate_succ_apply' l.next n b ▸ h)
      obtain ⟨j, hj, hL⟩ := ih n (by omega) h'
      exact ⟨j + 1, nextOff_iterate_succ_of_eq l k hj hL h⟩
    · obtain ⟨j, hj, hL⟩ := ih n (by omega) h
      exact ⟨j + 1, nextOff_iterate_succ_of_ne l k hj hL hn⟩

/-- **The curve of a strand, cut at its strands off the edge `k`.** For an edge `k`
that is not a loop and a strand `a` along another edge, the strands of the curve of `a`, once
around, are the strands of its passes: the pass from `a`, the pass from `nextOff l k a`, and so
on, until `nextOff` returns to `a` for the first time. -/
theorem orbit_eq_flatMap (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) :
    0 < Function.minimalPeriod (nextOff l k) a ∧
      (List.range (l.route a).length).map (fun i => l.next^[i] a) =
        (List.range (Function.minimalPeriod (nextOff l k) a)).flatMap
          fun i => passStrands l k ((nextOff l k)^[i] a) := by
  obtain ⟨P, hP, hret, hmin⟩ := exists_period l ha
  have hlen : (l.route a).length = P + 1 := by
    rw [route_eq_map l hP hret hmin, List.length_map, List.length_range]
  obtain ⟨j, hj, hL⟩ := exists_nextOff_iterate_eq_next_iterate l k hk hak (P + 1)
    (by rw [hret]; exact hak)
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [List.range_succ] at hL
    · exact h
  have hper : Function.IsPeriodicPt (nextOff l k) j a := hj.trans hret
  obtain ⟨n, hmn, hn, hL'⟩ :=
    exists_next_iterate_eq_nextOff_iterate l k (Function.minimalPeriod (nextOff l k) a) a
  have hm0 := hper.minimalPeriod_pos hj0
  have hpre : (List.range n).map (fun i => l.next^[i] a) <+:
      (List.range (P + 1)).map (fun i => l.next^[i] a) := by
    rw [hL, hL']
    refine List.IsPrefix.flatMap ?_ _
    rw [← Nat.min_eq_left (hper.minimalPeriod_le hj0), ← List.take_range]
    exact List.take_prefix _ _
  have hnP : n ≤ P + 1 := by simpa using hpre.length_le
  have hna : l.next^[n] a = a := hn.symm.trans Function.iterate_minimalPeriod
  have hnP' : n = P + 1 := by
    by_contra hne
    exact hmin (n - 1) (by omega) (by rw [show n - 1 + 1 = n by omega]; exact hna)
  exact ⟨hm0, by rw [hlen, ← hnP', hL']⟩

/-- The oriented edges of the strands of a pass begin with the edge of its first strand, and the
path of the pass is these edges followed by the edge of the strand at which the pass ends. -/
theorem exists_passDarts_eq (s : (E × Bool) × ℕ) :
    ∃ t : List (E × Bool), (passStrands l k s).map Prod.fst = s.1 :: t ∧
      passDarts l k s = s.1 :: (t ++ [(nextOff l k s).1]) := by
  unfold passStrands passDarts nextOff
  split_ifs
  · exact ⟨[(l.next s).1], rfl, rfl⟩
  · exact ⟨[], rfl, rfl⟩

/-- The matrix of the path along the first `m` passes from the strands `g 0`, `g 1`, … is the
product of the matrices of these passes. -/
theorem pathMatrix_flatMap_passStrands {K : Type*} [Field K]
    (stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K) (a : (E × Bool) × ℕ) (m : ℕ) :
    pathMatrix Γ stepL stepR
        (((List.range m).flatMap fun i =>
          (passStrands l k ((nextOff l k)^[i] a)).map Prod.fst) ++ [((nextOff l k)^[m] a).1]) =
      ((List.range m).map fun i =>
        pathMatrix Γ stepL stepR (passDarts l k ((nextOff l k)^[i] a))).prod := by
  induction m with
  | zero => simp [pathMatrix]
  | succ m ih =>
    obtain ⟨t, h1, h2⟩ := exists_passDarts_eq l k ((nextOff l k)^[m] a)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, ← ih, h1, h2,
      Function.iterate_succ_apply', List.append_assoc, List.cons_append,
      pathMatrix_append]

/-- The number of oriented edges of the closed path of a strand is a period of the strand. -/
theorem next_iterate_length_route {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    l.next^[(l.route a).length] a = a ∧ 0 < (l.route a).length ∧
      l.route a = (List.range (l.route a).length).map fun i => (l.next^[i] a).1 := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l ha
  have hr := route_eq_map l hP h hmin
  have hlen : (l.route a).length = P + 1 := by rw [hr]; simp
  rw [hlen]
  exact ⟨h, Nat.succ_pos P, hr⟩

/-- **The monodromy around a curve is the product of the monodromies of its
passes.** -/
theorem loopMatrix_route_eq_prod {K : Type*} [Field K] (hk : ¬ Γ.IsLoop k)
    {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k)
    (stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K) :
    loopMatrix Γ stepL stepR (l.route a) =
      ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        pathMatrix Γ stepL stepR (passDarts l k ((nextOff l k)^[i] a))).prod := by
  obtain ⟨-, hpos, hr⟩ := next_iterate_length_route l ha
  obtain ⟨-, hflat⟩ := orbit_eq_flatMap l k hk ha hak
  have hmap : l.route a = ((List.range (Function.minimalPeriod (nextOff l k) a)).flatMap
      fun i => (passStrands l k ((nextOff l k)^[i] a)).map Prod.fst) := by
    rw [← List.map_flatMap, ← hflat, List.map_map]
    exact hr
  have htake : (l.route a).take 1 = [a.1] := by
    rw [hr]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hn, List.range_succ_eq_map]
    rfl
  rw [loopMatrix, htake, ← pathMatrix_flatMap_passStrands, Function.iterate_minimalPeriod,
    ← hmap]

/-- The product of a function once around the curve of a strand off `k` is the
product over its passes of the values at the strands of each pass. -/
theorem orbitProd_eq_prod {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M)
    (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    orbitProd l φ a =
      ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        ((passStrands l k ((nextOff l k)^[i] a)).map φ).prod).prod := by
  obtain ⟨-, hflat⟩ := orbit_eq_flatMap l k hk ha hak
  have h : orbitProd l φ a
      = (((List.range (l.route a).length).map fun i => l.next^[i] a).map φ).prod := by
    rw [List.map_map]
    rfl
  rw [h, hflat, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  rfl

/-- A strand off `k` on the curve of a strand `a` off `k` is met from `a` by
`nextOff`. -/
theorem exists_nextOff_iterate_eq (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) (i : ℕ) (hi : (l.next^[i] a).1.1 ≠ k) :
    ∃ j, (nextOff l k)^[j] a = l.next^[i] a := by
  obtain ⟨hper, hpos, -⟩ := next_iterate_length_route l ha
  obtain ⟨-, hflat⟩ := orbit_eq_flatMap l k hk ha hak
  have hmod : l.next^[i % (l.route a).length] a = l.next^[i] a :=
    Function.IsPeriodicPt.iterate_mod_apply hper i
  have hmem : l.next^[i] a ∈ (List.range (l.route a).length).map fun i => l.next^[i] a :=
    List.mem_map.2 ⟨i % (l.route a).length, List.mem_range.2 (Nat.mod_lt _ hpos), hmod⟩
  rw [hflat, List.mem_flatMap] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  refine ⟨j, ?_⟩
  unfold passStrands at hj
  split_ifs at hj with hnk
  · rcases List.mem_pair.1 hj with h | h
    · exact h.symm
    · exact absurd (h ▸ hnk) hi
  · exact (List.mem_singleton.1 hj).symm

/-- A strand met from a strand `a` by `nextOff` lies on the curve of `a`. -/
theorem exists_next_iterate_eq (j : ℕ) (a : (E × Bool) × ℕ) :
    ∃ i, l.next^[i] a = (nextOff l k)^[j] a := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := ih
    rw [Function.iterate_succ_apply', ← hi]
    unfold nextOff
    split_ifs
    · exact ⟨i + 2, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']⟩
    · exact ⟨i + 1, by rw [Function.iterate_succ_apply']⟩

end FlipOrbit

section FlipSame

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (k : E)

/-- In the flipped chart `nextOff` leads from a strand off `k` to the same strands
as before the flip. -/
theorem nextOff_flipped_iterate (hk : ¬ Γ.IsLoop k) (n : ℕ) {a : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    (nextOff (flipped l k) k)^[n] a = (nextOff l k)^[n] a := by
  have _ := ha
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (flipPass_passDarts_of_fst_ne l k hk (fst_nextOff_iterate_ne l k hk n hak)).2

/-- In the flipped chart `nextOff` returns to a strand off `k` after the same
number of steps as before the flip. -/
theorem minimalPeriod_nextOff_flipped (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    Function.minimalPeriod (nextOff (flipped l k) k) a =
      Function.minimalPeriod (nextOff l k) a := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [nextOff_flipped_iterate l k hk n ha hak]

/-- The reverse of a strand off `k` is the same strand in the flipped chart. -/
theorem srev_flipped {a : (E × Bool) × ℕ} (hak : a.1.1 ≠ k) :
    srev (flipped l k) a = srev l a := by
  unfold srev
  rw [width_flipped l k a.1 hak]

omit [Fintype E] [DecidableEq E] in
/-- A turn at the end of an oriented edge `d` leads to one of the two ends other than
`otherEnd d` at the vertex where `d` arrives. -/
theorem turn_eq_rot_otherEnd (Γ : TrivalentRibbonGraph E) {d x : E × Bool}
    (hx : x = Γ.left d ∨ x = Γ.right d) :
    x = Γ.rot (otherEnd d) ∨ x = Γ.rot (Γ.rot (otherEnd d)) := by
  rcases hx with rfl | rfl
  · right
    have h := (left_eq_iff Γ d (Γ.left d)).1 rfl
    rw [← h, Γ.rot_rot_rot]
  · left
    exact right_apply Γ d

omit [Fintype E] [DecidableEq E] in
/-- An end of an edge that is not a loop is not reached from an end of the edge by turning
around its vertex. -/
theorem ne_rot_of_fst_eq (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    {x y : E × Bool} (hx : x.1 = k) (hy : y.1 = k) :
    y ≠ Γ.rot x ∧ y ≠ Γ.rot (Γ.rot x) := by
  obtain ⟨e, b⟩ := x
  obtain ⟨e', b'⟩ := y
  obtain rfl : e = k := hx
  obtain rfl : e' = e := hy
  obtain ⟨-, ⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩⟩ := ends_ne Γ e' h
  cases b <;> cases b'
  · exact ⟨a1, a2⟩
  · exact ⟨a5, a6⟩
  · exact ⟨a3, a4⟩
  · exact ⟨a7, a8⟩

omit [Fintype E] [DecidableEq E] in
/-- The ends other than `u` at the vertex of an end `u` of an edge that is not a loop are
different from the ends other than `otherEnd u` at the other vertex of the edge. -/
theorem rot_ne_rot_otherEnd (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    (u : E × Bool) (hu : u.1 = k) :
    Γ.rot u ≠ Γ.rot (otherEnd u) ∧ Γ.rot u ≠ Γ.rot (Γ.rot (otherEnd u)) ∧
      Γ.rot (Γ.rot u) ≠ Γ.rot (otherEnd u) ∧
      Γ.rot (Γ.rot u) ≠ Γ.rot (Γ.rot (otherEnd u)) := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  obtain ⟨⟨-, h2, h3, h4, h5, -⟩, -, -⟩ := ends_ne Γ e h
  cases b
  · exact ⟨h2, h3, h4, h5⟩
  · exact ⟨h2.symm, h4.symm, h3.symm, h5.symm⟩

/-- The strand that follows a strand runs along the oriented edge reached by a left or a right
turn. -/
theorem fst_next_eq_left_or_right (s : (E × Bool) × ℕ) :
    (l.next s).1 = Γ.left s.1 ∨ (l.next s).1 = Γ.right s.1 := by
  unfold ATropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two strands whose curves run along the same oriented edges at every step keep their
distance all along their curves. -/
theorem snd_iterate_sub_of_fst_iterate_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) (i : ℕ) :
    ((l.next^[i] u).2 : ℤ) - (l.next^[i] v).2 = (u.2 : ℤ) - v.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := h (i + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1 ⊢
    rw [← ih]
    exact snd_next_sub_snd_next l (iterate_mem_strands l i hu) (iterate_mem_strands l i hv)
      (h i) h1

/-- Two strands whose curves run along the same oriented edges at every step return to
themselves together. -/
theorem iterate_eq_self_of_fst_iterate_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) {n : ℕ}
    (hn : l.next^[n] u = u) : l.next^[n] v = v := by
  have h0 : u.1 = v.1 := h 0
  have h1 := h n
  have h2 := snd_iterate_sub_of_fst_iterate_eq l hu hv h n
  rw [hn] at h1 h2
  exact Prod.ext (h1.symm.trans h0) (by omega)

/-- Two strands whose curves run along the same oriented edges at every step have the same
closed path. -/
theorem route_eq_of_fst_iterate_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) :
    l.route u = l.route v := by
  obtain ⟨P, hP, hret, hmin⟩ := exists_period l hu
  have hret' : l.next^[P + 1] v = v := iterate_eq_self_of_fst_iterate_eq l hu hv h hret
  have hmin' : ∀ j < P, l.next^[j + 1] v ≠ v := fun j hj hjv =>
    hmin j hj (iterate_eq_self_of_fst_iterate_eq l hv hu (fun i => (h i).symm) hjv)
  rw [route_eq_map l hP hret hmin, route_eq_map l hP hret' hmin']
  exact List.map_congr_left fun i _ => h i

/-- The strand at which a curve next runs along an edge other than `k` is the first or the
second strand after the given one. -/
theorem nextOff_eq_iterate (s : (E × Bool) × ℕ) :
    nextOff l k s = l.next^[if (l.next s).1.1 = k then 2 else 1] s := by
  unfold nextOff
  split_ifs <;> rfl

/-- Two strands whose curves run along the same oriented edges at every step are led by
`nextOff` to two such strands. -/
theorem fst_iterate_nextOff_eq {u v : (E × Bool) × ℕ}
    (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) (i : ℕ) :
    (l.next^[i] (nextOff l k u)).1 = (l.next^[i] (nextOff l k v)).1 := by
  have h1 : (l.next u).1 = (l.next v).1 := h 1
  rw [nextOff_eq_iterate, nextOff_eq_iterate, ← h1, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply]
  exact h _

/-- Two strands whose curves run along the same oriented edges at every step are led by the
iterates of `nextOff` along the same oriented edges. -/
theorem fst_nextOff_iterate_eq_of_fst_iterate_eq (j : ℕ) :
    ∀ {u v : (E × Bool) × ℕ}, (∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) →
      ((nextOff l k)^[j] u).1 = ((nextOff l k)^[j] v).1 := by
  induction j with
  | zero => exact fun h => h 0
  | succ j ih =>
    intro u v h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fst_iterate_nextOff_eq l k h)

/-- For an edge `k` that is not a loop, let two strands run along one oriented edge, and let
the strands at which their curves next run along an edge other than `k` run along one oriented
edge. Then the strands that follow the two strands run both along `k`, or both along other
edges. -/
theorem fst_next_eq_iff_of_fst_nextOff_eq (hk : ¬ Γ.IsLoop k) {u v : (E × Bool) × ℕ}
    (h0 : u.1 = v.1) (h1 : (nextOff l k u).1 = (nextOff l k v).1) :
    (l.next u).1.1 = k ↔ (l.next v).1.1 = k := by
  have key : ∀ {u v : (E × Bool) × ℕ}, u.1 = v.1 → (nextOff l k u).1 = (nextOff l k v).1 →
      (l.next u).1.1 = k → (l.next v).1.1 = k := by
    intro u v h0 h1 hu
    by_contra hv
    have e1 : nextOff l k u = l.next (l.next u) := if_pos hu
    have e2 : nextOff l k v = l.next v := if_neg hv
    rw [e1, e2] at h1
    have t1 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l u)
    have t2 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l v)
    have t3 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l (l.next u))
    rw [← h0] at t2
    rw [h1] at t3
    obtain ⟨n1, n2, n3, n4⟩ := rot_ne_rot_otherEnd Γ k hk (l.next u).1 hu
    rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
    · exact hv (by rw [t2, ← t1]; exact hu)
    · have hy : (l.next v).1 = Γ.rot (l.next u).1 := by rw [t2, ← t1]
      rcases t3 with t3 | t3
      · exact n1 (hy.symm.trans t3)
      · exact n2 (hy.symm.trans t3)
    · have hy : (l.next v).1 = Γ.rot (Γ.rot (l.next u).1) := by
        rw [t1, Γ.rot_rot_rot, t2]
      rcases t3 with t3 | t3
      · exact n3 (hy.symm.trans t3)
      · exact n4 (hy.symm.trans t3)
    · exact hv (by rw [t2, ← t1]; exact hu)
  exact ⟨key h0 h1, key h0.symm h1.symm⟩

/-- For an edge `k` that is not a loop, two strands along one oriented edge that are both
followed by strands along `k` are followed by strands along the same oriented edge. -/
theorem fst_next_eq_of_fst_eq (hk : ¬ Γ.IsLoop k) {u v : (E × Bool) × ℕ} (h0 : u.1 = v.1)
    (hu : (l.next u).1.1 = k) (hv : (l.next v).1.1 = k) : (l.next u).1 = (l.next v).1 := by
  have t1 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l u)
  have t2 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l v)
  rw [← h0] at t2
  rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
  · rw [t1, t2]
  · exact absurd (by rw [t2, t1]) (ne_rot_of_fst_eq Γ k hk hu hv).1
  · exact absurd (by rw [t1, t2]) (ne_rot_of_fst_eq Γ k hk hv hu).1
  · rw [t1, t2]

/-- For an edge `k` that is not a loop, two strands along edges other than `k` that are led by
the iterates of `nextOff` along the same oriented edges run along the same oriented edges at
every step of their curves. -/
theorem fst_iterate_eq_of_fst_nextOff_iterate_eq (hk : ¬ Γ.IsLoop k) (i : ℕ) :
    ∀ {u v : (E × Bool) × ℕ},
      (∀ j, ((nextOff l k)^[j] u).1 = ((nextOff l k)^[j] v).1) →
        (l.next^[i] u).1 = (l.next^[i] v).1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u v h
    have h0 : u.1 = v.1 := h 0
    have h1 : (nextOff l k u).1 = (nextOff l k v).1 := h 1
    have hQ : ∀ j, ((nextOff l k)^[j] (nextOff l k u)).1 =
        ((nextOff l k)^[j] (nextOff l k v)).1 := fun j => h (j + 1)
    have hiff := fst_next_eq_iff_of_fst_nextOff_eq l k hk h0 h1
    rcases i with _ | i
    · exact h0
    by_cases hc : (l.next u).1.1 = k
    · have hc' : (l.next v).1.1 = k := hiff.1 hc
      have e1 : nextOff l k u = l.next (l.next u) := if_pos hc
      have e2 : nextOff l k v = l.next (l.next v) := if_pos hc'
      rcases i with _ | i
      · exact fst_next_eq_of_fst_eq l k hk h0 hc hc'
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Function.iterate_succ_apply, Function.iterate_succ_apply, ← e1, ← e2]
        exact ih i (by omega) hQ
    · have hc' : ¬ (l.next v).1.1 = k := fun e => hc (hiff.2 e)
      have e1 : nextOff l k u = l.next u := if_neg hc
      have e2 : nextOff l k v = l.next v := if_neg hc'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← e1, ← e2]
      exact ih i (by omega) hQ

/-- **Parallel strands are parallel in the flipped chart.** For an edge `k` that is
not a loop and two strands along other edges, the closed paths of the two strands are the same
before the flip exactly when they are the same after it. -/
theorem route_flipped_eq_iff (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    (flipped l k).route a = (flipped l k).route b ↔ l.route a = l.route b := by
  have ha' : a ∈ (flipped l k).strands := (mem_strands_flipped l k a hak).2 ha
  have hb' : b ∈ (flipped l k).strands := (mem_strands_flipped l k b hbk).2 hb
  have hk' : ¬ (Γ.flip k).IsLoop k := not_isLoop_flip Γ k hk
  constructor
  · intro h
    refine route_eq_of_fst_iterate_eq l ha hb fun i =>
      fst_iterate_eq_of_fst_nextOff_iterate_eq l k hk i fun j => ?_
    rw [← nextOff_flipped_iterate l k hk j ha hak, ← nextOff_flipped_iterate l k hk j hb hbk]
    exact fst_nextOff_iterate_eq_of_fst_iterate_eq (flipped l k) k j
      (fst_iterate_eq_of_route_eq (flipped l k) ha' hb' h)
  · intro h
    refine route_eq_of_fst_iterate_eq (flipped l k) ha' hb' fun i =>
      fst_iterate_eq_of_fst_nextOff_iterate_eq (flipped l k) k hk' i fun j => ?_
    rw [nextOff_flipped_iterate l k hk j ha hak, nextOff_flipped_iterate l k hk j hb hbk]
    exact fst_nextOff_iterate_eq_of_fst_iterate_eq l k j (fst_iterate_eq_of_route_eq l ha hb h)

/-- The number of curves parallel to the curve of a strand off `k` is the same in
the flipped chart. -/
theorem mult_flipped (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) : (flipped l k).mult a = l.mult a := by
  have ha' : a ∈ (flipped l k).strands := (mem_strands_flipped l k a hak).2 ha
  unfold ATropicalPoint.mult
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht', hr⟩
    have htk : t.1.1 ≠ k := by
      rw [fst_eq_of_route_eq (flipped l k) ht' ha' hr]
      exact hak
    have ht : t ∈ l.strands := (mem_strands_flipped l k t htk).1 ht'
    exact ⟨ht, (route_flipped_eq_iff l k hk ht htk ha hak).1 hr⟩
  · rintro ⟨ht, hr⟩
    have htk : t.1.1 ≠ k := by
      rw [fst_eq_of_route_eq l ht ha hr]
      exact hak
    exact ⟨(mem_strands_flipped l k t htk).2 ht, (route_flipped_eq_iff l k hk ht htk ha hak).2 hr⟩

/-- The closed paths of the strands of one curve have the same class. -/
theorem routeClass_route_iterate (n : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    routeClass (l.route (l.next^[n] s)) = routeClass (l.route s) := by
  rw [route_iterate l n hs, routeClass_eq_iff]
  exact Or.inl (List.IsRotated.symm ⟨n, rfl⟩)

/-- The closed path of a strand run in the opposite direction has the class of the closed path
of the strand. -/
theorem routeClass_route_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    routeClass (l.route (srev l s)) = routeClass (l.route s) := by
  rw [routeClass_eq_iff, ← route_srev l hs]
  exact Or.inr ⟨1, rfl⟩

/-- The closed paths of the strands met from a strand by `nextOff` have the class of the closed
path of the strand. -/
theorem routeClass_route_nextOff_iterate (j : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    routeClass (l.route ((nextOff l k)^[j] s)) = routeClass (l.route s) := by
  obtain ⟨i, hi⟩ := exists_next_iterate_eq l k j s
  rw [← hi, routeClass_route_iterate l i hs]

/-- If the closed path of a strand `a` off `k` is that of a strand `b` off `k`, read from
another oriented edge, then `nextOff` leads from `a` to a strand with the closed path of `b`. -/
theorem exists_route_nextOff_iterate_eq (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k)
    (h : l.route a ~r l.route b) : ∃ j, l.route ((nextOff l k)^[j] a) = l.route b := by
  obtain ⟨n, hn⟩ := h
  rw [← route_iterate l n ha] at hn
  have hi : (l.next^[n] a).1.1 ≠ k := by
    rw [fst_eq_of_route_eq l (iterate_mem_strands l n ha) hb hn]
    exact hbk
  obtain ⟨j, hj⟩ := exists_nextOff_iterate_eq l k hk ha hak n hi
  exact ⟨j, by rw [hj, hn]⟩

/-- Two strands off `k` lie on parallel curves, in either direction, exactly when
`nextOff` leads from the first to a strand with the closed path of the second or of its
reverse. -/
theorem routeClass_eq_iff_nextOff (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    routeClass (l.route a) = routeClass (l.route b) ↔
      (∃ j, l.route ((nextOff l k)^[j] a) = l.route b) ∨
        ∃ j, l.route ((nextOff l k)^[j] a) = l.route (srev l b) := by
  have hsb : srev l b ∈ l.strands := srev_mem_strands l hb
  have hsbk : (srev l b).1.1 ≠ k := hbk
  constructor
  · intro h
    rcases (routeClass_eq_iff _ _).1 h with h | h
    · exact Or.inl (exists_route_nextOff_iterate_eq l k hk ha hak hb hbk h)
    · rw [← route_srev l hb] at h
      exact Or.inr (exists_route_nextOff_iterate_eq l k hk ha hak hsb hsbk
        (h.trans (List.IsRotated.symm ⟨1, rfl⟩)))
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · rw [← hj, routeClass_route_nextOff_iterate l k j ha]
    · rw [← routeClass_route_srev l hb, ← hj, routeClass_route_nextOff_iterate l k j ha]

/-- **The classes of parallel curves are the same in the flipped chart.** -/
theorem routeClass_flipped_eq_iff (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    routeClass ((flipped l k).route a) = routeClass ((flipped l k).route b) ↔
      routeClass (l.route a) = routeClass (l.route b) := by
  have hsbk : (srev l b).1.1 ≠ k := hbk
  have key : ∀ (j : ℕ) {c : (E × Bool) × ℕ}, c ∈ l.strands → c.1.1 ≠ k →
      ((flipped l k).route ((nextOff l k)^[j] a) = (flipped l k).route c ↔
        l.route ((nextOff l k)^[j] a) = l.route c) := fun j _ hc hck =>
    route_flipped_eq_iff l k hk (nextOff_iterate_mem_strands l k j ha)
      (fst_nextOff_iterate_ne l k hk j hak) hc hck
  rw [routeClass_eq_iff_nextOff (flipped l k) k (not_isLoop_flip Γ k hk)
      ((mem_strands_flipped l k a hak).2 ha) hak ((mem_strands_flipped l k b hbk).2 hb) hbk,
    routeClass_eq_iff_nextOff l k hk ha hak hb hbk, srev_flipped l k hbk]
  simp only [nextOff_flipped_iterate l k hk _ ha hak, key _ hb hbk,
    key _ (srev_mem_strands l hb) hsbk]

/-- Every curve has a strand along an edge other than `k`, when `k` is not a
loop. -/
theorem exists_routeClass_eq_of_mem (hk : ¬ Γ.IsLoop k) {s : (E × Bool) × ℕ}
    (hs : s ∈ l.strands) :
    ∃ a ∈ l.strands, a.1.1 ≠ k ∧ routeClass (l.route a) = routeClass (l.route s) :=
  ⟨nextOff l k s, nextOff_mem_strands l k hs, fst_nextOff_ne l k hk s,
    routeClass_route_nextOff_iterate l k 1 hs⟩

end FlipSame

section FlipTrace

variable {K : Type*} [Field K]

/-- The product of the scalar multiples `c i • (G i * M i * (G (i + 1))⁻¹)`, `i < m`, of
conjugates by invertible matrices telescopes: it is the product of the scalars times
`G 0 * (M 0 * ⋯ * M (m - 1)) * (G m)⁻¹`. -/
theorem prod_map_smul_conj (c : ℕ → K) (G M : ℕ → Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (hG : ∀ i, IsUnit (G i).det) :
    ((List.range m).map fun i => c i • (G i * M i * (G (i + 1))⁻¹)).prod =
      ((List.range m).map c).prod • (G 0 * ((List.range m).map M).prod * (G m)⁻¹) := by
  induction m with
  | zero => simp [Matrix.mul_nonsing_inv _ (hG 0)]
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih]
    rw [smul_mul_smul_comm]
    congr 1
    calc G 0 * ((List.range m).map M).prod * (G m)⁻¹ * (G m * M m * (G (m + 1))⁻¹)
        = G 0 * ((List.range m).map M).prod * ((G m)⁻¹ * G m) * M m * (G (m + 1))⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = G 0 * (((List.range m).map M).prod * M m) * (G (m + 1))⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ (hG m), Matrix.mul_one, Matrix.mul_assoc (G 0)]

/-- The powers of a conjugate `G * P * G⁻¹` by an invertible matrix are the conjugates of the
powers of `P`. -/
theorem conj_nonsing_inv_pow (G P : Matrix (Fin 2) (Fin 2) K) (hG : IsUnit G.det) (n : ℕ) :
    (G * P * G⁻¹) ^ n = G * P ^ n * G⁻¹ := by
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv _ hG]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc G * P ^ n * G⁻¹ * (G * P * G⁻¹) = G * P ^ n * (G⁻¹ * G) * P * G⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = G * (P ^ n * P) * G⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, Matrix.mul_assoc G]

/-- **Telescoping.** If every matrix `M i` is replaced by a scalar multiple of its
conjugate `G i * M i * (G (i + 1))⁻¹` by invertible matrices, and the last of the matrices `G`
is the first, the traces of the powers of the product are multiplied by the powers of the
product of the scalars. -/
theorem trace_pow_prod_conj (c : ℕ → K) (G M : ℕ → Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (hG : ∀ i, IsUnit (G i).det) (hm : G m = G 0) (n : ℕ) :
    Matrix.trace (((List.range m).map fun i => c i • (G i * M i * (G (i + 1))⁻¹)).prod ^ n) =
      ((List.range m).map c).prod ^ n * Matrix.trace (((List.range m).map M).prod ^ n) := by
  rw [prod_map_smul_conj c G M m hG, hm, smul_pow, conj_nonsing_inv_pow _ _ (hG 0),
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ (hG 0),
    Matrix.one_mul]

end FlipTrace

section FlipScalars

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)
  {K : Type*} [Field K]

/-- The scalar of a path that enters the quadrilateral of the edge `k` along the oriented edge
`d` and leaves it along the oriented edge `e`: with the ends `(k, false), p, q` and
`(k, true), r, s` at the two vertices of `k`, it is `(1 + (x k)⁻¹)⁻¹` when the path crosses
between the sides `p` and `r`, `1 + x k` when it crosses between the sides `q` and `s`, and `1`
otherwise. -/
def crossScalar (x : E → K) (d e : E × Bool) : K :=
  if (otherEnd d = Γ.rot (k, false) ∧ e = Γ.rot (k, true)) ∨
      (otherEnd d = Γ.rot (k, true) ∧ e = Γ.rot (k, false)) then (1 + (x k)⁻¹)⁻¹
  else if (otherEnd d = Γ.rot (Γ.rot (k, false)) ∧ e = Γ.rot (Γ.rot (k, true))) ∨
      (otherEnd d = Γ.rot (Γ.rot (k, true)) ∧ e = Γ.rot (Γ.rot (k, false))) then 1 + x k
  else 1

omit [Fintype E] in
/-- The scalar of a crossing is the same for the path run backwards. -/
theorem crossScalar_otherEnd (hk : ¬ Γ.IsLoop k) (x : E → K) (d e : E × Bool) :
    crossScalar Γ k x (otherEnd e) (otherEnd d) = crossScalar Γ k x d e := by
  -- the hypothesis `hk` is not needed: the two conditions are symmetric in the two ends
  have _ := hk
  unfold crossScalar
  rw [otherEnd_otherEnd]
  exact if_congr (by tauto) rfl (if_congr (by tauto) rfl rfl)

variable {Γ}

omit [Fintype E] in
/-- The scalar of two paths before and after the flip that correspond as `FlipPass` lists is the
scalar of the crossing from their first oriented edge to their last. -/
theorem flipScalar_eq_crossScalar_of_flipPass (hk : ¬ Γ.IsLoop k) (x : E → K)
    {d e : E × Bool} {ρ ρ' : List (E × Bool)} (h : FlipPass Γ k d e ρ ρ') :
    flipScalar Γ k x d ρ ρ' = crossScalar Γ k x d e := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  cases h
  case away hd hp hq hr hs he => simp [flipScalar, crossScalar, hp, hq, hr, hs]
  case pq h => simp [flipScalar, crossScalar, h, hpq, hpq.symm, hpr, hps, hqr, hqs]
  case ps h => simp [flipScalar, crossScalar, h, hpq, hpr, hps, hps.symm, hqs.symm, hrs.symm]
  case pr h => simp [flipScalar, crossScalar, h, hpr, hpr.symm]
  case qp h => simp [flipScalar, crossScalar, h, hpq, hpq.symm, hpr, hps, hqr, hqs]
  case qs h => simp [flipScalar, crossScalar, h, hpq.symm, hps.symm, hqr, hqs, hqs.symm, hrs.symm]
  case qr h => simp [flipScalar, crossScalar, h, hpq.symm, hpr.symm, hqr, hqr.symm, hqs, hrs]
  case rs h =>
    simp [flipScalar, crossScalar, h, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs, hrs.symm]
  case rq h => simp [flipScalar, crossScalar, h, hpq.symm, hpr.symm, hqr, hqr.symm, hqs, hrs]
  case rp h => simp [flipScalar, crossScalar, h, hpr, hpr.symm]
  case sr h =>
    simp [flipScalar, crossScalar, h, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs, hrs.symm]
  case sq h => simp [flipScalar, crossScalar, h, hpq.symm, hps.symm, hqr, hqs, hqs.symm, hrs.symm]
  case sp h => simp [flipScalar, crossScalar, h, hpq, hpr, hps, hps.symm, hqs.symm, hrs.symm]

/-- The scalar of the monodromies of a pass before and after the flip is the scalar
of its crossing. -/
theorem flipScalar_passDarts (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (hsk : s.1.1 ≠ k) :
    flipScalar Γ k x s.1 (passDarts l k s) (passDarts (flipped l k) k s) =
      crossScalar Γ k x s.1 (nextOff l k s).1 :=
  flipScalar_eq_crossScalar_of_flipPass k hk x (flipPass_passDarts l k hk hs hsk).1

/-- The strand that precedes a strand on its curve. -/
def pred (l : ATropicalPoint Γ) (t : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  srev l (l.next (srev l t))

/-- The strand that precedes a strand is a strand, and the strand follows it. -/
theorem next_pred (l : ATropicalPoint Γ) {t : (E × Bool) × ℕ} (ht : t ∈ l.strands) :
    pred l t ∈ l.strands ∧ l.next (pred l t) = t ∧ pred l (l.next t) = t := by
  have h1 := srev_mem_strands l ht
  refine ⟨srev_mem_strands l (next_mem_strands l h1), ?_, ?_⟩
  · unfold pred
    rw [next_srev_next l h1, srev_srev l ht]
  · unfold pred
    rw [next_srev_next l ht, srev_srev l ht]

/-- The strand that precedes a strand is the strand reached from it one step before it
returns to itself. -/
theorem pred_eq_iterate (l : ATropicalPoint Γ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands)
    {P : ℕ} (h : l.next^[P + 1] s = s) : pred l s = l.next^[P] s := by
  obtain ⟨h1, h2, -⟩ := next_pred l hs
  refine next_injOn l (Finset.mem_coe.2 h1) (Finset.mem_coe.2 (iterate_mem_strands l P hs)) ?_
  rw [h2, ← Function.iterate_succ_apply' l.next P s, h]

/-- The product of the values of a function along the list of the first `n` numbers is its
product over the finite set of these numbers. -/
theorem prod_map_range_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.prod_range_succ, Finset.prod_range_succ, ih]

/-- On a curve that returns to the strand `a` after `N` steps, the strand reached from the
reverse of `a` after `i ≤ N` steps is the reverse of the strand reached from `a` after the
remaining `N - i` steps. -/
theorem next_iterate_srev_eq (l : ATropicalPoint Γ) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    {N : ℕ} (hN : l.next^[N] a = a) {i : ℕ} (hi : i ≤ N) :
    l.next^[i] (srev l a) = srev l (l.next^[N - i] a) := by
  have h1 := next_iterate_srev l i (iterate_mem_strands l (N - i) ha)
  rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi, hN] at h1

/-- The weight of a strand for the flip at `k`: the scalar of the crossing for a strand along
`k` in the direction `(k, false)` of a curve that crosses the quadrilateral, `1` for all other
strands. -/
def crossWeight (l : ATropicalPoint Γ) (x : E → K) (t : (E × Bool) × ℕ) : K :=
  if t.1 = (k, false) then crossScalar Γ k x (pred l t).1 (l.next t).1 else 1

/-- The product of a function around the curve of the reverse of a strand is the
product around the curve of the strand of the function of the reversed strands. -/
theorem orbitProd_srev (l : ATropicalPoint Γ) {M : Type*} [CommMonoid M]
    (φ : (E × Bool) × ℕ → M) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    orbitProd l φ (srev l a) = orbitProd l (fun t => φ (srev l t)) a := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l ha
  obtain ⟨h', hmin'⟩ := period_srev l ha h hmin
  have hlen : (l.route a).length = P + 1 := by
    rw [route_eq_map l hP h hmin, List.length_map, List.length_range]
  have hlen' : (l.route (srev l a)).length = P + 1 := by
    rw [route_eq_map l hP h' hmin', List.length_map, List.length_range]
  unfold orbitProd
  rw [hlen, hlen', prod_map_range_eq_prod_range, prod_map_range_eq_prod_range,
    Finset.prod_range_succ', Finset.prod_range_succ' _ P]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => φ (srev l (l.next^[j + 1] a))) P]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [next_iterate_srev_eq l ha h (Nat.succ_le_succ hi.le)]
  have h1 : P + 1 - (i + 1) = P - 1 - i + 1 := by omega
  rw [h1]

/-- The weight of a strand for the flip depends only on its closed path. -/
theorem crossWeight_eq_of_route_eq (l : ATropicalPoint Γ) (x : E → K)
    {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands) (ht : t ∈ l.strands)
    (h : l.route s = l.route t) : crossWeight k l x s = crossWeight k l x t := by
  obtain ⟨P, hP, hp, hmin⟩ := exists_period l hs
  obtain ⟨Q, hQ, hq, hmin'⟩ := exists_period l ht
  have hPQ : P = Q := by
    have h1 := congrArg List.length h
    rw [route_eq_map l hP hp hmin, route_eq_map l hQ hq hmin', List.length_map,
      List.length_map, List.length_range, List.length_range] at h1
    exact Nat.succ_injective h1
  subst hPQ
  have h1 := fst_iterate_eq_of_route_eq l hs ht h 1
  rw [Function.iterate_one] at h1
  unfold crossWeight
  rw [fst_eq_of_route_eq l hs ht h, pred_eq_iterate l hs hp, pred_eq_iterate l ht hq,
    fst_iterate_eq_of_route_eq l hs ht h P, h1]

omit [Fintype E] in
/-- The scalar of a crossing is `1` for a path that turns at a vertex, when `k` is not a loop:
a crossing leaves the quadrilateral of `k` at the vertex where it did not enter. -/
theorem crossScalar_left_right (hk : ¬ Γ.IsLoop k) (x : E → K) (d : E × Bool) :
    crossScalar Γ k x d (Γ.left d) = 1 ∧ crossScalar Γ k x d (Γ.right d) = 1 := by
  obtain ⟨⟨-, -, h3, h4, -, -⟩, ⟨-, -, -, h10⟩, ⟨-, h12, -, -⟩⟩ := ends_ne Γ k hk
  have hl : Γ.rot (Γ.left d) = otherEnd d := (left_eq_iff Γ _ _).1 rfl
  have hr : Γ.right d = Γ.rot (otherEnd d) := right_apply Γ d
  constructor
  · unfold crossScalar
    rw [if_neg, if_neg]
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h', Γ.rot_rot_rot] at hl
        exact h12 hl
      · rw [h, h', Γ.rot_rot_rot] at hl
        exact h10 hl
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h'] at hl
        exact h3 hl.symm
      · rw [h, h'] at hl
        exact h4 hl
  · unfold crossScalar
    rw [if_neg, if_neg]
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h', Γ.rot_rot_rot] at hr
        exact h10 hr.symm
      · rw [h, h', Γ.rot_rot_rot] at hr
        exact h12 hr.symm
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h'] at hr
        exact h4 hr.symm
      · rw [h, h'] at hr
        exact h3 hr

/-- A strand along an edge other than `k` and its reverse have weight `1` for the flip at
`k`. -/
theorem crossWeight_mul_srev_of_fst_ne (l : ATropicalPoint Γ) (x : E → K)
    {b : (E × Bool) × ℕ} (hbk : b.1.1 ≠ k) :
    crossWeight k l x b * crossWeight k l x (srev l b) = 1 := by
  have h1 : crossWeight k l x b = 1 := if_neg fun h => hbk (congrArg Prod.fst h)
  have h2 : crossWeight k l x (srev l b) = 1 :=
    if_neg fun h => hbk (congrArg Prod.fst h : (otherEnd b.1).1 = k)
  rw [h1, h2, one_mul]

/-- The weights of a strand along `k` and of its reverse multiply to the scalar of the crossing
from the strand before it to the strand after it. -/
theorem crossWeight_next_mul_srev (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {b : (E × Bool) × ℕ} (hb : b ∈ l.strands) (h : (l.next b).1.1 = k) :
    crossWeight k l x (l.next b) * crossWeight k l x (srev l (l.next b)) =
      crossScalar Γ k x b.1 (l.next (l.next b)).1 := by
  have ht : l.next b ∈ l.strands := next_mem_strands l hb
  obtain ⟨-, -, hpred⟩ := next_pred l hb
  have hfst : (l.next b).1 = (k, (l.next b).1.2) := Prod.ext h rfl
  cases hc : (l.next b).1.2 with
  | false =>
    rw [hc] at hfst
    have h1 : crossWeight k l x (l.next b) =
        crossScalar Γ k x (pred l (l.next b)).1 (l.next (l.next b)).1 := if_pos hfst
    have h2 : crossWeight k l x (srev l (l.next b)) = 1 := by
      refine if_neg fun h' => ?_
      have h3 : otherEnd (l.next b).1 = (k, false) := h'
      rw [hfst] at h3
      exact Bool.noConfusion (congrArg Prod.snd h3 : true = false)
    rw [h1, h2, mul_one, hpred]
  | true =>
    rw [hc] at hfst
    have h1 : crossWeight k l x (l.next b) = 1 := by
      refine if_neg fun h' => ?_
      rw [hfst] at h'
      exact Bool.noConfusion (congrArg Prod.snd h' : true = false)
    have h3 : (srev l (l.next b)).1 = (k, false) := by
      show otherEnd (l.next b).1 = (k, false)
      rw [hfst]
      rfl
    have h2 : crossWeight k l x (srev l (l.next b)) =
        crossScalar Γ k x (pred l (srev l (l.next b))).1 (l.next (srev l (l.next b))).1 :=
      if_pos h3
    have h4 : pred l (srev l (l.next b)) = srev l (l.next (l.next b)) := by
      unfold pred
      rw [srev_srev l ht]
    rw [h1, h2, one_mul, h4, next_srev_next l hb]
    exact crossScalar_otherEnd Γ k hk x b.1 (l.next (l.next b)).1

/-- The scalar of the crossing of a pass from a strand off `k` is the product of the weights of
the strands of the pass and of their reverses. -/
theorem prod_passStrands_crossWeight (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {b : (E × Bool) × ℕ} (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    ((passStrands l k b).map fun t => crossWeight k l x t * crossWeight k l x (srev l t)).prod =
      crossScalar Γ k x b.1 (nextOff l k b).1 := by
  by_cases h : (l.next b).1.1 = k
  · have hp : passStrands l k b = [b, l.next b] := if_pos h
    have hn : nextOff l k b = l.next (l.next b) := if_pos h
    rw [hp, hn, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, crossWeight_mul_srev_of_fst_ne k l x hbk, one_mul]
    exact crossWeight_next_mul_srev k l hk x hb h
  · have hp : passStrands l k b = [b] := if_neg h
    have hn : nextOff l k b = l.next b := if_neg h
    rw [hp, hn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      crossWeight_mul_srev_of_fst_ne k l x hbk]
    have hturn : (l.next b).1 = Γ.left b.1 ∨ (l.next b).1 = Γ.right b.1 := by
      unfold ATropicalPoint.next
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hturn with h' | h'
    · rw [h']
      exact (crossScalar_left_right k hk x b.1).1.symm
    · rw [h']
      exact (crossScalar_left_right k hk x b.1).2.symm

/-- **The scalars of the passes of a curve and the weights of its strands.** For a
strand `a` off `k`, the product of the scalars of the crossings of the passes of the curve of
`a` is the product of the weights of the strands of the curve in both directions. -/
theorem prod_crossScalar_eq (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        crossScalar Γ k x ((nextOff l k)^[i] a).1 ((nextOff l k)^[i + 1] a).1).prod =
      orbitProd l (crossWeight k l x) a * orbitProd l (crossWeight k l x) (srev l a) := by
  have hmul : orbitProd l (crossWeight k l x) a *
      orbitProd l (fun t => crossWeight k l x (srev l t)) a =
      orbitProd l (fun t => crossWeight k l x t * crossWeight k l x (srev l t)) a := by
    unfold orbitProd
    rw [← List.prod_map_mul]
  rw [orbitProd_srev l _ ha, hmul, orbitProd_eq_prod l k _ hk ha hak]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.iterate_succ_apply']
  exact (prod_passStrands_crossWeight k l hk x (nextOff_iterate_mem_strands l k i ha)
    (fst_nextOff_iterate_ne l k hk i hak)).symm


/-- The product over the positions below `W` of a weight that is `c` on the positions from `a`
up to `b` and `1` elsewhere is `c ^ (b - a)`. -/
theorem prod_range_ite_and {M : Type*} [CommMonoid M] (c : M) (a : ℕ) {b W : ℕ}
    (hb : b ≤ W) :
    ∏ j ∈ Finset.range W, (if a ≤ j ∧ j < b then c else 1) = c ^ (b - a) := by
  have h : (Finset.range W).filter (fun j => a ≤ j ∧ j < b) = Finset.Ico a b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, h, Nat.card_Ico]

/-- The product over the positions below `W` of a weight that is `A` on the positions from `n`
up to `m`, `B` on the positions from `m` up to `n`, and `1` elsewhere. -/
theorem prod_range_ite_ite {M : Type*} [CommMonoid M] (A B : M) {m n W : ℕ} (hm : m ≤ W)
    (hn : n ≤ W) :
    ∏ j ∈ Finset.range W, (if n ≤ j ∧ j < m then A else if m ≤ j ∧ j < n then B else 1) =
      A ^ (m - n) * B ^ (n - m) := by
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul, ← prod_range_ite_and B m hn]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_neg (by omega)]
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one, ← prod_range_ite_and A n hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : n ≤ j ∧ j < m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1, if_neg (by omega)]

/-- The strand that precedes the strand that follows a strand is the strand itself. -/
theorem pred_next_of_mem (l : ATropicalPoint Γ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    pred l (l.next s) = s := by
  unfold pred
  rw [next_srev_next l hs, srev_srev l hs]

/-- The strand that precedes the strand in position `j` along `(k, false)`: with the ends
`(k, false), p, q` at the vertex, it arrives at `p` when `j` is below the number of strands that
arrive at `p` and turn left, and at `q` otherwise. -/
theorem fst_pred_mk (l : ATropicalPoint Γ) {j : ℕ} (hj : j < l.width (k, false)) :
    (pred l ((k, false), j)).1 =
      if j < l.bundle (otherEnd (Γ.rot (k, false))) then otherEnd (Γ.rot (k, false))
      else otherEnd (Γ.rot (Γ.rot (k, false))) := by
  have hu : Γ.rot (Γ.rot (Γ.rot (k, false))) = (k, false) := Γ.rot_rot_rot _
  have hwu := width_eq_bundle_add_bundle l ((k, false) : E × Bool)
  have hwq := width_eq_bundle_add_bundle l (Γ.rot (Γ.rot (k, false)))
  rw [hu] at hwq
  by_cases h : j < l.bundle (otherEnd (Γ.rot (k, false)))
  · rw [if_pos h]
    have hn : l.next (otherEnd (Γ.rot (k, false)), j) = ((k, false), j) :=
      (next_of_rot l (x := (k, false)) rfl rfl j).trans (if_pos h)
    have hmem : (otherEnd (Γ.rot (k, false)), j) ∈ l.strands := by
      rw [mem_strands]
      have hw : l.width (otherEnd (Γ.rot (k, false))) =
          l.bundle (otherEnd (Γ.rot (k, false))) + _ := rfl
      show j < l.width (otherEnd (Γ.rot (k, false)))
      omega
    have hp := pred_next_of_mem l hmem
    rw [hn] at hp
    rw [hp]
  · rw [if_neg h]
    have hwq' : l.width (otherEnd (Γ.rot (Γ.rot (k, false)))) =
        l.width (Γ.rot (Γ.rot (k, false))) := width_otherEnd l _
    have hn : l.next (otherEnd (Γ.rot (Γ.rot (k, false))),
        j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
          l.bundle (otherEnd (Γ.rot (k, false)))) = ((k, false), j) := by
      refine (next_of_rot l (x := Γ.rot (k, false)) rfl hu _).trans ?_
      rw [if_neg (by omega)]
      refine Prod.ext rfl ?_
      show l.width (k, false) + (j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
        l.bundle (otherEnd (Γ.rot (k, false)))) - l.width (Γ.rot (Γ.rot (k, false))) = j
      omega
    have hmem : (otherEnd (Γ.rot (Γ.rot (k, false))),
        j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
          l.bundle (otherEnd (Γ.rot (k, false)))) ∈ l.strands := by
      rw [mem_strands]
      show j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
        l.bundle (otherEnd (Γ.rot (k, false))) < l.width (otherEnd (Γ.rot (Γ.rot (k, false))))
      omega
    have hp := pred_next_of_mem l hmem
    rw [hn] at hp
    rw [hp]

/-- The strand that follows the strand in position `j` along `(k, false)`: with the ends
`(k, true), r, s` at the far vertex, it runs along `s` when `j` is below the number of strands
that turn left, and along `r` otherwise. -/
theorem fst_next_mk (l : ATropicalPoint Γ) (j : ℕ) :
    (l.next ((k, false), j)).1 =
      if j < l.bundle (k, false) then Γ.rot (Γ.rot (k, true)) else Γ.rot (k, true) := by
  have h : l.next ((k, false), j) =
      if j < l.bundle (k, false) then (Γ.rot (Γ.rot (k, true)), j)
      else (Γ.rot (k, true), l.width (Γ.rot (k, true)) + j - l.width (k, true)) :=
    next_of_rot l (x := Γ.rot (Γ.rot (k, true))) (y := (k, true)) (Γ.rot_rot_rot _) rfl j
  rw [h]
  split_ifs <;> rfl

/-- The weight of the strand in position `j` along `(k, false)`: with the ends
`(k, false), p, q` at the vertex, it is `(1 + (x k)⁻¹)⁻¹` from the number of strands that turn
left after `(k, false)` up to the number of those that arrive at `p` and turn left, `1 + x k`
from the second number up to the first, and `1` in the other positions. -/
theorem crossWeight_mk (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K) {j : ℕ}
    (hj : j < l.width (k, false)) :
    crossWeight k l x ((k, false), j) =
      if l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false))) then
        (1 + (x k)⁻¹)⁻¹
      else if l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false) then 1 + x k
      else 1 := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  unfold crossWeight crossScalar
  rw [if_pos rfl, fst_pred_mk k l hj, fst_next_mk k l j]
  by_cases h1 : j < l.bundle (otherEnd (Γ.rot (k, false))) <;>
    by_cases h2 : j < l.bundle (k, false)
  · have e1 : ¬ (l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false)))) := by
      omega
    have e2 : ¬ (l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false)) := by
      omega
    rw [if_pos h1, if_pos h2, otherEnd_otherEnd, if_neg e1, if_neg e2]
    simp [hpq, hpr, hps, hrs.symm]
  · have e1 : l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false))) := by
      omega
    rw [if_pos h1, if_neg h2, otherEnd_otherEnd, if_pos e1]
    simp
  · have e1 : ¬ (l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false)))) := by
      omega
    have e2 : l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false) := by
      omega
    rw [if_neg h1, if_pos h2, otherEnd_otherEnd, if_neg e1, if_pos e2]
    simp [hpq.symm, hqr]
  · have e1 : ¬ (l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false)))) := by
      omega
    have e2 : ¬ (l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false)) := by
      omega
    rw [if_neg h1, if_neg h2, otherEnd_otherEnd, if_neg e1, if_neg e2]
    simp [hpq.symm, hqr, hqs, hrs]

/-- **The number of curves that cross the quadrilateral.** The product of the weights
of all the strands: with the ends `(k, false), p, q` and `(k, true), r, s` at the two vertices
of `k` and the coordinates `a` of the tropical point, `a p + a r - a q - a s` curves cross
between the sides `p` and `r` when this number is positive, and its negative is the number of
curves that cross between `q` and `s` otherwise. -/
theorem prod_crossWeight (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K) :
    ∏ t ∈ l.strands, crossWeight k l x t =
      (1 + (x k)⁻¹)⁻¹ ^ (l.coord (Γ.rot (k, false)).1 + l.coord (Γ.rot (k, true)).1 -
          l.coord (Γ.rot (Γ.rot (k, false))).1 - l.coord (Γ.rot (Γ.rot (k, true))).1).toNat *
        (1 + x k) ^ (l.coord (Γ.rot (Γ.rot (k, false))).1 +
          l.coord (Γ.rot (Γ.rot (k, true))).1 - l.coord (Γ.rot (k, false)).1 -
          l.coord (Γ.rot (k, true)).1).toNat := by
  have hsub : (Finset.range (l.width (k, false))).image (Prod.mk ((k, false) : E × Bool)) ⊆
      l.strands := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    exact (mem_strands l _).2 (Finset.mem_range.1 hj)
  have hm : l.bundle (otherEnd (Γ.rot (k, false))) ≤ l.width (k, false) := by
    have h := width_eq_bundle_add_bundle l ((k, false) : E × Bool)
    omega
  have hn : l.bundle (k, false) ≤ l.width (k, false) := Nat.le_add_right _ _
  have hb1 := bundle_of_rot l (x := (k, false)) (y := Γ.rot (k, false)) rfl rfl
  have hb2 : (l.bundle (k, false) : ℤ) = _ :=
    bundle_of_rot l (x := Γ.rot (Γ.rot (k, true))) (y := (k, true)) (Γ.rot_rot_rot _) rfl
  have hlw : l.loopWeight (Γ.rot (Γ.rot (k, true))) = l.loopWeight (k, false) := by
    rw [← (left_ends Γ k).1]
    exact loopWeight_eq_of_hole_eq l (hole_left Γ _)
  have hc1 : l.coord ((k, false) : E × Bool).1 = l.coord k := rfl
  have hc2 : l.coord ((k, true) : E × Bool).1 = l.coord k := rfl
  rw [hlw, hc2] at hb2
  rw [hc1] at hb1
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image fun a _ b _ h => (Prod.mk.inj h).2,
      Finset.prod_congr rfl fun j hj => crossWeight_mk k l hk x (Finset.mem_range.1 hj),
      prod_range_ite_ite _ _ hm hn]
    congr 2 <;> omega
  · intro t ht ht'
    unfold crossWeight
    rw [if_neg]
    intro h
    refine ht' (Finset.mem_image.2 ⟨t.2, Finset.mem_range.2 ?_, by rw [← h]⟩)
    rw [← h]
    exact (mem_strands l t).1 ht


variable (Γ)

/-- The product over all edges of the powers of a factor that only one edge carries is the power
of the factor at that edge. -/
theorem prod_ite_eq_zpow (c : E) (u : K) (a : E → ℤ) :
    ∏ e, (if c = e then u else 1) ^ a e = u ^ a c := by
  have h : ∀ e, (if c = e then u else 1) ^ a e = if c = e then u ^ a e else 1 := by
    intro e
    split_ifs
    · rfl
    · exact one_zpow _
  simp only [h]
  rw [Finset.prod_ite_eq]
  simp

/-- The two factors of a flip multiply to the coordinate of the flipped edge. -/
theorem one_add_mul_inv_one_add_inv {X : K} (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    (1 + X) * (1 + X⁻¹)⁻¹ = X := by
  have h : 1 + X⁻¹ = (1 + X) * X⁻¹ := by
    rw [add_mul, one_mul, mul_inv_cancel₀ hX, add_comm]
  rw [h, mul_inv, inv_inv, mul_comm (1 + X)⁻¹, ← mul_assoc, mul_comm (1 + X), mul_assoc,
    mul_inv_cancel₀ hX1, mul_one]

/-- The powers of the coordinate of the flipped edge and of the two factors of the flip cancel:
the monomial identity behind the flip of the canonical function. -/
theorem inv_zpow_max_mul_eq_one {X : K} (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) (A B : ℤ) :
    X⁻¹ ^ max A B * ((1 + X) ^ A * (1 + X⁻¹)⁻¹ ^ B) *
        ((1 + X⁻¹)⁻¹ ^ (A - B).toNat * (1 + X) ^ (B - A).toNat) = 1 := by
  have hW : (1 + X) * (1 + X⁻¹)⁻¹ = X := one_add_mul_inv_one_add_inv hX hX1
  have hW0 : (1 + X⁻¹)⁻¹ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hW
    exact hX hW.symm
  generalize (1 + X⁻¹)⁻¹ = W at hW hW0 ⊢
  rcases le_total B A with h | h
  · have h1 : (1 + X) ^ A * W ^ B * W ^ (A - B) = ((1 + X) * W) ^ A := by
      rw [mul_zpow, mul_assoc, ← zpow_add₀ hW0, add_sub_cancel]
    rw [max_eq_left h, Int.toNat_of_nonpos (by omega : B - A ≤ 0), pow_zero, mul_one,
      ← zpow_natCast W, Int.toNat_of_nonneg (by omega : 0 ≤ A - B), mul_assoc, h1, hW,
      ← mul_zpow, inv_mul_cancel₀ hX, one_zpow]
  · have h1 : (1 + X) ^ A * W ^ B * (1 + X) ^ (B - A) = ((1 + X) * W) ^ B := by
      rw [mul_zpow, mul_right_comm, ← zpow_add₀ hX1, add_sub_cancel]
    rw [max_eq_right h, Int.toNat_of_nonpos (by omega : A - B ≤ 0), pow_zero, one_mul,
      ← zpow_natCast (1 + X), Int.toNat_of_nonneg (by omega : 0 ≤ B - A), mul_assoc, h1, hW,
      ← mul_zpow, inv_mul_cancel₀ hX, one_zpow]

/-- **The monomial of the canonical function before and after the flip.** -/
theorem prod_xFlip_zpow_tropAFlip (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : ∀ e, x e ≠ 0)
    (hx1 : 1 + x k ≠ 0) (a : E → ℤ) :
    (∏ e, xFlip Γ k x e ^ tropAFlip Γ k a e) *
        ((1 + (x k)⁻¹)⁻¹ ^ (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 -
            a (Γ.rot (Γ.rot (k, false))).1 - a (Γ.rot (Γ.rot (k, true))).1).toNat *
          (1 + x k) ^ (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 -
            a (Γ.rot (k, false)).1 - a (Γ.rot (k, true)).1).toNat) =
      ∏ e, x e ^ a e := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k hk
  have hW : (1 + x k) * (1 + (x k)⁻¹)⁻¹ = x k := one_add_mul_inv_one_add_inv (hx k) hx1
  have hW0 : (1 + (x k)⁻¹)⁻¹ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hW
    exact hx k hW.symm
  -- the factor of an edge, written so that it makes sense at `k` as well
  let g : E → K := fun e =>
    x e ^ a e *
      ((if (Γ.rot (k, false)).1 = e then 1 + x k else 1) ^ a e *
        (if (Γ.rot (k, true)).1 = e then 1 + x k else 1) ^ a e) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) ^ a e *
        (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) ^ a e)
  have hg : ∀ e, e ≠ k → xFlip Γ k x e ^ tropAFlip Γ k a e = g e := by
    intro e he
    rw [tropAFlip_of_ne Γ k a e he]
    simp only [xFlip, if_neg hk, if_neg he, g]
    rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow]
  have hgk : g k = x k ^ a k := by
    simp only [g, if_neg hp, if_neg hq, if_neg hr, if_neg hs, one_zpow, mul_one]
  have hfk : xFlip Γ k x k ^ tropAFlip Γ k a k =
      (x k)⁻¹ ^ max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
        (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) * g k := by
    rw [xFlip_self Γ k hk, tropAFlip_self Γ k hk, hgk, zpow_sub₀ (inv_ne_zero (hx k)),
      div_eq_mul_inv, inv_zpow (x k) (a k), inv_inv]
  have hprod : ∏ e, xFlip Γ k x e ^ tropAFlip Γ k a e =
      (x k)⁻¹ ^ max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
        (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) * ∏ e, g e := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k), hfk, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun e he => hg e (Finset.ne_of_mem_erase he)
  have hgprod : ∏ e, g e = (∏ e, x e ^ a e) *
      ((1 + x k) ^ (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1) *
        (1 + (x k)⁻¹)⁻¹ ^ (a (Γ.rot (Γ.rot (k, false))).1 +
          a (Γ.rot (Γ.rot (k, true))).1)) := by
    simp only [g, Finset.prod_mul_distrib, prod_ite_eq_zpow]
    rw [zpow_add₀ hx1, zpow_add₀ hW0, mul_assoc]
  have hcancel := inv_zpow_max_mul_eq_one (hx k) hx1
    (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
    (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1)
  rw [hprod, hgprod]
  rw [show a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 -
        a (Γ.rot (Γ.rot (k, false))).1 - a (Γ.rot (Γ.rot (k, true))).1 =
      a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 -
        (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) by ring,
    show a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 -
        a (Γ.rot (k, false)).1 - a (Γ.rot (k, true)).1 =
      a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 -
        (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1) by ring]
  rw [mul_left_comm _ (∏ e, x e ^ a e), mul_assoc, hcancel, mul_one]

end FlipScalars

section FlipValue

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (k : E) {K : Type*} [Field K]

omit [Fintype E] in
/-- The coordinates after a flip are not zero when the coordinates and `1 + x k` are not
zero. -/
theorem xFlip_ne_zero (x : E → K) (hx : ∀ e, x e ≠ 0) (hx1 : 1 + x k ≠ 0) (e : E) :
    xFlip Γ k x e ≠ 0 := by
  by_cases hk : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k hk]
    exact hx e
  · by_cases he : e = k
    · rw [he, xFlip_self Γ k hk]
      exact inv_ne_zero (hx k)
    · have h := xFlip_fst Γ k hk x (e, false) he
      rw [h]
      exact mul_ne_zero (mul_ne_zero (hx e) (flipFactor_ne_zero Γ k x (hx k) hx1 _))
        (flipFactor_ne_zero Γ k x (hx k) hx1 _)

/-- **The monodromy around a curve before and after a flip.** For an edge `k` that is not a
loop and a strand `a` along another edge, the traces of the powers of the monodromy around the
curve of `a` in the flipped chart are those before the flip, multiplied by the powers of the
product of the scalars of the crossings of the curve. -/
theorem trace_loopMatrix_flipped (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : x k ≠ 0)
    (hx1 : 1 + x k ≠ 0) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (n : ℕ) :
    Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x)) (xRightStep (xFlip Γ k x))
        ((flipped l k).route a) ^ n) =
      (orbitProd l (crossWeight k l x) a * orbitProd l (crossWeight k l x) (srev l a)) ^ n *
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route a) ^ n) := by
  have hk' := not_isLoop_flip Γ k hk
  have ha' : a ∈ (flipped l k).strands := (mem_strands_flipped l k a hak).2 ha
  rw [loopMatrix_route_eq_prod (flipped l k) k hk' ha' hak,
    loopMatrix_route_eq_prod l k hk ha hak, minimalPeriod_nextOff_flipped l k hk ha hak,
    ← prod_crossScalar_eq k l hk x ha hak]
  have hlist : ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
      pathMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x)) (xRightStep (xFlip Γ k x))
        (passDarts (flipped l k) k ((nextOff (flipped l k) k)^[i] a))) =
      (List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        crossScalar Γ k x ((nextOff l k)^[i] a).1 ((nextOff l k)^[i + 1] a).1 •
          (flipGauge Γ k x ((nextOff l k)^[i] a).1 *
            pathMatrix Γ (xLeftStep x) (xRightStep x) (passDarts l k ((nextOff l k)^[i] a)) *
            (flipGauge Γ k x ((nextOff l k)^[i + 1] a).1)⁻¹) := by
    apply List.map_congr_left
    intro i _
    rw [nextOff_flipped_iterate l k hk i ha hak]
    have hb := nextOff_iterate_mem_strands l k i ha
    have hbk := fst_nextOff_iterate_ne l k hk i hak
    rw [pathMatrix_flipPass Γ k hk x hx hx1 (flipPass_passDarts l k hk hb hbk).1,
      flipScalar_passDarts k l hk x hb hbk, Function.iterate_succ_apply']
  rw [hlist]
  refine trace_pow_prod_conj _ (fun i => flipGauge Γ k x ((nextOff l k)^[i] a).1)
    (fun i => pathMatrix Γ (xLeftStep x) (xRightStep x) (passDarts l k ((nextOff l k)^[i] a)))
    _ (fun i => ?_) ?_ n
  · have h := flipFactor_ne_zero Γ k x hx hx1 ((nextOff l k)^[i] a).1
    rw [isUnit_iff_ne_zero]
    simp [flipGauge, Matrix.det_fin_two, h]
  · show flipGauge Γ k x ((nextOff l k)^[Function.minimalPeriod (nextOff l k) a] a).1 = _
    rw [Function.iterate_minimalPeriod]
    rfl

/-- **The canonical function in the chart of the flipped graph.** For an edge `k` that is not a
loop, the value of the canonical function of a tropical point at the coordinates `x` of the
chart of `Γ` is the value of the canonical function of the same point, read in the flipped
chart, at the coordinates of the flipped chart: the canonical function does not depend on the
chart in which it is computed. -/
theorem value_flipped (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : ∀ e, x e ≠ 0)
    (hx1 : 1 + x k ≠ 0) : (flipped l k).value (xFlip Γ k x) = l.value x := by
  classical
  have hk' := not_isLoop_flip Γ k hk
  have hx' : ∀ e, xFlip Γ k x e ≠ 0 := xFlip_ne_zero k x hx hx1
  have hmemO : ∀ s, s ∈ l.strands.filter (fun s => s.1.1 ≠ k) → s ∈ l.strands ∧ s.1.1 ≠ k :=
    fun s hs => Finset.mem_filter.1 hs
  obtain ⟨u, huO, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => routeClass (l.route s)) (↑(l.strands.filter fun s => s.1.1 ≠ k))
    ((l.strands.filter fun s => s.1.1 ≠ k).image fun s => routeClass (l.route s))
    (by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨s, Finset.mem_coe.2 hs, rfl⟩)
  have hu : ∀ s ∈ u, s ∈ l.strands ∧ s.1.1 ≠ k := fun s hs => hmemO s (huO (Finset.mem_coe.2 hs))
  have himgS : u.image (fun s => routeClass (l.route s)) =
      l.strands.image fun s => routeClass (l.route s) := by
    rw [himg]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (hmemO s hs).1, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨a, ha, hak, h⟩ := exists_routeClass_eq_of_mem l k hk hs
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hak⟩, h⟩
  have hinj' : Set.InjOn (fun s => routeClass ((flipped l k).route s)) u := by
    intro a ha b hb h
    exact hinj ha hb ((routeClass_flipped_eq_iff l k hk (hu a ha).1 (hu a ha).2 (hu b hb).1
      (hu b hb).2).1 h)
  have himgS' : u.image (fun s => routeClass ((flipped l k).route s)) =
      (flipped l k).strands.image fun s => routeClass ((flipped l k).route s) := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (mem_strands_flipped l k s (hu s hs).2).2 (hu s hs).1, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨a, ha, hak, h⟩ := exists_routeClass_eq_of_mem (flipped l k) k hk' hs
      have haS : a ∈ l.strands := (mem_strands_flipped l k a hak).1 ha
      have hmem : routeClass (l.route a) ∈ u.image (fun s => routeClass (l.route s)) := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨haS, hak⟩)
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.1 hmem
      exact ⟨b, hb, ((routeClass_flipped_eq_iff l k hk (hu b hb).1 (hu b hb).2 haS hak).2
        hbc).trans h⟩
  have hval : l.value x = (∏ e, x e ^ l.coord e) * ∏ a ∈ u,
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route a) ^ l.mult a) := by
    unfold ATropicalPoint.value
    congr 1
    exact prod_image_pair _ (fun s => routeClass (l.route s))
      (fun s => Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s))
      (fun a ha b hb h => by
        obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l x hx ha hb h
        rw [h1]
        exact h2 _)
      (fun s hs => (hu s hs).1) hinj himgS
  have hval' : (flipped l k).value (xFlip Γ k x) =
      (∏ e, xFlip Γ k x e ^ (flipped l k).coord e) * ∏ a ∈ u,
        Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x))
          (xRightStep (xFlip Γ k x)) ((flipped l k).route a) ^ (flipped l k).mult a) := by
    unfold ATropicalPoint.value
    congr 1
    exact prod_image_pair _ (fun s => routeClass ((flipped l k).route s))
      (fun s => Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x))
        (xRightStep (xFlip Γ k x)) ((flipped l k).route s) ^ (flipped l k).mult s))
      (fun a ha b hb h => by
        obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq (flipped l k) (xFlip Γ k x) hx' ha hb h
        rw [h1]
        exact h2 _)
      (fun s hs => (mem_strands_flipped l k s (hu s hs).2).2 (hu s hs).1) hinj' himgS'
  have htr : ∀ a ∈ u, Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x))
      (xRightStep (xFlip Γ k x)) ((flipped l k).route a) ^ (flipped l k).mult a) =
      (orbitProd l (crossWeight k l x) a * orbitProd l (crossWeight k l x) (srev l a)) ^
        l.mult a *
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route a) ^ l.mult a) := by
    intro a ha
    rw [mult_flipped l k hk (hu a ha).1 (hu a ha).2]
    exact trace_loopMatrix_flipped l k hk x (hx k) hx1 (hu a ha).1 (hu a ha).2 _
  have hsc : ∏ a ∈ u, (orbitProd l (crossWeight k l x) a *
      orbitProd l (crossWeight k l x) (srev l a)) ^ l.mult a =
      ∏ t ∈ l.strands, crossWeight k l x t := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun s => routeClass (l.route s))
      (t := l.strands.image fun s => routeClass (l.route s))
      (fun s hs => Finset.mem_image_of_mem _ hs), ← himgS, Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro a ha
    exact (prod_filter_routeClass l (crossWeight k l x)
      (fun s hs t ht h => crossWeight_eq_of_route_eq k l x hs ht h) (hu a ha).1).symm
  rw [hval, hval', Finset.prod_congr rfl htr, Finset.prod_mul_distrib, hsc,
    prod_crossWeight k l hk x, ← mul_assoc]
  congr 1
  exact prod_xFlip_zpow_tropAFlip Γ k hk x hx hx1 l.coord

end FlipValue

section FlipAtlas

open FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  (l : ATropicalPoint Γ)

/-- In every chart of the atlas of the `X`-space the canonical function of a tropical point is
the value, at the coordinates of that chart, of the canonical function of a tropical point of
the ribbon graph of the chart. -/
theorem exists_value_xAtlas_eq (w : List E) :
    ∃ l' : ATropicalPoint (flips Γ w), l'.value (xAtlas Γ w) = canonicalA Γ l := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨l, rfl⟩
  | append_singleton w k ih =>
    obtain ⟨l', h⟩ := ih
    have hfl : flips Γ (w ++ [k]) = (flips Γ w).flip k := by
      simp [flips, List.foldl_append]
    rw [hfl]
    by_cases hk : (flips Γ w).IsLoop k
    · rw [flip_of_isLoop _ _ hk, xAtlas_concat_of_isLoop Γ k w hk]
      exact ⟨l', h⟩
    · refine ⟨flipped l' k, ?_⟩
      rw [xAtlas_concat, value_flipped l' k hk (xAtlas Γ w) (xAtlas_ne_zero Γ w)
        (one_add_xAtlas_ne_zero Γ w k).1]
      exact h

/-- **Theorem 12.2 of the source, statement 1, in every chart.** For every ribbon graph and
every tropical point of the `A`-space, the canonical function is a Laurent polynomial with
natural coefficients in the coordinates of every chart of the atlas of the `X`-space: it is a
good positive Laurent polynomial, an element of `L₊(X)`. -/
theorem canonicalA_mem_goodPositive_xAtlas : canonicalA Γ l ∈ goodPositive (xAtlas Γ) := by
  rw [goodPositive_eq (PositiveSpaceSanity.isPositiveAtlas_xAtlas Γ), Subsemiring.mem_iInf]
  intro w
  obtain ⟨l', h⟩ := exists_value_xAtlas_eq Γ l w
  rw [← h]
  exact value_mem_closure (flips Γ w) l' (xAtlas Γ w)

end FlipAtlas

section Monodromy

open AtlasSanity Matrix

open scoped MatrixGroups

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {K : Type*} [Field K]
  (L : FramedSystem Γ K)

/-- The number `q` is the square of the trace of the `n`-th power of the monodromy of the framed
local system `L` along the closed path `r`: of the power of a matrix `M` of the monodromy, divided
by the power of its determinant, which makes the matrix unimodular. -/
def IsLoopTraceSq (r : List (E × Bool)) (n : ℕ) (q : K) : Prop :=
  ∃ M : GL (Fin 2) K, ProjGenLinGroup.mk M = (r.map L.transport).reverse.prod ∧
    q = Matrix.trace (M.val ^ n) ^ 2 / M.val.det ^ n

/-- The square of the trace of a power of the monodromy along a closed path without backtracking,
in terms of the coordinates. -/
theorem trace_loopMatrix_eq_monodromy (hL : ∀ e, L.coordinate e ≠ 0) {r : List (E × Bool)}
    (hr : r ≠ []) (hc : (r ++ r.take 1).IsChain (IsTurn Γ)) {n : ℕ} {q : K}
    (hq : IsLoopTraceSq L r n q) :
    Matrix.trace (loopMatrix Γ (xLeftStep L.coordinate) (xRightStep L.coordinate) r ^ n) ^ 2 *
      (r.map fun d => L.coordinate d.1).prod ^ n = q := by
  obtain ⟨M, hM, rfl⟩ := hq
  obtain ⟨N, h1, -, h3⟩ := L.exists_frames _ hL rfl
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hr
  exact trace_stepProduct_pow (hC := fun e => by simpa [det_fin_two] using hL e) hL h1 h3
    (fun _ => rfl) (fun _ _ _ => rfl) hc hM n

variable [Fintype E] (l : ATropicalPoint Γ)

/-- The product of a function of the edges over the strands of a tropical point, each counted in
one of its directions. -/
theorem prod_strands_false (x : E → K) :
    ∏ s ∈ l.strands, (if s.1.2 = false then x s.1.1 else 1) = ∏ e, x e ^ l.width (e, false) := by
  rw [ATropicalPoint.strands, Finset.prod_biUnion]
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool, Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).2,
      Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).2]
    simp
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ht'
    exact hab (Prod.mk.inj hj).1.symm

/-- The product of a function of the edges along the closed path of a strand, each edge counted
for one of its directions in both directions of the path. -/
theorem orbitProd_false_mul_srev (x : E → K) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    orbitProd l (fun s => if s.1.2 = false then x s.1.1 else 1) a *
        orbitProd l (fun s => if s.1.2 = false then x s.1.1 else 1) (srev l a) =
      ((l.route a).map fun d => x d.1).prod := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l ha
  rw [orbitProd_srev l _ ha, orbitProd, orbitProd, ← List.prod_map_mul, route_eq_map l hP h hmin,
    List.length_map, List.length_range, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show (if (l.next^[i] a).1.2 = false then x (l.next^[i] a).1.1 else 1) *
    (if (!(l.next^[i] a).1.2) = false then x (l.next^[i] a).1.1 else 1) = x (l.next^[i] a).1.1
  cases (l.next^[i] a).1.2 <;> simp

/-- The square of the monomial of the coordinates of a tropical point, sorted by its curves. -/
theorem prod_zpow_coord_sq (x : E → K) (hx : ∀ e, x e ≠ 0) {u : Finset ((E × Bool) × ℕ)}
    (hu : u ⊆ l.strands)
    (hone : ∀ s ∈ l.strands, ∃! a, a ∈ u ∧ routeClass (l.route a) = routeClass (l.route s)) :
    (∏ e, x e ^ l.coord e) ^ 2 = (∏ d : E × Bool, x d.1 ^ l.loopWeight d) *
      ∏ a ∈ u, ((l.route a).map fun d => x d.1).prod ^ l.mult a := by
  classical
  have h1 : ∏ a ∈ u, ((l.route a).map fun d => x d.1).prod ^ l.mult a =
      ∏ e, x e ^ l.width (e, false) := by
    rw [← prod_strands_false, ← Finset.prod_fiberwise_of_maps_to (s := l.strands)
      (g := fun s => routeClass (l.route s)) (t := u.image fun s => routeClass (l.route s)),
      Finset.prod_image]
    · refine Finset.prod_congr rfl fun a ha => ?_
      rw [← orbitProd_false_mul_srev l x (hu ha)]
      refine (prod_filter_routeClass l _ (fun s hs t ht h => ?_) (hu ha)).symm
      rw [fst_eq_of_route_eq l hs ht h]
    · exact fun a ha b hb h => (hone a (hu ha)).unique ⟨ha, rfl⟩ ⟨hb, h.symm⟩
    · intro s hs
      obtain ⟨a, ⟨ha, h⟩, -⟩ := hone s hs
      exact Finset.mem_image.2 ⟨a, ha, h⟩
  rw [h1, Fintype.prod_prod_type, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h2 := width_add_loopWeight l (e, false)
  rw [Fintype.prod_bool, ← zpow_natCast (x e), ← zpow_add₀ (hx e), ← zpow_add₀ (hx e), pow_two,
    ← zpow_add₀ (hx e)]
  congr 1
  show l.coord e + l.coord e = l.loopWeight (otherEnd (e, false)) + _ + _
  linarith

/-- The square of the value of the canonical function at a framed local system, with the factor of
the loops around the holes in terms of the coordinates. The set `u` contains one strand of each
class of parallel curves that do not surround a hole. -/
theorem value_sq_eq_prod_mul (hL : ∀ e, L.coordinate e ≠ 0) {u : Finset ((E × Bool) × ℕ)}
    (hu : u ⊆ l.strands)
    (hone : ∀ s ∈ l.strands, ∃! a, a ∈ u ∧ routeClass (l.route a) = routeClass (l.route s))
    {q : (E × Bool) × ℕ → K} (hq : ∀ s ∈ u, IsLoopTraceSq L (l.route s) (l.mult s) (q s)) :
    l.value L.coordinate ^ 2 =
      (∏ d : E × Bool, L.coordinate d.1 ^ l.loopWeight d) * ∏ s ∈ u, q s := by
  have hval : l.value L.coordinate = (∏ e, L.coordinate e ^ l.coord e) * ∏ a ∈ u,
      Matrix.trace (loopMatrix Γ (xLeftStep L.coordinate) (xRightStep L.coordinate) (l.route a) ^
        l.mult a) := by
    unfold ATropicalPoint.value
    congr 1
    refine prod_image_pair _ (fun s => routeClass (l.route s))
      (fun s => Matrix.trace (loopMatrix Γ (xLeftStep L.coordinate) (xRightStep L.coordinate)
        (l.route s) ^ l.mult s))
      (fun a ha b hb h => ?_) hu (fun a ha b hb h => ?_) ?_
    · obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l _ hL ha hb h
      rw [h1]
      exact h2 _
    · exact (hone a (hu ha)).unique ⟨ha, rfl⟩ ⟨hb, h.symm⟩
    · ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hu hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨a, ⟨ha, h⟩, -⟩ := hone s hs
        exact ⟨a, ha, h⟩
  rw [hval, mul_pow, prod_zpow_coord_sq l _ hL hu hone, mul_assoc, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [mul_comm]
  exact trace_loopMatrix_eq_monodromy L hL (route_ne_nil l (hu hs)) (isChain_route l (hu hs))
    (hq s hs)

omit [DecidableEq E] [Fintype E] in
/-- A path that turns left at every vertex runs without backtracking. -/
theorem isChain_iterate_left (d : E × Bool) (n : ℕ) :
    (List.iterate Γ.left d n).IsChain (IsTurn Γ) := by
  induction n generalizing d with
  | zero => exact List.IsChain.nil
  | succ n ih =>
    cases n with
    | zero => exact List.IsChain.singleton _
    | succ n => exact List.IsChain.cons_cons (Or.inl rfl) (ih (Γ.left d))

/-- The number `q` is the square of the eigenvalue, on the line of the flag of the framed local
system `L` at the hole on the left of `d`, of the monodromy once around this hole in the direction
in which the hole is on the right: of the eigenvalue `c` of a matrix `M` of the monodromy, divided
by the determinant, which makes the matrix unimodular. -/
def IsHoleEigenvalueSq (d : E × Bool) (q : K) : Prop :=
  ∃ (M : GL (Fin 2) K) (v : Fin 2 → K) (hv : v ≠ 0) (c : K),
    ((facePath Γ d).map L.transport).reverse.prod * ProjGenLinGroup.mk M = 1 ∧
      Projectivization.mk K v hv = L.flag d ∧ M.val *ᵥ v = c • v ∧ q = c ^ 2 / M.val.det

omit [DecidableEq E] [Fintype E] in
/-- The line of the flag at a hole is invariant under the monodromy around the hole, which has an
eigenvalue on it. -/
theorem exists_isHoleEigenvalueSq (d : E × Bool) : ∃ q, IsHoleEigenvalueSq L d q := by
  have key : ∀ (n : ℕ) (d : E × Bool),
      ((List.iterate Γ.left d n).map L.transport).reverse.prod • L.flag d =
        L.flag (Γ.left^[n] d) := by
    intro n
    induction n with
    | zero => intro d; exact one_smul _ _
    | succ n ih =>
      intro d
      rw [List.iterate, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        mul_smul, ← L.flag_left, ih, Function.iterate_succ_apply]
  have h := key (Function.minimalPeriod Γ.left d) d
  rw [Function.iterate_minimalPeriod] at h
  obtain ⟨M, hM⟩ := ProjGenLinGroup.mk_surjective
    ((facePath Γ d).map L.transport).reverse.prod⁻¹
  obtain ⟨v, hv, hd⟩ : ∃ (v : Fin 2 → K) (hv : v ≠ 0), Projectivization.mk K v hv = L.flag d :=
    ⟨_, _, (L.flag d).mk_rep⟩
  have h' : ProjGenLinGroup.mk M • L.flag d = L.flag d := by
    rw [hM, inv_smul_eq_iff]
    exact h.symm
  rw [← hd, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at h'
  obtain ⟨c, hc⟩ := h'
  exact ⟨_, M, v, hv, c, by rw [hM, mul_inv_cancel], hd, hc.symm, rfl⟩

/-- The eigenvalue of the monodromy around a hole on the framing line, in terms of the
coordinates. -/
theorem eq_prod_hole_of_isHoleEigenvalueSq (hL : ∀ e, L.coordinate e ≠ 0) {d : E × Bool} {q : K}
    (hq : IsHoleEigenvalueSq L d q) :
    q = ∏ d' ∈ Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d, L.coordinate d'.1 := by
  obtain ⟨M, v, hv, c, hM, hd, hc, rfl⟩ := hq
  obtain ⟨N, h1, h2, h3⟩ := L.exists_frames _ hL rfl
  obtain ⟨a1, a2, a3⟩ := loopMatrix_facePath (Γ := Γ) L.coordinate d
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (minimalPeriod_left_pos (Γ := Γ) d).ne'
  have hr : facePath Γ d ++ [d] = List.iterate Γ.left d (n + 1 + 1) := by
    have h : (Γ.left)^[n + 1] d = d := by
      rw [← hn]
      exact Function.iterate_minimalPeriod
    rw [facePath, hn, List.iterate_add Γ.left d (n + 1) 1, h]
    rfl
  have hf : facePath Γ d = d :: List.iterate Γ.left (Γ.left d) n := by
    rw [facePath, hn]
    rfl
  have hchain := isChain_iterate_left (Γ := Γ) d (n + 1 + 1)
  rw [← hr, hf, List.cons_append] at hchain
  obtain ⟨A, hA, -, hAN⟩ := exists_transport_mul_frame
    (P := pathMatrix Γ (xLeftStep L.coordinate) (xRightStep L.coordinate))
    (hC := fun e => by simpa [det_fin_two] using hL e) hL h1 h3 (fun _ => rfl)
    (fun _ _ _ => rfl) d (List.iterate Γ.left (Γ.left d) n ++ [d]) hchain
  simp only [← List.cons_append, ← hf, List.getLast_concat, List.dropLast_concat] at hA hAN
  have hA' : A.val = loopMatrix Γ (xLeftStep L.coordinate) (xRightStep L.coordinate)
      (facePath Γ d) := by
    rw [hA, loopMatrix, hf]
    rfl
  rw [← hA'] at a1 a2 a3
  obtain ⟨g, hg⟩ := ProjGenLinGroup.mk_surjective (N d)
  rw [eq_inv_of_mul_eq_one_left hM, mul_assoc, inv_mul_eq_iff_eq_mul, ← hg, ← map_mul, ← map_mul,
    ProjGenLinGroup.mk_eq_mk_iff] at hAN
  obtain ⟨u, hu⟩ := hAN
  have hu' : (u : K) • (g.val * A.val) = M.val * g.val := by
    rw [← Units.val_mul M, ← hu]
    ext i j
    simp [mul_comm]
  rw [h2, ← hg, infinityPoint, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff'] at hd
  obtain ⟨a, rfl⟩ := hd
  have hA1 : A.val *ᵥ ![1, 0] = ![1, 0] := by
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, a1, a2]
  have hcu : c = u := by
    rw [mulVec_smul, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_mulVec, ← hu', smul_mulVec,
      ← mulVec_mulVec, hA1, smul_comm] at hc
    exact (smul_left_injective K hv hc).symm
  have hdet := congrArg det hu'
  rw [det_smul, det_mul, det_mul, Fintype.card_fin, mul_comm g.val.det, ← mul_assoc] at hdet
  have hdet' := mul_right_cancel₀ g.det_ne_zero hdet
  have hA2 : A.val.det = (∏ d' with Γ.hole d' = Γ.hole d, L.coordinate d'.1)⁻¹ := by
    rw [det_fin_two, a1, a2, a3, one_mul, mul_zero, sub_zero]
  rw [hcu, ← hdet', hA2, div_mul_cancel_left₀ (pow_ne_zero 2 u.ne_zero), inv_inv]

/-- **Definition 12.4 of the source, for every tropical point and every framed local system.**
Let `L` be a framed `PGL₂`-local system whose coordinates are not zero, and let `u` contain one
strand of each class of parallel curves of `l` that do not surround a hole. The canonical function
of `l` has at `L` the value whose square is the product, over the classes, of the squares of the
traces of the powers of the monodromies and, over the holes, of the powers of the squares of the
eigenvalues on the framing lines. The exponents are the weights of the curves in `l`. -/
theorem value_sq_eq_monodromy (hL : ∀ e, L.coordinate e ≠ 0) {u : Finset ((E × Bool) × ℕ)}
    (hu : u ⊆ l.strands)
    (hone : ∀ s ∈ l.strands, ∃! a, a ∈ u ∧ routeClass (l.route a) = routeClass (l.route s))
    {q : (E × Bool) × ℕ → K} (hq : ∀ s ∈ u, IsLoopTraceSq L (l.route s) (l.mult s) (q s))
    {δ : Γ.Hole → E × Bool} (hδ : ∀ h, Γ.hole (δ h) = h) {p : Γ.Hole → K}
    (hp : ∀ h, IsHoleEigenvalueSq L (δ h) (p h)) :
    l.value L.coordinate ^ 2 = (∏ h, p h ^ l.loopWeight (δ h)) * ∏ s ∈ u, q s := by
  rw [value_sq_eq_prod_mul L l hL hu hone hq, ← Finset.prod_fiberwise Finset.univ Γ.hole]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [eq_prod_hole_of_isHoleEigenvalueSq L hL (hp h), hδ, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [loopWeight_eq_of_hole_eq l ((Finset.mem_filter.1 hd).2.trans (hδ h).symm)]

/-- Definition 12.4 for the canonical function itself: the framed local system is the one whose
coordinates are the variables `X_e`. It exists by `FramedSystem.exists_coordinate_eq` and is
unique up to isomorphism. -/
theorem canonicalA_sq_eq_monodromy {L : FramedSystem Γ (FractionRing (MvPolynomial E ℤ))}
    (hL : L.coordinate = coord) {u : Finset ((E × Bool) × ℕ)} (hu : u ⊆ l.strands)
    (hone : ∀ s ∈ l.strands, ∃! a, a ∈ u ∧ routeClass (l.route a) = routeClass (l.route s))
    {q : (E × Bool) × ℕ → FractionRing (MvPolynomial E ℤ)}
    (hq : ∀ s ∈ u, IsLoopTraceSq L (l.route s) (l.mult s) (q s))
    {δ : Γ.Hole → E × Bool} (hδ : ∀ h, Γ.hole (δ h) = h)
    {p : Γ.Hole → FractionRing (MvPolynomial E ℤ)} (hp : ∀ h, IsHoleEigenvalueSq L (δ h) (p h)) :
    canonicalA Γ l ^ 2 = (∏ h, p h ^ l.loopWeight (δ h)) * ∏ s ∈ u, q s := by
  rw [canonicalA, ← hL]
  exact value_sq_eq_monodromy L l (fun e => hL ▸ coord_ne_zero e) hu hone hq hδ hp

/-- The value of the canonical function of the loop of weight `2 * t` around the hole `h`, at the
point with coordinates `x`. -/
theorem holeLoop_value (h : Γ.Hole) (t : ℤ) (x : E → K) :
    (holeLoop Γ h t).value x =
      (∏ d ∈ Finset.univ.filter fun d : E × Bool => Γ.hole d = h, x d.1) ^ t := by
  have h0 : (holeLoop Γ h t).value x = ∏ e, x e ^ (holeLoop Γ h t).coord e := by
    unfold ATropicalPoint.value
    rw [holeLoop_strands]
    simp
  rw [h0, Finset.prod_filter, Fintype.prod_prod_type, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool]
  show x e ^ (t * _) = _
  by_cases h1 : Γ.hole (e, true) = h <;> by_cases h2 : Γ.hole (e, false) = h <;>
    simp [h1, h2, mul_zpow, zpow_mul, pow_two]

/-- **The loop around a hole gives the eigenvalue of the monodromy on the framing line**, as in
Definition 12.4 of the source: the canonical function of the loop of weight `2 * t` around the hole
has at the framed local system `L` the value `q ^ t`, for the square `q` of this eigenvalue. -/
theorem holeLoop_value_eq_eigenvalue (hL : ∀ e, L.coordinate e ≠ 0) {d : E × Bool} {q : K}
    (hq : IsHoleEigenvalueSq L d q) (t : ℤ) :
    (holeLoop Γ (Γ.hole d) t).value L.coordinate = q ^ t := by
  rw [holeLoop_value, eq_prod_hole_of_isHoleEigenvalueSq L hL hq]

/-- **The example `(1, 1, 0)` on the once-punctured torus.** The canonical function of the closed
curve along the edges `0` and `1` with weight two is the trace of the square of the monodromy of
a framed `PGL₂`-local system around the curve, the monodromy being made unimodular: this is its
value at every framed local system whose coordinates are not zero. The curve does not meet the
edge `2`, and the trace does not depend on the coordinate of this edge. -/
theorem weightTwo_value_eq_trace (L : FramedSystem torus K) (hL : ∀ e, L.coordinate e ≠ 0)
    {M : GL (Fin 2) K}
    (hM : ProjGenLinGroup.mk M = L.transport (1, false) * L.transport (0, true)) :
    weightTwo.value L.coordinate = Matrix.trace (M.val ^ 2) / M.val.det := by
  have h := trace_loopMatrix_eq_monodromy L hL (r := [(0, true), (1, false)]) (n := 1) (by simp)
    (by simp [IsTurn]; decide) ⟨M, by simpa using hM, rfl⟩
  have h0 := hL 0
  have h1 := hL 1
  rw [loopMatrix_pair, if_neg (by decide), if_pos (by decide)] at h
  rw [weightTwo_value _ h0 h1, eq_div_iff M.det_ne_zero]
  rw [pow_one, pow_one, pow_one, pow_one, eq_div_iff M.det_ne_zero] at h
  simp only [xLeftStep, xRightStep, trace_fin_two, mul_apply, Fin.sum_univ_two, pow_two,
    det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil] at h ⊢
  have e : L.coordinate 0 * L.coordinate 1 + 2 * L.coordinate 1 + L.coordinate 1 / L.coordinate 0 +
      2 / L.coordinate 0 + 1 / (L.coordinate 0 * L.coordinate 1) =
      (1 + (L.coordinate 0)⁻¹ + (L.coordinate 0)⁻¹ * (L.coordinate 1)⁻¹) ^ 2 *
        (L.coordinate 0 * L.coordinate 1) - 2 := by
    field_simp
    ring
  linear_combination h + e * (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0)

/-- The canonical function of the point `(1, 1, 0)` itself: the trace of the square of the
monodromy around the curve of the framed local system whose coordinates are the variables. -/
theorem canonicalA_weightTwo_eq_trace
    {L : FramedSystem torus (FractionRing (MvPolynomial (Fin 3) ℤ))}
    (hL : L.coordinate = coord)
    {M : GL (Fin 2) (FractionRing (MvPolynomial (Fin 3) ℤ))}
    (hM : ProjGenLinGroup.mk M = L.transport (1, false) * L.transport (0, true)) :
    canonicalA torus weightTwo = Matrix.trace (M.val ^ 2) / M.val.det := by
  rw [canonicalA, ← hL]
  exact weightTwo_value_eq_trace L (fun e => hL ▸ coord_ne_zero e) hM

end Monodromy

end CanonicalASanity

end FockGoncharov
