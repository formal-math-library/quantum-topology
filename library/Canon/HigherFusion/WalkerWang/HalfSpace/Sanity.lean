/-
Tests for the Walker–Wang model on the half space.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.KinkedPatch
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Loop
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Semions
import Canon.Lemmas.HigherFusion.WalkerWang.LatticeEnds
import Canon.Lemmas.HigherFusion.WalkerWang.PatchGenus
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.FluxKilling
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.ToricCommute
import Canon.Lemmas.HigherFusion.WalkerWang.SemionAdjacent
import Canon.Lemmas.HigherFusion.WalkerWang.TermCommute
import Canon.Lemmas.HigherFusion.WalkerWang.ToricPlaquette
import Canon.Lemmas.HigherFusion.WalkerWang.TrivialTerms
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the Walker–Wang model on the half space

* The points are the integer points of the closed half space; a point of the boundary plane has
  five neighbours and three nodes, a point above it six and four.
* Every edge has its two ends, no edge leaves downwards from the boundary plane.
* The lattice split along `(1, 2, 3)` and seen along `(√2, √3, -1)` is one; no lattice is seen
  vertically, from below, split along an axis or with two equal components. In the example every
  node is trivalent and none is a source or a sink; there are lattices as near as one likes to
  the diagonal, and as long as they keep the order of the axes their nodes are those of the
  example. Away from the boundary plane every plaquette has the source's ten edges.
* The semion and the Fibonacci theory have two states at an edge and four and five at a node.
  A semion node keeps `(-1) · 1 = -1` in its order and kills it in the other; a Fibonacci node may
  have three `τ`; every node keeps the vacuum; reversing all edges and dualising changes nothing.
* A vertex term is a projection, keeps exactly the fusions in the cyclic order seen by the
  viewer, and reads a reversed edge as the dual label; without multiplicities what it keeps is
  given by the labels of the edges alone. For semions it keeps a labelling exactly where the three
  labels at the node multiply to one; where one edge is split into two these are read clockwise.
* The loop of a square of the boundary plane passes under the vertical edge at one corner alone;
  loops of other lattices pass also under edges of their own plaquette. Where the projected
  boundary crosses itself the semion loop takes the vacuum to the loop with phase `i` and back
  with `-i`, as a loop with the framing of the plaquette does. In every lattice every node has
  three ends and the leg is the one off the loop. A cycle with all its legs on one side is closed up
  to a ribbon graph on a sphere.
* Split along `(-1, -2, 3)` and seen along `(-√2, -√3, -1)`, each of the three kinds of plaquette
  above the boundary plane has ten edges and its loop crosses two of its legs, one under (U) and
  one over (O), as in the source.
* In every volume, for every theory and lattice, each vertex term commutes with each plaquette
  term, also where the node is off the loop and holds one of its legs.
* Every plaquette term, for every theory, braiding and lattice, is an orthogonal projection, in
  every volume; it is one for the trivial theory, and its string with the vacuum label changes
  nothing. For semions the terms of adjacent squares commute on the configuration without strings;
  for the toric code any two terms commute, adjacent ones included.
* For a nondegenerate braiding a term keeps the trivial flux and kills every other; a semion flux
  exists, and so does a flux of the toric code.
* A plaquette term kills what is not admissible at one of its nodes; what is admissible there is,
  for every theory, admissible on its patch with the same labels in the same senses. For the
  toric code every term averages over flipping its boundary. For
  semions on that square it keeps the vacuum with weight `1/2`, makes the loop from it with weight
  `1/2` and takes a string through one half of the square to the other half with weight `i/2`,
  back with `-i/2`.
-/

namespace HigherFusion.WalkerWang.HalfSpaceTest

open CombinatorialMapB LatticeConjectures Quantum.Lattice

section Cells

/-- The points are the integer points of the closed half space. -/
theorem point_range :
    Set.range (fun p : Point => (p.1, p.2.1, (p.2.2 : ℤ))) = {v | 0 ≤ v.2.2} ∧
      Function.Injective fun p : Point => (p.1, p.2.1, (p.2.2 : ℤ)) := by
  constructor
  · ext ⟨x, y, z⟩
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp]
      exact Int.natCast_nonneg _
    · intro (hz : 0 ≤ z)
      exact ⟨(x, y, z.toNat), by simp [Int.toNat_of_nonneg hz]⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    simpa using h

open scoped Classical in
/-- Five neighbours on the boundary plane, six above it. -/
theorem point_neighbours (p : Point) :
    (Finset.univ.filter (HalfSpaceLattice.HasAxis p)).card = if p.2.2 = 0 then 5 else 6 := by
  by_cases hp : p.2.2 = 0
  · rw [if_pos hp, Finset.filter_congr (q := fun d => d ≠ (2, false)) fun d _ => by
      simp [HalfSpaceLattice.HasAxis, hp]]
    decide
  · rw [if_neg hp, Finset.filter_true_of_mem fun d _ => by
      simp [HalfSpaceLattice.HasAxis, hp]]
    decide

/-- At a point above the boundary plane there are four nodes, three pieces and three cubic edges
that begin there; on the plane three nodes and two pieces. -/
theorem site_count (p : Point) :
    Nat.card {x : Node // x.1 = p} = (if p.2.2 = 0 then 3 else 4) ∧
      Nat.card {e : Σ q : Point, Fin (nodeCount q - 1) // e.1 = p} =
        (if p.2.2 = 0 then 2 else 3) ∧
      Nat.card {e : Point × Fin 3 // e.1 = p} = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.sigmaSubtype p), Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · rw [Nat.card_congr (Equiv.sigmaSubtype p), Nat.card_eq_fintype_card, Fintype.card_fin]
    unfold nodeCount
    split_ifs <;> rfl
  · rw [Nat.card_congr (β := Fin 3)
      { toFun := fun e => e.1.2
        invFun := fun i => ⟨(p, i), rfl⟩
        left_inv := fun e => Subtype.ext (Prod.ext e.2.symm rfl)
        right_inv := fun _ => rfl }]
    simp

/-- The two ends of a cubic edge and of a piece of a segment give the same edge, and these
kinds of sites differ. -/
theorem site_ends (p : Point) (i : Fin 3) (q r : ℕ) (hq : q + 1 < nodeCount p)
    (hr : r < nodeCount (HalfSpaceLattice.step p i)) :
    endEdge ⟨p, ⟨q, by omega⟩⟩ (Sum.inl (i, true)) = Sum.inl (p, i) ∧
      endEdge ⟨HalfSpaceLattice.step p i, ⟨r, hr⟩⟩ (Sum.inl (i, false)) = Sum.inl (p, i) ∧
      endEdge ⟨p, ⟨q + 1, hq⟩⟩ (Sum.inr false) = endEdge ⟨p, ⟨q, by omega⟩⟩ (Sum.inr true) ∧
      endEdge ⟨p, ⟨q, by omega⟩⟩ (Sum.inr true) ≠ Sum.inl (p, i) ∧
      (Sum.inr ⟨p, ⟨q, by omega⟩⟩ : Site) ≠ Sum.inl (Sum.inl (p, i)) := by
  refine ⟨rfl, ?_, ?_, by simp [endEdge], by simp⟩
  · obtain ⟨x, y, z⟩ := p
    fin_cases i <;> simp [endEdge, HalfSpaceLattice.step]
  · simp [endEdge]

/-- No edge leaves the half space: at no node is there an end that points down from the boundary
plane, and the end of every other cubic edge is at the node where the edge attaches. -/
theorem site_boundary (S : HalfSpaceLattice) (p : Point) (d : Fin 3 × Bool) :
    (p.2.2 = 0 → ∀ q, Sum.inl (2, false) ∉ S.ends ⟨p, q⟩) ∧
      (¬(d = (2, false) ∧ p.2.2 = 0) → Sum.inl d ∈ S.ends ⟨p, S.nodeOf p d⟩) := by
  classical
  constructor
  · intro hp q h
    simp [HalfSpaceLattice.ends, HalfSpaceLattice.IsEndAt, HalfSpaceLattice.HasAxis, hp] at h
  · intro hd
    simpa [HalfSpaceLattice.ends, HalfSpaceLattice.IsEndAt, HalfSpaceLattice.HasAxis] using hd

end Cells

section Lattices

/-- The example: split along `(1, 2, 3)`, seen along `(√2, √3, -1)`. -/
theorem exampleLattice_data :
    exampleLattice.f = ![1, 2, 3] ∧ exampleLattice.n = ![Real.sqrt 2, Real.sqrt 3, -1] := by
  constructor
  · funext i
    fin_cases i <;> simp [exampleLattice, latticeAlong]
  · simp [exampleLattice, latticeAlong]

/-- No lattice is seen vertically or from below, and none is split along an axis, along the line
of sight or with two equal components. -/
theorem not_halfSpaceLattice (S : HalfSpaceLattice) :
    S.n ≠ ![0, 0, -1] ∧ S.n ≠ ![Real.sqrt 2, Real.sqrt 3, 1] ∧ S.f ≠ ![0, 0, 1] ∧
      S.f ≠ ![1, -1, 3] ∧ S.f ≠ S.n := by
  refine ⟨fun h => S.n_generic ![1, 0, 0] (by simp) ?_, fun h => ?_,
    fun h => S.f_ne_zero 0 (by simp [h]), fun h => ?_, fun h => S.f_transverse (0, true) ?_⟩
  · simp [h, Fin.sum_univ_three]
  · have := S.n_neg
    simp [h] at this
    linarith
  · exact absurd (S.f_abs_injective (show |S.f 0| = |S.f 1| by simp [h])) (by decide)
  · rw [h]
    simp [det3]
    ring

/-- In the example the two lowest ends share the first node and the two highest the last. -/
theorem exampleLattice_nodes (x : Node) :
    exampleLattice.ends x =
      if x.1.2.2 = 0 then
        (if (x.2 : ℕ) = 0 then {Sum.inl (1, false), Sum.inl (0, false), Sum.inr true}
        else if (x.2 : ℕ) = 1 then {Sum.inr false, Sum.inl (0, true), Sum.inr true}
        else {Sum.inr false, Sum.inl (1, true), Sum.inl (2, true)})
      else
        (if (x.2 : ℕ) = 0 then {Sum.inl (2, false), Sum.inl (1, false), Sum.inr true}
        else if (x.2 : ℕ) = 1 then {Sum.inr false, Sum.inl (0, false), Sum.inr true}
        else if (x.2 : ℕ) = 2 then {Sum.inr false, Sum.inl (0, true), Sum.inr true}
        else {Sum.inr false, Sum.inl (1, true), Sum.inl (2, true)}) := by
  obtain ⟨p, q, hq⟩ := x
  rw [exampleLattice, ends_latticeAlong]
  have h₁ : ∀ k < 3, intEnds ![1, 2, 3] true k =
      if k = 0 then {Sum.inl (1, false), Sum.inl (0, false), Sum.inr true}
      else if k = 1 then {Sum.inr false, Sum.inl (0, true), Sum.inr true}
      else {Sum.inr false, Sum.inl (1, true), Sum.inl (2, true)} := by decide +kernel
  have h₂ : ∀ k < 4, intEnds ![1, 2, 3] false k =
      if k = 0 then {Sum.inl (2, false), Sum.inl (1, false), Sum.inr true}
      else if k = 1 then {Sum.inr false, Sum.inl (0, false), Sum.inr true}
      else if k = 2 then {Sum.inr false, Sum.inl (0, true), Sum.inr true}
      else {Sum.inr false, Sum.inl (1, true), Sum.inl (2, true)} := by decide +kernel
  by_cases hp : p.2.2 = 0
  · simp only [hp, decide_true, if_true]
    exact h₁ q (by simpa [nodeCount, hp] using hq)
  · simp only [hp, decide_false, if_false]
    exact h₂ q (by simpa [nodeCount, hp] using hq)

/-- In the example every node has three ends, of which some leave it and some enter it. -/
theorem exampleLattice_trivalent (x : Node) :
    (exampleLattice.ends x).card = 3 ∧ (∃ e ∈ exampleLattice.ends x, exampleLattice.leaves e) ∧
      ∃ e ∈ exampleLattice.ends x, exampleLattice.leaves e = false := by
  obtain ⟨p, q, hq⟩ := x
  rw [exampleLattice, ends_latticeAlong]
  simp only [leaves_latticeAlong]
  by_cases hp : p.2.2 = 0
  · simp only [hp, decide_true]
    have hq3 : q < 3 := by simpa [nodeCount, hp] using hq
    clear hq
    interval_cases q <;> decide +kernel
  · simp only [hp, decide_false]
    have hq4 : q < 4 := by simpa [nodeCount, hp] using hq
    clear hq
    interval_cases q <;> decide +kernel

/-- No lattice is split in the plane of an axis and the line of sight. -/
theorem not_split_in_sight_plane (S : HalfSpaceLattice) (i : Fin 3) :
    S.f ≠ fun j => S.n j + if j = i then 1 else 0 := by
  intro h
  refine S.f_transverse (i, true) ?_
  rw [h]
  fin_cases i <;> simp [det3, axisVec] <;> ring

/-- The piece of a segment towards the next node leaves, the other one enters. -/
theorem leaves_segment (S : HalfSpaceLattice) :
    S.leaves (Sum.inr true) = true ∧ S.leaves (Sum.inr false) = false := by
  have h : 0 < ∑ i, S.f i * S.f i :=
    Finset.sum_pos (fun i _ => mul_self_pos.2 (S.f_ne_zero i)) Finset.univ_nonempty
  constructor
  · simpa [HalfSpaceLattice.leaves, HalfSpaceLattice.endVec] using h
  · simpa [HalfSpaceLattice.leaves, HalfSpaceLattice.endVec] using h.le

/-- The node of an end away from the boundary plane: the axis of smallest component attaches to
the two middle nodes, the two others to the first and the last. -/
theorem nodeOf_bulk (S : HalfSpaceLattice) (p : Point) (hp : p.2.2 ≠ 0) (i : Fin 3) :
    (S.nodeOf p (i, true) : ℕ) + S.nodeOf p (i, false) = 3 ∧
      ((∃ k, |S.f k| < |S.f i|) →
        (S.nodeOf p (i, true) : ℕ) = 0 ∨ (S.nodeOf p (i, true) : ℕ) = 3) := by
  classical
  have hv : ∀ d : Fin 3 × Bool, ∑ l, S.endVec (Sum.inl d) l * S.f l =
      if d.2 then S.f d.1 else -S.f d.1 := by
    rintro ⟨k, _ | _⟩ <;>
      simp [HalfSpaceLattice.endVec, axisVec]
  have hcard : ∀ v : ℝ, ((Finset.univ.filter fun d : Fin 3 × Bool => HalfSpaceLattice.HasAxis p d ∧
      ∑ l, S.endVec (Sum.inl d) l * S.f l < v).card) =
        ∑ k : Fin 3, ((if S.f k < v then 1 else 0) + if -S.f k < v then 1 else 0) := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    simp only [hv, HalfSpaceLattice.HasAxis, hp, and_false, not_false_eq_true, true_and, if_true,
      Bool.false_eq_true, if_false]
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ k : Fin 3, if |S.f k| < |S.f i| then 1 else 0 := ⟨_, rfl⟩
  have hpos : ∀ k, ((if S.f k < |S.f i| then 1 else 0) + if -S.f k < |S.f i| then 1 else 0) =
      1 + if |S.f k| < |S.f i| then 1 else 0 := fun k => by
    have := abs_nonneg (S.f i)
    simp only [abs_lt]
    rcases lt_or_gt_of_ne (S.f_ne_zero k) with h | h <;> split_ifs <;> grind
  have hneg : ∀ k, (((if S.f k < -|S.f i| then 1 else 0) + if -S.f k < -|S.f i| then 1 else 0) +
      if |S.f k| < |S.f i| then 1 else 0) = if k = i then 0 else 1 := fun k => by
    have := abs_nonneg (S.f i)
    by_cases hk : k = i
    · subst hk
      rcases abs_cases (S.f k) with h | h <;> split_ifs <;> grind
    · have : |S.f k| ≠ |S.f i| := fun h => hk (S.f_abs_injective h)
      rcases abs_cases (S.f k) with h | h <;> split_ifs <;> grind
  have h₁ : ∑ k : Fin 3, ((if S.f k < |S.f i| then 1 else 0) +
      if -S.f k < |S.f i| then 1 else 0) = 3 + m := by
    rw [Finset.sum_congr rfl fun k _ => hpos k, Finset.sum_add_distrib, hm]
    simp
  have h₂ : ∑ k : Fin 3, ((if S.f k < -|S.f i| then 1 else 0) +
      if -S.f k < -|S.f i| then 1 else 0) + m = 2 := by
    rw [hm, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hneg k]
    fin_cases i <;> decide
  have hm' : (∃ k, |S.f k| < |S.f i|) → m ≠ 0 := fun ⟨k, hk⟩ h0 => by
    rw [hm, Finset.sum_eq_zero_iff] at h0
    simpa [hk] using h0 k (Finset.mem_univ k)
  have hn : nodeCount p = 4 := by simp [nodeCount, hp]
  simp only [HalfSpaceLattice.nodeOf]
  rw [hcard, hcard]
  simp only [hv, hn, if_true, Bool.false_eq_true, if_false]
  rcases abs_cases (S.f i) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at h₁ h₂
    rw [h₁]
    exact ⟨by omega, fun hk => by have := hm' hk; omega⟩
  · rw [h] at h₁ h₂
    rw [neg_neg] at h₂
    rw [h₁]
    exact ⟨by omega, fun hk => by have := hm' hk; omega⟩

/-- Away from the boundary plane every plaquette has ten edges, as those of the three types in
the source: four cubic ones and six pieces of segments. -/
theorem loopLength_bulk (S : HalfSpaceLattice) (P : Plaquette) (hP : P.1.2.2 ≠ 0) :
    loopLength S P = 10 := by
  obtain ⟨p, k⟩ := P
  have hh : ∀ (q : Point) (l : Fin 3), q.2.2 ≠ 0 → (HalfSpaceLattice.step q l).2.2 ≠ 0 := by
    intro q l hq
    simp only [HalfSpaceLattice.step]
    split_ifs <;> omega
  have hne : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have ha := fun q hq => nodeOf_bulk S q hq (k + 1)
  have hb := fun q hq => nodeOf_bulk S q hq (k + 2)
  have hend : (∃ l, |S.f l| < |S.f (k + 1)|) ∨ ∃ l, |S.f l| < |S.f (k + 2)| := by
    rcases lt_trichotomy |S.f (k + 1)| |S.f (k + 2)| with h | h | h
    · exact Or.inr ⟨_, h⟩
    · exact absurd (S.f_abs_injective h) hne
    · exact Or.inl ⟨_, h⟩
  have hfix : ∀ (q : Point) (d : Fin 3 × Bool), q.2.2 ≠ 0 →
      (S.nodeOf q d : ℕ) = S.nodeOf p d := fun q d hq => by
    simp [HalfSpaceLattice.nodeOf, HalfSpaceLattice.HasAxis, nodeCount, hq, hP]
  have hlt : ∀ d, (S.nodeOf p d : ℕ) < 4 := fun d => by
    simpa [nodeCount, hP] using (S.nodeOf p d).isLt
  simp only [loopLength, HalfSpaceLattice.visits, HalfSpaceLattice.cornerVisits,
    List.length_append, List.length_map, List.length_range,
    hfix _ _ (hh _ _ hP), hfix _ _ (hh _ _ (hh _ _ hP))]
  have := (ha p hP).1
  have := (hb p hP).1
  have := hlt (k + 1, true)
  have := hlt (k + 2, true)
  rcases hend with h | h
  · rcases (ha p hP).2 h with h' | h' <;> omega
  · rcases (hb p hP).2 h with h' | h' <;> omega

/-- In any neighbourhood of the directions of the body diagonal, splitting along it and looking
back along it, there is a lattice, with the axes in their order along the splitting. -/
theorem exists_near_diagonal (ε : ℝ) (hε : 0 < ε) :
    ∃ S : HalfSpaceLattice, (0 < S.f 0 ∧ S.f 0 < S.f 1 ∧ S.f 1 < S.f 2) ∧
      ∀ i, |S.n i + 1| < ε ∧ |S.f i - 1| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε + 13)
  have h13 : (13 : ℝ) < N :=
    lt_of_le_of_lt (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]) hN
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / N := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ by positivity
  have hη13 : η * 13 < 1 := by rw [hη, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hηε : η * 4 < ε := by
    have h4 : 4 / ε < N := by linarith
    rw [div_lt_iff₀ hε] at h4
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    linarith
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have hp2 := Real.sqrt_nonneg 2
  have hp3 := Real.sqrt_nonneg 3
  let f : Fin 3 → ℝ := ![1 + η, 1 + 2 * η, 1 + 4 * η]
  let n : Fin 3 → ℝ := ![-1 - η ^ 2 * Real.sqrt 2, -1 - η ^ 2 * Real.sqrt 3, -1]
  have htrans : ∀ v : Fin 3 → ℤ, (∀ i, |v i| ≤ 1) → 2 * v 0 - 3 * v 1 + v 2 ≠ 0 →
      det3 n f (fun i => v i) ≠ 0 := by
    intro v hv hL
    have hb : ∀ i, |(v i : ℝ)| ≤ 1 := fun i => by exact_mod_cast hv i
    have hL' : (1 : ℝ) ≤ |2 * (v 0 : ℝ) - 3 * v 1 + v 2| := by
      exact_mod_cast Int.one_le_abs hL
    set u : Fin 3 → ℝ := ![Real.sqrt 3 * f 2, -(Real.sqrt 2 * f 2),
      Real.sqrt 2 * f 1 - Real.sqrt 3 * f 0] with hu
    have hub : ∀ i, |u i| ≤ 4 := by
      have h0 : Real.sqrt 3 * (1 + 4 * η) ≤ 4 := by nlinarith
      have h1 : Real.sqrt 2 * (1 + 4 * η) ≤ 4 := by nlinarith
      have h2 : Real.sqrt 2 * (1 + 2 * η) ≤ 4 := by nlinarith
      have h3 : Real.sqrt 3 * (1 + η) ≤ 4 := by nlinarith
      have h0' : 0 ≤ Real.sqrt 3 * (1 + 4 * η) := by positivity
      have h1' : 0 ≤ Real.sqrt 2 * (1 + 4 * η) := by positivity
      have h2' : 0 ≤ Real.sqrt 2 * (1 + 2 * η) := by positivity
      have h3' : 0 ≤ Real.sqrt 3 * (1 + η) := by positivity
      intro i
      fin_cases i
      · change |Real.sqrt 3 * (1 + 4 * η)| ≤ 4
        rw [abs_le]; constructor <;> linarith
      · change |-(Real.sqrt 2 * (1 + 4 * η))| ≤ 4
        rw [abs_le]; constructor <;> linarith
      · change |Real.sqrt 2 * (1 + 2 * η) - Real.sqrt 3 * (1 + η)| ≤ 4
        rw [abs_le]; constructor <;> linarith
    have hsum : |(v 0 : ℝ) * u 0 + v 1 * u 1 + v 2 * u 2| ≤ 12 := by
      have := fun i => mul_le_mul (hb i) (hub i) (abs_nonneg _) zero_le_one
      simp only [← abs_mul] at this
      have h0 := this 0
      have h1 := this 1
      have h2 := this 2
      rw [abs_le] at h0 h1 h2 ⊢
      constructor <;> linarith
    have hdet : det3 n f (fun i => v i) = -η *
        ((2 * (v 0 : ℝ) - 3 * v 1 + v 2) + η * (v 0 * u 0 + v 1 * u 1 + v 2 * u 2)) := by
      simp [det3, n, f, hu]
      ring
    rw [hdet]
    refine mul_ne_zero (neg_ne_zero.2 hη0.ne') fun h => ?_
    rw [abs_le] at hsum
    rcases le_abs.1 hL' with h' | h' <;> nlinarith
  refine ⟨{
    f := f
    n := n
    n_neg := by simp [n]
    n_generic := fun v hv h0 => ?_
    f_ne_zero := fun i => by fin_cases i <;> simp [f] <;> linarith
    f_abs_injective := fun i j h => ?_
    f_transverse := fun d => by
      have h : ∀ d : Fin 3 × Bool, (∀ i, |axisVec d i| ≤ 1) ∧
          2 * axisVec d 0 - 3 * axisVec d 1 + axisVec d 2 ≠ 0 := by decide
      exact htrans (axisVec d) (h d).1 (h d).2
    f_transverse_diagonal := fun d d' hd => by
      have h : ∀ d d' : Fin 3 × Bool, d.1 ≠ d'.1 → (∀ i, |axisVec d i + axisVec d' i| ≤ 1) ∧
          2 * (axisVec d 0 + axisVec d' 0) - 3 * (axisVec d 1 + axisVec d' 1) +
            (axisVec d 2 + axisVec d' 2) ≠ 0 := by decide
      simpa using htrans (fun i => axisVec d i + axisVec d' i) (h d d' hd).1 (h d d' hd).2
    forward := fun _ => true },
    ⟨by simp [f]; linarith, by simp [f]; linarith, by simp [f]; linarith⟩,
    fun i => ?_⟩
  · have hN0 : (N : ℝ) ≠ 0 := by linarith
    have := quadValue_eq_zero_aux (v 0) (v 1) (-((v 0 + v 1 + v 2) * (N : ℤ) ^ 2)) (by
      push_cast
      simp [Fin.sum_univ_three, n, hη] at h0
      field_simp at h0
      linarith)
    refine hv (funext fun i => ?_)
    have h3 : v 0 + v 1 + v 2 = 0 := by
      have hN' : N ≠ 0 := by exact_mod_cast hN0
      simpa [hN'] using this.2.2
    fin_cases i <;> simp <;> omega
  · fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp [f, abs_of_pos (show 0 < 1 + η by linarith),
          abs_of_pos (show 0 < 1 + 2 * η by linarith),
          abs_of_pos (show 0 < 1 + 4 * η by linarith)] at h; linarith)
  · have he : η ^ 2 * 2 < ε := by nlinarith
    have ha : |η| = η := abs_of_pos hη0
    fin_cases i <;>
      simp [f, n, ha, abs_of_nonneg hp2, abs_of_nonneg hp3,
        show -1 - η ^ 2 * Real.sqrt 2 + 1 = -(η ^ 2 * Real.sqrt 2) by ring,
        show -1 - η ^ 2 * Real.sqrt 3 + 1 = -(η ^ 2 * Real.sqrt 3) by ring] <;>
      constructor <;> nlinarith

/-- The symmetric point splitting with its ties broken: however near the diagonal, if the axes keep
their order along the splitting the nodes are those of the example. Three cubic edges go each way,
two of them at each end of the segment and one at each of the nodes between. -/
theorem ends_of_ordered (S : HalfSpaceLattice) (h₀ : 0 < S.f 0) (h₁ : S.f 0 < S.f 1)
    (h₂ : S.f 1 < S.f 2) (x : Node) : S.ends x = exampleLattice.ends x := by
  classical
  obtain ⟨hf, -⟩ := exampleLattice_data
  have hlt : ∀ d d' : Fin 3 × Bool,
      (∑ i, S.endVec (Sum.inl d') i * S.f i < ∑ i, S.endVec (Sum.inl d) i * S.f i ↔
        ∑ i, exampleLattice.endVec (Sum.inl d') i * exampleLattice.f i <
          ∑ i, exampleLattice.endVec (Sum.inl d) i * exampleLattice.f i) := by
    rintro ⟨i, s⟩ ⟨j, t⟩
    simp only [HalfSpaceLattice.endVec_inl_dot]
    rw [hf]
    have e : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
    fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
      norm_num [e, show (![1, 2, 3] : Fin 3 → ℝ) 2 = 3 from rfl] <;>
      linarith
  have hnode : ∀ p d, S.nodeOf p d = exampleLattice.nodeOf p d := fun p d => by
    refine Fin.ext ?_
    simp only [HalfSpaceLattice.nodeOf]
    rw [Finset.filter_congr fun d' _ => and_congr_right fun _ => hlt d d']
  ext e
  simp only [HalfSpaceLattice.ends, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases e with d | (_ | _) <;> simp [HalfSpaceLattice.IsEndAt, hnode]

/-- Seen from near the diagonal the three axes follow each other counterclockwise, as the axes of
an isometric drawing of the cubic lattice do. -/
theorem axes_counterclockwise (S : HalfSpaceLattice) (hn : ∀ i, S.n i < 0) :
    S.IsCounterclockwise (S.endVec (Sum.inl (0, true))) (S.endVec (Sum.inl (1, true)))
      (S.endVec (Sum.inl (2, true))) := by
  have := hn 0
  have := hn 2
  refine Or.inl ⟨?_, ?_⟩ <;>
    simpa [det3, HalfSpaceLattice.endVec, axisVec] using (by assumption)

end Lattices

section Dimensions

/-- The semions have one splitting for each product. -/
theorem card_V_semion (a b c : ℤˣ) :
    Fintype.card (FusionTheory.semion.V a b c) = if a * b = c then 1 else 0 := by
  change Fintype.card (PLift (a * b = c)) = _
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun _ => Subsingleton.elim _ _⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun x => h x.down⟩

open scoped Classical in
/-- The Fibonacci theory has five splittings. -/
theorem card_V_fibonacci (a b c : Bool) :
    Fintype.card (FusionTheory.fibonacci.V a b c) =
      if Nonempty (FusionTheory.fibonacci.V a b c) then 1 else 0 := by
  classical
  have : Subsingleton (FusionTheory.fibonacci.V a b c) :=
    inferInstanceAs (Subsingleton (PLift _))
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨h.some, fun _ => Subsingleton.elim _ _⟩
  · exact Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 h)

/-- Two states at an edge; at a node four for the semions and five for Fibonacci anyons. -/
theorem localDim_examples (e : Edge) (x : Node) :
    localDim FusionTheory.semion (Sum.inl e) = 2 ∧
      localDim FusionTheory.semion (Sum.inr x) = 4 ∧
      localDim FusionTheory.fibonacci (Sum.inl e) = 2 ∧
      localDim FusionTheory.fibonacci (Sum.inr x) = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_congr (Equiv.refl ℤˣ)).trans Fintype.card_units_int
  · refine (Fintype.card_congr
      (Equiv.refl (Σ a b c : ℤˣ, FusionTheory.semion.V a b c))).trans ?_
    simp only [Fintype.card_sigma, card_V_semion]
    decide
  · exact (Fintype.card_congr (Equiv.refl Bool)).trans Fintype.card_bool
  · classical
    refine (Fintype.card_congr
      (Equiv.refl (Σ a b c : Bool, FusionTheory.fibonacci.V a b c))).trans ?_
    simp only [Fintype.card_sigma, card_V_fibonacci, FusionTheory.nonempty_V_fibonacci_iff,
      Fintype.sum_bool]
    decide

end Dimensions

section VertexTerms

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- A vertex term is an orthogonal projection. -/
theorem vertexTerm_isStarProjection (S : HalfSpaceLattice) (x : Node) :
    IsStarProjection (vertexTerm S T x) := by
  classical
  refine IsStarProjection.map (f := Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1
    funext c
    split_ifs <;> simp
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext c
    simp only [Pi.star_apply]
    split_ifs <;> simp

open scoped Classical in
/-- A vertex term keeps an admissible configuration and kills the others. -/
theorem vertexTerm_single (S : HalfSpaceLattice) (x : Node)
    (c : ∀ y : nodeSites S x, Fin (localDim T y)) :
    vertexTerm S T x (EuclideanSpace.single c 1) =
      if IsAdmissibleAt S T c x then EuclideanSpace.single c 1 else 0 := by
  ext c'
  simp only [vertexTerm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, EuclideanSpace.single]
  by_cases h : c' = c
  · subst h
    split_ifs <;> simp
  · split_ifs <;> simp [h]

/-- The chosen directions of the edges only say which of two dual labels is written: with every
edge reversed and every label replaced by its dual a node is kept in the same cases. -/
theorem vertexTerm_reversed (S : HalfSpaceLattice) (x : Node)
    (c c' : ∀ y : nodeSites S x, Fin (localDim T y))
    (he : ∀ (e : Edge) (h : Sum.inl e ∈ nodeSites S x),
      stateOn T c' (Sum.inl e) h = T.dual (stateOn T c (Sum.inl e) h))
    (hn : nodeState T c' x = nodeState T c x) :
    vertexTerm S T x (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 ↔
      vertexTerm { S with forward := fun e => !S.forward e } T x (EuclideanSpace.single c' 1) =
        EuclideanSpace.single c' 1 := by
  classical
  set S' : HalfSpaceLattice := { S with forward := fun e => !S.forward e }
  have hflow : ∀ e, flowLabel S' T c' e = flowLabel S T c e := fun e => by
    by_cases h : Sum.inl e ∈ nodeSites S x
    · rw [flowLabel, flowLabel, dif_pos h]
      refine Eq.trans ?_ (dif_pos h).symm
      rw [he e h]
      show (if (!S.forward e) = true then _ else _) = _
      cases S.forward e
      · rfl
      · exact T.dual_dual _
    · rw [flowLabel, flowLabel, dif_neg h]
      simp [h]
  have hadm : IsAdmissibleAt S' T c' x ↔ IsAdmissibleAt S T c x := by
    constructor <;> rintro ⟨s, hs, hs'⟩
    · refine ⟨s, hn ▸ hs, fun r a b hr ha hb h₁ h₂ h₃ => ?_⟩
      rw [← hflow, ← hflow, ← hflow]
      exact hs' r a b hr ha hb h₁ h₂ h₃
    · refine ⟨s, hn.trans hs, fun r a b hr ha hb h₁ h₂ h₃ => ?_⟩
      rw [hflow, hflow, hflow]
      exact hs' r a b hr ha hb h₁ h₂ h₃
  have key : ∀ (S₀ : HalfSpaceLattice) (c₀ : ∀ y : nodeSites S₀ x, Fin (localDim T y)),
      vertexTerm S₀ T x (EuclideanSpace.single c₀ 1) = EuclideanSpace.single c₀ 1 ↔
        IsAdmissibleAt S₀ T c₀ x := fun S₀ c₀ => by
    rw [vertexTerm_single]
    split_ifs with h
    · simp [h]
    · exact iff_of_false (fun h0 => by simpa using h0.symm) h
  exact ((key S c).trans hadm.symm).trans (key S' c').symm

/-- The second node above the plane at `(0, 0, 1)`: its ends are backwards along `f`, along
`-x`, and forwards along `f`. -/
def middleNode : Node := ⟨(0, 0, 1), ⟨1, by decide⟩⟩

/-- The cyclic order of the three ends of this node, by signs. -/
theorem middleNode_order :
    ∀ r ∈ ({Sum.inr false, Sum.inl (0, false), Sum.inr true} : Finset End),
      ∀ a ∈ ({Sum.inr false, Sum.inl (0, false), Sum.inr true} : Finset End),
        ∀ b ∈ ({Sum.inr false, Sum.inl (0, false), Sum.inr true} : Finset End),
          (∀ q ∈ orderNumbers 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
            (intEndVec ![1, 2, 3] b), QuadDecided q) ∧
          (decide (0 < intWeight ![1, 2, 3] a) = decide (0 < intWeight ![1, 2, 3] b) →
            decide (0 < intWeight ![1, 2, 3] r) ≠ decide (0 < intWeight ![1, 2, 3] a) →
            (intCounterclockwise 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
                (intEndVec ![1, 2, 3] b) = true ↔
              r = Sum.inr true ∧ a = Sum.inl (0, false) ∧ b = Sum.inr false)) := by
  decide +kernel

/-- At this node a configuration is admissible exactly when the node holds a splitting of the
label of the piece ahead into those of the edge along `-x` and of the piece behind, in this
order; for edges directed against `f` the labels are the duals. -/
theorem vertexTerm_order (fw : Bool)
    (c : ∀ y : nodeSites { exampleLattice with forward := fun _ => fw } middleNode,
      Fin (localDim T y)) :
    let S : HalfSpaceLattice := { exampleLattice with forward := fun _ => fw }
    ∀ (h₁ : Sum.inl (endEdge middleNode (Sum.inl (0, false))) ∈ nodeSites S middleNode)
      (h₂ : Sum.inl (endEdge middleNode (Sum.inr false)) ∈ nodeSites S middleNode)
      (h₃ : Sum.inl (endEdge middleNode (Sum.inr true)) ∈ nodeSites S middleNode),
    (vertexTerm S T middleNode (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 ↔
      ∃ s, nodeState T c middleNode = some s ∧
        (s.1, s.2.1, s.2.2.1) =
          if fw then (stateOn T c _ h₁, stateOn T c _ h₂, stateOn T c _ h₃)
          else (T.dual (stateOn T c _ h₁), T.dual (stateOn T c _ h₂),
            T.dual (stateOn T c _ h₃))) := by
  intro S h₁ h₂ h₃
  have hends : S.ends middleNode = {Sum.inr false, Sum.inl (0, false), Sum.inr true} := by
    change exampleLattice.ends middleNode = _
    have h := exampleLattice_nodes middleNode
    simpa [middleNode] using h
  have hlv : ∀ e : End, S.leaves e = exampleLattice.leaves e := fun e => rfl
  have hcc : ∀ r a b : End, r ∈ S.ends middleNode → a ∈ S.ends middleNode →
      b ∈ S.ends middleNode → S.leaves a = S.leaves b → S.leaves r ≠ S.leaves a →
      (S.IsCounterclockwise (S.endVec r) (S.endVec a) (S.endVec b) ↔
        r = Sum.inr true ∧ a = Sum.inl (0, false) ∧ b = Sum.inr false) := by
    intro r a b hr ha hb hab hra
    simp only [hlv, exampleLattice, leaves_latticeAlong] at hab hra
    change exampleLattice.IsCounterclockwise (exampleLattice.endVec r) (exampleLattice.endVec a)
      (exampleLattice.endVec b) ↔ _
    rw [hends] at hr ha hb
    simp only [exampleLattice, endVec_latticeAlong]
    have hd := middleNode_order r hr a ha b hb
    rw [isCounterclockwise_iff hd.1]
    exact hd.2 hab hra
  have hflow : ∀ (e : Edge) (he : Sum.inl e ∈ nodeSites S middleNode),
      flowLabel S T c e = if fw then stateOn T c (Sum.inl e) he
        else T.dual (stateOn T c (Sum.inl e) he) := fun e he => by
    rw [flowLabel, dif_pos he]
    rfl
  have hout : S.leaves (Sum.inr true) = true := by
    rw [hlv, exampleLattice, leaves_latticeAlong]
    decide +kernel
  rw [vertexTerm_single]
  have hne : EuclideanSpace.single c (1 : ℂ) ≠ 0 := by simp
  constructor
  · intro h
    by_cases ha : IsAdmissibleAt S T c middleNode
    · obtain ⟨s, hs, hs'⟩ := ha
      refine ⟨s, hs, ?_⟩
      have hab : S.leaves (Sum.inl (0, false)) = S.leaves (Sum.inr false) ∧
          S.leaves (Sum.inr true) ≠ S.leaves (Sum.inl (0, false)) := by
        simp only [hlv, exampleLattice, leaves_latticeAlong]
        decide +kernel
      have := hs' (Sum.inr true) (Sum.inl (0, false)) (Sum.inr false) (by simp [hends])
        (by simp [hends]) (by simp [hends])
        ((hcc _ _ _ (by simp [hends]) (by simp [hends]) (by simp [hends]) hab.1 hab.2).2
          ⟨rfl, rfl, rfl⟩) hab.1 hab.2
      rw [if_pos hout, hflow _ h₁, hflow _ h₂, hflow _ h₃] at this
      rw [this]
      cases fw <;> rfl
    · rw [if_neg ha] at h
      exact absurd h.symm hne
  · rintro ⟨s, hs, hs'⟩
    rw [if_pos]
    refine ⟨s, hs, fun r a b hr ha hb hccw hab hra => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := (hcc r a b hr ha hb hab hra).1 hccw
    rw [if_pos hout, hflow _ h₁, hflow _ h₂, hflow _ h₃, hs']
    cases fw <;> rfl

/-- Without fusion multiplicities the configurations that a vertex term keeps are determined by
the labels of the three edges alone, as in the space of labellings of the edges. -/
theorem vertexTerm_edges_determine (fw : Bool) (hN : ∀ a b c, Subsingleton (T.V a b c))
    (c c' : ∀ y : nodeSites { exampleLattice with forward := fun _ => fw } middleNode,
      Fin (localDim T y)) :
    let S : HalfSpaceLattice := { exampleLattice with forward := fun _ => fw }
    vertexTerm S T middleNode (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 →
      vertexTerm S T middleNode (EuclideanSpace.single c' 1) = EuclideanSpace.single c' 1 →
      (∀ (e : Edge) (he : Sum.inl e ∈ nodeSites S middleNode), c ⟨_, he⟩ = c' ⟨_, he⟩) →
      c = c' := by
  intro S hc hc' he
  have hends : S.ends middleNode = {Sum.inr false, Sum.inl (0, false), Sum.inr true} := by
    change exampleLattice.ends middleNode = _
    simpa [middleNode] using exampleLattice_nodes middleNode
  have hmem : ∀ e ∈ S.ends middleNode, Sum.inl (endEdge middleNode e) ∈ nodeSites S middleNode :=
    fun e h => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e, h, rfl⟩)
  have h₁ := hmem (Sum.inl (0, false)) (by simp [hends])
  have h₂ := hmem (Sum.inr false) (by simp [hends])
  have h₃ := hmem (Sum.inr true) (by simp [hends])
  obtain ⟨s, hs, hs'⟩ := (vertexTerm_order T fw c h₁ h₂ h₃).1 hc
  obtain ⟨t, ht, ht'⟩ := (vertexTerm_order T fw c' h₁ h₂ h₃).1 hc'
  simp only [stateOn, he] at hs'
  simp only [stateOn] at ht'
  have hst : s = t := by
    rw [← ht'] at hs'
    obtain ⟨a, b, u, x⟩ := s
    obtain ⟨a', b', u', x'⟩ := t
    simp only [Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl⟩ := hs'
    rw [Subsingleton.elim x x']
  funext y
  obtain ⟨y, hy⟩ := y
  rcases Finset.mem_insert.1 hy with rfl | hy'
  · simp only [nodeState, dif_pos hy] at hs ht
    subst hst
    exact (Fintype.equivFin _).symm.injective (Option.some.inj (hs.trans ht.symm))
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hy'
    exact he _ hy

/-- The configuration at the middle node with the labels `a` on the edge along `-x`, `b` on the
piece behind and `u` on the piece ahead, and the state `s` at the node. -/
noncomputable def middleConfig (a b u : M) (s : Σ a b c, T.V a b c) :
    ∀ y : nodeSites exampleLattice middleNode, Fin (localDim T y) := fun y =>
  Fintype.equivFin (SiteState T y.1) (match (y.1 : Site) with
    | Sum.inl e => (if e = endEdge middleNode (Sum.inl (0, false)) then a
        else if e = endEdge middleNode (Sum.inr false) then b else u : M)
    | Sum.inr _ => s)

open scoped Classical in
/-- The vertex term of the middle node keeps this configuration exactly when the node holds a
splitting of `u` into `a` and `b`, in this order. -/
theorem vertexTerm_middle (a b u : M) (s : Σ a b c, T.V a b c) :
    vertexTerm exampleLattice T middleNode (EuclideanSpace.single (middleConfig T a b u s) 1) =
      if (s.1, s.2.1, s.2.2.1) = (a, b, u) then EuclideanSpace.single (middleConfig T a b u s) 1
      else 0 := by
  have hends : exampleLattice.ends middleNode =
      {Sum.inr false, Sum.inl (0, false), Sum.inr true} := by
    simpa [middleNode] using exampleLattice_nodes middleNode
  have hmem : ∀ e ∈ exampleLattice.ends middleNode,
      Sum.inl (endEdge middleNode e) ∈ nodeSites exampleLattice middleNode :=
    fun e h => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e, h, rfl⟩)
  have h₁ := hmem (Sum.inl (0, false)) (by simp [hends])
  have h₂ := hmem (Sum.inr false) (by simp [hends])
  have h₃ := hmem (Sum.inr true) (by simp [hends])
  have key : vertexTerm exampleLattice T middleNode
        (EuclideanSpace.single (middleConfig T a b u s) 1) =
        EuclideanSpace.single (middleConfig T a b u s) 1 ↔
      ∃ t, nodeState T (middleConfig T a b u s) middleNode = some t ∧
        (t.1, t.2.1, t.2.2.1) = (stateOn T (middleConfig T a b u s) _ h₁,
          stateOn T (middleConfig T a b u s) _ h₂, stateOn T (middleConfig T a b u s) _ h₃) :=
    vertexTerm_order T true (middleConfig T a b u s) h₁ h₂ h₃
  have hs : ∀ (y : Site) (hy : y ∈ nodeSites exampleLattice middleNode),
      stateOn T (middleConfig T a b u s) y hy = (match y with
        | Sum.inl e => (if e = endEdge middleNode (Sum.inl (0, false)) then a
            else if e = endEdge middleNode (Sum.inr false) then b else u : M)
        | Sum.inr _ => s) := fun y hy => by
    cases y <;> exact (Fintype.equivFin _).symm_apply_apply _
  have hnode : nodeState T (middleConfig T a b u s) middleNode = some s := by
    rw [nodeState, dif_pos (show Sum.inr middleNode ∈ nodeSites exampleLattice middleNode from
      Finset.mem_insert_self _ _)]
    exact congrArg some (hs _ _)
  have he : endEdge middleNode (Sum.inr false) ≠ endEdge middleNode (Sum.inl (0, false)) ∧
      endEdge middleNode (Sum.inr true) ≠ endEdge middleNode (Sum.inl (0, false)) ∧
      endEdge middleNode (Sum.inr true) ≠ endEdge middleNode (Sum.inr false) := by
    decide +kernel
  rw [hnode, hs _ h₁, hs _ h₂, hs _ h₃] at key
  simp only [if_true, if_neg he.1, if_neg he.2.1, if_neg he.2.2, Option.some.injEq,
    exists_eq_left'] at key
  split_ifs with h
  · exact key.2 h
  · by_cases ha : IsAdmissibleAt exampleLattice T (middleConfig T a b u s) middleNode
    · exact absurd (key.1 ((vertexTerm_single T _ _ _).trans (if_pos ha))) h
    · exact (vertexTerm_single T _ _ _).trans (if_neg ha)

/-- For the semions a node holding `(-1) · 1 = -1` in this order is kept with these three labels
and killed with the first two exchanged or with two labels `1`; a node of the Fibonacci theory
may have three `τ`. -/
theorem vertexTerm_semion_fibonacci :
    let s : Σ a b c : ℤˣ, FusionTheory.semion.V a b c := ⟨-1, 1, -1, ⟨mul_one _⟩⟩
    let τ : Σ a b c : Bool, FusionTheory.fibonacci.V a b c :=
      ⟨true, true, true, ⟨by decide⟩⟩
    let V := vertexTerm exampleLattice FusionTheory.semion middleNode
    let c := fun a b u => EuclideanSpace.single (middleConfig FusionTheory.semion a b u s) (1 : ℂ)
    let d := EuclideanSpace.single (middleConfig FusionTheory.fibonacci true true true τ) (1 : ℂ)
    V (c (-1) 1 (-1)) = c (-1) 1 (-1) ∧ V (c 1 (-1) (-1)) = 0 ∧ V (c (-1) 1 1) = 0 ∧
      vertexTerm exampleLattice FusionTheory.fibonacci middleNode d = d := by
  intro s τ V c d
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [V, c, s, vertexTerm_middle]
  · simp [V, c, s, vertexTerm_middle]
  · simp [V, c, s, vertexTerm_middle]
  · simp [d, τ, vertexTerm_middle]

/-- At the middle node a vertex of the Fibonacci theory is killed when exactly one of its labels
is `τ`, whatever the node holds, and has a state that is kept otherwise. -/
theorem vertexTerm_fibonacci (a b u : Bool) :
    let d := fun s => EuclideanSpace.single (middleConfig FusionTheory.fibonacci a b u s) (1 : ℂ)
    let V := vertexTerm exampleLattice FusionTheory.fibonacci middleNode
    (∀ s, V (d s) = 0) ↔ a.toNat + b.toNat + u.toNat = 1 := by
  intro d V
  have hfib : ∀ a b u : Bool, Anyon.fibN a b u ↔ ¬ a.toNat + b.toNat + u.toNat = 1 := by decide
  constructor
  · intro h
    by_contra h'
    have hV : Nonempty (FusionTheory.fibonacci.V a b u) := by
      rw [FusionTheory.nonempty_V_fibonacci_iff, hfib]
      exact h'
    obtain ⟨v⟩ := hV
    have := h ⟨a, b, u, v⟩
    simp [V, d, vertexTerm_middle] at this
  · rintro h ⟨a', b', u', v⟩
    simp only [V, d, vertexTerm_middle]
    split_ifs with e
    · exfalso
      obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ u' = u := by simpa using e
      exact (hfib _ _ _).1 ((FusionTheory.nonempty_V_fibonacci_iff _ _ _).1 ⟨v⟩) h
    · rfl

open scoped Classical in
/-- In every lattice the condition of a vertex term is one equation: one order of the three ends
fixes what the node must hold, so at no node is every configuration kept. -/
theorem vertexTerm_one_equation (S : HalfSpaceLattice) (x : Node) :
    ∃ r a b : End, r ∈ S.ends x ∧ a ∈ S.ends x ∧ b ∈ S.ends x ∧ r ≠ a ∧ r ≠ b ∧ a ≠ b ∧
      ∀ c : ∀ y : nodeSites S x, Fin (localDim T y),
        vertexTerm S T x (EuclideanSpace.single c 1) =
          if ∃ s, nodeState T c x = some s ∧ (s.1, s.2.1, s.2.2.1) =
            (if S.leaves r then (flowLabel S T c (endEdge x a), flowLabel S T c (endEdge x b),
              flowLabel S T c (endEdge x r))
            else (flowLabel S T c (endEdge x b), flowLabel S T c (endEdge x a),
              flowLabel S T c (endEdge x r)))
          then EuclideanSpace.single c 1 else 0 := by
  obtain ⟨⟨r, a, b⟩, ⟨hr, ha, hb, hc, hab, hra⟩, huniq⟩ := S.existsUnique_odd_end x
  have hne : a ≠ b := fun h => by
    subst h
    simp only [HalfSpaceLattice.IsCounterclockwise, det3] at hc
    rcases hc with h | h | h <;> linarith [h.1, h.2]
  refine ⟨r, a, b, hr, ha, hb, fun h => hra (h ▸ rfl),
    fun h => hra ((congrArg S.leaves h).trans hab.symm), hne, fun c => ?_⟩
  rw [vertexTerm_single]
  refine if_congr ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h r a b hr ha hb hc hab hra⟩, fun ⟨s, hs, h⟩ =>
    ⟨s, hs, fun r' a' b' h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩⟩ rfl rfl
  obtain ⟨rfl, rfl, rfl⟩ : r' = r ∧ a' = a ∧ b' = b := by
    have := huniq (r', a', b') ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    simpa using this
  exact h

/-- The vertex term keeps the configuration without excitations: vacuum labels and their
splitting. -/
theorem vertexTerm_vacuum (S : HalfSpaceLattice) (hS : ∀ e, S.forward e = true) (x : Node)
    (c : ∀ y : nodeSites S x, Fin (localDim T y))
    (he : ∀ (e : Edge) (h : Sum.inl e ∈ nodeSites S x), stateOn T c (Sum.inl e) h = T.one)
    (hn : nodeState T c x = some ⟨T.one, T.one, T.one, T.unitL T.one⟩) :
    vertexTerm S T x (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 := by
  have hflow : ∀ e, flowLabel S T c e = T.one := fun e => by
    by_cases h : Sum.inl e ∈ nodeSites S x
    · rw [flowLabel, dif_pos h]
      exact (if_pos (hS e)).trans (he e h)
    · rw [flowLabel, dif_neg h]
  rw [vertexTerm_single, if_pos ⟨_, hn, fun r a b _ _ _ _ _ _ => by simp [hflow]⟩]

/-- The last node of a vertex of the boundary plane. -/
def lastNode : Node := ⟨(0, 0, 0), ⟨2, by decide⟩⟩

/-- The cyclic order of its three ends, by signs. -/
theorem lastNode_order :
    intEnds ![1, 2, 3] true 2 = {Sum.inr false, Sum.inl (1, true), Sum.inl (2, true)} ∧
    ∀ r ∈ intEnds ![1, 2, 3] true 2, ∀ a ∈ intEnds ![1, 2, 3] true 2,
      ∀ b ∈ intEnds ![1, 2, 3] true 2,
        (∀ q ∈ orderNumbers 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
            (intEndVec ![1, 2, 3] b), QuadDecided q) ∧
          (decide (0 < intWeight ![1, 2, 3] a) = decide (0 < intWeight ![1, 2, 3] b) →
            decide (0 < intWeight ![1, 2, 3] r) ≠ decide (0 < intWeight ![1, 2, 3] a) →
            (intCounterclockwise 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
                (intEndVec ![1, 2, 3] b) = true ↔
              r = Sum.inr false ∧ a = Sum.inl (2, true) ∧ b = Sum.inl (1, true))) := by
  decide +kernel

open scoped Classical in
/-- At the last node of a boundary vertex, where the piece behind is split into two cubic edges,
the first factor is the edge along `y` and the second the vertical edge: seen by the viewer they
follow the piece clockwise. -/
theorem vertexTerm_split (c : ∀ y : nodeSites exampleLattice lastNode, Fin (localDim T y))
    (h₁ : Sum.inl (endEdge lastNode (Sum.inl (1, true))) ∈ nodeSites exampleLattice lastNode)
    (h₂ : Sum.inl (endEdge lastNode (Sum.inl (2, true))) ∈ nodeSites exampleLattice lastNode)
    (h₃ : Sum.inl (endEdge lastNode (Sum.inr false)) ∈ nodeSites exampleLattice lastNode) :
    vertexTerm exampleLattice T lastNode (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 ↔
      ∃ s, nodeState T c lastNode = some s ∧
        (s.1, s.2.1, s.2.2.1) = (stateOn T c _ h₁, stateOn T c _ h₂, stateOn T c _ h₃) := by
  have hends : exampleLattice.ends lastNode =
      {Sum.inr false, Sum.inl (1, true), Sum.inl (2, true)} :=
    (ends_exampleLattice lastNode).trans (by simpa [lastNode] using lastNode_order.1)
  have hcc : ∀ r a b : End, r ∈ exampleLattice.ends lastNode → a ∈ exampleLattice.ends lastNode →
      b ∈ exampleLattice.ends lastNode → exampleLattice.leaves a = exampleLattice.leaves b →
      exampleLattice.leaves r ≠ exampleLattice.leaves a →
      (exampleLattice.IsCounterclockwise (exampleLattice.endVec r) (exampleLattice.endVec a)
          (exampleLattice.endVec b) ↔
        r = Sum.inr false ∧ a = Sum.inl (2, true) ∧ b = Sum.inl (1, true)) := by
    intro r a b hr ha hb hab hra
    simp only [leaves_exampleLattice] at hab hra
    rw [hends, ← lastNode_order.1] at hr ha hb
    simp only [exampleLattice, endVec_latticeAlong]
    have hd := lastNode_order.2 r hr a ha b hb
    rw [isCounterclockwise_iff hd.1]
    exact hd.2 hab hra
  have hflow : ∀ (e : Edge) (he : Sum.inl e ∈ nodeSites exampleLattice lastNode),
      flowLabel exampleLattice T c e = stateOn T c (Sum.inl e) he := fun e he => by
    rw [flowLabel, dif_pos he]
    rfl
  have hin : exampleLattice.leaves (Sum.inr false) = false ∧
      exampleLattice.leaves (Sum.inl (2, true)) = true ∧
      exampleLattice.leaves (Sum.inl (1, true)) = true := by
    simp only [leaves_exampleLattice]
    decide +kernel
  have hne : EuclideanSpace.single c (1 : ℂ) ≠ 0 := by simp
  rw [vertexTerm_single]
  constructor
  · intro h
    by_cases ha : IsAdmissibleAt exampleLattice T c lastNode
    · obtain ⟨s, hs, hs'⟩ := ha
      refine ⟨s, hs, ?_⟩
      have := hs' (Sum.inr false) (Sum.inl (2, true)) (Sum.inl (1, true)) (by simp [hends])
        (by simp [hends]) (by simp [hends])
        ((hcc _ _ _ (by simp [hends]) (by simp [hends]) (by simp [hends])
          (hin.2.1.trans hin.2.2.symm) (by simp [hin.1, hin.2.1])).2 ⟨rfl, rfl, rfl⟩)
        (hin.2.1.trans hin.2.2.symm) (by simp [hin.1, hin.2.1])
      rw [if_neg (by simp [hin.1]), hflow _ h₁, hflow _ h₂, hflow _ h₃] at this
      exact this
    · rw [if_neg ha] at h
      exact absurd h.symm hne
  · rintro ⟨s, hs, hs'⟩
    rw [if_pos]
    refine ⟨s, hs, fun r a b hr ha hb hccw hab hra => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := (hcc r a b hr ha hb hab hra).1 hccw
    rw [if_neg (by simp [hin.1]), hflow _ h₁, hflow _ h₂, hflow _ h₃, hs']
    rfl

open scoped Classical in
/-- For semions a vertex term of the example keeps the configuration of a labelling exactly where
the three labels at the node multiply to one. -/
theorem vertexTerm_parity (lab : Edge → ℤˣ) (x : Node) :
    vertexTerm exampleLattice (SignModel.signTheory true) x
        (EuclideanSpace.single (semionConfig lab (nodeSites exampleLattice x)) 1) =
      if ∏ e ∈ exampleLattice.ends x, lab (endEdge x e) = 1 then
        EuclideanSpace.single (semionConfig lab (nodeSites exampleLattice x)) 1 else 0 := by
  obtain ⟨hE, -, -⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
    ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
  have hends := (ends_exampleLattice x).trans hE
  set t := orderedEnds (decide (x.1.2.2 = 0)) x.2
  have hc := exampleLattice.card_ends x
  rw [hends] at hc
  obtain ⟨h12, h13, h23⟩ : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      · simp only [h, Finset.insert_eq_of_mem, Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true] at hc
        exact absurd hc (by have := Finset.card_le_two (a := t.1) (b := t.2.2); grind)
  rw [vertexTerm_single, if_congr (isAdmissibleAt_semionConfig lab x subset_rfl) rfl rfl]
  refine if_congr ?_ rfl rfl
  rw [hends, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_comm (lab _),
    mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]
  exact eq_comm

end VertexTerms

section Loops

/-- The square of the boundary plane at the origin. -/
def surfaceSquare : Plaquette := ((0, 0, 0), 2)

/-- The square at the origin that contains the second and third axis. -/
def uprightSquare : Plaquette := ((0, 0, 0), 0)

/-- The leg, the order and what lies above, at the eight visits of the square of the surface. -/
def surfaceTable : List LoopLine :=
  [(Sum.inl (2, true), true, some (2, false)), (Sum.inr false, false, none),
    (Sum.inl (1, false), false, none), (Sum.inl (0, true), false, none),
    (Sum.inl (2, true), false, none), (Sum.inr true, false, none),
    (Sum.inr true, false, none), (Sum.inl (0, false), false, none)]

/-- In every lattice every node has three ends, and the leg of a visit is the one that is neither
the end by which the loop comes nor the one by which it goes. -/
theorem leg_unique (S : HalfSpaceLattice) (P : Plaquette) (i : Fin (loopLength S P)) (x : Node)
    (e : End) :
    (S.ends x).card = 3 ∧
      (e = S.leg (visit S P i) ↔ e ∈ S.ends (visit S P i).node ∧ e ≠ (visit S P i).back ∧
        e ≠ (visit S P i).forth) :=
  ⟨S.card_ends x, S.leg_iff P i e⟩

/-- The ribbon graph that closes up a cycle and its legs by a copy of the cycle lies on a sphere when
all legs are on one side of the cycle. -/
theorem prism_sphere (k : ℕ) [NeZero k] (o : Bool) :
    (Patch.prism fun _ : Fin k => o).HasGenus 0 :=
  Patch.prism_hasGenus_zero k o

/-- Seen along `(√2, -√3, -1)` the boundary of the square at the origin crosses itself once. The
loop of the semion still squares to one: it makes the loop from the vacuum with phase `i` and
removes it with `-i`. A loop parallel to the drawn boundary would have real phases. -/
theorem plaquetteLoop_kink :
    let P : Plaquette := ((0, 0, 0), 2)
    let B : (c : ℤˣ) → _ := fun c =>
      (plaquetteLoop kinkedLattice P).loopOp (SignModel.signTheory true)
        (SignModel.signBraiding true) (patchBranching kinkedLattice P) () (-1)
        (EuclideanSpace.single (SignModel.signConfig true (cycleLabels c)) 1)
    B 1 = Complex.I • EuclideanSpace.single (SignModel.signConfig true (cycleLabels (-1))) 1 ∧
      B (-1) = -Complex.I •
        EuclideanSpace.single (SignModel.signConfig true (cycleLabels 1)) 1 := by
  constructor
  · simpa using plaquetteLoop_kinked 1
  · simpa using plaquetteLoop_kinked (-1)

/-- The loop of the square of the surface has eight nodes. It lies in the upper sheet at all of
them but the first, where it passes under the vertical edge, and it never meets the copy. -/
theorem plaquetteLoop_surface :
    loopLength exampleLattice surfaceSquare = 8 ∧
      ∀ (i : Fin (loopLength exampleLattice surfaceSquare)) (s : Bool) (j : Fin 3),
        (plaquetteLoop exampleLattice surfaceSquare).mid (Sum.inl (s, i)) true =
            (if s then 0 else 1) ∧
          (plaquetteLoop exampleLattice surfaceSquare).mid (Sum.inr i) true = 0 ∧
          (plaquetteLoop exampleLattice surfaceSquare).mid (Sum.inl (s, i)) false = 0 ∧
          visitOri exampleLattice surfaceSquare i = decide ((i : ℕ) = 0) ∧
          (plaquetteLoop exampleLattice surfaceSquare).corner (s, i, j) =
            (if s = false ∧ (i : ℕ) = 0 ∧ j ≠ 0 then 1 else 0) := by
  refine ⟨(loopLength_latticeAlong _).trans (by decide +kernel), fun i s j => ?_⟩
  obtain ⟨hi, -, ho, hr⟩ := loopTable_eq (h := isGoodDirection_example) surfaceSquare surfaceTable
    (by decide +kernel) (by decide +kernel) i
  have hcorner : ∀ (k : Fin 8) (s : Bool) (j : Fin 3),
      (if s = false then
        match Patch.dips (surfaceTable[(k : ℕ)]'k.isLt).2.1 (surfaceTable[(k : ℕ)]'k.isLt).2.2 with
        | none => 0
        | some (x, y) => if j = x ∨ j = y then 1 else 0
      else (0 : ℕ)) = (if s = false ∧ (k : ℕ) = 0 ∧ j ≠ 0 then 1 else 0) ∧
      (surfaceTable[(k : ℕ)]'k.isLt).2.1 = decide ((k : ℕ) = 0) := by
    decide +kernel
  refine ⟨by cases s <;> rfl, rfl, by cases s <;> rfl, ho.trans (hcorner ⟨i, hi⟩ s j).2, ?_⟩
  refine Eq.trans ?_ (hcorner ⟨i, hi⟩ s j).1
  simp only [plaquetteLoop, Patch.loopCurves, Patch.cornerCount]
  simp only [exampleLattice, ho, hr]
  rfl

/-- Seen along `(√2, √3, -1)` with the splitting along `(-3, -2, -1)`, the loop of the upright
square passes at four of its nine nodes under an edge: under its own edges at two of them, under
the legs at the other two. -/
theorem plaquetteLoop_upright (h : IsGoodDirection ![-3, -2, -1] 1 1)
    (i : Fin (loopLength (latticeAlong ![-3, -2, -1] 1 1 h) uprightSquare)) :
    let S := latticeAlong ![-3, -2, -1] 1 1 h
    loopLength S uprightSquare = 9 ∧
      S.route (visit S uprightSquare i) =
        if (i : ℕ) = 0 then some (0, false) else if (i : ℕ) = 5 then some (1, false)
        else if (i : ℕ) = 7 ∨ (i : ℕ) = 8 then some (2, true) else none := by
  let L : List LoopLine :=
    [(Sum.inr true, false, some (0, false)), (Sum.inl (0, true), false, none),
      (Sum.inl (0, false), true, none), (Sum.inr false, false, none),
      (Sum.inr false, false, none), (Sum.inl (0, false), false, some (1, false)),
      (Sum.inl (0, true), true, none), (Sum.inl (2, true), false, some (2, true)),
      (Sum.inr true, false, some (2, true))]
  intro S
  refine ⟨(loopLength_latticeAlong _).trans (by decide +kernel), ?_⟩
  obtain ⟨hi, -, -, hr⟩ := loopTable_eq (h := h) uprightSquare L (by decide +kernel)
    (by decide +kernel) i
  have hL : ∀ k : Fin 9, (L[(k : ℕ)]'k.isLt).2.2 =
      if (k : ℕ) = 0 then some (0, false) else if (k : ℕ) = 5 then some (1, false)
      else if (k : ℕ) = 7 ∨ (k : ℕ) = 8 then some (2, true) else none := by decide +kernel
  exact hr.trans (hL ⟨i, hi⟩)

/-- With the view turned round the loop of the square of the surface passes under one of its
own edges at two nodes, there under the edge before, here under the edge after. -/
theorem plaquetteLoop_under_own (h : IsGoodDirection ![-3, 2, -1] (-2) 2)
    (i : Fin (loopLength (latticeAlong ![-3, 2, -1] (-2) 2 h) surfaceSquare)) :
    let S := latticeAlong ![-3, 2, -1] (-2) 2 h
    loopLength S surfaceSquare = 8 ∧
      S.route (visit S surfaceSquare i) =
        if (i : ℕ) = 0 then some (1, false) else if (i : ℕ) = 2 then some (0, false)
        else none := by
  let L : List LoopLine :=
    [(Sum.inl (0, false), false, some (1, false)), (Sum.inl (2, true), true, none),
      (Sum.inl (1, false), false, some (0, false)), (Sum.inr false, false, none),
      (Sum.inl (0, true), false, none), (Sum.inl (2, true), false, none),
      (Sum.inl (1, true), false, none), (Sum.inr true, false, none)]
  intro S
  refine ⟨(loopLength_latticeAlong _).trans (by decide +kernel), ?_⟩
  obtain ⟨hi, -, -, hr⟩ := loopTable_eq (h := h) surfaceSquare L (by decide +kernel)
    (by decide +kernel) i
  have hL : ∀ k : Fin 8, (L[(k : ℕ)]'k.isLt).2.2 =
      if (k : ℕ) = 0 then some (1, false) else if (k : ℕ) = 2 then some (0, false)
      else none := by decide +kernel
  exact hr.trans (hL ⟨i, hi⟩)

/-- Split along `(2, 3, -1)` and seen along `(√2, 3√3, -1)`, the loop of the square of the surface
passes at two corners under its own edges, once with the end before lying in the sweep from the
end ahead. -/
theorem plaquetteLoop_sweep_back (h : IsGoodDirection ![2, 3, -1] 1 3)
    (i : Fin (loopLength (latticeAlong ![2, 3, -1] 1 3 h) surfaceSquare)) :
    let S := latticeAlong ![2, 3, -1] 1 3 h
    loopLength S surfaceSquare = 8 ∧
      S.route (visit S surfaceSquare i) =
        if (i : ℕ) = 1 then some (1, false) else if (i : ℕ) = 3 then some (0, false)
        else none := by
  let L : List LoopLine :=
    [(Sum.inr false, false, none), (Sum.inl (1, false), false, some (1, false)),
      (Sum.inl (2, true), true, none), (Sum.inl (0, true), false, some (0, false)),
      (Sum.inr true, false, none), (Sum.inl (1, true), false, none),
      (Sum.inl (2, true), false, none), (Sum.inl (0, false), false, none)]
  intro S
  refine ⟨(loopLength_latticeAlong _).trans (by decide +kernel), ?_⟩
  obtain ⟨hi, -, -, hr⟩ := loopTable_eq (h := h) surfaceSquare L (by decide +kernel)
    (by decide +kernel) i
  have hL : ∀ k : Fin 8, (L[(k : ℕ)]'k.isLt).2.2 =
      if (k : ℕ) = 1 then some (1, false) else if (k : ℕ) = 3 then some (0, false)
      else none := by decide +kernel
  exact hr.trans (hL ⟨i, hi⟩)

/-- These lattices exist. -/
theorem loopExamples_good :
    IsGoodDirection ![-3, -2, -1] 1 1 ∧ IsGoodDirection ![-3, 2, -1] (-2) 2 ∧
      IsGoodDirection ![2, 3, -1] 1 3 := by
  decide +kernel

/-- Whether an integer vector lies in the cone of two others and the direction away from the
viewer. -/
def intInFarCone (a b : ℤ) (q x y : Fin 3 → ℤ) : Bool :=
  decide (quadSign (viewDet a b q y) * quadSign (viewDet a b x y) = 1) &&
    decide (quadSign (viewDet a b x q) * quadSign (viewDet a b x y) = 1) &&
    decide (quadSign (intDet x y q) * quadSign (viewDet a b x y) = -1)

/-- Membership in that cone, by signs. -/
theorem inFarCone_iff {f : Fin 3 → ℤ} {a b : ℤ} (h : IsGoodDirection f a b) {q x y : Fin 3 → ℤ}
    (hd : ∀ r ∈ coneNumbers a b q x y, QuadDecided r) :
    HalfSpaceLattice.InCone (fun i => q i) (fun i => x i) (fun i => y i) (latticeAlong f a b h).n ↔
      intInFarCone a b q x y = true := by
  simp only [coneNumbers, List.forall_mem_cons] at hd
  obtain ⟨h1, h2, h3, h4, -⟩ := hd
  have e : ∀ u v : Fin 3 → ℤ, det3 (fun i => (u i : ℝ)) (fun i => (v i : ℝ))
      (latticeAlong f a b h).n = -quadValue (viewDet a b u v) := fun u v => by
    simp [latticeAlong, quadValue, viewDet, det3]
    ring
  have e3 : det3 (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) (fun i => (q i : ℝ)) =
      quadValue (intDet x y q) := by
    simp [quadValue, intDet, det3]
  simp only [HalfSpaceLattice.InCone, e, e3, neg_mul, mul_neg, neg_neg, Left.neg_pos_iff,
    quadValue_mul_pos_iff h1 h4, quadValue_mul_pos_iff h2 h4, intInFarCone, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases quadSign_spec h3 with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ <;>
    rcases quadSign_spec h4 with ⟨ht, hw⟩ | ⟨ht, hw⟩ | ⟨ht, hw⟩ <;> simp [hs, ht] <;> nlinarith

/-- The legs, orders and routes at the ten visits of the three kinds of plaquette. -/
def crossingTables : Fin 3 → List LoopLine :=
  ![[(Sum.inl (1, false), false, none), (Sum.inl (0, false), true, none),
      (Sum.inl (0, true), false, none), (Sum.inl (2, false), false, none),
      (Sum.inr false, false, none), (Sum.inl (1, true), false, none),
      (Sum.inl (0, true), true, some (2, false)), (Sum.inl (0, false), false, none),
      (Sum.inl (2, true), false, none), (Sum.inr true, false, none)],
    [(Sum.inr false, false, none), (Sum.inl (0, false), false, none),
      (Sum.inl (1, false), true, none), (Sum.inl (1, true), false, none),
      (Sum.inr true, false, none), (Sum.inr true, false, none),
      (Sum.inl (0, true), false, none), (Sum.inl (1, true), true, some (2, false)),
      (Sum.inl (1, false), false, none), (Sum.inr false, false, none)],
    [(Sum.inl (2, false), true, none), (Sum.inr true, false, none),
      (Sum.inr true, false, none), (Sum.inl (0, true), false, none),
      (Sum.inl (2, false), false, none), (Sum.inl (2, true), true, some (2, false)),
      (Sum.inr false, false, none), (Sum.inr false, false, none),
      (Sum.inl (0, false), false, none), (Sum.inl (2, true), false, none)]]

/-- Split along `(-1, -2, 3)`, nearly in the plane of projection, and seen along
`(-√2, -√3, -1)`, near the body diagonal, the three kinds of plaquette above the boundary look as
in the source: ten edges, and the loop crosses two of the legs, one under and one over. -/
theorem plaquetteLoop_crossings (h : IsGoodDirection ![-1, -2, 3] (-1) (-1)) (k : Fin 3) :
    let S := latticeAlong ![-1, -2, 3] (-1) (-1) h
    let P : Plaquette := ((0, 0, 1), k)
    loopLength S P = 10 ∧ ∃ u o : ℕ, u < 10 ∧ o < 10 ∧ u ≠ o ∧
      ∀ i : Fin (loopLength S P),
        let v := visit S P i
        S.route v = (if (i : ℕ) = u then some (2, false) else none) ∧
          ((HalfSpaceLattice.InCone (S.endVec (S.leg v)) (S.endVec v.back) v.inward S.n ∨
              HalfSpaceLattice.InCone (S.endVec (S.leg v)) v.inward (S.endVec v.forth) S.n) ↔
            (i : ℕ) = o) := by
  intro S P
  have hlen : (intVisits ![-1, -2, 3] P).length = 10 ∧ (crossingTables k).length = 10 := by
    subst P; clear S h; revert k; decide +kernel
  refine ⟨(loopLength_latticeAlong _).trans hlen.1, ![6, 7, 5] k, ![1, 2, 0] k, ?_⟩
  refine ⟨by fin_cases k <;> simp, by fin_cases k <;> simp, by fin_cases k <;> simp, fun i => ?_⟩
  have hi : (i : ℕ) < 10 := i.isLt.trans_eq ((loopLength_latticeAlong _).trans hlen.1)
  obtain ⟨hL, hleg, -, hr⟩ := loopTable_eq (h := h) P (crossingTables k) (hlen.1.trans hlen.2.symm)
    (by clear hi i; subst P; clear S hlen h; revert k; decide +kernel) i
  have key : ∀ (k : Fin 3) (j : Fin 10)
      (hv : (j : ℕ) < (intVisits ![-1, -2, 3] (((0, 0, 1), k) : Plaquette)).length)
      (hl : (j : ℕ) < (crossingTables k).length),
      let v : IntVisit := (intVisits ![-1, -2, 3] (((0, 0, 1), k) : Plaquette))[(j : ℕ)]'hv
      let l := intEndVec ![-1, -2, 3] ((crossingTables k)[(j : ℕ)]'hl).1
      let a := intEndVec ![-1, -2, 3] v.2.1
      let b := intEndVec ![-1, -2, 3] v.2.2.1
      ((crossingTables k)[(j : ℕ)]'hl).2.2 =
          (if (j : ℕ) = (![6, 7, 5] : Fin 3 → ℕ) k then some (2, false) else none) ∧
        (∀ r ∈ coneNumbers (-1) (-1) l a v.2.2.2 ++ coneNumbers (-1) (-1) l v.2.2.2 b,
          QuadDecided r) ∧
        (intInFarCone (-1) (-1) l a v.2.2.2 || intInFarCone (-1) (-1) l v.2.2.2 b) =
          decide ((j : ℕ) = (![1, 2, 0] : Fin 3 → ℕ) k) := by
    decide +kernel
  have hiv : (i : ℕ) < (intVisits ![-1, -2, 3] P).length := hi.trans_eq hlen.1.symm
  obtain ⟨h1, h2, h3⟩ := key k ⟨i, hi⟩ hiv hL
  rw [List.forall_mem_append] at h2
  refine ⟨hr.trans h1, ?_⟩
  rw [hleg, visit_latticeAlong P i hiv]
  simp only [S, IntVisit.toVisit, endVec_latticeAlong]
  rw [inFarCone_iff h h2.1, inFarCone_iff h h2.2, ← Bool.or_eq_true, h3, decide_eq_true_iff]

/-- This lattice exists. -/
theorem crossingExample_good : IsGoodDirection ![-1, -2, 3] (-1) (-1) := by decide +kernel

/-- Three directions that follow one another counterclockwise do so from any of them. -/
theorem counterclockwise_rotate (S : HalfSpaceLattice) (x y z : Fin 3 → ℝ) :
    S.IsCounterclockwise x y z ↔ S.IsCounterclockwise y z x := by
  unfold HalfSpaceLattice.IsCounterclockwise
  tauto

/-- The diagonal lies in the cone of the three axes, its mirror image does not. -/
theorem inCone_axes :
    HalfSpaceLattice.InCone ![1, 1, 1] ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ∧
      ¬HalfSpaceLattice.InCone ![1, 1, -1] ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
  simp [HalfSpaceLattice.InCone, det3]

/-- The loop enters the segment at a corner where the first edge attaches and leaves it where the
second does. -/
theorem cornerVisits_first_last (S : HalfSpaceLattice) (p : Point) (u w : Fin 3 × Bool) :
    ((S.cornerVisits p u w).head?.map fun v => ((v.node.2 : ℕ), v.back)) =
        some ((S.nodeOf p u : ℕ), Sum.inl u) ∧
      ((S.cornerVisits p u w).getLast?.map fun v => ((v.node.2 : ℕ), v.forth)) =
        some ((S.nodeOf p w : ℕ), Sum.inl w) := by
  have hi := (S.nodeOf p u).isLt
  have hj := (S.nodeOf p w).isLt
  unfold HalfSpaceLattice.cornerVisits
  simp only [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_map,
    List.length_map, List.length_range, Option.map_map]
  rw [List.getElem?_range (by omega), List.getElem?_range (by omega)]
  rcases le_or_gt (S.nodeOf p u : ℕ) (S.nodeOf p w : ℕ) with h | h
  · simp [Visit.node, Visit.back, Visit.forth, h]
    omega
  · simp [Visit.node, Visit.back, Visit.forth, Nat.not_le.2 h]
    omega

/-- The loop of a square runs along the edge from its least corner on the axis after the
normal. -/
theorem visits_first_edge (S : HalfSpaceLattice) (P : Plaquette) :
    ∃ v ∈ S.visits P, v.forth = Sum.inl (P.2 + 1, true) := by
  have h := (cornerVisits_first_last S P.1 (P.2 + 2, true) (P.2 + 1, true)).2
  cases hl : (S.cornerVisits P.1 (P.2 + 2, true) (P.2 + 1, true)).getLast? with
  | none => simp [hl] at h
  | some v =>
    refine ⟨v, ?_, ?_⟩
    · simp only [HalfSpaceLattice.visits, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (List.mem_of_getLast? hl)))
    · simp [hl] at h
      exact h.2

/-- Where the end ahead lies behind the sweep from the end before towards the viewer, the loop
passes under one of these two, turning counterclockwise under the later one when the sweep does. -/
theorem route_sweep (S : HalfSpaceLattice) (h : 0 < S.n 1) (x : Node) :
    S.route (x, Sum.inl (0, true), Sum.inl (2, true),
        fun l => (if l = 2 then 1 else if l = 0 then -1 else 0) + S.n l) = some (0, false) ∨
      S.route (x, Sum.inl (0, true), Sum.inl (2, true),
        fun l => (if l = 2 then 1 else if l = 0 then -1 else 0) + S.n l) = some (1, true) := by
  set v : Visit := (x, Sum.inl (0, true), Sum.inl (2, true),
    fun l => (if l = 2 then 1 else if l = 0 then -1 else 0) + S.n l) with hv
  have hc : 0 < det3 (S.endVec v.back) v.inward (-S.n) := by
    simp [hv, Visit.back, Visit.inward, HalfSpaceLattice.endVec, det3, axisVec]
    nlinarith
  have hb : HalfSpaceLattice.InCone (S.endVec v.forth) (S.endVec v.back) v.inward (-S.n) := by
    simp [hv, Visit.back, Visit.forth, Visit.inward, HalfSpaceLattice.InCone,
      HalfSpaceLattice.endVec, det3, axisVec]
    constructor <;> nlinarith
  by_cases hl : HalfSpaceLattice.InCone (S.endVec (S.leg v)) (S.endVec v.back) v.inward (-S.n)
  · exact Or.inl (by simp [HalfSpaceLattice.route, hb, hl, hc])
  · exact Or.inr (by simp [HalfSpaceLattice.route, hb, hl, hc])

end Loops

section PlaquetteTerms

open SignModel

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding)

/-- At a node of the example three ends follow each other counterclockwise in one of the two
orders. -/
theorem exampleLattice_ccw_total (x : Node) {r a b : End} (hr : r ∈ exampleLattice.ends x)
    (ha : a ∈ exampleLattice.ends x) (hb : b ∈ exampleLattice.ends x) (hra : r ≠ a) (hab : a ≠ b)
    (hrb : r ≠ b) :
    exampleLattice.IsCounterclockwise (exampleLattice.endVec r) (exampleLattice.endVec a)
        (exampleLattice.endVec b) ∨
      exampleLattice.IsCounterclockwise (exampleLattice.endVec r) (exampleLattice.endVec b)
        (exampleLattice.endVec a) := by
  have key : ∀ (o : Bool) (q : Fin (nodeTotal o)), ∀ r ∈ intEnds ![1, 2, 3] o q,
      ∀ a ∈ intEnds ![1, 2, 3] o q, ∀ b ∈ intEnds ![1, 2, 3] o q, r ≠ a → a ≠ b → r ≠ b →
      ((∀ v ∈ orderNumbers 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
          (intEndVec ![1, 2, 3] b), QuadDecided v) ∧
        ∀ v ∈ orderNumbers 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] b)
          (intEndVec ![1, 2, 3] a), QuadDecided v) ∧
      (intCounterclockwise 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
          (intEndVec ![1, 2, 3] b) = true ∨
        intCounterclockwise 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] b)
          (intEndVec ![1, 2, 3] a) = true) := by
    decide +kernel
  rw [ends_exampleLattice] at hr ha hb
  obtain ⟨⟨d, d'⟩, h⟩ := key (decide (x.1.2.2 = 0)) ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
    r hr a ha b hb hra hab hrb
  simp only [exampleLattice, endVec_latticeAlong, isCounterclockwise_iff d,
    isCounterclockwise_iff d']
  exact h

/-- In the example the patch of every plaquette is the lattice near its boundary, for every
fusion theory: what is admissible at a node on the boundary is admissible at the vertex of the
patch, for the directions and the cyclic orders of the patch. So no label is read as its dual. -/
theorem patchConfig_admissible (P : Plaquette)
    (c : ∀ x : plaquetteSites exampleLattice P, Fin (localDim T x))
    (i : Fin (loopLength exampleLattice P))
    (h : IsAdmissibleAt exampleLattice T c (visit exampleLattice P i).node) :
    T.IsAdmissibleAt (Patch.prism (visitOri exampleLattice P))
      (patchBranching exampleLattice P).1 (patchConfig exampleLattice T P c) (false, i) := by
  classical
  obtain ⟨hends, hlb, hlf⟩ := ends_visit P i
  have hbf := (visit_mem_ends (S := exampleLattice) P i).2.2
  obtain ⟨v, hv⟩ : ∃ v, v = visit exampleLattice P i := ⟨_, rfl⟩
  simp only [← hv] at h hends hlb hlf hbf
  set ori := visitOri exampleLattice P with hori
  set ie := (finRotate (loopLength exampleLattice P)).symm i with hie
  -- the edge into the visit is the edge out of the one before, in the opposite sense
  have hjoin := joins_visit (S := exampleLattice) P ie
  rw [hie, Equiv.apply_symm_apply, ← hv] at hjoin
  have hsense : ∀ e : End, exampleLattice.leaves e = End.sense e := by
    intro e
    rw [leaves_exampleLattice]
    revert e
    decide +kernel
  let e : Fin 3 → End := ![v.back, v.forth, exampleLattice.leg v]
  have he : ∀ j, e j ∈ exampleLattice.ends v.node := fun j => by
    rw [hends]; fin_cases j <;> simp [-finRotate_apply, -finRotate_symm_apply, e]
  have hne : ∀ j j', j ≠ j' → e j ≠ e j' := fun j j' hj => by
    fin_cases j <;> fin_cases j' <;>
      first
      | exact absurd rfl hj
      | exact hbf
      | exact hbf.symm
      | exact hlb
      | exact hlb.symm
      | exact hlf
      | exact hlf.symm
  -- what leaves the node leaves the vertex of the patch
  have hback : exampleLattice.leaves v.back = !visitFwd exampleLattice P ie := by
    rw [visitFwd, hsense, hsense, hjoin.2, Bool.not_not]
  have hout : visitOut exampleLattice P i = exampleLattice.leaves (exampleLattice.leg v) := by
    rw [visitOut, ← hv, ← hie]
    split_ifs with heq
    · rfl
    · obtain ⟨-, ⟨d, hd, hd'⟩, ⟨d₁, hd₁, hd₁'⟩⟩ := exampleLattice_trivalent v.node
      have hf : exampleLattice.leaves v.forth = visitFwd exampleLattice P i := by
        rw [visitFwd, ← hv]
      have hb : exampleLattice.leaves v.back = visitFwd exampleLattice P i := by
        rw [hback]
        revert heq
        cases visitFwd exampleLattice P ie <;> cases visitFwd exampleLattice P i <;> decide
      by_contra hl
      have hall : ∀ d ∈ exampleLattice.ends v.node,
          exampleLattice.leaves d = visitFwd exampleLattice P i := fun d hd => by
        rw [hends, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact hb
        · exact hf
        · revert hl
          cases visitFwd exampleLattice P i <;>
            cases exampleLattice.leaves (exampleLattice.leg v) <;> decide
      rw [hall d hd] at hd'
      rw [hall d₁ hd₁, hd'] at hd₁'
      exact Bool.noConfusion hd₁'
  have htail : ∀ j, ((patchBranching exampleLattice P).1
      ((Patch.prism ori).edge (false, i, j)) = (false, i, j) ↔
        exampleLattice.leaves (e j) = true) := fun j => by
    fin_cases j
    · simp only [patchBranching, Patch.prismBranching, Patch.prism, Patch.edgeOf, e, ← hie]
      simp [-finRotate_apply, -finRotate_symm_apply, Patch.tail, hie, hback]
    · simp [-finRotate_apply, -finRotate_symm_apply, patchBranching, Patch.prismBranching,
        Patch.prism, Patch.edgeOf, Patch.tail, e,
        visitFwd, ← hv]
    · simp [-finRotate_apply, -finRotate_symm_apply, patchBranching, Patch.prismBranching,
        Patch.prism, Patch.edgeOf, Patch.tail, e, hout]
  have hlabel : ∀ j, patchLabel exampleLattice T P c ((Patch.prism ori).edge (false, i, j)) =
      flowLabel exampleLattice T c (endEdge v.node (e j)) := fun j => by
    fin_cases j
    · simp only [Patch.prism, Patch.edgeOf, patchLabel, e, ← hie]
      simp [-finRotate_apply, -finRotate_symm_apply]
      exact congrArg _ hjoin.1
    · simp [-finRotate_apply, -finRotate_symm_apply, Patch.prism, Patch.edgeOf, patchLabel, e, ← hv]
    · simp [-finRotate_apply, -finRotate_symm_apply, Patch.prism, Patch.edgeOf, patchLabel, e, ← hv]
  have hdl : ∀ j, T.dartLabel (Patch.prism ori) (patchConfig exampleLattice T P c) (false, i, j) =
      if exampleLattice.leaves (e j) then flowLabel exampleLattice T c (endEdge v.node (e j))
        else T.dual (flowLabel exampleLattice T c (endEdge v.node (e j))) := fun j => by
    simp only [FusionTheory.dartLabel, patchConfig]
    rw [hlabel]
    exact if_congr ((eq_comm).trans (htail j)) rfl rfl
  have hccw : ∀ j, exampleLattice.IsCounterclockwise (exampleLattice.endVec (e j))
      (exampleLattice.endVec (e (Patch.succSlot (ori i) j)))
      (exampleLattice.endVec (e (Patch.succSlot (ori i) (Patch.succSlot (ori i) j)))) := by
    have h₀ : ori i = true ↔ exampleLattice.IsCounterclockwise (exampleLattice.endVec v.back)
        (exampleLattice.endVec v.forth) (exampleLattice.endVec (exampleLattice.leg v)) := by
      simp [-finRotate_apply, -finRotate_symm_apply, hori, visitOri, ← hv]
    intro j
    cases hi : ori i
    · have h₁ := (exampleLattice_ccw_total v.node (he 0) (he 1) (he 2) (hne _ _ (by decide))
        (hne _ _ (by decide)) (hne _ _ (by decide))).resolve_left
          (fun h' => by rw [h₀.2 h'] at hi; exact Bool.noConfusion hi)
      have h₂ := (counterclockwise_rotate exampleLattice _ _ _).1 h₁
      have h₃ := (counterclockwise_rotate exampleLattice _ _ _).1 h₂
      fin_cases j <;> assumption
    · have h₁ := h₀.1 hi
      have h₂ := (counterclockwise_rotate exampleLattice _ _ _).1 h₁
      have h₃ := (counterclockwise_rotate exampleLattice _ _ _).1 h₂
      fin_cases j <;> assumption
  obtain ⟨s, hs, hs'⟩ := h
  intro r hr hroot
  obtain ⟨j, rfl⟩ : ∃ j, r = (false, i, j) := ⟨r.2.2, by
    obtain ⟨b, k, j⟩ := r; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr; rfl⟩
  have hR : (Patch.prism ori).IsRoot (patchBranching exampleLattice P).1 (false, i, j) := by
    refine hroot.resolve_right fun hno => ?_
    obtain ⟨r', ⟨hr', hr''⟩, -⟩ := CombinatorialMapB.IsBranching.existsUnique_isRoot
      (patchBranching exampleLattice P).2 (plaquetteLoop exampleLattice P).trivalent (false, i)
    exact hno r' hr' hr''
  have hrot : ∀ j, (Patch.prism ori).rot (false, i, j) =
      (false, i, Patch.succSlot (ori i) j) := fun _ => rfl
  refine ⟨s, ?_, ?_⟩
  · have hq := hs' _ _ _ (he j) (he _) (he _) (hccw j)
    have h₁ := hR.1
    have h₂ := hR.2
    rw [ne_eq, hrot, htail, htail] at h₁
    rw [ne_eq, hrot, hrot, htail, htail] at h₂
    rw [Bool.not_eq_true] at h₁ h₂
    rw [FusionTheory.stateLabels, hrot, hrot, hdl, hdl, hdl]
    cases hx : exampleLattice.leaves (e j)
    · have hy := Bool.eq_true_of_not_eq_false fun hy => Bool.noConfusion (hx.symm.trans (h₁.2 hy))
      have hz := Bool.eq_true_of_not_eq_false fun hz => Bool.noConfusion (hx.symm.trans (h₂.2 hz))
      rw [if_neg fun hh => Bool.noConfusion (hx.symm.trans ((htail j).1 hh.2))]
      rw [hq (hy.trans hz.symm) (by rw [hx, hy]; decide), hx, hy, hz]
      simp [-finRotate_apply, -finRotate_symm_apply, FusionTheory.dual_dual]
    · have hy := h₁.1 hx
      have hz := h₂.1 hx
      rw [if_pos ⟨hR, (htail j).2 hx⟩]
      rw [hq (hy.trans hz.symm) (by rw [hx, hy]; decide), hx, hy, hz]
      simp [-finRotate_apply, -finRotate_symm_apply, FusionTheory.dual_dual]
  · have hnode : (Patch.prism ori).vert (false, i, j) = (false, i) := rfl
    rw [hnode]
    simp only [patchConfig, ← hv, hs]
    by_cases hc : 1 < Fintype.card (T.V s.1 s.2.1 s.2.2.1)
    · erw [dif_pos hc]
      rfl
    · have := Fintype.card_pos_iff.2 ⟨s.2.2.2⟩
      erw [dif_neg hc]
      change Fintype.card (T.V s.1 s.2.1 s.2.2.1) = 1
      omega

/-- An entry of a plaquette term vanishes unless both configurations are admissible at every
node on the boundary of the plaquette. -/
theorem plaquetteTerm_kills (P : Plaquette)
    (c c' : ∀ x : plaquetteSites S P, Fin (localDim T x)) (i : Fin (loopLength S P))
    (h : ¬IsAdmissibleAt S T c (visit S P i).node ∨ ¬IsAdmissibleAt S T c' (visit S P i).node) :
    plaquetteTerm S T B P (EuclideanSpace.single c 1) c' = 0 := by
  classical
  rw [plaquetteTerm, FusionTheory.WalkerWangTest.toEuclideanCLM_single]
  simp only [Matrix.of_apply]
  exact if_neg fun h' => h.elim (fun h₁ => h₁ (h' i).2) fun h₁ => h₁ (h' i).1

/-- For every fusion theory, braiding, lattice and plaquette the plaquette term is an orthogonal
projection: it is Hermitian and squares to itself. -/
theorem plaquetteTerm_isStarProjection (P : Plaquette) :
    IsStarProjection (plaquetteTerm S T B P) :=
  isStarProjection_plaquetteTerm _ _ _ P

/-- So are the terms of the semion and of the Fibonacci model, in every lattice. -/
theorem plaquetteTerm_semion_fibonacci (S : HalfSpaceLattice) (B : FusionTheory.fibonacci.Braiding)
    (P : Plaquette) :
    IsStarProjection (plaquetteTerm S (SignModel.signTheory true) (SignModel.signBraiding true) P) ∧
      IsStarProjection (plaquetteTerm S FusionTheory.fibonacci B P) :=
  ⟨isStarProjection_plaquetteTerm _ _ _ P, isStarProjection_plaquetteTerm _ _ _ P⟩

/-- The string of the trivial charge does nothing: where that is all there is, the term is one. -/
theorem plaquetteTerm_emptyString (B : FusionTheory.trivial.Braiding)
    (hB : ∀ a b c i j, B.R a b c i j = 1) (P : Plaquette) :
    plaquetteTerm S FusionTheory.trivial B P = 1 :=
  plaquetteTerm_trivial S B hB P

/-- Adjacent plaquettes commute: for semions the terms of the square of the boundary plane and of
either square standing on it at the origin agree in either order on the configuration without
strings, in every volume. They would not if each loop ran over all the edges. -/
theorem plaquetteTerm_adjacent_commute (Λ : Finset Site) {Q : Plaquette}
    (hQ : Q = ((0, 0, 0), 1) ∨ Q = uprightSquare)
    (hP' : plaquetteSites exampleLattice surfaceSquare ⊆ Λ)
    (hQ' : plaquetteSites exampleLattice Q ⊆ Λ)
    (a : ∀ y : Λ, Fin (localDim (signTheory true) y)) :
    let A := opMatrix (includeOp hP'
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) surfaceSquare))
    let C := opMatrix (includeOp hQ'
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) Q))
    (A * C) a (semionConfig 1 Λ) = (C * A) a (semionConfig 1 Λ) :=
  semion_adjacent_commute Λ hQ hP' hQ' a

/-- For every theory, lattice, node and plaquette the vertex term commutes with the plaquette
term, in every volume that holds both. -/
theorem vertexTerm_commute_plaquetteTerm (x : Node) (P : Plaquette) (Λ : Finset Site)
    (hx : nodeSites S x ⊆ Λ) (hP : plaquetteSites S P ⊆ Λ) :
    Commute (includeOp hx (vertexTerm S T x)) (includeOp hP (plaquetteTerm S T B P)) :=
  commute_vertexTerm_plaquetteTerm hx hP

/-- With the trivial cocycle and braiding on `ℤ/2` the term of every plaquette of the example
takes a closed labelling to the mean of itself and of its flip along the boundary of the
plaquette, as in the toric code. -/
theorem plaquetteTerm_toric (P : Plaquette) (lab : Edge → ℤˣ)
    (hlab : ∀ i, IsClosedAt lab (visit exampleLattice P i).node)
    (a : ∀ x : plaquetteSites exampleLattice P, Fin (localDim (signTheory false) x)) :
    opMatrix (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) a
        (toricConfig lab _) =
      2⁻¹ * ∑ s : ℤˣ, if a = toricConfig (lab * loopFlip P s) _ then 1 else 0 :=
  plaquetteTerm_toric_apply P lab hlab a

/-- On closed labellings the term of every plaquette of the toric code is idempotent. -/
theorem plaquetteTerm_toric_idempotent (P : Plaquette) (lab : Edge → ℤˣ)
    (hlab : ∀ i, IsClosedAt lab (visit exampleLattice P i).node)
    (a : ∀ x : plaquetteSites exampleLattice P, Fin (localDim (signTheory false) x)) :
    let B := opMatrix (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)
    (B * B) a (toricConfig lab _) = B a (toricConfig lab _) := by
  intro B
  have hclosed : ∀ s i, IsClosedAt (lab * loopFlip P s) (visit exampleLattice P i).node :=
    fun s i => (hlab i).mul (prod_loopFlip P _ _)
  have hone : loopFlip P 1 = 1 := funext fun e => by simp [loopFlip]
  have htwo : loopFlip P (-1) * loopFlip P (-1) = 1 := funext fun e => by
    rw [Pi.mul_apply, ← sq, Int.units_sq]; rfl
  simp only [B, Matrix.mul_apply, plaquetteTerm_toric_apply P lab hlab, mul_ite,
    Finset.mul_sum, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true,
    plaquetteTerm_toric_apply P _ (hclosed _)]
  simp only [UnitsInt.univ, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), hone, mul_one,
    one_mul, mul_assoc lab, htwo]
  split_ifs <;> ring

/-- The entries for semions on the square of the boundary plane: vacuum to vacuum, vacuum to the
loop, and a string that comes in and leaves by two vertical edges carried from the first half of
the square to the second. -/
theorem plaquetteTerm_semion :
    let E := fun (cyc cyc' leg : Fin 8 → ℤˣ) =>
      plaquetteTerm exampleLattice (signTheory true) (signBraiding true) surfaceSquare
        (EuclideanSpace.single
          (semionConfig (aroundSquare cyc leg) (plaquetteSites exampleLattice surfaceSquare)) 1)
        (semionConfig (aroundSquare cyc' leg) (plaquetteSites exampleLattice surfaceSquare))
    E (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 / 2 ∧
      E (fun _ => 1) (fun _ => -1) (fun _ => 1) = 1 / 2 ∧
      E firstHalf (fun i => -firstHalf i) throughLegs = Complex.I / 2 ∧
      E (fun i => -firstHalf i) firstHalf throughLegs = -Complex.I / 2 := by
  intro E
  obtain ⟨h₁, h₂, h₃, h₄⟩ := surface_plaquetteOp
  beta_reduce at h₁ h₂ h₃ h₄
  have hE : ∀ cyc cyc' leg, IsClosedAround cyc leg → IsClosedAround cyc' leg → E cyc cyc' leg =
      (starRingEnd ℂ)
        (surfaceCurves.plaquetteOp (signTheory true) (signBraiding true) surfaceBranching ()
          (EuclideanSpace.single (signConfig true (surfaceLabels cyc leg)) 1)
          (signConfig true (surfaceLabels cyc' leg))) :=
    plaquetteTerm_semion_entry
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hE _ _ _ (by decide +kernel) (by decide +kernel), h₁]
    simp [map_ofNat]
  · rw [hE _ _ _ (by decide +kernel) (by decide +kernel), h₂]
    simp [map_ofNat]
  · rw [hE _ _ _ (by decide +kernel) (by decide +kernel), h₃]
    simp [Complex.conj_I, map_ofNat]
  · rw [hE _ _ _ (by decide +kernel) (by decide +kernel), h₄]
    simp [Complex.conj_I, map_ofNat]

/-- A plaquette term stays an orthogonal projection in every volume that holds it. -/
theorem plaquetteTerm_projection (P : Plaquette) (Λ : Finset Site) (hP : plaquetteSites S P ⊆ Λ) :
    IsStarProjection (includeOp hP (plaquetteTerm S T B P)) :=
  isStarProjection_includeOp_plaquetteTerm hP

/-- The plaquette terms of the toric code commute, adjacent ones included. -/
theorem plaquetteTerm_toric_commute (P Q : Plaquette) (Λ : Finset Site)
    (hP : plaquetteSites exampleLattice P ⊆ Λ) (hQ : plaquetteSites exampleLattice Q ⊆ Λ) :
    Commute (includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P))
      (includeOp hQ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) Q)) :=
  commute_plaquetteTerm_toric hP hQ

/-- A flux is killed: the term annihilates an admissible configuration less the same one with the
loop flipped, and these two configurations differ. -/
theorem plaquetteTerm_toric_flux (P : Plaquette) (Λ : Finset Site)
    (hP : plaquetteSites exampleLattice P ⊆ Λ)
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) (hc : IsAdmissibleOn P c) :
    includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)
        (EuclideanSpace.single c 1 - EuclideanSpace.single (flipConfig P (-1) c) 1) = 0 ∧
      flipConfig P (-1) c ≠ c :=
  plaquetteTerm_toric_kills_flux hP hc

open scoped Classical in
/-- With the vacuum label the string of every plaquette keeps what is admissible along it and
kills the rest, for every lattice, theory and braiding. -/
theorem plaquetteLoop_vacuum (P : Plaquette) :
    loopTerm S T B P T.one = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun c =>
      if ∀ i, IsAdmissibleAt S T c (visit S P i).node then (1 : ℂ) else 0) :=
  loopTerm_one P

/-- For a nondegenerate braiding a plaquette term keeps the trivial flux and kills every other:
where every string round the plaquette acts as a loop linked with a strand `x`. -/
theorem plaquetteTerm_flux (hB : B.IsNondegenerate) (x : M) (P : Plaquette)
    (ψ : EuclideanSpace ℂ (∀ y : plaquetteSites S P, Fin (localDim T y)))
    (h : HasFlux S T B P x ψ) : plaquetteTerm S T B P ψ = if x = T.one then ψ else 0 :=
  plaquetteTerm_apply_of_hasFlux hB h

/-- There is a semion flux through the square of the boundary plane. -/
theorem plaquetteTerm_semion_flux :
    ∃ ψ, HasFlux exampleLattice (signTheory true) (signBraiding true) surfaceSquare (-1) ψ ∧
      ψ ≠ 0 :=
  exists_hasFlux_semion

end PlaquetteTerms

end HigherFusion.WalkerWang.HalfSpaceTest
