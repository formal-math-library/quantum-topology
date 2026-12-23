import Canon.KLR.Grading
import Canon.KLR.GraphCartanDatum
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The matrix `Q` of a quiver

For a quiver with vertex set `I` the polynomials `Q i j` of the Khovanov–Lauda–Rouquier algebra
are taken to be `Q i i = 0` and `Q i j = (-1) ^ d_ij * (u - v) ^ (d_ij + d_ji)` for `i ≠ j`,
where `d_ij` is the number of arrows from `i` to `j`; the Cartan datum of the quiver has
`i · i = 2` and `i · j = -(d_ij + d_ji)`. For an orientation of a graph this is `Q i j = 1` when
`i` and `j` are not joined and `Q i j = ±(u - v)` when they are joined, the sign depending on
the direction of the edge. This is the choice that comes from the geometry of quivers; the
matrix `KLRAlgebra.graphDatum` of the graph without orientation has `u + v` instead.

## Main definitions

* `KLRAlgebra.orientedDatum Γ`: the matrix `Q` of a quiver `Γ`.
-/

universe u v w

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

/-- The matrix `Q` of a quiver `Γ` with vertex set `I`: `Q i i = 0` and, for `i ≠ j`,
`Q i j = (-1) ^ d_ij * (u - v) ^ (d_ij + d_ji)`, where `d_ij` is the number of arrows from `i` to
`j`, `u = X 0` and `v = X 1`. Each arrow from `i` to `j` contributes a factor `v - u` to `Q i j`
and a factor `u - v` to `Q j i`, so that `Q j i (u, v) = Q i j (v, u)`, and `Q i j` is
homogeneous of degree `d_ij + d_ji` in `u` and `v`. For the Kronecker quiver, with two arrows
from `0` to `1`, `Q 0 1 = Q 1 0 = (u - v) ^ 2`. A directed graph `D` is read as the quiver
`⟨fun i j => PLift (D.Adj i j)⟩`, with at most one arrow in each direction: then `Q i j = 1` if
`i` and `j` are not joined, `Q i j = v - u` if the only arrow goes from `i` to `j`,
`Q i j = u - v` if the only arrow goes from `j` to `i`, and `Q i j = -(u - v) ^ 2` if there are
arrows in both directions.

See more: Varagnolo–Vasserot, Canonical bases and KLR-algebras (2011); Webster, Canonical bases and higher representation theory (2015)
Convention: an arrow from `i` to `j` gives `Q i j = v - u`; the Cartan datum is symmetric, `i · i = 2`, `i · j = -(d_ij + d_ji)`; outside the sources' quivers, which have finitely many arrows and no loops: loops are ignored, and infinitely many arrows from `i` to `j` count as `d_ij = 0`. -/
noncomputable def orientedDatum (Γ : Quiver.{w} I) : I → I → MvPolynomial (Fin 2) k :=
  open Classical in
  fun i j => if i = j then 0 else
    (-1) ^ Nat.card (Γ.Hom i j) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^
      (Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i))

/-- The entry `Q i j`, `i ≠ j`, of the matrix of a quiver is a homogeneous polynomial of degree
`d_ij + d_ji`, the number of arrows between `i` and `j`. -/
theorem orientedDatum_isHomogeneous (Γ : Quiver.{w} I) {i j : I} (hij : i ≠ j) :
    (orientedDatum (k := k) Γ i j).IsHomogeneous
      (Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i)) := by
  unfold orientedDatum
  rw [if_neg hij]
  have h1 : ((-1 : MvPolynomial (Fin 2) k) ^ Nat.card (Γ.Hom i j)).IsHomogeneous 0 := by
    have h : (-1 : MvPolynomial (Fin 2) k) ^ Nat.card (Γ.Hom i j) =
        MvPolynomial.C ((-1) ^ Nat.card (Γ.Hom i j)) := by
      rw [map_pow, map_neg, map_one]
    rw [h]
    exact MvPolynomial.isHomogeneous_C _ _
  have h2 : ((MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X k 0).sub (MvPolynomial.isHomogeneous_X k 1)
  have h3 := h1.mul (h2.pow (Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i)))
  rwa [zero_add, one_mul] at h3

/-- For `i ≠ j` the coefficient of `u ^ (d_ij + d_ji)` in the entry `Q i j` of the matrix of a
quiver is `(-1) ^ d_ij`. -/
theorem coeff_single_orientedDatum (Γ : Quiver.{w} I) {i j : I} (hij : i ≠ j) :
    (orientedDatum (k := k) Γ i j).coeff
        (Finsupp.single 0 (Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i))) =
      (-1) ^ Nat.card (Γ.Hom i j) := by
  have h : ∀ n : ℕ, ((MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ n).coeff
      (Finsupp.single 0 n) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_mul_X']
      simp [ih, ← Finsupp.single_tsub]
  rw [orientedDatum, if_neg hij, ← map_one MvPolynomial.C, ← map_neg, ← map_pow,
    MvPolynomial.coeff_C_mul, h, mul_one]

/-- The matrix of a quiver is homogeneous for every form `c` with `c i i = 2` and
`c i j = -(d_ij + d_ji)` for `i ≠ j`, that is, for the form of the Cartan datum of the quiver. -/
theorem isHomogeneous_orientedDatum (Γ : Quiver.{w} I) (c : I → I → ℤ)
    (hc : ∀ i, c i i = 2) (hc' : ∀ i j, i ≠ j →
      c i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ)) :
    IsHomogeneous c (orientedDatum (k := k) Γ) := by
  intro i j hij m hm
  have h := orientedDatum_isHomogeneous (k := k) Γ hij (MvPolynomial.mem_support_iff.1 hm)
  have hw : Finsupp.weight (1 : Fin 2 → ℕ) m = m 0 + m 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro l
      exact zero_smul _ _
  rw [hw] at h
  have h' : (m 0 : ℤ) + (m 1 : ℤ) =
      ((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ) := by exact_mod_cast h
  rw [hc i, hc j, hc' i j hij, hc' j i (Ne.symm hij), Nat.add_comm (Nat.card (Γ.Hom j i)), ← h']
  ring

/-- The number of proofs of a proposition is `1` if it holds and `0` otherwise. -/
theorem card_plift_prop (p : Prop) [Decidable p] : Nat.card (PLift p) = if p then 1 else 0 := by
  by_cases h : p
  · have : Unique (PLift p) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
    rw [if_pos h, Nat.card_unique]
  · have : IsEmpty (PLift p) := ⟨fun x => h x.down⟩
    rw [if_neg h, Nat.card_of_isEmpty]

/-- For an orientation of a simple graph the form of the graph at `i ≠ j` is minus the number of
arrows between `i` and `j`. -/
theorem graphForm_oriented (D : Digraph I) (hD : D.toSimpleGraphStrict = ⊥) {i j : I}
    (hij : i ≠ j) :
    graphForm D.toSimpleGraphInclusive i j =
      -((Nat.card (PLift (D.Adj i j)) + Nat.card (PLift (D.Adj j i)) : ℕ) : ℤ) := by
  classical
  have hadj : D.toSimpleGraphInclusive.Adj i j ↔ D.Adj i j ∨ D.Adj j i := by
    unfold Digraph.toSimpleGraphInclusive
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩
  have hnot : ¬ (D.Adj i j ∧ D.Adj j i) := fun h => by
    have h' : D.toSimpleGraphStrict.Adj i j := ⟨hij, h.1, h.2⟩
    rw [hD] at h'
    exact h'
  unfold graphForm
  rw [if_neg hij, card_plift_prop, card_plift_prop]
  by_cases h1 : D.Adj i j
  · have h2 : ¬ D.Adj j i := fun h => hnot ⟨h1, h⟩
    rw [if_pos (hadj.mpr (Or.inl h1)), if_pos h1, if_neg h2]
    rfl
  · by_cases h2 : D.Adj j i
    · rw [if_pos (hadj.mpr (Or.inr h2)), if_neg h1, if_pos h2]
      rfl
    · rw [if_neg (fun h => (hadj.mp h).elim h1 h2), if_neg h1, if_neg h2]
      rfl

/-- For an orientation of a simple graph with Cartan matrix `a`, the coefficient of `u ^ (-a_ij)`
in the entry `Q i j`, `i ≠ j`, is `-1` on an arrow from `i` to `j` and `1` otherwise. -/
theorem coeff_single_orientedDatum_oriented (D : Digraph I)
    (hD : D.toSimpleGraphStrict = ⊥) {i j : I} (hij : i ≠ j) :
    (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j).coeff
        (Finsupp.single 0 (-(graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat) =
      (-1) ^ Nat.card (PLift (D.Adj i j)) := by
  rw [show (graphCartanDatum D.toSimpleGraphInclusive).cartan i j =
      graphForm D.toSimpleGraphInclusive i j from rfl, graphForm_oriented D hD hij, neg_neg,
    Int.toNat_natCast]
  exact coeff_single_orientedDatum _ hij

/-- The matrix of an orientation of a simple graph, a directed graph without pairs of opposite
arrows, is homogeneous for the form of the graph. -/
theorem isHomogeneous_oriented (D : Digraph I) (hD : D.toSimpleGraphStrict = ⊥) :
    IsHomogeneous (graphForm D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) :=
  isHomogeneous_orientedDatum _ _ (fun i => by simp [graphForm])
    fun i j hij => graphForm_oriented D hD hij

instance instFactIsHomogeneousOriented (D : Digraph I) [hD : Fact (D.toSimpleGraphStrict = ⊥)] :
    Fact (IsHomogeneous (graphForm D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩)) :=
  ⟨isHomogeneous_oriented D hD.out⟩

/-- The diagonal of the matrix of a quiver is zero. -/
instance instFactOrientedDatumSelf (Γ : Quiver.{w} I) :
    Fact (∀ i, orientedDatum (k := k) Γ i i = 0) :=
  ⟨fun i => by simp [orientedDatum]⟩

/-- The entry `Q i j`, `i ≠ j`, of the matrix of an orientation of a simple graph is
homogeneous of degree `-2 (i · j)` when the variables `u`, `v` have the degrees `i · i`,
`j · j` of the Cartan datum of the graph. -/
instance instFactOrientedDatumWeighted (D : Digraph I) [hD : Fact (D.toSimpleGraphStrict = ⊥)] :
    Fact (∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![(graphCartanDatum D.toSimpleGraphInclusive).pairing i i,
        (graphCartanDatum D.toSimpleGraphInclusive).pairing j j]
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j)
      (-(2 * (graphCartanDatum D.toSimpleGraphInclusive).pairing i j))) := by
  refine ⟨fun i j hij m hm => ?_⟩
  have h1 := isHomogeneous_oriented (k := k) D hD.out i j hij m
    (MvPolynomial.mem_support_iff.2 hm)
  have h2 : Finsupp.weight ![(graphCartanDatum D.toSimpleGraphInclusive).pairing i i,
      (graphCartanDatum D.toSimpleGraphInclusive).pairing j j] m =
      (m 0 : ℤ) * (graphCartanDatum D.toSimpleGraphInclusive).pairing i i +
        (m 1 : ℤ) * (graphCartanDatum D.toSimpleGraphInclusive).pairing j j := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro l
      exact zero_smul _ _
  have h3 : ∀ a b : I, (graphCartanDatum D.toSimpleGraphInclusive).pairing a b =
      graphForm D.toSimpleGraphInclusive a b := fun a b => by
    simp [QuantumGroup.CartanDatum.pairing, graphCartanDatum]
  have h4 : graphForm D.toSimpleGraphInclusive j i = graphForm D.toSimpleGraphInclusive i j := by
    have := (graphCartanDatum D.toSimpleGraphInclusive).symm j i
    simpa [graphCartanDatum] using this
  rw [h2, h3, h3, h3, h1, h4]
  ring

end KLRAlgebra
