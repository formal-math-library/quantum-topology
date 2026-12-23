/-
Tests for the eleven exceptional quivers.
-/
import Canon.Cluster.ExceptionalQuiver
import Canon.Cluster.ExchangeMatrix
import Canon.RingTheory.ClusterAlgebra.FiniteType
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic

/-!
# Tests for the exceptional quivers

The diagrams of the Dynkin types are compared with the Cartan matrices of Mathlib, those of the
affine types with their null vectors, those of the elliptic types with
`ClusterAlgebra.ExtendedAffineType.graph` and with the affine ones.  The two diagrams of Derksen
and Owen are pinned by their edges and `X₆` is a part of `X₇`.  Every type has a quiver; triangles
must be oriented, the free edges need not agree.
-/

namespace Cluster

namespace ExceptionalQuiverSanity

open ExceptionalType Matrix

/-! ### The types -/

/-- Every type is one of the eleven. -/
theorem mem_types (t : ExceptionalType) :
    t ∈ [E₆, E₇, E₈, affineE₆, affineE₇, affineE₈, ellipticE₆, ellipticE₇, ellipticE₈, X₆, X₇] :=
  by cases t <;> simp

/-- The eleven types are different. -/
theorem types_nodup : List.Nodup
    [E₆, E₇, E₈, affineE₆, affineE₇, affineE₈, ellipticE₆, ellipticE₇, ellipticE₈, X₆, X₇] := by
  decide

/-- The numbers of vertices. -/
theorem rank_values :
    [E₆, E₇, E₈, affineE₆, affineE₇, affineE₈, ellipticE₆, ellipticE₇, ellipticE₈, X₆, X₇].map
      rank = [6, 7, 8, 7, 8, 9, 8, 9, 10, 6, 7] :=
  rfl

/-! ### The diagrams -/

/-- The diagrams are symmetric and have no loops. -/
theorem graph_symm (t : ExceptionalType) (i j : Fin t.rank) :
    t.graph i j = t.graph j i ∧ t.graph i i = 0 := by
  have key : ∀ p : Fin t.rank × Fin t.rank,
      t.graph p.1 p.2 = t.graph p.2 p.1 ∧ t.graph p.1 p.1 = 0 := by
    cases t <;> decide +kernel
  exact key (i, j)

/-- The diagram of `E₆` is the Dynkin diagram of the Cartan matrix `E₆`, in Bourbaki's
numbering. -/
theorem graph_E₆ : ∀ i j : Fin 6, i ≠ j →
    (E₆.graph i j : ℤ) = -CartanMatrix.E₆ (![0, 2, 3, 4, 5, 1] i) (![0, 2, 3, 4, 5, 1] j) := by
  rw [← Prod.forall']
  decide +kernel

/-- The diagram of `E₇` is that of the Cartan matrix `E₇`. -/
theorem graph_E₇ : ∀ i j : Fin 7, i ≠ j →
    (E₇.graph i j : ℤ) =
      -CartanMatrix.E₇ (![0, 2, 3, 4, 5, 6, 1] i) (![0, 2, 3, 4, 5, 6, 1] j) := by
  rw [← Prod.forall']
  decide +kernel

/-- The diagram of `E₈` is that of the Cartan matrix `E₈`. -/
theorem graph_E₈ : ∀ i j : Fin 8, i ≠ j →
    (E₈.graph i j : ℤ) =
      -CartanMatrix.E₈ (![0, 2, 3, 4, 5, 6, 7, 1] i) (![0, 2, 3, 4, 5, 6, 7, 1] j) := by
  rw [← Prod.forall']
  decide +kernel

/-- The null root of `Ẽ₆`: twice the mark of a vertex is the sum of the marks of its
neighbours. -/
theorem graph_affineE₆_null : ∀ i : Fin 7,
    ∑ j, affineE₆.graph i j * (![3, 2, 1, 2, 1, 2, 1] : Fin 7 → ℕ) j =
      2 * (![3, 2, 1, 2, 1, 2, 1] : Fin 7 → ℕ) i := by
  decide +kernel

/-- The null root of `Ẽ₇`. -/
theorem graph_affineE₇_null : ∀ i : Fin 8,
    ∑ j, affineE₇.graph i j * (![4, 2, 3, 2, 1, 3, 2, 1] : Fin 8 → ℕ) j =
      2 * (![4, 2, 3, 2, 1, 3, 2, 1] : Fin 8 → ℕ) i := by
  decide +kernel

/-- The null root of `Ẽ₈`. -/
theorem graph_affineE₈_null : ∀ i : Fin 9,
    ∑ j, affineE₈.graph i j * (![6, 3, 4, 2, 5, 4, 3, 2, 1] : Fin 9 → ℕ) j =
      2 * (![6, 3, 4, 2, 5, 4, 3, 2, 1] : Fin 9 → ℕ) i := by
  decide +kernel

/-- Leaving out one end of the double edge turns the elliptic diagrams into the affine ones. -/
theorem graph_elliptic_deleted :
    (∀ i j : Fin 7, ellipticE₆.graph ((1 : Fin 8).succAbove i) ((1 : Fin 8).succAbove j) =
      affineE₆.graph i j) ∧
    (∀ i j : Fin 8, ellipticE₇.graph ((1 : Fin 9).succAbove i) ((1 : Fin 9).succAbove j) =
      affineE₇.graph i j) ∧
    (∀ i j : Fin 9, ellipticE₈.graph ((1 : Fin 10).succAbove i) ((1 : Fin 10).succAbove j) =
      affineE₈.graph i j) := by
  rw [← Prod.forall', ← Prod.forall', ← Prod.forall']
  decide +kernel

/-- The vertex of `E₆^(1,1)` in the arm coordinates of Figure 28. -/
def armsE₆ : Fin ellipticE₆.rank → ClusterAlgebra.ExtendedAffineType.E₆.Vertex :=
  ![.inl 0, .inl 1, .inr ⟨0, ⟨0, by decide⟩⟩, .inr ⟨0, ⟨1, by decide⟩⟩,
    .inr ⟨1, ⟨0, by decide⟩⟩, .inr ⟨1, ⟨1, by decide⟩⟩,
    .inr ⟨2, ⟨0, by decide⟩⟩, .inr ⟨2, ⟨1, by decide⟩⟩]

/-- The vertex of `E₇^(1,1)` in the arm coordinates of Figure 28. -/
def armsE₇ : Fin ellipticE₇.rank → ClusterAlgebra.ExtendedAffineType.E₇.Vertex :=
  ![.inl 0, .inl 1, .inr ⟨0, ⟨0, by decide⟩⟩,
    .inr ⟨1, ⟨0, by decide⟩⟩, .inr ⟨1, ⟨1, by decide⟩⟩, .inr ⟨1, ⟨2, by decide⟩⟩,
    .inr ⟨2, ⟨0, by decide⟩⟩, .inr ⟨2, ⟨1, by decide⟩⟩, .inr ⟨2, ⟨2, by decide⟩⟩]

/-- The vertex of `E₈^(1,1)` in the arm coordinates of Figure 28. -/
def armsE₈ : Fin ellipticE₈.rank → ClusterAlgebra.ExtendedAffineType.E₈.Vertex :=
  ![.inl 0, .inl 1, .inr ⟨0, ⟨0, by decide⟩⟩,
    .inr ⟨1, ⟨0, by decide⟩⟩, .inr ⟨1, ⟨1, by decide⟩⟩, .inr ⟨2, ⟨0, by decide⟩⟩,
    .inr ⟨2, ⟨1, by decide⟩⟩, .inr ⟨2, ⟨2, by decide⟩⟩, .inr ⟨2, ⟨3, by decide⟩⟩,
    .inr ⟨2, ⟨4, by decide⟩⟩]

/-- The elliptic diagrams are the extended affine diagrams of Fomin, Shapiro and Thurston. -/
theorem graph_elliptic_eq :
    (∀ i j, ellipticE₆.graph i j =
      ClusterAlgebra.ExtendedAffineType.E₆.graph (armsE₆ i) (armsE₆ j)) ∧
    (∀ i j, ellipticE₇.graph i j =
      ClusterAlgebra.ExtendedAffineType.E₇.graph (armsE₇ i) (armsE₇ j)) ∧
    (∀ i j, ellipticE₈.graph i j =
      ClusterAlgebra.ExtendedAffineType.E₈.graph (armsE₈ i) (armsE₈ j)) := by
  rw [← Prod.forall', ← Prod.forall', ← Prod.forall']
  decide +kernel

/-- These identifications of the vertices are bijections. -/
theorem arms_bijective :
    Function.Bijective armsE₆ ∧ Function.Bijective armsE₇ ∧ Function.Bijective armsE₈ := by
  decide +kernel

/-- `X₇`: the centre `0` is joined singly to the six other vertices and these form three pairs,
each joined doubly. -/
theorem graph_X₇ : X₇.graph =
    !![0, 1, 1, 1, 1, 1, 1; 1, 0, 2, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; 1, 0, 0, 0, 2, 0, 0;
      1, 0, 0, 2, 0, 0, 0; 1, 0, 0, 0, 0, 0, 2; 1, 0, 0, 0, 0, 2, 0] := by
  ext i j
  revert i j
  rw [← Prod.forall']
  decide +kernel

/-- `X₆` is `X₇` without one of the vertices of a double edge. -/
theorem graph_X₆ : ∀ i j : Fin 6, X₆.graph i j = X₇.graph i.castSucc j.castSucc := by
  rw [← Prod.forall']
  decide +kernel

/-- In an elliptic diagram the two centres are joined doubly. -/
theorem graph_elliptic_centre :
    [ellipticE₆.graph ⟨0, by decide⟩ ⟨1, by decide⟩,
      ellipticE₇.graph ⟨0, by decide⟩ ⟨1, by decide⟩,
      ellipticE₈.graph ⟨0, by decide⟩ ⟨1, by decide⟩] = [2, 2, 2] := by
  decide +kernel

/-- In `X₆` and `X₇` the centre is joined singly to every other vertex. -/
theorem graph_X_centre :
    List.map (X₆.graph ⟨0, by decide⟩) (List.finRange 6) = [0, 1, 1, 1, 1, 1] ∧
      List.map (X₇.graph ⟨0, by decide⟩) (List.finRange 7) = [0, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

/-! ### The quivers -/

/-- The orientation of a type that sends every edge from its smaller to its larger end, except
the edges from the centre to the second end of a double edge, which it reverses. -/
def standard (t : ExceptionalType) : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
  Matrix.of fun i j =>
    let flip : ℕ → ℕ → Bool := fun a b =>
      match t with
      | ellipticE₆ | ellipticE₇ | ellipticE₈ => a == 0 && 2 ≤ b
      | X₆ | X₇ => a == 0 && (b == 2 || b == 4 || b == 6)
      | _ => false
    if i < j then (if flip i j then -1 else 1) * (t.graph i j : ℤ)
    else if j < i then (if flip j i then 1 else -1) * (t.graph i j : ℤ)
    else 0

/-- Every type has a quiver. -/
theorem isExceptionalQuiver_standard (t : ExceptionalType) :
    IsExceptionalQuiver t (standard t) :=
  ⟨Equiv.refl _,
    Prod.forall'.mp (by cases t <;> decide +kernel),
    fun i j k => (show ∀ p : Fin t.rank × Fin t.rank × Fin t.rank, 0 < standard t p.1 p.2.1 →
      0 < standard t p.2.1 p.2.2 → ¬ 0 < standard t p.1 p.2.2 by
        cases t <;> decide +kernel) (i, j, k)⟩

/-- The quiver of type `E₆^(1,1)` with `0 ⇒ 1`, arrows from `1` to the first vertex of every arm
and from there back to `0`. -/
theorem standard_ellipticE₆_values :
    standard ellipticE₆ ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 ∧
      standard ellipticE₆ ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 ∧
      standard ellipticE₆ ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 := by
  decide +kernel

section

variable {V W : Type*} {t : ExceptionalType} {B : Matrix V V ℤ}

/-- An exceptional quiver has as many vertices as its type. -/
theorem card_of_isExceptionalQuiver (h : IsExceptionalQuiver t B) : Nat.card V = t.rank := by
  obtain ⟨e, -⟩ := h
  rw [Nat.card_congr e, Nat.card_fin]

/-- An exceptional quiver is skew-symmetric. -/
theorem skew_of_isExceptionalQuiver (h : IsExceptionalQuiver t B) (i j : V) :
    B j i = -B i j := by
  obtain ⟨e, he, -⟩ := h
  exact (he i j).1

/-- An exceptional quiver has at most two arrows between two vertices. -/
theorem abs_le_two_of_isExceptionalQuiver (h : IsExceptionalQuiver t B) (i j : V) :
    |B i j| ≤ 2 := by
  obtain ⟨e, he, -⟩ := h
  rw [(he i j).2]
  have key : ∀ p : Fin t.rank × Fin t.rank, t.graph p.1 p.2 ≤ 2 := by
    cases t <;> decide +kernel
  exact_mod_cast key (e i, e j)

/-- Every triangle of an exceptional quiver is an oriented cycle. -/
theorem triangle_oriented (h : IsExceptionalQuiver t B) {i j k : V} (hij : 0 < B i j)
    (hjk : 0 < B j k) (hik : B i k ≠ 0) : 0 < B k i := by
  obtain ⟨e, he, htri⟩ := h
  have h1 := htri i j k hij hjk
  have h2 := (he i k).1
  omega

/-- Being exceptional is unchanged by relabelling. -/
theorem isExceptionalQuiver_reindex (f : V ≃ W) (h : IsExceptionalQuiver t B) :
    IsExceptionalQuiver t (Matrix.reindex f f B) := by
  obtain ⟨e, he, htri⟩ := h
  exact ⟨f.symm.trans e, fun i j => he (f.symm i) (f.symm j),
    fun i j k => htri (f.symm i) (f.symm j) (f.symm k)⟩

/-- The opposite of an exceptional quiver is exceptional of the same type. -/
theorem isExceptionalQuiver_neg (h : IsExceptionalQuiver t B) : IsExceptionalQuiver t (-B) := by
  obtain ⟨e, he, htri⟩ := h
  refine ⟨e, fun i j => ⟨by simp [(he i j).1], by simp [(he i j).2]⟩, fun i j k h1 h2 h3 => ?_⟩
  have a1 := (he i j).1
  have a2 := (he j k).1
  have a3 := (he i k).1
  simp only [Matrix.neg_apply] at h1 h2 h3
  exact htri k j i (by omega) (by omega) (by omega)

end

/-- The edges outside triangles are free: reversing one of them in `E₆` gives a quiver of type
`E₆`. -/
theorem isExceptionalQuiver_E₆_reversed :
    IsExceptionalQuiver E₆ (Matrix.of fun i j : Fin E₆.rank =>
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then -standard E₆ i j
      else standard E₆ i j) := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · rw [← Prod.forall']
    decide +kernel
  · intro i j k
    revert i j k
    simp only [← Prod.forall']
    decide +kernel

/-- `X₇` with all its edges directed from the smaller to the larger end has triangles that are
not oriented cycles and is not a quiver of type `X₇`. -/
theorem not_isExceptionalQuiver_X₇_unoriented :
    ¬ IsExceptionalQuiver X₇ (Matrix.of fun i j : Fin X₇.rank =>
      if i < j then (X₇.graph i j : ℤ) else -(X₇.graph i j : ℤ)) := by
  rintro ⟨e, -, htri⟩
  exact htri ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Three oriented triangles of simple arrows with one common vertex are no quiver of type `X₇`:
the arrows away from that vertex must be double. -/
theorem not_isExceptionalQuiver_X₇_simple :
    ¬ IsExceptionalQuiver X₇ !![(0 : ℤ), 1, -1, 1, -1, 1, -1; -1, 0, 1, 0, 0, 0, 0;
      1, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0; 1, 0, 0, -1, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1;
      1, 0, 0, 0, 0, -1, 0] := by
  rintro ⟨e, he, -⟩
  have h := (he (e.symm ⟨1, by decide⟩) (e.symm ⟨2, by decide⟩)).2
  rw [e.apply_symm_apply, e.apply_symm_apply,
    show X₇.graph ⟨1, by decide⟩ ⟨2, by decide⟩ = 2 by decide +kernel] at h
  revert h
  generalize e.symm _ = i
  generalize e.symm _ = j
  revert i j
  decide +kernel

/-- A quiver without arrows is exceptional of no type. -/
theorem not_isExceptionalQuiver_zero {V : Type*} (t : ExceptionalType) :
    ¬ IsExceptionalQuiver t (0 : Matrix V V ℤ) := by
  rintro ⟨e, he, -⟩
  have key : ∃ p : Fin t.rank × Fin t.rank, t.graph p.1 p.2 ≠ 0 := by cases t <;> decide +kernel
  obtain ⟨⟨a, b⟩, hab⟩ := key
  have h := (he (e.symm a) (e.symm b)).2
  simp only [Matrix.zero_apply, abs_zero, Equiv.apply_symm_apply] at h
  exact hab (by exact_mod_cast h.symm)

end ExceptionalQuiverSanity

end Cluster
