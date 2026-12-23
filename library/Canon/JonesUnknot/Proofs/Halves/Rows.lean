/-
The Jones polynomial of a disc of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Closing

/-!
# Rows

When the strands of a disc have directions, its state sum is multiplied by the factors of its
crossings in the Jones polynomial.  The coefficients are the row of the disc.  Two discs that make
up a diagram with the Jones polynomial `1` have rows with the product `1`.

* `RefinedNotions.JonesUnknot.Disc.HasRow`: the row of a disc.
* `RefinedNotions.JonesUnknot.Disc.HasRow.attach`: a new crossing.
* `RefinedNotions.JonesUnknot.Draws.exists_rows`: the product of two rows.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

namespace Disc

variable {A B : Disc} {u : ℕ → Bool} {b : Bool} {r : ℕ} {R : Type*} [CommRing R] {x : Rˣ}
  {w : List ℕ → R}

/-- The coefficients `w` of the state sum of a disc, multiplied by the factors of its crossings in
the Jones polynomial: `-x` for a positive crossing and `-x⁻²` for a negative one, where `u` gives
the directions of the strands. -/
def HasRow (A : Disc) (u : ℕ → Bool) (x : Rˣ) (w : List ℕ → R) : Prop :=
  A.HasVector x fun κ =>
    (-((x⁻¹ : Rˣ) : R)) ^ A.size * (x : R) ^ (3 * A.negative u) * w κ

/-- The new vector is a linear function of the old one. -/
theorem attachVector_mul (m : ℕ) (a : R) (κ : List ℕ) :
    attachVector x m r b (fun κ => a * w κ) κ = a * attachVector x m r b w κ := by
  simp only [attachVector, Finset.mul_sum, mul_assoc]

/-- **The row of a disc with one more crossing.** -/
theorem HasRow.attach (h : A.HasRow u x w) (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (hr : r < 4) (hrm : r ≤ A.rim.length) (hm : A.rim.length + 4 - 2 * r ≤ 8) (b : Bool) :
    (A.attach r b).HasRow u x fun κ =>
      -(if (u (4 * A.size) == u (4 * A.size + 1)) == b then ((x⁻¹ : Rˣ) : R) ^ 2 else x) *
        attachVector x A.rim.length r b w κ := by
  have h1 := HasVector.attach h hA hnd hr hrm hm b
  unfold HasRow
  convert h1 using 2 with κ
  rw [attachVector_mul, negative_attach hA, show (A.attach r b).size = A.size + 1 from rfl]
  have hx := x.inv_mul
  split_ifs
  · linear_combination ((-((x⁻¹ : Rˣ) : R)) ^ A.size * (x : R) ^ (3 * A.negative u) *
      attachVector x A.rim.length r b w κ) * (((x⁻¹ : Rˣ) : R) ^ 2 * x ^ 2 +
        ((x⁻¹ : Rˣ) : R) * x + 1) * hx
  · linear_combination ((-((x⁻¹ : Rˣ) : R)) ^ A.size * (x : R) ^ (3 * A.negative u) *
      attachVector x A.rim.length r b w κ) * hx

/-- The row of a disc whose rim is turned. -/
theorem HasRow.rotate (h : A.HasRow u x w) (hA : A.IsWellFormed) (hnd : A.rim.Nodup) {p : ℕ}
    (hp : p < A.rim.length) :
    (A.rotate p).HasRow u x fun κ => w (turnBack A.rim.length p κ) :=
  HasVector.rotate h hA hnd hp

end Disc

open Disc in
/-- **Two discs that make up a diagram with the Jones polynomial `1`.** -/
theorem Draws.exists_rows {m m' : ℕ} {A B : Disc}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Draws K A B)
    (hA : IsGrown m A) (hB : IsGrown m' B) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hV : LinkPoly.jones P o = 1) :
    ∃ u v : ℕ → Bool, A.IsDirected u ∧ B.IsDirected v ∧
      B.rim.map v = ((A.rim.map u).map not).reverse ∧
        ∀ {R : Type*} [CommRing R] {x : Rˣ} {a b : List ℕ → R}, A.HasRow u x a → B.HasRow v x b →
          ∑ κ ∈ matchings A.rim.length, ∑ κ' ∈ matchings A.rim.length,
            a κ * b κ' * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ curves A.rim.length κ κ' = 1 := by
  obtain ⟨u, v, hu, hv, huv, key⟩ := h.exists_sum_eq hA hB hP hV
  refine ⟨u, v, hu, hv, huv, fun {R} _ {x a b} ha hb => ?_⟩
  have h1 := key ha hb
  have h2 : ∀ n k, IsUnit ((-((x⁻¹ : Rˣ) : R)) ^ n * (x : R) ^ k) := fun n k =>
    ((x⁻¹).isUnit.neg.pow n).mul (x.isUnit.pow k)
  refine (h2 (A.size + B.size) (3 * (A.negative u + B.negative v))).mul_left_cancel ?_
  refine Eq.trans ?_ (h1.trans (mul_one _).symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ' _ => ?_
  ring

end RefinedNotions.JonesUnknot
