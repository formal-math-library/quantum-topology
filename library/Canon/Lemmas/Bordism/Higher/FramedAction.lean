import Canon.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# Lemmas on the orbit of the framed point under the orthogonal group

The effect on the framed point of rotating its framing by an orthogonal matrix: the rotated
point is the unit cube whose framing is the matrix, so that different matrices give different
objects.

## Main results

* `HigherBord.PBordFrGamma.mem_rotate_point_graph`: the graph of the framing of the rotated
  point.
* `HigherBord.PBordFrGamma.rotate_point_injective`: the orthogonal group acts freely on the
  orbit of the point.
-/

open CategoryTheory Bundle

namespace HigherBord

/-- The point with its framing rotated by the matrix `g` is the unit cube whose framing is `g`:
over each point of the open unit cube every vector `w` of `ℝ^n` is a tangent vector, and the
framing sends it to the product of `g` with `w`. -/
theorem PBordFrGamma.mem_rotate_point_graph (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g)
        (PBordFrGamma.point n)).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit,
          WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec z.1.2.2)⟩ := by
  constructor
  · rintro ⟨z', hz', rfl⟩
    rw [PBordFrGamma.mem_point_graph] at hz'
    obtain ⟨a, b, c, e⟩ := hz'
    refine ⟨a, b, c, ?_⟩
    show rotateTotal _ (_, z'.2) = _
    rw [e]
    rfl
  · rintro ⟨a, b, c, e⟩
    refine ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩),
      (PBordFrGamma.mem_point_graph n _).2 ⟨a, b, c, rfl⟩, Prod.ext rfl ?_⟩
    rw [e]
    rfl

/-- The orthogonal group acts freely on the orbit of the point: two matrices that rotate the
framing of the point to the same object are equal. -/
theorem PBordFrGamma.rotate_point_injective (n : ℕ) {g h : Matrix.orthogonalGroup (Fin n) ℝ}
    (hgh : StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g) (PBordFrGamma.point n) =
      StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) h) (PBordFrGamma.point n)) :
    g = h := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)),
      ⟨PUnit.unit, WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single j 1))⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        n 0) ∈ (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g)
          (PBordFrGamma.point n)).1.2 0 :=
    (PBordFrGamma.mem_rotate_point_graph n g _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [hgh, PBordFrGamma.mem_rotate_point_graph] at hz
  have h4 := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => e.2 i) hz.2.2.2
  simpa using h4

/-- A matrix other than the unit matrix rotates the framing of the point to another object. -/
theorem PBordFrGamma.rotate_point_ne (n : ℕ) {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ≠ 1) :
    StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g) (PBordFrGamma.point n) ≠
      PBordFrGamma.point n := fun h =>
  hg (PBordFrGamma.rotate_point_injective n
    (h.trans (StableStrTuple.rotate_one (PBordFrGamma.point n)).symm))

/-- In positive dimension the matrix `-1` is not the unit matrix. -/
theorem neg_one_ne_one_orthogonalGroup {n : ℕ} (hn : 1 ≤ n) :
    (-1 : Matrix.orthogonalGroup (Fin n) ℝ) ≠ 1 := by
  intro h2
  have h3 : (-(1 : Matrix (Fin n) (Fin n) ℝ)) ⟨0, hn⟩ ⟨0, hn⟩ =
      (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩ :=
    congrArg (fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
      (g : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩) h2
  simp at h3
  norm_num at h3

end HigherBord
