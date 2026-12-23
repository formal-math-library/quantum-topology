import Canon.CobordismLurie.FibrewiseAction
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# Frames on the included framed point

The values at the included framed point of the pairing of fibrewise bounded framed bordisms with
frames: the pairing tells all frames apart, so that a frame rotated by a matrix and the frame
rotated by its inverse give different values unless the matrix squares to the unit.

## Main results

* `CobordismLurie.PBordFrFibGamma.mem_frame_point_graph`: the graph of the value at the point.
* `CobordismLurie.PBordFrFibGamma.frame_point_injective`: different frames give different values.
* `CobordismLurie.PBordFrFibGamma.frame_inv_smul_point_ne`: a matrix and its inverse turn a frame
  to different values at the point.
-/

open Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismLurie.PBordFrFibGamma

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The included framed point paired with a frame `b` consists of the open unit cube at the
origin of `ℝ^∞`, sent to the base point of `b`, and a tangent vector `w` has the value
`∑ i, w i • b i`. -/
theorem mem_frame_point_graph (b : OrthonormalFrameB n E)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) :
    z ∈ ((PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) b)).1.2
            (0 : Fin 1) ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨b.proj, ∑ i, z.1.2.2 i • b.basis i⟩ := by
  constructor
  · rintro ⟨⟨y, v⟩, hz', rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (HigherBord.PBordFrGamma.mem_point_graph n _).1 hz'
    dsimp only at h4
    subst h4
    exact ⟨h1, h2, h3, frameTotal_eq_sum _ _⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩),
      (HigherBord.PBordFrGamma.mem_point_graph n _).2 ⟨h1, h2, h3, rfl⟩, Prod.ext rfl ?_⟩
    exact ((frameTotal_eq_sum _ _).trans rfl).trans h4.symm

/-- Different frames, over one base point or over two, give the included framed point different
values. -/
theorem frame_point_injective :
    Function.Injective fun b : OrthonormalFrameB n E =>
      (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) b) := by
  intro b b' h
  have key (w : Fin n → ℝ) :
      (⟨b.proj, ∑ i, w i • b.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨b'.proj, ∑ i, w i • b'.basis i⟩ := by
    have hz := (mem_frame_point_graph b (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, w)),
      ⟨b.proj, ∑ i, w i • b.basis i⟩)).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
    rw [show (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌) _ = _ from h,
      mem_frame_point_graph] at hz
    exact hz.2.2.2
  obtain ⟨x, c⟩ := b
  obtain ⟨x', c'⟩ := b'
  obtain rfl : x = x' := congrArg TotalSpace.proj (key 0)
  refine congrArg (OrthonormalFrameB.mk x) (DFunLike.ext _ _ fun j => ?_)
  have e := TotalSpace.mk_inj.1 (key (Pi.single j 1))
  simp [Pi.single_apply] at e
  exact e

/-- A matrix and its inverse, which is its transpose, turn a frame to different values at the
included framed point unless the matrix squares to the unit. -/
theorem frame_inv_smul_point_ne {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g * g ≠ 1)
    (b : OrthonormalFrameB n E) :
    (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) (g⁻¹ • b)) ≠
      (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) (g • b)) :=
  fun h => hg (inv_eq_iff_mul_eq_one.1
    (OrthonormalFrameB.smul_left_injective b (frame_point_injective h)))

end CobordismLurie.PBordFrFibGamma
