import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.MonoidalFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# The full turn of the framing of the point

In the space of objects of the bordism category of `(n + 2)`-framed manifolds the point has a
loop: over the time `t` of the interval its standard framing is turned through the angle `2πt` in
the plane of the first two coordinates.  A field theory, a homotopy coherent map of `Γ`-objects,
gives a map of spaces of objects, and so carries this loop to a loop in the space of objects of
its target.

## Main definitions

* `CobordismGeneral.planeRotation n θ`: the rotation by the angle `θ` in the plane of the first
  two coordinates of `ℝ^(n+2)`.
* `CobordismGeneral.fullTurnLoop n`: the loop at the framed point given by a full turn.
* `CobordismGeneral.valueOnObjects Z`: the map of spaces of objects that underlies a symmetric
  monoidal functor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismGeneral

/-- The indices of `ℝ^(n+2)` split into the first two and the other `n`. -/
def firstTwoEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

/-- The matrix of the rotation by the angle `θ` in the plane of the first two coordinates of
`ℝ^(n+2)`, taking the first coordinate vector towards the second and fixing the other ones. -/
def planeRotationMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.reindex (firstTwoEquiv n) (firstTwoEquiv n)
    (Matrix.fromBlocks !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] 0 0 1)

/-- The matrix of a plane rotation is orthogonal. -/
theorem planeRotationMatrix_mem (n : ℕ) (θ : ℝ) :
    planeRotationMatrix n θ ∈ Matrix.orthogonalGroup (Fin (n + 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, planeRotationMatrix, Matrix.reindex_apply]
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  have h : (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ].transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [Real.sin_sq_add_cos_sq θ]
  simp [h, Matrix.fromBlocks_one]

/-- The rotation by the angle `θ` in the plane of the first two coordinates of `ℝ^(n+2)`. -/
def planeRotation (n : ℕ) (θ : ℝ) : Matrix.orthogonalGroup (Fin (n + 2)) ℝ :=
  ⟨planeRotationMatrix n θ, planeRotationMatrix_mem n θ⟩

/-- The rotation by the angle zero is the identity. -/
theorem planeRotation_zero (n : ℕ) : planeRotation n 0 = 1 := by
  refine Subtype.ext ?_
  simp [planeRotation, planeRotationMatrix, ← Matrix.one_fin_two]

/-- The rotation by a full turn is the identity. -/
theorem planeRotation_two_pi (n : ℕ) : planeRotation n (2 * Real.pi) = 1 := by
  refine Subtype.ext ?_
  simp [planeRotation, planeRotationMatrix, ← Matrix.one_fin_two]

/-- The plane rotation depends continuously on the angle. -/
theorem continuous_planeRotation (n : ℕ) : Continuous (planeRotation n) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun θ : ℝ => Matrix.reindex (firstTwoEquiv n) (firstTwoEquiv n)
    (Matrix.fromBlocks !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] 0 0 1)
  refine Continuous.matrix_reindex (Continuous.matrix_fromBlocks ?_ continuous_const
    continuous_const continuous_const) _ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The full turn as a simplex of the orthogonal group: at the point `(s₀, s₁)` of the extended
1-simplex, the time of which is `s₁`, the rotation by the angle `2π s₁`. -/
def fullTurn (n : ℕ) : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin (n + 2)) ℝ) :=
  ⟨fun s => planeRotation n (2 * Real.pi * s.1 1),
    (continuous_planeRotation n).comp
      (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val))⟩

/-- At either end of the interval the full turn is the identity. -/
theorem fullTurn_comp_face (n : ℕ) (i : Fin 2) :
    (fullTurn n).comp ⟨ExtSimplex.map (SimplexCategory.δ (n := 0) i).toOrderHom,
      ExtSimplex.continuous_map _⟩ =
      ContinuousMap.const (ExtSimplex 0) (1 : Matrix.orthogonalGroup (Fin (n + 2)) ℝ) := by
  ext1 s
  have hs : s.1 0 = 1 := by simpa using s.2
  show planeRotation n (2 * Real.pi * ExtSimplex.pushforward _ s.1 1) = 1
  fin_cases i
  · rw [show ExtSimplex.pushforward _ s.1 (1 : Fin 2) = 1 by
      simp [ExtSimplex.pushforward, Finset.sum_filter, hs, SimplexCategory.δ, Fin.succAbove],
      mul_one, planeRotation_two_pi]
  · rw [show ExtSimplex.pushforward _ s.1 (1 : Fin 2) = 0 by
      simp [ExtSimplex.pushforward, Finset.sum_filter, SimplexCategory.δ, Fin.succAbove],
      mul_zero, planeRotation_zero]

/-- The constant family at the point, rotated by the full turn, has the point as both faces. -/
theorem δ_rotate_fullTurn (n : ℕ) (i : Fin 2) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))).δ i
        (StableStrTuple.rotate (fullTurn n) (SSet.Edge.id (PBordFrGamma.point (n + 2))).edge) =
      PBordFrGamma.point (n + 2) := by
  refine (StableStrTuple.rotate_spatial (fullTurn n) _ _).trans ?_
  refine (congrArg (fun γ => StableStrTuple.rotate γ _) (fullTurn_comp_face n i)).trans ?_
  refine (StableStrTuple.rotate_one _).trans ?_
  fin_cases i
  · exact SSet.Edge.tgt_eq (SSet.Edge.id (PBordFrGamma.point (n + 2)))
  · exact SSet.Edge.src_eq (SSet.Edge.id (PBordFrGamma.point (n + 2)))

/-- The loop at the point with its standard framing in the space of objects of the
`(n + 2)`-framed bordisms, given by turning the framing through a full turn in the plane of the
first two coordinates: the edge that is the point at every parameter of the extended 1-simplex,
its framing at the time `t` followed by the rotation of `ℝ^(n+2)` by the angle `2πt`.  It is the
image of the generating loop of `SO(2)` under the action of the orthogonal group on the framings,
and so the loop `S¹ ≃ SO(2) × {X} → C^∼` of Remark 4.2.5 in the universal case, where `C` is the
framed bordisms and `X` the point.  A field theory carries it to the loop at its value on the
point (`valueOnObjects`).

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the loop is taken in the universal case, C the framed bordisms and X the point; the turn takes the first coordinate vector towards the second as time goes from 0 to 1; dimension n + 2 stands for a dimension at least two; the space of objects is the level (0, …, 0) of the uncompleted bordisms at ⟨1⟩, a loop an edge with both ends at the point. -/
def fullTurnLoop (n : ℕ) :
    SSet.Edge (X := NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)))
      (PBordFrGamma.point (n + 2)) (PBordFrGamma.point (n + 2)) :=
  SSet.Edge.mk (StableStrTuple.rotate (fullTurn n)
    (SSet.Edge.id (PBordFrGamma.point (n + 2))).edge)
    (δ_rotate_fullTurn n 1) (δ_rotate_fullTurn n 0)

/-- The map of spaces of objects that underlies a symmetric monoidal functor `Z` from `A` to `B`:
the component of the homotopy coherent transformation `Z` at `⟨1⟩` and the multi-index
`(0, …, 0)`, whose walking cell is a point.  It sends an object to its value under `Z`, and a
path of objects to the path of the values.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: a functor is an object of the space of homotopy coherent maps of Γ-objects; the space of objects is the level (0, …, 0) at ⟨1⟩, for all A and B, the ∞-groupoid of invertible morphisms when complete. -/
def valueOnObjects {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A B).Obj) : (A.obj (1 : ℕ)).core ⟶ (B.obj (1 : ℕ)).core :=
  lift (𝟙 _) (SSet.const (ULift.up (Quot.mk _ (toZero (zeroIndex n))))) ≫
    coherentNat.component Z (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _)

end CobordismGeneral

end
