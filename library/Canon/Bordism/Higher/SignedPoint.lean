/-
The positively and the negatively framed point of the framed bordism categories.
-/
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.LinearAction

/-!
# The `+` point and the `−` point

The framed bordism category of dimension `ℓ ≥ 1` has two standard objects.  Both are the
manifold consisting of one point; its inflated tangent bundle is a sum of `ℓ` trivial lines, one
for each direction in which a morphism can leave the point.  The `+` point carries the standard
framing of this sum.  The `−` point, which the source introduces as the dual of the `+` point,
carries the framing that is reversed on one summand and standard on the others.  The reversed
summand is the one of the highest codimension, the line along which the `1`-morphisms leave
the point: the source lists the summands by increasing codimension and so calls it the last
one.

In the model of Calaque and Scheimbauer the point is thickened by its `ℓ` normal directions to
the open unit cube of `ℝ^ℓ`, and the coordinates of the cube are listed the other way round,
by the dimension of the morphisms that leave the point along them.  The reversed summand is
therefore the first coordinate of the cube.

## Main definitions

* `HigherBord.PBordFrGamma.signedPoint ℓ ε`: the `+` point, for `ε = 1`, and the `−` point,
  for `ε = -1`, as objects of the value at `⟨1⟩` of the `Γ`-object of `ℓ`-framed bordisms.

The helper is `HigherBord.firstSignMatrix ℓ ε`, the diagonal matrix that multiplies the first
coordinate of `ℝ^ℓ` by the sign `ε`.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

/-- The square of the diagonal matrix with a sign in the first place and ones in the others is
the unit matrix. -/
theorem diagonal_sign_mul_self (l : ℕ) [NeZero l] (ε : ℤˣ) :
    (Matrix.diagonal fun i : Fin l => if i = 0 then ((ε : ℤ) : ℝ) else 1) *
      (Matrix.diagonal fun i : Fin l => if i = 0 then ((ε : ℤ) : ℝ) else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs
  · rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  · exact mul_one 1

/-- The invertible matrix of size `l ≥ 1` that multiplies the first coordinate of `ℝ^l` by the
sign `ε` and keeps the other coordinates: the diagonal matrix with the entry `ε` in the first
place and the entry `1` in all other places.  For `ε = 1` it is the unit matrix, and for
`ε = -1` it is the reflection that negates the first coordinate only.  It is its own inverse. -/
noncomputable def firstSignMatrix (l : ℕ) [NeZero l] (ε : ℤˣ) :
    Matrix.GeneralLinearGroup (Fin l) ℝ :=
  ⟨Matrix.diagonal fun i => if i = 0 then ((ε : ℤ) : ℝ) else 1,
    Matrix.diagonal fun i => if i = 0 then ((ε : ℤ) : ℝ) else 1,
    diagonal_sign_mul_self l ε, diagonal_sign_mul_self l ε⟩

/-- The `+` point and the `−` point of the bordism category of `ℓ`-framed bordisms, for `ℓ ≥ 1`
and a sign `ε`: the `+` point for `ε = 1` and the `−` point for `ε = -1`, as objects of the
symmetric monoidal `ℓ`-fold simplicial space of `ℓ`-framed bordisms, that is, as vertices of
the level `(0, …, 0)` of the value at `⟨1⟩` of the `Γ`-object of framed bordisms.  Both are the
manifold consisting of one point, thickened by its `ℓ` normal directions to the open unit cube
`(0, 1)^ℓ`; the tangent spaces of the cube are `ℝ^ℓ`, and the `ℓ` coordinate lines are the
trivial line summands of the inflated tangent bundle of the point.  The `+` point carries the
standard framing, the identity of `ℝ^ℓ`, so that it is `HigherBord.PBordFrGamma.point ℓ`.  The
`−` point is the same cube with the standard framing pulled back along the reflection of `ℝ^ℓ`
that negates one coordinate only: its framing sends a tangent vector `w` to the vector with the
same coordinates as `w` on all summands but one and with the opposite coordinate on that
summand.  The reversed summand is the one of the highest codimension, the direction in which
the `1`-morphisms leave the point.  The source, which introduces the `−` point as the dual of
the `+` point, lists the summands by increasing codimension, with the labels `−1, …, −ℓ`, and
this is its last summand, of label `−ℓ`; among the coordinates of the cube it is the first.

See more: freed-teleman-gapped-boundary-3d p.36
See more: freed-teleman-gapped-boundary-3d p.37
See more: freed-teleman-gapped-boundary-3d p.36
See more: freed-teleman-gapped-boundary-3d p.37
Convention: in the model of Calaque and Scheimbauer the i-th coordinate of the cube is the direction of the i-morphisms, so the source's last summand, of label −ℓ and highest codimension, is the first coordinate. As in the source, the dual of the + point is given by the reversed framing, without duality data. -/
noncomputable def PBordFrGamma.signedPoint (l : ℕ) [NeZero l] (ε : ℤˣ) :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma l l).obj (1 : ℕ)) :=
  (((PBordFrGamma.glMod l l).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex l))).mod.smul.app
    (op (SimplexCategory.mk 0))
    (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix l ε), PBordFrGamma.point l)

end HigherBord
