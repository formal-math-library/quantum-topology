import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# The point of the bordism categories

The cobordism hypothesis evaluates a framed field theory on the point, and its version for
bordisms with an `(X, E)`-structure evaluates a field theory on the points with the structures
given by the orthonormal frames of `E`.  In the model of Calaque and Scheimbauer the manifolds
are `n`-dimensional submanifolds of `V` times an open box of `ℝ^n`, so the point appears thickened
by its `n` normal directions: it is the open unit cube of `ℝ^n`, embedded in `ℝ^0 × ℝ^n`, and a
frame of a fibre of `E` is a trivialisation of its tangent spaces.

## Main definitions

* `HigherBord.StrSimplex.box I x g`: the family of boxes spanned by intervals `I`, sent to the
  point `x`, with the constant trivialisation `g`.
* `HigherBord.PBordStrGamma.point x b`: the point with the `(X, E)`-structure of an orthonormal
  frame `b` of the fibre of `E` over `x`, an object of the value at `⟨1⟩` of the `Γ`-object of
  bordisms with an `(X, E)`-structure.
* `HigherBord.PBordFrGamma.point n`: the point with its standard framing, an object of the value
  at `⟨1⟩` of the `Γ`-object of framed bordisms.
-/

open CategoryTheory Bundle

namespace HigherBord

section Box

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The family of boxes spanned by intervals `I` in `ℝ^n`, embedded in `ℝ^0 × ℝ^n`, as a family
of `n`-dimensional bordisms with an `(X, E)`-structure: the manifold over each parameter is the
whole open box, all of it is sent to the point `x` of `X`, and a vertical tangent vector, which
is any vector of `ℝ^0 × ℝ^n`, is sent to the image under the linear isomorphism `g` of its
component in `ℝ^n`, in the fibre of `E` over `x`. -/
noncomputable def StrSimplex.box {n l : ℕ} {k : Fin n → ℕ}
    (I : ∀ i : Fin n, IntSimplex (k i) l) (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) :
    StrSimplex F E 0 n n k l :=
  StrSimplex.ofContinuous (PBordSimplex.box I) (fun _ => x) continuous_const
    (fun y => (LinearEquiv.ofTop _ (verticalSpace_box I y.1 y.2)).trans
      (LinearEquiv.uniqueProd.trans g))
    (continuous_box_triv I x _)

end Box

/-- The point with the `(X, E)`-structure determined by a point of the bundle of orthonormal
frames of `E`, that is, by a point `x` of `X` and an orthonormal basis `b` of the fibre of `E`
over `x`, as an object of the symmetric monoidal `n`-fold simplicial space of bordisms with an
`(X, E)`-structure: the vertex of the level `(0, …, 0)` of the value at `⟨1⟩` of the `Γ`-object
of these bordisms given by the open unit cube `(0, 1)^n`, embedded in `ℝ^0 × ℝ^n` as the whole
box spanned by the interval `[0, 1]` in each of the `n` directions, with the constant map to `x`
and with the isomorphism from each tangent space of the cube, which is `ℝ^n`, onto the fibre of
`E` over `x` that sends the `i`-th coordinate vector to the `i`-th vector of the basis.  The cube
stands for the manifold consisting of one point, thickened by its `n` normal directions.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: lurie-classification-tft-cobordism-hypothesis p.45
Convention: the point is the open unit cube, with the interval 0 ≤ t ≤ 1 in every direction, in the ambient space ℝ^0 × ℝ^n; the fibres of E carry inner products and E is a vector bundle with fibre the Euclidean space ℝ^n. -/
noncomputable def PBordStrGamma.point {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    HigherCat.NUpleSimplicialSpace.Obj
      ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0, fun _ =>
      (StrSimplex.box (fun _ : Fin n => IntSimplex.unitFamily 0 0) x
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
          b.repr.symm.toLinearEquiv)).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The point with its standard framing, as an object of the symmetric monoidal `n`-fold
simplicial space of `n`-framed bordisms: the vertex of the level `(0, …, 0)` of the value at `⟨1⟩`
of the `Γ`-object of framed bordisms given by the open unit cube `(0, 1)^n`, embedded in
`ℝ^0 × ℝ^n` as the whole box spanned by the interval `[0, 1]` in each of the `n` directions, with
the framing that identifies each tangent space of the cube with `ℝ^n` by the coordinates.  The
cube stands for the manifold consisting of one point, thickened by its `n` normal directions, and
the framing by the coordinates for its standard `n`-framing; field theories are evaluated on this
object in the cobordism hypothesis.

See more: freed-cobordism-hypothesis p.2
See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: ayala-francis-cobordism-hypothesis p.5
Convention: in the model of Calaque and Scheimbauer the point, thickened by its n normal directions, is the open unit cube of ℝ^n in ℝ^0 × ℝ^n, with the interval 0 ≤ t ≤ 1 in every direction; the standard framing is the identity of ℝ^n. -/
noncomputable def PBordFrGamma.point (n : ℕ) :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0, fun _ =>
      (StrSimplex.box (fun _ : Fin n => IntSimplex.unitFamily 0 0) PUnit.unit
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end HigherBord
