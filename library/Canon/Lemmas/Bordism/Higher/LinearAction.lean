/-
Lemmas on the general linear group acting on framed bordisms and on framed field theories.
-/
import Canon.Bordism.Higher.LinearAction
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Lemmas on the general linear group acting on framed bordisms

The action of invertible matrices on framings extends the action of orthogonal matrices, it
does not change the underlying bordisms, and on the framed point it is computed on graphs: the
point with its framing changed by the matrix `g` is the unit cube whose framing is `g`, so that
different matrices give different objects. The action of the general linear group on framed
field theories, restricted along the inclusion of the orthogonal group, is the action of the
orthogonal group.

## Main results

* `HigherBord.StableStrTuple.reframe_orthogonalToGLHom`: changing framings by orthogonal
  matrices is rotating them.
* `HigherBord.PBordFrGamma.mem_reframe_point_graph`: the graph of the framing of the point with
  its framing changed by a matrix.
* `HigherBord.PBordFrGamma.reframe_point_injective`: the general linear group acts freely on
  the orbit of the point.
* `HigherBord.PBordFrGamma.scalarRestriction_orthogonalToGL`: the restriction of the action on
  framed field theories to the orthogonal group.
-/

open CategoryTheory MonoidalCategory Opposite Bundle

namespace HigherBord

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- The matrix of the image of an orthogonal matrix in the general linear group is the matrix
itself. -/
theorem coe_orthogonalToGLHom (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((orthogonalToGLHom n g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = g :=
  rfl

/-- The inclusion of the orthogonal group into the general linear group is injective. -/
theorem orthogonalToGLHom_injective (n : ℕ) : Function.Injective (orthogonalToGLHom n) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : Matrix.GeneralLinearGroup (Fin n) ℝ =>
    (a : Matrix (Fin n) (Fin n) ℝ)) h)

/-- On orthogonal matrices the automorphism of `ℝ^n` of an invertible matrix is the rotation. -/
theorem generalLinearEquiv_orthogonalToGLHom (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv (orthogonalToGLHom n g) v = orthogonalLinearEquiv g v :=
  rfl

/-- On a family of orthogonal matrices the family of automorphisms is the family of
rotations. -/
theorem reframeTotal_orthogonalToGLHom (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ) :
    reframeTotal (fun s => orthogonalToGLHom n (γ s)) = rotateTotal γ :=
  rfl

namespace StableStrTuple

/-- Changing the framings does not change the underlying bordisms. -/
theorem forget_reframe (γ : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.reframe γ).forget = p.forget :=
  forget_postcomp (isFibrewiseIso_reframeTotal γ) p

/-- Changing the framings by a simplex of orthogonal matrices is rotating them. -/
theorem reframe_orthogonalToGLHom (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.reframe ((orthogonalToGLHom n : C(Matrix.orthogonalGroup (Fin n) ℝ,
      Matrix.GeneralLinearGroup (Fin n) ℝ)).comp γ) = p.rotate γ :=
  rfl

end StableStrTuple

/-- The point with its framing changed by the invertible matrix `g` is the unit cube whose
framing is `g`: over each point of the open unit cube every vector `w` of `ℝ^n` is a tangent
vector, and the framing sends it to the product of `g` with `w`. -/
theorem PBordFrGamma.mem_reframe_point_graph (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g)
        (PBordFrGamma.point n)).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit,
          WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec z.1.2.2)⟩ := by
  constructor
  · rintro ⟨z', hz', rfl⟩
    rw [PBordFrGamma.mem_point_graph] at hz'
    obtain ⟨a, b, c, e⟩ := hz'
    refine ⟨a, b, c, ?_⟩
    show reframeTotal _ (_, z'.2) = _
    rw [e]
    rfl
  · rintro ⟨a, b, c, e⟩
    refine ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩),
      (PBordFrGamma.mem_point_graph n _).2 ⟨a, b, c, rfl⟩, Prod.ext rfl ?_⟩
    rw [e]
    rfl

/-- The general linear group acts freely on the orbit of the point: two invertible matrices
that change the framing of the point to the same object are equal. -/
theorem PBordFrGamma.reframe_point_injective (n : ℕ)
    {g h : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hgh : StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g)
        (PBordFrGamma.point n) =
      StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) h) (PBordFrGamma.point n)) :
    g = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)),
      ⟨PUnit.unit, WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single j 1))⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        n 0) ∈ (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g)
          (PBordFrGamma.point n)).1.2 0 :=
    (PBordFrGamma.mem_reframe_point_graph n g _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [hgh, PBordFrGamma.mem_reframe_point_graph] at hz
  have h4 := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => e.2 i) hz.2.2.2
  simpa using h4

/-- An invertible matrix other than the unit matrix changes the framing of the point to
another object. -/
theorem PBordFrGamma.reframe_point_ne (n : ℕ) {g : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hg : g ≠ 1) :
    StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g) (PBordFrGamma.point n) ≠
      PBordFrGamma.point n := fun h =>
  hg (PBordFrGamma.reframe_point_injective n
    (h.trans (StableStrTuple.reframe_one (PBordFrGamma.point n)).symm))

open HigherCat

/-- The map induced by the inclusion of the orthogonal group commutes with the inverses of
simplices. -/
theorem orthogonalToGL_invApp (n : ℕ) {c : SimplexCategoryᵒᵖ}
    (h : C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)) :
    (orthogonalToGL n).app c (invApp
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) h) =
      invApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        ((orthogonalToGL n).app c h) :=
  ContinuousMap.ext fun s => map_inv (orthogonalToGLHom n) (h s)

/-- A simplex of orthogonal matrices, regarded as a simplex of invertible matrices, acts on
the tuples of framed bordisms as the simplex of orthogonal matrices does. -/
theorem smulApp_orthogonalToGL (n d : ℕ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    {c : SimplexCategoryᵒᵖ}
    (h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (p : (((PBordFrGamma n d).obj m).obj K).obj c) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (((PBordFrGamma n d).obj m).obj K) ((orthogonalToGL n).app c h) p =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (((PBordFrGamma n d).obj m).obj K) h p :=
  rfl

/-- The action of the general linear group on the space of framed field theories, restricted
along the inclusion of the orthogonal group, is the action of the orthogonal group. -/
theorem PBordFrGamma.scalarRestriction_orthogonalToGL (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    Mod.scalarRestriction (orthogonalToGL n) (symmMonoidalFun (PBordFrGamma n n) C).core =
      PBordFrGamma.symmMonoidalFunModObj n C := by
  apply ModObj.ext
  refine NatTrans.ext (funext fun Δ => ?_)
  ext x
  refine Subtype.ext ?_
  funext k σ
  refine congrArg (· ≫ x.2.1 k σ) ?_
  refine NatTrans.ext (funext fun c => ?_)
  ext y
  refine Prod.ext ?_ rfl
  refine Prod.ext ?_ rfl
  change smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (((PBordFrGamma n n).obj σ.left.1).obj σ.left.2)
      (invApp _ ((SSet.yonedaEquiv.symm ((orthogonalToGL n).app Δ x.1)).app c y.2.2)) y.1.1 =
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrGamma n n).obj σ.left.1).obj σ.left.2)
      (invApp _ ((SSet.yonedaEquiv.symm x.1).app c y.2.2)) y.1.1
  have hA : (SSet.yonedaEquiv.symm ((orthogonalToGL n).app Δ x.1)).app c y.2.2 =
      (orthogonalToGL n).app c ((SSet.yonedaEquiv.symm x.1).app c y.2.2) :=
    congrArg (fun f => f.app c y.2.2) (SSet.yonedaEquiv_symm_comp x.1 (orthogonalToGL n)).symm
  exact (congrArg (fun g => smulApp
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (((PBordFrGamma n n).obj σ.left.1).obj σ.left.2) g y.1.1)
    ((congrArg (invApp _) hA).trans (orthogonalToGL_invApp n _).symm)).trans
    (smulApp_orthogonalToGL n n σ.left.1 σ.left.2 _ y.1.1)

end HigherBord
