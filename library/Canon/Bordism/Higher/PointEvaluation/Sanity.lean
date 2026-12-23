import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.FramedPoint.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.MonoidalFunAction.Sanity
import Canon.Lemmas.Bordism.Higher.Bend
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Bordism.Higher.StructuredFieldTheory.Sanity
import Canon.Topology.ClassifyingReduction.Sanity
import Canon.Topology.OrthonormalFrameBundle.Sanity

/-!
# Tests for the evaluation of field theories at the point

* Evaluation at the point is the component on the spaces of objects of the evaluation functor
  of symmetric monoidal functors at the point, and the evaluation functor passes through it up
  to homotopy: followed by the degeneracy map of the target to any level it is homotopic to the
  component of the evaluation functor at that level on the degenerate cells.
* A field theory given by a natural transformation takes at the point the value of the
  transformation on the point.  The identity field theory takes the value the point itself, so
  that evaluation at the points with different frames, or over different points of the base,
  are different maps; the two constant field theories with values in the truth values take
  their two values.
* Evaluation at the point is natural in the target.
* The framed case is the case of the trivial bundle over a point with its standard frame, and
  the value of a field theory at the point with the structure of a frame is the value at the
  point of its restriction along that frame, a framed field theory.
* The translate of a framed field theory by an orthogonal matrix `g` takes at the point the
  value of the field theory at the point with its framing changed by `g⁻¹`, and on the identity
  field theory this is another value than at the point when `g` is not the unit matrix.
* The values at the points with the structures of frames are equivariant for the orthogonal
  group, and frames joined by a path give values in one path component; for the Möbius bundle
  these include a frame and its opposite, the unoriented case.
* In dimension two the loop of rotations gives an edge from the value at the point to itself,
  the Serre automorphism, which for the identity field theory is not the constant edge.
* The point has a dual.  With values in a commutative monoid, a framed field theory of
  dimension one takes at the point and at the point with the opposite framing two values with
  sum `0`, by the framed bordism bent from the empty manifold to the two of them: the value at
  the point is invertible, and in the natural numbers, a target without duals, it is `0`, so
  that evaluation at the point is not onto the objects.  With the structure of a line bundle
  this pairs a frame with the opposite one, the two oriented points, and for the Möbius bundle,
  without orientations, it makes the value at a point its own inverse.
* Into the target with one object and only identities, evaluation at the point is an
  isomorphism of simplicial sets: there is one field theory, as there is one object.
* Evaluation at the point extends in one way to the framed field theories with values in a target
  of any universe, such as all vector spaces: they come from those with values in small targets.
-/

namespace HigherBord

namespace PointEvaluationSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Bundle
open HigherCat
open scoped MonObj

universe w

section Structured

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- Evaluation at the point with the structure of a frame is the evaluation on objects of
symmetric monoidal functors, the component at the multi-index `(0, …, 0)` of their evaluation
functor, for the bordisms with an `(X, E)`-structure as source, at that point. -/
theorem strEvalPoint_eq_evalObj (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordStrGamma.evalPoint x b C = symmMonoidalFun.evalObj C (PBordStrGamma.point x b) :=
  rfl

/-- The field theory given by a natural transformation `F` from the bordisms with an
`(X, E)`-structure to `C` takes at the point with the structure of a frame `b` the value of `F`
on that point. -/
theorem strEvalPoint_ofNatTrans (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (F : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ C) :
    (PBordStrGamma.evalPoint x b C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) (PBordStrGamma.point x b) :=
  MonoidalFunSanity.evalObj_ofNatTrans _ _

/-- The identity field theory, with values in the bordisms with an `(X, E)`-structure
themselves, takes at the point with the structure of a frame the value that point. -/
theorem strEvalPoint_ofNatTrans_id (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    (PBordStrGamma.evalPoint x b (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _)) = PBordStrGamma.point x b :=
  MonoidalFunSanity.evalObj_ofNatTrans _ _

/-- The frame matters: on the identity field theory, evaluation at the points with the
structures of two different frames of one fibre takes different values. -/
theorem strEvalPoint_id_injective (x : X) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      (PBordStrGamma.evalPoint x b (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _)) := by
  intro b c h
  refine FramedPointSanity.strPoint_injective x ?_
  exact (strEvalPoint_ofNatTrans_id x b).symm.trans (h.trans (strEvalPoint_ofNatTrans_id x c))

/-- The point of the base matters: on the identity field theory, evaluation at points with
structures over two different points of the base takes different values. -/
theorem strEvalPoint_id_ne_of_ne {x y : X} (hxy : x ≠ y) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (c : OrthonormalBasis (Fin n) ℝ (E y)) :
    (PBordStrGamma.evalPoint x b (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _)) ≠
      (PBordStrGamma.evalPoint y c (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _)) := fun h =>
  hxy (FramedPointSanity.strPoint_proj_injective
    ((strEvalPoint_ofNatTrans_id x b).symm.trans (h.trans (strEvalPoint_ofNatTrans_id y c))))

/-- Evaluation at the point with the structure of a frame is natural in the target: composing
the field theories with a natural transformation `G` from `C` to `C'` and evaluating is
evaluating and applying `G` to the value. -/
theorem postcomp_strEvalPoint (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (G : C ⟶ C') :
    (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
          (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C').core) ≫
        PBordStrGamma.evalPoint x b C' =
      PBordStrGamma.evalPoint x b C ≫ (G.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [strEvalPoint_eq_evalObj, strEvalPoint_eq_evalObj, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact MonoidalFunSanity.postcomp_evalAt G (op (zeroIndex n)) (PBordStrGamma.point x b)

/-- The value of a field theory `Z` at the point with the structure of a frame `b` is the
value at the point of the framed field theory obtained by restricting `Z` along the frame `b`:
the restriction of `Z` to the manifolds with the structure of `b`, evaluated at the point. -/
theorem evalPoint_restrictFrames {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj)
    (b : OrthonormalFrameB n E) :
    (PBordFrGamma.evalPoint n C).app (op ⦋0⦌)
        ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ b)) =
      (PBordStrGamma.evalPoint b.proj b.basis C).app (op ⦋0⦌) Z := by
  exact PBordStrGamma.evalObj_restrictFrames Z b

/-- The values at the points with the structures of frames depend equivariantly on the frame, as
in the maps `Hom_{O(n)}(X̃, C̃)` of the cobordism hypothesis: the value of a field theory `Z` at
the point with the structure of the frame `b` moved by an orthogonal matrix `g` is the value at
the point of the translate by `g` of the framed field theory that `Z` gives at `b`. -/
theorem strEvalPoint_smul_frame {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (b : OrthonormalFrameB n E) :
    (PBordStrGamma.evalPoint (g • b).proj (g • b).basis C).app (op ⦋0⦌) Z =
      (PBordFrGamma.evalPoint n C).app (op ⦋0⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) C).core (ContinuousMap.const _ g)
          ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ b))) := by
  have h := (isModHom_iff_smulApp _ _ _ _).1 (PBordStrGamma.isModHom_restrictFrames Z) (op ⦋0⦌)
    (ContinuousMap.const _ g) (ContinuousMap.const _ b)
  exact (evalPoint_restrictFrames Z (g • b)).symm.trans
    (congrArg ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌)) h)

/-- The values of a field theory at the points with the structures of two frames that a path of
frames joins lie in one path component of the objects of the target. -/
theorem π₀_mk_strEvalPoint_eq_of_joined {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj)
    {b b' : OrthonormalFrameB n E} (h : Joined b b') :
    SSet.π₀.mk ((PBordStrGamma.evalPoint b.proj b.basis C).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordStrGamma.evalPoint b'.proj b'.basis C).app (op ⦋0⦌) Z) := by
  obtain ⟨σ, rfl, rfl⟩ := (extSing.exists_edge_iff_joined b b').2 h
  have e := SSet.π₀.sound (SSet.Edge.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop
    (OrthonormalFrameB n E)) σ (extSing_δ_one_edge σ) (extSing_δ_zero_edge σ))
  have h1 := congrArg (SSet.mapπ₀ (PBordStrGamma.restrictFrames Z ≫ PBordFrGamma.evalPoint n C)) e
  have h2 := ((SSet.mapπ₀_mk (PBordStrGamma.restrictFrames Z ≫ PBordFrGamma.evalPoint n C) _).symm.trans
    h1).trans (SSet.mapπ₀_mk _ _)
  exact ((congrArg SSet.π₀.mk (evalPoint_restrictFrames Z _)).symm.trans h2).trans
    (congrArg SSet.π₀.mk (evalPoint_restrictFrames Z _))

end Structured

section Framed

/-- Evaluation of framed field theories at the point is the evaluation on objects of symmetric
monoidal functors, the component at the multi-index `(0, …, 0)` of their evaluation functor, for
the framed bordisms as source, at the point with its standard framing. -/
theorem evalPoint_eq_evalObj (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordFrGamma.evalPoint n C = symmMonoidalFun.evalObj C (PBordFrGamma.point n) :=
  rfl

/-- The framed case is the case of the trivial bundle over a point: evaluation of framed field
theories at the point is evaluation at the point with the structure of the standard frame of
`ℝ^n`. -/
theorem evalPoint_eq_strEvalPoint (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordFrGamma.evalPoint n C =
      PBordStrGamma.evalPoint (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit
        (EuclideanSpace.basisFun (Fin n) ℝ) C :=
  rfl

/-- The framed field theory given by a natural transformation `F` from the framed bordisms to
`C` takes at the point the value `F(∗)`. -/
theorem evalPoint_ofNatTrans (n : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (F : PBordFrGamma n n ⟶ C) :
    (PBordFrGamma.evalPoint n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) (PBordFrGamma.point n) :=
  MonoidalFunSanity.evalObj_ofNatTrans _ _

/-- The identity field theory, with values in the framed bordisms themselves, takes at the
point the value the point with its standard framing. -/
theorem evalPoint_ofNatTrans_id (n : ℕ) :
    (PBordFrGamma.evalPoint n (PBordFrGamma n n)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) = PBordFrGamma.point n :=
  MonoidalFunSanity.evalObj_ofNatTrans _ _

/-- The two constant field theories with values in the discrete space of the truth values take
at the point their two different values: evaluation at the point tells them apart. -/
theorem evalPoint_constTheory (n : ℕ) (b : Bool) :
    π₀DiscreteEquiv Bool (SSet.π₀.mk ((PBordFrGamma.evalPoint n (boolTarget n)).app (op ⦋0⦌)
      (PBordFrGamma.constTheory n b))) = b :=
  (congrArg (fun v => π₀DiscreteEquiv Bool (SSet.π₀.mk v))
    (evalPoint_ofNatTrans n _)).trans (π₀DiscreteEquiv_mk b)

/-- Evaluation at the point is natural in the target: composing the field theories with a
natural transformation `G` from `C` to `C'` and evaluating at the point is evaluating at the
point and applying `G` to the value. -/
theorem postcomp_evalPoint (n : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (G : C ⟶ C') :
    (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun (PBordFrGamma n n) C).core ⟶
          (symmMonoidalFun (PBordFrGamma n n) C').core) ≫ PBordFrGamma.evalPoint n C' =
      PBordFrGamma.evalPoint n C ≫ (G.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [evalPoint_eq_evalObj, evalPoint_eq_evalObj, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact MonoidalFunSanity.postcomp_evalAt G (op (zeroIndex n)) (PBordFrGamma.point n)

/-- The evaluation functor at the point passes through evaluation at the point: for every
multi-index `k`, evaluation at the point followed by the degeneracy map of `C⟨1⟩` to the level
`k` is homotopic to the degeneracy map of the field theories to the level `k` followed by the
component at `k` of the evaluation functor at the point.  When the field theories form an
essentially constant `n`-uple simplicial space, the evaluation functor is thus given up to
homotopy by this map with values in the degenerate cells of `C⟨1⟩`. -/
theorem evalPoint_map_toZero_homotopy (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ H : (symmMonoidalFun (PBordFrGamma n n) C).core ⊗ Δ[1] ⟶ (C.obj (1 : ℕ)).obj k,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H =
        PBordFrGamma.evalPoint n C ≫ (C.obj (1 : ℕ)).map (toZero k.unop).op ∧
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
        (symmMonoidalFun (PBordFrGamma n n) C).map (toZero k.unop).op ≫
          coherentNat.component (symmMonoidalFun.eval C (PBordFrGamma.point n)) k := by
  rw [evalPoint_eq_evalObj]
  exact MonoidalFunSanity.evalObj_map_toZero_homotopy C (PBordFrGamma.point n) k

/-- Evaluation at the point and the orthogonal group: the translate of a framed field theory
`Z` by an orthogonal matrix `g` takes at the point the value of `Z` at the point with its
framing changed by `g⁻¹`. -/
theorem evalPoint_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (PBordFrGamma.evalPoint n C).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) C).core (ContinuousMap.const _ g) Z) =
      (symmMonoidalFun.evalObj C
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (PBordFrGamma.point n))).app Δ Z := by
  rw [evalPoint_eq_evalObj]
  exact symmMonoidalFun.evalObj_smul
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (PBordFrGamma n n) C (ContinuousMap.const _ g) (PBordFrGamma.point n) Δ Z

/-- The framing of the point matters: for an orthogonal matrix `g` other than the unit matrix,
the translate of the identity field theory by `g` takes at the point another value than the
identity field theory. -/
theorem evalPoint_smul_id_ne (n : ℕ) {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ≠ 1) :
    (PBordFrGamma.evalPoint n (PBordFrGamma n n)).app (op ⦋0⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) (PBordFrGamma n n)).core
          (ContinuousMap.const _ g) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)))) ≠
      (PBordFrGamma.evalPoint n (PBordFrGamma n n)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) := by
  intro h
  have h1 := evalPoint_smul n (PBordFrGamma n n) g (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)))
  have h2 := MonoidalFunSanity.evalObj_ofNatTrans (𝟙 (PBordFrGamma n n))
    (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹) (PBordFrGamma.point n))
  exact PBordFrGamma.rotate_point_ne n (inv_ne_one.2 hg)
    (h2.symm.trans (h1.symm.trans (h.trans (evalPoint_ofNatTrans_id n))))

/-- For the target with one object and only identities, which has duals, evaluation at the
point is an isomorphism of simplicial sets, hence a weak homotopy equivalence: the field
theories with values in it form a point, as its objects do. -/
theorem isWeakEquivalence_evalPoint_point (n : ℕ) :
    IsWeakEquivalence (PBordFrGamma.evalPoint n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))) := by
  have : IsIso (PBordFrGamma.evalPoint n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (subsingleton_symmMonoidalFun_core_point _ q).elim a b, fun y => ?_⟩
    exact ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (PBordFrGamma.trivialTheory n),
      (subsingleton_stdSimplex_zero q).elim _ _⟩
  exact isWeakEquivalence_of_isIso _

/-! ### The unoriented line: a bundle that joins the two frames of a fibre -/

/-- An example with no preferred orientation: the Möbius bundle over the circle, whose frames
form the connected double cover.  For every field theory `Z` on the one-dimensional bordisms
with this structure, the value at the point with a frame and the value at the point with the
opposite frame lie in one path component of the objects of the target: the two orientations of
the point give isomorphic values, as for the self-dual objects that classify the theories
without orientations. -/
theorem π₀_mk_strEvalPoint_mobius {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1) C).Obj)
    (p : OrthonormalFrameB 1 MobiusLine) :
    SSet.π₀.mk ((PBordStrGamma.evalPoint p.proj p.basis C).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordStrGamma.evalPoint ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p).proj
        ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p).basis C).app (op ⦋0⦌) Z) := by
  obtain ⟨w, rfl⟩ := Bundle.FrameBundleSanity.surjective_rootFrame p
  refine π₀_mk_strEvalPoint_eq_of_joined Z ?_
  refine (Bundle.FrameBundleSanity.neg_one_smul_rootFrame w).symm ▸ ?_
  exact (PathConnectedSpace.joined w (-w)).map Bundle.FrameBundleSanity.continuous_rootFrame

/-! ### The bend: the value at the point has a dual -/

/-- With values in a commutative monoid, whose cells of every multi-index are the elements, a
symmetric monoidal functor gives a cell and each of its faces the same value. -/
theorem toElement_evalAt_map {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {M : Type}
    [AddCommMonoid M] {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    (x : ((A.obj (1 : ℕ)).obj k) _⦋0⦌)
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj) :
    gammaConst.toElement ((symmMonoidalFun.evalAt _ k'
        (((A.obj (1 : ℕ)).map f).app _ x)).app (op ⦋0⦌) Z) =
      gammaConst.toElement ((symmMonoidalFun.evalAt _ k x).app (op ⦋0⦌) Z) := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map
    (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)))
    (d := (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    (d' := (((1 : ℕ), k') : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    ((Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ).map f)
    (hasConstantPaths_discrete _) ⟨x, ULift.up (Quot.mk _ (toZero k.unop))⟩)
  have e4 : ∀ v : Fin 1 → M,
      ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map
        ((Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ).map f)).app
          (op ⦋0⦌) v = v := by
    intro v
    rw [symmMonoidalFun.uncurry_map_sectR]
    rfl
  have h' := congrArg gammaConst.toElement (h.trans (e4 _))
  refine Eq.trans (congrArg (fun v => gammaConst.toElement
    ((coherentNat.evalAt (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)))
      (((1 : ℕ), k') : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) v).app (op ⦋0⦌) Z))
    (Prod.ext ?_ ?_)) h'
  · exact congrArg (fun g => g.app (op ⦋0⦌) x) (symmMonoidalFun.uncurry_map_sectR A f).symm
  · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (funext fun _ => Subsingleton.elim _ _)

/-- The value at an empty tuple over any intervals of a symmetric monoidal functor from framed
bordisms to a commutative monoid is `0`. -/
theorem toElement_evalAt_empty {n : ℕ} {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of M))).Obj)
    (I : Fin n → IntSimplex 0 0) :
    gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of M))
      (op (zeroIndex n)) (StableStrTuple.empty (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 1 I)).app (op ⦋0⦌) Z) = 0 := by
  have key := MonoidalFunSanity.evalAt_map_apply (A := PBordFrGamma n n) SegalGamma.fromZero
    (op (zeroIndex n)) (hasConstantPaths_discrete _)
    (StableStrTuple.empty (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 I) Z
  exact (congrArg (fun q => gammaConst.toElement
      ((symmMonoidalFun.evalAt _ (op (zeroIndex n)) q).app (op ⦋0⦌) Z))
      (StableStrTuple.empty_gamma n I SegalGamma.fromZero.hom.toFun).symm).trans
    ((congrArg gammaConst.toElement key).trans (congrFun (gammaConst_map_fromZero _ _ _) 0))

/-- The point has a dual.  For a framed field theory `Z` of dimension one with values in a
commutative monoid, the sum of its values at the point and at the point with the opposite
framing is `0`: the bend is a bordism from the empty manifold to the two points, and a target
with only identity morphisms gives its two ends the same value. -/
theorem evalPoint_add_oppositeStrand {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    gammaConst.toElement
        ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z) +
      gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst 1).obj (AddCommMonCat.of M))
        PBordFrGamma.oppositeStrand).app (op ⦋0⦌) Z) = 0 := by
  let B := (gammaConst 1).obj (AddCommMonCat.of M)
  let val := fun (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj K) _⦋0⦌) =>
      gammaConst.toElement ((symmMonoidalFun.evalAt B K p).app (op ⦋0⦌) Z)
  have hu : ∀ q, gammaConst.toElement ((symmMonoidalFun.evalObj B q).app (op ⦋0⦌) Z) =
      val (op (zeroIndex 1)) q := fun q =>
    congrArg gammaConst.toElement (congrArg (fun f => f.app (op ⦋0⦌) Z)
      (MonoidalFunSanity.evalObj_eq_evalAt B q))
  have h := StructuredFieldTheorySanity.value_union
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) Z (op (zeroIndex 1))
    PBordFrGamma.bendEnds
  have e0 : (((PBordFrGamma 1 1).map (SegalGamma.segalMorphism 2 0)).app
      (op (zeroIndex 1))).app (op ⦋0⦌) PBordFrGamma.bendEnds = PBordFrGamma.point 1 := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show (⋃ β : Fin 2, ⋃ (_ : _), (![(PBordFrGamma.point 1).1.2 0,
      PBordFrGamma.oppositeStrand.1.2 0] β)) = _
    ext z
    simp [SegalGamma.segalMorphism]
  have e1 : (((PBordFrGamma 1 1).map (SegalGamma.segalMorphism 2 1)).app
      (op (zeroIndex 1))).app (op ⦋0⦌) PBordFrGamma.bendEnds =
      PBordFrGamma.oppositeStrand := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show (⋃ β : Fin 2, ⋃ (_ : _), (![(PBordFrGamma.point 1).1.2 0,
      PBordFrGamma.oppositeStrand.1.2 0] β)) = _
    ext z
    simp [SegalGamma.segalMorphism, Fin.exists_fin_two]
  have h0 := toElement_evalAt_map (bendVertex 0) PBordFrGamma.bend Z
  have h1 := toElement_evalAt_map (bendVertex 1) PBordFrGamma.bend Z
  rw [PBordFrGamma.bend_reindex_zero] at h0
  rw [PBordFrGamma.bend_reindex_one] at h1
  have he := toElement_evalAt_empty Z fun _ => IntSimplex.const 0 0 (-1) (-1 / 2) (by norm_num)
  refine (congrArg₂ (· + ·) ((hu _).trans (congrArg (val _) e0.symm))
    ((hu _).trans (congrArg (val _) e1.symm))).trans ?_
  exact h.symm.trans ((h1.trans h0.symm).trans he)

/-- With values in a commutative monoid, whose spaces of objects are discrete, a symmetric
monoidal functor gives the two ends of a path of objects the same value. -/
theorem toElement_evalObj_edge {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {M : Type}
    [AddCommMonoid M] (e : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋1⦌)
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj) (i j : Fin 2) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of M))
        (((A.obj (1 : ℕ)).obj (op (zeroIndex n))).δ i e)).app (op ⦋0⦌) Z) =
      gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of M))
        (((A.obj (1 : ℕ)).obj (op (zeroIndex n))).δ j e)).app (op ⦋0⦌) Z) := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  unfold coherentHom.evalAt
  refine congrArg gammaConst.toElement
    ((MonoidalFunSanity.component_app_eq_evalAt_app Z _ _).symm.trans
      (Eq.trans ?_ (MonoidalFunSanity.component_app_eq_evalAt_app Z _ _)))
  have h := fun k : Fin 2 => NatTrans.naturality_apply
    (coherentNat.component Z (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _))
    (SimplexCategory.δ k).op
    (⟨e, ULift.up (Quot.mk _ (toZero (zeroIndex n)))⟩ :
      ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))).obj
          (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _)) _⦋1⦌)
  exact (h i).trans (h j).symm

/-- The line with the opposite framing is joined to the point with the reversed framing by a
path, so that it takes the same value in a commutative monoid. -/
theorem toElement_oppositeStrand_eq {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst 1).obj (AddCommMonCat.of M))
        PBordFrGamma.oppositeStrand).app (op ⦋0⦌) Z) =
      gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst 1).obj (AddCommMonCat.of M))
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (-1))
          (PBordFrGamma.point 1))).app (op ⦋0⦌) Z) := by
  have h := toElement_evalObj_edge PBordFrGamma.slide Z 0 1
  rwa [PBordFrGamma.slide_δ_zero, PBordFrGamma.slide_δ_one] at h

/-- The dual of the point is the point with the reversed framing: the value at the point of a
framed field theory of dimension one with values in a commutative monoid and that of its
translate by the reflection of the line have the sum `0`. -/
theorem evalPoint_add_smul_neg_one {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    gammaConst.toElement
        ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z) +
      gammaConst.toElement
        ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌)
          (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
            (symmMonoidalFun (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of M))).core
            (ContinuousMap.const _ (-1)) Z)) = 0 := by
  refine Eq.trans (congrArg (_ + ·) ?_) (evalPoint_add_oppositeStrand Z)
  refine (congrArg gammaConst.toElement (evalPoint_smul 1 _ (-1) (op ⦋0⦌) Z)).trans ?_
  rw [show ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ))⁻¹ = -1 from
    inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, one_mul])]
  exact (toElement_oppositeStrand_eq Z).symm

/-- The value at the point is invertible in every commutative monoid. -/
theorem isAddUnit_evalPoint {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    IsAddUnit (gammaConst.toElement
      ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z)) :=
  IsAddUnit.of_add_eq_zero _ (evalPoint_add_oppositeStrand Z)

/-- A target without duals: in the natural numbers only `0` is invertible, so that no framed
field theory of dimension one takes the value `1` at the point, and evaluation at the point is
not onto the objects of this target. -/
theorem evalPoint_ne_one
    (Z : (symmMonoidalFun (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of ℕ))).Obj) :
    (PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of ℕ))).app (op ⦋0⦌) Z ≠
      gammaConst.ofElement 1 (op (zeroIndex 1)) 1 := fun h =>
  one_ne_zero ((congrArg gammaConst.toElement h).symm.trans
    (isAddUnit_iff_eq_zero.1 (isAddUnit_evalPoint Z)))

/-- The points with the structures of frames have duals as well, for every space `X` with a line
bundle `E`: for a field theory with values in a commutative monoid, the values at the points
with a frame and with the opposite frame have the sum `0`.  For a point with the trivial line,
the structure of the group `SO(1)`, these are the positively and the negatively oriented
point. -/
theorem strEvalPoint_add_neg_frame {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
    {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) (b : OrthonormalFrameB 1 E) :
    gammaConst.toElement ((PBordStrGamma.evalPoint b.proj b.basis
        ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z) +
      gammaConst.toElement ((PBordStrGamma.evalPoint ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • b).proj
        ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • b).basis
        ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z) = 0 := by
  rw [← evalPoint_restrictFrames Z b, strEvalPoint_smul_frame Z (-1) b]
  exact evalPoint_add_smul_neg_one _

/-- No preferred orientation makes the point its own dual, as for the group `O(1)`: on the
bordisms with the structure of the Möbius bundle the value at every point, in a commutative
monoid, is its own inverse. -/
theorem strEvalPoint_mobius_add_self {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) (p : OrthonormalFrameB 1 MobiusLine) :
    gammaConst.toElement ((PBordStrGamma.evalPoint p.proj p.basis
        ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z) +
      gammaConst.toElement ((PBordStrGamma.evalPoint p.proj p.basis
        ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z) = 0 := by
  have e := congrArg (π₀DiscreteEquiv (Fin 1 → M)) (π₀_mk_strEvalPoint_mobius Z p)
  erw [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at e
  exact (congrArg (_ + ·) (congrArg gammaConst.toElement e)).trans (strEvalPoint_add_neg_frame Z p)

/-! ### The loop of rotations: the Serre automorphism of the value at the point -/

/-- The loop of all rotations of the plane, as an edge of the singular simplices of the
orthogonal group. -/
noncomputable def rotationLoop : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 2) ℝ) :=
  ⟨fun s => Bundle.ClassifyingReductionSanity.rotation (Multiplicative.ofAdd (2 * Real.pi * s.1 1)),
    Bundle.ClassifyingReductionSanity.continuous_rotation.comp (continuous_ofAdd.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))⟩

/-- The loop of rotations begins and ends at the unit matrix. -/
theorem δ_rotationLoop (i : Fin 2) :
    SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 2) ℝ)) i rotationLoop = ContinuousMap.const _ 1 := by
  have h0 : rotationLoop (ExtSimplex.vertex 0) = 1 := by
    refine Eq.trans ?_ (map_one Bundle.ClassifyingReductionSanity.rotation)
    simp [rotationLoop, ExtSimplex.vertex]
  have h1 : rotationLoop (ExtSimplex.vertex 1) = 1 := by
    refine Subtype.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rotationLoop, Bundle.ClassifyingReductionSanity.rotation, ExtSimplex.vertex]
  fin_cases i
  · exact (extSing_δ_zero_edge rotationLoop).trans (congrArg (ContinuousMap.const _) h1)
  · exact (extSing_δ_one_edge rotationLoop).trans (congrArg (ContinuousMap.const _) h0)

/-- The loop of rotations acts on a framed field theory `Z` of dimension two, and evaluation at
the point makes of it an edge from `Z(∗)` to itself in the space of objects of the target: the
Serre automorphism of the value. -/
theorem δ_evalPoint_rotationLoop (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (Z : (symmMonoidalFun (PBordFrGamma 2 2) C).core _⦋0⦌) (i : Fin 2) :
    (C.obj (1 : ℕ)).core.δ i ((PBordFrGamma.evalPoint 2 C).app (op ⦋1⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))
          (symmMonoidalFun (PBordFrGamma 2 2) C).core rotationLoop
          ((symmMonoidalFun (PBordFrGamma 2 2) C).core.σ 0 Z))) =
      (PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z := by
  refine (NatTrans.naturality_apply (PBordFrGamma.evalPoint 2 C) _ _).symm.trans
    (congrArg _ ?_)
  fin_cases i
  · exact MonoidalFunActionSanity.loop_smul_degenerate_δ_zero 2 C _ (δ_rotationLoop 0) Z
  · exact MonoidalFunActionSanity.loop_smul_degenerate_δ_one 2 C _ (δ_rotationLoop 1) Z

/-- The Serre automorphism of the point is not trivial as an edge: for the identity field
theory it is the family of points whose framing makes a full turn, which is not the constant
family. -/
theorem evalPoint_rotationLoop_id_ne :
    (PBordFrGamma.evalPoint 2 (PBordFrGamma 2 2)).app (op ⦋1⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))
          (symmMonoidalFun (PBordFrGamma 2 2) (PBordFrGamma 2 2)).core rotationLoop
          ((symmMonoidalFun (PBordFrGamma 2 2) (PBordFrGamma 2 2)).core.map
            ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op
            (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 2 2))))) ≠
      (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (zeroIndex 2))).map
        ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op (PBordFrGamma.point 2) := by
  intro h
  have h1 := (MonoidalFunActionSanity.evalObj_point_smul_ofNatTrans 2 (PBordFrGamma 2 2) (𝟙 _)
    (op ⦋1⦌) rotationLoop).symm.trans h
  let s : ExtSimplex 1 := ⟨![1 / 2, 1 / 2], by simp [Fin.sum_univ_two]; norm_num⟩
  let z : GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      2 1 := (((0, fun _ => 1 / 2, s), (0, Pi.single 0 1)),
      ⟨PUnit.unit, WithLp.toLp 2 (Pi.single 0 1)⟩)
  have hmap : ∀ q : GraphInf (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 1,
      q ∈ ((((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (zeroIndex 2))).map
        ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op (PBordFrGamma.point 2)).1.2 0 ↔
      q.1.1.1 = 0 ∧ (∀ i, 0 < q.1.1.2.1 i ∧ q.1.1.2.1 i < 1) ∧ q.1.2.1 = 0 ∧
        q.2 = ⟨PUnit.unit, WithLp.toLp 2 q.1.2.2⟩ :=
    fun q => PBordFrGamma.mem_point_graph 2 _
  have hz := (hmap z).2 ⟨rfl, fun _ => by norm_num [z], rfl, rfl⟩
  rw [← h1] at hz
  obtain ⟨z', hz', he⟩ := hz
  obtain ⟨-, -, -, e⟩ := (hmap z').1 hz'
  obtain ⟨⟨⟨x, t, u⟩, w⟩, v⟩ := z'
  obtain rfl : u = s := congrArg (fun q => q.1.1.2.2) he
  obtain rfl : w = (0, Pi.single 0 1) := congrArg (fun q => q.1.2) he
  obtain rfl : v = ⟨PUnit.unit, WithLp.toLp 2 (Pi.single 0 1)⟩ := e
  have h4 : ((((rotationLoop s)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).mulVec (Pi.single 0 1)) 0 = (Pi.single 0 1 : Fin 2 → ℝ) 0 :=
    congrArg (fun q => q.2.2 0) he
  have h5 : ((rotationLoop s : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
    simp [rotationLoop, s, Bundle.ClassifyingReductionSanity.rotation]
    ring_nf
    exact Real.cos_pi
  simp [Matrix.mulVec_single, Matrix.star_apply, h5] at h4
  norm_num at h4

/-- Nothing is lost for a target `C` in a larger universe, such as all vector spaces: evaluation at
the point extends in exactly one way to the framed field theories with values in `C` that agrees
with evaluation at the point of those with values in a small target `B` along every map `j` from
`B` to `C`. -/
theorem existsUnique_evalPoint_anyUniverse (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ∃! ev : (symmMonoidalFun (SmallTarget.lift.{w} (PBordFrGamma n n)) C).core ⟶
        (C.obj (1 : ℕ)).core,
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : SmallTarget.lift.{w} B ⟶ C)
        (Δ : SimplexCategoryᵒᵖ) (Y : (symmMonoidalFun (PBordFrGamma n n) B).core.obj Δ),
        ev.app Δ (SmallTarget.theory j Y) =
          ((j.app (1 : ℕ)).app (op (zeroIndex n))).app Δ
            (ULift.up ((PBordFrGamma.evalPoint n B).app Δ Y)) := by
  refine ⟨symmMonoidalFun.evalObj C (A := SmallTarget.lift.{w} (PBordFrGamma n n))
    (ULift.up (PBordFrGamma.point n)),
      fun B j Δ Y => SmallTarget.evalObj_theory j (PBordFrGamma.point n) Y, fun ev h => ?_⟩
  ext Δ Z
  obtain ⟨B, j, Y, rfl⟩ := SmallTarget.exists_theory_eq Z
  exact (h B j Δ Y).trans (SmallTarget.evalObj_theory j (PBordFrGamma.point n) Y).symm

end Framed

end PointEvaluationSanity

end HigherBord
