import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Tests for the evaluation of field theories on the points with a frame

* The value of a simplex of field theories at a constant frame, evaluated at the point, is its
  value at the point with the structure of that frame, in every dimension.
* On one field theory the map is the restriction of the theory along the frames.
* At the standard frame of the trivial bundle over a point a framed field theory is recovered,
  in every dimension, and the map is then a bijection in every dimension, so that the
  `(X, E)`-case contains the framed one; the two constant theories with values in the truth
  values go to different equivariant maps.
* The identity field theory has different values at different frames of one fibre and at frames
  over different points, so its image is not a constant map; and the value at a rotated frame
  is the translate of the value.
* For the target with one object and only identities, which has duals, the map is a weak
  equivalence.
* An abelian group with only identity morphisms is a symmetric monoidal complete `(∞, n)`-category
  with duals.  For such targets a one-dimensional theory on bordisms with the structure of a line
  bundle takes inverse, that is dual, values at the two frames of a line, and for the Möbius
  bundle, which has no orientation, its value at every frame is self-dual.
* In dimension zero the image of the theory that counts points has the prescribed value at every
  frame of every bundle of rank zero.
-/

namespace HigherBord

namespace FrameEvaluationSanity

open CategoryTheory Simplicial Opposite MonoidalCategory Bundle
open HigherCat

section General

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The value at a constant frame, evaluated at the point, is the value at the point with the
structure of the frame, for every simplex of field theories. -/
theorem evalPoint_evalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k) :
    (PBordFrGamma.evalPoint n C).app k
        (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
          (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
            (Bundle.orthonormalFrameBundle n E).TotalSpace))) =
      (PBordStrGamma.evalPoint x b C).app k T := by
  let s : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)) _⦋0⦌ :=
    ContinuousMap.const _ (Bundle.TotalSpace.mk x b)
  have hβ : (SSet.yonedaEquiv.symm
      ((ContinuousMap.const _ (Bundle.TotalSpace.mk x b) :
        C(ExtSimplex k.unop.len, OrthonormalFrameB n E)) :
        (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj k) :
      SSet.stdSimplex.obj k.unop ⟶ _) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans rfl
  change (PBordFrGamma.evalPoint n C).app k ((symmMonoidalFun.pair (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) C).app k
    ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map (𝟙 k) T,
      _)) = _
  rw [Functor.map_id_apply, PointEvaluationSanity.evalPoint_eq_evalObj,
    PointEvaluationSanity.strEvalPoint_eq_evalObj, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  refine congrArg SSet.yonedaEquiv ?_
  refine (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β T.1)) hβ).trans ?_
  refine (CoherentFamily.evalAt_pair_const _ s _ _ T.1).trans ?_
  exact congrArg (fun p => CoherentFamily.evalAt _ p T.1)
    (Prod.ext (StableStrTuple.frame_point (Bundle.TotalSpace.mk x b)) rfl)

/-- On one field theory `Z` the map is the restriction of `Z` along the frames, at every
simplicial operator and every family of frames. -/
theorem evalFrames_vertex (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj)
    (c : SimplexCategoryᵒᵖ) (θ : op ⦋0⦌ ⟶ c)
    (β : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace).obj c) :
    ((PBordStrGamma.evalFrames n E C).app (op ⦋0⦌) Z).1.app c θ β =
      (PBordStrGamma.restrictFrames Z).app c β := by
  obtain rfl : θ = (c.unop.const ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  rfl

/-- The value at a rotated family of frames is the translate of the value. -/
theorem evalFrames_smul (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k c : SimplexCategoryᵒᵖ)
    (θ : k ⟶ c)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (β : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace).obj c) :
    ((PBordStrGamma.evalFrames n E C).app k T).1.app c θ (smulApp _ _ g β) =
      smulApp _ _ g (((PBordStrGamma.evalFrames n E C).app k T).1.app c θ β) :=
  ((PBordStrGamma.evalFrames n E C).app k T).2 c θ g β

/-- The identity field theory, evaluated at frames of one fibre, tells the frames apart. -/
theorem evalFrames_id_injective (x : X) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      ((PBordStrGamma.evalFrames n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).1.app (op ⦋0⦌) (𝟙 _)
        (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
          (Bundle.orthonormalFrameBundle n E).TotalSpace)) := by
  intro b b' h
  refine PointEvaluationSanity.strEvalPoint_id_injective x ?_
  exact (evalPoint_evalFrames _ x b _ _).symm.trans ((congrArg
    ((PBordFrGamma.evalPoint n (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app (op ⦋0⦌))
      h).trans (evalPoint_evalFrames _ x b' _ _))

/-- The identity field theory tells the frames over different points apart. -/
theorem evalFrames_id_ne_of_ne {x y : X} (hxy : x ≠ y) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (b' : OrthonormalBasis (Fin n) ℝ (E y)) :
    ((PBordStrGamma.evalFrames n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).1.app (op ⦋0⦌) (𝟙 _)
        (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
          (Bundle.orthonormalFrameBundle n E).TotalSpace)) ≠
      ((PBordStrGamma.evalFrames n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).1.app (op ⦋0⦌) (𝟙 _)
        (ContinuousMap.const _ (Bundle.TotalSpace.mk y b' :
          (Bundle.orthonormalFrameBundle n E).TotalSpace)) := fun h =>
  PointEvaluationSanity.strEvalPoint_id_ne_of_ne hxy b b'
    ((evalPoint_evalFrames _ x b _ _).symm.trans ((congrArg
      ((PBordFrGamma.evalPoint n (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app (op ⦋0⦌))
        h).trans (evalPoint_evalFrames _ y b' _ _)))

/-- For the target with one object and only identities the space of field theories and the
space of equivariant maps from the frames are both a point, and the map between them is a weak
equivalence. -/
theorem isWeakEquivalence_evalFrames_point :
    IsWeakEquivalence (PBordStrGamma.evalFrames n E ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))) := by
  have : IsIso (PBordStrGamma.evalFrames n E ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (subsingleton_symmMonoidalFun_core_point _ q).elim a b, fun y => ?_⟩
    refine ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op
      (PBordStrGamma.trivialTheory E), Subtype.ext (Functor.HomObj.ext
        (funext fun c => funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => ?_))⟩
    exact (subsingleton_symmMonoidalFun_core_point (PBordFrGamma n n) c).elim _ _
  exact isWeakEquivalence_of_isIso _

end General

section Trivial

/-- At the standard frame of the trivial bundle over a point a framed field theory is
recovered, read as a field theory with that structure. -/
theorem evalFrames_standardFrame (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).Obj) :
    ((PBordStrGamma.evalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app
          (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) (ContinuousMap.const _ (standardFrame n)) = Z :=
  (evalFrames_vertex C Z _ _ _).trans (PBordStrGamma.restrictFrames_app_standardFrame Z)

/-- The framed case: at the standard frame every simplex of framed field theories is recovered. -/
theorem evalFrames_app_standardFrame (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n) C).core.obj k) :
    ((PBordStrGamma.evalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      C).app k T).1.app k (𝟙 k) (ContinuousMap.const _ (standardFrame n)) = T := by
  change (symmMonoidalFun.pair
      (PBordFrGamma.frame (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
      (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
      C).app k ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n) C).core.map (𝟙 k) T, _) = T
  rw [Functor.map_id_apply]
  exact symmMonoidalFun.pair_app_of_id
      (PBordFrGamma.frame (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
      (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
      C (ContinuousMap.const _ (standardFrame n))
      (fun _ _ _ x => StableStrTuple.frame_standardFrame x) k T

/-- For the trivial bundle over a point the map is injective in every dimension. -/
theorem evalFrames_injective (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective
      ((PBordStrGamma.evalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app k) :=
  fun T T' e => (evalFrames_app_standardFrame n C k T).symm.trans ((congrArg (fun a => a.1.app k
    (𝟙 k) (ContinuousMap.const _ (standardFrame n))) e).trans
      (evalFrames_app_standardFrame n C k T'))

/-- An equivariant family of maps from the frames of the trivial bundle over a point is
determined by its value at the standard frame, the orthogonal group being transitive on the
frames, continuously. -/
theorem value_standardFrame_injective (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective fun a : (equivariantHom
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.orthonormalFrameBundle n
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))).TotalSpace)
        (symmMonoidalFun (PBordFrGamma n n) C).core).obj k =>
      a.1.app k (𝟙 k) (ContinuousMap.const _ (standardFrame n)) := by
  intro a a' h
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ =>
    ConcreteCategory.hom_ext _ _ fun β => ?_))
  let β' : C(ExtSimplex c.unop.len,
      OrthonormalFrameB n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) := β
  let F : C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) :=
    ⟨fun s => frameMatrix (V := EuclideanSpace ℝ (Fin n)) (standardFrame.{0} n).basis
      (β' s).basis, by
      refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun i => ?_) _
      have hj : Continuous fun s => ((β' s).basis j : EuclideanSpace ℝ (Fin n)) :=
        (continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
          (EuclideanSpace ℝ (Fin n))).continuous).comp
            ((OrthonormalFrameB.continuous_basis_apply j).comp β'.continuous)
      exact continuous_const.inner hj⟩
  have hF : β = smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))).TotalSpace)
      F (ContinuousMap.const _ (standardFrame n)) :=
    ContinuousMap.ext fun s => Bundle.TotalSpace.ext rfl (heq_of_eq
      (rotateBasis_frameMatrix (V := EuclideanSpace ℝ (Fin n)) (standardFrame.{0} n).basis
        (β' s).basis).symm)
  have key : ∀ b : (equivariantHom
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.orthonormalFrameBundle n
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))).TotalSpace)
        (symmMonoidalFun (PBordFrGamma n n) C).core).obj k,
      b.1.app c θ (ContinuousMap.const _ (standardFrame n)) =
        (symmMonoidalFun (PBordFrGamma n n) C).core.map θ
          (b.1.app k (𝟙 k) (ContinuousMap.const _ (standardFrame n))) := fun b =>
    (congrArg (fun φ => b.1.app c φ (ContinuousMap.const _ (standardFrame n)))
      (Category.id_comp θ).symm).trans
      (congrArg (fun f => f (ContinuousMap.const _ (standardFrame n))) (b.1.naturality θ (𝟙 k)))
  rw [hF]
  exact (a.2 c θ F _).trans ((congrArg (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.orthogonalGroup (Fin n) ℝ)) (symmMonoidalFun (PBordFrGamma n n) C).core F)
      ((key a).trans ((congrArg
    (fun z => (symmMonoidalFun (PBordFrGamma n n) C).core.map θ z) h).trans (key a').symm))).trans
      (a'.2 c θ F _).symm)

/-- In the framed case, the trivial bundle over a point, the map is a bijection in every
dimension, inverse to evaluation at the standard frame: the equivariant maps from the frames
are the framed field theories. -/
theorem evalFrames_bijective (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((PBordStrGamma.evalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app k) :=
  ⟨evalFrames_injective n C k, fun a =>
    ⟨a.1.app k (𝟙 k) (ContinuousMap.const _ (standardFrame n)),
      value_standardFrame_injective n C k (evalFrames_app_standardFrame n C k _)⟩⟩

/-- The two constant theories with values in the truth values have different images. -/
theorem evalFrames_constTheory_ne (n : ℕ) :
    (PBordStrGamma.evalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (boolTarget n)).app (op ⦋0⦌) (PBordFrGamma.constTheory n true) ≠
      (PBordStrGamma.evalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (boolTarget n)).app (op ⦋0⦌) (PBordFrGamma.constTheory n false) := by
  intro h
  have e : PBordFrGamma.constTheory n true = PBordFrGamma.constTheory n false :=
    (evalFrames_standardFrame n _ _).symm.trans ((congrArg (fun a => a.1.app (op ⦋0⦌) (𝟙 _)
      (ContinuousMap.const _ (standardFrame n))) h).trans (evalFrames_standardFrame n _ _))
  exact Bool.noConfusion (PBordFrGamma.π₀_mk_constTheory_injective n (congrArg SSet.π₀.mk e))

end Trivial

section Duals

/-- An abelian group with only identity morphisms is a symmetric monoidal complete
`(∞, n)`-category with duals, a target of the kind that the source speaks of, in every
dimension. -/
theorem isSymmetricMonoidalComplete_and_hasDuals_group (n : ℕ) (A : Type) [AddCommGroup A] :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of A)) ∧
      HasDuals ((gammaConst n).obj (AddCommMonCat.of A)) :=
  ⟨StructuredFieldTheorySanity.isSymmetricMonoidalComplete_target n A,
    (hasDuals_monoidGamma_iff A n).2 fun x => AddGroup.isAddUnit x⟩

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E] {A : Type} [AddCommGroup A]

/-- Example 2.4.12 of the source, in a group: at a frame of a line and at the opposite frame,
which are the positive and the negative point when the line is oriented, the image of a field
theory takes at the point two mutually dual values, here inverse elements. -/
theorem evalFrames_neg_frame_eq_neg
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) (b : OrthonormalFrameB 1 E) :
    gammaConst.toElement ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app
        (op ⦋0⦌) (((PBordStrGamma.evalFrames 1 E ((gammaConst 1).obj (AddCommMonCat.of A))).app
          (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
            (ContinuousMap.const _ ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • b :
              (Bundle.orthonormalFrameBundle 1 E).TotalSpace)))) =
      -gammaConst.toElement ((PBordFrGamma.evalPoint 1
        ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
          (((PBordStrGamma.evalFrames 1 E ((gammaConst 1).obj (AddCommMonCat.of A))).app
            (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
              (ContinuousMap.const _ (b : (Bundle.orthonormalFrameBundle 1 E).TotalSpace)))) := by
  refine eq_neg_of_add_eq_zero_right ?_
  refine Eq.trans (congrArg₂ (· + ·) (congrArg gammaConst.toElement ?_)
    (congrArg gammaConst.toElement ?_)) (PointEvaluationSanity.strEvalPoint_add_neg_frame Z b)
  · exact evalPoint_evalFrames _ b.proj b.basis (op ⦋0⦌) Z
  · exact evalPoint_evalFrames _ ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • b).proj
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • b).basis (op ⦋0⦌) Z

/-- Example 2.4.28 of the source, in a group: on the bordisms with the structure of the Möbius
line, which has no orientation, the image of a field theory takes at every frame a value at the
point that is its own dual, an element equal to its inverse. -/
theorem evalFrames_mobius_self_dual
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) (p : OrthonormalFrameB 1 MobiusLine) :
    gammaConst.toElement ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app
        (op ⦋0⦌) (((PBordStrGamma.evalFrames 1 MobiusLine
          ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
            (ContinuousMap.const _
              (p : (Bundle.orthonormalFrameBundle 1 MobiusLine).TotalSpace)))) =
      -gammaConst.toElement ((PBordFrGamma.evalPoint 1
        ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
          (((PBordStrGamma.evalFrames 1 MobiusLine
            ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
              (ContinuousMap.const _
                (p : (Bundle.orthonormalFrameBundle 1 MobiusLine).TotalSpace)))) := by
  refine eq_neg_of_add_eq_zero_left ?_
  exact (congrArg (fun v => gammaConst.toElement v + gammaConst.toElement v)
    (evalPoint_evalFrames _ p.proj p.basis (op ⦋0⦌) Z)).trans
      (PointEvaluationSanity.strEvalPoint_mobius_add_self Z p)

/-- On the Möbius line, with any target, the values at the point of the image of a field theory
at a frame and at the opposite frame lie in one component: the homotopy fixed point of the
involution that an unoriented theory gives. -/
theorem π₀_mk_evalFrames_mobius (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1) C).Obj)
    (p : OrthonormalFrameB 1 MobiusLine) :
    SSet.π₀.mk ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌)
        (((PBordStrGamma.evalFrames 1 MobiusLine C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
          (ContinuousMap.const _ (p : (Bundle.orthonormalFrameBundle 1 MobiusLine).TotalSpace)))) =
      SSet.π₀.mk ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌)
        (((PBordStrGamma.evalFrames 1 MobiusLine C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
          (ContinuousMap.const _ ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p :
            (Bundle.orthonormalFrameBundle 1 MobiusLine).TotalSpace)))) :=
  (congrArg SSet.π₀.mk (evalPoint_evalFrames C p.proj p.basis (op ⦋0⦌) Z)).trans
    ((PointEvaluationSanity.π₀_mk_strEvalPoint_mobius Z p).trans
      (congrArg SSet.π₀.mk (evalPoint_evalFrames C
        ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p).proj
        ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p).basis (op ⦋0⦌) Z)).symm)

/-- In dimension zero the structures are maps to the space `X`, and for every element `c` of a
group there is a field theory whose image has the value `c` at every frame, that is over every
point of `X`. -/
theorem exists_evalFrames_eq_count {X : Type} [TopologicalSpace X] (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 0)) E] {A : Type} [AddCommGroup A]
    (c : A) :
    ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 0)) E 0 0)
        ((gammaConst 0).obj (AddCommMonCat.of A))).Obj,
      ∀ (x : X) (b : OrthonormalBasis (Fin 0) ℝ (E x)),
        gammaConst.toElement ((PBordFrGamma.evalPoint 0
          ((gammaConst 0).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
            (((PBordStrGamma.evalFrames 0 E ((gammaConst 0).obj (AddCommMonCat.of A))).app
              (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                (Bundle.orthonormalFrameBundle 0 E).TotalSpace)))) = c := by
  refine ⟨symmMonoidalFun.ofNatTrans (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0)) E c),
    fun x b => ?_⟩
  refine ((congrArg gammaConst.toElement ((evalPoint_evalFrames _ x b (op ⦋0⦌) _).trans
    (PointEvaluationSanity.strEvalPoint_ofNatTrans x b _)))).trans ?_
  change (GraphInf.vertexPoints ((PBordStrGamma.point x b).1.2 0)).ncard • c = c
  have h : GraphInf.vertexPoints ((PBordStrGamma.point x b).1.2 0) =
      {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      obtain ⟨h1, -⟩ := (PBordStrGamma.mem_point_graph x b z).1 hz
      exact Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) hy)
    · rintro rfl
      exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩),
        (PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, fun i => i.elim0, rfl, by simp⟩, rfl⟩, rfl⟩
  rw [h, Set.ncard_singleton, one_smul]

/-- In dimension zero, for a nonempty space, the images of the theories counting with the
integers `1` and `2` differ: the map is not constant on a target with duals. -/
theorem exists_evalFrames_ne {X : Type} [TopologicalSpace X] (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 0)) E] (x : X)
    (b : OrthonormalBasis (Fin 0) ℝ (E x)) :
    ∃ Z Z' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 0)) E 0 0)
        ((gammaConst 0).obj (AddCommMonCat.of ℤ))).Obj,
      (PBordStrGamma.evalFrames 0 E ((gammaConst 0).obj (AddCommMonCat.of ℤ))).app (op ⦋0⦌) Z ≠
        (PBordStrGamma.evalFrames 0 E ((gammaConst 0).obj (AddCommMonCat.of ℤ))).app (op ⦋0⦌) Z' := by
  obtain ⟨Z, hZ⟩ := exists_evalFrames_eq_count E (1 : ℤ)
  obtain ⟨Z', hZ'⟩ := exists_evalFrames_eq_count E (2 : ℤ)
  refine ⟨Z, Z', fun h => ?_⟩
  have h1 := hZ x b
  rw [h, hZ' x b] at h1
  exact absurd h1 (by decide)

end Duals

end FrameEvaluationSanity

end HigherBord
