import Canon.CobordismLurie.FunctorMaps
import Canon.CobordismLurie.LiftedFramed.Sanity
import Canon.CobordismLurie.LiftedTangential
import Canon.Lemmas.Bordism.Higher.FrameRestriction

/-!
# Tests for restriction along frames for targets in any universe

* The value of a restricted theory at a constant frame, evaluated at the framed point, is the
  value at the image of the point with the structure of that frame; at the standard frame a framed
  theory is recovered; the identity theory tells the frames over a point apart.
* A matrix moves the value at the point to that at the point rotated by its inverse, and every
  matrix other than the unit moves the identity theory; a simplex of matrices does so pointwise,
  and for a matrix that is not an involution the inverse cannot be replaced by the matrix itself.
* In dimension one the reflection gives the value at the oppositely framed point and is an
  involution (Example 2.4.12). A map of bundles that is a fibrewise isometry carries the
  structure of a frame to that of the image frame (Remark 2.4.20).
* Restricted to the bordisms bounded over whole extended simplices, the action and the restriction
  along frames are the lifted ones, which in the lowest universe are the small ones.
* Restriction along frames is natural in the target, and for the one-point target it is a weak
  equivalence.  The completion that it is read on is unique up to weak equivalence, and the
  presentation before completion gives the same map.
-/

namespace CobordismLurie.LiftedTangentialSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

universe w

/-- The lift of the inclusion among the fibrewise bounded bordisms. -/
noncomputable abbrev liftIncl {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (t : A ⟶ A') : liftGamma.{w} A ⟶ liftGamma.{w} A' :=
  Functor.whiskerRight t ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})

section Action

variable {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The translate of a theory by a matrix `g` takes at the framed point the value of the theory
at the point with its framing changed by `g⁻¹`. -/
theorem eval_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj Δ) :
    letI := liftedFibFramedAction n C
    (liftedEvalFibPoint _ C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrFibGamma n n)) C
        (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
          (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
            (HigherBord.PBordFrGamma.point n))))).app Δ Z :=
  (symmMonoidalFun.evalObj_smul
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrFibGamma n n)) C (ULift.up (ContinuousMap.const _ g))
    (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
      (HigherBord.PBordFrGamma.point n))) Δ Z).trans
    (congrArg (fun x => (symmMonoidalFun.evalObj
      (A := liftGamma.{w} (PBordFrFibGamma n n)) C (ULift.up x)).app Δ Z) (Subtype.ext rfl))

/-- On every fibrewise bounded cell of every shape, and for every theory, the translate by a
matrix `g` takes the value of the theory at the cell with its framing rotated by `g⁻¹`. -/
theorem evalAt_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrFibGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj Δ) :
    letI := liftedFibFramedAction n C
    (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrFibGamma n n)) C K (ULift.up p)).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrFibGamma n n)) C K
        (ULift.up (FibStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹) p))).app Δ Z :=
  symmMonoidalFun.evalAt_smul
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrFibGamma n n)) C (ULift.up (ContinuousMap.const _ g)) K (ULift.up p) Δ Z

/-- Every matrix other than the unit moves the value at the point of the identity theory. -/
theorem eval_smul_id_ne {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ≠ 1) :
    letI := liftedFibFramedAction n (liftGamma.{w} (PBordFrFibGamma n n))
    (liftedEvalFibPoint _
          (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))) _
          (ULift.up (ContinuousMap.const _ g)) (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠
      (liftedEvalFibPoint _
            (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 _)) := by
  intro h
  have h' := (eval_smul (liftGamma.{w} (PBordFrFibGamma n n)) g (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 _))).symm.trans h
  exact HigherBord.PBordFrGamma.rotate_point_ne n (inv_ne_one.2 hg) (Subtype.ext (congrArg
    (fun z => z.1) (congrArg ULift.down ((MonoidalFunSanity.evalObj_ofNatTrans _ _).symm.trans
      (h'.trans (MonoidalFunSanity.evalObj_ofNatTrans _ _)))) :))

/-- The translate of a strict theory `F` by a simplex `γ` of matrices takes at the framed point
the value of `F` at the point rotated pointwise by `γ⁻¹`, in every simplicial degree. -/
theorem eval_smul_ofNatTrans (F : liftGamma.{w} (PBordFrFibGamma n n) ⟶ C)
    (Δ : SimplexCategoryᵒᵖ)
    (γ : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))).obj Δ) :
    letI := liftedFibFramedAction n C
    (liftedEvalFibPoint _ C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ γ
          ((symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.map
            (Δ.unop.const ⦋0⦌ 0).op (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (invApp _ γ)
          ((((liftGamma.{w} (PBordFrFibGamma n n)).obj (1 : ℕ)).obj (op (zeroIndex n))).map
            (Δ.unop.const ⦋0⦌ 0).op
            (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
              (HigherBord.PBordFrGamma.point n))))) :=
  symmMonoidalFun.evalObj_smul_ofNatTrans
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrFibGamma n n)) C F _ Δ γ

/-- A matrix that is not an involution does not send the identity theory to one whose value is
the point rotated by the matrix itself: the translate uses the inverse. -/
theorem eval_smul_id_ne_rotate {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g * g ≠ 1) :
    letI := liftedFibFramedAction n (liftGamma.{w} (PBordFrFibGamma n n))
    (liftedEvalFibPoint _
          (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))) _
          (ULift.up (ContinuousMap.const _ g)) (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠
      ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g)
          (HigherBord.PBordFrGamma.point n))) := by
  intro h
  have h' := (eval_smul (liftGamma.{w} (PBordFrFibGamma n n)) g (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 _))).symm.trans h
  exact hg (inv_eq_iff_mul_eq_one.1 (HigherBord.PBordFrGamma.rotate_point_injective n
    (Subtype.ext (congrArg (fun z => z.1)
      (congrArg ULift.down ((MonoidalFunSanity.evalObj_ofNatTrans _ _).symm.trans h')) :))))

/-- The quarter turn of the plane is not an involution. -/
theorem exists_mul_self_ne_one :
    ∃ g : Matrix.orthogonalGroup (Fin 2) ℝ, g * g ≠ 1 := by
  refine ⟨⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩, fun h => ?_⟩
  have h' := congrArg (fun m : Matrix.orthogonalGroup (Fin 2) ℝ =>
    (m : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  simp at h'
  norm_num at h'

/-- Restriction to the lifted bounded bordisms carries the action to the lifted one, which in the
lowest universe is the action on small theories. -/
theorem restrict_smul (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))).obj c)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj c) :
    ((funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C).app
        (op (zeroIndex n))).app c
        (letI := liftedFibFramedAction n C; smulApp _ _ g Z) =
      (letI := liftedFramedAction n C
       smulApp _ _ g (((funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C).app
        (op (zeroIndex n))).app c Z)) :=
  rfl

/-- In dimension one the reflection gives a theory the value at the point with the opposite
basis of the line (Example 2.4.12). -/
theorem eval_smul_neg (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma 1 1)) C).core.obj Δ) :
    letI := liftedFibFramedAction 1 C
    (liftedEvalFibPoint _ C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 1) ℝ))) _ (ULift.up (ContinuousMap.const _ (-1))) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrFibGamma 1 1)) C
        (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib 1 1).app (1 : ℕ))
          (HigherBord.PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
            PUnit.unit ((EuclideanSpace.basisFun (Fin 1) ℝ).map
              (LinearIsometryEquiv.neg ℝ)))))).app Δ Z := by
  have h : StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0)
      (-1 : Matrix.orthogonalGroup (Fin 1) ℝ)⁻¹) (HigherBord.PBordFrGamma.point 1) =
      HigherBord.PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        PUnit.unit ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ)) := by
    refine Subtype.ext (Prod.ext rfl (funext fun i => Set.ext fun z => ?_))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [HigherBord.PBordFrGamma.mem_rotate_point_graph,
      HigherBord.PBordStrGamma.mem_point_graph, inv_neg, inv_one]
    refine and_congr_right' (and_congr_right' (and_congr_right' (iff_of_eq (congrArg _ ?_))))
    refine congrArg (TotalSpace.mk PUnit.unit) ?_
    ext j
    fin_cases j
    simp [Matrix.mulVec, dotProduct]
    exact neg_one_mul _
  exact (eval_smul C (-1) Δ Z).trans (by rw [h])

/-- **Example 2.4.12** in a commutative monoid: the reflection of the line sends a theory on the
fibrewise bounded bordisms to one whose value at the point is the inverse of the value of the
theory, its dual. -/
theorem eval_add_smul_neg {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrFibGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of M))).core _⦋0⦌) :
    letI := liftedFibFramedAction 1 ((gammaConst 1).obj (AddCommMonCat.of M))
    gammaConst.toElement ((liftedEvalFibPoint _ ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) Z) +
      gammaConst.toElement ((liftedEvalFibPoint _ ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 1) ℝ))) _ (ULift.up (ContinuousMap.const _ (-1))) Z)) =
      0 := by
  have h := LiftedFramedSanity.precomp_liftedEvalPoint_eq_liftedEvalFibPoint.{0} (n := 1)
    (C := (gammaConst 1).obj (AddCommMonCat.of M))
  have e : ∀ T : (symmMonoidalFun (liftGamma.{0} (PBordFrFibGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of M))).core _⦋0⦌,
      (liftedEvalFibPoint _
        ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) T =
        (liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌)
          (((funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib 1 1))
            ((gammaConst 1).obj (AddCommMonCat.of M))).app (op (zeroIndex 1))).app (op ⦋0⦌) T) :=
    fun T => (congrArg (fun f => f.app (op ⦋0⦌) T) h).symm
  have hr := restrict_smul ((gammaConst 1).obj (AddCommMonCat.of M)) (op ⦋0⦌)
    (ULift.up (ContinuousMap.const _ (-1))) Z
  refine (congrArg₂ (fun x y => gammaConst.toElement x + gammaConst.toElement y) (e Z)
    ((e _).trans (congrArg _ hr))).trans ?_
  exact AnyUniverseSanity.liftedEvalPoint_add_smul_neg _

/-- In dimension one two reflections give back every theory (Example 2.4.12). -/
theorem smul_neg_neg (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma 1 1)) C).core.obj Δ) :
    letI := liftedFibFramedAction 1 C
    let a : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin 1) ℝ))).obj Δ := ULift.up (ContinuousMap.const _ (-1))
    smulApp _ (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma 1 1)) C).core a
      (smulApp _ _ a Z) = Z := by
  intro a
  refine (mulApp_smulApp _ _ a a Z).symm.trans ?_
  have h : mulApp _ a a = oneApp _ Δ := congrArg ULift.up (ContinuousMap.ext fun _ =>
    Subtype.ext ((neg_mul_neg 1 1).trans (one_mul _)))
  rw [h, oneApp_smulApp]

end Action

section Frames

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
  (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
  (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- Restriction along a map commutes with evaluation at an object. -/
theorem funPrecomp_evalObj {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (h : A ⟶ A')
    (p : (A.obj (1 : ℕ)).Obj) :
    (funPrecomp h C).app (op (zeroIndex n)) ≫ symmMonoidalFun.evalObj C p =
      symmMonoidalFun.evalObj C (objMap (h.app (1 : ℕ)) p) := by
  rw [MonoidalFunSanity.evalObj_eq_evalAt, MonoidalFunSanity.evalObj_eq_evalAt]
  exact MonoidalFunSanity.precomp_evalAt h (op (zeroIndex n)) p

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The framed point with a constant frame is the point with the structure of that frame. -/
theorem frame_point (b : OrthonormalFrameB n E) :
    FibStrTuple.frame (ContinuousMap.const (ExtSimplex 0) b)
        (FibStrTuple.ofBounded (HigherBord.PBordFrGamma.point n)) =
      FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point b.proj b.basis) :=
  Subtype.ext (congrArg Subtype.val (StableStrTuple.frame_point b) :)

/-- The value at a constant frame, evaluated at the framed point, is the value at the image under
`k` of the point with the structure of that frame. -/
theorem eval_liftedEvalFramesAlong (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (q : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun B C).core.obj q) :
    (liftedEvalFibPoint _ C).app q
        (((liftedEvalFramesAlong n E k hk C).app q T).1.app q (𝟙 q)
          (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
            (Bundle.orthonormalFrameBundle n E).TotalSpace)))) =
      (symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ))
        (ULift.up (FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point x b))))).app q T := by
  let pt : ((liftGamma.{w} (PBordFrFibGamma n n)).obj (1 : ℕ)).Obj :=
    ULift.up (FibStrTuple.ofBounded (HigherBord.PBordFrGamma.point n))
  let s : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)) _⦋0⦌ :=
    ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b))
  have hβ : (SSet.yonedaEquiv.symm
      ((ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
          (Bundle.orthonormalFrameBundle n E).TotalSpace))) :
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj q) :
      SSet.stdSimplex.obj q.unop ⟶ _) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans rfl
  change (symmMonoidalFun.evalObj C pt).app q
    ((symmMonoidalFun.pair (liftedFibFrame n E) (liftedFibFrame_map n E)
      (liftedFibFrame_app n E) C).app q
    ((symmMonoidalFun (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n))
      C).core.map (𝟙 q) (((funPrecomp k C).app (op (zeroIndex n))).app q T), _)) = _
  erw [Functor.map_id_apply]
  have eW := symmMonoidalFun.evalObj_eq (A := liftGamma.{w} (PBordFrFibGamma n n)) C pt
  have eV := symmMonoidalFun.evalObj_eq
    (A := liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)) C
    (ULift.up (FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point x b)))
  refine Eq.trans (b := (symmMonoidalFun.evalObj C
    (ULift.up (FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point x b)))).app q
      (((funPrecomp k C).app (op (zeroIndex n))).app q T)) ?_ ?_
  · erw [eW, eV]
    refine congrArg SSet.yonedaEquiv ?_
    refine (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β _)) hβ).trans ?_
    refine (CoherentFamily.evalAt_pair_const _ s _ _ _).trans ?_
    exact congrArg (fun p => CoherentFamily.evalAt _ p _)
      (Prod.ext (congrArg ULift.up (frame_point (Bundle.TotalSpace.mk x b))) rfl)
  · exact ConcreteCategory.congr_hom (congr_app (funPrecomp_evalObj C k
      (ULift.up (FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point x b)))) q) T

/-- The identity theory tells the frames over one point apart. -/
theorem liftedEvalFramesAlong_id_injective (x : X) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      ((liftedEvalFramesAlong n E (𝟙 _) (Or.inr fun _ _ => isWeakEquivalence_id _)
          (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n))).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
          (Bundle.orthonormalFrameBundle n E).TotalSpace))) := by
  intro b b' h
  refine FramedPointSanity.strPoint_injective x ?_
  have e := congrArg ((liftedEvalFibPoint _
    (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n))).app (op ⦋0⦌)) h
  have e' := congrArg ULift.down ((MonoidalFunSanity.evalObj_ofNatTrans _ _).symm.trans
    (((eval_liftedEvalFramesAlong _ _ _ x b _ _).symm.trans
      (e.trans (eval_liftedEvalFramesAlong _ _ _ x b' _ _))).trans
        (MonoidalFunSanity.evalObj_ofNatTrans _ _)))
  exact Subtype.ext (congrArg Subtype.val e' :)

/-- Restriction along `k ≫ h` is restriction along `h` followed by that along `k`. -/
theorem funPrecomp_liftedEvalFramesAlong {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : B ⟶ B')
    (hkh : IsCompletionOfGamma (k ≫ h) ∨ ∀ m K, IsWeakEquivalence (((k ≫ h).app m).app K)) :
    (funPrecomp h C).app (op (zeroIndex n)) ≫ liftedEvalFramesAlong n E k hk C =
      liftedEvalFramesAlong n E (k ≫ h) hkh C := by
  ext c T
  rfl

omit hk in
/-- The choice of the bordism category is harmless: a map over the bordisms between two
completions is a levelwise weak equivalence and respects restriction along frames. -/
theorem liftedEvalFramesAlong_completion_unique {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h₁ : IsCompletionOfGamma k) (h : B ⟶ B') (h₂ : IsCompletionOfGamma (k ≫ h)) :
    (∀ m K, IsWeakEquivalence ((h.app m).app K)) ∧
      (funPrecomp h C).app (op (zeroIndex n)) ≫ liftedEvalFramesAlong n E k (Or.inl h₁) C =
        liftedEvalFramesAlong n E (k ≫ h) (Or.inl h₂) C :=
  ⟨CompletionSanity.isWeakEquivalence_between h₁ h₂ h rfl,
    funPrecomp_liftedEvalFramesAlong k (Or.inl h₁) C h (Or.inl h₂)⟩

omit hk in
/-- The presentation before completion is harmless: followed by a completion it is a completion,
on which restriction along frames is restriction followed by the map before completion. -/
theorem liftedEvalFramesAlong_completion_after {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h₁ : ∀ m K, IsWeakEquivalence ((k.app m).app K)) (i : B ⟶ B') (hi : IsCompletionOfGamma i) :
    ∃ h : IsCompletionOfGamma (k ≫ i),
      (funPrecomp i C).app (op (zeroIndex n)) ≫ liftedEvalFramesAlong n E k (Or.inr h₁) C =
        liftedEvalFramesAlong n E (k ≫ i) (Or.inl h) C :=
  ⟨CompletionSanity.of_levelwise_comp k h₁ hi,
    funPrecomp_liftedEvalFramesAlong k (Or.inr h₁) C i _⟩

/-- Restriction along frames is natural in the target. -/
theorem funPostcomp_liftedEvalFramesAlong {C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (G : C ⟶ C') (q c : SimplexCategoryᵒᵖ) (θ : q ⟶ c) (T : (symmMonoidalFun B C).core.obj q)
    (β : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj c) :
    ((liftedEvalFramesAlong n E k hk C').app q
        (((funPostcomp B G).app (op (zeroIndex n))).app q T)).1.app c θ β =
      ((funPostcomp (liftGamma.{w} (PBordFrFibGamma n n)) G).app (op (zeroIndex n))).app c
        (((liftedEvalFramesAlong n E k hk C).app q T).1.app c θ β) :=
  rfl

/-- Restricted to the lifted bounded bordisms, restriction along `k` and frames is restriction
along `k` and the inclusion followed by the lifted restriction along frames. -/
theorem restrict_liftedEvalFramesAlong (q c : SimplexCategoryᵒᵖ) (θ : q ⟶ c)
    (T : (symmMonoidalFun B C).core.obj q)
    (β : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj c) :
    ((funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C).app
        (op (zeroIndex n))).app c
        (((liftedEvalFramesAlong n E k hk C).app q T).1.app c θ β) =
      ((liftedEvalFrames n E C).app q (((funPrecomp
        (liftIncl (CobordismLurie.PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n) ≫ k)
          C).app (op (zeroIndex n))).app q T)).1.app c θ β :=
  rfl

/-- At the standard frame of the trivial bundle over a point the pairing keeps every bordism. -/
theorem frame_standardFrame {d m l : ℕ} {K : Fin d → ℕ} (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m K l) :
    p.frame (ContinuousMap.const (ExtSimplex l) (HigherBord.standardFrame n)) = p :=
  (FibStrTuple.postcomp_congr frameTotal_standardFrame _ isFibrewiseIso_snd p).trans
    (FibStrTuple.postcomp_snd p)

variable (n) in
/-- At the standard frame of the trivial bundle over a point a framed theory is recovered. -/
theorem liftedEvalFramesAlong_standardFrame (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (q : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n)) C).core.obj q) :
    ((liftedEvalFramesAlong n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (𝟙 _)
        (Or.inr fun _ _ => isWeakEquivalence_id _) C).app q
        T).1.app q (𝟙 q) (ULift.up (ContinuousMap.const _ (standardFrame n))) = T := by
  change (symmMonoidalFun.pair
      (liftedFibFrame n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
      (liftedFibFrame_map n _) (liftedFibFrame_app n _) C).app q
    ((symmMonoidalFun (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n)) C).core.map (𝟙 q) T, _) = T
  erw [Functor.map_id_apply]
  exact symmMonoidalFun.pair_app_of_id
    (liftedFibFrame n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
    (liftedFibFrame_map n _) (liftedFibFrame_app n _) C
    (ULift.up (ContinuousMap.const _ (standardFrame n)))
    (fun m K c x => congrArg ULift.up (frame_standardFrame (ULift.down x))) q T

/-- For the one-point target restriction along `k` and the frames is a weak equivalence. -/
theorem isWeakEquivalence_liftedEvalFramesAlong_point :
    IsWeakEquivalence (liftedEvalFramesAlong n E k hk (AnyUniverseSanity.pointTarget.{w} n)) := by
  have : IsIso (liftedEvalFramesAlong n E k hk (AnyUniverseSanity.pointTarget.{w} n)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (AnyUniverseSanity.subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (AnyUniverseSanity.pointTheory _),
        Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun _ =>
          ConcreteCategory.hom_ext _ _ fun _ =>
            (AnyUniverseSanity.subsingleton_core_pointTarget _ c).elim _ _))⟩⟩
  exact isWeakEquivalence_of_isIso _

end Frames

section BaseChange

variable {n : ℕ} {X Y : Type} {E : X → Type} {E' : Y → Type}
  [TopologicalSpace X] [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [TopologicalSpace Y] [∀ y, NormedAddCommGroup (E' y)] [∀ y, InnerProductSpace ℝ (E' y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
  {f : Y → X} (e : ∀ y, E' y ≃ₗᵢ[ℝ] E (f y))

/-- A map of bundles that is a fibrewise isometry carries the bordisms structured along frames
to those structured along the image frames (Remark 2.4.20). -/
theorem frame_baseChange {d m l : ℕ} {K : Fin d → ℕ}
    (hΦ : IsFibrewiseIso fun q : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n)) E' =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f q.2.proj) (e q.2.proj q.2.snd))
    (β' : C(ExtSimplex l, OrthonormalFrameB n E')) (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (hβ : ∀ s, β s = TotalSpace.mk (f (β' s).proj) ((β' s).basis.map (e (β' s).proj)))
    (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m K l) :
    (p.frame β').postcomp _ hΦ = p.frame β :=
  (FibStrTuple.postcomp_postcomp (isFibrewiseIso_frameTotal β') hΦ p).trans
    (FibStrTuple.postcomp_congr (funext fun q => by
      unfold frameTotal
      rw [hβ q.1]
      rfl) _ _ p)

/-- The point structured by a frame goes to the point structured by the image frame
(Remark 2.4.20). -/
theorem point_baseChange (y : Y) (b : OrthonormalBasis (Fin n) ℝ (E' y))
    (hΦ : IsFibrewiseIso fun q : ExtSimplex 0 × TotalSpace (EuclideanSpace ℝ (Fin n)) E' =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f q.2.proj) (e q.2.proj q.2.snd)) :
    (FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point y b)).postcomp _ hΦ =
      FibStrTuple.ofBounded (HigherBord.PBordStrGamma.point (f y) (b.map (e y))) := by
  refine (congrArg (FibStrTuple.postcomp _ hΦ) (frame_point (TotalSpace.mk y b)).symm).trans ?_
  exact (frame_baseChange e hΦ _ (ContinuousMap.const _ (TotalSpace.mk (f y) (b.map (e y))))
    (fun _ => rfl) _).trans (frame_point (TotalSpace.mk (f y) (b.map (e y))))

end BaseChange

end CobordismLurie.LiftedTangentialSanity
