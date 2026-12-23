import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.ExtendedFieldTheory
import Canon.Bordism.Higher.FrameEvaluation.Sanity
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.FixedPointsPullback
import Canon.CobordismLurie.StructureGroup
import Canon.HigherCat.Duals.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLurie.AnyUniverse.EquivariantMaps
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.TranslationFixedPoint
import Canon.Topology.ClassifyingReduction.Sanity
import Canon.Topology.OrthonormalFrameBundle.Sanity

/-!
# Tests for the lifted bordisms and the maps of the cobordism hypothesis over them

* A lifted simplicial set has the simplices, faces, products and actions of the small one; in the
  lowest universe the lift is isomorphic to the small simplicial set, the lifted group of `O(1)`
  keeps its two points and that of `O(2)` is not commutative.
* In the lowest universe the evaluation, the action, the restriction along frames and the map to
  homotopy fixed points are carried to the small ones by the isomorphism with the small bordisms.
* For a classifying pair the equivariant map exists in every universe, any two choices of it
  give homotopic maps to homotopy fixed points, and precomposition with any of them is a weak
  equivalence.
* In every universe the value at a frame, evaluated at the point, is the value at the point with
  that frame; at the standard frame a framed theory is recovered; the identity theory tells frames
  and base points apart and is moved by every `g ≠ 1`, also at the level of its value.
* In every universe the one-point target is a symmetric monoidal complete target with duals for
  which the three maps are weak equivalences.
* The family of a theory is equivariant through `χ`, and for `G = O(n)` and the frames of a
  bundle it is restriction along all the frames.
* In a group, the reflection of the line sends a value at the point to its inverse, and the
  value of a fixed point for a group that reaches the reflection is self-dual (Examples 2.4.12
  and 2.4.28).
* A map of bundles that is a fibrewise isometry carries the bordisms structured along frames to
  those structured along the image frames (Remark 2.4.20).
* For the integers acting on the line, over the circle with the rotation, two equivariant maps
  from the universal space give fixed points with different values of the identity theory.
-/

namespace CobordismLurie

namespace AnyUniverseSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle
open HigherCat HigherBord

universe w

/-- The lift is Mathlib's lifting functor, on objects and on maps. -/
theorem liftSSet_eq_uliftFunctor {X Y : SSet.{0}} (f : X ⟶ Y) :
    liftSSet.{w} X = SSet.uliftFunctor.{w, 0}.obj X ∧
      HEq (liftSSet.map.{w} f) (SSet.uliftFunctor.{w, 0}.map f) :=
  ⟨rfl, HEq.rfl⟩

/-- The simplices of a lifted simplicial set are those of the small one. -/
theorem down_bijective (X : SSet.{0}) (c : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun x : (liftSSet.{w} X).obj c => (ULift.down x : X.obj c)) :=
  ⟨fun x y h => congrArg ULift.up h, fun x => ⟨ULift.up x, rfl⟩⟩

/-- The simplicial operators of a lifted simplicial set are those of the small one. -/
theorem down_map (X : SSet.{0}) {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d)
    (x : (liftSSet.{w} X).obj c) :
    (ULift.down ((liftSSet.{w} X).map θ x) : X.obj d) = X.map θ (ULift.down x) :=
  rfl

/-- In the lowest universe a lifted simplicial set is isomorphic to the small one. -/
def liftSSetIso (X : SSet.{0}) : liftSSet.{0} X ≅ X :=
  NatIso.ofComponents (fun c => Equiv.toIso Equiv.ulift) (fun _ => rfl)

/-- The map from a small `Γ`-object to its lift in the lowest universe. -/
def up {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : A ⟶ liftGamma.{0} A where
  app m :=
    { app := fun K => (liftSSetIso ((A.obj m).obj K)).inv
      naturality := fun K K' g => by
        ext c x
        rfl }
  naturality m m' f := by
    ext K c x
    rfl

/-- The map from the lift of a small `Γ`-object in the lowest universe to that object. -/
def down {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : liftGamma.{0} A ⟶ A where
  app m :=
    { app := fun K => (liftSSetIso ((A.obj m).obj K)).hom
      naturality := fun K K' g => by
        ext c x
        rfl }
  naturality m m' f := by
    ext K c x
    rfl

/-- In the lowest universe a lifted `Γ`-object is isomorphic to the small one. -/
theorem isIso_up {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : IsIso (up A) := by
  have : ∀ m, IsIso ((up A).app m) := fun m => by
    have : ∀ K, IsIso (((up A).app m).app K) := fun K =>
      inferInstanceAs (IsIso (liftSSetIso ((A.obj m).obj K)).inv)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The simplices of every level of a lifted `Γ`-object are those of the small one. -/
theorem liftGamma_down_bijective {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun x : (((liftGamma.{w} A).obj m).obj K).obj c =>
      (ULift.down x : ((A.obj m).obj K).obj c)) :=
  down_bijective ((A.obj m).obj K) c

/-- The lifted group of `O(1)` has the point `-1` besides the unit, and its square is the unit. -/
theorem liftSSet_orthogonal :
    let a : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin 1) ℝ))).obj (op ⦋0⦌) :=
      ULift.up (ContinuousMap.const _ (-1))
    a ≠ oneApp _ _ ∧ mulApp _ a a = oneApp _ _ := by
  refine ⟨fun h => ?_, congrArg ULift.up (ContinuousMap.ext fun _ =>
    Subtype.ext ((neg_mul_neg 1 1).trans (one_mul _)))⟩
  have h1 := congrArg (fun x : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 1) ℝ))).obj (op ⦋0⦌) =>
    (((ULift.down x : C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 1) ℝ)) (ExtSimplex.vertex 0) :
      Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at h1
  norm_num at h1

/-- The lifted `Γ`-object is the one that extended field theories are functors on. -/
theorem liftGamma_eq_gammaULift {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    liftGamma.{w} A = gammaULift.{w} A :=
  rfl

/-- The simplicial structure maps of a lifted `Γ`-object are those of the small one. -/
theorem liftGamma_map {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (m : SegalGamma)
    (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K') (c : SimplexCategoryᵒᵖ)
    (x : (((liftGamma.{w} A).obj m).obj K).obj c) :
    (ULift.down ((((liftGamma.{w} A).obj m).map g).app c x) : ((A.obj m).obj K').obj c) =
      ((A.obj m).map g).app c (ULift.down x) :=
  rfl

/-- The maps of a lifted `Γ`-object induced by pointed maps are those of the small one. -/
theorem liftGamma_app {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (m m' : SegalGamma)
    (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
    (x : (((liftGamma.{w} A).obj m).obj K).obj c) :
    (ULift.down ((((liftGamma.{w} A).map f).app K).app c x) : ((A.obj m').obj K).obj c) =
      ((A.map f).app K).app c (ULift.down x) :=
  rfl

/-- The product of lifted simplices is the product of the small ones, in that order. -/
theorem down_mulApp (G : SSet.{0}) [GrpObj G] (c : SimplexCategoryᵒᵖ)
    (a b : (liftSSet.{w} G).obj c) :
    (ULift.down (mulApp (liftSSet.{w} G) a b) : G.obj c) =
      mulApp G (ULift.down a) (ULift.down b) :=
  rfl

/-- A lifted simplex acts on a lifted simplex as the small one does on the small one. -/
theorem down_smulApp (G X : SSet.{0}) [GrpObj G] [ModObj G X] (c : SimplexCategoryᵒᵖ)
    (a : (liftSSet.{w} G).obj c) (x : (liftSSet.{w} X).obj c) :
    (ULift.down (smulApp (liftSSet.{w} G) (liftSSet.{w} X) a x) : X.obj c) =
      smulApp G X (ULift.down a) (ULift.down x) :=
  rfl

/-- The lifted group of `O(2)` is not commutative: the quarter turn and a reflection do not
commute. -/
theorem exists_mulApp_ne_liftSSet_orthogonal :
    ∃ a b : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin 2) ℝ))).obj (op ⦋0⦌), mulApp _ a b ≠ mulApp _ b a := by
  let r : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let s : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨ULift.up (ContinuousMap.const _ r), ULift.up (ContinuousMap.const _ s), fun h => ?_⟩
  have h1 := congrArg (fun x : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 2) ℝ))).obj (op ⦋0⦌) =>
    (((ULift.down x : C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 2) ℝ)) (ExtSimplex.vertex 0) :
      Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  change ((r : Matrix (Fin 2) (Fin 2) ℝ) * (s : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
    ((s : Matrix (Fin 2) (Fin 2) ℝ) * (r : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 at h1
  norm_num [r, s, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The comparison of lifted theories with small ones in the lowest universe. -/
noncomputable def compare {n : ℕ} (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (liftGamma.{0} A) C).core ⟶ (symmMonoidalFun A C).core :=
  (symmMonoidalFun.precomp (up A) C).app (op (zeroIndex n))

/-- In the lowest universe lifted theories are the small ones: the comparison is an isomorphism,
so statements about lifted theories give the statements about small ones back. -/
theorem isIso_compare {n : ℕ} (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsIso (compare A C) :=
  haveI := isIso_up A
  ⟨coherentNat.precomp (Functor.uncurry.map (inv (up A)) ▷ _) _,
    by
      refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
      rw [← comp_whiskerRight, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
        id_whiskerRight, coherentNat.precomp_id]
      rfl,
    by
      refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
      rw [← comp_whiskerRight, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
        id_whiskerRight, coherentNat.precomp_id]
      rfl⟩

/-- In the lowest universe the value of a small theory at an object is that of the lifted theory
at the lifted object. -/
theorem compare_evalObj {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (p : (A.obj (1 : ℕ)).Obj) :
    compare A C ≫ symmMonoidalFun.evalObj C p =
      symmMonoidalFun.evalObj (A := liftGamma.{0} A) C (ULift.up p) := by
  refine Eq.trans ?_ (symmMonoidalFun.evalObj_eq (A := liftGamma.{0} A) C (ULift.up p)).symm
  refine (congrArg (compare A C ≫ ·) (symmMonoidalFun.evalObj_eq C p)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

section Point

/-- In the lowest universe evaluation of lifted theories is evaluation of small ones. -/
theorem compare_evalPoint (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    compare (PBordFrGamma n n) C ≫ PBordFrGamma.evalPoint n C = liftedEvalPoint n C := by
  refine Eq.trans ?_ (symmMonoidalFun.evalObj_eq (A := liftGamma.{0} (PBordFrGamma n n)) C
    (ULift.up (PBordFrGamma.point n))).symm
  refine (congrArg (compare (PBordFrGamma n n) C ≫ ·)
    ((PointEvaluationSanity.evalPoint_eq_evalObj n C).trans
      (symmMonoidalFun.evalObj_eq C (PBordFrGamma.point n)))).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

/-- A theory given by a natural transformation takes at the point its value there. -/
theorem liftedEvalPoint_ofNatTrans (n : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (F : liftGamma.{w} (PBordFrGamma n n) ⟶ C) :
    (liftedEvalPoint n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) (ULift.up (PBordFrGamma.point n)) :=
  MonoidalFunSanity.evalObj_ofNatTrans _ _

/-- The identity theory of lifted bordisms takes at the point the lifted point. -/
theorem liftedEvalPoint_id (n : ℕ) :
    (liftedEvalPoint n (liftGamma.{w} (PBordFrGamma n n))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 _)) = ULift.up (PBordFrGamma.point n) :=
  MonoidalFunSanity.evalObj_ofNatTrans _ _

/-- In every universe the two constant lifted theories with truth values take different values
at the point. -/
theorem liftedEvalPoint_ne (n : ℕ) :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (Z Z' : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).Obj),
      (liftedEvalPoint n C).app (op ⦋0⦌) Z ≠ (liftedEvalPoint n C).app (op ⦋0⦌) Z' := by
  refine ⟨(Functor.const _).obj ((Functor.const _).obj (discrete.obj (ULift.{w} Bool))),
    symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj (ULift.{w} Bool)) (ULift.up true) } },
    symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj (ULift.{w} Bool)) (ULift.up false) } },
    fun h => ?_⟩
  rw [liftedEvalPoint_ofNatTrans, liftedEvalPoint_ofNatTrans] at h
  exact Bool.noConfusion (congrArg ULift.down h)

end Point

section Action

/-- In the lowest universe the lifted rotation of theories is the small one. -/
theorem compare_smulApp (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma n n)) C).core.obj c) :
    letI := liftedFramedAction n C
    (compare (PBordFrGamma n n) C).app c
        (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up g) Z) =
      smulApp _ _ g ((compare (PBordFrGamma n n) C).app c Z) :=
  rfl

/-- In the lowest universe the action through `χ` is the small one. -/
theorem compare_smulApp_compHom (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c)
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma n n)) C).core.obj c) :
    letI := liftedCompHom C χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    (compare (PBordFrGamma n n) C).app c
        (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop G)) _ (ULift.up g) Z) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G) _ g
        ((compare (PBordFrGamma n n) C).app c Z) :=
  rfl

/-- Through the identity of `O(n)` the action of a structure group is the action of `O(n)`. -/
theorem liftedCompHom_id (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    liftedCompHom C (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) =
      liftedFramedAction n C := by
  apply ModObj.ext
  rfl

/-- Through the trivial homomorphism a structure group acts trivially. -/
theorem liftedCompHom_one (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj c) :
    let throughOne := liftedCompHom C (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    @smulApp _ _ _ throughOne _ g Z = Z :=
  oneApp_smulApp (liftSSet.{w}
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) _ Z

/-- The translate of a lifted theory by a matrix `g` takes at the point the value of the theory
at the point with its framing changed by `g⁻¹`. -/
theorem liftedEvalPoint_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj Δ) :
    letI := liftedFramedAction n C
    (liftedEvalPoint n C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrGamma n n)) C
        (ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (PBordFrGamma.point n)))).app Δ Z :=
  symmMonoidalFun.evalObj_smul
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C (ULift.up (ContinuousMap.const _ g))
    (ULift.up (PBordFrGamma.point n)) Δ Z

/-- Every matrix other than the identity moves the value at the point of the identity lifted
theory. -/
theorem liftedEvalPoint_smul_id_ne (n : ℕ) {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ≠ 1) :
    letI := liftedFramedAction n (liftGamma.{w} (PBordFrGamma n n))
    (liftedEvalPoint n (liftGamma.{w} (PBordFrGamma n n))).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))) _
          (ULift.up (ContinuousMap.const _ g)) (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠
      (liftedEvalPoint n (liftGamma.{w} (PBordFrGamma n n))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 _)) := by
  intro h
  have h1 := liftedEvalPoint_smul n (liftGamma.{w} (PBordFrGamma n n)) g (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 _))
  have h2 := MonoidalFunSanity.evalObj_ofNatTrans (𝟙 (liftGamma.{w} (PBordFrGamma n n)))
    (ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
      (PBordFrGamma.point n)))
  exact PBordFrGamma.rotate_point_ne n (inv_ne_one.2 hg)
    (congrArg ULift.down (h2.symm.trans (h1.symm.trans (h.trans (liftedEvalPoint_id n)))))

/-- The translate of a strict lifted theory `F` by a simplex `γ` of matrices takes at the point
the value of `F` at the point rotated pointwise by `γ⁻¹`, in every simplicial degree. -/
theorem liftedEvalPoint_smul_ofNatTrans (n : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (F : liftGamma.{w} (PBordFrGamma n n) ⟶ C) (Δ : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex Δ.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)) :
    letI := liftedFramedAction n C
    (liftedEvalPoint n C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up γ)
          ((symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.map
            (Δ.unop.const ⦋0⦌ 0).op (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ (ULift.up (StableStrTuple.rotate γ⁻¹
        ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).map (Δ.unop.const ⦋0⦌ 0).op
          (PBordFrGamma.point n)))) :=
  symmMonoidalFun.evalObj_smul_ofNatTrans
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C F (ULift.up (PBordFrGamma.point n)) Δ (ULift.up γ)

/-- A matrix that is not an involution does not send the identity theory to one with the point
rotated by the matrix itself as value: the translate uses the inverse. -/
theorem liftedEvalPoint_smul_id_ne_rotate (n : ℕ) {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g * g ≠ 1) :
    letI := liftedFramedAction n (liftGamma.{w} (PBordFrGamma n n))
    (liftedEvalPoint n (liftGamma.{w} (PBordFrGamma n n))).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))) _
          (ULift.up (ContinuousMap.const _ g)) (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠
      ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g)
        (PBordFrGamma.point n)) := by
  intro h
  have h1 := liftedEvalPoint_smul n (liftGamma.{w} (PBordFrGamma n n)) g (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 _))
  have h2 := MonoidalFunSanity.evalObj_ofNatTrans (𝟙 (liftGamma.{w} (PBordFrGamma n n)))
    (ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
      (PBordFrGamma.point n)))
  exact hg (inv_eq_iff_mul_eq_one.1 (PBordFrGamma.rotate_point_injective n
    (congrArg ULift.down (h2.symm.trans (h1.symm.trans h)))))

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

/-- The translate by an element `g` of a structure group takes at the point the value of the theory
at the point with its framing changed by the inverse of `χ g`. -/
theorem liftedEvalPoint_compHom (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (g : G) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj Δ) :
    letI := liftedCompHom C χ
    (liftedEvalPoint n C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) _
          (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrGamma n n)) C
        (ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (χ g)⁻¹)
          (PBordFrGamma.point n)))).app Δ Z :=
  liftedEvalPoint_smul n C (χ g) Δ Z

/-- Through a composite homomorphism a group acts as its image does. -/
theorem liftedCompHom_comp (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {G H : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (ψ : H →ₜ* G) (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (c : SimplexCategoryᵒᵖ)
    (h : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop H)).obj c)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj c) :
    (letI := liftedCompHom C (χ.comp ψ); smulApp _ _ h Z) =
      (letI := liftedCompHom C χ;
        smulApp _ _ ((liftSSet.map.{w} (extSing.map (ψ : C(H, G)))).app c h) Z) :=
  rfl

/-- In dimension one the reflection sends a theory to one whose value at the point is the value
of the theory at the negatively framed point, the point with the opposite basis of the line. -/
theorem liftedEvalPoint_smul_neg (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1)
    (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core.obj Δ) :
    letI := liftedFramedAction 1 C
    (liftedEvalPoint 1 C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 1) ℝ))) _ (ULift.up (ContinuousMap.const _ (-1))) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrGamma 1 1)) C
        (ULift.up (PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          PUnit.unit ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ))))).app
          Δ Z := by
  have h : StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0)
      (-1 : Matrix.orthogonalGroup (Fin 1) ℝ)⁻¹) (PBordFrGamma.point 1) =
      PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ)) := by
    refine Subtype.ext (Prod.ext rfl (funext fun i => Set.ext fun z => ?_))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [PBordFrGamma.mem_rotate_point_graph, PBordStrGamma.mem_point_graph, inv_neg, inv_one]
    refine and_congr_right' (and_congr_right' (and_congr_right' (iff_of_eq (congrArg _ ?_))))
    refine congrArg (TotalSpace.mk PUnit.unit) ?_
    ext j
    fin_cases j
    simp [Matrix.mulVec, dotProduct]
    exact neg_one_mul _
  exact (liftedEvalPoint_smul 1 C (-1) Δ Z).trans (by rw [h])

/-- The reflection of the line moves the identity lifted theory. -/
theorem liftedFramedAction_neg_ne :
    (letI := liftedFramedAction 1 (liftGamma.{w} (PBordFrGamma 1 1));
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 1) ℝ)))
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1))
          (liftGamma.{w} (PBordFrGamma 1 1))).core
        (ULift.up (ContinuousMap.const _ (-1)) :
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin 1) ℝ))).obj (op ⦋0⦌))
        (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠ symmMonoidalFun.ofNatTrans (𝟙 _) := fun h =>
  liftedEvalPoint_smul_id_ne 1 (neg_one_ne_one_orthogonalGroup le_rfl)
    (congrArg ((liftedEvalPoint 1 (liftGamma.{w} (PBordFrGamma 1 1))).app (op ⦋0⦌)) h)

/-- Through the identity of `O(1)` the reflection moves the identity lifted theory. -/
theorem liftedCompHom_neg_ne :
    (letI := liftedCompHom (liftGamma.{w} (PBordFrGamma 1 1))
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin 1) ℝ));
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 1) ℝ)))
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1))
          (liftGamma.{w} (PBordFrGamma 1 1))).core
        (ULift.up (ContinuousMap.const _ (-1)) :
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin 1) ℝ))).obj (op ⦋0⦌))
        (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠ symmMonoidalFun.ofNatTrans (𝟙 _) := fun h =>
  liftedFramedAction_neg_ne (by rw [liftedCompHom_id] at h; exact h)

/-- On every cell of every shape, and for every theory, strict or not, the translate by a matrix
`g` takes the value of the theory at the cell with its framing rotated by `g⁻¹`. -/
theorem evalAt_liftedFramedAction (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj Δ) :
    letI := liftedFramedAction n C
    (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma n n)) C K (ULift.up p)).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma n n)) C K
        (ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹) p))).app Δ Z :=
  symmMonoidalFun.evalAt_smul
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C (ULift.up (ContinuousMap.const _ g)) K (ULift.up p) Δ Z

/-- In dimension one every theory returns to itself after two reflections. -/
theorem liftedFramedAction_neg_neg (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1)
    (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core.obj Δ) :
    letI := liftedFramedAction 1 C
    let a : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin 1) ℝ))).obj Δ := ULift.up (ContinuousMap.const _ (-1))
    smulApp _ (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core a
      (smulApp _ _ a Z) = Z := by
  intro a
  refine (mulApp_smulApp _ _ a a Z).symm.trans ?_
  have h : mulApp _ a a = oneApp _ Δ := congrArg ULift.up (ContinuousMap.ext fun _ =>
    Subtype.ext ((neg_mul_neg 1 1).trans (one_mul _)))
  rw [h, oneApp_smulApp]

/-- Example 2.4.12 of the source, in a commutative monoid: the reflection of the line sends a
lifted theory to one whose value at the point is the inverse of the value of the theory, its
dual. -/
theorem liftedEvalPoint_add_smul_neg {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    letI := liftedFramedAction 1 ((gammaConst 1).obj (AddCommMonCat.of M))
    gammaConst.toElement ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) Z) +
      gammaConst.toElement ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 1) ℝ))) _ (ULift.up (ContinuousMap.const _ (-1))) Z)) =
      0 := by
  have h := fun T : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of M))).Obj =>
    congrArg (fun f => f.app (op ⦋0⦌) T)
      (compare_evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).symm
  exact (congrArg₂ (fun x y => gammaConst.toElement x + gammaConst.toElement y) (h Z) (h _)).trans
    (PointEvaluationSanity.evalPoint_add_smul_neg_one
      ((compare (PBordFrGamma 1 1) ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z))

end Action

section Frames

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The lifted framed point with a frame is the lifted point with the structure of that frame. -/
theorem liftedFrame_point (b : (Bundle.orthonormalFrameBundle n E).TotalSpace) :
    (liftedFrame.{w} n E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        (ULift.up (PBordFrGamma.point n), ULift.up (ContinuousMap.const _ b)) =
      ULift.up (PBordStrGamma.point (E := E) (b : OrthonormalFrameB n E).proj
        (b : OrthonormalFrameB n E).basis) :=
  congrArg ULift.up (StableStrTuple.frame_point b)

/-- At the standard frame the pairing keeps every lifted framed bordism. -/
theorem liftedFrame_standardFrame (n : ℕ) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (x : (((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K).obj c) :
    (liftedFrame.{w} n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) m K).app c
        (x, ULift.up (ContinuousMap.const _ (standardFrame n))) = x :=
  congrArg ULift.up (StableStrTuple.frame_standardFrame (ULift.down x))

/-- The value at a constant frame, evaluated at the point, is the value at the point with the
structure of the frame, in every universe and dimension. -/
theorem evalPoint_liftedEvalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k) :
    (liftedEvalPoint n C).app k
        (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k)
          (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
            (Bundle.orthonormalFrameBundle n E).TotalSpace)))) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point x b))).app k T := by
  let s : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)) _⦋0⦌ :=
    ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b))
  have hβ : (SSet.yonedaEquiv.symm
      ((ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
          (Bundle.orthonormalFrameBundle n E).TotalSpace))) :
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj k) :
      SSet.stdSimplex.obj k.unop ⟶ _) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans rfl
  change (liftedEvalPoint n C).app k ((symmMonoidalFun.pair (liftedFrame n E)
    (liftedFrame_map n E) (liftedFrame_app n E) C).app k
    ((symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.map
      (𝟙 k) T, _)) = _
  rw [Functor.map_id_apply]
  have eW := symmMonoidalFun.evalObj_eq (A := liftGamma.{w} (PBordFrGamma n n)) C
    (ULift.up (PBordFrGamma.point n))
  have eV := symmMonoidalFun.evalObj_eq
    (A := liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C
    (ULift.up (PBordStrGamma.point x b))
  unfold liftedEvalPoint
  erw [eW, eV]
  refine congrArg SSet.yonedaEquiv ?_
  refine (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β T.1)) hβ).trans ?_
  refine (CoherentFamily.evalAt_pair_const _ s _ _ T.1).trans ?_
  exact congrArg (fun p => CoherentFamily.evalAt _ p T.1)
    (Prod.ext (liftedFrame_point _) rfl)

/-- At the standard frame every simplex of lifted framed theories is recovered. -/
theorem liftedEvalFrames_standardFrame (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n)) C).core.obj k) :
    ((liftedEvalFrames n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app k T).1.app k
      (𝟙 k) (ULift.up (ContinuousMap.const _ (standardFrame n))) = T := by
  change (symmMonoidalFun.pair
      (liftedFrame n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
      (liftedFrame_map n _) (liftedFrame_app n _) C).app k
    ((symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n)) C).core.map (𝟙 k) T, _) = T
  rw [Functor.map_id_apply]
  exact symmMonoidalFun.pair_app_of_id
    (liftedFrame n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
    (liftedFrame_map n _) (liftedFrame_app n _) C
    (ULift.up (ContinuousMap.const _ (standardFrame n)))
    (fun m K c x => liftedFrame_standardFrame n m K c x) k T

/-- The identity theory tells the frames over one point apart. -/
theorem liftedEvalFrames_id_injective (x : X) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      ((liftedEvalFrames n E (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
          (Bundle.orthonormalFrameBundle n E).TotalSpace))) := by
  intro b b' h
  refine FramedPointSanity.strPoint_injective x (congrArg ULift.down ?_)
  have e := congrArg ((liftedEvalPoint n
    (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))).app (op ⦋0⦌)) h
  exact (MonoidalFunSanity.evalObj_ofNatTrans _ _).symm.trans
    (((evalPoint_liftedEvalFrames _ x b _ _).symm.trans
      (e.trans (evalPoint_liftedEvalFrames _ x b' _ _))).trans
        (MonoidalFunSanity.evalObj_ofNatTrans _ _))

/-- In the lowest universe restriction of lifted theories along frames is the small one. -/
theorem compare_liftedEvalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k c : SimplexCategoryᵒᵖ) (θ : k ⟶ c)
    (T : (symmMonoidalFun
      (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (β : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace).obj c) :
    (compare (PBordFrGamma n n) C).app c
        (((liftedEvalFrames n E C).app k T).1.app c θ (ULift.up β)) =
      ((PBordStrGamma.evalFrames n E C).app k
        ((compare (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).app k T)).1.app c θ β :=
  rfl

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {P : Type} [TopologicalSpace P] [MulAction G P]
  [ContinuousSMul G P] {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- Every equivariant map from the small universal space to the singular complex of `P` has a
lift to each universe, with the same values. -/
theorem exists_lift_fixedPoint (G P : SSet.{0}) [GrpObj G] [ModObj G P]
    (u : (homotopyFixedPoints G P) _⦋0⦌) :
    ∃ u' : (homotopyFixedPoints (liftSSet.{w} G) (liftSSet.{w} P)) _⦋0⦌,
      ∀ (c : SimplexCategoryᵒᵖ) (θ : op ⦋0⦌ ⟶ c)
        (e : (homotopyFixedPoints.universalSpace G).obj c),
        u'.1.app c θ (fun i => ULift.up (e i)) = ULift.up (u.1.app c θ e) := by
  refine ⟨⟨{ app := fun c b => ↾fun e => ULift.up (u.1.app c b fun i => ULift.down (e i))
             naturality := fun {c d} θ b => by
              ext e
              exact congrArg ULift.up
                (congrArg (fun f => f fun i => ULift.down (e i)) (u.1.naturality θ b)) },
      fun c b g e => ?_⟩, fun c θ e => rfl⟩
  exact congrArg ULift.up (u.2 c b (ULift.down g) fun i => ULift.down (e i))

/-- In the lowest universe, if `u'` is the lift of `u`, the lifted map to homotopy fixed points
is the small one. -/
theorem compare_liftedTheoriesToFixedPoints (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌)
    (u' : (homotopyFixedPoints (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌)
    (hu : ∀ (c : SimplexCategoryᵒᵖ) (θ : op ⦋0⦌ ⟶ c)
      (e : (homotopyFixedPoints.universalSpace
        (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c),
      u'.1.app c θ (fun i => ULift.up (e i)) = ULift.up (u.1.app c θ e))
    (k c : SimplexCategoryᵒᵖ) (θ : k ⟶ c)
    (T : (symmMonoidalFun
      (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (e : (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c) :
    (compare (PBordFrGamma n n) C).app c
        (letI := liftedCompHom C χ
        ((liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u' _).app k T).1.app c θ
          (fun i => ULift.up (e i))) =
      ((fixedPointsComparison (C := C) χ E hφ u).app k
        ((compare (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).app k T)).1.app c θ e := by
  have h := hu c ((k.unop.const ⦋0⦌ 0).op ≫ θ) e
  exact (congrArg (fun b => (compare (PBordFrGamma n n) C).app c
      (((liftedEvalFrames n E C).app k T).1.app c θ
        ((liftSSet.map.{0} (extSing.map ⟨φ, hφ.2.2.1⟩)).app c b))) h).trans
    (compare_liftedEvalFrames C k c θ T _)

/-- In the lowest universe the map to the equivariant maps out of `P` is the small one. -/
theorem compare_toHomotopyFixedPoints (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (k c : SimplexCategoryᵒᵖ) (θ : k ⟶ c)
    (T : (symmMonoidalFun
      (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (p : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    (compare (PBordFrGamma n n) C).app c
        (letI := liftedCompHom C χ
        ((liftedTheoriesToFixedPoints E C χ hφ).app k T).1.app c θ (ULift.up p)) =
      ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app k
        ((compare (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).app k T)).1.app c θ p :=
  compare_liftedEvalFrames C k c θ T _

/-- For a classifying pair an equivariant map from the lifted universal space to the lifted
singular complex of the total space exists. -/
theorem exists_equivariantMap
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    Nonempty ((homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :=
  nonempty_homotopyFixedPoints_liftSSet hφ.2.1.1 hφ.2.1.2

/-- The maps to homotopy fixed points of any two choices of the equivariant map are homotopic. -/
theorem liftedTheoriesToFixedPoints_homotopic (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u u' : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    letI := liftedCompHom C χ
    Nonempty (SSet.Homotopy (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)
      (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u' _)) := by
  let _ := liftedCompHom C χ
  exact nonempty_homotopy_comp_precomp_liftSSet hφ.2.1.1 hφ.2.1.2 _ _ u u'

/-- The lifted total space of a classifying pair serves as universal space: restriction along
any equivariant map from the universal space is a weak equivalence, whatever the target. -/
theorem isWeakEquivalence_precomp
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Y : SSet.{w}) [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) Y]
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    IsWeakEquivalence (homotopyFixedPoints.precomp (Y := Y) u) :=
  homotopyFixedPoints.isWeakEquivalence_precomp
    (fun c p _ _ e => ULift.ext _ _
      (CobordismLow.smulApp_extSing_injective hφ.1 c (ULift.down p) (congrArg ULift.down e)))
    (exists_boundary_filler_liftSSet hφ.2.1.1 hφ.2.1.2) u

/-- In every simplicial degree the family of a theory takes at a point `p` of `P` a framed theory
whose value at the framed point is the value of the theory at the point with the frame `φ p`. -/
theorem evalPoint_liftedTheoriesToFixedPoints (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (p : P) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k) :
    (liftedEvalPoint n C).app k
        (((liftedTheoriesToFixedPoints E C χ hφ).app k T).1.app k (𝟙 k)
          (ULift.up (ContinuousMap.const _ p))) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point
        (φ p : OrthonormalFrameB n E).proj (φ p : OrthonormalFrameB n E).basis))).app k T :=
  evalPoint_liftedEvalFrames C (φ p : OrthonormalFrameB n E).proj
    (φ p : OrthonormalFrameB n E).basis k T

/-- The family of a theory is equivariant: at `g • p` it takes the value of the theory at the
point whose frame is that over `p` moved by `χ g`. -/
theorem evalPoint_liftedTheoriesToFixedPoints_smul
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (g : G) (p : P) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k) :
    (liftedEvalPoint n C).app k
        (((liftedTheoriesToFixedPoints E C χ hφ).app k T).1.app k (𝟙 k)
          (ULift.up (ContinuousMap.const _ (g • p)))) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point
        (χ g • (φ p : OrthonormalFrameB n E)).proj
        (χ g • (φ p : OrthonormalFrameB n E)).basis))).app k T := by
  rw [evalPoint_liftedTheoriesToFixedPoints C hφ (g • p) k T, hφ.2.2.2.2]
  rfl

/-- For `G = O(n)`, with the frames of a bundle as classifying pair, the family of a theory is
its restriction along all the frames. -/
theorem liftedTheoriesToFixedPoints_orthogonalGroup (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hφ : Bundle.IsClassifyingReduction
      ((ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) :
        Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.orthonormalFrameBundle n E).proj id)
    (c d : SimplexCategoryᵒᵖ) (b : c ⟶ d)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj c) (e) :
    ((liftedTheoriesToFixedPoints E C
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) hφ).app c T).1.app d b e =
      ((liftedEvalFrames n E C).app c T).1.app d b e :=
  rfl

/-- The underlying framed theory of the fixed point of a theory is the value of its restriction
along frames at the frame of the image under `u` of the unit vertex. -/
theorem forget_liftedTheoriesToFixedPoints
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌)
    (p : P) (hp : u.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _) =
      ULift.up (ContinuousMap.const _ p))
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).Obj) :
    letI := liftedCompHom C χ
    (homotopyFixedPoints.forget (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        _).app (op ⦋0⦌)
        ((liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _).app (op ⦋0⦌) T) =
      ((liftedEvalFrames n E C).app (op ⦋0⦌) T).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up (ContinuousMap.const _ (φ p))) := by
  let _ := liftedCompHom C χ
  have h1 : (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u =
      (ULift.up (ContinuousMap.const _ p) :
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P)).obj (op ⦋0⦌)) :=
    (homotopyFixedPoints.forget_app_apply _ _ _ u).trans hp
  refine (homotopyFixedPoints.forget_precomp_app_zero u _).trans ?_
  refine (congrArg (fun b => _) h1).trans ?_
  rfl

/-- Evaluated at the point it is the value of the theory at the point with that frame. -/
theorem evalPoint_forget_liftedTheoriesToFixedPoints
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌)
    (p : P) (hp : u.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _) =
      ULift.up (ContinuousMap.const _ p))
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).Obj) :
    letI := liftedCompHom C χ
    (liftedEvalPoint n C).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
          _).app (op ⦋0⦌)
          ((liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _).app (op ⦋0⦌) T)) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point
        (φ p : OrthonormalFrameB n E).proj (φ p : OrthonormalFrameB n E).basis))).app
          (op ⦋0⦌) T := by
  let _ := liftedCompHom C χ
  have h := forget_liftedTheoriesToFixedPoints C hφ u p hp T
  rw [h]
  exact evalPoint_liftedEvalFrames C (φ p : OrthonormalFrameB n E).proj
    (φ p : OrthonormalFrameB n E).basis (op ⦋0⦌) T

end Frames

/-- Example 2.4.28 of the source, in a group: in dimension one, where some element of `G` goes to
the reflection of the line, the family of a theory takes at every point of `P` a framed theory
whose value at the point is its own inverse, a self-dual object. -/
theorem evalPoint_liftedTheoriesToFixedPoints_selfDual {X : Type} [TopologicalSpace X]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E] {A : Type} [AddCommGroup A]
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {P : Type} [TopologicalSpace P] [MulAction G P]
    [ContinuousSMul G P] {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle 1 E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin 1) ℝ) pr φ)
    (g : G) (hg : χ g = -1) (p : P)
    (T : (symmMonoidalFun (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) :
    letI := liftedCompHom ((gammaConst 1).obj (AddCommMonCat.of A)) χ
    let a := gammaConst.toElement ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app
      (op ⦋0⦌) (((liftedTheoriesToFixedPoints E ((gammaConst 1).obj (AddCommMonCat.of A)) χ
        hφ).app (op ⦋0⦌) T).1.app (op ⦋0⦌) (𝟙 _) (ULift.up (ContinuousMap.const _ p))))
    a = -a := by
  let _ := liftedCompHom ((gammaConst 1).obj (AddCommMonCat.of A)) χ
  let C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 := (gammaConst 1).obj (AddCommMonCat.of A)
  let T' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1) C).Obj :=
    (compare (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1) C).app (op ⦋0⦌) T
  intro a
  have ha : a = gammaConst.toElement ((PBordStrGamma.evalPoint
      (φ p : OrthonormalFrameB 1 E).proj (φ p : OrthonormalFrameB 1 E).basis C).app
        (op ⦋0⦌) T') := by
    refine congrArg gammaConst.toElement
      ((evalPoint_liftedTheoriesToFixedPoints C hφ p (op ⦋0⦌) T).trans ?_)
    rw [PointEvaluationSanity.strEvalPoint_eq_evalObj]
    exact (congrArg (fun f => f.app (op ⦋0⦌) T) (compare_evalObj C _)).symm
  have : PathConnectedSpace P := by
    have := hφ.2.1.2 0 p
    exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨⟦p⟧⟩, ⟨fun a c =>
      (HomotopyGroup.pi0EquivZerothHomotopy (X := P) (x := p)).symm.injective
        (Subsingleton.elim _ _)⟩⟩
  have hj : Joined (φ p : OrthonormalFrameB 1 E)
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • (φ p : OrthonormalFrameB 1 E)) := by
    have h := (PathConnectedSpace.joined p (g • p)).map hφ.2.2.1
    rw [hφ.2.2.2.2] at h
    exact hg ▸ h
  have e := congrArg (π₀DiscreteEquiv (Fin 1 → A))
    (PointEvaluationSanity.π₀_mk_strEvalPoint_eq_of_joined T' hj)
  erw [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at e
  rw [ha]
  exact eq_neg_of_add_eq_zero_left ((congrArg (_ + ·) (congrArg gammaConst.toElement e)).trans
    (PointEvaluationSanity.strEvalPoint_add_neg_frame T' (φ p : OrthonormalFrameB 1 E)))

/-- For the translations of the line by the multiples of `2π`, the Möbius bundle over the circle
gives a classifying pair whose homomorphism to `O(1)` reaches the reflection, so there the family
of every theory in a group takes self-dual values (Example 2.4.28). -/
theorem exists_selfDual_mobius (A : Type) [AddCommGroup A] :
    ∃ (χ : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) →ₜ*
        Matrix.orthogonalGroup (Fin 1) ℝ)
      (_ : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))) ℝ)
      (φ : ℝ → (Bundle.orthonormalFrameBundle 1 MobiusLine).TotalSpace)
      (hφ : IsClassifyingReduction
        (χ : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) →*
          Matrix.orthogonalGroup (Fin 1) ℝ) Circle.exp φ),
      (∃ g, χ g = -1) ∧ ∀ (t : ℝ)
        (T : (symmMonoidalFun (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          MobiusLine 1 1)) ((gammaConst 1).obj (AddCommMonCat.of A))).Obj),
        letI := liftedCompHom ((gammaConst 1).obj (AddCommMonCat.of A)) χ
        let a := gammaConst.toElement ((liftedEvalPoint 1
          ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
            (((liftedTheoriesToFixedPoints MobiusLine ((gammaConst 1).obj (AddCommMonCat.of A)) χ
              hφ).app (op ⦋0⦌) T).1.app (op ⦋0⦌) (𝟙 _)
                (ULift.up (ContinuousMap.const _ t))))
        a = -a := by
  let G := Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))
  let τ : G → ℝ := fun g => ((Multiplicative.toAdd g : AddSubgroup.zmultiples (2 * Real.pi)) : ℝ)
  have hτc : Continuous τ := continuous_subtype_val.comp continuous_toAdd
  have hc : ContinuousSMul G ℝ := ⟨(hτc.comp continuous_fst).add continuous_snd⟩
  have hsin : ∀ g : G, Real.sin (τ g / 2) = 0 := fun g => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
      (Multiplicative.toAdd g : AddSubgroup.zmultiples (2 * Real.pi)).2
    rw [show τ g / 2 = m * Real.pi by simp only [τ, ← hm, zsmul_eq_mul]; ring]
    exact Real.sin_int_mul_pi m
  have hcos : ∀ g : G, Real.cos (τ g / 2) * Real.cos (τ g / 2) = 1 := fun g => by
    nlinarith [Real.sin_sq_add_cos_sq (τ g / 2), hsin g]
  let χ₀ : G →* Matrix.orthogonalGroup (Fin 1) ℝ :=
    { toFun := fun g => ⟨Matrix.diagonal fun _ => Real.cos (τ g / 2), by
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun _ => hcos g)⟩
      map_one' := Subtype.ext (by simp [τ])
      map_mul' := fun g h => Subtype.ext (by
        change Matrix.diagonal (fun _ => Real.cos ((τ g + τ h) / 2)) =
          Matrix.diagonal (fun _ : Fin 1 => Real.cos (τ g / 2)) *
            Matrix.diagonal fun _ => Real.cos (τ h / 2)
        rw [Matrix.diagonal_mul_diagonal, add_div, Real.cos_add, hsin g, zero_mul, sub_zero]) }
  let χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ :=
    ⟨χ₀, Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun _ =>
      Real.continuous_cos.comp (hτc.div_const 2))) _⟩
  have hpr : IsPrincipalBundle G Circle.exp :=
    (Circle.isAddQuotientCoveringMap_exp.toMultiplicative _).isPrincipalBundle
  have hφ : IsClassifyingReduction χ₀ Circle.exp
      (fun t : ℝ => FrameBundleSanity.rootFrame (Circle.exp (t / 2))) := by
    refine ⟨hpr, ⟨⟨0⟩, fun k p => ClassifyingReductionSanity.subsingleton_pi_of_module k p⟩,
      FrameBundleSanity.continuous_rootFrame.comp (Circle.exp.continuous.comp
        (continuous_id.div_const 2)), fun t => ?_, fun g t => ?_⟩
    · rw [FrameBundleSanity.proj_rootFrame, ← Circle.exp_add, add_halves]
    · have h : (g • t : ℝ) / 2 = τ g / 2 + t / 2 := add_div _ _ _
      have he : (Circle.exp (τ g / 2) : ℂ) = (Real.cos (τ g / 2) : ℂ) := by
        rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hsin g, Complex.ofReal_zero, zero_mul, add_zero]
      change FrameBundleSanity.rootFrame (Circle.exp ((g • t : ℝ) / 2)) = χ₀ g • _
      rw [h, Circle.exp_add]
      rcases mul_self_eq_one_iff.1 (hcos g) with h1 | h1
      · have hg : χ₀ g = 1 := Subtype.ext (by
          change Matrix.diagonal (fun _ => Real.cos (τ g / 2)) = (1 : Matrix (Fin 1) (Fin 1) ℝ)
          rw [h1, Matrix.diagonal_one])
        rw [hg, one_smul, show Circle.exp (τ g / 2) = 1 from Circle.ext (by simp [he, h1]),
          one_mul]
      · have hg : χ₀ g = -1 := Subtype.ext (by
          change Matrix.diagonal (fun _ => Real.cos (τ g / 2)) =
            -(1 : Matrix (Fin 1) (Fin 1) ℝ)
          rw [h1, ← Matrix.diagonal_one, Matrix.diagonal_neg])
        rw [hg, FrameBundleSanity.neg_one_smul_rootFrame,
          show Circle.exp (τ g / 2) = -1 from Circle.ext (by simp [he, h1]), neg_one_mul]
  have hg : χ (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩) = -1 :=
    Subtype.ext (by
      change Matrix.diagonal (fun _ => Real.cos (2 * Real.pi / 2)) =
        -(1 : Matrix (Fin 1) (Fin 1) ℝ)
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_pi, ← Matrix.diagonal_one,
        Matrix.diagonal_neg])
  exact ⟨χ, hc, _, hφ, ⟨_, hg⟩,
    fun t T => evalPoint_liftedTheoriesToFixedPoints_selfDual (χ := χ) hφ _ hg t T⟩

/-- For the trivial group, the point and its standard frame, the fixed point of a theory has as
value at the point the value of the theory at the point with the standard frame. -/
theorem evalPoint_forget_standardFrame (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1)
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1}))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1}))) _⦋0⦌)
    (T : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) 1 1)) C).Obj) :
    letI := liftedCompHom C (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)
    (liftedEvalPoint 1 C).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1})) _).app (op ⦋0⦌)
          ((liftedTheoriesToFixedPoints (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) C
            (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)
            (isClassifyingReduction_standardFrame 1) ≫
              pullbackToUniversalSpace u _).app (op ⦋0⦌) T)) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point
        (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))
        PUnit.unit (standardFrame.{0} 1).basis))).app (op ⦋0⦌) T := by
  refine evalPoint_forget_liftedTheoriesToFixedPoints (n := 1) (χ := 1) C
    (isClassifyingReduction_standardFrame 1) u PUnit.unit ?_ T
  exact congrArg ULift.up (ContinuousMap.ext fun _ => Subsingleton.elim _ _)

/-- For the trivial group over the point, whose bundle of frames is reduced by the standard frame,
the family of a framed theory takes the theory itself as value at the point. -/
theorem liftedTheoriesToFixedPoints_standardFrame (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) n n)) C).core.obj k) :
    ((liftedTheoriesToFixedPoints (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) C
        (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (isClassifyingReduction_standardFrame n)).app k T).1.app k (𝟙 k)
        (ULift.up (ContinuousMap.const _ PUnit.unit)) = T :=
  liftedEvalFrames_standardFrame n C k T

section PointTarget

/-- The one-point target in the universe `w`. -/
abbrev pointTarget (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (discrete.obj PUnit.{w + 1}))

/-- Theories with values in the one-point target have one simplex in each dimension. -/
theorem subsingleton_core_pointTarget {n : ℕ} (S : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (q : SimplexCategoryᵒᵖ) : Subsingleton ((symmMonoidalFun S (pointTarget n)).core.obj q) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{w + 1}) _ _))⟩

/-- The constant theory with values in the one-point target. -/
def pointTheory {n : ℕ} (S : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun S (pointTarget n)).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj PUnit.{w + 1}) PUnit.unit } }

/-- The one-point target is symmetric monoidal complete with duals in every universe, and
evaluation of lifted theories at the point is a weak equivalence for it. -/
theorem isWeakEquivalence_liftedEvalPoint_point (n : ℕ) :
    IsSymmetricMonoidalComplete (pointTarget.{w} n) ∧ HasDuals (pointTarget.{w} n) ∧
      IsWeakEquivalence (liftedEvalPoint n (pointTarget.{w} n)) := by
  refine ⟨(GammaCompleteSanity.isSymmetricMonoidalComplete_const_discrete_iff n _).2
    ⟨inferInstance⟩,
    hasDuals_const_point n, ?_⟩
  have : IsIso (liftedEvalPoint n (pointTarget.{w} n)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (pointTheory _),
        Subsingleton.elim (α := PUnit.{w + 1}) _ _⟩⟩
  exact isWeakEquivalence_of_isIso _

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- For the one-point target restriction along the frames is a weak equivalence in every
universe. -/
theorem isWeakEquivalence_liftedEvalFrames_point :
    IsWeakEquivalence (liftedEvalFrames n E (pointTarget.{w} n)) := by
  have : IsIso (liftedEvalFrames n E (pointTarget.{w} n)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (pointTheory _),
        Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun _ =>
          ConcreteCategory.hom_ext _ _ fun _ => (subsingleton_core_pointTarget _ c).elim _ _))⟩⟩
  exact isWeakEquivalence_of_isIso _

/-- For the one-point target the passage to homotopy fixed points is a weak equivalence in every
universe. -/
theorem isWeakEquivalence_liftedTheoriesToFixedPoints_point {G : Type} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {P : Type}
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] {pr : P → X}
    {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    letI := liftedCompHom (pointTarget.{w} n) χ
    IsWeakEquivalence (liftedTheoriesToFixedPoints E (pointTarget.{w} n) χ hφ ≫
      pullbackToUniversalSpace u _) := by
  let _ := liftedCompHom (pointTarget.{w} n) χ
  have : IsIso (liftedTheoriesToFixedPoints E (pointTarget.{w} n) χ hφ ≫
      pullbackToUniversalSpace u _) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (pointTheory _),
        Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun _ =>
          ConcreteCategory.hom_ext _ _ fun _ => (subsingleton_core_pointTarget _ c).elim _ _))⟩⟩
  exact isWeakEquivalence_of_isIso _

end PointTarget

section Circle

open ClassifyingReductionSanity

/-- For the integers acting on the line, over the circle with the rotation, the fixed point of the
identity theory depends on the equivariant map from the universal space: maps over `0` and over `1`
give different values at the point, those of the standard and of the rotated frame. -/
theorem exists_evalPoint_forget_circle_ne :
    ∃ (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ)
      (_ : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ)
      (hφ : IsClassifyingReduction
        (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Matrix.orthogonalGroup (Fin 2) ℝ)
        ((↑) : ℝ → UnitAddCircle)
        (fun t : ℝ =>
          rotation (Multiplicative.ofAdd t) • ClassifyingReductionSanity.standardFrame t))
      (u u' : (homotopyFixedPoints
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))) _⦋0⦌),
      (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →*
          Matrix.orthogonalGroup (Fin 2) ℝ) ≠ 1 ∧
      (letI := liftedCompHom (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)) χ
       (liftedEvalPoint 2 _).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
            ((liftedTheoriesToFixedPoints _ _ χ hφ ≫ pullbackToUniversalSpace u _).app (op ⦋0⦌)
              (symmMonoidalFun.ofNatTrans (𝟙 _)))) ≠
        (liftedEvalPoint 2 _).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
            ((liftedTheoriesToFixedPoints _ _ χ hφ ≫ pullbackToUniversalSpace u' _).app (op ⦋0⦌)
              (symmMonoidalFun.ofNatTrans (𝟙 _))))) := by
  have hc : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ :=
    ⟨((continuous_subtype_val.comp (continuous_toAdd.comp continuous_fst)).add continuous_snd)⟩
  let χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨rotationInt, continuous_rotation.comp
      (continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd))⟩
  let τ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) → ℝ := fun g =>
    ((Multiplicative.toAdd g : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)
  have hτ : ∀ (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (t : ℝ), g • t = τ g + t :=
    fun _ _ => rfl
  obtain ⟨u, hu⟩ := exists_lift_fixedPoint.{w} _ _ (extSing.translationFixedPoint τ hτ 0)
  obtain ⟨u', hu'⟩ := exists_lift_fixedPoint.{w} _ _ (extSing.translationFixedPoint τ hτ 1)
  refine ⟨χ, hc, circle_rotation.1, u, u', circle_rotation.2, fun h => ?_⟩
  have key : ∀ (v : ℝ) (u₀ : (homotopyFixedPoints
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))) _⦋0⦌),
      (∀ (c : SimplexCategoryᵒᵖ) (θ : op ⦋0⦌ ⟶ c) (e : _),
        u₀.1.app c θ (fun i => ULift.up (e i)) =
          ULift.up ((extSing.translationFixedPoint τ hτ v).1.app c θ e)) →
      u₀.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _) = ULift.up (ContinuousMap.const _ v) :=
    fun v u₀ h₀ => (h₀ (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _)).trans (congrArg ULift.up
      ((homotopyFixedPoints.forget_app_apply _ _ _ _).symm.trans
        (extSing.forget_translationFixedPoint τ hτ v)))
  have e0 := evalPoint_forget_liftedTheoriesToFixedPoints (χ := χ) _ circle_rotation.1 u 0
    (key 0 u hu) (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordStrGamma
      (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2))))
  have e1 := evalPoint_forget_liftedTheoriesToFixedPoints (χ := χ) _ circle_rotation.1 u' 1
    (key 1 u' hu') (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordStrGamma
      (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2))))
  have e2 := congrArg ULift.down
    ((MonoidalFunSanity.evalObj_ofNatTrans _ _).symm.trans
      ((e0.symm.trans (h.trans e1)).trans (MonoidalFunSanity.evalObj_ofNatTrans _ _)))
  have inj : ∀ p q : OrthonormalFrameB 2 (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))),
      PBordStrGamma.point p.proj p.basis = PBordStrGamma.point q.proj q.basis → p = q := by
    rintro ⟨x, b⟩ ⟨y, b'⟩ hp
    obtain rfl : x = y := FramedPointSanity.strPoint_proj_injective hp
    exact congrArg _ (FramedPointSanity.strPoint_injective x hp)
  have h1 : (1 : ℝ) = (Multiplicative.ofAdd
      (⟨1, AddSubgroup.mem_zmultiples 1⟩ : AddSubgroup.zmultiples (1 : ℝ))) • (0 : ℝ) :=
    (add_zero 1).symm
  have hg := (map_smul_eq_iff circle_rotation.1 (Multiplicative.ofAdd
      (⟨1, AddSubgroup.mem_zmultiples 1⟩ : AddSubgroup.zmultiples (1 : ℝ))) 0).1
    (by rw [← h1]; exact (inj _ _ e2).symm)
  have h2 := congrArg (fun m : Matrix.orthogonalGroup (Fin 2) ℝ =>
    (m : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hg
  have h3 : Real.cos 1 = 1 := by simpa [rotationInt, ClassifyingReductionSanity.rotation] using h2
  exact one_ne_zero ((Real.cos_eq_one_iff_of_lt_of_lt (x := 1) (by linarith [Real.pi_pos])
    (by linarith [Real.two_le_pi])).mp h3)

/-- For the integers acting on the line, over the circle, the map to homotopy fixed points depends
on the equivariant map from the universal space: two choices give different maps. -/
theorem exists_liftedTheoriesToFixedPoints_ne :
    ∃ (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ)
      (_ : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ)
      (φ : ℝ → (Bundle.orthonormalFrameBundle 2
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))).TotalSpace)
      (hφ : IsClassifyingReduction
        (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Matrix.orthogonalGroup (Fin 2) ℝ)
        ((↑) : ℝ → UnitAddCircle) φ)
      (u u' : (homotopyFixedPoints
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))) _⦋0⦌),
      letI := liftedCompHom (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)) χ
      liftedTheoriesToFixedPoints (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))
          (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)) χ hφ ≫
          pullbackToUniversalSpace u _ ≠
        liftedTheoriesToFixedPoints _ _ χ hφ ≫ pullbackToUniversalSpace u' _ := by
  obtain ⟨χ, hc, hφ, u, u', -, h⟩ := exists_evalPoint_forget_circle_ne.{w}
  exact ⟨χ, hc, _, hφ, u, u', fun e => h (by rw [e])⟩

end Circle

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
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m K l) :
    (p.frame β').postcomp _ hΦ = p.frame β :=
  (StableStrTuple.postcomp_postcomp (isFibrewiseIso_frameTotal β') hΦ p).trans
    (StableStrTuple.postcomp_congr (funext fun q => by
      unfold frameTotal
      rw [hβ q.1]
      rfl) _ _ p)

end BaseChange

end AnyUniverseSanity

end CobordismLurie
