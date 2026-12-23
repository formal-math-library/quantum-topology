/-
Field theories on bordisms with an (X, E)-structure, restricted to the points with a frame.
-/
import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FrameRestriction

/-!
# The values of a field theory at the points with the structure of a frame

Every orthonormal frame of a vector bundle `E` over `X` makes the manifold consisting of one point
into a manifold with an `(X, E)`-structure.  So a field theory `Z` on bordisms with such structures
gives the map that sends a frame to the value of `Z` at the point with the structure of that frame.
This map is `PBordStrGamma.evalFrames` followed by evaluation at the framed point.

## Main definitions

* `HigherCat.symmMonoidalFun.value A B`: the value `Z(x)` of a symmetric monoidal functor at an
  object, for simplices `Z` of functors and `x` of objects of the same dimension.
* `HigherBord.PBordStrGamma.framePoints n E`: the points with the structures of the frames.
* `HigherBord.PBordStrGamma.frameValues n E C`: a field theory `Z` goes to the map that sends a
  frame to the value of `Z` at the point with the structure of that frame.

## Main results

* `HigherBord.PBordStrGamma.evalFrames_comp_evalPoint`: `evalFrames` followed by evaluation at the
  framed point is `frameValues`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat.symmMonoidalFun

variable {n : ℕ}

/-- The value of symmetric monoidal functors at objects: the map of simplicial sets that sends a
simplex `Z` of functors from `A` to `B` and a simplex `x` of objects of `A⟨1⟩` of the same dimension
to the simplex of objects of `B⟨1⟩` that is `Z(x)` at every parameter. -/
def value (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A B).core ⊗ (A.obj (1 : ℕ)).core ⟶ (B.obj (1 : ℕ)).core :=
  lift (lift (snd _ _) (SSet.const (ULift.up (Quot.mk _ (toZero (zeroIndex n))))))
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (fst _ _)) ≫
    coherentNat.universal (Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) (Functor.uncurry.obj B) 0
      (ComposableArrows.mk₀ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _))

/-- At one object `p` the value is the evaluation of functors at `p`. -/
theorem lift_const_value {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    lift (𝟙 _) (SSet.const p) ≫ value A B = evalObj B p := by
  rw [evalObj_eq]
  rfl

/-- The value at `p` of the restriction of functors along a pairing `j` is their value at the
objects that `j` makes of `p`. -/
theorem evalObj_pair {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {S : SSet.{u}}
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj)
    {c : SimplexCategoryᵒᵖ} (Z : (symmMonoidalFun A' B).core.obj c) (s : S.obj c) :
    (evalObj B p).app c ((pair j hmap happ B).app c (Z, s)) =
      (value A' B).app c
        (Z, (lift (SSet.const p) (𝟙 S) ≫ j (1 : ℕ) (op (zeroIndex n))).app c s) := by
  rw [evalObj_eq]
  have h : (SSet.yonedaEquiv.symm s : _ ⟶ S).app c (SSet.stdSimplex.objEquiv.symm (𝟙 c.unop)) = s :=
    SSet.yonedaEquiv.apply_symm_apply s
  change (Z.1 0 (ComposableArrows.mk₀ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _))).app c
    ⟨⟨(j (1 : ℕ) (op (zeroIndex n))).app c (((SSet.const p : S ⟶ _).app c s),
      (SSet.yonedaEquiv.symm s : _ ⟶ S).app c (SSet.stdSimplex.objEquiv.symm (𝟙 c.unop))), _⟩,
      _, SSet.stdSimplex.objEquiv.symm (𝟙 c.unop)⟩ = _
  rw [h]
  rfl

end HigherCat.symmMonoidalFun

namespace HigherBord.PBordStrGamma

open HigherCat

variable (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The points with the `(X, E)`-structures of the frames of `E`: the map of simplicial sets from
the bundle of orthonormal frames of `E` to the objects of the bordisms with an `(X, E)`-structure
that sends a frame to the manifold consisting of one point with the structure of that frame. A
simplex of frames goes to the point with, over every parameter, the structure of the frame there. -/
noncomputable def framePoints :
    ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.orthonormalFrameBundle n E).TotalSpace ⟶
      NUpleSimplicialSpace.core ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)) :=
  lift (SSet.const (PBordFrGamma.point n)) (𝟙 _) ≫
    PBordFrGamma.frame E (1 : ℕ) (op (zeroIndex n))

/-- The point of one frame. -/
theorem framePoints_app_const (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    (framePoints n E).app (op ⦋0⦌) (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
      (Bundle.orthonormalFrameBundle n E).TotalSpace)) = point x b := by
  have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  refine Eq.trans ?_ (StableStrTuple.frame_point (E := E) (Bundle.TotalSpace.mk x b))
  change StableStrTuple.frame _ (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n)) |>.map
    (⦋0⦌.const ⦋0⦌ 0).op (PBordFrGamma.point n)) = _
  rw [e, op_id, Functor.map_id_apply]
  rfl

/-- **The values at the points.**  The framed theories that a simplex `T` of field theories assigns
to a simplex `β` of frames have, at the framed point, the values of `T` at the points with the
structures of these frames. -/
theorem evalPoint_evalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {k c : SimplexCategoryᵒᵖ} (θ : k ⟶ c)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (β : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace).obj c) :
    (PBordFrGamma.evalPoint n C).app c (((evalFrames n E C).app k T).1.app c θ β) =
      (symmMonoidalFun.value _ C).app c
        ((symmMonoidalFun _ C).core.map θ T, (framePoints n E).app c β) :=
  symmMonoidalFun.evalObj_pair (PBordFrGamma.frame E) (fun m _ _ g => PBordFrGamma.frame_map m g)
    (fun _ _ f K => PBordFrGamma.frame_app f K) C (PBordFrGamma.point n) _ β

/-- The values at the points of a field theory on bordisms with an `(X, E)`-structure: the map of
simplicial sets that sends `Z` to the map from the bundle of orthonormal frames of `E` to the
objects of `C` with the value `Z(∗)` at a frame, `∗` being the point with the structure of that
frame. -/
noncomputable def frameValues (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      (ihom (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj (C.obj (1 : ℕ)).core :=
  MonoidalClosed.curry (framePoints n E ▷ _ ≫ (β_ _ _).hom ≫ symmMonoidalFun.value _ C)

/-- At one frame the value is the evaluation at the point with the structure of that frame. -/
theorem frameValues_app_const (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) {k c : SimplexCategoryᵒᵖ} (θ : k ⟶ c)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k) :
    ((frameValues n E C).app k T).app c θ (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
      (Bundle.orthonormalFrameBundle n E).TotalSpace)) =
        (evalPoint x b C).app c ((symmMonoidalFun _ C).core.map θ T) := by
  let s : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace).obj (op ⦋0⦌) :=
    ContinuousMap.const _ (Bundle.TotalSpace.mk x b)
  have h := ConcreteCategory.congr_hom ((framePoints n E).naturality (c.unop.const ⦋0⦌ 0).op) s
  have h' := ConcreteCategory.congr_hom (congrArg (fun f => f.app c)
    (symmMonoidalFun.lift_const_value C (point x b))) ((symmMonoidalFun _ C).core.map θ T)
  refine Eq.trans (congrArg (fun q => (symmMonoidalFun.value _ C).app c
    ((symmMonoidalFun _ C).core.map θ T, q)) (h.trans ?_)) h'
  exact congrArg ((NUpleSimplicialSpace.core
    ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))).map
      (c.unop.const ⦋0⦌ 0).op) (framePoints_app_const n E x b)

/-- **Restriction to the points.** The equivariant map from the frames to the framed theories that
is assigned to a field theory, followed by evaluation at the framed point, is the map of its values
at the points with the structures of the frames. -/
theorem evalFrames_comp_evalPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    evalFrames n E C ≫ (equivariantHom
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace)
          (symmMonoidalFun (PBordFrGamma n n) C).core).ι ≫
        (ihom _).map (PBordFrGamma.evalPoint n C) = frameValues n E C := by
  ext k T
  refine Functor.HomObj.ext (funext fun c => funext fun θ => ?_)
  ext β
  exact evalPoint_evalFrames n E C θ T β

end HigherBord.PBordStrGamma
