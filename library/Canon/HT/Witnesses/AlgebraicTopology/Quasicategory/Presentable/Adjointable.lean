import Canon.AlgebraicTopology.Quasicategory.Presentable.Adjointable
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Bicategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Presentable.Adjointable

section ArrowLeftAdjoint

variable {C D : Type*} [Category C] [Category D] [HasPushouts D] (G : D ⥤ Arrow C)
  {LP LQ : C ⥤ D} (adjP : LP ⊣ G ⋙ Arrow.leftFunc) (adjQ : LQ ⊣ G ⋙ Arrow.rightFunc)

/-- The comparison `L_Q X ⟶ L_P X`, the transpose of `X ⟶ P(L_P X) ⟶ Q(L_P X)`. -/
def arrowSigma (X : C) : LQ.obj X ⟶ LP.obj X :=
  (adjQ.homEquiv _ _).symm (adjP.unit.app X ≫ (G.obj (LP.obj X)).hom)

omit [HasPushouts D] in
/-- Transposing `σ_X ≫ u` along `L_Q ⊣ Q` is `u^♭ ≫ G(W).hom`. -/
theorem arrowSigma_homEquiv {X : C} {W : D} (u : LP.obj X ⟶ W) :
    adjQ.homEquiv _ _ (arrowSigma G adjP adjQ X ≫ u) = adjP.homEquiv _ _ u ≫ (G.obj W).hom := by
  refine (adjQ.homEquiv_naturality_right _ _).trans ?_
  refine (congrArg (· ≫ (G.map u).right) ((adjQ.homEquiv _ _).apply_symm_apply _)).trans ?_
  refine (Category.assoc _ _ _).trans ((whisker_eq _ (G.map u).w.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (G.obj W).hom) (adjP.homEquiv_unit _ _ _).symm)

/-- The value `L_P X ⊔_{L_Q X} L_Q Y` of the left adjoint at `f : X ⟶ Y`. -/
noncomputable abbrev arrowLeftObj (f : Arrow C) : D :=
  pushout (arrowSigma G adjP adjQ f.left) (LQ.map f.hom)

/-- Maps out of the pushout are maps of arrows into `G(W)`. -/
noncomputable def arrowLeftHomEquiv (f : Arrow C) (W : D) :
    (arrowLeftObj G adjP adjQ f ⟶ W) ≃ (f ⟶ G.obj W) where
  toFun g := Arrow.homMk (adjP.homEquiv _ _ (pushout.inl _ _ ≫ g))
    (adjQ.homEquiv _ _ (pushout.inr _ _ ≫ g)) (by
      refine (arrowSigma_homEquiv G adjP adjQ _).symm.trans ?_
      refine (congrArg (adjQ.homEquiv _ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) pushout.condition).trans (Category.assoc _ _ _)))).trans ?_
      exact adjQ.homEquiv_naturality_left _ _)
  invFun φ := pushout.desc ((adjP.homEquiv _ _).symm φ.left) ((adjQ.homEquiv _ _).symm φ.right)
    ((adjQ.homEquiv _ _).injective (by
      refine (arrowSigma_homEquiv G adjP adjQ _).trans ?_
      refine (congrArg (· ≫ (G.obj W).hom) ((adjP.homEquiv _ _).apply_symm_apply _)).trans ?_
      refine φ.w.trans ?_
      refine Eq.trans ?_ (adjQ.homEquiv_naturality_left _ _).symm
      exact congrArg (f.hom ≫ ·) ((adjQ.homEquiv _ _).apply_symm_apply _).symm))
  left_inv g := by
    apply pushout.hom_ext
    · exact (pushout.inl_desc _ _ _).trans ((adjP.homEquiv _ _).symm_apply_apply _)
    · exact (pushout.inr_desc _ _ _).trans ((adjQ.homEquiv _ _).symm_apply_apply _)
  right_inv φ := by
    apply Arrow.hom_ext
    · exact (congrArg (adjP.homEquiv _ _) (pushout.inl_desc _ _ _)).trans
        ((adjP.homEquiv _ _).apply_symm_apply _)
    · exact (congrArg (adjQ.homEquiv _ _) (pushout.inr_desc _ _ _)).trans
        ((adjQ.homEquiv _ _).apply_symm_apply _)

/-- The left adjoint of `G`. -/
noncomputable def arrowLeft : Arrow C ⥤ D :=
  Adjunction.leftAdjointOfEquiv (arrowLeftHomEquiv G adjP adjQ) (fun f W W' g h => by
    apply Arrow.hom_ext
    · exact (congrArg (adjP.homEquiv _ _) (Category.assoc _ _ _).symm).trans
        (adjP.homEquiv_naturality_right _ g)
    · exact (congrArg (adjQ.homEquiv _ _) (Category.assoc _ _ _).symm).trans
        (adjQ.homEquiv_naturality_right _ g))

/-- `L_P ⊔_{L_Q} L_Q ⊣ G`. -/
noncomputable def arrowLeftAdj : arrowLeft G adjP adjQ ⊣ G :=
  Adjunction.adjunctionOfEquivLeft _ _

end ArrowLeftAdjoint

/-- `p^* ⊣ p_*`, with `p^*(X) = Δ¹ × X` over `Δ¹ × A`. -/
noncomputable def projPullbackAdj (A : SSet.{u}) :
    Over.map (curry (𝟙 (Δ[1] ⊗ A))) ⋙
        Over.post (tensorLeft Δ[1]) ⋙ Over.map ((ihom.adjunction Δ[1]).counit.app (Δ[1] ⊗ A)) ⊣
      SSet.tStar A ⋙ Arrow.leftFunc :=
  (Over.mapPullbackAdj (curry (𝟙 (Δ[1] ⊗ A)))).comp
    (Over.postAdjunctionRight (ihom.adjunction Δ[1]))

/-- `c_{1,!} ⊣ c_1^*`, with `c_{1,!}(X) = {1} × X`. -/
noncomputable def endpointAdj (A : SSet.{u}) :
    Over.map (SSet.endpointSection A 1) ⊣ SSet.tStar A ⋙ Arrow.rightFunc :=
  Over.mapPullbackAdj (SSet.endpointSection A 1)

/-- The adjunction `t_! ⊣ t^*` over any simplicial set `A`, with
`t_!(X ⟶ Y) = (Δ¹ × X) ⊔_{{1} × X} ({1} × Y)`. -/
noncomputable def arrowSliceAdjunction (A : SSet.{u}) : SSet.ArrowSliceAdjunction A where
  tShriek := arrowLeft (SSet.tStar A) (projPullbackAdj A) (endpointAdj A)
  adj := arrowLeftAdj (SSet.tStar A) (projPullbackAdj A) (endpointAdj A)

/-- `t_!(X ⟶ Y)` is the pushout of `Δ¹ × X ← {1} × X ⟶ {1} × Y`. -/
theorem arrowSliceAdjunction_tShriek_obj (A : SSet.{u}) (f : Arrow (Over A)) :
    (arrowSliceAdjunction A).tShriek.obj f =
      pushout (arrowSigma (SSet.tStar A) (projPullbackAdj A) (endpointAdj A) f.left)
        ((Over.map (SSet.endpointSection A 1)).map f.hom) :=
  rfl

/-- Witness: `t_! ⊣ t^* : Arr(sSet/Δ¹) ⇄ sSet/(Δ¹ × Δ¹)`, Cisinski, Higher Categories and
Homotopical Algebra, (5.4.2.2), at `A = Δ¹`, with
`t_!(X ⟶ Y) = (Δ¹ × X) ⊔_{{1} × X} ({1} × Y)`. -/
noncomputable def arrowSliceAdjInterval : SSet.ArrowSliceAdjunction (Δ[1] : SSet.{u}) :=
  arrowSliceAdjunction Δ[1]

/-- The ∞-category `N([n])`, the nerve of the poset `[n]`. -/
def nerveFinQCat (n : ℕ) : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin (n + 1))), inferInstance⟩

/-- The functor `Δ¹ → Cat∞` constant at `N([n])`, with identity transition functors. -/
def constNerveFin (n : ℕ) : SSet.CatValuedFunctor (Δ[1] : SSet.{u}) where
  obj _ := nerveFinQCat n
  map _ := 𝟙 _

/-- The face functor `N(d⁰) : N([1]) ⟶ N([2])`, `i ↦ i + 1`. -/
def faceNerve : nerveFinQCat.{u} 1 ⟶ nerveFinQCat.{u} 2 :=
  ObjectProperty.homMk (nerveMap (Monotone.functor (f := fun i : ULift.{u} (Fin 2) =>
    (ULift.up i.down.succ : ULift.{u} (Fin 3))) fun _ _ h => Fin.succ_le_succ_iff.2 h))

end HT.Witnesses.AlgebraicTopology.Quasicategory.Presentable.Adjointable
