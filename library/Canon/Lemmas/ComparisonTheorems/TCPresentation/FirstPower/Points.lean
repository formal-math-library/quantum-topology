/-
The objects and the 1-morphisms of the infinity-category of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.ShortShapes
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.TrivialFibrations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Cells
import Canon.Lemmas.InfinityCat.CutBaseChange

/-!
# Objects and 1-morphisms are algebras and bimodules

Let `Y` be the `Γ`-object of composite algebras in the rows of a symmetric monoidal category with
higher morphisms.  The first algebras of the points of `Y⟨1⟩` are algebras in the underlying
monoidal infinity-category.  If this has good relative tensor products, then every algebra and every
bimodule in it is one of them.

## Main results

* `ComparisonTheorems.TCPresentation.exists_eq_firstAlgebra`: the first algebras are algebras.
* `ComparisonTheorems.TCPresentation.exists_firstAlgebra_eq_of_isDeltaAlg`: the algebras and the
  bimodules are first algebras.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.TCPresentation

open HigherCat InfinityCat

/-- With one tensor product the inclusion of the axis is the identity. -/
theorem incl_one (k : Fin 1) : DeltaN.incl.{v} k = 𝟭 (DeltaN.{v} 1) := by
  obtain rfl := Subsingleton.elim k 0
  refine Functor.hext (fun X => congrArg DeltaN.of (funext fun j => ?_)) fun X Y f =>
    Function.hfunext rfl fun j j' hj => ?_
  · obtain rfl := Subsingleton.elim j 0
    rfl
  · obtain rfl := eq_of_heq hj
    obtain rfl := Subsingleton.elim j 0
    rfl

section Power

variable {V : SSet.{v}} {q : V ⟶ NFin.{v}} (hq : IsSymmetricMonoidal q)

include hq

/-- The first power of a symmetric monoidal infinity-category has good relative tensor products if
the infinity-category itself has. -/
theorem hasGoodRelativeTensorProducts_deltaPower_one (hg : ∀ (D : SSet.{v}) (r : D ⟶ NDelta.{v} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) :
    IsDeltaMonoidal 1 (deltaPower.proj q 1 (1 : ℕ)) ∧
      ∀ (k : Fin 1) (D : SSet.{v}) (r : D ⟶ NDelta.{v} 1),
        IsUnderlyingMonoidal (deltaPower.proj q 1 (1 : ℕ)) k r →
          HasGoodRelativeTensorProducts r := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{v} 1)
  obtain ⟨e, he, -, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration sq
  refine ⟨he ▸ isDeltaMonoidal_comp_of_rlp hr (isDeltaMonoidal_of_isPullback_cut sq hq),
    fun k D r hk => ?_⟩
  obtain ⟨-, t, sq'⟩ := hk
  have hk : NDelta.incl.{v} k = 𝟙 (NDelta.{v} 1) :=
    congrArg (fun F : DeltaN.{v} 1 ⥤ DeltaN.{v} 1 => nerveMap F.op) (incl_one k)
  rw [hk] at sq'
  have ht : (MorphismProperty.monomorphisms SSet.{v}).rlp t :=
    MorphismProperty.of_isPullback sq'.flip (MorphismProperty.id_mem _ _)
  have hw : (t ≫ e) ≫ pullback.snd q (NDelta.cut.{v} 1) = r := by
    rw [Category.assoc, he, sq'.w, Category.comp_id]
  exact hw ▸ hasGoodRelativeTensorProducts_comp_of_rlp (MorphismProperty.comp_mem _ _ _ ht hr)
    (hg _ _ ⟨_, sq⟩)

variable {I : Fin 1 → SimplexCategory} {C : SSet.{v}} {t : C ⟶ V} {p : C ⟶ NDelta.{v} 1}
  (sq : IsPullback t p q (NDelta.cut.{v} 1))

include sq

/-- The composite algebras in the first power are, by evaluation at the identity, algebras in the
infinity-category with one tensor product that comes from the symmetric monoidal one. -/
theorem exists_isDeltaAlg_of_isComposite
    {c : NDelta.over.{v} I ⟶ (deltaPower q 1 (1 : ℕ) : SSet.{v})}
    (hc : DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ)) I c) :
    ∃ A, IsDeltaAlg (NDelta.overProj I) p A ∧
      A ≫ t = c ≫ lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
        MonoidalClosed.uncurry ((deltaPower q 1 (1 : ℕ)).ι ≫ fst _ _) := by
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration sq
  have := hc.2.2.1
  rw [← he, isDeltaAlg_comp_iff_of_rlp hr] at this
  exact ⟨_, this, by rw [← het, Category.assoc]⟩

/-- If the infinity-category with one tensor product has good relative tensor products, then every
algebra of a short shape in it comes from a composite algebra in the first power. -/
theorem exists_isComposite (hg : ∀ (D : SSet.{v}) (r : D ⟶ NDelta.{v} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (hI : (I 0).len ≤ 1) {A : NDelta.over.{v} I ⟶ C} (hA : IsDeltaAlg (NDelta.overProj I) p A) :
    ∃ c, DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ)) I c ∧
      c ≫ lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
        MonoidalClosed.uncurry ((deltaPower q 1 (1 : ℕ)).ι ≫ fst _ _) = A ≫ t := by
  obtain ⟨hp, hgood⟩ := hasGoodRelativeTensorProducts_deltaPower_one hq hg
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration sq
  obtain ⟨c, -, rfl⟩ := exists_lift_of_rlp_mono hr (⊥ : (NDelta.over.{v} I).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) A (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨c, isComposite_of_le_one hp hgood (fun i => ?_) ?_, by rw [← het, Category.assoc]⟩
  · rwa [Subsingleton.elim i 0]
  · rwa [← he, isDeltaAlg_comp_iff_of_rlp hr]

end Power

open StrongArrows

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{v}} {K : Fin (1 + 1 + m) → SimplexCategory}

/-- The first algebra of a chain of maps between algebras of a row, in terms of the row at
`(0, …, 0)`. -/
theorem firstAlgebra_eq {x : (((rowsAmbient 𝒱 1).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {G : stdSimplex.{v}.obj ((takeFunctor (1 + 1) m).obj K (Fin.last 1)) ⟶
      (rowAlg π 1 (1 : ℕ) ((initFunctor 1).obj ((takeFunctor (1 + 1) m).obj K))
        ((dropFunctor (1 + 1) m).obj K) : SSet.{v})} (hG : G ≫ rowMaps π 1 (1 : ℕ) _ _ = chainMap x)
    {c : NDelta.over.{v} ((initFunctor 1).obj ((takeFunctor (1 + 1) m).obj K)) ⟶
      (deltaPower (π.app (op (zeroIndex m))) 1 (1 : ℕ) : SSet.{v})}
    (hc : degenerate _ c =
      rowValue (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))) :
    firstAlgebra x = (c ≫ lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
      MonoidalClosed.uncurry ((deltaPower (π.app (op (zeroIndex m))) 1 (1 : ℕ)).ι ≫ fst _ _)) ≫
        𝒱.map (toZero _).op := by
  have h₀ : (homVertexEquiv _ _).symm ((chainMap x).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) = degenerate _ c := by
    rw [hc, ← hG]
    rfl
  have h₁ : firstAlgebra x = lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
      MonoidalClosed.uncurry ((homVertexEquiv _ _).symm ((chainMap x).app _
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) ≫ fst _ _) := rfl
  have h₂ : degenerate ((dropFunctor (1 + 1) m).obj K) c ≫ fst _ _ =
      (c ≫ (deltaPower (π.app (op (zeroIndex m))) 1 (1 : ℕ)).ι ≫ fst _ _) ≫
        (ihom (gammaUnder.{v}.obj (op (1 : ℕ)))).map (𝒱.map (toZero _).op) := by
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
  rw [h₁, h₀, h₂, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (fun z => (z ≫ _) ≫ _) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

section Points

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 1}
  (h : IsAlgRowsEmbedding π ι) (hq : IsSymmetricMonoidal (π.app (op (zeroIndex m)))) {C : SSet.{v}}
  {t : C ⟶ 𝒱.obj (op (zeroIndex m))} {p : C ⟶ NDelta.{v} 1}
  (sq : IsPullback t p (π.app (op (zeroIndex m))) (NDelta.cut.{v} 1))

include h hq sq

/-- Let the row at `(0, …, 0)` be a symmetric monoidal infinity-category, and let `p` be the
infinity-category with one tensor product that comes from it.  The first algebras of the points of
`Y⟨1⟩` are algebras in `p`. -/
theorem exists_eq_firstAlgebra (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ A, IsDeltaAlg (NDelta.overProj _) p A ∧
      A ≫ t ≫ 𝒱.map (toZero _).op = firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) := by
  obtain ⟨G, hG⟩ := (exists_cell_iff h _).1 ⟨y, rfl⟩
  obtain ⟨c, hc, e⟩ := exists_degenerate_eq
    (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))
  obtain ⟨A, hA, hA'⟩ := exists_isDeltaAlg_of_isComposite hq sq hc
  exact ⟨A, hA, by rw [firstAlgebra_eq hG e, ← hA', Category.assoc]⟩

/-- If the infinity-category with one tensor product has good relative tensor products, then its
algebras and bimodules are the first algebras of points of `Y⟨1⟩`. -/
theorem exists_firstAlgebra_eq_of_isDeltaAlg (hg : ∀ (D : SSet.{v}) (r : D ⟶ NDelta.{v} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
    (hK : ((initFunctor 1).obj ((takeFunctor (1 + 1) m).obj K) 0).len ≤ 1)
    {A : NDelta.over.{v} ((initFunctor 1).obj ((takeFunctor (1 + 1) m).obj K)) ⟶ C}
    (hA : IsDeltaAlg (NDelta.overProj _) p A) :
    ∃ y, firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) = A ≫ t ≫ 𝒱.map (toZero _).op := by
  obtain ⟨c, hc, e⟩ := exists_isComposite hq sq hg hK hA
  obtain ⟨b, hb⟩ := exists_rowAlg_degenerate h K hc
  obtain ⟨y, hy⟩ := (exists_cell_iff h (chainMap.symm (SSet.const b ≫ rowMaps _ _ _ _ _))).2
    ⟨SSet.const b, (chainMap.apply_symm_apply _).symm⟩
  refine ⟨y, ?_⟩
  rw [hy, firstAlgebra_eq (chainMap.apply_symm_apply _).symm (c := c) (hb.symm.trans ?_), e,
    Category.assoc]
  exact congrArg rowValue (InfinityCat.const_app_vertex b _).symm

end Points

end ComparisonTheorems.TCPresentation
