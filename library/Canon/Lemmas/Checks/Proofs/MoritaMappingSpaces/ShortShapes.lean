import Canon.HigherCat.MoritaObject.Proofs.SegalClause

/-!
# Algebras of short shapes are composite

In a shape with all lengths at most one there is nothing to compose, so every algebra of such a
shape is composite.  An embedding of the uple space of composite algebras shows that restriction
keeps composite algebras.

## Main results

* `Checks.MoritaMapping.isComposite_iff_of_le_one`
* `Checks.MoritaMapping.predStable_isComposite`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace Checks.MoritaMapping

variable {n : ℕ} {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n}

section Span

variable {F : (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} [hF : ∀ c, SSet.Quasicategory (F.obj c)]
  [IsDeltaMonoidal n (diagramBase F)] [SSet.InnerFibration p]
  {φ : E ⟶ C} {ψ : E ⟶ Canon.relativeNerve F} {I : Fin n → SimplexCategory}

/-- Across a span of trivial fibrations to a relative nerve an algebra of a short shape is
composite. -/
theorem isComposite_of_le_one_of_span (hbase : φ ≫ p = ψ ≫ diagramBase F)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase F) k r → HasGoodRelativeTensorProducts r)
    (hI : ∀ i, (I i).len ≤ 1) {A : NDelta.over.{u} I ⟶ C}
    (hA : IsDeltaAlg (NDelta.overProj.{u} I) p A) : DeltaAlg.IsComposite p I A := by
  obtain ⟨M, rfl⟩ := HigherCat.Bridge.exists_lift_over tφ A
  have : SSet.InnerFibration (φ ≫ p) :=
    (innerFibration_comp_iff_of_rlp tφ p).2 inferInstance
  have : SSet.InnerFibration (diagramBase F) :=
    HigherCat.Bridge.innerFibration_diagramBase hF
  rw [← isDeltaAlg_comp_iff_of_rlp tφ, hbase, isDeltaAlg_comp_iff_of_rlp tψ] at hA
  rw [← DeltaAlg.isComposite_comp_iff_of_rlp tφ, hbase, DeltaAlg.isComposite_comp_iff_of_rlp tψ]
  obtain ⟨s, hs⟩ := HigherCat.Bridge.exists_section_of_over (M ≫ ψ) hA.1
  rw [← hs] at hA ⊢
  exact (DeltaAlg.isComposite_sectionAlg_iff s hgood).2
    ⟨(isDeltaAlg_sectionAlg_iff s).1 hA, Canon.isCompositeAlgebra_of_le_one hI s⟩

end Span

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- With good relative tensor products the composite algebras of a short shape are the algebras. -/
theorem isComposite_iff_of_le_one (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {I : Fin n → SimplexCategory} (hI : ∀ i, (I i).len ≤ 1) {A : NDelta.over.{u} I ⟶ C} :
    DeltaAlg.IsComposite p I A ↔ IsDeltaAlg (NDelta.overProj.{u} I) p A := by
  refine ⟨fun h => h.2.2.1, fun hA => ?_⟩
  have := hp
  have : SSet.InnerFibration p := (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1
  obtain ⟨E, φ, χ, hbase, tφ, tχ⟩ :=
    Rectification.exists_straighten_span hp.isCoCartesianFibration
  have hbase' := hbase.trans (comp_reindexIso_inv_diagramBase _ χ).symm
  have tχ' := rlp_comp_reindexIso_inv _ tχ
  have : ∀ c,
      SSet.Quasicategory (((DeltaN.lift.{u} n).op ⋙ Rectification.straighten p).obj c) :=
    (Rectification.enMonoidal hp).isQuasicategory
  have : IsDeltaMonoidal n
      (diagramBase ((DeltaN.lift.{u} n).op ⋙ Rectification.straighten p)) :=
    isDeltaMonoidal_diagramBase (Rectification.enMonoidal hp)
  refine isComposite_of_le_one_of_span hbase' tφ tχ' ?_ hI hA
  refine (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tχ' _).1 ?_
  rw [← hbase']
  exact (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ p).2 hg

/-- Every morphism of shapes is the initial part of a morphism of indices. -/
theorem exists_initFunctor_map_eq {K K' : Fin (n + 1) → SimplexCategory}
    (f : (initFunctor n).obj K ⟶ (initFunctor n).obj K') :
    ∃ g : K ⟶ K', (initFunctor n).map g = f :=
  ⟨fun i => Fin.lastCases (motive := fun i => K i ⟶ K' i) (SimplexCategory.const _ _ 0) f i,
    funext fun i => Fin.lastCases_castSucc (motive := fun i => K i ⟶ K' i) i⟩

/-- The image of a constant chain in the uple space of all maps. -/
theorem algAmbient_map_const {K K' : Fin (n + 1) → SimplexCategory} (g : K ⟶ K')
    (M : NDelta.over.{u} ((initFunctor n).obj K') ⟶ C) :
    (((algAmbient n).obj C).map g.op).app (op ⦋0⦌)
        (homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ M))) =
      homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
        ((NDelta.overFunctor.{u} n).map ((initFunctor n).map g) ≫ M))) := by
  have hpre : ∀ {A B : SSet.{u}} (X : SSet.{u}) (σ : A ⟶ B) (c : B ⟶ X),
      ((MonoidalClosed.pre σ).app X).app _ (homVertexEquiv _ _ c) = homVertexEquiv _ _ (σ ≫ c) :=
    fun X σ c => (homVertexEquiv _ _).symm.injective (by
      rw [InfinityCat.homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  let I := (initFunctor n).obj K'
  let ρ := (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map g))).app C
  have e : SSet.const (X := stdSimplex.{u}.obj (K' (Fin.last n)))
      (homVertexEquiv (NDelta.over.{u} I) C M) ≫ ρ =
        SSet.const (homVertexEquiv _ _
          ((NDelta.overFunctor.{u} n).map ((initFunctor n).map g) ≫ M)) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (hpre C _ M))
  refine Eq.trans ?_ ((hpre _ (stdSimplex.{u}.map (g (Fin.last n))) _).trans
    (congrArg (homVertexEquiv _ _) ((congrArg (stdSimplex.{u}.map (g (Fin.last n)) ≫ ·) e).trans
      (SSet.comp_const _ _))))
  rfl

/-- An embedding of the uple space of composite algebras shows that restriction keeps composite
algebras. -/
theorem predStable_isComposite {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} (h : IsAlgEmbedding p ι) :
    PredStable p (DeltaAlg.IsComposite p) := by
  intro I J f M _ hM
  have hs : ∀ I : Fin n → SimplexCategory, ∃ K, (initFunctor n).obj K = I := fun I =>
    ⟨Fin.snoc (α := fun _ => SimplexCategory) I ⦋0⦌,
      funext fun i => Fin.snoc_castSucc (α := fun _ => SimplexCategory) _ _ i⟩
  obtain ⟨K, rfl⟩ := hs I
  obtain ⟨K', rfl⟩ := hs J
  obtain ⟨g, rfl⟩ := exists_initFunctor_map_eq f
  obtain ⟨y, hy⟩ := exists_vertex_of_isComposite p h K' M hM
  have := isComposite_of_app_eq_homVertexEquiv p h K ((Y.map g.op).app _ y)
    (SSet.const (homVertexEquiv _ _ ((NDelta.overFunctor.{u} n).map ((initFunctor n).map g) ≫ M)))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ι.naturality g.op) (op ⦋0⦌)) y).trans
      ((congrArg (fun t => (((algAmbient n).obj C).map g.op).app _ t) hy).trans
        (algAmbient_map_const g M))) (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  rwa [SSet.const_app_vertex, Equiv.symm_apply_apply] at this

end Checks.MoritaMapping
