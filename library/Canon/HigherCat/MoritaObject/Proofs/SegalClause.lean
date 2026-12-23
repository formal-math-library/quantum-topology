import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.AlgebraObject
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.HigherCat.Morita.RectifiedUple
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalLast
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.HigherCat.Morita.Proofs
import Canon.HigherCat.MoritaObject
import Canon.Lemmas.HigherCat.AlgUpleVertex
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects

/-!
# The clauses of the object given by an algebra

In a `Δⁿ`-monoidal infinity-category with good relative tensor products the uple space of
composite algebras is an uple Segal space, so that this clause of `HigherCat.IsAlgebraObject`
may be left out, and every algebra is composite over the terminal shape, so that the maps from
the base giving objects of a Morita category are exactly the algebras with `n` compatible
multiplications.

## Main results

* `FurtherTheory.isNUpleSegal_of_isAlgUple`
* `FurtherTheory.isAlgebraObject_iff`
* `FurtherTheory.exists_isAlgebraObject_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace FurtherTheory


variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}

/-- Restriction of algebras with a stable property along an identity is the identity. -/
theorem restrAlg_id (h : PredStable p P) (I : Fin n → SimplexCategory) :
    restrAlg h (𝟙 I) = 𝟙 _ := by
  rw [← cancel_mono (predAlg p P I).ι, Category.id_comp]
  refine (Subcomplex.lift_ι _ _).trans ?_
  rw [CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app]
  exact Category.comp_id _

/-- Restriction of algebras with a stable property along a composite is the composite of the
restrictions. -/
theorem restrAlg_comp (h : PredStable p P) {I J K : Fin n → SimplexCategory} (f : I ⟶ J)
    (g : J ⟶ K) : restrAlg h (f ≫ g) = restrAlg h g ≫ restrAlg h f := by
  rw [← cancel_mono (predAlg p P I).ι]
  refine (Subcomplex.lift_ι _ _).trans ?_
  rw [Category.assoc, CategoryTheory.Functor.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app]
  refine Eq.trans ?_ (congrArg (restrAlg h g ≫ ·) (Subcomplex.lift_ι _ _).symm)
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (Subcomplex.lift_ι _ _).symm

/-- With no tensor products every property of maps over the base is stable, as the only
morphisms of shapes are identities. -/
theorem predStable_zero {p : C ⟶ NDelta.{u} 0}
    (P : ∀ I : Fin 0 → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop) : PredStable p P := by
  intro I J f M _ hM
  obtain rfl : I = J := Subsingleton.elim _ _
  obtain rfl : f = 𝟙 I := funext fun i => i.elim0
  rw [CategoryTheory.Functor.map_id]
  exact (Category.id_comp M).symm ▸ hM

/-- With no tensor products restriction between any two shapes is an isomorphism: there is one
shape. -/
noncomputable def restrAlgZeroIso {p : C ⟶ NDelta.{u} 0}
    {P : ∀ I : Fin 0 → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
    (h : PredStable p P) (I J : Fin 0 → SimplexCategory) :
    (predAlg p P I : SSet.{u}) ≅ (predAlg p P J : SSet.{u}) where
  hom := restrAlg h fun i => i.elim0
  inv := restrAlg h fun i => i.elim0
  hom_inv_id := by
    rw [← restrAlg_comp]
    exact (congrArg (restrAlg h) (funext fun i => i.elim0)).trans (restrAlg_id h I)
  inv_hom_id := by
    rw [← restrAlg_comp]
    exact (congrArg (restrAlg h) (funext fun i => i.elim0)).trans (restrAlg_id h J)

/-- With no tensor products the uple space of algebras with a property is, in its one
direction, the classifying diagram of the infinity-category of these algebras. -/
theorem isNUpleSegal_predUple_zero {p : C ⟶ NDelta.{u} 0} [InnerFibration p]
    {P : ∀ I : Fin 0 → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
    (h : PredStable p P) : IsNUpleSegal (predUple h) := by
  intro i k
  obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  let I := (initFunctor 0).obj k
  have : Quasicategory (predAlg p P I : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  let L (j : SimplexCategory) : Fin 1 → SimplexCategory :=
    (HigherCat.sliceFunctor (Fin.last 0) k).obj j
  let c (j : SimplexCategoryᵒᵖ) :
      (InfinityCat.classifyingDiagram (predAlg p P I : SSet.{u})).obj j ≅
        (NUpleSimplicialSpace.slice (predUple h) (Fin.last 0) k).obj j :=
    { hom := coreMap ((ihom (stdSimplex.{u}.obj j.unop)).map
        (restrAlgZeroIso h I ((initFunctor 0).obj (L j.unop))).hom)
      inv := coreMap ((ihom (stdSimplex.{u}.obj j.unop)).map
        (restrAlgZeroIso h I ((initFunctor 0).obj (L j.unop))).inv)
      hom_inv_id := (InfinityCat.coreMap_comp _ _).symm.trans ((congrArg InfinityCat.coreMap
        ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg (ihom _).map
          (Iso.hom_inv_id _)).trans (CategoryTheory.Functor.map_id _ _)))).trans
        (InfinityCat.coreMap_id _))
      inv_hom_id := (InfinityCat.coreMap_comp _ _).symm.trans ((congrArg InfinityCat.coreMap
        ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg (ihom _).map
          (Iso.inv_hom_id _)).trans (CategoryTheory.Functor.map_id _ _)))).trans
        (InfinityCat.coreMap_id _)) }
  exact (isSegalSpace_classifyingDiagram (predAlg p P I : SSet.{u})).of_iso
    (NatIso.ofComponents c fun {j j'} θ => by
      let f : L j'.unop ⟶ L j.unop := (HigherCat.sliceFunctor (Fin.last 0) k).map θ.unop
      change InfinityCat.coreMap ((MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ.unop)).app _) ≫
          InfinityCat.coreMap ((ihom _).map (restrAlgZeroIso h I _).hom) =
        InfinityCat.coreMap ((ihom _).map (restrAlgZeroIso h I _).hom) ≫
          InfinityCat.coreMap ((ihom _).map (restrAlg h ((initFunctor 0).map f)) ≫
            (MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ.unop)).app _)
      refine (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap ?_).trans (InfinityCat.coreMap_comp _ _))
      refine ((MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ.unop)).naturality _).symm.trans ?_
      refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
      refine (congrArg (ihom _).map ?_).trans (CategoryTheory.Functor.map_comp _ _ _)
      exact (congrArg (restrAlg h) (funext fun i => i.elim0)).trans (restrAlg_comp h _ _))

/-- Good relative tensor products make every uple space of composite algebras an uple Segal
space, for every number of tensor products. -/
theorem isNUpleSegal_of_isAlgUple {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {Y : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgUple p Y) : IsNUpleSegal Y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : InnerFibration p := (IsDeltaMonoidal.isCoCartesianFibration (n := 0) (p := p)).1
    obtain ⟨e⟩ := nonempty_iso_predUple (predStable_zero (DeltaAlg.IsComposite p)) hY
    exact IsNUpleSegal.of_iso e.symm (isNUpleSegal_predUple_zero _)
  · have := hp
    let k : Fin n := ⟨0, hn⟩
    have hr : IsUnderlyingMonoidal p k (Limits.pullback.snd p (NDelta.incl.{u} k)) :=
      ⟨hp, _, IsPullback.of_hasPullback p _⟩
    exact (HigherCat.exists_isMoritaCategory_proved n hn p k _ hr (hg _ _ _ hr)).1 Y hY

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- An algebra with `n` compatible multiplications is composite over the terminal shape, in any
`Δⁿ`-monoidal infinity-category with good relative tensor products: the infinity-category is
replaced by the relative nerve of its straightening, where every section of that shape is
composite. -/
theorem isComposite_overProj_zero_comp_of_isDeltaAlg {n : ℕ} {C : SSet.{u}}
    {p : C ⟶ NDelta.{u} n} (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {A : NDelta.{u} n ⟶ C} (hA : IsDeltaAlg (𝟙 (NDelta.{u} n)) p A) :
    DeltaAlg.IsComposite p (fun _ => ⦋0⦌) (NDelta.overProj.{u} (fun _ => ⦋0⦌) ≫ A) := by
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
  refine InfinityCat.isComposite_overProj_zero_comp hbase' tφ tχ' ?_ hA
  refine (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tχ' _).1 ?_
  rw [← hbase']
  exact (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ p).2 hg

/-- The clause that the uple space of composite algebras is an uple Segal space may be left out
of `HigherCat.IsAlgebraObject`. -/
theorem isAlgebraObject_iff {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {X : NUpleSimplicialSpace.{u} (n + 1)} {A : NDelta.{u} n ⟶ C} {x : X.Obj} :
    IsAlgebraObject p X A x ↔ IsDeltaMonoidal n p ∧
      (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
        IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) ∧
      ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y ⟶ X)
        (ι : Y ⟶ (algAmbient n).obj C) (y : ((underlyingSegal (n + 1)).obj Y).Obj),
        IsAlgEmbedding p ι ∧ IsCompletion i ∧ NUpleSimplicialSpace.objMap i y = x ∧
          NUpleSimplicialSpace.objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y = algObj A :=
  ⟨fun ⟨hp, hg, Y, i, ι, y, hι, _, h⟩ => ⟨hp, hg, Y, i, ι, y, hι, h⟩,
    fun ⟨hp, hg, Y, i, ι, y, hι, h⟩ =>
      ⟨hp, hg, Y, i, ι, y, hι, isNUpleSegal_of_isAlgUple hp hg ⟨ι, hι⟩, h⟩⟩

/-- In every higher Morita category the algebras with `n` compatible multiplications are exactly
the maps from the base that give an object. -/
theorem exists_isAlgebraObject_iff {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsHigherMoritaCategory p X)
    (A : NDelta.{u} n ⟶ C) :
    (∃ x : X.Obj, IsAlgebraObject p X A x) ↔ IsDeltaAlg (𝟙 (NDelta.{u} n)) p A := by
  obtain ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  constructor
  · rintro ⟨_, -, -, Y', i', ι', y, hι', -, -, -, hy⟩
    have h1 := isComposite_of_app_eq_homVertexEquiv p hι' (zeroIndex (n + 1))
      (NUpleSimplicialSpace.objMap ((underlyingSegalCounit (n + 1)).app Y') y)
      (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} (zeroIndex n) ≫ A))) hy
      (stdSimplex.objEquiv.symm (𝟙 _))
    rw [SSet.const_app_vertex, Equiv.symm_apply_apply] at h1
    exact (isDeltaAlg_overProj_zero_comp_iff p A).1 h1.2.2.1
  · intro hA
    obtain ⟨y₀, hy₀⟩ := exists_vertex_of_isComposite p hι (zeroIndex (n + 1))
      (NDelta.overProj.{u} (zeroIndex n) ≫ A)
      (isComposite_overProj_zero_comp_of_isDeltaAlg hp hg hA)
    obtain ⟨y, hy⟩ := objMap_underlyingSegalCounit_surjective (n + 1) Y y₀
    exact ⟨_, isAlgebraObject_iff.2 ⟨hp, hg, Y, i, ι, y, hι, hi, rfl,
      (congrArg (fun t => (ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) t) hy).trans hy₀⟩⟩

end FurtherTheory
