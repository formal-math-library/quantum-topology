import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional representations with zero relations

Let `J` be a small category, `R` a class of arrows and `k` a field. The functors from `J` to
`k`-vector spaces of finite total dimension on which the arrows in `R` act as zero form an abelian
subcategory `ComplementaryLemmas.finiteReps k R` of the functor category.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits ZeroObject

universe u

variable (k : Type u) [Field k] {J : Type} [SmallCategory J]

/-- The representations of `J` of finite total dimension on which the arrows in `R` act as zero. -/
def finiteReps (R : MorphismProperty J) : ObjectProperty (J ⥤ ModuleCat.{u} k) := fun X =>
  (∀ ⦃i j⦄ (f : i ⟶ j), R f → X.map f = 0) ∧ (∀ j, Module.Finite k (X.obj j)) ∧
    {j | Nontrivial (X.obj j)}.Finite

variable (R : MorphismProperty J)

instance : (finiteReps k R).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    have hf (j) : Function.Injective (f.app j) := (ModuleCat.mono_iff_injective _).1 inferInstance
    refine ⟨fun i j g hg => ?_, fun j => ?_, h.2.2.subset fun j hj => ?_⟩
    · rw [← cancel_mono (f.app j), f.naturality, h.1 g hg, comp_zero, zero_comp]
    · have := h.2.1 j
      exact Module.Finite.of_injective (f.app j).hom (hf j)
    · have : Nontrivial (X.obj j) := hj
      exact (hf j).nontrivial

instance : (finiteReps k R).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    have hf (j) : Function.Surjective (f.app j) := (ModuleCat.epi_iff_surjective _).1 inferInstance
    refine ⟨fun i j g hg => ?_, fun j => ?_, h.2.2.subset fun j hj => ?_⟩
    · rw [← cancel_epi (f.app i), ← f.naturality, h.1 g hg, comp_zero, zero_comp]
    · have := h.2.1 j
      exact Module.Finite.of_surjective (f.app j).hom (hf j)
    · have : Nontrivial (Y.obj j) := hj
      exact (hf j).nontrivial

instance : (finiteReps k R).ContainsZero where
  exists_zero := by
    have h (j : J) : Subsingleton ((0 : J ⥤ ModuleCat.{u} k).obj j) :=
      ModuleCat.subsingleton_of_isZero ((isZero_zero _).obj j)
    exact ⟨0, isZero_zero _,
      fun i _ _ _ => ((isZero_zero (J ⥤ ModuleCat.{u} k)).obj i).eq_of_src _ _,
      fun _ => inferInstance,
      Set.finite_empty.subset fun j hj => absurd (h j) (not_subsingleton_iff_nontrivial.2 hj)⟩

instance : (finiteReps k R).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape ι _ := ⟨by
    rintro X ⟨p, hp⟩
    let φ (j) : X.obj j →ₗ[k] ∀ i, (p.diag.obj i).obj j :=
      LinearMap.pi fun i => ((p.π.app i).app j).hom
    have hφ (j) : Function.Injective (φ j) := fun x y h =>
      Concrete.isLimit_ext _ (isLimitOfPreserves ((evaluation _ _).obj j) p.isLimit) x y
        fun i => congr_fun h i
    refine ⟨fun i j g hg => ?_, fun j => ?_, ?_⟩
    · ext x
      refine hφ j (funext fun m => ?_)
      have := congr($((p.π.app m).naturality g) x)
      refine this.trans ?_
      simp [(hp m).1 g hg]
    · have h (i) := (hp i).2.1 j
      exact Module.Finite.of_injective (φ j) (hφ j)
    · refine (Set.finite_iUnion fun i => (hp i).2.2).subset fun j hj => ?_
      have : Nontrivial (X.obj j) := hj
      obtain ⟨x, hx⟩ := exists_ne (0 : X.obj j)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (fun h => hx (hφ j (h.trans (map_zero (φ j)).symm)))
      exact Set.mem_iUnion.2 ⟨i, ⟨_, _, hi⟩⟩⟩

/-- The abelian category of finite-dimensional representations with zero relations. -/
abbrev Reps : Type _ := (finiteReps k R).FullSubcategory

instance : PreservesFiniteLimits (finiteReps k R).ι :=
  have (X Y : Reps k R) (f : X ⟶ Y) := (finiteReps k R).preservesKernels_ι f
  (finiteReps k R).ι.preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits (finiteReps k R).ι :=
  have (X Y : Reps k R) (f : X ⟶ Y) := (finiteReps k R).preservesCokernels_ι f
  (finiteReps k R).ι.preservesFiniteColimits_of_preservesCokernels

/-- The space of a representation at an object. -/
abbrev evalRep (j : J) : Reps k R ⥤ ModuleCat.{u} k := (finiteReps k R).ι ⋙ (evaluation _ _).obj j

instance (j : J) : PreservesFiniteLimits (evalRep k R j) :=
  have : PreservesFiniteLimits ((evaluation J (ModuleCat.{u} k)).obj j) :=
    ⟨fun _ _ _ => inferInstance⟩
  comp_preservesFiniteLimits _ _

instance (j : J) : PreservesFiniteColimits (evalRep k R j) :=
  have : PreservesFiniteColimits ((evaluation J (ModuleCat.{u} k)).obj j) :=
    ⟨fun _ _ _ => inferInstance⟩
  comp_preservesFiniteColimits _ _

variable {k R} {A : Type*} [Category* A] (F : A ⥤ Reps k R)

/-- Finite limits of representations are computed at each object. -/
theorem preservesFiniteLimits_of_evalRep (h : ∀ j, PreservesFiniteLimits (F ⋙ evalRep k R j)) :
    PreservesFiniteLimits F :=
  ⟨fun K _ _ =>
    have : PreservesLimitsOfShape K (F ⋙ (finiteReps k R).ι) :=
      preservesLimitsOfShape_of_evaluation _ _ fun j =>
        inferInstanceAs (PreservesLimitsOfShape K (F ⋙ evalRep k R j))
    preservesLimitsOfShape_of_reflects_of_preserves F (finiteReps k R).ι⟩

/-- Finite colimits of representations are computed at each object. -/
theorem preservesFiniteColimits_of_evalRep (h : ∀ j, PreservesFiniteColimits (F ⋙ evalRep k R j)) :
    PreservesFiniteColimits F :=
  ⟨fun K _ _ =>
    have : PreservesColimitsOfShape K (F ⋙ (finiteReps k R).ι) :=
      preservesColimitsOfShape_of_evaluation _ _ fun j =>
        inferInstanceAs (PreservesColimitsOfShape K (F ⋙ evalRep k R j))
    preservesColimitsOfShape_of_reflects_of_preserves F (finiteReps k R).ι⟩

variable (k) in
/-- A representation is zero if its spaces are. -/
theorem isZero_of_subsingleton (X : Reps k R) (h : ∀ j, Subsingleton (X.obj.obj j)) : IsZero X :=
  (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (by
    ext j x
    exact (h j).elim _ _))

/-- A map of representations is an isomorphism if it is one at each object. -/
theorem isIso_of_app {X Y : Reps k R} (f : X ⟶ Y) (h : ∀ j, IsIso (f.hom.app j)) : IsIso f :=
  have : IsIso ((finiteReps k R).ι.map f) := NatIso.isIso_of_isIso_app f.hom
  isIso_of_reflects_iso f (finiteReps k R).ι

/-- Short exact sequences of representations are those that are short exact at each object. -/
theorem shortExact_of_evalRep (S : ShortComplex (Reps k R))
    (h : ∀ j, (S.map (evalRep k R j)).ShortExact) : S.ShortExact := by
  refine .mk' ?_ ?_ ?_
  · refine (S.exact_iff_isZero_homology).2 (isZero_of_subsingleton k _ fun j => ?_)
    exact ModuleCat.subsingleton_of_isZero (((S.map (evalRep k R j)).exact_iff_isZero_homology.1
      (h j).exact).of_iso (S.mapHomologyIso (evalRep k R j)).symm)
  · have : Mono S.f.hom := (NatTrans.mono_iff_mono_app _).2 fun j => (h j).mono_f
    exact (finiteReps k R).ι.mono_of_mono_map this
  · have : Epi S.g.hom := (NatTrans.epi_iff_epi_app _).2 fun j => (h j).epi_g
    exact (finiteReps k R).ι.epi_of_epi_map this

section Reindex

variable (k) {J' J'' : Type} [SmallCategory J'] [SmallCategory J''] {R' : MorphismProperty J'}
  {R'' : MorphismProperty J''} (G : J' ⥤ J) (hG : Function.Injective G.obj)
  (hR : R' ≤ R.inverseImage G)

/-- Restriction of representations along a functor that is injective on objects. -/
def reindex : Reps k R ⥤ Reps k R' :=
  (finiteReps k R').lift ((finiteReps k R).ι ⋙ (Functor.whiskeringLeft _ _ _).obj G) fun X =>
    ⟨fun _ _ f hf => X.property.1 _ (hR f hf), fun _ => X.property.2.1 _,
      (Set.Finite.preimage (f := G.obj) hG.injOn X.property.2.2 :)⟩

instance : PreservesFiniteLimits (reindex k G hG hR) :=
  preservesFiniteLimits_of_evalRep _ fun j =>
    inferInstanceAs (PreservesFiniteLimits (evalRep k R (G.obj j)))

instance : PreservesFiniteColimits (reindex k G hG hR) :=
  preservesFiniteColimits_of_evalRep _ fun j =>
    inferInstanceAs (PreservesFiniteColimits (evalRep k R (G.obj j)))

instance : (reindex k G hG hR).Additive where

instance : (reindex k G hG hR).Linear k where

/-- Isomorphic functors of index categories give isomorphic restrictions. -/
def reindexIso {G' : J' ⥤ J} (hG' : Function.Injective G'.obj) (hR' : R' ≤ R.inverseImage G')
    (e : G ≅ G') : reindex k G hG hR ≅ reindex k G' hG' hR' :=
  NatIso.ofComponents (fun X => (finiteReps k R').isoMk (Functor.isoWhiskerRight e X.obj))
    fun f => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun j =>
      (f.hom.naturality (e.hom.app j)).symm

variable (R) in
/-- Restriction along the identity is the identity. -/
def reindexId (h : Function.Injective (𝟭 J).obj) (h' : R ≤ R.inverseImage (𝟭 J)) :
    reindex k (𝟭 J) h h' ≅ 𝟭 (Reps k R) :=
  NatIso.ofComponents (fun X => (finiteReps k R).isoMk X.obj.leftUnitor)
    fun _ => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm

/-- Restriction along a composite is the composite of the restrictions. -/
def reindexComp (H : J'' ⥤ J') (hH : Function.Injective H.obj) (hR' : R'' ≤ R'.inverseImage H)
    (h : Function.Injective (H ⋙ G).obj) (h' : R'' ≤ R.inverseImage (H ⋙ G)) :
    reindex k (H ⋙ G) h h' ≅ reindex k G hG hR ⋙ reindex k H hH hR' :=
  NatIso.ofComponents (fun X => (finiteReps k R'').isoMk (Functor.associator H G X.obj))
    fun _ => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm

end Reindex

end ComplementaryLemmas
