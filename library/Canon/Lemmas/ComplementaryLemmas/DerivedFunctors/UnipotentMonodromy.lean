import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Basic
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Unipotent monodromy

Let `γ` be an arrow from an object `x` of a small category to itself. The objects of the derived
category of functors on whose cohomology at `x` the arrow `γ` acts unipotently, with a common bound
for the length, form a thick subcategory.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

section Map

variable {k : Type w} [Field k] {X : Type w} [SmallCategory X] {x : X} (γ : x ⟶ x)
  {F G : X ⥤ ModuleCat.{w} k} (f : F ⟶ G) (n : ℕ)

/-- The action of `γ` is compatible with natural transformations. -/
lemma pow_map_sub_one_apply (v : F.obj x) : (((G.map γ).hom - 1) ^ n) ((f.app x).hom v) =
    (f.app x).hom ((((F.map γ).hom - 1) ^ n) v) :=
  LinearMap.congr_fun
    (Module.End.commute_pow_left_of_commute (LinearMap.ext fun v => by simp) n) v

/-- If `γ` acts unipotently on a functor, then so it does on subfunctors. -/
lemma pow_map_sub_one_eq_zero [Mono (f.app x)] (h : ((G.map γ).hom - 1) ^ n = 0) :
    ((F.map γ).hom - 1) ^ n = 0 :=
  LinearMap.ext fun v => (ModuleCat.mono_iff_injective (f.app x)).1 inferInstance <| by
    rw [← pow_map_sub_one_apply γ f n v, h]
    simp

end Map

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]
  {X : Cat.{w, w}} {x : X} (γ : x ⟶ x)

/-- The objects on whose cohomology at `x` the arrow `γ` acts unipotently. -/
def unipotentMonodromy : ObjectProperty (Sheaves k X) := fun M =>
  ∃ n : ℕ, ∀ i, ((((DerivedCategory.homologyFunctor _ i).obj M).map γ).hom - 1) ^ n = 0

instance : (unipotentMonodromy k γ).IsStableUnderRetracts where
  of_retract h := fun ⟨n, hn⟩ => ⟨n, fun i =>
    pow_map_sub_one_eq_zero γ ((DerivedCategory.homologyFunctor _ i).map h.i) n (hn i)⟩

instance : (unipotentMonodromy k γ).IsStableUnderShift ℤ where
  isStableUnderShiftBy m :=
    { le_shift := fun M ⟨n, hn⟩ => ⟨n, fun i => by
        let H := DerivedCategory.homologyFunctor (X ⥤ ModuleCat.{w} k) 0
        exact pow_map_sub_one_eq_zero γ ((H.shiftIso m i (m + i) rfl).app M).hom n (hn _)⟩ }

/-- The objects with unipotent monodromy form a thick subcategory. -/
lemma isThick_unipotentMonodromy : (unipotentMonodromy k γ).IsThick where
  exists_zero := ⟨0, isZero_zero _, 0, fun i =>
    have := ModuleCat.subsingleton_of_isZero (((evaluation _ _).obj x).map_isZero
      ((DerivedCategory.homologyFunctor (X ⥤ ModuleCat.{w} k) i).map_isZero (isZero_zero _)))
    LinearMap.ext fun v => this.elim _ _⟩
  ext₂' T hT := by
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    refine ObjectProperty.le_isoClosure _ _ ⟨a + c, fun i => LinearMap.ext fun v => ?_⟩
    have h := (ShortComplex.moduleCat_exact_iff _).1
      ((DerivedCategory.HomologySequence.exact₂ T hT i).map ((evaluation _ _).obj x))
    obtain ⟨u, hu⟩ := h _ ((pow_map_sub_one_apply γ ((DerivedCategory.homologyFunctor _ i).map
      T.mor₂) c v).symm.trans (LinearMap.congr_fun (hc i) _))
    rw [pow_add]
    refine (congrArg _ hu.symm).trans ((pow_map_sub_one_apply γ
      ((DerivedCategory.homologyFunctor _ i).map T.mor₁) a u).trans ?_)
    rw [ha i]
    exact map_zero _

variable {γ}

/-- If a functor takes `γ` to an identity, `γ` acts trivially on objects pulled back along it. -/
lemma unipotentMonodromy_restrict {Y : Cat.{w, w}} (q : X ⥤ Y) (h : q.map γ = 𝟙 _)
    (N : Sheaves k Y) : unipotentMonodromy k γ ((restrict k q).obj N) :=
  ⟨1, fun i => pow_map_sub_one_eq_zero γ
    ((ComparisonTheorems.GeometricCanonicalBasis.mapDerivedCategoryHomologyIso _ i).app N).hom 1 <| by
      have h' : (q ⋙ (DerivedCategory.homologyFunctor _ i).obj N).map γ = 𝟙 _ :=
        (congrArg _ h).trans (CategoryTheory.Functor.map_id _ _)
      exact (pow_one _).trans ((congrArg (fun g => ModuleCat.Hom.hom g - 1) h').trans (sub_self 1))⟩

variable {k} in
/-- If a functor in degree zero has unipotent monodromy, then `γ` acts unipotently on it. -/
lemma exists_pow_of_unipotentMonodromy {F : X ⥤ ModuleCat.{w} k}
    (h : unipotentMonodromy k γ ((DerivedCategory.singleFunctor _ 0).obj F)) :
    ∃ n : ℕ, ((F.map γ).hom - 1) ^ n = 0 :=
  have ⟨n, hn⟩ := h
  ⟨n, pow_map_sub_one_eq_zero γ
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app F).inv n (hn 0)⟩

end ComplementaryLemmas.DerivedFunctors
