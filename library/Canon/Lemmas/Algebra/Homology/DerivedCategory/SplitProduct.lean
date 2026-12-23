import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Derived categories of products of split abelian categories

If exact functors from a split abelian category to split abelian categories are jointly an
equivalence, then so are the functors of derived categories that they induce.

## Main results

* `DerivedCategory.isEquivalence_pi'_mapDerivedCategory`
-/

universe w w' v v' u u' t

open CategoryTheory Limits

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [SplitMonoCategory C]
  {I : Type t} {D : I → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Abelian (D i)]
  [∀ i, HasDerivedCategory.{w'} (D i)] [∀ i, SplitMonoCategory (D i)]
  (F : ∀ i, C ⥤ D i) [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)]

/-- Exact functors of split abelian categories that are jointly an equivalence remain so on derived
categories. -/
theorem isEquivalence_pi'_mapDerivedCategory (hF : (Functor.pi' F).IsEquivalence) :
    (Functor.pi' fun i => (F i).mapDerivedCategory).IsEquivalence := by
  have hC := isEquivalence_gradedHomologyFunctor C
  have hD := fun i => isEquivalence_gradedHomologyFunctor (D i)
  refine { faithful := ⟨fun {X Y f g} h => ?_⟩, full := ⟨fun {X Y} g => ?_⟩,
           essSurj := ⟨fun Y => ?_⟩ }
  · refine (gradedHomologyFunctor C).map_injective (funext fun n => ?_)
    refine (Functor.pi' F).map_injective (funext fun i => ?_)
    have hi : (F i).mapDerivedCategory.map f = (F i).mapDerivedCategory.map g := congrFun h i
    refine (cancel_epi (((F i).mapDerivedHomologyIso n).hom.app X)).1 ?_
    exact (((F i).mapDerivedHomologyIso n).hom.naturality f).symm.trans
      ((congrArg (fun φ => (homologyFunctor (D i) n).map φ ≫
        ((F i).mapDerivedHomologyIso n).hom.app Y) hi).trans
          (((F i).mapDerivedHomologyIso n).hom.naturality g))
  · let u (n : ℤ) := (Functor.pi' F).preimage (X := (homologyFunctor C n).obj X)
      (Y := (homologyFunctor C n).obj Y) fun i => ((F i).mapDerivedHomologyIso n).inv.app X ≫
        (homologyFunctor (D i) n).map (g i) ≫ ((F i).mapDerivedHomologyIso n).hom.app Y
    obtain ⟨f, hf⟩ := (gradedHomologyFunctor C).map_surjective (X := X) (Y := Y) u
    refine ⟨f, funext fun i => (gradedHomologyFunctor (D i)).map_injective (funext fun n => ?_)⟩
    have hu : (F i).map ((homologyFunctor C n).map f) = _ :=
      (congrArg (fun φ => (F i).map φ) (congrFun hf n)).trans
        (congrFun ((Functor.pi' F).map_preimage _) i)
    refine (cancel_mono (((F i).mapDerivedHomologyIso n).hom.app Y)).1 ?_
    refine (((F i).mapDerivedHomologyIso n).hom.naturality f).trans
      ((congrArg (((F i).mapDerivedHomologyIso n).hom.app X ≫ ·) hu).trans ?_)
    exact Iso.hom_inv_id_app_assoc ((F i).mapDerivedHomologyIso n) X _
  · have h (n : ℤ) := Functor.EssSurj.mem_essImage (F := Functor.pi' F)
      fun i => (homologyFunctor (D i) n).obj (Y i)
    choose A hA using h
    obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := gradedHomologyFunctor C) A
    refine ⟨X, ⟨Pi.isoMk fun i => ((nonempty_iso_iff_homology _ _).2 fun n => ?_).some⟩⟩
    obtain ⟨a⟩ := hA n
    exact ⟨((F i).mapDerivedHomologyIso n).app X ≪≫
      (F i).mapIso ((GradedObject.eval n).mapIso e) ≪≫ Pi.isoApp a i⟩

end DerivedCategory
