import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.ComplementaryLemmas.RelativeExt.ExtFunctors
import Canon.Lemmas.ComplementaryLemmas.RelativeExt.HyperderivedFunctors
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Ext groups as hypercohomology

Let `T` be an exact functor from an abelian category to complexes of sheaves in degrees at least
zero. The hypercohomology of these complexes is a cohomological functor. When the complexes of
injective objects have no higher hypercohomology and `T` represents the maps out of an object `O` in
degree zero, the hypercohomology consists of the groups `Extⁿ(O, -)`.

## Main results

* `ClassicalLanglands.existsUnique_ext_iso_hypercohomology`: the comparison.
-/

universe v' u' u

open CategoryTheory CategoryTheory.Abelian ComplementaryLemmas ComplementaryLemmas.CohomologicalFunctor

noncomputable section

namespace ClassicalLanglands

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- Sheaves of modules are a linear category. -/
@[instance_reducible]
def sheafLinear : Linear R (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  inferInstanceAs (Linear R (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))

attribute [local instance] sheafLinear

instance : (globalSections R X).Linear R where
  map_smul _ _ := rfl

variable {A : Type u'} [Category.{v'} A] [Abelian A]
  (T : A ⥤ CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X))

section

variable {S : ShortComplex (CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X))}
  {S' : ShortComplex (CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X))}
  (hS : (S.map (CochainComplex.Plus.ι _)).ShortExact)
  (hS' : (S'.map (CochainComplex.Plus.ι _)).ShortExact)

/-- The connecting map of a short exact sequence of complexes of sheaves. -/
def hypercohomologyδ (n m : ℤ) (h : n + 1 = m) :
    (hypercohomology R X n).obj S.X₃ ⟶ (hypercohomology R X m).obj S.X₁ :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  hyperderivedδ (globalSections R X) hS n m h

/-- The connecting map is natural in the sequence. -/
theorem hypercohomologyδ_naturality (u : S ⟶ S') (n m : ℤ) (h : n + 1 = m) :
    hypercohomologyδ R X hS n m h ≫ (hypercohomology R X m).map u.τ₁ =
      (hypercohomology R X n).map u.τ₃ ≫ hypercohomologyδ R X hS' n m h :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  hyperderivedδ_naturality (globalSections R X) hS hS' u n m h

end

/-- The hypercohomology of the complexes that an exact functor makes. -/
def hypercohomologyFunctor [T.PreservesZeroMorphisms]
    (hT : ∀ {S : ShortComplex A}, S.ShortExact →
      ((S.map T).map (CochainComplex.Plus.ι _)).ShortExact)
    (h₀ : ∀ M, (T.obj M).obj.IsStrictlyGE 0) : CohomologicalFunctor A (ModuleCat.{u} R) :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  hyper (globalSections R X) T hT h₀

variable {R X T} [EnoughInjectives A] [Linear R A] [HasExt.{u} A] [T.Additive] [T.Linear R]

/-- **Ext groups as hypercohomology.** Let `T` be an exact functor to complexes of sheaves in
degrees at least zero, let the complexes of injective objects have no higher hypercohomology, and
let the class `u` in degree zero represent the maps from `O` to injective objects. Then exactly one
family of natural isomorphisms from `Extⁿ(O, -)` to the hypercohomology commutes with the connecting
maps and carries the identity of `O` to `u`. -/
theorem existsUnique_ext_iso_hypercohomology
    (hT : ∀ {S : ShortComplex A}, S.ShortExact →
      ((S.map T).map (CochainComplex.Plus.ι _)).ShortExact)
    (h₀ : ∀ M, (T.obj M).obj.IsStrictlyGE 0) {O : A} {u : (hypercohomology R X 0).obj (T.obj O)}
    (hu : ∀ (I : A) [Injective I],
      Function.Bijective fun f : O ⟶ I => ((hypercohomology R X 0).map (T.map f)).hom u)
    (hI : ∀ (n : ℕ) (I : A) [Injective I],
      Limits.IsZero ((hypercohomology R X (n + 1 : ℕ)).obj (T.obj I))) :
    ∃! e : ∀ n : ℕ, extFunctor R O n ≅ T ⋙ hypercohomology R X n,
      ((e 0).hom.app O).hom (Ext.mk₀ (𝟙 O)) = u ∧
      ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) (x : Ext O S.X₃ n),
        ((e (n + 1)).hom.app S.X₁).hom (x.comp hS.extClass rfl) =
          (hypercohomologyδ R X (hT hS) n (n + 1 : ℕ) rfl).hom (((e n).hom.app S.X₃).hom x) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have : ((hypercohomologyFunctor R X T hT h₀).functor 0).Additive :=
    inferInstanceAs (T ⋙ hyperderived (globalSections R X) 0).Additive
  have : Functor.Linear R ((hypercohomologyFunctor R X T hT h₀).functor 0) :=
    inferInstanceAs ((T ⋙ hyperderived (globalSections R X) 0).Linear R)
  exact IsEffaceable.existsUnique_ext_iso (T := hypercohomologyFunctor R X T hT h₀)
    (fun n I _ => hI n I) hu

end ClassicalLanglands

end
