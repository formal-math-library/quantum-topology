import Canon.Lemmas.Algebra.Homology.TruncationDevissage
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComoduleCompact
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FiniteModel
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Compact objects of the derived category of comodules

When comodules have bounded injective dimension, the compact objects of their derived category
are those with finite-dimensional total cohomology, and these are the bounded complexes of
finite-dimensional comodules.

## Main results

* `Comod.factorsFiniteSums_iff_finite`: the compact objects.
* `Comod.exists_finite_representative`: finite complexes representing them.
-/

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

universe w u

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {A : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [HasDerivedCategory.{w} (Comod.{u, u, u} k A)] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- The underlying complex of a compact object is compact. -/
theorem factorsFiniteSums_forgetDerived {X : DerivedCategory (Comod.{u, u, u} k A)}
    (hX : factorsFiniteSums.{u} (DerivedCategory (Comod.{u, u, u} k A)) X) :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} k)) ((forgetDerived k A).obj X) := by
  intro J Z _ g
  let adj := derivedAdjunction k A
  let c := sigmaComparison (cofreeDerived k A) Z
  have hc := isIso_sigmaComparison_cofreeDerived (k := k) (A := A) Z
  obtain ⟨s, hs⟩ := hX (fun j => (cofreeDerived k A).obj (Z j)) (adj.homEquiv _ _ g ≫ inv c)
  refine ⟨s, (adj.homEquiv _ _).injective ?_⟩
  have hcomm : sigmaRestrict _ s ≫ c = c ≫ (cofreeDerived k A).map (sigmaRestrict Z s) := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [ι_comp_sigmaComparison_assoc, ← (cofreeDerived k A).map_comp]
    by_cases h : j ∈ s
    · rw [reassoc_of% ι_sigmaRestrict_of_mem _ h, ι_comp_sigmaComparison,
        ι_sigmaRestrict_of_mem Z h]
    · rw [reassoc_of% ι_sigmaRestrict_of_notMem _ h, zero_comp, ι_sigmaRestrict_of_notMem Z h,
        Functor.map_zero]
  have h := congrArg (· ≫ c) hs
  simp only [Category.assoc, hcomm, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id] at h
  rw [adj.homEquiv_naturality_right]
  exact h

/-- A compact object has finite-dimensional total cohomology. -/
theorem finite_cohomology_of_factorsFiniteSums {X : DerivedCategory (Comod.{u, u, u} k A)}
    (hX : factorsFiniteSums.{u} (DerivedCategory (Comod.{u, u, u} k A)) X) :
    {n : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor _ n).obj X)}.Finite ∧
      ∀ n, Module.Finite k ((forget k A).obj ((DerivedCategory.homologyFunctor _ n).obj X)) := by
  obtain ⟨h₁, h₂⟩ :=
    DerivedCategory.finite_homology_of_factorsFiniteSums _ (factorsFiniteSums_forgetDerived hX)
  refine ⟨h₁.subset fun n hn h => hn ?_, fun n => ?_⟩
  · have h' := h.of_iso (((forget k A).mapDerivedHomologyIso n).app X).symm
    exact (IsZero.iff_id_eq_zero _).2
      ((forget k A).map_injective (h'.eq_of_src _ _))
  · have : Module.Finite k ((((forget k A).mapDerivedCategory ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} k) n)).obj X) := h₂ n
    exact Module.Finite.equiv (((forget k A).mapDerivedHomologyIso n).app X).toLinearEquiv

omit [HasDerivedCategory.{w} (ModuleCat.{u} k)] in
/-- An object with finite-dimensional total cohomology is a bounded complex of finite-dimensional
comodules. -/
theorem exists_finite_representative (X : DerivedCategory (Comod.{u, u, u} k A))
    (h₁ : {n : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor _ n).obj X)}.Finite)
    (h₂ : ∀ n, Module.Finite k ((forget k A).obj ((DerivedCategory.homologyFunctor _ n).obj X))) :
    ∃ (K : CochainComplex (Comod.{u, u, u} k A) ℤ) (a b : ℤ),
      (∀ i, i < a ∨ b < i → IsZero (K.X i)) ∧
      (∀ i, Module.Finite k ((forget k A).obj (K.X i))) ∧
      Nonempty (DerivedCategory.Q.obj K ≅ X) := by
  obtain ⟨a, ha⟩ := h₁.bddBelow
  obtain ⟨b, hb⟩ := h₁.bddAbove
  have : X.IsGE a := (DerivedCategory.isGE_iff _ _).2 fun i hi => by
    by_contra h
    exact absurd (ha h) (by omega)
  have : X.IsLE b := (DerivedCategory.isLE_iff _ _).2 fun i hi => by
    by_contra h
    exact absurd (hb h) (by omega)
  obtain ⟨K, hK₁, hK₂, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE a b
  have hfin : ∀ i, Module.Finite k
      ((((forget k A).mapHomologicalComplex _).obj K).homology i) := fun i => by
    have := h₂ i
    exact Module.Finite.equiv ((forget k A).mapIso
      ((DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app K) ≪≫
      (((forget k A).mapHomologicalComplexHomologyIso i).app K).symm).toLinearEquiv
  obtain ⟨K', φ, -, hK', hzero, hφ⟩ := exists_finite_model K a b
    (fun i hi => hi.elim (fun h => K.isZero_of_isStrictlyGE a i h)
      (fun h => K.isZero_of_isStrictlyLE b i h)) hfin
  exact ⟨K', a, b, hzero, hK', ⟨asIso (DerivedCategory.Q.map φ) ≪≫ e.symm⟩⟩

/-- An object with finite-dimensional total cohomology is compact, when comodules have bounded
injective dimension. -/
theorem factorsFiniteSums_of_finite (N : ℕ)
    (hdim : ∀ M : Comod.{u, u, u} k A, HasInjectiveDimensionLT M (N + 1))
    (X : DerivedCategory (Comod.{u, u, u} k A))
    (h₁ : {n : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor _ n).obj X)}.Finite)
    (h₂ : ∀ n, Module.Finite k ((forget k A).obj ((DerivedCategory.homologyFunctor _ n).obj X))) :
    factorsFiniteSums.{u} (DerivedCategory (Comod.{u, u, u} k A)) X := by
  obtain ⟨K, a, b, hzero, hfin, ⟨e⟩⟩ := exists_finite_representative X h₁ h₂
  have : K.IsStrictlyGE a := (K.isStrictlyGE_iff a).2 fun i hi => hzero i (Or.inl hi)
  have : K.IsStrictlyLE b := (K.isStrictlyLE_iff b).2 fun i hi => hzero i (Or.inr hi)
  refine (factorsFiniteSums.{u} _).prop_of_iso e
    (CochainComplex.induction_truncation
      (fun L => factorsFiniteSums.{u} _ (DerivedCategory.Q.obj L)) ?_ (fun {L L'} f hf => ?_)
      (fun S hS h h' => ?_) (a := a) (b := b) K fun p H ⟨eH⟩ => ?_)
  · exact fun J Y _ f => ⟨∅, (DerivedCategory.Q.map_isZero (isZero_zero _)).eq_of_src _ _⟩
  · exact ⟨(factorsFiniteSums.{u} _).prop_of_iso (asIso (DerivedCategory.Q.map f)),
      (factorsFiniteSums.{u} _).prop_of_iso (asIso (DerivedCategory.Q.map f)).symm⟩
  · exact (factorsFiniteSums.{u} _).ext_of_isTriangulatedClosed₂ _
      (DerivedCategory.triangleOfSES_distinguished hS) h h'
  · have := h₂ p
    have : Module.Finite k ((forget k A).obj H) := Module.Finite.equiv ((forget k A).mapIso
      ((DerivedCategory.homologyFunctor _ p).mapIso e.symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ p).app K ≪≫ eH.symm)).toLinearEquiv
    exact factorsFiniteSums_single_of_finite H p N hdim

/-- The compact objects of the derived category of comodules are the objects with
finite-dimensional total cohomology. -/
theorem factorsFiniteSums_iff_finite (N : ℕ)
    (hdim : ∀ M : Comod.{u, u, u} k A, HasInjectiveDimensionLT M (N + 1))
    (X : DerivedCategory (Comod.{u, u, u} k A)) :
    factorsFiniteSums.{u} (DerivedCategory (Comod.{u, u, u} k A)) X ↔
      {n : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor _ n).obj X)}.Finite ∧
        ∀ n, Module.Finite k ((forget k A).obj ((DerivedCategory.homologyFunctor _ n).obj X)) :=
  ⟨finite_cohomology_of_factorsFiniteSums, fun h => factorsFiniteSums_of_finite N hdim X h.1 h.2⟩

end Comod
