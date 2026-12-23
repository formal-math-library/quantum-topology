import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Amplitude
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Perfect models of complexes that come from a Noetherian ring

A complex over `A` obtained by extension of scalars from a bounded complex of flat modules with
finitely generated cohomology over a Noetherian ring receives a quasi-isomorphism from a complex
of finitely generated projective `A`-modules. Exactness modulo every maximal ideal above a degree
`d` allows cutting that complex at `d`.

## Main results

* `CochainComplex.exists_finite_projective_quasiIso_of_extendScalars`: the model.
* `CochainComplex.exists_finite_projective_quasiIso_of_exactAt`: the bound on the amplitude.
* `DerivedCategory.finite_homology_of_iso`: finite cohomology over a Noetherian ring.
-/

universe w v u

open CategoryTheory Limits

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extension of scalars keeps finitely generated projective modules finitely generated
projective. -/
theorem finite_projective_extendScalars_obj (M : ModuleCat.{u} R) [Module.Finite R M]
    [Module.Projective R M] :
    Module.Finite S ((extendScalars.{u, u, u} f).obj M) ∧
      Module.Projective S ((extendScalars.{u, u, u} f).obj M) :=
  letI := f.toAlgebra
  ⟨inferInstanceAs (Module.Finite S (TensorProduct R S M)),
    inferInstanceAs (Module.Projective S (TensorProduct R S M))⟩

/-- Extension of scalars keeps flat modules flat. -/
theorem flat_extendScalars_obj (M : ModuleCat.{u} R) [Module.Flat R M] :
    Module.Flat S ((extendScalars.{u, u, u} f).obj M) :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Flat S (TensorProduct R S M))

end ModuleCat

namespace CochainComplex

section

variable {C : Type*} [Category C] [HasZeroMorphisms C] {D : Type*} [Category D]
  [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℤ) (n : ℤ)

/-- A functor applied in each degree keeps a lower bound on the degrees. -/
theorem isStrictlyGE_mapHomologicalComplex [K.IsStrictlyGE n] :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex _).obj K) n :=
  (isStrictlyGE_iff _ n).mpr fun i hi => F.map_isZero (K.isZero_of_isStrictlyGE n i hi)

/-- A functor applied in each degree keeps an upper bound on the degrees. -/
theorem isStrictlyLE_mapHomologicalComplex [K.IsStrictlyLE n] :
    CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex _).obj K) n :=
  (isStrictlyLE_iff _ n).mpr fun i hi => F.map_isZero (K.isZero_of_isStrictlyLE n i hi)

end

variable {A : Type u} [CommRing A]

/-- A complex over `A` that is the extension of scalars of a complex of flat modules in the
degrees `0, …, n` with finitely generated cohomology over a Noetherian ring receives a
quasi-isomorphism from a complex of finitely generated projective `A`-modules in those degrees. -/
theorem exists_finite_projective_quasiIso_of_extendScalars {A₀ : Type u} [CommRing A₀]
    [IsNoetherianRing A₀] (φ : A₀ →+* A) (n : ℕ) (C₀ : CochainComplex (ModuleCat.{u} A₀) ℤ)
    [C₀.IsStrictlyGE 0] [C₀.IsStrictlyLE n] (hflat : ∀ i, Module.Flat A₀ (C₀.X i))
    (hfin : ∀ i, Module.Finite A₀ (C₀.homology i)) {C : CochainComplex (ModuleCat.{u} A) ℤ}
    (e : ((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex _).obj C₀ ≅ C) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (ψ : P ⟶ C), P.IsStrictlyGE 0 ∧ P.IsStrictlyLE n ∧
      (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧ QuasiIso ψ := by
  obtain ⟨K, χ, _, _, hK, _⟩ := C₀.exists_finite_projective_quasiIso n hflat hfin
  have := quasiIso_map_extendScalars φ χ n
    (fun i => have := (hK i).2; inferInstance) hflat
  refine ⟨((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex _).obj K,
    ((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex _).map χ ≫ e.hom,
    isStrictlyGE_mapHomologicalComplex _ K 0, isStrictlyLE_mapHomologicalComplex _ K n,
    fun i => ?_, inferInstance⟩
  have := (hK i).1
  have := (hK i).2
  exact ModuleCat.finite_projective_extendScalars_obj φ (K.X i)

/-- If a bounded above complex of flat modules receives a quasi-isomorphism from a bounded
complex of finitely generated projective modules and is exact above degree `d` after reduction
modulo every maximal ideal, it receives one from such a complex that vanishes above `d`. -/
theorem exists_finite_projective_quasiIso_of_exactAt {P C : CochainComplex (ModuleCat.{u} A) ℤ}
    (ψ : P ⟶ C) [QuasiIso ψ] (n a d : ℤ) [P.IsStrictlyLE n] [P.IsStrictlyGE a] [C.IsStrictlyLE n]
    (hP : ∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i))
    (hflat : ∀ i, Module.Flat A (C.X i))
    (hd : ∀ m : Ideal A, m.IsMaximal → ∀ i, d < i → HomologicalComplex.ExactAt
      (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk m)).mapHomologicalComplex _).obj C)
        i) :
    ∃ (L : CochainComplex (ModuleCat.{u} A) ℤ) (χ : L ⟶ C), L.IsStrictlyGE a ∧
      L.IsStrictlyLE d ∧ (∀ i, Module.Finite A (L.X i) ∧ Module.Projective A (L.X i)) ∧
        QuasiIso χ := by
  obtain ⟨L, χ, hLa, hLd, hL, _⟩ :=
    P.exists_finite_projective_quasiIso_truncation n a d hP fun m hm i hi => by
      have := quasiIso_map_extendScalars (Ideal.Quotient.mk m) ψ n
        (fun i => have := (hP i).2; inferInstance) hflat
      have h := hd m hm (i + 1) (by lia)
      rw [← exactAt_iff_of_quasiIsoAt
          (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk m)).mapHomologicalComplex _).map
            ψ) (i + 1),
        HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h
      exact h
  exact ⟨L, χ ≫ ψ, hLa, hLd, hL, inferInstance⟩

/-- The model of `exists_finite_projective_quasiIso_of_extendScalars` may be taken in the degrees
`0, …, d` if the complex is exact above `d` after reduction modulo every maximal ideal. -/
theorem exists_finite_projective_quasiIso_of_extendScalars_of_exactAt {A₀ : Type u} [CommRing A₀]
    [IsNoetherianRing A₀] (φ : A₀ →+* A) (n : ℕ) (C₀ : CochainComplex (ModuleCat.{u} A₀) ℤ)
    [C₀.IsStrictlyGE 0] [C₀.IsStrictlyLE n] (hflat : ∀ i, Module.Flat A₀ (C₀.X i))
    (hfin : ∀ i, Module.Finite A₀ (C₀.homology i)) {C : CochainComplex (ModuleCat.{u} A) ℤ}
    (e : ((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex _).obj C₀ ≅ C) (d : ℤ)
    (hd : ∀ m : Ideal A, m.IsMaximal → ∀ i, d < i → HomologicalComplex.ExactAt
      (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk m)).mapHomologicalComplex _).obj C)
        i) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (ψ : P ⟶ C), P.IsStrictlyGE 0 ∧ P.IsStrictlyLE d ∧
      (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧ QuasiIso ψ := by
  obtain ⟨P, ψ, _, _, hP, _⟩ :=
    exists_finite_projective_quasiIso_of_extendScalars φ n C₀ hflat hfin e
  have := isStrictlyLE_mapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} φ) C₀ n
  have : C.IsStrictlyLE n := isStrictlyLE_of_iso e n
  refine exists_finite_projective_quasiIso_of_exactAt ψ n 0 d hP (fun i => ?_) hd
  have := hflat i
  have : Module.Flat A
      ((((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex _).obj C₀).X i) :=
    ModuleCat.flat_extendScalars_obj φ (C₀.X i)
  exact Module.Flat.of_linearEquiv (HomologicalComplex.Hom.isoApp e i).symm.toLinearEquiv

end CochainComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] [IsNoetherianRing R] {ι : Type*} {c : ComplexShape ι}

/-- Over a Noetherian ring, a complex of finitely generated modules has finitely generated
homology. -/
theorem finite_homology (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)
    [Module.Finite R (K.X i)] : Module.Finite R (K.homology i) := by
  have : Module.Finite R (K.sc i).X₂ := ‹Module.Finite R (K.X i)›
  have : IsNoetherian R (K.sc i).X₂ := inferInstance
  have : Module.Finite R (K.sc i).moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite R
      (LinearMap.ker (K.sc i).g.hom ⧸ LinearMap.range (K.sc i).moduleCatToCycles))
  exact Module.Finite.equiv (K.sc i).moduleCatHomologyIso.toLinearEquiv.symm

end HomologicalComplex

namespace DerivedCategory

/-- Over a Noetherian ring, an object of the derived category isomorphic to a complex of finitely
generated modules has finitely generated cohomology. -/
theorem finite_homology_of_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {P : CochainComplex (ModuleCat.{u} A) ℤ}
    {Y : DerivedCategory (ModuleCat.{u} A)} (e : Q.obj P ≅ Y) (i : ℤ)
    [Module.Finite A (P.X i)] :
    Module.Finite A ((homologyFunctor (ModuleCat.{u} A) i).obj Y) :=
  have : Module.Finite A
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i).obj P) :=
    P.finite_homology i
  Module.Finite.equiv (((homologyFunctorFactors (ModuleCat.{u} A) i).app P).symm ≪≫
    (homologyFunctor _ i).mapIso e).toLinearEquiv

end DerivedCategory
