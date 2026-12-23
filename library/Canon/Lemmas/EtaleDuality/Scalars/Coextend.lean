import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Twists
import Canon.Lemmas.EtaleDuality.Coefficients.RestrictScalars
import Canon.Lemmas.EtaleDuality.Engine.AffineGenerators
import Canon.Lemmas.EtaleDuality.Scalars.Kernel

/-!
# Coextension of scalars of étale sheaves

Let `a` be a regular element of a ring `R`. The sheaves of `R ⧸ a`-modules are the sheaves of
`R`-modules that `a` kills. The coextension of scalars takes a sheaf of `R`-modules to its part that
`a` kills. Multiplication by `a` is surjective on injective sheaves, so that the right derived
functor is easy to compute.

## Main definitions

* `EtaleDuality.EtaleSheaf.coextendScalars`: the coextension of scalars.

## Main results

* `EtaleDuality.EtaleSheaf.epi_smul_id`: multiplication by a regular element on injective sheaves.
* `EtaleDuality.EtaleComplex.prop_coextendScalars`: the right derived functor of the coextension of
  scalars at a sheaf of `R ⧸ a`-modules.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- Multiplication by `a` is surjective on injective objects, if it is injective on a separating
family. -/
theorem epi_smul_id_of_injective {C R : Type*} [Category* C] [Preadditive C] [Ring R] [Linear R C]
    {P : ObjectProperty C} (hP : P.IsSeparating) {a : R} (h : ∀ S, P S → Mono (a • 𝟙 S)) (I : C)
    [Injective I] : Epi (a • 𝟙 I) :=
  Preadditive.epi_of_cancel_zero _ fun {Z} f hf ↦ hP _ _ fun S hS s ↦ by
    have := h S hS
    rw [comp_zero, ← Injective.comp_factorThru s (a • 𝟙 S)]
    rw [Linear.smul_comp, Category.id_comp] at hf ⊢
    rw [Linear.smul_comp, ← Linear.comp_smul, hf, comp_zero]

/-- Multiplication by `a` is injective on direct sums, if it is so on the summands. -/
theorem mono_smul_id_sigma {C R : Type*} [Category* C] [Preadditive C] [Ring R] [Linear R C] {a : R}
    {ι : Type*} [HasColimitsOfShape (Discrete ι) C]
    [(colim (J := Discrete ι) (C := C)).PreservesMonomorphisms] {M : C} (h : Mono (a • 𝟙 M)) :
    Mono (a • 𝟙 (∐ fun _ : ι ↦ M)) := by
  let f : Discrete.functor (fun _ : ι ↦ M) ⟶ Discrete.functor fun _ : ι ↦ M :=
    Discrete.natTrans fun _ ↦ a • 𝟙 M
  have (i : Discrete ι) : Mono (f.app i) := h
  have := NatTrans.mono_of_mono_app f
  have h : a • 𝟙 (∐ fun _ : ι ↦ M) = colim.map f := Sigma.hom_ext _ _ fun i ↦ by simp [f]
  rw [h]
  infer_instance

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

section Regular

variable {a : R} (ha : a ∈ nonZeroDivisors R)

include ha

/-- Multiplication by a regular element is injective on free sheaves. -/
theorem mono_smul_id_freeSheaf (U : X.Etale) : Mono (a • 𝟙 (freeSheaf R U)) := by
  let P := Presheaf.freeYoneda U (ModuleCat.of R R)
  have (W : X.Etaleᵒᵖ) : Mono ((a • 𝟙 P).app W) := mono_smul_id_sigma
    ((ModuleCat.mono_iff_injective _).2 fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).1)
  have : Mono (a • 𝟙 P) := NatTrans.mono_of_mono_app _
  let F := presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)
  have : F.Linear R := ComplementaryLemmas.linear_leftAdjoint (sheafificationAdjunction _ _)
  exact ((F.map_smul _ _).trans (congrArg (a • ·) (F.map_id P))) ▸ F.map_mono (a • 𝟙 P)

/-- Multiplication by a regular element is surjective on injective sheaves. -/
theorem EtaleSheaf.epi_smul_id (I : EtaleSheaf R X) [Injective I] : Epi (a • 𝟙 I) :=
  epi_smul_id_of_injective isSeparating_affineFreeSheaves
    (by rintro _ ⟨U⟩; exact mono_smul_id_freeSheaf ha _) I

end Regular

section Adjunction

variable {κ : Type u} [CommRing κ] (φ : R →+* κ) (X)

/-- The coextension of scalars of étale sheaves of modules. -/
abbrev EtaleSheaf.coextendScalars : EtaleSheaf R X ⥤ EtaleSheaf κ X :=
  sheafCompose X.smallEtaleTopology (ModuleCat.coextendScalars φ)

/-- The coextension of scalars is right adjoint to the restriction of scalars. -/
def EtaleSheaf.restrictCoextendScalarsAdj :
    EtaleSheaf.restrictScalars X φ ⊣ EtaleSheaf.coextendScalars X φ :=
  StatementNotions.WebsterWilliamson.sheafComposeAdjunction X.smallEtaleTopology
    (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ)

instance : (EtaleSheaf.coextendScalars X φ).Additive :=
  (EtaleSheaf.restrictCoextendScalarsAdj X φ).right_adjoint_additive

end Adjunction

/-- The sheaves of `R ⧸ a`-modules are killed by `a`. -/
theorem EtaleSheaf.smul_id_restrictScalars {a : R} (N : EtaleSheaf (R ⧸ Ideal.span {a}) X) :
    a • 𝟙 ((EtaleSheaf.restrictScalars X (Ideal.Quotient.mk (Ideal.span {a}))).obj N) = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  exact (congrArg (fun b : R ⧸ Ideal.span {a} ↦ b • (show N.obj.obj U from x))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self a))).trans (zero_smul _ _)

namespace EtaleComplex

open EtaleSheaf

/-- A triangulated subcategory that contains a sheaf of `R ⧸ a`-modules contains the right derived
functor of the coextension of scalars at this sheaf. -/
theorem prop_coextendScalars {a : R} (ha : a ∈ nonZeroDivisors R)
    {P : ObjectProperty (EtaleComplex (R ⧸ Ideal.span {a}) X)} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {N : EtaleSheaf (R ⧸ Ideal.span {a}) X}
    (hN : P ((Plus.singleFunctor _ 0).obj N)) :
    P ((coextendScalars X (Ideal.Quotient.mk (Ideal.span {a}))).rightDerivedFunctorPlus.obj
      ((restrictScalars X (Ideal.Quotient.mk (Ideal.span {a}))).mapDerivedPlus.obj
        ((Plus.singleFunctor _ 0).obj N))) := by
  have := StableSystemCat.full_restrictScalars.{u} (f := Ideal.Quotient.mk (Ideal.span {a}))
    Ideal.Quotient.mk_surjective
  exact P.prop_of_iso ((coextendScalars X _).rightDerivedFunctorPlus.mapIso
      ((mapDerivedPlusSingleIso (restrictScalars X _) 0).symm.app N))
    (prop_rightDerivedFunctorPlus_obj (isExactOnInjectives_counit
      (restrictCoextendScalarsAdj X _) (β := Linear.toCatCenter R (EtaleSheaf R X) a)
      smul_id_restrictScalars (fun _ ↦ essImage_restrictScalars) fun I _ ↦ epi_smul_id ha I) hN)

end EtaleComplex

end EtaleDuality
