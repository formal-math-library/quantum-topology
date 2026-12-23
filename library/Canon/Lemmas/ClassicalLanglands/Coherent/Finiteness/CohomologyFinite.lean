import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DirectImage
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CechFinite

/-!
# From finite Čech cohomology to finite cohomology

For a separated scheme over a ring and a finite affine cover, the cohomology `Hⁱ(X, M)` of a
quasi-coherent module is that of the Čech complex, so it is finitely generated with it. The Čech
cohomology of a direct image is finitely generated when that of the module is.

## Main results

* `AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_hasFiniteCech`.
* `AlgebraicGeometry.Scheme.Modules.hasFiniteCech_pushforward`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X Y : Scheme.{u}} (f : X ⟶ Spec A) {ι κ : Type} [LinearOrder ι]
  [Fintype ι] [LinearOrder κ] [Fintype κ] {U : ι → X.Opens}

/-- The homology of the Čech complex in a degree of the naturals. -/
def cechModuleComplexHomologyIso (M : X.Modules) (q : ℕ) :
    (cechModuleComplex f U M).homology (q : ℤ) ≅
      (FinsetComplex.complex (cechModuleSystem f U M)).homology q :=
  HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The homology of a complex that computes `RΓ(X, M)` is the cohomology of `M`. -/
def cohomologyIsoOfIso {K : CochainComplex (ModuleCat.{u} A) ℤ} {M : X.Modules}
    (e : DerivedCategory.Q.obj K ≅ derivedSectionsObj f M) (i : ℤ) :
    K.homology i ≅ cohomologyModule f M i :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e

variable [X.IsSeparated]

/-- The cohomology of a quasi-coherent module with finitely generated Čech cohomology is finitely
generated. -/
theorem finite_cohomology_of_hasFiniteCech (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    {M : X.Modules} [M.IsQuasicoherent] (h : HasFiniteCech f U M) (i : ℤ) :
    Module.Finite A (cohomologyModule f M i) := by
  have e := cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) i
  obtain ⟨q, rfl⟩ | hi := em (∃ q : ℕ, (q : ℤ) = i)
  · have := h q
    exact Module.Finite.equiv ((cechModuleComplexHomologyIso f M q).symm ≪≫ e).toLinearEquiv
  · have hzero : IsZero ((cechModuleComplex f U M).homology i) :=
      ((FinsetComplex.complex (cechModuleSystem f U M)).extend_exactAt
        ComplexShape.embeddingUpNat i fun q hq ↦ hi ⟨q, hq⟩).isZero_homology
    have : Subsingleton ↑(cohomologyModule f M i) :=
      ModuleCat.subsingleton_of_isZero (hzero.of_iso e.symm)
    infer_instance

/-- The Čech cohomology of a direct image is finitely generated when that of the module is,
provided the Čech complexes are exact in positive degrees over an affine cover of the target. -/
theorem hasFiniteCech_pushforward (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (g : Y ⟶ X) [Y.IsSeparated] [QuasiCompact g] [QuasiSeparated g] {V : κ → Y.Opens}
    (hV : ⨆ i, V i = ⊤) (hVaff : ∀ i, IsAffineOpen (V i)) {M : Y.Modules} [M.IsQuasicoherent]
    (hexact : IsCechExactLocally g V M) (h : HasFiniteCech (g ≫ f) V M) :
    HasFiniteCech f U ((pushforward g).obj M) := by
  intro q
  have := isQuasicoherent_pushforward_obj (M := M) g
  let e₁ := cohomologyIsoOfIso f (derivedSectionsObjCechIso f ((pushforward g).obj M) hU haff) q
  let e₂ := cohomologyIsoOfIso f (derivedSectionsObjDirectImageIso g f hV hVaff hexact) q
  have := h q
  exact Module.Finite.equiv
    ((cechModuleComplexHomologyIso (g ≫ f) M q).symm ≪≫ e₂ ≪≫ e₁.symm ≪≫
      cechModuleComplexHomologyIso f ((pushforward g).obj M) q).toLinearEquiv

end AlgebraicGeometry.Scheme.Modules
