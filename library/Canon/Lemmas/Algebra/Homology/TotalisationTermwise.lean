/-
Totalisations resolving a functor.
-/
import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.Algebra.Homology.TotalisationDerived
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Totalisations resolving a functor

A complex-valued functor with an augmentation to an exact functor in degree zero that totalises to
quasi-isomorphisms gives, on derived categories, that functor applied termwise.

## Main results

* `HomologicalComplex₂.derivedTotalisationIsoMap`
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace HomologicalComplex₂

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]
  [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (τ : Φ ⟶ G ⋙ HomologicalComplex.single B (up ℤ) 0)
  (hτ : ∀ L, QuasiIso ((totalisationMap τ).app L))

/-- A totalisation naturally quasi-isomorphic to a functor in degree zero is that functor applied
termwise, in the derived category. -/
def qTotalisationIsoMap :
    totalisation Φ ⋙ DerivedCategory.Q ≅
      G.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q :=
  (NatIso.ofComponents (F := totalisation Φ ⋙ DerivedCategory.Q)
    (G := totalisation (G ⋙ HomologicalComplex.single B (up ℤ) 0) ⋙ DerivedCategory.Q)
    (fun L => @asIso _ _ _ _ (DerivedCategory.Q.map ((totalisationMap τ).app L))
      (Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ)) _
        ((HomologicalComplex.mem_quasiIso_iff _).2 (hτ L))))
    (fun φ => (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map ((totalisationMap τ).naturality φ)).trans
        (DerivedCategory.Q.map_comp _ _)))) ≪≫
    Functor.isoWhiskerRight (totalisationSingleIso G) DerivedCategory.Q

/-- The same on derived categories. -/
def derivedTotalisationIsoMap
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q)) :
    derivedTotalisation Φ h ≅ G.mapDerivedCategory :=
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
      (G.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    (totalisation Φ ⋙ DerivedCategory.Q) (G.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
    _ _ (qTotalisationIsoMap G τ hτ)

end HomologicalComplex₂

end
