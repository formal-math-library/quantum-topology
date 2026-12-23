import Canon.Lemmas.CategoryTheory.NoetherianJointly
import Canon.Lemmas.EtaleDuality.Constructible
import Canon.Lemmas.EtaleDuality.Integral.Conservative
import Canon.Lemmas.EtaleDuality.Recollement

/-!
# Constructible complexes and finite morphisms

A complex of étale sheaves is constructible if its direct image along a finite morphism is
(`EtaleDuality.EtaleComplex.isConstructible_of_push`).
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {X Z : Scheme.{u}} (f : Z ⟶ X) [IsFinite f]
  {K : EtaleComplex κ Z}

/-- The cohomology of a complex vanishes in the degrees in which the cohomology of its direct image
along a finite morphism does. -/
theorem isZero_homology_of_push {n : ℤ}
    (h : IsZero ((Plus.homologyFunctor _ n).obj ((push κ f).obj K))) :
    IsZero ((Plus.homologyFunctor _ n).obj K) :=
  EtaleSheaf.isZero_of_isZero_push f (h.of_iso ((pushHomologyIso κ f n).symm.app K))

/-- A complex is zero if its direct image along a finite morphism is. -/
theorem isZero_of_push (hK : IsZero ((push κ f).obj K)) : IsZero K :=
  (plus_isZero_iff _).2 fun n ↦ isZero_homology_of_push f ((plus_isZero_iff _).1 hK n)

/-- A complex is constructible if its direct image along a finite morphism is. -/
theorem isConstructible_of_push (hK : IsConstructible ((push κ f).obj K)) : IsConstructible K := by
  obtain ⟨⟨n, hn⟩, hK⟩ := hK
  refine ⟨⟨n, (plus_isLE_iff _ _).2 fun m hm ↦
    isZero_homology_of_push f ((plus_isLE_iff _ _).1 hn m hm)⟩, fun m ↦ ?_⟩
  have h : JointlyReflectIsomorphisms fun _ : Unit ↦ EtaleSheaf.push κ f :=
    ⟨fun φ hφ ↦ have := hφ (); isIso_of_reflects_iso φ (EtaleSheaf.push κ f)⟩
  have : IsNoetherianObject ((EtaleSheaf.push κ f).obj ((Plus.homologyFunctor _ m).obj K)) :=
    ⟨isNoetherianObject.prop_of_iso ((pushHomologyIso κ f m).app K) (hK m)⟩
  exact (h.isNoetherianObject _).prop

end EtaleDuality.EtaleComplex
