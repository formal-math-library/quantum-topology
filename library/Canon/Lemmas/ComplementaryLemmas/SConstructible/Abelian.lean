import Canon.Lemmas.ComplementaryLemmas.SConstructible.Extension
import Canon.Lemmas.ComplementaryLemmas.SConstructible.OpenSimplex
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.CategoryTheory.ObjectProperty.Extensions

/-!
# The S-constructible sheaves are an abelian category closed under extensions

The restriction of an S-constructible sheaf to each open simplex is constant, and open simplices
are contractible and locally path-connected. So the S-constructible sheaves contain zero and are
closed under kernels, cokernels, finite products and extensions.

## Main results

* the instances of `ObjectProperty.IsClosedUnderKernels` and so on for
  `AbstractSimplicialComplex.sConstructible`.
-/

open CategoryTheory Limits AbstractSimplicialComplex ComplementaryLemmas.ConstantSheaf
  TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.SConstructible

variable {ι : Type} (K : AbstractSimplicialComplex ι) (k : Type) [Field k]

/-- The kernels of maps between S-constructible sheaves are S-constructible. -/
instance isClosedUnderKernels_sConstructible : (K.sConstructible k).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, hF, hG⟩ σ hσ
    have := contractibleSpace_openSimplex hσ
    exact (constant k _).prop_of_isLimit_kernelFork
      (KernelFork.mapIsLimit c hc (TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ)))
      (hF σ hσ) (hG σ hσ)

/-- The cokernels of maps between S-constructible sheaves are S-constructible. -/
instance isClosedUnderCokernels_sConstructible : (K.sConstructible k).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, hF, hG⟩ σ hσ
    have := contractibleSpace_openSimplex hσ
    exact (constant k _).prop_of_isColimit_cokernelCofork
      (CokernelCofork.mapIsColimit c hc
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ))) (hF σ hσ) (hG σ hσ)

instance isClosedUnderIsomorphisms_sConstructible :
    (K.sConstructible k).IsClosedUnderIsomorphisms where
  of_iso e hF σ hσ := (constant k _).prop_of_iso
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ)).mapIso e) (hF σ hσ)

/-- An extension of S-constructible sheaves is S-constructible. -/
instance isClosedUnderExtensions_sConstructible :
    (K.sConstructible k).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ σ hσ := by
    have := contractibleSpace_openSimplex hσ
    have := locallyPathConnectedSpace_openSimplex hσ
    exact constant_of_shortExact
      (hS.map_of_exact (TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ)))
      (h₁ σ hσ) (h₃ σ hσ)

/-- The zero sheaf is S-constructible. -/
instance containsZero_sConstructible : (K.sConstructible k).ContainsZero where
  exists_zero := by
    have h : IsZero ((constantFunctor k K.polyhedron).obj (.of k PUnit)) :=
      Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)
    refine ⟨_, h, fun σ _ ↦ (constant_iff _).2 ⟨.of k PUnit, ⟨?_⟩⟩⟩
    exact (Functor.map_isZero _ h).iso
      (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))

/-- Finite sums of S-constructible sheaves are S-constructible. -/
instance isClosedUnderFiniteProducts_sConstructible :
    (K.sConstructible k).IsClosedUnderFiniteProducts :=
  have : (K.sConstructible k).IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    refine (K.sConstructible k).prop_of_iso ?_ ((K.sConstructible k).prop_biprod
      (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact biprod.isoProd _ _ ≪≫ IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)⟩
  .mk'

end ComplementaryLemmas.SConstructible
