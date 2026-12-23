/-
The cellular category of open surfaces and the chains on their moduli spaces.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenSymmetry
import Canon.Lemmas.ChainFactorization.QuasiIsomorphic
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.DiscValues
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Flags

/-!
# The cellular category and the chains on moduli spaces

The cellular category `O^d_Λ` of open surfaces is quasi-isomorphic to the category of chains on the
moduli spaces of open surfaces, as differential graded symmetric monoidal categories. This is
the part of Lemma 6.1.7 of Costello's paper on topological conformal field theories and Calabi–Yau
categories that concerns categories.

## Main results

* `FurtherNotions.OpenCategory.quasiIsomorphic_moduliChains`
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenCategory

variable {K : Type u} [CommRing K]

theorem isQuasiIsomorphism_chainFunctor {L : Type u} {S T : OrientedCategory L} (F : S.Hom T)
    {d : ℤ} (h : IsQuasiFullyFaithful (F.chainFunctor K d)) :
    IsQuasiIsomorphism (A := ⟨S.ChainCategory K d⟩) (B := ⟨T.ChainCategory K d⟩)
      (F.chainFunctor K d) :=
  ⟨⟨fun ⟨_⟩ ⟨_⟩ h => congrArg _ (congrArg OrientedCategory.ChainCategory.boundary h),
    F.surjective_obj⟩, h, ⟨F.splitting⟩⟩

/-- **The cellular category of open surfaces** is quasi-isomorphic to the category of chains on the
moduli spaces of open surfaces, with coefficients in every power of the determinant lines. -/
theorem quasiIsomorphic_moduliChains (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u) :
    QuasiIsomorphic (⟨Open K d L⟩ : DGCat K) ⟨ModuliChains K d L⟩ := by
  let T := SurfaceFamily.orientationTheory L
  let D := (Universal.contraction L K d).discSystem
  have hobj : Function.Injective D.functor.obj := fun X Y h =>
    ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk
      (congrArg Subtype.val (congrArg OrientedCategory.ChainCategory.boundary h)))
  have h₁ : IsQuasiIsomorphism (K := K) (A := ⟨Open K d L⟩)
      (B := ⟨(fillingFlags T).ChainCategory K d⟩) D.functor :=
    ⟨⟨hobj, D.surjective_functor_obj⟩, isQuasiFullyFaithful_discSystem, ⟨D.splitting⟩⟩
  have h₂ : IsQuasiIsomorphism (K := K) (A := ⟨(surfaceCategory L).ChainCategory K d⟩)
      (B := ⟨ModuliChains K d L⟩) (ModuliChains.ofClasses K d L) :=
    ⟨⟨fun ⟨_⟩ ⟨_⟩ h => congrArg _ (congrArg ModuliChains.boundary h), fun X => ⟨⟨X.boundary⟩, rfl⟩⟩,
      ModuliChains.isQuasiFullyFaithful_ofClasses K d L, ⟨ModuliChains.splitting K d L⟩⟩
  exact .trans _ _ _ (.rel _ _ ⟨_, h₁⟩) (.trans _ _ _ (.symm _ _ (.rel _ _
    ⟨_, isQuasiIsomorphism_chainFunctor _ (isQuasiFullyFaithful_flaggedSurfacesToFlags d)⟩))
      (.trans _ _ _ (.rel _ _ ⟨_, isQuasiIsomorphism_chainFunctor _
        (isQuasiFullyFaithful_flaggedSurfacesToSurfaces
          (SurfaceFamily.isSmooth_orientationTheory L) d)⟩)
        (.trans _ _ _ (.rel _ _ ⟨_, isQuasiIsomorphism_chainFunctor _
          ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
            bijective_classMap_orientedFamilyMap)⟩) (.rel _ _ ⟨_, h₂⟩))))

end FurtherNotions.OpenCategory

end
