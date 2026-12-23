import Canon.DerivedGeometry.IndCoherentSheaves
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineRepresented
import Canon.Lemmas.InfinityCat.IndEquivalence.Extension

/-!
# Ind-coherent sheaves on affine schemes with perfect coherent sheaves

Let the quasi-coherent sheaves on an affine scheme be an Ind-completion of the coherent ones, as
they are if the scheme is smooth.  Then the ind-coherent sheaves are equivalent to the
quasi-coherent ones, by each functor that preserves filtered colimits and extends the inclusion of
the coherent sheaves.

See more: D. Gaitsgory and N. Rozenblyum, *A study in derived algebraic geometry I*, Chapter 4,
Section 1.

## Main results

* `DerivedGeometry.Prestack.exists_isFilteredExtension_isEquivalence`: existence.
* `DerivedGeometry.Prestack.isEquivalence_of_isFilteredExtension`: each one is an equivalence.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k} {z : Z.points _⦋0⦌}

/-- The quasi-coherent sheaves on an affine scheme are the modules over an algebra. -/
theorem exists_isEquivalence_semifreeModules (hz : IsStronglyInitial z) :
    ∃ (R : { R : CommDGAlgCat.{u} k // IsSemifree R })
      (E : (QCoh Z : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeModules R).Obj), IsEquivalence E := by
  obtain ⟨y, hy⟩ : ∃ y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y := by
    obtain ⟨hP, hQ, G, hFG, hGF⟩ :=
      isEquivalence_dgPoints_fst (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Z
    have hG : IsEquivalence G := ⟨hQ, hP, _, hGF.symm, hFG.symm⟩
    exact ⟨_, hG.isStronglyInitial_app hz⟩
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial Z hy
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ y)
  generalize underlyingEvaluation Z y = E at hE
  generalize (dgPoints.algebra Z).app _ y = v at E hE hR
  subst hR
  have := hE.2.1
  exact ⟨R, _, hE.comp (isEquivalence_of_isIso (moduleNerveIso R).inv)⟩

variable (hZ : IsSchemeAlmostFiniteType Z) (hz : IsStronglyInitial z)
  (hI : IsIndCompletion.{u} (coherentSheavesIncl Z))
include hZ hz hI

/-- The inclusion of the coherent sheaves extends to an equivalence. -/
theorem exists_isFilteredExtension_isEquivalence :
    ∃ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
      (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
      (IsIndCompletion.{u} j ∧ IsFilteredExtension.{u} j (coherentSheavesIncl Z) Ψ) ∧
        IsEquivalence Ψ := by
  obtain ⟨R, E, hE⟩ := exists_isEquivalence_semifreeModules hz
  obtain ⟨F, hF⟩ :=
    hI.exists_isEquivalence_indCategory (isFullInclusion_infinityCat_fullSubcomplex _) hE
  rw [indCoherentSheaves_eq hZ]
  obtain ⟨hQ, hQ', G, hFG, hGF⟩ := id hF
  have hG : IsEquivalence G := ⟨hQ', hQ, F, hGF.symm, hFG.symm⟩
  have h := hFG.comp_left (coherentSheavesIncl Z)
  rw [Category.comp_id] at h
  exact ⟨coherentSheavesIncl Z ≫ F, G,
    ⟨hI.comp_isEquivalence hF, fun _ _ _ c _ hc => (hG.mapsToColimit_iff c).2 hc, h.symm⟩, hG⟩

/-- **Each extension of the inclusion of the coherent sheaves is an equivalence.** -/
theorem isEquivalence_of_isFilteredExtension
    {j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    {Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hj : IsIndCompletion.{u} j) (h : IsFilteredExtension.{u} j (coherentSheavesIncl Z) Ψ) :
    IsEquivalence Ψ := by
  obtain ⟨R, E, hE⟩ := exists_isEquivalence_semifreeModules hz
  obtain ⟨-, Ψ', -, hΨ'⟩ := exists_isFilteredExtension_isEquivalence hZ hz hI
  exact h.isEquivalence hj hI (hΨ'.comp hE) hE

end DerivedGeometry.Prestack
