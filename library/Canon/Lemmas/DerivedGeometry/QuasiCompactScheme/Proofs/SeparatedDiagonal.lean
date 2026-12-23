import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Animated
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.SeparatedPairs
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers

/-!
# Separated quasi-compact derived schemes have affine diagonal

A quasi-compact derived scheme whose underlying scheme is separated has affine diagonal: on the
ring of each pair of points, separatedness gives functions each inverted only at pairs inside one
affine open, with a combination equal to one on the diagonal, and descent does the rest.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `DerivedGeometry.Prestack.hasAffineDiagonal_of_isSeparated`
* `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.hasAffineDiagonal`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- **A separated quasi-compact derived scheme has affine diagonal.** -/
theorem hasAffineDiagonal_of_isSeparated (hZ : IsQuasiCompactScheme Z)
    {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}
    (he : IsUnderlyingScheme Z.obj X₀ e) [AlgebraicGeometry.IsSeparated X₀.hom] :
    HasAffineDiagonal Z.proj := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hπ := hasLocalisations_piZero hT
  have hd : HasBasicDescent (animatedAlgebras.piZero k) Z.proj := fun s m f hf =>
    restricts_unitArrows_of_isDerivedStack hT hZ.1 s m f hf
  have hinit := animatedAlgebras.exists_isStronglyInitial k
  obtain ⟨s, hnat, hfull, hsurj⟩ := exists_pointFunction he
  obtain ⟨n, P, hP, hfield⟩ := hZ.2
  exact hasAffineDiagonal_of_isSeparated_pointFunction (animatedAlgebras.piZero k)
    (fun A σ => let ⟨v, j, hj⟩ := hsurj A σ; ⟨_, j, hj, fun x g hg => hfull x v g hg⟩)
    (fun i => (hP i).1) hfield Z.property hd hπ hinit
    (fun t s' m f hf => restricts_unitArrows_slice hT t s' m f hf) (hasGluedAlgebras_piZero hT)
    (animatedAlgebras.hasPushouts k) (fun i => (hP i).2) hnat

/-- **A scheme almost of finite type has affine diagonal.** -/
theorem IsSchemeAlmostFiniteType.hasAffineDiagonal (hZ : IsSchemeAlmostFiniteType Z) :
    HasAffineDiagonal Z.proj := by
  obtain ⟨hqc, -, X₀, e, he, hsep⟩ := hZ
  exact hasAffineDiagonal_of_isSeparated hqc he

end DerivedGeometry.Prestack

end
