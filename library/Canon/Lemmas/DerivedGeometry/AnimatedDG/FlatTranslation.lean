import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat

/-!
# Flatness of maps of dg algebras read on animated algebras

A map of semifree dg algebras whose edge of animated algebras is flat is flat, and if that edge
is faithfully flat the spectra of its homology in degree zero surject.

## Main results

* `DerivedGeometry.isFlatMap_of_isFlat_toAnimated`,
  `DerivedGeometry.mem_range_comap_of_isFaithfullyFlat`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- Faithfully flat ring maps are respected by isomorphisms. -/
theorem respectsIso_faithfullyFlat :
    RingHom.RespectsIso
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) => f.FaithfullyFlat) :=
  RingHom.FaithfullyFlat.respectsIso

variable {e : (animatedAlgebras k) _⦋1⦌}

/-- A faithfully flat map of animated algebras is faithfully flat on `π₀`. -/
theorem IsFaithfullyFlat.faithfullyFlat (h : IsFaithfullyFlat e) :
    ((piZeroChain e).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom.FaithfullyFlat :=
  h.2

/-- Étale maps of animated algebras are flat. -/
theorem IsEtale.isFlat (h : IsEtale e) : IsFlat e :=
  h.1

end animatedAlgebras

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable [Algebra ℚ k]

variable (σ : (DGAlgebra k) _⦋1⦌)

/-- The spectra of `H₀` along an edge with faithfully flat edge of animated algebras surject. -/
theorem surjective_comap_simplexMap
    (h : animatedAlgebras.IsFaithfullyFlat ((toAnimated k).app _ σ)) :
    Function.Surjective (PrimeSpectrum.comap
      (zeroHomologyMap (simplexMap (m := op ⦋1⦌) σ (Fin.zero_le (1 : Fin 2)))).toRingHom) := by
  have e : (zeroHomologyMap (simplexMap (m := op ⦋1⦌) σ (Fin.zero_le (1 : Fin 2)))).toRingHom =
      ((zeroClassEquiv _).symm.toRingHom.comp
        (homologyZeroMap (simplexMap (m := op ⦋1⦌) σ (Fin.zero_le (1 : Fin 2))))).comp
        (zeroClassEquiv _).toRingHom :=
    RingHom.ext fun r => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← zeroClassEquiv_zeroHomologyMap, RingEquiv.symm_apply_apply]
  refine ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 ?_).2
  rw [e, homologyZeroMap_simplexMap]
  exact animatedAlgebras.respectsIso_faithfullyFlat.2 _ _
    (animatedAlgebras.respectsIso_faithfullyFlat.1 _ _
      (animatedAlgebras.respectsIso_faithfullyFlat.2 _ _
        (animatedAlgebras.respectsIso_faithfullyFlat.1 _ _ h.faithfullyFlat)))

/-- A map of semifree algebras with flat edge of animated algebras is flat. -/
theorem isFlatMap_of_isFlat_toAnimated (φ : R.1 ⟶ S.1)
    (h : animatedAlgebras.IsFlat ((toAnimated k).app _ (algebraEdge φ).edge)) : IsFlatMap φ :=
  (congrArg (fun ψ : R.1 ⟶ S.1 => IsFlatMap ψ) (simplexMap_algebraEdge φ)).mp
    (isFlatMap_simplexMap _ h)

/-- The spectra of `H₀` along a map with faithfully flat edge of animated algebras surject. -/
theorem mem_range_comap_of_isFaithfullyFlat (φ : R.1 ⟶ S.1)
    (h : animatedAlgebras.IsFaithfullyFlat ((toAnimated k).app _ (algebraEdge φ).edge))
    (p : PrimeSpectrum R.1.zeroHomology) :
    p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap φ).toRingHom) :=
  (congrArg (fun ψ : R.1 ⟶ S.1 => Function.Surjective
    (PrimeSpectrum.comap (zeroHomologyMap ψ).toRingHom)) (simplexMap_algebraEdge φ)).mp
      (surjective_comap_simplexMap _ h) p

end DerivedGeometry

end
