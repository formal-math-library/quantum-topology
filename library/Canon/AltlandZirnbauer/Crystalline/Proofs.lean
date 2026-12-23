import Canon.AltlandZirnbauer.Crystalline.Statements
import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.BandInsulator.FreedMooreIso
import Canon.Lemmas.BandInsulator.FreedMooreRestriction
import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.FurtherNotions.FredholmK.Isomorphism

/-!
# Proofs of the classifications of band insulators and of crystalline systems

The Bloch transform gives isomorphisms of the groups of phases with the twisted equivariant
K-groups of the Brillouin torus.
-/

noncomputable section

namespace AltlandZirnbauer

open KTheory

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

/-- Freed and Moore's classification of band insulators.

Route: Freed and Moore read the Bloch transform as an equivalence of systems and twisted bundles.
Here both sides are brought to matrix fields on the torus
(`AltlandZirnbauer.TopologicalPhases.exists_addEquiv_karoubiK`): a system gives its band of
projections with the signs of its Hamiltonians, a band gives back a system by multipliers, and
gradations are made Hermitian by polar parts. A band with two gradations becomes the first site of a
half-line of cells, whose hoppings are made of the angle between the gradations: this is its family
of Fredholm operators; a family is compressed to a band of finite rank
(`AltlandZirnbauer.TopologicalPhases.existsUnique_addEquiv_fredholmK`). For a product with a class
the group is the phases of the class on the torus of momenta. Departure: Kitaev splits it by the
Baum–Connes isomorphism of the lattice and Poincaré duality; here it is split coordinate by
coordinate by the suspension isomorphism
(`AltlandZirnbauer.LatticeSymmetry.karoubiK_classGroups_real` for the real classes,
`AltlandZirnbauer.LatticeSymmetry.karoubiK_classGroups_complex` for the two complex ones).
-/
theorem band_insulator_classification_proved (d : ℕ) (σ : LatticeSymmetry d) :
    ((∀ P : InsulatorPair σ, ∃ T : GradationTriple σ.twist, P.IsBlochTransform T) ∧
      (∃ Φ : TopologicalPhases σ ≃+ KaroubiK σ.twist,
        ∀ (P : InsulatorPair σ) (T : GradationTriple σ.twist),
          P.IsBlochTransform T → Φ (TopologicalPhases.mk P) = KaroubiK.mk T) ∧
      ∃! Ψ : TopologicalPhases σ ≃+ FurtherNotions.FredholmK σ.twist,
        ∀ (P : InsulatorPair σ) (T : GradationTriple σ.twist)
          (F : FurtherNotions.TwistedFredholm σ.twist),
          P.IsBlochTransform T → F.HasDifference T →
            Ψ (TopologicalPhases.mk P) = FurtherNotions.FredholmK.mk F) ∧
    (∀ (L : CartanLabel) (s : ZMod 8), σ.IsProductWithClass L → L.degree = Sum.inl s →
      Nonempty (TopologicalPhases σ ≃+ higherKR s.val σ.realTorus ∅ (Set.mapsTo_empty _ _)) ∧
      Nonempty (TopologicalPhases σ ≃+ ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
        higherKR (s - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _))) ∧
      Nonempty (higherKR (s - (d : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+
        MomentumPhases L d)) ∧
    ∀ (L : CartanLabel) (s : ZMod 2), σ.IsProductWithClass L → L.degree = Sum.inr s →
      Nonempty (TopologicalPhases σ ≃+ higherK s.val (BrillouinTorus σ.translations) ∅) ∧
      Nonempty (TopologicalPhases σ ≃+ ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
        higherK (s - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅)) ∧
      Nonempty (higherK (s - (d : ZMod 2)).val PUnit.{1} ∅ ≃+ MomentumPhases L d) := by
  obtain ⟨Φ, hΦ⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  refine ⟨⟨fun P => ⟨P.bandTriple, P.isBlochTransform_bandTriple⟩, ⟨Φ, hΦ⟩,
    TopologicalPhases.existsUnique_addEquiv_fredholmK σ⟩,
    fun L s h hs => ?_, fun L s h hs => ?_⟩
  · obtain ⟨⟨a⟩, ⟨b⟩, c⟩ := LatticeSymmetry.karoubiK_classGroups_real h hs
    exact ⟨⟨Φ.trans a⟩, ⟨Φ.trans b⟩, c⟩
  · obtain ⟨⟨a⟩, ⟨b⟩, c⟩ := LatticeSymmetry.karoubiK_classGroups_complex h hs
    exact ⟨⟨Φ.trans a⟩, ⟨Φ.trans b⟩, c⟩

/-- Crystalline free-fermion phases as twisted equivariant K-theory.

Route: the Bloch transform is made as for band insulators, with one field of signs
(`AltlandZirnbauer.GappedSystem.isBlochTransform_bandGraded`), and every bundle is isomorphic to
the band of a system (`AltlandZirnbauer.GappedSystem.exists_bandGraded_iso`). Systems joined by a
path have isomorphic bundles because gradations on a path are conjugate by an invertible intertwiner
(`KTheory.GradedTwistedBundle.iso_of_path`). This gives an isomorphism of the groups in which only
an odd automorphism of square one makes a system or a bundle zero
(`AltlandZirnbauer.PhasesModOdd.existsUnique_addEquiv`), and it descends to the quotients by the
systems and bundles with any odd automorphism
(`AltlandZirnbauer.FreedMoorePhases.existsUnique_addEquiv_blochTransform`). Without odd elements a
graded bundle is the sum of its even and odd parts, which an odd automorphism exchanges
(`KTheory.FreedMooreK.existsUnique_karoubiK_addEquiv`). For a symmorphic group bundles are
restricted along the section; a bundle for the point group is one for the lattice group, a
translation acting by its character
(`AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_freedMooreK_addEquiv`,
`AltlandZirnbauer.LatticeSymmetry.Symmorphic.exists_karoubiK_addEquiv`).
-/
theorem crystalline_phases_proved (d : ℕ) (σ : LatticeSymmetry d) :
    (∀ P : GappedSystem σ, ∃ T : GradedTwistedBundle σ.twist (.trivial _),
      P.IsBlochTransform T) ∧
    (∃! Φ : FreedMoorePhases σ ≃+ FreedMooreK σ.twist,
      ∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
        P.IsBlochTransform T → Φ (FreedMoorePhases.mk P) = FreedMooreK.mk T) ∧
    ((∀ g, σ.hamiltonian g = 1) →
      ∃! κ : FreedMooreK σ.twist ≃+ KaroubiK σ.twist,
        ∀ T : GradedTwistedBundle σ.twist (.trivial _),
          κ (FreedMooreK.mk T) = KaroubiK.ofGraded T) ∧
    ∀ s : σ.Symmorphic,
      (∀ T : GradedTwistedBundle σ.twist (.trivial _),
        ∃ T' : GradedTwistedBundle s.twist (.trivial _), s.IsRestriction T T') ∧
      (∃! ρ : FreedMooreK σ.twist ≃+ FreedMooreK s.twist,
        ∀ (T : GradedTwistedBundle σ.twist (.trivial _))
          (T' : GradedTwistedBundle s.twist (.trivial _)),
          s.IsRestriction T T' → ρ (FreedMooreK.mk T) = FreedMooreK.mk T') ∧
      ∃ ρ : KaroubiK σ.twist ≃+ KaroubiK s.twist,
        ∀ (T : GradedTwistedBundle σ.twist (.trivial _))
          (T' : GradedTwistedBundle s.twist (.trivial _)),
          s.IsRestriction T T' → ρ (KaroubiK.ofGraded T) = KaroubiK.ofGraded T' := by
  have := Fintype.ofFinite (σ.twist.sym ⧸ σ.twist.kernel)
  exact ⟨fun P => ⟨P.bandGraded, P.isBlochTransform_bandGraded⟩,
    FreedMoorePhases.existsUnique_addEquiv_blochTransform,
    fun hc => FreedMooreK.existsUnique_karoubiK_addEquiv (MonoidHom.ext hc),
    fun s => ⟨fun T => ⟨_, s.isRestriction_toPoint T⟩, s.existsUnique_freedMooreK_addEquiv,
      s.exists_karoubiK_addEquiv⟩⟩

end AltlandZirnbauer

end
