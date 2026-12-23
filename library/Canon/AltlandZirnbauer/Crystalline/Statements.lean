import Canon.AltlandZirnbauer.Crystalline
import Canon.AltlandZirnbauer.Crystalline.FreedMoore
import Canon.AltlandZirnbauer.MomentumPhases
import Canon.FurtherNotions.TwistedFredholm

/-!
# Phases of band insulators and of crystalline systems
-/

noncomputable section

namespace AltlandZirnbauer

open KTheory

/-- Freed and Moore's classification of band insulators: the group of phases is the twisted
equivariant K-group of the Brillouin torus, both in Karoubi's form, by the Bloch transform, and in
that of families of Fredholm operators, where the Bloch transform of a phase is the difference of
the two gradations of its family.  For a lattice times one of the ten classes it is the K-group of
the torus in the degree of the class, which splits into binomially many copies of the groups of a
point, the top one being the periodic-table entry.

Catalogue: qt-thm-w-freedmoore-band-insulator-phases-as-twisted-equi
First proved or stated (we believe): Freed, Moore (2013), Twisted equivariant matter [classification, single Hamiltonian]; Kitaev (2009), Periodic table for topological insulators and superconductors [splitting over the torus]; Gomi (2017), Freed-Moore K-theory [comparison of Karoubi's form with Fredholm families]. -/
theorem band_insulator_classification (d : ℕ) (σ : LatticeSymmetry d) :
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
      Nonempty (higherK (s - (d : ZMod 2)).val PUnit.{1} ∅ ≃+ MomentumPhases L d) := sorry

/-- Crystalline free-fermion phases are classified by the twisted equivariant K-group of graded
bundles on the Brillouin torus.  This is Freed and Moore's K-group; with Karoubi's in its place the
claim, as we read and formalise it, fails in Lean for some crystals, by `FurtherProofs.not_crystallinePhases_as_printed`: for a chain
with a chiral symmetry every reduced phase is zero and Karoubi's group is `ℤ`
(`FurtherProofs.exists_crystal_subsingleton_freedMooreK`).  The group of every lattice symmetry
acts on Euclidean space by isometries, discretely and cocompactly with finite kernel, and its
translations by a lattice: `AltlandZirnbauer.LatticeSymmetry.exists_isometries`.

The Bloch transform of a system is a bundle of finite rank on the torus, graded by the sign of the
Hamiltonian, and sending a system to its transform is an isomorphism of the group of reduced
topological phases with the K-group, whatever the signs of the symmetries are.  Systems and bundles
are zero in these groups if the bundle has an odd automorphism compatible with the symmetry.  If no
symmetry reverses the sign of the Hamiltonian, the K-group is Karoubi's.  For a symmorphic group
with the extension pulled back from the point group, restriction along the section identifies the
K-groups of both kinds with those of the torus acted on by the point group.

Catalogue: qt-thm-w-crystalline-free-fermion-phases-as-twisted-equiv
Convention: the K-group is Freed and Moore's, by graded bundles of finite rank. The isomorphism with K-theory in Karoubi's form is claimed if no symmetry reverses the sign of the Hamiltonian, else, as we formalise it, it fails in general and Karoubi's group can be larger: for a chain with a chiral symmetry it is `ℤ`, while every reduced phase is zero. A crystallographic symmetry group is given without its isometries of Euclidean space, which always exist and are no datum: every group with a normal subgroup `ℤ^d` of finite index has a homomorphism to them as required, the subgroup acting by a lattice of translations, and the claim does not depend on it.
First proved or stated (we believe): Freed, Moore (2013), Twisted equivariant matter [reduced phases, split extensions]; Gomi (2017), Freed-Moore K-theory [comparison with Karoubi's group]. -/
theorem crystalline_phases (d : ℕ) (σ : LatticeSymmetry d) :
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
          s.IsRestriction T T' → ρ (KaroubiK.ofGraded T) = KaroubiK.ofGraded T' := sorry

end AltlandZirnbauer

end
