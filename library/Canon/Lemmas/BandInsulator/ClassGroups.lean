import Canon.Lemmas.BandInsulator.ProductPhases
import Canon.Lemmas.BandInsulator.TorusPhases

/-!
# Karoubi's group of a product with a class by degree

For a product of the translations with a class, Karoubi's group of the twisting of the Brillouin
torus is the K-group of the torus in the degree of the class. It splits into binomially many
groups of a point, the top one being the group of phases of the class on momentum space.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.karoubiK_classGroups_real`: the real classes.
* `AltlandZirnbauer.LatticeSymmetry.karoubiK_classGroups_complex`: the complex classes.
-/

noncomputable section

open KTheory FreeFermion

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel}

/-- **Karoubi's group of a product with a real class.** -/
theorem karoubiK_classGroups_real (h : σ.IsProductWithClass L) {s : ZMod 8}
    (hs : L.degree = Sum.inl s) :
    Nonempty (KaroubiK σ.twist ≃+ higherKR s.val σ.realTorus ∅ (Set.mapsTo_empty _ _)) ∧
    Nonempty (KaroubiK σ.twist ≃+ ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
      higherKR (s - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _))) ∧
    Nonempty (higherKR (s - (d : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+
      MomentumPhases L d) := by
  obtain ⟨e⟩ := nonempty_karoubiK_real h hs
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := σ.nonempty_realTorus_equiv s
  obtain ⟨f⟩ := momentumPhases_real hs d
  obtain ⟨g⟩ := nonempty_higherKR_point (s - (d : ZMod 8)).val
  exact ⟨⟨e.trans a⟩, ⟨e.trans b⟩,
    ⟨g.trans ((congrPoint (congrArg realClass (ZMod.natCast_zmod_val _))).trans f.symm)⟩⟩

/-- **Karoubi's group of a product with a complex class.** -/
theorem karoubiK_classGroups_complex (h : σ.IsProductWithClass L) {s : ZMod 2}
    (hs : L.degree = Sum.inr s) :
    Nonempty (KaroubiK σ.twist ≃+ higherK s.val (BrillouinTorus σ.translations) ∅) ∧
    Nonempty (KaroubiK σ.twist ≃+ ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
      higherK (s - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅)) ∧
    Nonempty (higherK (s - (d : ZMod 2)).val PUnit.{1} ∅ ≃+ MomentumPhases L d) := by
  obtain ⟨e⟩ := nonempty_karoubiK_complex h hs
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := σ.nonempty_complexTorus_equiv s
  obtain ⟨f⟩ := momentumPhases_complex hs d
  obtain ⟨g⟩ := nonempty_higherK_point (s - (d : ZMod 2)).val
  exact ⟨⟨e.trans a⟩, ⟨e.trans b⟩,
    ⟨g.trans ((congrPoint (congrArg complexClass (ZMod.natCast_zmod_val _))).trans f.symm)⟩⟩

end AltlandZirnbauer.LatticeSymmetry

end
