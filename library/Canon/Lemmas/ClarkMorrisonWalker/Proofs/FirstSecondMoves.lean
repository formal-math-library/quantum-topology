/-
The chain maps of a first and of a second move exist, are unique and are homotopy equivalences.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkChain
import Canon.Bridge.Proofs.Export.LinkHom.BigonMoveRing
import Canon.Lemmas.Export.LinkHom.MovieMapUnique

/-!
# The chain maps of a first and of a second move

Wherever a move that adds a curl or a bigon is made in a link diagram, exactly one chain map has
the entries that the move prescribes, and it is a homotopy equivalence of degree zero.  The ring is
any commutative ring with a unit whose square is minus one.

## Main results

* `ClarkMorrisonWalker.exists_homotopyEquiv_isKinkMap_iff`: the move that adds a curl.
* `ClarkMorrisonWalker.exists_homotopyEquiv_isBigonMap_iff`: the move that adds a bigon.
-/

open BarNatan CategoryTheory
open BarNatan.OrientedTangleDiagram (strand kink parallel bigon)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- **The chain map that adds a curl**: in every diagram there is exactly one, and it is a homotopy
equivalence which has degree zero together with its inverse. -/
theorem exists_homotopyEquiv_isKinkMap_iff (hω : (ω : R) ^ 2 = -1) (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    {m m' : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m) (ν hJ)
    (J' : D.PieceRegion (withActive (kink b a) T) → Fin m') (ν' hJ') :
    ∃ e : HomotopyEquiv (recordComplex R ω (D.composite (withActive (strand a) T) J ν hJ))
        (recordComplex R ω (D.composite (withActive (kink b a) T) J' ν' hJ')),
      (∀ φ, IsKinkMap b a φ ↔ φ = e.hom) ∧
        IsHomogeneous e.hom (recordShifts R ω _) (recordShifts R ω _) 0 ∧
        IsHomogeneous e.inv (recordShifts R ω _) (recordShifts R ω _) 0 := by
  obtain ⟨g, hg⟩ := Export.exists_ringHom_gaussianI ω hω
  obtain ⟨e, he, hd, hd'⟩ := Export.exists_degreeZero_homotopyEquiv_of_hasMoveStepReading
    (hasMoveStepReading_r1Inv D T J ν hJ J' ν' hJ' (b := b))
  have he' : IsKinkMap b a (Export.baseChangeHomotopyEquiv hg e).hom :=
    Export.isKinkMap_baseChange hg he.2
  exact ⟨Export.baseChangeHomotopyEquiv hg e,
    fun φ => ⟨fun h => Export.eq_of_isKinkMap h he', fun h => h ▸ he'⟩,
    Export.isHomogeneous_baseChangeChainMap hg hd, Export.isHomogeneous_baseChangeChainMap hg hd'⟩

/-- **The chain map that adds a bigon**: in every diagram there is exactly one, and it is a homotopy
equivalence which has degree zero together with its inverse. -/
theorem exists_homotopyEquiv_isBigonMap_iff (hω : (ω : R) ^ 2 = -1) (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    {m m' : ℕ} (J : D.PieceRegion (withActive (parallel a c) T) → Fin m) (ν hJ)
    (J' : D.PieceRegion (withActive (bigon a c) T) → Fin m') (ν' hJ') :
    ∃ e : HomotopyEquiv (recordComplex R ω (D.composite (withActive (parallel a c) T) J ν hJ))
        (recordComplex R ω (D.composite (withActive (bigon a c) T) J' ν' hJ')),
      (∀ φ, IsBigonMap a c φ ↔ φ = e.hom) ∧
        IsHomogeneous e.hom (recordShifts R ω _) (recordShifts R ω _) 0 ∧
        IsHomogeneous e.inv (recordShifts R ω _) (recordShifts R ω _) 0 := by
  obtain ⟨φ, hφ, hd, ⟨ψ, -, hd', ⟨H⟩, ⟨H'⟩⟩, hu⟩ :=
    Export.exists_degreeZero_bigonMoveMaps_ring D T J ν hJ J' ν' hJ' hω
  exact ⟨⟨φ, ψ, H, H'⟩, fun χ => ⟨fun h => hu χ ⟨hω, h⟩, fun h => h ▸ hφ.2⟩, hd, hd'⟩

end ClarkMorrisonWalker
