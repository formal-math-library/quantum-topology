import Canon.CharacterVariety.Character
import Canon.CharacterVariety.InvariantRing
import Canon.AlgebraicSet.Zariski
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Ideal points of character varieties lift
-/

open AlgebraicSet CharacterVariety Topology

namespace Export

/-- For a finitely generated group, composition with the character map is an injection of the
regular functions on characters into those on representations.  Over every irreducible closed
set `Z` of characters, with a valuation ring `v` of its function field that misses some regular
function, lies an irreducible closed set `W` of representations with a valuation ring `w` of its
function field that restricts to `v`; then `w` misses some regular function on representations.

Catalogue: qt-thm-w-export-exists-islift
Convention: the varieties are the sets of representations and of characters with their regular functions, both reduced; the function field is the residue field at the vanishing ideal, whose primeness is part of the claim. -/
theorem exists_valuationSubring_lift (G : Type*) [Group G] [Group.FG G] :
    ∃ c : characterCoordinateRing G →ₐ[ℂ] coordinateRing G, Function.Injective c ∧
      (∀ f ρ, (c f).1 ρ = f.1 (characterMapB ρ)) ∧
      ∀ Z : Set (characterSet G), IsClosed[zariskiTopology (characterCoordinateRing G)] Z →
        @IsIrreducible _ (zariskiTopology (characterCoordinateRing G)) Z →
        ∃ _ : (vanishingIdeal (characterCoordinateRing G) Z).IsPrime,
          ∀ v : ValuationSubring (vanishingIdeal (characterCoordinateRing G) Z).ResidueField,
          (∃ f : characterCoordinateRing G,
            algebraMap _ (vanishingIdeal (characterCoordinateRing G) Z).ResidueField f ∉ v) →
          ∃ (W : Set (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ))
            (_ : IsClosed[zariskiTopology (coordinateRing G)] W)
            (_ : @IsIrreducible _ (zariskiTopology (coordinateRing G)) W)
            (_ : (vanishingIdeal (coordinateRing G) W).IsPrime)
            (h : vanishingIdeal (characterCoordinateRing G) Z =
              (vanishingIdeal (coordinateRing G) W).comap c.toRingHom)
            (w : ValuationSubring (vanishingIdeal (coordinateRing G) W).ResidueField),
            w.comap (Ideal.ResidueField.map _ _ c.toRingHom h) = v ∧
              ∃ f : coordinateRing G,
                algebraMap _ (vanishingIdeal (coordinateRing G) W).ResidueField f ∉ w := sorry

end Export
