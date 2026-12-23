import Canon.RepresentationTheory.Lie.AbstractCartan
import Canon.AlgebraicGeometry.FlagVariety.Bruhat


open Module

namespace LieAlgebra

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]

def IsRelativePosition (b b' : borelSubalgebras K L) (w : abstractWeylGroup K L) : Prop :=
  ∃ c : LieSubalgebra K L, c.IsCartanSubalgebra ∧ c ≤ b.1 ∧ c ≤ b'.1 ∧
    ∀ (l : Dual K (abstractCartan K L)) (α : Dual K c),
      IsSpecialization b' c l α ↔ IsSpecialization b c (w.1 l) α

def bruhatLocus (w : abstractWeylGroup K L) : Set (borelSubalgebras K L × borelSubalgebras K L) :=
  {p | IsRelativePosition p.1 p.2 w}

end LieAlgebra

namespace FlagVariety

variable {G : Type*} [Group G]

def enhancedBaseEmbedding (N : Subgroup G) (x : G ⧸ N) : (G ⧸ N) × (G ⧸ N) :=
  (((1 : G) : G ⧸ N), x)

def enhancedBruhatOrbit {B N : Subgroup G} (h : N ≤ B) (w : G) : Set ((G ⧸ N) × (G ⧸ N)) :=
  Prod.map (Subgroup.quotientMapOfLE h) (Subgroup.quotientMapOfLE h) ⁻¹'
    {p : FlagVariety B × FlagVariety B | relativePosition p.1 p.2 = DoubleCoset.mk B B w}

def enhancedBruhatCell {B N : Subgroup G} (h : N ≤ B) (w : G) : Set (G ⧸ N) :=
  Subgroup.quotientMapOfLE h ⁻¹' MulAction.orbit B ((w : G) : FlagVariety B)

end FlagVariety
