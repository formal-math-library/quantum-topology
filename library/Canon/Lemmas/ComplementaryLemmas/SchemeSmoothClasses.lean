import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Canon.Lemmas.CharacterVariety.GLOneRepresentations

/-!
# The classes of scheme smooth representations

A point of the character variety is a class of representations on which all invariant functions
agree.  It lies in the scheme smooth locus exactly when one representation of the class is scheme
smooth.
-/

open Matrix.GeneralLinearGroup

namespace ComplementaryLemmas

universe u

variable {n k Γ : Type u} [Fintype n] [DecidableEq n] [Field k] [Group Γ] {G : Subgroup (GL n k)}

/-- **The class of a representation is in the scheme smooth locus exactly when it contains a scheme
smooth representation.** -/
theorem ofRep_mem_schemeSmoothCharacterLocus_iff (σ : Γ →* G) :
    characterVariety.ofRep σ ∈ schemeSmoothCharacterLocus Γ G ↔
      ∃ ρ : Γ →* G, IsSchemeSmoothRep ρ ∧ ∀ f ∈ characterRing Γ G, f ρ = f σ := by
  simp only [← characterVariety.mk_eq_mk_iff]
  exact Iff.rfl

end ComplementaryLemmas
