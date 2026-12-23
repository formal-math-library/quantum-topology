/-
Equivalence of collared bordisms between bordisms is an equivalence relation.
-/
import Canon.Bordism.Unoriented.TwoBordism

/-!
# Equivalence of bordisms between bordisms is an equivalence relation

`Unoriented.BordismB.TwoBordism.Equiv W W'` asks for a diffeomorphism which agrees with the four
collars near the boundary.  The identity, inverses and composites of such diffeomorphisms are
again of this kind, so the relation is reflexive, symmetric and transitive.
-/

namespace Unoriented

open scoped Manifold ContDiff

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

/-- Every bordism between bordisms is equivalent to itself, by the identity. -/
theorem Equiv.refl (W : TwoBordism S T) : W.Equiv W :=
  ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Equivalence of bordisms between bordisms is symmetric: use the inverse diffeomorphism. -/
theorem Equiv.symm {W W' : TwoBordism S T} (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  refine ⟨ψ.symm, ε, hε, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hs p hp, Diffeomorph.symm_apply_apply]
  · rw [← ht p hp, Diffeomorph.symm_apply_apply]
  · rw [← hi p hp, Diffeomorph.symm_apply_apply]
  · rw [← ho p hp, Diffeomorph.symm_apply_apply]

/-- Equivalence of bordisms between bordisms is transitive: compose the diffeomorphisms. -/
theorem Equiv.trans {W W' W'' : TwoBordism S T} (h : W.Equiv W') (h' : W'.Equiv W'') :
    W.Equiv W'' := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  obtain ⟨ψ', ε', hε', hs', ht', hi', ho'⟩ := h'
  refine ⟨ψ.trans ψ', min ε ε', lt_min hε hε', fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · exact (congrArg ψ' (hs p (lt_of_lt_of_le hp (min_le_left _ _)))).trans
      (hs' p (lt_of_lt_of_le hp (min_le_right _ _)))
  · exact (congrArg ψ' (ht p (lt_of_lt_of_le hp (min_le_left _ _)))).trans
      (ht' p (lt_of_lt_of_le hp (min_le_right _ _)))
  · exact (congrArg ψ' (hi p (lt_of_lt_of_le hp (min_le_left _ _)))).trans
      (hi' p (lt_of_lt_of_le hp (min_le_right _ _)))
  · exact (congrArg ψ' (ho p (lt_of_lt_of_le hp (min_le_left _ _)))).trans
      (ho' p (lt_of_lt_of_le hp (min_le_right _ _)))

/-- Equivalence of bordisms from `S` to `T` is an equivalence relation. -/
theorem equiv_equivalence (S T : BordismB M N) :
    Equivalence (TwoBordism.Equiv (S := S) (T := T)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end TwoBordism

end BordismB

end Unoriented
