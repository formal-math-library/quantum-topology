/-
Equivalence of collared bordisms is an equivalence relation.
-/
import Canon.Bordism.Unoriented.Basic

/-!
# Equivalence of bordisms is an equivalence relation

`Unoriented.BordismB.Equiv W W'` asks for a diffeomorphism which agrees with the collars near the
boundary.  The identity, inverses and composites of such diffeomorphisms are
again of this kind, so the relation is reflexive, symmetric and transitive.
-/

namespace Unoriented

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- Every bordism is equivalent to itself, by the identity. -/
theorem Equiv.refl (W : BordismB M N) : W.Equiv W :=
  ⟨Diffeomorph.refl _ _ _, ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Equivalence of bordisms is symmetric: use the inverse diffeomorphism. -/
theorem Equiv.symm {W W' : BordismB M N} (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  refine ⟨ψ.symm, ⟨ε, hε, fun p hp => ?_⟩, ⟨δ, hδ, fun p hp => ?_⟩⟩
  · rw [← hin p hp, Diffeomorph.symm_apply_apply]
  · rw [← hout p hp, Diffeomorph.symm_apply_apply]

/-- Equivalence of bordisms is transitive: compose the diffeomorphisms. -/
theorem Equiv.trans {W W' W'' : BordismB M N} (h : W.Equiv W') (h' : W'.Equiv W'') :
    W.Equiv W'' := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  obtain ⟨ψ', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩⟩ := h'
  refine ⟨ψ.trans ψ', ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩⟩
  · show ψ' (ψ (W.inCollar p)) = _
    rw [hin p (lt_of_lt_of_le hp (min_le_left _ _)),
      hin' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (W.outCollar p)) = _
    rw [hout p (lt_of_lt_of_le hp (min_le_left _ _)),
      hout' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- Equivalence of bordisms from `M` to `N` is an equivalence relation. -/
theorem equiv_equivalence (M N : ClosedManifold m) :
    Equivalence (BordismB.Equiv : BordismB M N → BordismB M N → Prop) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end BordismB

end Unoriented
