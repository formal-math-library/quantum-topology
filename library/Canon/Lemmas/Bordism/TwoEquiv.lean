/-
Equivalence of collared bordisms between bordisms is an equivalence relation.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Equivalence of bordisms between bordisms is an equivalence relation

`BordismB.TwoBordism.Equiv W W'` asks for an orientation-preserving diffeomorphism which agrees
with the four collars near the boundary.  The identity, inverses and composites of such
diffeomorphisms are again of this kind, so the relation is reflexive, symmetric and transitive.
-/

open scoped Manifold ContDiff

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- Every bordism between bordisms is equivalent to itself, by the identity. -/
theorem Equiv.refl (W : TwoBordism S T) : W.Equiv W :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Equivalence of bordisms between bordisms is symmetric: use the inverse diffeomorphism. -/
theorem Equiv.symm {W W' : TwoBordism S T} (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨ψ.symm, ?_, ε, hε, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact Manifold.Orientation.Preserves.of_inverse hψ ψ.apply_symm_apply
      (ψ.contMDiff.mdifferentiable h1) (ψ.symm.contMDiff.mdifferentiable h1)
  · rw [← hs p hp, Diffeomorph.symm_apply_apply]
  · rw [← ht p hp, Diffeomorph.symm_apply_apply]
  · rw [← hi p hp, Diffeomorph.symm_apply_apply]
  · rw [← ho p hp, Diffeomorph.symm_apply_apply]

/-- Equivalence of bordisms between bordisms is transitive: compose the diffeomorphisms. -/
theorem Equiv.trans {W W' W'' : TwoBordism S T} (h : W.Equiv W') (h' : W'.Equiv W'') :
    W.Equiv W'' := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  obtain ⟨ψ', hψ', ε', hε', hs', ht', hi', ho'⟩ := h'
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨ψ.trans ψ', ?_, min ε ε', lt_min hε hε', fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact Manifold.Orientation.Preserves.comp (f := ψ') (g := ψ) hψ' hψ
      (ψ'.contMDiff.mdifferentiable h1) (ψ.contMDiff.mdifferentiable h1)
  · show ψ' (ψ (W.sourceCollar p)) = _
    rw [hs p (lt_of_lt_of_le hp (min_le_left _ _)),
      hs' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (W.targetCollar p)) = _
    rw [ht p (lt_of_lt_of_le hp (min_le_left _ _)),
      ht' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (W.inCollar p)) = _
    rw [hi p (lt_of_lt_of_le hp (min_le_left _ _)),
      hi' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (W.outCollar p)) = _
    rw [ho p (lt_of_lt_of_le hp (min_le_left _ _)),
      ho' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- Equivalence of bordisms from `S` to `T` is an equivalence relation. -/
theorem equiv_equivalence (S T : BordismB M N) :
    Equivalence (TwoBordism.Equiv (S := S) (T := T)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end TwoBordism

end BordismB
