/-
Equivalence of collared bordisms is an equivalence relation.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Equivalence of bordisms is an equivalence relation

`BordismB.Equiv W W'` asks for an orientation-preserving diffeomorphism which agrees with the
collars near the boundary.  The identity, inverses and composites of such diffeomorphisms are
again of this kind, so the relation is reflexive, symmetric and transitive.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Every bordism is equivalent to itself, by the identity. -/
theorem Equiv.refl (W : BordismB M N) : W.Equiv W :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Equivalence of bordisms is symmetric: use the inverse diffeomorphism. -/
theorem Equiv.symm {W W' : BordismB M N} (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨ψ.symm, ?_, ⟨ε, hε, fun p hp => ?_⟩, ⟨δ, hδ, fun p hp => ?_⟩⟩
  · exact Manifold.Orientation.Preserves.of_inverse hψ ψ.apply_symm_apply
      (ψ.contMDiff.mdifferentiable h1) (ψ.symm.contMDiff.mdifferentiable h1)
  · rw [← hin p hp, Diffeomorph.symm_apply_apply]
  · rw [← hout p hp, Diffeomorph.symm_apply_apply]

/-- Equivalence of bordisms is transitive: compose the diffeomorphisms. -/
theorem Equiv.trans {W W' W'' : BordismB M N} (h : W.Equiv W') (h' : W'.Equiv W'') :
    W.Equiv W'' := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  obtain ⟨ψ', hψ', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩⟩ := h'
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨ψ.trans ψ', ?_, ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩⟩
  · exact Manifold.Orientation.Preserves.comp (f := ψ') (g := ψ) hψ' hψ
      (ψ'.contMDiff.mdifferentiable h1) (ψ.contMDiff.mdifferentiable h1)
  · show ψ' (ψ (W.inCollar p)) = _
    rw [hin p (lt_of_lt_of_le hp (min_le_left _ _)),
      hin' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (W.outCollar p)) = _
    rw [hout p (lt_of_lt_of_le hp (min_le_left _ _)),
      hout' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- Equivalence of bordisms from `M` to `N` is an equivalence relation. -/
theorem equiv_equivalence (M N : ClosedOrientedManifold m) :
    Equivalence (BordismB.Equiv (M := M) (N := N)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end BordismB
