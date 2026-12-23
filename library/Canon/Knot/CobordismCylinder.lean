/-
The product cobordism of a link.
-/
import Canon.Knot.Cobordism
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Cobordism.Charts

/-!
# The product cobordism

The cylinder over a link `L` of `ℝ³` is a link cobordism from `L` to `L`.  It is the identity of
the category of link cobordisms.

## Main definitions

* `Knot.LinkCobordism.cylinder L`: the product cobordism `L × [0, 1]`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The velocity of the link `L` at a point `x` of its image: the derivative of the component
through `x` at a parameter of `x`.  It is zero if `x` does not lie on `L`. -/
noncomputable def Link.velocityAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : Link 𝓘(ℝ, F) F n) (x : F) : F :=
  open Classical in
  if h : ∃ i s, L i s = x then deriv (L h.choose) h.choose_spec.choose else 0

/-- The velocity of a link at the point of parameter `s` of its `i`-th component is the
derivative of that component at `s`, whichever parameter of the point is chosen. -/
theorem Link.velocityAt_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (s : ℝ) : L.velocityAt (L i s) = deriv (L i) s := by
  have h : ∃ j s', L j s' = L i s := ⟨i, s, rfl⟩
  rw [Link.velocityAt, dif_pos h]
  exact L.deriv_eq_of_apply_eq h.choose_spec.choose_spec

namespace LinkCobordism

variable {n : ℕ}

/-- The product cobordism of a link `L` of `ℝ³`: the cylinder `L × [0, 1]`, a link cobordism from
`L` to `L`, oriented so that the pair (velocity of `L`, upward vector) is positive.  As for every
link cobordism here, the carrier is the whole cylinder `L × ℝ`, and the orientation is given by
the pair (inner product with the velocity of `L`, height form). -/
noncomputable def cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    LinkCobordism L L where
  carrier := {p | p.1 ∈ L.carrier}
  coframe p := collarCoframe (L.velocityAt p.1)
  exists_chart' := by
    intro p hp
    obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp
    refine ⟨Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.univ, fun q => (L i q.1, q.2),
      isPositiveChart_cylinderMap L _ i isOpen_univ s₀ le_rfl fun τ _ s => ?_,
      (s₀, p.2), ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩, ?_⟩
    · rw [L.velocityAt_apply]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    · exact Prod.ext hs₀ rfl
  isCompact' := by
    have h : {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        L.carrier ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      rfl
    rw [h]
    exact L.isCompact_carrier.prod isCompact_Icc
  bottom' := ⟨1, one_pos, fun _ _ => ⟨fun _ => Iff.rfl, fun i s => by rw [L.velocityAt_apply]⟩⟩
  top' := ⟨1, one_pos, fun _ _ => ⟨fun _ => Iff.rfl, fun i s => by rw [L.velocityAt_apply]⟩⟩

end LinkCobordism

end Knot
