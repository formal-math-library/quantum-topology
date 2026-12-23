/-
Potentials of the pull-back of a path transport to a simply connected space.
-/
import Canon.Lemmas.Covering.TransportPotential

/-!
# Potentials along maps of simply connected spaces

For a continuous map `f` of a simply connected space the transport of the image of a path from
`a` to `b` is `(u a)⁻¹ * u b` for a function `u`; a deck transformation of `f` multiplies `u` on
the left by a constant.

* `PathTransport.exists_potential_map`: the function `u`.
* `PathTransport.exists_forall_eq_const_mul`: the constant of a deck transformation.
-/

namespace PathTransport

universe u v w

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {Y : Type w} [TopologicalSpace Y]

/-- Along a continuous map of a simply connected space a path transport has a potential. -/
theorem exists_potential_map [SimplyConnectedSpace Y] (f : C(Y, X)) :
    ∃ u : Y → G, ∀ ⦃a b : Y⦄ (p : Path a b),
      τ.toFun (p.map f.continuous) = (u a)⁻¹ * u b := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  refine ⟨fun y => τ.toFun ((PathConnectedSpace.somePath y₀ y).map f.continuous), fun a b p => ?_⟩
  rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans, ← Path.map_trans]
  exact τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map f)

/-- A map commuting with `f` multiplies a potential along `f` by a constant on the left. -/
theorem exists_forall_eq_const_mul [PathConnectedSpace Y] {f : C(Y, X)} {u : Y → G}
    (hu : ∀ ⦃a b : Y⦄ (p : Path a b), τ.toFun (p.map f.continuous) = (u a)⁻¹ * u b)
    (T : C(Y, Y)) (hT : ∀ y, f (T y) = f y) : ∃ K : G, ∀ y, u (T y) = K * u y := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  refine ⟨u (T y₀) * (u y₀)⁻¹, fun y => ?_⟩
  have h : (u (T y₀))⁻¹ * u (T y) = (u y₀)⁻¹ * u y := by
    rw [← hu ((PathConnectedSpace.somePath y₀ y).map T.continuous),
      ← hu (PathConnectedSpace.somePath y₀ y)]
    exact τ.toFun_congr _ _ fun t => hT _
  rw [mul_assoc, ← h, mul_inv_cancel_left]

end PathTransport
