import Canon.Jacobi.DiagramIsomorphism
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Orientation

/-!
# Isomorphisms of vertex-oriented graphs and determinant lines

Kapranov, *Rozansky-Witten invariants via Atiyah classes*, orients a trivalent graph by a direction
of the line `det ℝ^(Flag v)` for every vertex `v`, where `Flag v` is the set of the three half-edges
at `v`, and remarks that this is the same as a cyclic order of `Flag v`.
`isIsomorphicTo_iff_exists_equiv` proves that the relation `Jacobi.Diagram.IsIsomorphicTo` is
isomorphism of graphs that are oriented in this way: a bijection of the half-edges that respects
vertices, edges, legs and the directions of these lines.
-/

namespace Checks.VertexOrientations

open Equiv Jacobi Module

/-- The direction of the line `det ℝ^3` given by the order `0, 1, 2` of three half-edges. -/
noncomputable def direction : Orientation ℝ (Fin 3 → ℝ) (Fin 3) :=
  (Pi.basisFun ℝ (Fin 3)).orientation

/-- The linear map that permutes the coordinates by `σ` keeps the direction of the determinant line
exactly if `σ` is even. -/
theorem map_direction_eq_iff (σ : Perm (Fin 3)) :
    Orientation.map (Fin 3) (LinearEquiv.funCongrLeft ℝ ℝ σ.symm) direction = direction ↔
      Perm.sign σ = 1 := by
  have hb : ⇑((Pi.basisFun ℝ (Fin 3)).map (LinearEquiv.funCongrLeft ℝ ℝ σ.symm)) =
      Pi.basisFun ℝ (Fin 3) ∘ ⇑σ := by
    ext i j
    simp [LinearEquiv.funCongrLeft, Pi.single_apply, Equiv.symm_apply_eq]
  rw [direction, ← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos, hb,
    AlternatingMap.map_perm, Basis.det_self]
  obtain h | h := Int.units_eq_one_or (Perm.sign σ) <;> simp [h]

/-- A permutation of three half-edges is a rotation exactly if it keeps the direction of the
determinant line. -/
theorem exists_rotation_iff (σ : Perm (Fin 3)) :
    (∃ r : Fin 3, ∀ i, σ i = i + r) ↔
      Orientation.map (Fin 3) (LinearEquiv.funCongrLeft ℝ ℝ σ.symm) direction = direction := by
  rw [map_direction_eq_iff]
  revert σ
  decide

/-- Two vertex-oriented graphs with the same legs are isomorphic exactly if there is a bijection `e`
of their half-edges that takes the half-edges at each vertex `v` to those at a vertex `f v`, fixes
the legs, takes edges to edges, and takes the direction of `det ℝ^(Flag v)` to that of
`det ℝ^(Flag (f v))` for every vertex `v`. -/
theorem isIsomorphicTo_iff_exists_equiv {V W L : Type*} (D : Diagram V L) (D' : Diagram W L) :
    D.IsIsomorphicTo D' ↔
      ∃ (e : HalfEdge V L ≃ HalfEdge W L) (f : V → W) (σ : V → Perm (Fin 3)),
        (∀ v i, e (Sum.inl (v, i)) = Sum.inl (f v, σ v i)) ∧ (∀ l, e (Sum.inr l) = Sum.inr l) ∧
          (∀ x, D'.pair (e x) = e (D.pair x)) ∧
          ∀ v, Orientation.map (Fin 3) (LinearEquiv.funCongrLeft ℝ ℝ (σ v).symm) direction =
            direction := by
  constructor
  · rintro ⟨f, r, h⟩
    refine ⟨Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) (Equiv.refl L), f,
      fun v => Equiv.addRight (r v), fun _ _ => rfl, fun _ => rfl, fun x => ?_,
      fun v => (exists_rotation_iff _).1 ⟨r v, fun _ => rfl⟩⟩
    have he : ∀ y, Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) (Equiv.refl L) y
        = Sum.map (fun p : V × Fin 3 => (f p.1, p.2 + r p.1)) id y := by
      rintro (_ | _) <;> rfl
    rw [he, he, h]
  · rintro ⟨e, f, σ, he, hl, h, hσ⟩
    choose r hr using fun v => (exists_rotation_iff (σ v)).2 (hσ v)
    have hf : Function.Bijective f := by
      refine ⟨fun v v' hv => ?_, fun w => ?_⟩
      · have : e (Sum.inl (v, 0)) = e (Sum.inl (v', (σ v').symm (σ v 0))) := by
          rw [he, he, hv, Equiv.apply_symm_apply]
        exact congrArg Prod.fst (Sum.inl_injective (e.injective this))
      · obtain ⟨⟨v, i⟩ | l, hx⟩ := e.surjective (Sum.inl (w, 0))
        · exact ⟨v, congrArg Prod.fst (Sum.inl_injective ((he v i).symm.trans hx))⟩
        · exact absurd ((hl l).symm.trans hx) Sum.inr_ne_inl
    have key : ∀ y, Sum.map
        (fun p : V × Fin 3 => (Equiv.ofBijective f hf p.1, p.2 + r p.1)) id y = e y := by
      rintro (⟨v, i⟩ | l)
      · exact ((he v i).trans (congrArg (fun j => Sum.inl (f v, j)) (hr v i))).symm
      · exact (hl l).symm
    exact ⟨Equiv.ofBijective f hf, r, fun x => by rw [key, key, h]⟩

end Checks.VertexOrientations
