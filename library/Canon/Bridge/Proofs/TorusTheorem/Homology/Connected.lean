/-
Connectedness and finiteness of the incidence system of a lifted piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Incidence
import Canon.Lemmas.TorusTheorem.Homology.Levels

/-!
# Finiteness and connectedness of a lifted piece

The lifted cells of a lifted piece have finitely many orbits, the planes are constant round each
boundary edge, and a potential without jump is constant: tetrahedra round a vertex are joined
through triangles, and the vertices through edges.

## Main results

* `TorusTheorem.eq_of_forall_triangle`: functions that agree across the triangles round a face.
* `TorusTheorem.IsLiftedPiece.eq_of_forall_adjacent`: functions that agree across all triangles.
* `TorusTheorem.IsLiftedPiece.finite_orbits`, `plane_cycle`, `connected`: three fields of
  `TorusTheorem.Incidence.IsGood`.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces tetrahedra)

/-- A function on lifted tetrahedra that agrees across the triangles round a face has one value
on the tetrahedra round it. -/
theorem eq_of_forall_triangle {M T E α : Type*} [TopologicalSpace M] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace (EuclideanHalfSpace 3) M] {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M}
    {coord : M → E} (h : IsCoveredPolyhedron p K K ρ coord) {f : LiftedCell p K ρ 3 → α}
    {a : Finset T} (ha : a ∈ liftedFaces p K ρ)
    (hf : ∀ (t : LiftedCell p K ρ 2) (q q' : LiftedCell p K ρ 3), a ⊆ t.1 → t.1 ⊆ q.1 →
      t.1 ⊆ q'.1 → f q = f q')
    {q q' : LiftedCell p K ρ 3} (haq : a ⊆ q.1) (haq' : a ⊆ q'.1) : f q = f q' := by
  refine (h.mem_of_superset_face (A := {x | ∀ r : LiftedCell p K ρ 3, r.1 = x → f r = f q}) ?_ ha
    ⟨q.2.1, q.2.2⟩ ⟨q'.2.1, q'.2.2⟩ haq haq' (fun r hr => by rw [Subtype.ext hr]) q' rfl).symm
  intro x hx x' _ hax hax' hc hxA r hr
  let t : LiftedCell p K ρ 2 := ⟨x ∩ x', IsCoveredPolyhedron.down_closed hx.1
    Finset.inter_subset_left (Finset.card_pos.1 (by omega)), hc⟩
  exact ((hf t ⟨x, hx⟩ r (Finset.subset_inter hax hax') Finset.inter_subset_left
    (hr ▸ Finset.inter_subset_right)).symm.trans (hxA ⟨x, hx⟩ rfl))

variable {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

/-- The jump at a triangle, written out. -/
theorem jump_apply (n : LiftedCell p K ρ 3 → ℚ)
    (P : Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M) → ℚ) (t : LiftedCell p K ρ 2) :
    (h.incidence w₀).jump n P t = ∑ q ∈ cellCofaces h.covered 2 t,
      cellWeight h.orientation coord q * n q * cellFace p K ρ coord 2 q t -
        (h.incidence w₀).rim t * P (h.planeOf w₀ t.1) :=
  rfl

/-- The lifted cells have finitely many orbits. -/
theorem finite_orbits (k : ℕ) :
    ∃ F : Finset ((h.incidence w₀).Cell k), ∀ x, ∃ g : FundamentalGroup M (p w₀),
      ∃ r ∈ F, g • r = x := by
  have := locallyPathConnectedSpace_cover h
  have := h.universal.simplyConnectedSpace
  obtain ⟨R, hR, hRm, hrep⟩ := exists_finite_reps h.covered
  have hfin : {x : LiftedCell p K ρ k | x.1 ∈ R}.Finite :=
    hR.preimage Subtype.val_injective.injOn
  refine ⟨hfin.toFinset, fun (x : LiftedCell p K ρ k) => ?_⟩
  obtain ⟨b, hb, δ, hbx⟩ := hrep x.1 x.2.1
  have hc : b.card = k + 1 := by
    rw [← x.2.2, hbx, Finset.card_image_of_injective _ (MulAction.injective δ)]
  refine ⟨deckLoopEquiv h.universal w₀ δ, (⟨b, hRm hb, hc⟩ : LiftedCell p K ρ k),
    hfin.mem_toFinset.2 hb, Subtype.ext ?_⟩
  show b.image (((deckLoopEquiv h.universal w₀).symm (deckLoopEquiv h.universal w₀ δ)) • ·) = x.1
  rw [MulEquiv.symm_apply_apply, hbx]

/-- The planes are constant round each edge of the rim. -/
theorem plane_cycle (P : Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M) → ℚ) :
    (h.incidence w₀).dhat 1
      (fun t => (h.incidence w₀).rim t * P ((h.incidence w₀).plane t)) = 0 := by
  funext e
  change ∑ t ∈ cellCofaces h.covered 1 e, (h.incidence w₀).rim t * P (h.planeOf w₀ t.1) *
    cellFace p K ρ coord 1 t e = 0
  obtain ⟨v, hv⟩ : e.1.Nonempty := Finset.card_pos.1 (by rw [e.2.2]; omega)
  have hterm : ∀ t ∈ cellCofaces h.covered 1 e,
      (h.incidence w₀).rim t * P (h.planeOf w₀ t.1) * cellFace p K ρ coord 1 t e =
        P (h.planeOf w₀ e.1) * ((h.incidence w₀).rim t * cellFace p K ρ coord 1 t e) := by
    intro t ht
    rcases h.rim_cases w₀ t with ⟨q, -, -, -, hb⟩ | ⟨q, q', -, -, h0⟩
    · have hvt := (mem_cellCofaces h.covered).1 ht hv
      rw [h.planeOf_eq w₀ t.2.1 hvt (hb v hvt), h.planeOf_eq w₀ e.2.1 hv (hb v hvt)]
      ring
    · simp [h0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  exact congrFun (Incidence.dhat_dhat (C := h.incidence w₀) 1 (h.incidence w₀).weight) e

include h in
/-- A function on the lifted tetrahedra with one value at the two sides of every triangle is
constant. -/
theorem eq_of_forall_adjacent {α : Type*} {f : LiftedCell p K ρ 3 → α}
    (hf : ∀ (t : LiftedCell p K ρ 2) (q q' : LiftedCell p K ρ 3), t.1 ⊆ q.1 → t.1 ⊆ q'.1 →
      f q = f q')
    (q q' : LiftedCell p K ρ 3) : f q = f q' := by
  have := h.universal.simplyConnectedSpace
  let F : T → α := fun v =>
    if hv : ∃ x : LiftedCell p K ρ 3, v ∈ x.1 then f hv.choose else f q
  have hF : ∀ {v} {x : LiftedCell p K ρ 3}, v ∈ x.1 → F v = f x := by
    intro v x hv
    have hex : ∃ x : LiftedCell p K ρ 3, v ∈ x.1 := ⟨x, hv⟩
    simp only [F, dif_pos hex]
    exact eq_of_forall_triangle h.covered (IsCoveredPolyhedron.down_closed x.2.1
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
      (fun t a b _ => hf t a b) (Finset.singleton_subset_iff.2 hex.choose_spec)
      (Finset.singleton_subset_iff.2 hv)
  have hedge : ∀ a ∈ liftedFaces p K ρ, ∀ u ∈ a, ∀ v ∈ a, F u = F v := by
    intro a ha u hu v hv
    obtain ⟨x, hx, hax⟩ := h.covered.exists_mem_tetrahedra ha
    rw [hF (x := ⟨x, hx⟩) (hax hu), hF (x := ⟨x, hx⟩) (hax hv)]
  obtain ⟨u, hu⟩ : q.1.Nonempty := Finset.card_pos.1 (by rw [q.2.2]; omega)
  obtain ⟨v, hv⟩ : q'.1.Nonempty := Finset.card_pos.1 (by rw [q'.2.2]; omega)
  rw [← hF hu, ← hF hv]
  exact eq_of_forall_edge h.covered h.image_space F hedge q.2.1 q'.2.1 hu hv

/-- A potential without jump is constant. -/
theorem connected (n : LiftedCell p K ρ 3 → ℚ)
    (P : Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M) → ℚ)
    (hj : (h.incidence w₀).jump n P = 0) : ∃ k, (∀ q, n q = k) ∧ ∀ w, P w = k := by
  have := h.universal.simplyConnectedSpace
  have hjt : ∀ t, (h.incidence w₀).jump n P t = 0 := fun t => congrFun hj t
  have hpair : ∀ (t : LiftedCell p K ρ 2) (q q' : LiftedCell p K ρ 3), t.1 ⊆ q.1 → t.1 ⊆ q'.1 →
      n q = n q' := by
    intro t q q' hq hq'
    rw [← mem_cellCofaces h.covered] at hq hq'
    rcases h.rim_cases w₀ t with ⟨a, ha, -⟩ | ⟨a, b, hab, ha, h0⟩
    · rw [ha, Finset.mem_singleton] at hq hq'
      rw [hq, hq']
    · suffices e : n a = n b by
        rw [ha, Finset.mem_insert, Finset.mem_singleton] at hq hq'
        rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp [e]
      have hr := h0
      change ∑ x ∈ cellCofaces h.covered 2 t,
        cellWeight h.orientation coord x * cellFace p K ρ coord 2 x t = 0 at hr
      have hj' := hjt t
      rw [jump_apply, h0, zero_mul, sub_zero, ha, Finset.sum_pair hab] at hj'
      rw [ha, Finset.sum_pair hab] at hr
      have hne : cellWeight h.orientation coord a * cellFace p K ρ coord 2 a t ≠ 0 :=
        mul_ne_zero (cellWeight_ne_zero _ a) (cellFace_ne_zero_iff.2
          ((mem_cellCofaces h.covered).1 (ha ▸ Finset.mem_insert_self a _)))
      exact sub_eq_zero.1 ((mul_eq_zero.1 (show _ * (n a - n b) = 0 by
        linear_combination hj' - n b * hr)).resolve_left hne)
  obtain ⟨w⟩ := nonempty_piece h w₀
  obtain ⟨t, ⟨q₀, -⟩, -⟩ := exists_vertex_pieceAt h w₀ w
  have hall : ∀ q, n q = n q₀ := fun q => h.eq_of_forall_adjacent hpair q q₀
  refine ⟨n q₀, hall, fun w' => ?_⟩
  obtain ⟨t', ⟨q, hq⟩, v', hv', hb, rfl⟩ := exists_vertex_pieceAt h w₀ w'
  rw [← h.planeOf_eq w₀ t'.2.1 hv' hb]
  rcases h.rim_cases w₀ t' with ⟨a, ha, hr, hne, -⟩ | ⟨a, b, hab, ha, -⟩
  · have hj' := hjt t'
    rw [jump_apply, ha, Finset.sum_singleton, hr] at hj'
    rw [hr] at hne
    rw [← hall a]
    exact (sub_eq_zero.1 ((mul_eq_zero.1 (show
      (cellWeight h.orientation coord a * cellFace p K ρ coord 2 a t') *
        (n a - P (h.planeOf w₀ t'.1)) = 0 by linear_combination hj')).resolve_left hne)).symm
  · refine absurd ?_ hab
    rw [(hq a).1 ((mem_cellCofaces h.covered).1 (ha ▸ Finset.mem_insert_self a _)),
      (hq b).1 ((mem_cellCofaces h.covered).1
        (ha ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))]

end IsLiftedPiece

end TorusTheorem
