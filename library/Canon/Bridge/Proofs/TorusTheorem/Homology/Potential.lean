/-
Potentials of the cycles of triangles of a lifted piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.InteriorPotential

/-!
# Potentials of cycles of a lifted piece

A cycle of lifted triangles, possibly infinite, is the jump of a potential at the triangles off
the boundary. The value that this leaves at the boundary triangles is one on each plane, and the
two together give a potential of the cycle on tetrahedra and planes.

## Main results

* `TorusTheorem.IsLiftedPiece.exists_potential`: the field of `TorusTheorem.Incidence.IsGood`.
-/

open Set Topology Geometry Filter
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces outside)

variable {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

/-- A function of the vertices with one value on each boundary triangle has one value on the
vertices of a path component over the outside. -/
theorem eq_of_joinedIn_outside (h : IsCoveredPolyhedron p K K ρ coord)
    (hfull : ρ '' K.space = univ) {α : Type*} {ψ : T → α}
    (hψ : ∀ t : LiftedCell p K ρ 2, (∃ q : LiftedCell p K ρ 3,
      ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q) → ∀ u ∈ t.1, ∀ v ∈ t.1, ψ u = ψ v)
    {a b : Finset T} (ha : a ∈ liftedFaces p K ρ) (hb : b ∈ liftedFaces p K ρ) {u v : T}
    (hu : u ∈ a) (hv : v ∈ b) (hj : JoinedIn (p ⁻¹' outside K ρ) u v) : ψ u = ψ v := by
  have hne := carrier_nonempty h hfull
  choose m hm using hne
  obtain ⟨γ, hγ⟩ := hj
  have hl : IsLocallyConstant fun s => ψ (m (γ s)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
      filter_upwards [(γ.continuous.tendsto s).eventually
        (eventually_carrier_subset h hfull (γ s))] with s' hs'
      obtain ⟨t, hts, hq⟩ := exists_boundaryCell h hfull (hγ s')
      exact hψ t hq _ (hts (hm _)) _ (hts (hs' (hm _)))
  have hmu : m u = u := by simpa [carrier_vertex h ha hu] using hm u
  have hmv : m v = v := by simpa [carrier_vertex h hb hv] using hm v
  simpa [hmu, hmv] using hl.apply_eq_of_preconnectedSpace 0 1

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

/-- Every cycle of lifted triangles has a potential. -/
theorem exists_potential [T2Space M] (z : LiftedCell p K ρ 2 → ℚ)
    (hz : (h.incidence w₀).dhat 1 z = 0) :
    ∃ n P, (h.incidence w₀).jump n P = z := by
  obtain ⟨n, hn⟩ := h.exists_interiorPotential w₀ z fun e _ => congrFun hz e
  set M' := h.rimValue w₀ n z
  have hM : ∀ {v : T} {t t' : LiftedCell p K ρ 2}, (h.incidence w₀).rim t ≠ 0 →
      (h.incidence w₀).rim t' ≠ 0 → v ∈ t.1 → v ∈ t'.1 → M' t = M' t' := fun {v} =>
    h.rimValue_eq_of_mem w₀ hn (v := v) fun e _ => congrFun hz e
  have hrim : ∀ {t : LiftedCell p K ρ 2}, (∃ q : LiftedCell p K ρ 3,
      ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q) → (h.incidence w₀).rim t ≠ 0 := by
    rintro t ⟨q, hq⟩
    exact (h.rim_ne_zero_iff w₀ t).2 (Finset.card_eq_one.2
      ⟨q, by ext x; rw [mem_cellCofaces, hq, Finset.mem_singleton]⟩)
  let ψ : T → ℚ := fun v =>
    if hv : ∃ t, (h.incidence w₀).rim t ≠ 0 ∧ v ∈ t.1 then M' hv.choose else 0
  have hψ : ∀ {v : T} {t : LiftedCell p K ρ 2}, (h.incidence w₀).rim t ≠ 0 → v ∈ t.1 →
      ψ v = M' t := fun {v t} ht hv => by
    have hex : ∃ t, (h.incidence w₀).rim t ≠ 0 ∧ v ∈ t.1 := ⟨t, ht, hv⟩
    simp only [ψ, dif_pos hex]
    exact hM hex.choose_spec.1 ht hex.choose_spec.2 hv
  choose tP htP vP hvP hbP heP using exists_vertex_pieceAt h w₀
  refine ⟨n, fun x => ψ (vP x), funext fun (t : LiftedCell p K ρ 2) => ?_⟩
  show (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t -
    (h.incidence w₀).rim t * ψ (vP (h.planeOf w₀ t.1)) = z t
  by_cases h0 : (h.incidence w₀).rim t = 0
  · rw [hn t h0, h0, zero_mul, sub_zero]
  obtain ⟨v, hv⟩ : t.1.Nonempty := Finset.card_pos.1 (by rw [t.2.2]; omega)
  obtain ⟨-, -, -, -, hb⟩ | ⟨-, -, -, -, e⟩ := h.rim_cases w₀ t
  swap
  · exact absurd e h0
  have hp := (heP (h.planeOf w₀ t.1)).trans (h.planeOf_eq w₀ t.2.1 hv (hb v hv))
  rw [eq_of_joinedIn_outside h.covered h.image_space
      (fun s hs u hu u' hu' => (hψ (hrim hs) hu).trans (hψ (hrim hs) hu').symm) (tP _).2.1 t.2.1
      (hvP _) hv (h.outside_eq.symm ▸ (h.universal.pieceAt_eq_iff w₀ _ _).1 hp),
    hψ h0 hv]
  simp only [M', IsLiftedPiece.rimValue, mul_div_cancel₀ _ h0, sub_sub_cancel]

end IsLiftedPiece

end TorusTheorem
