/-
Potentials of chains of triangles which are cycles off the boundary.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Connected
import Canon.Bridge.Proofs.TorusTheorem.Homology.RimTriangles

/-!
# Potentials off the boundary

A chain of lifted triangles, possibly infinite, that is a cycle at the edges off the boundary is
round each vertex the boundary of tetrahedra at the triangles off the boundary. The differences
of these local potentials are a cocycle on the lifted edges, so they glue to one potential. What
it leaves at a boundary triangle is the value of the rim there: it changes only across boundary
edges at which the chain has a boundary.

## Main definitions

* `TorusTheorem.IsLiftedPiece.rimValue`: the value at a boundary triangle.

## Main results

* `TorusTheorem.IsLiftedPiece.exists_interiorPotential`: the potential.
* `TorusTheorem.IsLiftedPiece.rimValue_eq_of_mem`: one value round a vertex without boundary.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces outside)

variable {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

/-- A triangle has a rim exactly when it is on one tetrahedron. -/
theorem rim_ne_zero_iff (t : LiftedCell p K ρ 2) :
    (h.incidence w₀).rim t ≠ 0 ↔ (cellCofaces h.covered 2 t).card = 1 := by
  rcases h.rim_cases w₀ t with ⟨q, hq, -, hne, -⟩ | ⟨q, q', hne, hq, h0⟩
  · simp [hq, hne]
  · simp [hq, h0, Finset.card_pair hne]

/-- The boundary at an edge of a chain of triangles, written out. -/
theorem dhat_one_apply (z : LiftedCell p K ρ 2 → ℚ) (e : LiftedCell p K ρ 1) :
    (h.incidence w₀).dhat 1 z e =
      ∑ t ∈ cellCofaces h.covered 1 e, z t * cellFace p K ρ coord 1 t e :=
  rfl

/-- The boundary at a triangle of a potential, written out. -/
theorem dhat_two_apply (n : LiftedCell p K ρ 3 → ℚ) (t : LiftedCell p K ρ 2) :
    (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t =
      ∑ q ∈ cellCofaces h.covered 2 t,
        cellWeight h.orientation coord q * n q * cellFace p K ρ coord 2 q t :=
  rfl

/-- A chain that is a cycle at the edges off the boundary is the jump of a potential at the
triangles off the boundary. -/
theorem exists_interiorPotential [T2Space M] (z : LiftedCell p K ρ 2 → ℚ)
    (hz : ∀ e : LiftedCell p K ρ 1, (∀ t : LiftedCell p K ρ 2,
      (h.incidence w₀).rim t ≠ 0 → ¬ e.1 ⊆ t.1) → (h.incidence w₀).dhat 1 z e = 0) :
    ∃ n : LiftedCell p K ρ 3 → ℚ, ∀ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t = 0 →
      (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t = z t := by
  have := h.universal.simplyConnectedSpace
  set w := cellWeight (p := p) (K := K) (ρ := ρ) h.orientation coord with hw
  set f := cellFace p K ρ coord 2 with hf
  choose m' hm' using fun v => exists_vertexChain h.covered h.image_space v
    {t | (h.incidence w₀).rim t ≠ 0}
    (fun t ht t' ht' hv hv' => by
      simpa only [Set.mem_ofPred_eq, h.rim_ne_zero_iff w₀] using reflTransGen_rimTriangle h.covered
        ((h.rim_ne_zero_iff w₀ t).1 ht) ((h.rim_ne_zero_iff w₀ t').1 ht') hv hv')
    fun e _ he => hz e he
  let m : T → LiftedCell p K ρ 3 → ℚ := fun v q => w q * m' v q
  have hm : ∀ {v : T} {t : LiftedCell p K ρ 2}, v ∈ t.1 → (h.incidence w₀).rim t = 0 →
      ∑ q ∈ cellCofaces h.covered 2 t, w q * m v q * f q t = z t := fun {v t} hv h0 => by
    rw [← hm' v t hv (by simpa using h0)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [m, hw, ← mul_assoc, cellWeight_mul_self, one_mul, hf]
  have hnz : ∀ {t : LiftedCell p K ρ 2} {q : LiftedCell p K ρ 3},
      q ∈ cellCofaces h.covered 2 t → w q * f q t ≠ 0 := fun hq =>
    mul_ne_zero (cellWeight_ne_zero _ _)
      (cellFace_ne_zero_iff.2 ((mem_cellCofaces h.covered).1 hq))
  have hpair : ∀ (u v : T) (t : LiftedCell p K ρ 2) (q q' : LiftedCell p K ρ 3), u ∈ t.1 →
      v ∈ t.1 → t.1 ⊆ q.1 → t.1 ⊆ q'.1 → m u q - m v q = m u q' - m v q' := by
    intro u v t q q' hu hv hq hq'
    rw [← mem_cellCofaces h.covered] at hq hq'
    rcases h.rim_cases w₀ t with ⟨a, ha, -⟩ | ⟨a, b, hab, ha, h0⟩
    · rw [ha, Finset.mem_singleton] at hq hq'
      rw [hq, hq']
    · suffices e : m u a - m v a = m u b - m v b by
        rw [ha, Finset.mem_insert, Finset.mem_singleton] at hq hq'
        rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp [e]
      have hd : ∑ q ∈ cellCofaces h.covered 2 t, w q * (m u q - m v q) * f q t = 0 := by
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hm hu h0, hm hv h0, sub_self]
      rw [ha, Finset.sum_pair hab] at hd
      change ∑ q ∈ cellCofaces h.covered 2 t, w q * f q t = 0 at h0
      rw [ha, Finset.sum_pair hab] at h0
      exact sub_eq_zero.1 ((mul_eq_zero.1
        (show (w a * f a t) * (m u a - m v a - (m u b - m v b)) = 0 by
          linear_combination hd - (m u b - m v b) * h0)).resolve_left
            (hnz (ha ▸ Finset.mem_insert_self a _)))
  -- the differences are a cocycle
  let φ : T → T → ℚ := fun u v =>
    if hq : ∃ q : LiftedCell p K ρ 3, u ∈ q.1 ∧ v ∈ q.1 then
      m u hq.choose - m v hq.choose else 0
  have hφ : ∀ {u v : T} {q : LiftedCell p K ρ 3}, u ∈ q.1 → v ∈ q.1 →
      φ u v = m u q - m v q := by
    intro u v q hu hv
    have hex : ∃ q : LiftedCell p K ρ 3, u ∈ q.1 ∧ v ∈ q.1 := ⟨q, hu, hv⟩
    simp only [φ, dif_pos hex]
    have hsub : ({u, v} : Finset T) ⊆ q.1 := by simp [Finset.insert_subset_iff, hu, hv]
    refine eq_of_forall_triangle (f := fun x => m u x - m v x) h.covered
      (IsCoveredPolyhedron.down_closed q.2.1 hsub (Finset.insert_nonempty _ _))
      (fun t a b ht => hpair u v t a b (ht (by simp)) (ht (by simp))) ?_ hsub
    simp [Finset.insert_subset_iff, hex.choose_spec.1, hex.choose_spec.2]
  obtain ⟨ψ, hψ⟩ := exists_vertexPotential h.covered h.image_space φ
    fun a ha u hu v hv x hx => by
      obtain ⟨q, hq, haq⟩ := h.covered.exists_mem_tetrahedra ha
      rw [hφ (q := ⟨q, hq⟩) (haq hu) (haq hv), hφ (q := ⟨q, hq⟩) (haq hv) (haq hx),
        hφ (q := ⟨q, hq⟩) (haq hu) (haq hx)]
      abel
  have hne : ∀ q : LiftedCell p K ρ 3, q.1.Nonempty := fun q =>
    Finset.card_pos.1 (by rw [q.2.2]; omega)
  choose vq hvq using hne
  let n : LiftedCell p K ρ 3 → ℚ := fun q => m (vq q) q + ψ (vq q)
  have hn : ∀ {v : T} {q : LiftedCell p K ρ 3}, v ∈ q.1 → n q = m v q + ψ v := by
    intro v q hv
    have := hψ q.1 q.2.1 _ (hvq q) _ hv
    rw [hφ (hvq q) hv] at this
    simp only [n]
    linarith
  refine ⟨n, fun t h0 => ?_⟩
  obtain ⟨v, hv⟩ : t.1.Nonempty := Finset.card_pos.1 (by rw [t.2.2]; omega)
  rw [h.dhat_two_apply w₀]
  calc _ = ∑ q ∈ cellCofaces h.covered 2 t, (w q * m v q * f q t + w q * f q t * ψ v) :=
        Finset.sum_congr rfl fun q hq => by
          rw [hn ((mem_cellCofaces h.covered).1 hq hv)]
          ring
    _ = z t := by
      rw [Finset.sum_add_distrib, hm hv h0, ← Finset.sum_mul,
        show ∑ q ∈ cellCofaces h.covered 2 t, w q * f q t = 0 from h0, zero_mul, add_zero]

/-- What a potential leaves at a boundary triangle: the value at the rim with which its jump is
the chain there. -/
def rimValue (n : LiftedCell p K ρ 3 → ℚ) (z : LiftedCell p K ρ 2 → ℚ)
    (t : LiftedCell p K ρ 2) : ℚ :=
  ((h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t - z t) /
    (h.incidence w₀).rim t

variable {n : LiftedCell p K ρ 3 → ℚ} {z : LiftedCell p K ρ 2 → ℚ}
  (hn : ∀ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t = 0 →
    (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t = z t)

include hn

/-- At an edge the boundary of the chain is that of the rim values. -/
theorem sum_rimValue (e : LiftedCell p K ρ 1) :
    ∑ t ∈ cellCofaces h.covered 1 e,
      (h.incidence w₀).rim t * h.rimValue w₀ n z t * cellFace p K ρ coord 1 t e =
        -(h.incidence w₀).dhat 1 z e := by
  have h₁ : ∑ t ∈ cellCofaces h.covered 1 e,
      (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t *
        cellFace p K ρ coord 1 t e = 0 :=
    congrFun (Incidence.dhat_dhat (C := h.incidence w₀) 1
      fun q => (h.incidence w₀).weight q * n q) e
  rw [eq_neg_iff_add_eq_zero, h.dhat_one_apply w₀, ← Finset.sum_add_distrib, ← h₁]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h0 : (h.incidence w₀).rim t = 0
  · rw [h0, hn t h0]
    ring
  · rw [rimValue, mul_div_cancel₀ _ h0]
    ring

/-- Two boundary triangles at an edge without boundary have one value. -/
theorem rimValue_eq {e : LiftedCell p K ρ 1} {t t' : LiftedCell p K ρ 2}
    (ht : (h.incidence w₀).rim t ≠ 0) (ht' : (h.incidence w₀).rim t' ≠ 0) (het : e.1 ⊆ t.1)
    (het' : e.1 ⊆ t'.1) (he : (h.incidence w₀).dhat 1 z e = 0) :
    h.rimValue w₀ n z t = h.rimValue w₀ n z t' := by
  rcases eq_or_ne t t' with rfl | hne
  · rfl
  have hS := Canon.TriangleSurface.isSurface_boundaryTriangles
    (Canon.isThreeManifoldComplex_topFaces h.covered.finite_K h.covered.manifold)
    (Canon.hasVertexLinks_topFaces h.covered.finite_K h.covered.manifold)
  have hbd : ∀ {s : LiftedCell p K ρ 2}, (cellCofaces h.covered 2 s).card = 1 →
      s.1.image (coord ∘ p) ∈
        Canon.TriangleSurface.boundaryTriangles (Canon.topFaces h.covered.finite_K 3) := fun hs =>
    (card_cellCofaces_eq_one_iff h.covered _).1 hs
  set r : LiftedCell p K ρ 2 → ℚ := fun s => (h.incidence w₀).rim s with hr
  have hr1 : ∀ s, r s ≠ 0 ↔ (cellCofaces h.covered 2 s).card = 1 := h.rim_ne_zero_iff w₀
  have ht1 := (hr1 t).1 ht
  have ht1' := (hr1 t').1 ht'
  -- the boundary triangles at the edge
  let B : Finset (LiftedCell p K ρ 2) :=
    (cellCofaces h.covered 1 e).filter fun s => (cellCofaces h.covered 2 s).card = 1
  have hB : B = {t, t'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [B, Finset.insert_subset_iff, mem_cellCofaces, ht1, ht1', het, het']
    · rw [Finset.card_pair hne]
      refine le_trans ?_ (hS.1.degree_le (e.1.image (coord ∘ p)) ?_)
      · refine Finset.card_le_card_of_injOn (fun s => s.1.image (coord ∘ p)) (fun s hs => ?_)
          fun s hs s' hs' e' => ?_
        · obtain ⟨hse, hs⟩ := Finset.mem_filter.1 hs
          exact Finset.mem_filter.2
            ⟨hbd hs, Finset.image_subset_image ((mem_cellCofaces h.covered).1 hse)⟩
        · have hse := (mem_cellCofaces h.covered).1 (Finset.mem_filter.1 hs).1
          have hse' := (mem_cellCofaces h.covered).1 (Finset.mem_filter.1 hs').1
          exact Subtype.ext ((h.covered.exists_unique_above e.2.1 (h.covered.image_coord_mem s'.2.1)
            (Finset.image_subset_image hse')).unique ⟨s.2.1, hse, e'⟩ ⟨s'.2.1, hse', rfl⟩)
      · exact Canon.TriangleSurface.mem_edges.2
          ⟨by rw [Finset.card_image_of_injOn (h.covered.injOn_coord e.2.1), e.2.2],
            _, hbd ht1, Finset.image_subset_image het⟩
  have hsum : ∀ F : LiftedCell p K ρ 2 → ℚ, ∑ s ∈ cellCofaces h.covered 1 e,
      r s * F s * cellFace p K ρ coord 1 s e =
        r t * F t * cellFace p K ρ coord 1 t e + r t' * F t' * cellFace p K ρ coord 1 t' e := by
    intro F
    rw [← Finset.sum_pair (f := fun s => r s * F s * cellFace p K ρ coord 1 s e) hne, ← hB]
    refine (Finset.sum_filter_of_ne fun s _ hs => ?_).symm
    exact (hr1 s).1 (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
  have h1 := (hsum (h.rimValue w₀ n z)).symm.trans
    ((h.sum_rimValue w₀ hn e).trans (by rw [he, neg_zero]))
  have h2 : r t * cellFace p K ρ coord 1 t e + r t' * cellFace p K ρ coord 1 t' e = 0 := by
    have h0 : ∑ s ∈ cellCofaces h.covered 1 e, r s * cellFace p K ρ coord 1 s e = 0 :=
      congrFun (Incidence.dhat_dhat (C := h.incidence w₀) 1 (h.incidence w₀).weight) e
    simpa only [mul_one] using (hsum fun _ => 1).symm.trans (by simpa only [mul_one] using h0)
  exact sub_eq_zero.1 ((mul_eq_zero.1
    (show (r t * cellFace p K ρ coord 1 t e) *
      (h.rimValue w₀ n z t - h.rimValue w₀ n z t') = 0 by
        linear_combination h1 - h.rimValue w₀ n z t' * h2)).resolve_left
    (mul_ne_zero ht (cellFace_ne_zero_iff.2 het)))

/-- The boundary triangles round a vertex at whose edges the chain has no boundary have one
value. -/
theorem rimValue_eq_of_mem {v : T}
    (hv : ∀ e : LiftedCell p K ρ 1, v ∈ e.1 → (h.incidence w₀).dhat 1 z e = 0)
    {t t' : LiftedCell p K ρ 2} (ht : (h.incidence w₀).rim t ≠ 0)
    (ht' : (h.incidence w₀).rim t' ≠ 0) (hvt : v ∈ t.1) (hvt' : v ∈ t'.1) :
    h.rimValue w₀ n z t = h.rimValue w₀ n z t' := by
  induction reflTransGen_rimTriangle h.covered ((h.rim_ne_zero_iff w₀ t).1 ht)
    ((h.rim_ne_zero_iff w₀ t').1 ht') hvt hvt' with
  | refl => rfl
  | @tail s s' _ hr ih =>
    obtain ⟨hs, hs', hvs, hvs', u, huv, hu, hu'⟩ := hr
    rw [ih ((h.rim_ne_zero_iff w₀ _).2 hs) hvs]
    let e : LiftedCell p K ρ 1 := ⟨{v, u}, IsCoveredPolyhedron.down_closed s.2.1
      (show ({v, u} : Finset T) ⊆ s.1 by simp [Finset.insert_subset_iff, hvs, hu])
      (Finset.insert_nonempty _ _), Finset.card_pair huv.symm⟩
    exact h.rimValue_eq w₀ hn (e := e) ((h.rim_ne_zero_iff w₀ _).2 hs)
      ((h.rim_ne_zero_iff w₀ _).2 hs') (by simp [e, Finset.insert_subset_iff, hvs, hu])
      (by simp [e, Finset.insert_subset_iff, hvs', hu']) (hv e (by simp [e]))

end IsLiftedPiece

end TorusTheorem
