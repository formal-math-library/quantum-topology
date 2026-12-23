/-
The closures of the components of a polyhedron less a polyhedron.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.ExteriorPolyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.BandCollapse
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Cut polyhedra

The components of a polyhedron of space less another one are unions of cells of boundedly many
affine functions, so there are boundedly many of them and their closures are polyhedra of bounded
size.  The closure of a connected set off the middle of a band in space has no interior point on
the middle, as it lies on one side.

## Main results

* `LowDimensionalTopology.Tower.exists_closures_components_diff`: **the closed pieces**.
* `LowDimensionalTopology.Tower.disjoint_interior_closure_middle`: no interior point on the middle.
-/

open Set Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The closed pieces of a cut polyhedron** are boundedly many polyhedra of bounded size. -/
theorem exists_closures_components_diff {u v : ℕ} {P T : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolyhedronWith u P) (hT : IsPolyhedronWith v T) :
    ∃ (L : ℕ) (Q : Fin L → Set (EuclideanSpace ℝ (Fin 3))),
      L ≤ (128 * (u + v) + 2) ^ 12 ∧ (∀ i, IsPolyhedronWith ((128 * (u + v) + 2) ^ 12) (Q i)) ∧
      ∀ x ∈ P \ T, ∃ i, Q i = closure (connectedComponentIn (P \ T) x) := by
  classical
  obtain ⟨a, ha, A, rfl⟩ := hP
  obtain ⟨b, hb, B, rfl⟩ := hT
  -- the functions of all hulls
  choose ψ hψ using fun i => exists_hull_coords (d := 4) (S := Finset.univ.image (Fin.append A B i))
    (Finset.card_image_le.trans (Finset.card_fin 4).le)
  simp only [Finset.coe_image, Finset.coe_univ, image_univ] at hψ
  let K := Fin (a + b) × Fin (2 ^ 4 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1))
  let e := Fintype.equivFin K
  let φ : Fin (Fintype.card K) → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
    fun j => ψ (e.symm j).1 (e.symm j).2
  have hhull : ∀ i, IsSignClosed φ (convexHull ℝ (range (Fin.append A B i))) := fun i =>
    IsSignClosed.of_comp (e := fun k => e (i, k)) (by convert hψ i using 1; funext k; simp [φ])
  have hA : IsSignClosed φ (⋃ i, convexHull ℝ (range (A i))) :=
    isSignClosed_iUnion fun i => by simpa using hhull (i.castAdd b)
  have hB : IsSignClosed φ (⋃ i, convexHull ℝ (range (B i))) :=
    isSignClosed_iUnion fun i => by simpa using hhull (i.natAdd a)
  have hbdd : Bornology.IsBounded (⋃ i, convexHull ℝ (range (A i))) :=
    (isCompact_iUnion fun i => (finite_range (A i)).isCompact_convexHull ℝ).isBounded
  set P := ⋃ i, convexHull ℝ (range (A i))
  set T := ⋃ i, convexHull ℝ (range (B i))
  -- the components are unions of cells
  have hcell : ∀ x, ∀ x' ∈ connectedComponentIn (P \ T) x, ∀ y, signsAt φ y = signsAt φ x' →
      y ∈ connectedComponentIn (P \ T) x := by
    intro x x' hx' y hy
    have hmem : ∀ z, signsAt φ z = signsAt φ x' → z ∈ P \ T := fun z hz =>
      ⟨hA x' (connectedComponentIn_subset _ _ hx').1 z (hz ▸ IsSignFace.refl _), fun hzT =>
        (connectedComponentIn_subset _ _ hx').2 (hB z hzT x' (hz ▸ IsSignFace.refl _))⟩
    rw [connectedComponentIn_eq hx']
    refine (convex_segment x' y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x' y) ?_ (right_mem_segment ℝ x' y)
    rw [segment_eq_image_lineMap]
    rintro _ ⟨r, hr, rfl⟩
    refine hmem _ ?_
    rcases hr.2.lt_or_eq with h | h
    · exact signsAt_lineMap (by rw [hy]; exact IsSignFace.refl _) hr.1 h
    · rw [h, AffineMap.lineMap_apply_one, hy]
  -- one point in each cell
  let S : Finset (Fin (Fintype.card K) → SignType) :=
    Finset.univ.filter fun σ => ∃ x, signsAt φ x = σ
  have hK : Fintype.card K ≤ 64 * (u + v) := by
    simp only [K, Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace_fin]
    omega
  have hq : (2 * Fintype.card K + 1) ^ 3 + 1 ≤ (128 * (u + v) + 2) ^ 3 :=
    Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) three_ne_zero)
  have hS : S.card ≤ (128 * (u + v) + 2) ^ 12 := by
    have h := card_signsAt_le _ φ S fun σ hσ => (Finset.mem_filter.1 hσ).2
    exact h.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (finrank_euclideanSpace_fin.trans_le (by norm_num))))
  choose p hp using fun σ : S => (Finset.mem_filter.1 σ.2).2
  refine ⟨S.card, fun i => closure (connectedComponentIn (P \ T) (p (S.equivFin.symm i))), hS,
    fun i => ?_, fun x hx => ⟨S.equivFin ⟨signsAt φ x, by simp [S]⟩, ?_⟩⟩
  · refine (isPolyhedronWith_of_isSignClosed (isSignClosed_closure (hcell _))
      (hbdd.closure.subset (closure_mono
        ((connectedComponentIn_subset _ _).trans sdiff_subset)))).mono ?_
    rw [Fintype.card_fin, show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    exact Nat.pow_le_pow_left hq 4
  · simp only [Equiv.symm_apply_apply]
    exact congrArg closure (connectedComponentIn_eq
      (hcell x x (mem_connectedComponentIn hx) _ (hp ⟨signsAt φ x, by simp [S]⟩))).symm

/-- **One side.**  The closure of a connected set off the middle of a band over a connected
surface in space has no interior point on the middle. -/
theorem disjoint_interior_closure_middle {Y S : Type*} [TopologicalSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [TopologicalSpace S] [CompactSpace S]
    [PreconnectedSpace S] {c : S × ℝ → Y} (hc : IsOpenEmbedding c) {K : Set Y}
    (hK : IsPreconnected K) (hKm : ∀ u, c (u, 0) ∉ K) :
    Disjoint (interior (closure K)) (range fun u => c (u, 0)) := by
  rw [disjoint_left]
  rintro _ hint ⟨u, rfl⟩
  -- both sides meet the set
  have hcu : Continuous fun r => c (u, r) := hc.continuous.comp (by fun_prop)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), c (u, r) ∈ interior (closure K) :=
    hcu.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  have hside : ∀ s : ℝ, s ≠ 0 → ∃ (a : S) (r : ℝ), 0 < r ∧ c (a, s * r) ∈ K := by
    intro s hs
    have hW : IsOpen {q : S × ℝ | 0 < s * q.2} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_snd)
    have h0 : Filter.Tendsto (fun r => s * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul s).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((h0.eventually hev).and self_mem_nhdsWithin).exists
    obtain ⟨_, ⟨q, hq, rfl⟩, hqK⟩ := mem_closure_iff.1 (interior_subset hr) _
      (hc.isOpenMap _ hW) ⟨(u, s * r), by
        show 0 < s * (s * r)
        rw [← mul_assoc]
        exact mul_pos (mul_self_pos.2 hs) hr0, rfl⟩
    refine ⟨q.1, q.2 / s, ?_, by rwa [mul_div_cancel₀ _ hs]⟩
    have : q.2 / s = s * q.2 / (s * s) := by field_simp
    rw [this]
    exact div_pos hq (mul_self_pos.2 hs)
  obtain ⟨a, p, hp, hpK⟩ := hside 1 one_ne_zero
  obtain ⟨b, q, hq, hqK⟩ := hside (-1) (by norm_num)
  -- the band rescaled on the two sides
  let g : ℝ → ℝ := fun t => max t 0 * p + min t 0 * q
  have hgc : Continuous g := by fun_prop
  have hgm : StrictMono g := fun t₁ t₂ h => by
    rcases le_or_gt 0 t₁ with h₁ | h₁
    · simp only [g, max_eq_left h₁, min_eq_right h₁, max_eq_left (h₁.trans h.le),
        min_eq_right (h₁.trans h.le)]
      nlinarith
    · rcases le_or_gt 0 t₂ with h₂ | h₂
      · simp only [g, max_eq_right h₁.le, min_eq_left h₁.le, max_eq_left h₂, min_eq_right h₂]
        nlinarith
      · simp only [g, max_eq_right h₁.le, min_eq_left h₁.le, max_eq_right h₂.le,
          min_eq_left h₂.le]
        nlinarith
  have hgs : Function.Surjective g := fun r => by
    rcases le_or_gt 0 r with h | h
    · exact ⟨r / p, by simp [g, max_eq_left (div_nonneg h hp.le), min_eq_right (div_nonneg h hp.le),
        div_mul_cancel₀ r hp.ne']⟩
    · exact ⟨r / q, by simp [g, max_eq_right (div_neg_of_neg_of_pos h hq).le,
        min_eq_left (div_neg_of_neg_of_pos h hq).le, div_mul_cancel₀ r hq.ne']⟩
  let gh : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective g hgm hgs).toHomeomorph
  have hg0 : g 0 = 0 := by simp [g]
  refine notMem_end_of_mem_end (c := c ∘ Prod.map id gh)
    (hc.comp (IsOpenEmbedding.id.prodMap gh.isOpenEmbedding)) hK
    (fun w => by show c (w, g 0) ∉ K; rw [hg0]; exact hKm w) (a := b) ?_ a ?_
  · show c (b, g (-1)) ∈ K
    rw [show g (-1) = -1 * q by simp [g]]
    exact hqK
  · show c (a, g 1) ∈ K
    rw [show g 1 = 1 * p by simp [g]]
    exact hpK

end LowDimensionalTopology.Tower

end
