/-
Polygons on different sides of a sphere, and their separation in simplices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Split.Clusters
import Canon.Lemmas.LowDimensionalTopology.Tower.Unsplit
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Separated polygons

Two polygons are apart when a bicollared sphere off all of them has the two on different sides.
A homeomorphism of space preserves this, and two polygons are apart when some homeomorphism puts
the one inside a round sphere and the other outside, off it.  If a homeomorphism with `N` pieces
puts some of the polygons inside a simplex and the others outside, one with boundedly many more
pieces puts the two families into two simplices without common interior points.

## Main results

* `LowDimensionalTopology.Tower.isApart_of_ball`, `LowDimensionalTopology.Tower.IsApart.image`.
* `LowDimensionalTopology.Tower.exists_separated_simplices`.

This file contains auxiliary lemmas only.
-/

open Set Bornology Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ} {m' : ℕ}

/-- A bicollared sphere off the polygons has the components `i` and `j` on different sides. -/
def IsApart (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i j : Fin k) : Prop :=
  ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
    Topology.IsOpenEmbedding c ∧
    (∀ l, ∀ x ∈ range (fun y => c (y, 0)), ∀ t, polyCurve v l t ≠ x) ∧
    polyCurve v j 0 ∉ connectedComponentIn (range fun y => c (y, 0))ᶜ (polyCurve v i 0)

/-- Unsplit polygons have no two components apart. -/
theorem isUnsplit_iff {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} :
    IsUnsplit v ↔ ∀ i j, ¬ IsApart v i j := by
  constructor
  · exact fun h i j ⟨c, hc, hoff, hij⟩ => hij (h c hc hoff i j)
  · exact fun h c hc hoff i j => not_not.1 fun hij => h i j ⟨c, hc, hoff, hij⟩

/-- The closed curve of a component is connected. -/
theorem isPreconnected_range_polyCurve (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (i : Fin k) : IsPreconnected (range (polyCurve v i)) :=
  isPreconnected_range (continuous_polyCurve v i)

/-- The curve of a component lies on the segments between its consecutive vertices. -/
theorem range_polyCurve_subset (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) :
    range (polyCurve v i) ⊆ ⋃ j : ZMod m, segment ℝ (v (i, j)) (v (i, j + 1)) := by
  rintro _ ⟨t, rfl⟩
  refine mem_iUnion.2 ⟨((⌊t⌋ : ℤ) : ZMod m), ?_⟩
  rw [polyCurve_eq_edgePoint, segment_eq_image_lineMap]
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  rw [edgePoint_eq_add, AffineMap.lineMap_apply_module']
  simp [cyclicNext, add_comm]

/-- The closed curve of a component is compact. -/
theorem isCompact_range_polyCurve [NeZero m] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (i : Fin k) : IsCompact (range (polyCurve v i)) :=
  (periodic_polyCurve v i).compact_of_continuous
    (Nat.cast_ne_zero.2 (NeZero.ne m)) (continuous_polyCurve v i)

/-- **Apartness is kept by homeomorphisms.** -/
theorem IsApart.image {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    (G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hG : ∀ l, range (polyCurve w l) = G '' range (polyCurve v l)) {i j : Fin k}
    (h : IsApart v i j) : IsApart w i j := by
  obtain ⟨c, hc, hoff, hij⟩ := h
  have hr : range (fun y => G (c (y, 0))) = G '' range fun y => c (y, 0) := range_comp G _
  refine ⟨G ∘ c, G.isOpenEmbedding.comp hc, fun l x hx t hlt => ?_, fun hw => hij ?_⟩
  · rw [show (fun y => (G ∘ c) (y, 0)) = fun y => G (c (y, 0)) from rfl, hr] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (hG l).le (mem_range_self t)
    exact hoff l z hz s (G.injective (hs.trans hlt))
  set A := (range fun y => c (y, 0))ᶜ
  have hA : ∀ l t, polyCurve v l t ∈ A := fun l t hx => hoff l _ hx t rfl
  have hrel : ∀ l, ∃ s, G.symm (polyCurve w l 0) = polyCurve v l s := fun l => by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (hG l).le (mem_range_self (0 : ℝ))
    exact ⟨s, by rw [← hs, G.symm_apply_apply]⟩
  have hcomp : ∀ l s, connectedComponentIn A (polyCurve v l s) =
      connectedComponentIn A (polyCurve v l 0) := fun l s => (connectedComponentIn_eq
    ((isPreconnected_range_polyCurve v l).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 (hA l)) (mem_range_self s))).symm
  obtain ⟨si, hsi⟩ := hrel i
  obtain ⟨sj, hsj⟩ := hrel j
  have hAc : (range fun y => G (c (y, 0)))ᶜ = G '' A := by
    rw [hr, image_compl_eq G.bijective]
  have hw' : polyCurve w j 0 ∈ connectedComponentIn (range fun y => G (c (y, 0)))ᶜ
      (polyCurve w i 0) := hw
  rw [hAc, G.symm_apply_eq.1 hsi, G.symm_apply_eq.1 hsj,
    ← G.image_connectedComponentIn (hA i si), G.injective.mem_set_image, hcomp i si] at hw'
  rw [connectedComponentIn_eq hw', hcomp j sj]
  exact mem_connectedComponentIn (hA j 0)

/-- **A round sphere keeps apart**: if a homeomorphism puts every component off a round sphere,
the component `i` inside and `j` outside, then these are apart. -/
theorem isApart_of_ball {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    {ρ : ℝ} (hρ : 0 < ρ) (hoff : ∀ l t, dist (h (polyCurve v l t)) c ≠ ρ) {i j : Fin k}
    (hi : dist (h (polyCurve v i 0)) c < ρ) (hj : ρ < dist (h (polyCurve v j 0)) c) :
    IsApart v i j := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p => h.symm (c + ρ • ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
      (p.1, Real.expOrderIso p.2) : EuclideanSpace ℝ (Fin 3)))
  have he : Topology.IsOpenEmbedding e := by
    refine h.symm.isOpenEmbedding.comp ?_
    refine (Homeomorph.addLeft c).isOpenEmbedding.comp ?_
    refine (Homeomorph.smulOfNeZero ρ hρ.ne').isOpenEmbedding.comp ?_
    exact (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
      ((homeomorphUnitSphereProd _).symm.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)
  have hrange : ∀ x, x ∈ range (fun y => e (y, 0)) → dist (h x) c = ρ := by
    rintro _ ⟨y, rfl⟩
    simp only [e, Homeomorph.apply_symm_apply]
    have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    simp [homeomorphUnitSphereProd, dist_eq_norm, norm_smul, hy, abs_of_pos hρ]
  refine ⟨e, he, fun l x hx t hlt => hoff l t (hlt ▸ hrange x hx), fun hmem => ?_⟩
  set A := (range fun y => e (y, 0))ᶜ
  have hcov : A ⊆ h ⁻¹' Metric.ball c ρ ∪ h ⁻¹' (Metric.closedBall c ρ)ᶜ := fun x hx => by
    rcases lt_trichotomy (dist (h x) c) ρ with h1 | h1 | h1
    · exact .inl h1
    · refine absurd ?_ hx
      have hne : (ρ⁻¹ • (h x - c) : EuclideanSpace ℝ (Fin 3)) ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, ← dist_eq_norm, h1, Real.norm_eq_abs, abs_inv,
          abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
      refine ⟨⟨_, hne⟩, ?_⟩
      simp [e, homeomorphUnitSphereProd, smul_smul, hρ.ne']
    · exact .inr fun hcl => (Metric.mem_closedBall.1 hcl).not_gt h1
  have hsub := connectedComponentIn_subset A (polyCurve v i 0)
  have hiA : polyCurve v i 0 ∈ A := fun hx => hoff i 0 (hrange _ hx)
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_connectedComponentIn
    (h ⁻¹' Metric.ball c ρ) (h ⁻¹' (Metric.closedBall c ρ)ᶜ)
    (Metric.isOpen_ball.preimage h.continuous)
    (Metric.isClosed_closedBall.isOpen_compl.preimage h.continuous) (hsub.trans hcov)
    ⟨_, mem_connectedComponentIn hiA, hi⟩
    ⟨_, hmem, fun hcl => (Metric.mem_closedBall.1 hcl).not_gt hj⟩
  exact hz2 (Metric.ball_subset_closedBall hz1)

/-- An affine map of positive determinant is realised on a bounded set by a map of bounded
support. -/
theorem exists_realised (A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : 0 < LinearMap.det A.linear) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsBounded K) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (18 ^ 14) T ∧ IsBounded {x | T x ≠ x} ∧ EqOn T A K := by
  obtain ⟨T, hT, ⟨R, hR⟩, hTK⟩ := isRealisable_affine A hA K hK
  exact ⟨T, hT, (Metric.isBounded_closedBall (x := (0 : _))).subset
    fun x hx => mem_closedBall_zero_iff.2 (not_le.1 fun h => hx (hR x h)).le, hTK⟩

/-- A homothety with a translation, as an affine map. -/
theorem exists_affine_scale (z : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < LinearMap.det A.linear ∧ ∀ x, A x = z + ε • x := by
  refine ⟨ε • AffineMap.id ℝ _ + AffineMap.const ℝ _ z, ?_, fun x => ?_⟩
  · simpa [LinearMap.det_smul] using pow_pos hε 3
  · simp [add_comm]

/-- The pieces added by a separation into two simplices. -/
def separationPieces : ℕ := clusterMovePieces * (6 ^ 6 * 18 ^ 14)

/-- **Separation into two simplices.** -/
theorem exists_separated_simplices [NeZero m] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    {N : ℕ} (h₀ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hp : HasPieces N h₀)
    (hb : IsBounded {x | h₀ x ≠ x}) (A B : Finset (Fin k))
    (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hA : ∀ i ∈ A, ∀ t, h₀ (polyCurve v i t) ∈ interior (convexHull ℝ (range b)))
    (hB : ∀ i ∈ B, ∀ t, h₀ (polyCurve v i t) ∉ convexHull ℝ (range b)) :
    ∃ (E : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (bA bB : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
      HasPieces (separationPieces * N) E ∧ IsBounded {x | E x ≠ x} ∧
      (∀ x, (∀ j, 0 < bA.coord j x) → ∃ j, bB.coord j x ≤ 0) ∧
      (∀ i ∈ A, ∀ t j, 0 < bA.coord j (E (polyCurve v i t))) ∧
      ∀ i ∈ B, ∀ t j, 0 < bB.coord j (E (polyCurve v i t)) := by
  classical
  obtain ⟨piece, hpiece⟩ := id hp
  -- the segments that carry the polygons
  let X : Fin N × (Fin k × ZMod m) → EuclideanSpace ℝ (Fin 3) := fun q => piece q.1 (v q.2)
  let Y : Fin N × (Fin k × ZMod m) → EuclideanSpace ℝ (Fin 3) :=
    fun q => piece q.1 (v (q.2.1, q.2.2 + 1))
  have hseg : ∀ i t, ∃ q, h₀ (polyCurve v i t) ∈ segment ℝ (X q) (Y q) := fun i t => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (range_polyCurve_subset v i (mem_range_self t))
    obtain ⟨l, hl⟩ := hpiece (polyCurve v i t) (mem_univ _)
    refine ⟨(l, i, j), ?_⟩
    rw [hl]
    show piece l _ ∈ segment ℝ (piece l _) (piece l _)
    rw [← image_segment ℝ (piece l)]
    exact mem_image_of_mem _ hj
  obtain ⟨a, ha, has⟩ := exists_generic (fun q => ![X q, Y q, X q]) isOpen_interior
    ⟨_, b.centroid_mem_interior_convexHull⟩
  have haseg : ∀ q, a ∉ segment ℝ (X q) (Y q) := fun q hq => has q <| by
    have hsub : segment ℝ (X q) (Y q) ⊆ convexHull ℝ (range ![X q, Y q, X q]) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨0, rfl⟩)
        (subset_convexHull ℝ _ ⟨1, rfl⟩)
    exact convexHull_subset_affineSpan _ (hsub hq)
  -- the family in the simplex is compact
  have hcpt : ∀ C : Finset (Fin k), IsCompact (h₀ '' ⋃ i ∈ C, range (polyCurve v i)) := fun C =>
    (C.isCompact_biUnion fun i _ => isCompact_range_polyCurve v i).image h₀.continuous
  obtain ⟨RB, hRB, hKB⟩ := (hcpt B).isBounded.exists_pos_norm_le
  obtain ⟨κ, hκ, hball⟩ := exists_simplex_ball
  obtain ⟨bB, hbB, hbBh⟩ := hball 0 (RB + 1) (by linarith)
  obtain ⟨q, hq, hqs⟩ := exists_free_segment X Y a haseg (κ * (RB + 1) + κ * 1)
  obtain ⟨bA, hbA, hbAh⟩ := hball q 1 one_pos
  obtain ⟨η, hη, g, hg, hgb, hgF, hga⟩ := exists_translate_supported a q
    (F := h₀ '' ⋃ i ∈ B, range (polyCurve v i)) (hcpt B).isClosed
    (disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := hx'
      obtain ⟨i, -, t, rfl⟩ := mem_iUnion₂.1 hy
      obtain ⟨o, ho⟩ := hseg i t
      exact disjoint_left.1 (hqs o) hx ho)
  -- shrinking inside the simplex
  obtain ⟨r, hr, hra⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds ha)
  obtain ⟨RA, hRA, hKA⟩ := (hcpt A).isBounded.exists_pos_norm_le
  set η' := min r (min η 1)
  have hη' : 0 < η' := lt_min hr (lt_min hη one_pos)
  set ε := η' / (RA + ‖a‖ + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨S, hSdet, hS⟩ := exists_affine_scale (a - ε • a) hε
  obtain ⟨T, hT, hTb, hTK⟩ := exists_realised S hSdet (hcpt A).isBounded
  have hTa : ∀ x ∈ h₀ '' ⋃ i ∈ A, range (polyCurve v i), T x ∈ Metric.closedBall a η' := by
    intro x hx
    rw [hTK hx, hS, mem_closedBall_iff_norm,
      show a - ε • a + ε • x - a = ε • (x - a) by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    calc ε * ‖x - a‖ ≤ ε * (RA + ‖a‖ + 1) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hKA x hx])) hε.le
      _ = η' := div_mul_cancel₀ η' (by positivity)
  have hpos : ∀ x, x ∈ interior (convexHull ℝ (range b)) → ∀ j, 0 < b.coord j x := fun x hx => by
    rwa [b.interior_convexHull] at hx
  obtain ⟨s, hs, hsfix, hsK⟩ := exists_eqOn_supported b T hT hTb (hcpt A)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hy
      exact hpos _ (hA i hi t))
    fun x hx => hpos _ (hra (Metric.closedBall_subset_closedBall (min_le_left _ _) (hTa x hx)))
  have hsb : IsBounded {x | s x ≠ x} := (isBounded_nonneg_coord b).subset fun x hx => by
    by_contra hn
    simp only [mem_ofPred_eq, not_forall, not_le] at hn
    exact hx (hsfix x (hn.imp fun _ => le_of_lt))
  refine ⟨(h₀.trans s).trans g, bA, bB, ((hg.comp (hs.comp hp))).mono ?_,
    isBounded_moved_trans (isBounded_moved_trans hb hsb) hgb, fun x hx => ?_, fun i hi t j => ?_,
    fun i hi t j => ?_⟩
  · exact (Nat.mul_assoc _ _ N).symm.le
  · by_contra hn
    push Not at hn
    have h1 := hbAh (by rw [bA.convexHull_eq_nonneg_coord]; exact fun j => (hx j).le)
    have h2 := hbBh (by rw [bB.convexHull_eq_nonneg_coord]; exact fun j => (hn j).le)
    rw [mem_closedBall_iff_norm, norm_sub_rev] at h1
    rw [mem_closedBall_zero_iff] at h2
    linarith [norm_le_norm_add_norm_sub' q x]
  · have hmem : h₀ (polyCurve v i t) ∈ h₀ '' ⋃ i ∈ A, range (polyCurve v i) :=
      mem_image_of_mem _ (mem_biUnion hi (mem_range_self t))
    refine hbA _ ?_ j
    simp only [Homeomorph.trans_apply, hsK hmem]
    rw [hga _ (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
      (hTa _ hmem)), mem_closedBall_iff_norm,
      show T (h₀ (polyCurve v i t)) + (q - a) - q = T (h₀ (polyCurve v i t)) - a by abel]
    exact (mem_closedBall_iff_norm.1 (hTa _ hmem)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  · have hout : ∃ j, b.coord j (h₀ (polyCurve v i t)) ≤ 0 := by
      by_contra hn
      push Not at hn
      exact hB i hi t (by rw [b.convexHull_eq_nonneg_coord]; exact fun j => (hn j).le)
    have hmem : h₀ (polyCurve v i t) ∈ h₀ '' ⋃ i ∈ B, range (polyCurve v i) :=
      mem_image_of_mem _ (mem_biUnion hi (mem_range_self t))
    refine hbB _ ?_ j
    simp only [Homeomorph.trans_apply, hsfix _ hout, hgF _ hmem]
    exact mem_closedBall_zero_iff.2 ((hKB _ hmem).trans (by linarith))

end LowDimensionalTopology.Tower
