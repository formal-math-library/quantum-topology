/-
Rounding the vertices of a surface of triangles.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.ConeMove
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Discs
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Radial
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CellSurfaces

/-!
# Rounding the vertices

Small convex boxes stand round the vertices of a closed surface of triangles.  On the frontier of
each box one of the two sides of the curve on the surface is chosen, as a polyhedron of size `N`.  A
homeomorphism of space with `9 ^ (n (128 N + 4) ^ 12)` pieces, `n` vertices, replaces in each box
the cone on the curve by the chosen side and moves only a bounded set.

## Main results

* `LowDimensionalTopology.Tower.exists_finset_inter_halfspace`, `LowDimensionalTopology.Tower.isDiscWithRim_of_sides`.
* `LowDimensionalTopology.Tower.exists_homeomorph_roundVertices`: **rounding**.
-/

open Set Metric Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The part of a polytope on one side of a plane is a polytope. -/
theorem exists_finset_inter_halfspace (s : Finset Space3) (f : Space3 →ᵃ[ℝ] ℝ) :
    ∃ t : Finset Space3, convexHull ℝ (t : Set Space3) =
      convexHull ℝ (s : Set Space3) ∩ {x | 0 ≤ f x} := by
  classical
  set A := s.filter fun p => 0 ≤ f p
  set B := s.filter fun p => ¬ 0 ≤ f p
  set z : Space3 × Space3 → Space3 := fun q =>
    (f q.1 / (f q.1 - f q.2)) • q.2 + (-f q.2 / (f q.1 - f q.2)) • q.1 with hz
  refine ⟨A ∪ (A ×ˢ B).image z, Subset.antisymm (convexHull_min ?_ ?_) ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_product, mem_union, mem_image] at hx
    rcases hx with hx | ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    · exact ⟨subset_convexHull ℝ _ (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
    obtain ⟨hps, hp0⟩ := Finset.mem_filter.1 hp
    obtain ⟨hqs, hq0⟩ := Finset.mem_filter.1 hq
    rw [not_le] at hq0
    have hd : 0 < f p - f q := by linarith
    have h1 : f p / (f p - f q) + -f q / (f p - f q) = 1 := by
      rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
    refine ⟨(convex_convexHull ℝ _) (subset_convexHull ℝ _ hqs) (subset_convexHull ℝ _ hps)
      (by positivity) (div_nonneg (by linarith) hd.le) h1, ?_⟩
    show 0 ≤ f (z (p, q))
    simp only [hz]
    rw [Convex.combo_affine_apply h1]
    exact le_of_eq (by simp only [smul_eq_mul]; field_simp; ring)
  · exact (convex_convexHull ℝ _).inter ((convex_Ici (0 : ℝ)).affine_preimage f)
  rintro x ⟨hx, hfx⟩
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have hf : f (∑ p ∈ s, w p • p) = ∑ p ∈ s, w p * f p := by
    have hlin : ∀ y, f y = f.linear y + f 0 := fun y => congrFun f.decomp y
    rw [hlin, map_sum, Finset.sum_congr rfl fun p _ => (show w p * f p =
      f.linear (w p • p) + w p * f 0 by rw [hlin p, map_smul, smul_eq_mul, mul_add])]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  set M := ∑ p ∈ A, w p * f p
  set N := ∑ q ∈ B, w q * -f q
  have hMN : N ≤ M := by
    have h := Finset.sum_filter_add_sum_filter_not s (fun p => 0 ≤ f p) fun p => w p * f p
    have hN : N = -∑ q ∈ B, w q * f q := by simp [N]
    have : (0 : ℝ) ≤ M + ∑ q ∈ B, w q * f q := by rw [h, ← hf]; exact hfx
    linarith
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun q hq => mul_nonneg (hw q (Finset.mem_filter.1 hq).1)
    (by linarith [not_le.1 (Finset.mem_filter.1 hq).2])
  rw [← Finset.sum_filter_add_sum_filter_not s (fun p => 0 ≤ f p)]
  rcases hN0.eq_or_lt with hN | hN
  · -- no weight below the plane
    have h0 : ∀ q ∈ B, w q = 0 := fun q hq => by
      refine (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q hq =>
        mul_nonneg (hw q (Finset.mem_filter.1 hq).1)
          (by linarith [not_le.1 (Finset.mem_filter.1 hq).2])).1 hN.symm q hq)).resolve_right ?_
      linarith [not_le.1 (Finset.mem_filter.1 hq).2]
    rw [show ∑ q ∈ B, w q • q = 0 from Finset.sum_eq_zero fun q hq => by rw [h0 q hq, zero_smul],
      add_zero]
    refine (convex_convexHull ℝ _).sum_mem (fun p hp => hw p (Finset.mem_filter.1 hp).1) ?_
      fun p hp => subset_convexHull ℝ _ (Finset.mem_union_left _ hp)
    rw [← hw1, ← Finset.sum_filter_add_sum_filter_not s (fun p => 0 ≤ f p)]
    rw [show ∑ q ∈ B, w q = 0 from Finset.sum_eq_zero h0, add_zero]
  have hM : 0 < M := hN.trans_le hMN
  set c : Space3 ⊕ Space3 × Space3 → ℝ := Sum.elim (fun p => w p * (1 - N / M))
    fun q => w q.1 * w q.2 * (f q.1 - f q.2) / M with hc
  set y : Space3 ⊕ Space3 × Space3 → Space3 := Sum.elim id z with hy
  have hsplit : ∀ g : Space3 → ℝ, ∑ r ∈ A ×ˢ B, w r.1 * g r.1 * (w r.2 * -f r.2) / M =
      N / M * ∑ p ∈ A, w p * g p := fun g => by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    rw [← Finset.mul_sum]
    ring
  have hpair : ∀ r ∈ A ×ˢ B, c (Sum.inr r) • y (Sum.inr r) =
      (w r.1 * f r.1 / M) • w r.2 • r.2 + (w r.2 * -f r.2 / M) • w r.1 • r.1 := fun r hr => by
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.1 hr
    have hd : f r.1 - f r.2 ≠ 0 := by
      have := (Finset.mem_filter.1 hr1).2
      have := not_le.1 (Finset.mem_filter.1 hr2).2
      linarith
    simp only [hc, hy, hz, Sum.elim_inr, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  have hx' : ∑ p ∈ A, w p • p + ∑ q ∈ B, w q • q = ∑ r ∈ A.disjSum (A ×ˢ B), c r • y r := by
    rw [Finset.sum_disjSum, Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
    have h1 : ∑ r ∈ A ×ˢ B, (w r.1 * f r.1 / M) • w r.2 • r.2 = ∑ q ∈ B, w q • q := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only
      rw [← Finset.sum_smul, ← Finset.sum_div, div_self hM.ne', one_smul]
    have h2 : ∑ r ∈ A ×ˢ B, (w r.2 * -f r.2 / M) • w r.1 • r.1 =
        ∑ p ∈ A, (N / M) • w p • p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      rw [← Finset.sum_smul, ← Finset.sum_div]
    rw [h1, h2]
    simp only [hc, hy, Sum.elim_inl, id, smul_smul]
    rw [← add_assoc, add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) rfl
    rw [← add_smul]
    ring_nf
  rw [hx']
  refine (convex_convexHull ℝ _).sum_mem (fun r hr => ?_) ?_ fun r hr => subset_convexHull ℝ _ ?_
  · rcases Finset.mem_disjSum.1 hr with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact mul_nonneg (hw p (Finset.mem_filter.1 hp).1) (sub_nonneg.2 ((div_le_one hM).2 hMN))
    · obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      refine div_nonneg (mul_nonneg (mul_nonneg (hw _ (Finset.mem_filter.1 hq1).1)
        (hw _ (Finset.mem_filter.1 hq2).1)) ?_) hM.le
      linarith [(Finset.mem_filter.1 hq1).2, not_le.1 (Finset.mem_filter.1 hq2).2]
  · rw [Finset.sum_disjSum]
    simp only [hc, Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ r ∈ A ×ˢ B, w r.1 * w r.2 * (f r.1 - f r.2) / M =
        ∑ q ∈ B, w q + N / M * ∑ p ∈ A, w p := by
      have h1 : ∑ r ∈ A ×ˢ B, w r.1 * f r.1 * w r.2 / M = ∑ q ∈ B, w q := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only
        rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hM.ne']
      have h2 := hsplit fun _ => 1
      simp only [mul_one] at h2
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [e1, ← Finset.sum_mul]
    have hAB : ∑ p ∈ A, w p + ∑ q ∈ B, w q = 1 :=
      (Finset.sum_filter_add_sum_filter_not s _ w).trans hw1
    linear_combination hAB
  · rcases Finset.mem_disjSum.1 hr with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem z hq)

/-- Two closed sets that fill a sphere and meet in a Jordan curve, each with a point off the other,
are discs with that rim. -/
theorem isDiscWithRim_of_sides {U Y Y' : Set Space3}
    (hU : Nonempty (U ≃ₜ sphere (0 : Space3) 1)) (hY : IsClosed Y) (hY' : IsClosed Y')
    (hun : Y ∪ Y' = U) (hJ : Jordan.IsJordanCurve (Y ∩ Y')) (hne : (Y \ Y').Nonempty)
    (hne' : (Y' \ Y).Nonempty) : IsDiscWithRim Y (Y ∩ Y') := by
  obtain ⟨X₁, X₂, h₁, h₂, hX, -⟩ := exists_discs_of_isJordanCurve hU
    (inter_subset_left.trans (hun ▸ subset_union_left)) hJ
  -- each open side lies in one of the sets
  have hside : ∀ {X}, IsDiscWithRim X (Y ∩ Y') → X ⊆ U → X ⊆ Y ∨ X ⊆ Y' := fun {X} hX hXU => by
    obtain ⟨hc, hcl⟩ := hX.isConnected_diff
    have hsub : X \ (Y ∩ Y') ⊆ Y ∪ Y' := sdiff_subset.trans (hun ▸ hXU)
    by_contra! h
    obtain ⟨y, hy, hyY⟩ : ((X \ (Y ∩ Y')) \ Y).Nonempty := by
      by_contra h'
      exact h.1 (hcl ▸ closure_minimal (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h')) hY)
    obtain ⟨y', hy', hyY'⟩ : ((X \ (Y ∩ Y')) \ Y').Nonempty := by
      by_contra h'
      exact h.2 (hcl ▸ closure_minimal (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h')) hY')
    obtain ⟨z, hz, hzY, hzY'⟩ := isPreconnected_closed_iff.1 hc.isPreconnected Y Y' hY hY' hsub
      ⟨y', hy', (hsub hy').resolve_right hyY'⟩ ⟨y, hy, (hsub hy).resolve_left hyY⟩
    exact hz.2 ⟨hzY, hzY'⟩
  have hnot : ∀ {Z Z' : Set Space3}, (Z \ Z').Nonempty → U = Z ∪ Z' → X₁ ⊆ Z' → ¬ X₂ ⊆ Z' :=
    fun ⟨z, hz, hz'⟩ hZ e₁ e₂ => by
      rcases (hX.symm ▸ hZ.symm ▸ Or.inl hz : z ∈ X₁ ∪ X₂) with h | h
      exacts [hz' (e₁ h), hz' (e₂ h)]
  have heq : ∀ {A B : Set Space3}, IsDiscWithRim A (Y ∩ Y') → A ∪ B = U → A ⊆ Y → B ⊆ Y' →
      IsDiscWithRim Y (Y ∩ Y') := fun {A B} hA hAB hAY hBY' => by
    convert hA
    refine Subset.antisymm (fun y hy => ?_) hAY
    rcases (hAB.symm ▸ hun ▸ Or.inl hy : y ∈ A ∪ B) with h | h
    exacts [h, hA.rim_subset ⟨hy, hBY' h⟩]
  rcases hside h₁ (hX ▸ subset_union_left) with e₁ | e₁ <;>
    rcases hside h₂ (hX ▸ subset_union_right) with e₂ | e₂
  · exact absurd e₂ (hnot hne' (hun.symm.trans (union_comm Y Y')) e₁)
  · exact heq h₁ hX e₁ e₂
  · exact heq h₂ ((union_comm X₂ X₁).trans hX) e₂ e₁
  · exact absurd e₂ (hnot hne hun.symm e₁)

/-- A triangle on the frontier of a convex body with an interior point `v` spans a simplex with
`v`. -/
theorem affineIndependent_insert_of_frontier {P : Set Space3} (hP : Convex ℝ P) {v : Space3}
    (hv : v ∈ interior P) {t : Finset Space3} (ht : t.card = 3)
    (hind : AffineIndependent ℝ ((↑) : t → Space3))
    (hsub : convexHull ℝ (t : Set Space3) ⊆ frontier P) :
    v ∉ t ∧ AffineIndependent ℝ ((↑) : ↥(insert v t) → Space3) := by
  classical
  have hvt : v ∉ t := fun h => (hsub (subset_convexHull ℝ _ h)).2 hv
  refine ⟨hvt, ?_⟩
  have hvspan : v ∉ affineSpan ℝ (t : Set Space3) := fun h => by
    rw [← Subtype.range_coe (s := (t : Set Space3))] at h
    obtain ⟨w, hw, hv'⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype (k := ℝ)
      (p := fun i : t => (i : Space3)) h
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw] at hv'
    -- a point of the segment from the centre of the triangle to `v`, still in the triangle
    set S := ∑ i, |w i|
    set ε := 1 / (3 * S + 3) with hε
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hε0 : 0 < ε := by positivity
    have hεS : ε * (3 * S + 3) = 1 := one_div_mul_cancel (by positivity)
    set c := ∑ i : t, (1 / 3 : ℝ) • (i : Space3) with hc
    have hct : c ∈ convexHull ℝ (t : Set Space3) :=
      (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by simp [ht])
        fun i _ => subset_convexHull ℝ _ i.2
    have hq : (1 - ε) • c + ε • v ∈ convexHull ℝ (t : Set Space3) := by
      rw [hv', hc, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      simp only [smul_smul, ← add_smul]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => subset_convexHull ℝ _ i.2
      · have hi := Finset.single_le_sum (f := fun i => |w i|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
        have := abs_le.1 (hi : |w i| ≤ S)
        nlinarith [mul_le_mul_of_nonneg_left this.1 hε0.le, mul_nonneg hε0.le hS]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
        simp [ht]
    exact (hsub hq).2 (hP.openSegment_interior_closure_subset_interior hv
      (frontier_subset_closure (hsub hct))
      ⟨ε, 1 - ε, hε0, by nlinarith, by ring, by rw [add_comm]⟩)
  refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨v, Finset.mem_insert_self v t⟩)
    ?_ ?_
  · let g : {y : ↥(insert v t) // y ≠ ⟨v, Finset.mem_insert_self v t⟩} ↪ t :=
      ⟨fun y => ⟨y.1, (Finset.mem_insert.1 y.1.2).resolve_left fun h => y.2 (Subtype.ext h)⟩,
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : t => (x : Space3)) h))⟩
    exact hind.comp_embedding g
  · suffices h : (fun x : ↥(insert v t) => (x : Space3)) ''
        {x | x ≠ ⟨v, Finset.mem_insert_self v t⟩} = (t : Set Space3) by
      change v ∉ affineSpan ℝ _
      rw [h]
      exact hvspan
    ext z
    simp only [mem_image, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨⟨y, hy⟩, hne, rfl⟩
      exact (Finset.mem_insert.1 hy).resolve_left fun h => hne (Subtype.ext h)
    · exact fun hz => ⟨⟨z, Finset.mem_insert_of_mem hz⟩,
        fun h => hvt ((show z = v from congrArg Subtype.val h).subst (motive := (· ∈ t)) hz), rfl⟩

/-- A disc of space is homeomorphic to the round disc, its rim to the circle. -/
theorem IsDiscWithRim.exists_homeomorph {X Z : Set Space3} (h : IsDiscWithRim X Z) :
    ∃ e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Subtype.val '' {x : X | ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1} = Z := by
  obtain ⟨j, hj, hi, rfl, rfl⟩ := h
  set L := Complex.orthonormalBasisOneI.repr
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let g : closedBall (0 : ℂ) 1 → j '' closedBall (0 : ℂ) 1 :=
    fun z => ⟨j z, mem_image_of_mem j z.2⟩
  have hg : Function.Bijective g := ⟨fun a b h => Subtype.ext (hi a.2 b.2 (congrArg Subtype.val h)),
    fun ⟨x, z, hz, hx⟩ => ⟨⟨z, hz⟩, Subtype.ext hx⟩⟩
  let G : closedBall (0 : ℂ) 1 ≃ₜ j '' closedBall (0 : ℂ) 1 :=
    (show Continuous (Equiv.ofBijective g hg) from
      (continuousOn_iff_continuous_domRestrict.1 hj).subtype_mk _).homeoOfEquivCompactToT2
  let e := G.symm.trans ((L.toHomeomorph.image (closedBall (0 : ℂ) 1)).trans
    (Homeomorph.setCongr (show L '' closedBall (0 : ℂ) 1 = closedBall 0 1 by simp)))
  have he : ∀ x, ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = ‖(G.symm x : ℂ)‖ :=
    fun x => L.norm_map _
  refine ⟨e, ?_⟩
  ext x
  simp only [mem_image, mem_ofPred_eq, he, mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨G.symm y, hy, congrArg Subtype.val (G.apply_symm_apply y)⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨G ⟨z, mem_closedBall_zero_iff.2 hz.le⟩, ?_, rfl⟩
    rw [G.symm_apply_apply]
    exact hz

/-- The frontier of a compact convex body is a sphere. -/
theorem nonempty_homeomorph_frontier {P : Set Space3} (hP : Convex ℝ P) (hc : IsCompact P)
    (hne : (interior P).Nonempty) : Nonempty (frontier P ≃ₜ sphere (0 : Space3) 1) := by
  obtain ⟨e, -, -, he⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hP hne hc.isBounded
  exact ⟨(e.image (frontier P)).trans (Homeomorph.setCongr he)⟩

/-- **Rounding the vertices.**  In each box the cone on the curve becomes the chosen side. -/
theorem exists_homeomorph_roundVertices {T : Finset (Finset Space3)}
    (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅)
    {P Y Y' : Space3 → Set Space3} {k N : ℕ} {facet : Space3 → Fin k → Space3 →ᵃ[ℝ] ℝ}
    (hP : ∀ v ∈ vertices T, P v = {x | ∀ i, facet v i x ≤ 0} ∧ IsCompact (P v) ∧
      v ∈ interior (P v))
    (hdisj : ∀ v ∈ vertices T, ∀ w ∈ vertices T, v ≠ w → Disjoint (P v) (P w))
    (hfar : ∀ t ∈ T, ∀ v ∈ vertices T, v ∉ t → Disjoint (P v) (convexHull ℝ (t : Set Space3)))
    (hY : ∀ v ∈ vertices T, IsClosed (Y' v) ∧ IsPolyhedronWith N (Y v) ∧
      Y v ∪ Y' v = frontier (P v) ∧
      Y v ∩ Y' v = frontier (P v) ∩ ⋃ t ∈ T, convexHull ℝ (t : Set Space3) ∧
      (Y v \ Y' v).Nonempty ∧ (Y' v \ Y v).Nonempty) :
    ∃ h : Space3 ≃ₜ Space3,
      HasPieces (9 ^ ((vertices T).card * (128 * N + 4) ^ 12)) h ∧
      Bornology.IsBounded {x | h x ≠ x} ∧
      h '' (⋃ t ∈ T, convexHull ℝ (t : Set Space3)) =
        ((⋃ t ∈ T, convexHull ℝ (t : Set Space3)) \ ⋃ v ∈ vertices T, interior (P v)) ∪
          ⋃ v ∈ vertices T, Y v := by
  classical
  set U := ⋃ t ∈ T, convexHull ℝ (t : Set Space3)
  have hconv : ∀ v ∈ vertices T, Convex ℝ (P v) := fun v hv => by
    rw [(hP v hv).1, show {x | ∀ i, facet v i x ≤ 0} = ⋂ i, (facet v i) ⁻¹' Iic 0 by ext; simp]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage _
  -- the triangles of the chosen sides
  have hdisc : ∀ v ∈ vertices T, IsDiscWithRim (Y v) (Y v ∩ Y' v) := fun v hv => by
    obtain ⟨-, hc, hvi⟩ := hP v hv
    obtain ⟨hY'c, hYp, hun, hin, hne, hne'⟩ := hY v hv
    refine isDiscWithRim_of_sides (nonempty_homeomorph_frontier (hconv v hv) hc ⟨v, hvi⟩)
      hYp.isClosed hY'c hun ?_ hne hne'
    rw [hin]
    exact isJordanCurve_frontier_inter hind hint hS hb hv (hconv v hv) hc hvi
      fun t ht hvt => hfar t ht v hv hvt
  have htri : ∀ v ∈ vertices T, ∃ D : Finset (Finset Space3), D.card ≤ (128 * N + 4) ^ 12 ∧
      IsDisc D ∧ (∀ s ∈ D, AffineIndependent ℝ ((↑) : s → Space3)) ∧
      (∀ s ∈ D, ∀ u ∈ D, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (u : Set Space3) ⊆
        convexHull ℝ ((s : Set Space3) ∩ u)) ∧
      ⋃ s ∈ D, convexHull ℝ (s : Set Space3) = Y v ∧
      ⋃ d ∈ boundary D, convexHull ℝ (d : Set Space3) = Y v ∩ Y' v := fun v hv => by
    obtain ⟨e, he⟩ := (hdisc v hv).exists_homeomorph
    obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := (hY v hv).2.1.exists_discTriangles e
    exact ⟨D, h1, h2, h3, h4, h5, h6.trans he⟩
  choose! D hDc hD hDi hDint hDu hDb using htri
  choose! cutPiece hcutPiece using fun (t : Finset Space3) (v : Space3) (i : Fin k) =>
    exists_finset_inter_halfspace t (facet v i)
  have hYP : ∀ v ∈ vertices T, Y v ⊆ frontier (P v) := fun v hv =>
    (hY v hv).2.2.1 ▸ subset_union_left
  have hYP' : ∀ v ∈ vertices T, Y v ⊆ P v := fun v hv =>
    (hYP v hv).trans (hP v hv).2.1.isClosed.frontier_subset
  -- one box
  have hmove : ∀ v ∈ vertices T, ∃ h : Space3 ≃ₜ Space3,
      HasPieces (9 ^ (128 * N + 4) ^ 12) h ∧ Bornology.IsBounded {x | h x ≠ x} ∧
      EqOn h id (U \ interior (P v)) ∧ (∀ w ∈ vertices T, w ≠ v → EqOn h id (Y w)) ∧
      h '' (U ∩ P v) = Y v := fun v hv => by
    obtain ⟨hPv, hc, hvi⟩ := hP v hv
    set strict := Finset.univ.filter fun i => facet v i v < 0
    set 𝒳 := T.filter (v ∉ ·) ∪ (T ×ˢ strict).image (fun q => cutPiece q.1 v q.2) ∪
      ((vertices T).erase v).biUnion D
    obtain ⟨h, hh, hbd, hfix, himg⟩ := exists_coneMove (v := v) (hD v hv)
      (fun s hs => affineIndependent_insert_of_frontier (hconv v hv) hvi ((hD v hv).card_eq s hs)
        (hDi v hv s hs)
        (((subset_biUnion_of_mem (u := fun s : Finset Space3 => convexHull ℝ (s : Set Space3))
          hs).trans (hDu v hv).subset).trans (hYP v hv)))
      (hDint v hv)
      (by
        rw [hDu v hv]
        intro y hy y' hy' x hxv hx hx'
        have hn := (normalize_eq_of_mem_segment hxv hx).symm.trans
          (normalize_eq_of_mem_segment hxv hx')
        have hyv : ∀ z ∈ Y v, z ≠ v := fun z hz e => (hYP v hv hz).2 (e ▸ hvi)
        rcases mem_segment_or_of_normalize_eq (hyv y hy) (hyv y' hy') hn with h | h
        · exact eq_of_mem_segment_frontier (hconv v hv) hvi (hYP v hv hy) (hYP' v hv hy') h
        · exact (eq_of_mem_segment_frontier (hconv v hv) hvi (hYP v hv hy') (hYP' v hv hy) h).symm)
      𝒳 (fun X hX x hx hxc => by
        have hxP : x ∈ P v := convexJoin_subset (singleton_subset_iff.2 (interior_subset hvi))
          (hDu v hv ▸ hYP' v hv) (hconv v hv) hxc
        rw [hDb v hv, (hY v hv).2.2.2.1]
        simp only [𝒳, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_biUnion, Finset.mem_erase] at hX
        rcases hX with (⟨hX, hvX⟩ | ⟨⟨t, i⟩, ⟨ht, hi⟩, rfl⟩) | ⟨w, ⟨hwv, hw⟩, hX⟩
        · exact absurd hx (Set.disjoint_left.1 (hfar X hX v hv hvX) hxP)
        · obtain ⟨hxt, hxf⟩ := (hcutPiece t v i).subset hx
          refine ⟨⟨subset_closure hxP, fun hint' => ?_⟩, mem_biUnion ht hxt⟩
          -- a point of the box on this side of the plane is on the frontier
          have hlt : facet v i v < 0 := by simpa [strict] using hi
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hint'
          set r := δ / (2 * (‖x - v‖ + 1))
          have hr : 0 < r := by positivity
          have hm : AffineMap.lineMap v x (1 + r) ∈ P v := interior_subset (hball (by
            rw [Metric.mem_ball, dist_eq_norm, AffineMap.lineMap_apply_module',
              show (1 + r) • (x - v) + v - x = r • (x - v) by module, norm_smul,
              Real.norm_of_nonneg hr.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (x - v)]))
          rw [hPv] at hm
          have hle := hm i
          rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at hle
          simp only [smul_eq_mul] at hle
          nlinarith [hxf.out, mul_pos hr (neg_pos.2 hlt)]
        · exact absurd (hYP' w hw ((hDu w hw).subset (mem_biUnion hX hx)))
            (Set.disjoint_left.1 (hdisj v hv w hw hwv.symm) hxP))
    refine ⟨h, hh.mono (Nat.pow_le_pow_right (by norm_num) (hDc v hv)), hbd, fun x hx => ?_,
      fun w hw hwv x hx => ?_, ?_⟩
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx.1
      by_cases hvt : v ∈ t
      · obtain ⟨i, hi, hxi⟩ : ∃ i ∈ strict, 0 ≤ facet v i x := by
          by_contra! hall
          refine hx.2 ?_
          have hvle : ∀ i, facet v i v ≤ 0 := by
            have h := interior_subset hvi
            rwa [hPv] at h
          have hsub : {y | ∀ i ∈ strict, facet v i y < 0} ⊆ P v := fun y hy => by
            rw [hPv]
            intro i
            by_cases hi : i ∈ strict
            · exact (hy i hi).le
            -- a facet function vanishing at the interior point vanishes everywhere
            have h0 : facet v i v = 0 := le_antisymm (hvle i)
              (not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hvi
            set r := δ / (2 * (‖y - v‖ + 1))
            have hr : 0 < r := by positivity
            have hmem : ∀ s : ℝ, |s| = r → facet v i (AffineMap.lineMap v y s) ≤ 0 := fun s hs => by
              have : AffineMap.lineMap v y s ∈ P v := interior_subset (hball (by
                rw [Metric.mem_ball, dist_eq_norm, AffineMap.lineMap_apply_module',
                  add_sub_cancel_right, norm_smul, Real.norm_eq_abs, hs, div_mul_eq_mul_div,
                  div_lt_iff₀ (by positivity)]
                nlinarith [norm_nonneg (y - v)]))
              rw [hPv] at this
              exact this i
            have h₁ := hmem r (abs_of_pos hr)
            have h₂ := hmem (-r) (by rw [abs_neg, abs_of_pos hr])
            rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, h0, smul_zero, zero_add,
              smul_eq_mul] at h₁ h₂
            nlinarith
          refine interior_maximal hsub ?_ hall
          rw [show {y | ∀ i ∈ strict, facet v i y < 0} =
            ⋂ i ∈ strict, (facet v i) ⁻¹' Iio 0 by ext; simp]
          exact isOpen_biInter_finset fun i _ =>
            isOpen_Iio.preimage (facet v i).continuous_of_finiteDimensional
        exact hfix (cutPiece t v i) (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(t, i), Finset.mem_product.2 ⟨ht, hi⟩, rfl⟩)))
          ((hcutPiece t v i).symm.subset ⟨hxt, hxi⟩)
      · exact hfix t (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨ht, hvt⟩))) hxt
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 ((hDu w hw).symm.subset hx)
      exact hfix s (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨w, Finset.mem_erase.2 ⟨hwv, hw⟩, hs⟩)) hxs
    · rw [inter_eq_convexJoin hS hb (hconv v hv) hc hvi fun t ht hvt => hfar t ht v hv hvt,
        ← (hY v hv).2.2.2.1, ← hDb v hv, himg, hDu v hv]
  -- all of them
  suffices H : ∀ s ⊆ vertices T, ∃ h : Space3 ≃ₜ Space3,
      HasPieces (9 ^ (s.card * (128 * N + 4) ^ 12)) h ∧ Bornology.IsBounded {x | h x ≠ x} ∧
      h '' U = (U \ ⋃ v ∈ s, interior (P v)) ∪ ⋃ v ∈ s, Y v from H _ subset_rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨Homeomorph.refl _, hasPieces_one_id.mono (by simp), by simp, by simp⟩
  | @insert v s hvs ih =>
    intro hsub
    obtain ⟨hv, hsub'⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨g, hg, hgb, hgi⟩ := ih hsub'
    obtain ⟨h, hh, hhb, hfixU, hfixY, himg⟩ := hmove v hv
    refine ⟨g.trans h, (HasPieces.comp hh hg).mono ?_, (hgb.union hhb).subset fun x hx => ?_, ?_⟩
    · rw [← pow_add, Finset.card_insert_of_notMem hvs, add_one_mul, add_comm]
    · by_cases h' : g x = x
      · exact .inr fun h'' => hx (by simp [h', h''])
      · exact .inl h'
    show (h ∘ g) '' U = _
    rw [image_comp, hgi]
    have hrest : U \ ⋃ w ∈ s, interior (P w) =
        (U \ ⋃ w ∈ insert v s, interior (P w)) ∪ (U ∩ P v) := by
      ext x
      simp only [Set.mem_sdiff, mem_iUnion₂, Finset.mem_insert, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hxU, hxs⟩
        by_cases hxv : x ∈ interior (P v)
        · exact .inr ⟨hxU, interior_subset hxv⟩
        · refine .inl ⟨hxU, ?_⟩
          rintro ⟨w, rfl | hw, hxw⟩
          exacts [hxv hxw, hxs ⟨w, hw, hxw⟩]
      · rintro (⟨hxU, h'⟩ | ⟨hxU, hxP⟩)
        · exact ⟨hxU, fun ⟨w, hw, hxw⟩ => h' ⟨w, .inr hw, hxw⟩⟩
        · exact ⟨hxU, fun ⟨w, hw, hxw⟩ => Set.disjoint_left.1
            (hdisj v hv w (hsub' hw) fun e => hvs (e ▸ hw)) hxP (interior_subset hxw)⟩
    have h₁ : h '' (U \ ⋃ w ∈ insert v s, interior (P w)) =
        U \ ⋃ w ∈ insert v s, interior (P w) :=
      (image_congr fun x hx => hfixU ⟨hx.1, fun hxv => hx.2
        (mem_biUnion (Finset.mem_insert_self v s) hxv)⟩).trans (image_id _)
    have h₂ : h '' (⋃ w ∈ s, Y w) = ⋃ w ∈ s, Y w :=
      (image_congr fun x hx => by
        obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
        exact hfixY w (hsub' hw) (fun e => hvs (e ▸ hw)) hxw).trans (image_id _)
    rw [hrest, image_union, image_union, h₁, h₂, himg, Finset.set_biUnion_insert,
      Finset.set_biUnion_insert, union_assoc]

end LowDimensionalTopology.Tower
