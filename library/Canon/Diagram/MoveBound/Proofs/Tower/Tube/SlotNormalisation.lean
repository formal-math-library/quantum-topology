/-
Two thin tubes brought to a common slot.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.TubeChart
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.FacetSlot

/-!
# Two tubes at a common slot

Two positively framed thin tubes over the same edges have facets over one edge with a direction out
of them whose rays miss all the other edges of both.  The affine map between the first pieces
preserves orientation, and after it both tubes meet one slot as the same half space.

## Main results

* `LowDimensionalTopology.Tower.Tube.tubePoint_affine`: affine maps carry tubes to tubes.
* `LowDimensionalTopology.Tower.Tube.eventually_exists_normalisation`: a common slot.
-/

open Set Filter Reidemeister
open Knot (cross)
open scoped Topology RealInnerProductSpace
open LowDimensionalTopology.Tower.Exteriors

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι : Type*} {next : ι → ι} {v w : ι → EuclideanSpace ℝ (Fin 3)}
  {o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {a : ι}

/-- An affine map carries the tube to the tube of the moved polygon with the moved offsets. -/
theorem tubePoint_affine (B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : ℝ × (Fin 3 → ℝ)) : tubePoint next (B ∘ w) (fun x i => B.linear (o' x i)) ε a p =
      B (tubePoint next w o' ε a p) := by
  have hd : B (w (next a)) - B (w a) = B.linear (w (next a) - w a) :=
    (B.linearMap_vsub (w (next a)) (w a)).symm
  conv_rhs => rw [tubePoint, prismPoint, add_assoc, add_comm (w a)]
  rw [show ∀ u, B (u + w a) = B.linear u + B (w a) from fun u => B.map_vadd (w a) u]
  simp only [tubePoint, prismPoint, Function.comp_apply, hd, map_add, map_sum, map_smul]
  abel

/-- The tube of the moved polygon is the moved tube. -/
theorem tubeSet_affine (B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    tubeSet next (B ∘ w) (fun x i => B.linear (o' x i)) ε = B '' tubeSet next w o' ε := by
  simp only [tubeSet, image_iUnion, image_image, tubePoint_affine]

/-- An injective affine map keeps tubes embedded. -/
theorem IsEmbeddedTube.affine {B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hB : Function.Injective B) (h : IsEmbeddedTube next w o' ε) :
    IsEmbeddedTube next (B ∘ w) (fun x i => B.linear (o' x i)) ε := fun a b p hp q hq hp1 hq1 he =>
  h a b p hp q hq hp1 hq1 (hB (by rwa [tubePoint_affine, tubePoint_affine] at he))

/-- A point inside an edge is on no other edge. -/
theorem edgePoint_ne_of_ne (hv : IsEmbedded next v) {b : ι} (hb : b ≠ a) {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    edgePoint next v a r ≠ edgePoint next v b s := by
  intro h
  rcases hs.2.lt_or_eq with h1 | h1
  · exact hb (hv a b r ⟨hr.1.le, hr.2⟩ s ⟨hs.1, h1⟩ h).1.symm
  · rw [h1, edgePoint_one, ← edgePoint_zero next v (next b)] at h
    exact hr.1.ne' (hv a (next b) r ⟨hr.1.le, hr.2⟩ 0 ⟨le_rfl, zero_lt_one⟩ h).2

/-- The directions whose ray from the edge meets another edge lie in finitely many planes. -/
theorem exists_avoided_planes (hv : IsEmbedded next v)
    (hinj : Function.Injective (facetFrame next v o 0 a)) (b : ι) :
    ∃ P : Submodule ℝ (ℝ × ℝ × ℝ), P ≠ ⊤ ∧ ∀ c ∉ P, b ≠ a → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      0 ≤ t → edgePoint next v a (1 / 4) + t • facetFrame next v o 0 a c ≠
        edgePoint next v b s := by
  classical
  set p := edgePoint next v a (1 / 4)
  set F := facetFrame next v o 0 a
  let G : Finset (EuclideanSpace ℝ (Fin 3)) := {v b - p, v (next b) - p}
  let S := Submodule.span ℝ (G : Set (EuclideanSpace ℝ (Fin 3)))
  refine ⟨S.comap F, fun h => ?_, fun c hc hb s hs t ht he => ?_⟩
  · have hsurj : Function.Surjective F :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
    have hS : S = ⊤ := Submodule.comap_injective_of_surjective hsurj
      (h.trans (Submodule.comap_top F).symm)
    have h3 := finrank_span_finset_le_card (R := ℝ) G
    rw [Set.finrank, show Submodule.span ℝ (G : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ from hS] at h3
    have : G.card ≤ 2 := Finset.card_le_two
    simp at h3
    omega
  · rcases ht.eq_or_lt with rfl | ht'
    · rw [zero_smul, add_zero] at he
      exact edgePoint_ne_of_ne hv hb ⟨by norm_num, by norm_num⟩ hs he
    · refine hc (show F c ∈ S from ?_)
      have hF : F c = t⁻¹ • ((1 - s) • (v b - p) + s • (v (next b) - p)) := by
        rw [eq_inv_smul_iff₀ ht'.ne', ← add_right_inj p, he, edgePoint]
        module
      rw [hF]
      refine S.smul_mem _ (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)) <;>
        exact Submodule.subset_span (by simp [G])

/-- A direction out of the facets whose rays miss the other edges of both polygons. -/
theorem exists_facetDirection [Finite ι] (hv : IsEmbedded next v) (hw : IsEmbedded next w)
    (hinj : Function.Injective (facetFrame next v o 0 a))
    (hinj' : Function.Injective (facetFrame next w o' 0 a)) :
    ∃ c : ℝ × ℝ × ℝ, c.2.1 ∈ Ioo (1 / 4 : ℝ) 1 ∧ c.2.2 ∈ Ioo (1 / 4 : ℝ) 1 ∧
      (∀ b ≠ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
        edgePoint next v a (1 / 4) + t • facetFrame next v o 0 a c ≠ edgePoint next v b s) ∧
      ∀ b ≠ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
        edgePoint next w a (1 / 4) + t • facetFrame next w o' 0 a c ≠ edgePoint next w b s := by
  choose P hP hPv using exists_avoided_planes hv hinj
  choose Q hQ hQw using exists_avoided_planes hw hinj'
  have hdense : Dense (⋂ x : ι ⊕ ι, ((Sum.elim P Q x : Submodule ℝ (ℝ × ℝ × ℝ)) :
      Set (ℝ × ℝ × ℝ))ᶜ) := by
    refine dense_iInter_of_isOpen (fun x => ?_) fun x => ?_
    · exact ((Sum.elim P Q x).closed_of_finiteDimensional).isOpen_compl
    · rw [← interior_eq_empty_iff_dense_compl]
      by_contra h
      have := Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 h)
      cases x with
      | inl b => exact hP b this
      | inr b => exact hQ b this
  obtain ⟨c, ⟨hc₂, hc₃⟩, hc⟩ := hdense.inter_open_nonempty
    {c : ℝ × ℝ × ℝ | c.2.1 ∈ Ioo (1 / 4 : ℝ) 1 ∧ c.2.2 ∈ Ioo (1 / 4 : ℝ) 1}
    ((isOpen_Ioo.preimage (by fun_prop : Continuous fun c : ℝ × ℝ × ℝ => c.2.1)).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun c : ℝ × ℝ × ℝ => c.2.2)))
    ⟨(0, 1 / 2, 1 / 2), by norm_num, by norm_num⟩
  rw [mem_iInter] at hc
  exact ⟨c, hc₂, hc₃, fun b hb => hPv b c (hc (.inl b)) hb,
    fun b hb => hQw b c (hc (.inr b)) hb⟩

/-- The triple product of the frame is near that of the edge and the first two offsets. -/
theorem eventually_inner_cross_facet
    (hpos : 0 < ⟪v (next a) - v a, cross (o a 0) (o a 1)⟫) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < ⟪v (next a) - v a + ε • (o (next a) 1 - o a 1), cross (o a 0) (o a 1)⟫ :=
  ((show Continuous fun ε : ℝ => ⟪v (next a) - v a + ε • (o (next a) 1 - o a 1),
    cross (o a 0) (o a 1)⟫ by fun_prop).tendsto 0).eventually_const_lt (by simpa using hpos)

/-- **A common slot.**  For thin tubes some affine map that preserves orientation brings the second
tube to a slot in the first, where it agrees with the first piece of the first tube. -/
theorem eventually_exists_normalisation [Finite ι] (hnext : Function.Injective next)
    (hfix : ∀ a, next a ≠ a) (hv : IsEmbedded next v) (hw : IsEmbedded next w)
    {νv νw : ι → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hfr : IsTubeFrame next v νv o)
    (hfr' : IsTubeFrame next w νw o')
    (hpos : 0 < ⟪v (next a) - v a, cross (o a 0) (o a 1)⟫)
    (hpos' : 0 < ⟪w (next a) - w a, cross (o' a 0) (o' a 1)⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Z : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (ℝ × ℝ) × ℝ) (R : ℝ),
      0 < LinearMap.det B.linear ∧ IsEmbeddedTube next v o ε ∧
      IsEmbeddedTube next (B ∘ w) (fun x i => B.linear (o' x i)) ε ∧
      IsSlotted R (Z '' openTube next v o ε) ∧
      IsSlotted R (Z '' openTube next (B ∘ w) (fun x i => B.linear (o' x i)) ε) ∧
      ∀ x, ‖Z x‖ ≤ 2 → (Z x).2 ≤ 1 → ∃ p ∈ PrismParam,
        tubePoint next v o ε a p = x ∧ B (tubePoint next w o' ε a p) = x := by
  obtain ⟨-, π, -, -, hπ⟩ := hfr.across a
  obtain ⟨-, π', -, -, hπ'⟩ := hfr'.across a
  have hinj0 := facetFrame_injective (fun i => (hπ i).1)
    (eventually_inner_cross_facet hpos).self_of_nhds
  have hinj0' := facetFrame_injective (fun i => (hπ' i).1)
    (eventually_inner_cross_facet hpos').self_of_nhds
  obtain ⟨c, hc₂, hc₃, hmiss, hmiss'⟩ := exists_facetDirection hv hw hinj0 hinj0'
  obtain ⟨ρ, hρ, hray⟩ := eventually_ray_notMem hfr hpos hc₂ hc₃ hmiss
  obtain ⟨ρ', hρ', hray'⟩ := eventually_ray_notMem hfr' hpos' hc₂ hc₃ hmiss'
  filter_upwards [hray, hray', eventually_tubePoint_inj hnext hv hfr,
    eventually_tubePoint_inj hnext hw hfr',
    nhdsWithin_le_nhds (eventually_inner_cross_facet hpos),
    nhdsWithin_le_nhds (eventually_inner_cross_facet hpos'), self_mem_nhdsWithin]
    with ε ⟨hinj, hr⟩ ⟨hinj', hr'⟩ htube htube' hdet hdet' hε
  have hε0 : 0 < ε := hε
  have hrank : Module.finrank ℝ (ℝ × ℝ × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  set Fv := facetFrame next v o ε a
  set Fw := facetFrame next w o' ε a
  let ev := LinearEquiv.ofBijective Fv
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩
  let ew := LinearEquiv.ofBijective Fw
    ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj'⟩
  let L := ew.symm.trans ev
  have hL : ∀ q, L (Fw q) = Fv q := fun q => by
    show ev (ew.symm (ew q)) = Fv q
    rw [ew.symm_apply_apply]
    rfl
  let B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineMap.mk' (fun x => v a + L (x - w a)) L.toLinearMap (w a) fun x => by
      simp [add_comm]
  have hBlin : ∀ x, B.linear x = L x := fun x => rfl
  have hBapp : ∀ x, B x = v a + L (x - w a) := fun x => rfl
  have hBa : B (w a) = v a := by simp [hBapp]
  have hBinj : Function.Injective B := fun x y h => by
    simpa [hBapp] using h
  have hfac : ∀ q, facetFrame next (B ∘ w) (fun x i => B.linear (o' x i)) ε a q = Fv q :=
    fun q => by
    rw [← hL, facetFrame_apply, facetFrame_apply]
    simp only [Function.comp_apply, hBlin, hBapp, map_add, map_sub, map_smul]
    abel_nf
  have hfac' : facetFrame next (B ∘ w) (fun x i => B.linear (o' x i)) ε a = Fv :=
    LinearMap.ext hfac
  have hfp : facetPoint next (B ∘ w) (fun x i => B.linear (o' x i)) ε a =
      facetPoint next v o ε a := by
    rw [facetPoint, facetPoint, hfac', Function.comp_apply, hBa]
  have hdetL : 0 < LinearMap.det B.linear := by
    have h := inner_cross_map B.linear (Fw (1, 0, 0)) (Fw (0, 1, 0)) (Fw (0, 0, 1))
    simp only [hBlin, hL] at h
    simp [Fv, Fw, facetFrame_apply] at h
    rw [h] at hdet
    exact pos_of_mul_pos_left hdet hdet'.le
  have htube₁ : IsEmbeddedTube next (B ∘ w) (fun x i => B.linear (o' x i)) ε :=
    IsEmbeddedTube.affine hBinj htube'
  obtain ⟨κ, hκ, hκρ, hκρ'⟩ : ∃ κ > 0, 3 * κ ≤ ρ ∧ 3 * κ ≤ ρ' :=
    ⟨min ρ ρ' / 3, by positivity, by linarith [min_le_left ρ ρ'], by linarith [min_le_right ρ ρ']⟩
  have hsum : 0 < c.2.1 + c.2.2 := by linarith [hc₂.1, hc₃.1]
  have hray₁ : ∀ c', ‖c' - c‖ ≤ 3 * κ → ∀ t : ℝ, 0 < t →
      facetPoint next (B ∘ w) (fun x i => B.linear (o' x i)) ε a +
        t • facetFrame next (B ∘ w) (fun x i => B.linear (o' x i)) ε a c' ∉
          tubeSet next (B ∘ w) (fun x i => B.linear (o' x i)) ε := by
    intro c' hc' t ht hmem
    rw [hfp, hfac', tubeSet_affine] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    refine hr' c' (hc'.trans hκρ') t ht ?_
    convert hy using 1
    apply hBinj
    rw [he, hBapp, facetPoint, facetPoint, add_sub_right_comm, add_sub_cancel_left, map_add,
      map_smul, hL, hL, add_assoc]
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ := ((eventually_isSlotted hnext hfix htube hε0 hinj hsum hκ
    (fun c' hc' => hr c' (hc'.trans hκρ))).and (eventually_isSlotted (a := a) hnext hfix htube₁ hε0
      (by rw [hfac']; exact hinj) hsum hκ hray₁) |>.and self_mem_nhdsWithin).exists
  obtain ⟨Z, hZ⟩ := exists_slotChart hinj hsum.ne' (ne_of_gt hη) hκ.ne'
  obtain ⟨hbox, hS⟩ := h1 Z hZ
  obtain ⟨-, hS'⟩ := h2 Z (by rw [hfp, hfac']; exact hZ)
  obtain ⟨R, hR, hR'⟩ := (hS.and hS').exists
  refine ⟨B, Z, R, hdetL, htube, htube₁, hR, hR', fun x hx hx1 => ?_⟩
  obtain ⟨q, hq0, hq1, hq2, hq3, rfl⟩ := hbox x hx hx1
  have hq4 : 0 ≤ q.2.2 / ε := hq0.trans hq1
  have hq5 : q.2.2 / ε ≤ 1 := (div_le_one hε0).2 (by linarith)
  refine ⟨(q.1, ![q.2.1 / ε, q.2.2 / ε, 0]), ⟨⟨hq0, hq1.trans hq5⟩, fun i => ?_, ?_, 2, rfl⟩,
    ?_, ?_⟩
  · fin_cases i <;> simp <;> first | exact hq4 | exact div_nonneg hq2 hε0.le
  · simp only [Matrix.cons_val, add_zero]
    rwa [← add_div, div_le_one hε0]
  · rw [tubePoint_facet hq0 hq1 (div_nonneg hq2 hε0.le), mul_div_cancel₀ _ hε0.ne',
      mul_div_cancel₀ _ hε0.ne']
  · rw [← tubePoint_affine, tubePoint_facet hq0 hq1 (div_nonneg hq2 hε0.le),
      mul_div_cancel₀ _ hε0.ne', mul_div_cancel₀ _ hε0.ne', Function.comp_apply, hBa, hfac']

end LowDimensionalTopology.Tower.Tube
