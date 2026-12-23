/-
Moving small clusters of points along segments.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Split.SimplexSupport
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Moving clusters

A small cluster of points moves along a segment inside a thin simplex round it, by a homeomorphism
with a numeral of pieces which fixes a given closed set off the segment.  Any finitely many
clusters move to points in general position one after another.

## Main results

* `LowDimensionalTopology.Tower.exists_simplex_ball`: simplices round balls.
* `LowDimensionalTopology.Tower.exists_generic`: a point off finitely many planes.
* `LowDimensionalTopology.Tower.exists_translate_supported`: one cluster moves.
* `LowDimensionalTopology.Tower.exists_move_clusters`: all clusters move.

This file contains auxiliary lemmas only.
-/

open Set Bornology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Simplices round balls**, of a radius proportional to that of the ball. -/
theorem exists_simplex_ball :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r →
      ∃ b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)),
        (∀ x ∈ Metric.closedBall c r, ∀ j, 0 < b.coord j x) ∧
        convexHull ℝ (range b) ⊆ Metric.closedBall c (κ * r) := by
  obtain ⟨b₀, h0, hsub⟩ := exists_mem_interior_convexHull_affineBasis
    (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h0
  let b₁ := b₀.reindex (finCongr (m := 4) (by rw [finrank_euclideanSpace_fin]))
  have hr : range b₁ = range b₀ := by rw [AffineBasis.coe_reindex, EquivLike.range_comp]
  rw [← hr, b₁.interior_convexHull] at hball
  rw [← hr] at hsub
  refine ⟨2 / η, by positivity, fun c r hr' => ?_⟩
  have hs : (0 : ℝ) < 2 * r / η := by positivity
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 _ hs.ne')).trans (AffineEquiv.constVAdd ℝ _ c)
  have he : ∀ y, e y = c + (2 * r / η) • y := fun y => by simp [e, AffineMap.homothety_apply]
  obtain ⟨b, hb, hbe⟩ := exists_affineBasis_map b₁ e
  refine ⟨b, fun x hx j => ?_, convexHull_min ?_ (convex_closedBall _ _)⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    rw [hbe]
    refine hball (mem_ball_zero_iff.2 ?_) j
    rw [he, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, div_mul_eq_mul_div, div_le_iff₀ hη] at hx
    nlinarith [norm_nonneg y]
  · rintro _ ⟨j, rfl⟩
    rw [hb, he, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
    have := mem_closedBall_zero_iff.1 (hsub (subset_convexHull ℝ _ (mem_range_self j)))
    calc 2 * r / η * ‖b₁ j‖ ≤ 2 * r / η * 1 := mul_le_mul_of_nonneg_left this hs.le
      _ = 2 / η * r := by ring

/-- A point of an open set off the spans of finitely many triples. -/
theorem exists_generic {ι : Type*} [Finite ι] (P : ι → Fin 3 → EuclideanSpace ℝ (Fin 3))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ i, q ∉ affineSpan ℝ (range (P i)) := by
  have hnull : MeasureTheory.volume
      (⋃ i, (affineSpan ℝ (range (P i)) : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    refine MeasureTheory.measure_iUnion_null fun i => ?_
    refine MeasureTheory.Measure.addHaar_affineSubspace _ _ fun htop => ?_
    have h := finrank_vectorSpan_range_le ℝ (P i) (Fintype.card_fin 3)
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin] at h
    omega
  have hpos := hU.measure_pos MeasureTheory.volume hne
  obtain ⟨q, hq, hqn⟩ : ∃ q ∈ U,
      q ∉ ⋃ i, (affineSpan ℝ (range (P i)) : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_contra h
    push Not at h
    exact hpos.ne' (MeasureTheory.measure_mono_null h hnull)
  exact ⟨q, hq, fun i hi => hqn (mem_iUnion_of_mem i hi)⟩

/-- An open interior point of a segment gives the far end as a combination. -/
theorem mem_affineSpan_of_mem_segment {a q x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ segment ℝ a q) (hxa : x ≠ a) : q ∈ line[ℝ, a, x] := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, -, rfl⟩ := hx
  have ht : t ≠ 0 := by
    rintro rfl
    simp at hxa
  have : AffineMap.lineMap a (AffineMap.lineMap a q t) t⁻¹ = q := by
    simp [AffineMap.lineMap_apply_module', ht]
  have h := AffineMap.lineMap_mem_affineSpan_pair t⁻¹ a (AffineMap.lineMap a q t)
  rwa [this] at h

/-- **A point beyond any bound seen from a given point past finitely many segments.** -/
theorem exists_free_segment {ι : Type*} [Finite ι] (x y : ι → EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) (ha : ∀ i, a ∉ segment ℝ (x i) (y i)) (R : ℝ) :
    ∃ q, R < ‖q‖ ∧ ∀ i, Disjoint (segment ℝ a q) (segment ℝ (x i) (y i)) := by
  obtain ⟨q, hq, hqs⟩ := exists_generic (fun i => ![a, x i, y i])
    (isOpen_lt continuous_const continuous_norm : IsOpen {q | R < ‖q‖})
    ⟨EuclideanSpace.single 0 (|R| + 1), by
      rw [mem_ofPred_eq, PiLp.norm_single, Real.norm_eq_abs]
      nlinarith [le_abs_self R, le_abs_self (|R| + 1)]⟩
  refine ⟨q, hq, fun i => disjoint_left.2 fun z hz hz' => hqs i ?_⟩
  have hza : z ≠ a := fun h => ha i (h ▸ hz')
  have hmem : ∀ w ∈ ({a, x i, y i} : Set (EuclideanSpace ℝ (Fin 3))),
      w ∈ affineSpan ℝ (range ![a, x i, y i]) := fun w hw => by
    refine mem_affineSpan ℝ ?_
    rcases hw with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hseg : segment ℝ (x i) (y i) ⊆ convexHull ℝ (range ![a, x i, y i]) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨1, rfl⟩)
      (subset_convexHull ℝ _ ⟨2, rfl⟩)
  have hzs : z ∈ affineSpan ℝ (range ![a, x i, y i]) :=
    convexHull_subset_affineSpan _ (hseg hz')
  exact affineSpan_le.2 (insert_subset (hmem a (by simp)) (singleton_subset_iff.2 hzs))
    (mem_affineSpan_of_mem_segment hz hza)

/-- **A thin simplex round a segment.** -/
theorem exists_corridor (a q : EuclideanSpace ℝ (Fin 3)) {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsClosed F) (hd : Disjoint (segment ℝ a q) F) :
    ∃ b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ j, 0 < b.coord j a) ∧ (∀ j, 0 < b.coord j q) ∧ ∀ x ∈ F, ∃ j, b.coord j x ≤ 0 := by
  have hc : IsCompact (segment ℝ a q) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hF.isOpen_compl
    (disjoint_left.1 hd)
  suffices h : ∃ b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ j, 0 < b.coord j a) ∧ (∀ j, 0 < b.coord j q) ∧
      ∀ x, (∀ j, 0 < b.coord j x) → x ∈ Metric.thickening δ (segment ℝ a q) by
    obtain ⟨b, hba, hbq, hb⟩ := h
    refine ⟨b, hba, hbq, fun x hx => ?_⟩
    by_contra hn
    push Not at hn
    exact hsub (hb x hn) hx
  rcases eq_or_ne a q with rfl | hne
  · obtain ⟨κ, hκ, hball⟩ := exists_simplex_ball
    obtain ⟨b, hb, hbh⟩ := hball a (δ / (2 * κ)) (by positivity)
    refine ⟨b, hb a (Metric.mem_closedBall_self (by positivity)),
      hb a (Metric.mem_closedBall_self (by positivity)), fun x hx => ?_⟩
    rw [Metric.mem_thickening_iff]
    have hxb := hbh (by rw [b.convexHull_eq_nonneg_coord]; exact fun j => (hx j).le)
    refine ⟨a, left_mem_segment ℝ a a, (Metric.mem_closedBall.1 hxb).trans_lt ?_⟩
    rw [mul_div_left_comm, ← div_div, div_right_comm]
    field_simp
    linarith
  set d := q - a with hd'
  have hd0 : LinearIndependent ℝ ![d] :=
    linearIndependent_unique_iff.2 (sub_ne_zero.2 hne.symm)
  obtain ⟨e, he⟩ := exists_linearIndependent_cons_of_lt_finrank hd0
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨f, hf⟩ := exists_linearIndependent_cons_of_lt_finrank he
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  set M := ‖d‖ + ‖e‖ + ‖f‖ + 1
  have hM : 0 < M := by positivity
  set s := δ / M with hs'
  have hs : 0 < s := div_pos hδ hM
  let P : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![a + (1 + s) • d, a - s • d + s • e, a - s • d + s • f, a - s • d - s • (e + f)]
  have hP : ∀ w : Fin 4 → ℝ, ∑ j, w j • P j = (∑ j, w j) • a +
      ((1 + s) * w 0 - s * (w 1 + w 2 + w 3)) • d + (s * (w 1 - w 3)) • e +
        (s * (w 2 - w 3)) • f := fun w => by
    simp [P, Fin.sum_univ_four]
    module
  have hind : AffineIndependent ℝ P := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hw'
    rw [Finset.univ.weightedVSub_eq_linear_combination hw, hP, hw, zero_smul, zero_add] at hw'
    have h3 := Fintype.linearIndependent_iff.1 hf
      ![s * (w 2 - w 3), s * (w 1 - w 3), (1 + s) * w 0 - s * (w 1 + w 2 + w 3)]
      (by simp [Fin.sum_univ_three]; linear_combination (norm := module) hw')
    have e0 := h3 0
    have e1 := h3 1
    have e2 := h3 2
    simp only [Fin.sum_univ_four] at hw
    simp [hs.ne', sub_eq_zero] at e0 e1 e2
    have h0 : (1 + 2 * s) * w 0 = 0 := by linear_combination e2 + s * hw
    rw [mul_eq_zero, or_iff_right (by linarith)] at h0
    intro j
    fin_cases j <;> simp <;> linarith
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨P, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have hcoord : ∀ w : Fin 4 → ℝ, ∑ j, w j = 1 → ∀ j, b.coord j (∑ l, w l • P l) = w j :=
    fun w hw j => by
    have := b.coord_apply_combination_of_mem (Finset.mem_univ j) hw
    rwa [Finset.univ.affineCombination_eq_linear_combination _ _ hw] at this
  have hspan : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ j, 0 < b.coord j (a + θ • d) := fun θ h1 h2 j => by
    set w₀ := (θ + s) / (1 + 2 * s)
    have hw0 : 0 < w₀ ∧ w₀ < 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    let w : Fin 4 → ℝ := ![w₀, (1 - w₀) / 3, (1 - w₀) / 3, (1 - w₀) / 3]
    have hw : ∑ l, w l = 1 := by simp [w, Fin.sum_univ_four]; ring
    have hθ : (1 + s) * w₀ - s * (1 - w₀) = θ := by
      simp only [w₀]
      field_simp
      ring
    have he : ∑ l, w l • P l = a + θ • d := by
      rw [hP, hw, ← hθ]
      simp [w]
      ring_nf
    rw [← he, hcoord w hw]
    fin_cases j <;> simp [w] <;> linarith
  refine ⟨b, by simpa using hspan 0 le_rfl zero_le_one,
    by simpa [hd'] using hspan 1 zero_le_one le_rfl, fun x hx => ?_⟩
  set w := fun j => b.coord j x
  have hw : ∑ j, w j = 1 := b.sum_coord_apply_eq_one x
  have hw1 : ∀ j, w j ≤ 1 := fun j => hw ▸
    Finset.single_le_sum (fun l _ => (hx l).le) (Finset.mem_univ j)
  have hxP : x = ∑ j, w j • P j := (b.linear_combination_coord_eq_self x).symm
  rw [hP, hw, one_smul] at hxP
  set θ := (1 + s) * w 0 - s * (w 1 + w 2 + w 3)
  set τ := max 0 (min 1 θ)
  have hθ : |θ - τ| ≤ s := by
    simp only [Fin.sum_univ_four] at hw
    have h0 : 0 < w 0 := hx 0
    have hθ' : θ = (1 + 2 * s) * w 0 - s := by simp only [θ]; linear_combination (-s) * hw
    have := hw1 0
    rw [abs_le]
    rcases le_total θ 0 with h | h
    · rw [show τ = 0 from max_eq_left (min_le_of_right_le h)]
      constructor <;> nlinarith
    rcases le_total θ 1 with h' | h'
    · rw [show τ = θ by simp [τ, h, h']]
      constructor <;> linarith
    · rw [show τ = 1 by simp [τ, h']]
      constructor <;> nlinarith
  rw [Metric.mem_thickening_iff]
  refine ⟨AffineMap.lineMap a q τ, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨τ, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  · rw [dist_eq_norm, hxP, AffineMap.lineMap_apply_module',
      show a + θ • d + (s * (w 1 - w 3)) • e + (s * (w 2 - w 3)) • f - (τ • (q - a) + a) =
        (θ - τ) • d + (s * (w 1 - w 3)) • e + (s * (w 2 - w 3)) • f by rw [hd']; module]
    refine (norm_add₃_le).trans_lt ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    have h13 : |w 1 - w 3| ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [hw1 1, hx 3], by linarith [hw1 3, hx 1]⟩
    have h23 : |w 2 - w 3| ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [hw1 2, hx 3], by linarith [hw1 3, hx 2]⟩
    calc |θ - τ| * ‖d‖ + s * |w 1 - w 3| * ‖e‖ + s * |w 2 - w 3| * ‖f‖
        ≤ s * ‖d‖ + s * 1 * ‖e‖ + s * 1 * ‖f‖ := by gcongr
      _ < s * M := by simp only [M]; nlinarith
      _ = δ := div_mul_cancel₀ δ hM.ne'

/-- The pieces of one move of a cluster. -/
def clusterMovePieces : ℕ := 6 ^ 6 * 18 ^ 3

/-- **One cluster moves along a segment**, fixing a closed set off the segment. -/
theorem exists_translate_supported (a q : EuclideanSpace ℝ (Fin 3))
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) (hd : Disjoint (segment ℝ a q) F) :
    ∃ η > 0, ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces clusterMovePieces h ∧ IsBounded {x | h x ≠ x} ∧ (∀ x ∈ F, h x = x) ∧
      ∀ x ∈ Metric.closedBall a η, h x = x + (q - a) := by
  obtain ⟨b, hba, hbq, hbF⟩ := exists_corridor a q hF hd
  have hopen : IsOpen {x | ∀ j, 0 < b.coord j x} := by
    rw [← b.interior_convexHull]
    exact isOpen_interior
  obtain ⟨r, hr, hra⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hba)
  obtain ⟨r', hr', hrq⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hbq)
  obtain ⟨T, hT, ⟨R, hR⟩, hTK⟩ := isRealisable_translation (q - a)
    (Metric.closedBall a (min r r')) Metric.isBounded_closedBall
  have hTb : IsBounded {x | T x ≠ x} := (Metric.isBounded_closedBall (x := (0 : _))).subset
    fun x hx => mem_closedBall_zero_iff.2 (not_le.1 fun h => hx (hR x h)).le
  obtain ⟨h, hh, hfix, hK⟩ := exists_eqOn_supported b T hT hTb (isCompact_closedBall a (min r r'))
    (fun x hx => hra (Metric.closedBall_subset_closedBall (min_le_left _ _) hx))
    fun x hx => hrq (Metric.closedBall_subset_closedBall (min_le_right r r') (by
      rw [hTK hx, mem_closedBall_iff_norm, show x + (q - a) - q = x - a by abel]
      exact mem_closedBall_iff_norm.1 hx))
  refine ⟨_, lt_min hr hr', h, hh, (isBounded_nonneg_coord b).subset fun x hx => ?_,
    fun x hx => hfix x (hbF x hx), fun x hx => (hK hx).trans (hTK hx)⟩
  by_contra hn
  simp only [mem_ofPred_eq, not_forall, not_le] at hn
  exact hx (hfix x (hn.imp fun _ => le_of_lt))

/-- A composite of maps moving bounded sets moves a bounded set. -/
theorem isBounded_moved_trans {f g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hf : IsBounded {x | f x ≠ x}) (hg : IsBounded {x | g x ≠ x}) :
    IsBounded {x | f.trans g x ≠ x} := (hf.union hg).subset fun x hx => by
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hx (by rw [Homeomorph.trans_apply, hn.1, hn.2])

/-- **All clusters move.** -/
theorem exists_move_clusters {ι : Type*} [DecidableEq ι] [Finite ι]
    (c p : ι → EuclideanSpace ℝ (Fin 3)) (S : Finset ι)
    (hseg : ∀ i ∈ S, ∀ j, j ≠ i → c j ∉ segment ℝ (c i) (p i) ∧ p j ∉ segment ℝ (c i) (p i)) :
    ∃ η > 0, ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (clusterMovePieces ^ S.card) h ∧ IsBounded {x | h x ≠ x} ∧
      (∀ i ∈ S, ∀ x ∈ Metric.closedBall (c i) η, h x = x + (p i - c i)) ∧
      ∀ i ∉ S, (∀ x ∈ Metric.closedBall (c i) η, h x = x) ∧
        ∀ x ∈ Metric.closedBall (p i) η, h x = x := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, Homeomorph.refl _, hasPieces_one_id, by simp, by simp,
      fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | insert a S ha ih =>
    obtain ⟨η, hη, h, hp, hb, hin, hout⟩ := ih fun i hi => hseg i (Finset.mem_insert_of_mem hi)
    obtain ⟨ρ, hρ, hρd⟩ : ∃ ρ > 0, ∀ j, j ≠ a → ∀ x ∈ Metric.closedBall (c j) ρ ∪
        Metric.closedBall (p j) ρ, x ∉ segment ℝ (c a) (p a) := by
      have hcl : IsClosed (segment ℝ (c a) (p a)) := by
        rw [segment_eq_image_lineMap]
        exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
      have : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ j, j ≠ a → ∀ x ∈ Metric.closedBall (c j) ρ ∪
          Metric.closedBall (p j) ρ, x ∉ segment ℝ (c a) (p a) := by
        refine Filter.eventually_all.2 fun j => ?_
        by_cases hja : j = a
        · exact Filter.Eventually.of_forall fun _ h => absurd hja h
        obtain ⟨h1, h2⟩ := hseg a (Finset.mem_insert_self _ _) j hja
        obtain ⟨r1, hr1, hb1⟩ := Metric.nhds_basis_closedBall.mem_iff.1
          (hcl.isOpen_compl.mem_nhds h1)
        obtain ⟨r2, hr2, hb2⟩ := Metric.nhds_basis_closedBall.mem_iff.1
          (hcl.isOpen_compl.mem_nhds h2)
        filter_upwards [Ioo_mem_nhdsGT (lt_min hr1 hr2)] with ρ hρ _ x hx
        rcases hx with hx | hx
        exacts [hb1 (Metric.closedBall_subset_closedBall (hρ.2.le.trans (min_le_left _ _)) hx),
          hb2 (Metric.closedBall_subset_closedBall (hρ.2.le.trans (min_le_right _ _)) hx)]
      obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨ρ, h2, h1⟩
    obtain ⟨η', hη', g, hg, hgb, hgF, hga⟩ := exists_translate_supported (c a) (p a)
      (F := ⋃ j, ⋃ _ : j ≠ a, Metric.closedBall (c j) ρ ∪ Metric.closedBall (p j) ρ)
      (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨j, hja, hxj⟩ := mem_iUnion₂.1 hx'
        exact hρd j hja x hxj hx)
    set ζ := min η (min η' ρ)
    have hζ : 0 < ζ := lt_min hη (lt_min hη' hρ)
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 3), Metric.closedBall x ζ ⊆ Metric.closedBall x η :=
      fun x => Metric.closedBall_subset_closedBall (min_le_left _ _)
    have h2 : ∀ x : EuclideanSpace ℝ (Fin 3), Metric.closedBall x ζ ⊆ Metric.closedBall x η' :=
      fun x => Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
    have hgfix : ∀ j, j ≠ a → ∀ x, x ∈ Metric.closedBall (c j) ζ ∨
        x ∈ Metric.closedBall (p j) ζ → g x = x := fun j hja x hx => hgF x (mem_iUnion₂.2 ⟨j, hja,
      hx.imp (fun h => Metric.closedBall_subset_closedBall
          ((min_le_right _ _).trans (min_le_right _ _)) h)
        fun h => Metric.closedBall_subset_closedBall
          ((min_le_right _ _).trans (min_le_right _ _)) h⟩)
    refine ⟨ζ, hζ, h.trans g, (hg.comp hp).mono ?_, isBounded_moved_trans hb hgb,
      fun i hi x hx => ?_, fun i hi => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hiS
      · rw [(hout i ha).1 x (h1 _ hx), hga x (h2 _ hx)]
      · rw [hin i hiS x (h1 _ hx)]
        refine hgfix i (fun e => ha (e ▸ hiS)) _ (.inr ?_)
        rw [mem_closedBall_iff_norm, show x + (p i - c i) - p i = x - c i by abel]
        exact mem_closedBall_iff_norm.1 hx
    all_goals
      rw [Finset.mem_insert, not_or] at hi
      rw [Homeomorph.trans_apply]
    · rw [(hout i hi.2).1 x (h1 _ hx), hgfix i hi.1 x (.inl hx)]
    · rw [(hout i hi.2).2 x (h1 _ hx), hgfix i hi.1 x (.inr hx)]

end LowDimensionalTopology.Tower
