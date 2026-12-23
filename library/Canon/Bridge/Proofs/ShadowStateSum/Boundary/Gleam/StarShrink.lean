/-
Open stars in the level set and logarithms that shrink towards a point.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Product
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.TriangleDegree

/-!
# Shrinking in open stars

The open faces properly above a face shrink towards a point of it, so functions without zeros
there have logarithms as soon as they have them near the point.  Pieces of the level set lie in
these stars, and the normal coordinates of corners of a triangle are the same at a point of its
piece and at the point of the fibre below.

## Main results

* `Canon.ShadowRow.exists_log_toward`: logarithms by shrinking towards a point.
* `Canon.ShadowRow.levelPiece_subset_openStarDiff`: pieces lie in stars, off the polyhedron.
* `Canon.ShadowRow.exists_mem_levelFibre`: every point of the star of a triangle reaches the fibre.
* `Canon.ShadowRow.cornerNormal_fibrePoint`: the normal coordinate at the fibre point.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

/-- Where a function without zeros is real, the imaginary part of its logarithm is constant on
connected sets. -/
theorem im_log_eq_of_real {A : Type*} [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S)
    {L : A → ℂ} (hL : ContinuousOn L S) (hre : ∀ a ∈ S, (Complex.exp (L a)).im = 0) {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) : (L a).im = (L b).im := by
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℂ)) :=
    Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range
  have hm : MapsTo (fun t => ((L t).im : ℂ) / Real.pi) S (Set.range ((↑) : ℤ → ℂ)) := by
    intro t ht
    have h0 : Real.sin (L t).im = 0 := by
      have := hre t ht
      rw [Complex.exp_im] at this
      exact (mul_eq_zero.1 this).resolve_left (Real.exp_ne_zero _)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    refine ⟨n, ?_⟩
    show (n : ℂ) = ((L t).im : ℂ) / Real.pi
    rw [← hn, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]
  have h := hS.constant_of_mapsTo hd
    ((Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn hL)).div_const _)
    hm ha hb
  simpa [div_left_inj' (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)] using h

section Toward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω U : Set E} {x₁ : E}
  {F l : E → ℂ}

/-- **Logarithms by shrinking towards a point.** -/
theorem exists_log_toward (hb : Bornology.IsBounded Ω)
    (hΩ : ∀ x ∈ Ω, ∀ s ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap x₁ x s ∈ Ω) (hF : ContinuousOn F Ω)
    (h0 : ∀ x ∈ Ω, F x ≠ 0) (hU : U ∈ 𝓝 x₁) (hl : ContinuousOn l (Ω ∩ U))
    (he : ∀ x ∈ Ω ∩ U, Complex.exp (l x) = F x) :
    ∃ L : E → ℂ, ContinuousOn L Ω ∧ (∀ x ∈ Ω, Complex.exp (L x) = F x) ∧
      ∃ η > 0, ∀ x ∈ Ω ∩ ball x₁ η, L x = l x := by
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₁
  set r₀ := min (1 : ℝ) (η / (|R| + 1))
  have hr₀ : 0 < r₀ := lt_min one_pos (div_pos hη (by positivity))
  have hr₁ : r₀ ≤ 1 := min_le_left _ _
  let H : ℝ × E → E := fun q => AffineMap.lineMap x₁ q.2 (r₀ + q.1 * (1 - r₀))
  have hρ : ∀ q : ℝ, q ∈ Icc (0 : ℝ) 1 → r₀ + q * (1 - r₀) ∈ Ioc (0 : ℝ) 1 :=
    fun q hq => ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
  have hm : MapsTo H (Icc 0 1 ×ˢ Ω) Ω := fun q hq => hΩ _ hq.2 _ (hρ _ hq.1)
  have hHc : Continuous H := by
    simp only [H, AffineMap.lineMap_apply_module]
    fun_prop
  have hnorm : ∀ (x : E) (c : ℝ), 0 ≤ c → ‖AffineMap.lineMap x₁ x c - x₁‖ = c * ‖x - x₁‖ :=
    fun x c hc => by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg hc]
  have h0' : ∀ x ∈ Ω, H (0, x) ∈ Ω ∩ U := fun x hx => by
    refine ⟨hm ⟨left_mem_Icc.2 zero_le_one, hx⟩, hηU ?_⟩
    have hd := mem_closedBall_iff_norm.1 (hR hx)
    rw [mem_ball_iff_norm, show H (0, x) = AffineMap.lineMap x₁ x r₀ by simp [H], hnorm _ _ hr₀.le]
    calc r₀ * ‖x - x₁‖ ≤ η / (|R| + 1) * |R| :=
          mul_le_mul (min_le_right _ _) (hd.trans (le_abs_self R)) (norm_nonneg _) (by positivity)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith [mul_add η |R| 1]
  obtain ⟨L, hLc, hL, hLU⟩ := Complex.exists_continuousOn_log_of_shrink hHc.continuousOn
    (fun x _ => by simp [H]) hm h0' hF h0 hl he
  refine ⟨L, hLc, hL, η, hη, fun x hx => hLU x hx.1 fun s hs =>
    ⟨hm ⟨hs, hx.1⟩, hηU ?_⟩⟩
  rw [mem_ball_iff_norm, hnorm _ _ (hρ s hs).1.le]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hρ s hs).2)
    (mem_ball_iff_norm.1 hx.2)

/-- Along a ray where a function without zeros is real the logarithm has one imaginary part. -/
theorem im_log_toward_eq (hΩ : ∀ x ∈ Ω, ∀ s ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap x₁ x s ∈ Ω)
    {L : E → ℂ} (hL : ContinuousOn L Ω) (he : ∀ x ∈ Ω, Complex.exp (L x) = F x) {x : E}
    (hx : x ∈ Ω) (hre : ∀ s ∈ Ioc (0 : ℝ) 1, (F (AffineMap.lineMap x₁ x s)).im = 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : (L x).im = (L (AffineMap.lineMap x₁ x s)).im := by
  have h := im_log_eq_of_real isPreconnected_Ioc
    (hL.comp AffineMap.lineMap_continuous.continuousOn fun s hs => hΩ x hx s hs)
    (fun s hs => by rw [Function.comp_apply, he _ (hΩ x hx s hs)]; exact hre s hs)
    (right_mem_Ioc.2 one_pos) hs
  simpa using h

end Toward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {s t r : Finset E} {x x₁ : E}

omit [DecidableEq E] in
/-- Towards a point of a face of it an open face is kept. -/
theorem lineMap_mem_openFace (hx₁ : x₁ ∈ convexHull ℝ (r : Set E)) (hx : x ∈ openFace r) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) : AffineMap.lineMap x₁ x c ∈ openFace r := by
  rw [AffineMap.lineMap_apply_module]
  exact combo_mem_openFace hx₁ hx hc.1 hc.2

omit [DecidableEq E] in
/-- Open stars shrink towards the points of their face. -/
theorem lineMap_mem_openStarDiff (hx₁ : x₁ ∈ convexHull ℝ (t : Set E))
    (hx : x ∈ openStarDiff K t) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) :
    AffineMap.lineMap x₁ x c ∈ openStarDiff K t := by
  obtain ⟨r, hr, htr, hxr⟩ := hx
  exact ⟨r, hr, htr,
    lineMap_mem_openFace (convexHull_mono (Finset.coe_subset.2 htr.subset) hx₁) hxr hc⟩

omit [DecidableEq E] in
/-- The level set is off the polyhedron. -/
theorem notMem_of_mem_levelSet (hXfull : fullSet K X = X) (hx : x ∈ levelSet K X) : x ∉ X := by
  classical
  intro hxX
  obtain ⟨r, hr, hxr, -, hsum⟩ := exists_carrier hx
  rw [Finset.filter_eq_self.2 fun u hu => coe_subset_of_mem_openFace hXfull hr hxr hxX hu,
    (bary_spec hr (openFace_subset_convexHull r hxr)).2.2.1] at hsum
  norm_num at hsum

/-- A piece lies in the star of its face. -/
theorem levelPiece_subset_openStarDiff (hXfull : fullSet K X = X) (hs : s ∈ (restrict K X).faces)
    (hx : x ∈ levelPiece K X s) : x ∈ openStarDiff K s := by
  obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace K hx.1.1
  have hsr := subset_carrier_of_mem_levelPiece hr (openFace_subset_convexHull r hxr) hx
  refine ⟨r, hr, Finset.ssubset_iff_subset_ne.2 ⟨hsr, fun e => ?_⟩, hxr⟩
  exact notMem_of_mem_levelSet hXfull hx.1 (hXfull.subset
    (mem_biUnion (x := s) hs (e.symm ▸ openFace_subset_convexHull r hxr)))

/-- **Down to the fibre.**  A point properly above a triangle of the polyhedron is joined inside
its open face to a point of the fibre, at which the affine functions that vanish on the triangle
are positive multiples of their values. -/
theorem exists_mem_levelFibre (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (ht : t ∈ (restrict K X).faces) (ht3 : t.card = 3) (hr : r ∈ K.faces) (htr : t ⊂ r)
    (hx : x ∈ openFace r) :
    ∃ z ∈ levelFibre K X t, z ∈ openFace r ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [AddCommGroup F] [Module ℝ F] (a : E →ᵃ[ℝ] F),
        (∀ u ∈ t, a u = 0) → a z = c • a x := by
  classical
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  obtain ⟨u₀, hu₀, hu₀t⟩ := Finset.exists_of_ssubset htr
  set β := ∑ u ∈ r \ t, w u
  have hβ : 0 < β := Finset.sum_pos (fun u hu => hw u (Finset.mem_sdiff.1 hu).1)
    ⟨u₀, Finset.mem_sdiff.2 ⟨hu₀, hu₀t⟩⟩
  let w' : E → ℝ := fun u => if u ∈ t then 1 / 6 else w u / (2 * β)
  have hw' : ∀ u ∈ r, 0 < w' u := fun u hu => by
    simp only [w']
    split_ifs
    · norm_num
    · exact div_pos (hw u hu) (by positivity)
  have hw1' : ∑ u ∈ r, w' u = 1 := by
    rw [← Finset.sum_sdiff htr.subset, Finset.sum_congr rfl fun u hu =>
      show w' u = w u / (2 * β) from if_neg (Finset.mem_sdiff.1 hu).2,
      Finset.sum_congr (s₁ := t) rfl fun u hu => show w' u = 1 / 6 from if_pos hu,
      ← Finset.sum_div, Finset.sum_const, ht3]
    change β / (2 * β) + _ = 1
    field_simp
    norm_num
  set z := ∑ u ∈ r, w' u • u
  have hz : z ∈ openFace r := ⟨w', hw', hw1', rfl⟩
  have hb : ∀ u, bary K u z = if u ∈ r then w' u else 0 := fun u => by
    rw [bary_eq hr (fun y hy => (hw' y hy).le) hw1']
    split_ifs <;> rfl
  -- the only vertices in the polyhedron are those of the triangle
  have hX : ∀ u ∈ r, u ∈ X → u ∈ t := by
    intro u hu huX
    have hf : r.filter (· ∈ X) ∈ (restrict K X).faces :=
      ⟨K.down_closed hr (Finset.filter_subset _ _) ⟨u, Finset.mem_filter.2 ⟨hu, huX⟩⟩,
        fun y hy => (Finset.mem_filter.1 hy).2⟩
    have hsub : t ⊆ r.filter (· ∈ X) := fun y hy =>
      Finset.mem_filter.2 ⟨htr.subset hy, ht.2 hy⟩
    rw [Finset.eq_of_subset_of_card_le hsub (ht3.symm ▸ hcard _ hf)]
    exact Finset.mem_filter.2 ⟨hu, huX⟩
  have hsum : weightIn K X z = 1 / 2 := by
    rw [weightIn_eq_sum hr (openFace_subset_convexHull r hz), show r.filter (· ∈ X) = t from
      Finset.Subset.antisymm (fun u hu => hX u (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2)
        fun u hu => Finset.mem_filter.2 ⟨htr.subset hu, ht.2 hu⟩,
      Finset.sum_congr rfl fun u hu => by
        rw [hb, if_pos (htr.subset hu), show w' u = 1 / 6 from if_pos hu],
      Finset.sum_const, ht3]
    norm_num
  have hbt : ∀ u ∈ t, bary K u z = 1 / 6 := fun u hu => by
    rw [hb, if_pos (htr.subset hu)]
    exact if_pos hu
  refine ⟨z, ⟨⟨⟨K.convexHull_subset_space hr (openFace_subset_convexHull r hz), hsum⟩,
    fun u hu => ?_, fun u huX hut => ?_⟩, fun u hu v hv => by rw [hbt u hu, hbt v hv]⟩, hz,
    1 / (2 * β), by positivity, fun F _ _ a ha => ?_⟩
  · rw [hbt u hu]
    norm_num
  · rw [hb, if_neg fun h => hut (hX u h huX)]
    norm_num
  · have key : ∀ v : E → ℝ, ∑ u ∈ r, v u = 1 →
        a (∑ u ∈ r, v u • u) = ∑ u ∈ r, v u • a u := fun v hv => by
      rw [← Finset.affineCombination_eq_linear_combination _ _ _ hv,
        Finset.map_affineCombination _ _ _ hv,
        Finset.affineCombination_eq_linear_combination _ _ _ hv]
      rfl
    rw [key w' hw1', key w hw1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases hut : u ∈ t
    · rw [ha u hut, smul_zero, smul_zero, smul_zero]
    · rw [smul_smul, show w' u = w u / (2 * β) from if_neg hut]
      congr 1
      ring

variable {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {T : SimplicialComplex ℝ E}
  {g : E → (Fin 4 → ℝ) → E} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {p : Fin 3 → E}

/-- On a face at a corner of a triangle the normal coordinate is the restriction of an affine map
that vanishes on the triangle. -/
theorem IsSetting.exists_affine_cornerNormal (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    (hr : r ∈ K.faces) (hpr : Finset.univ.image p ⊆ r) :
    ∃ a : E →ᵃ[ℝ] ℂ, EqOn (cornerNormal A (g v)) a (convexHull ℝ (r : Set E)) ∧
      ∀ u ∈ Finset.univ.image p, a u = 0 := by
  have hvr : v ∈ r := hpr (by simpa using hv)
  have hvX : v ∈ X := by
    obtain ⟨i, rfl⟩ := hv
    exact hp.2.2 (by simp)
  obtain ⟨a, ha⟩ := h.exists_affine_cornerCoord hvX A hr
    (h.convexHull_subset_image hvX hr (subset_convexHull ℝ _ (Finset.mem_coe.2 hvr)))
  refine ⟨(((LinearMap.snd ℝ ℂ ℂ).comp sheetCoord.toLinearMap).toAffineMap).comp a,
    fun y hy => congrArg normalCoord (ha hy), fun u hu => ?_⟩
  show normalCoord (a u) = 0
  rw [← ha (subset_convexHull ℝ _ (Finset.mem_coe.2 (hpr hu)))]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  have := hA.inSheet (p i) (subset_convexHull ℝ _ (mem_range_self i))
  exact Complex.ext this.1 this.2.1

/-- **The normal coordinate at the fibre point** is that at the point. -/
theorem IsSetting.cornerNormal_fibrePoint (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    (hx : x ∈ levelPiece K X (Finset.univ.image p)) :
    cornerNormal A (g v) (fibrePoint K (Finset.univ.image p) x) = cornerNormal A (g v) x := by
  set t := Finset.univ.image p
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have hne := K.nonempty_of_mem_faces ht.1
  obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 hx.1.1
  have htr := subset_carrier_of_mem_levelPiece hr hxr hx
  obtain ⟨a, ha, ha0⟩ := h.exists_affine_cornerNormal hA hp hv hr htr
  have hδ : ∑ u ∈ t, (meanWeight K t x - bary K u x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_bary_eq hne, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hmem : fibrePoint K t x ∈ convexHull ℝ (r : Set E) :=
    (bary_add_sum hr hxr htr hδ fun u hu => by
      have h8 := hx.2.1 u hu
      have hm := lt_meanWeight ht.2 hne h.card_le hx
      linarith).1
  rw [ha hmem, ha hxr]
  have hdec : ∀ y, a y = a.linear y + a 0 := fun y => congrFun a.decomp y
  have hlin : ∀ u ∈ t, a.linear u = -a 0 := fun u hu => by
    have := ha0 u hu
    rw [hdec] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [fibrePoint, hdec, hdec x, map_add, map_sum,
    Finset.sum_congr rfl fun u hu => by rw [map_smul, hlin u hu], ← Finset.sum_smul, hδ, zero_smul,
    add_zero]

end Canon.ShadowRow

end
