/-
The dual of the boundary of a simplex is a sphere.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.Layers
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereDual
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.DualSphere
import Canon.Lemmas.DefectTQFT.SmoothBord.BoundaryDual

/-!
# The sphere of the dual of the boundary of a simplex

A point of the realisation of the dual is a flag of faces with weights. Summed over the faces that
contain a vertex, they give a function on the vertices with smallest value `0` and largest value
`1`, its *levels*, and every such function comes from one point. The linear functions that belong to
the vertices of a simplex take the same values, up to a positive factor and a constant, in exactly
one direction.

## Main definition

* `DefectTQFT.StratifiedComplex.level`

## Main results

* `DefectTQFT.StratifiedComplex.exists_homeomorph_level`: the realisation is a sphere.
* `DefectTQFT.StratifiedComplex.labelAt_of_level`: the labels are those of the decorated dual.
-/

open Finset OrientedStratified SignedModel
open scoped InnerProductSpace

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {s : ℤˣ} {a : ∀ i, L i}

/-- The sum of the coordinates of a point at the faces that contain the vertex `v`: its barycentric
coordinate at `v` when each face is weighed at each of its vertices. -/
def level {K : StratifiedComplex L 0} (w : K.Space) (v : ℕ) : ℝ :=
  ∑ m ∈ K.vertexFinset, if v ∈ Finset.equivBitIndices m then w.1 m else 0

/-- On the simplex of a point, the levels are the sums over the layers of a flag. -/
theorem level_eq_layerSum {K : StratifiedComplex L 0} (w : K.Space) :
    level w = layerSum (natChainOf (K.support w.1)) (w.1 ∘ Finset.equivBitIndices.symm) := by
  funext v
  rw [layerSum, natChainOf, sum_image Finset.equivBitIndices.injective.injOn, level, support,
    sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : w.1 m = 0 <;> simp [hm]

/-- The vertices of the simplex of a point form a flag of proper faces. -/
theorem isNatChain_support (w : (boundaryDual s a 0).Space) :
    IsNatChain (properFaces (n + 2)) ((boundaryDual s a 0).support w.1) := by
  have h := w.2.2.2.1
  rw [mem_faces] at h
  by_contra hn
  rw [show (boundaryDual s a 0).label _ = none from if_neg hn] at h
  exact absurd h (by simp)

theorem level_le_one {K : StratifiedComplex L 0} (w : K.Space) (v : ℕ) : level w v ≤ 1 := by
  rw [← w.2.2.2.2]
  refine sum_le_sum fun m _ => ?_
  split_ifs
  exacts [le_rfl, w.2.1 m]

theorem level_nonneg {K : StratifiedComplex L 0} (w : K.Space) (v : ℕ) : 0 ≤ level w v :=
  sum_nonneg fun m _ => by
    split_ifs
    exacts [w.2.1 m, le_rfl]

/-- The level is largest at the vertices of the least face. -/
theorem level_eq_one_iff (w : (boundaryDual s a 0).Space) {v : ℕ} :
    level w v = 1 ↔ v ∈ dualCell (natChainOf ((boundaryDual s a 0).support w.1)) := by
  have h := isNatChain_support w
  obtain ⟨hm, hle⟩ := dualCell_spec h.2.2 h.nonempty_chain
  rw [← w.2.2.2.2, level, sum_eq_sum_iff_of_le fun m _ => by
    split_ifs
    exacts [le_rfl, w.2.1 m]]
  constructor
  · intro hv
    obtain ⟨m, hm', hmd⟩ := mem_image.1 hm
    obtain ⟨h1, h2⟩ := mem_filter.1 hm'
    have := hv m h1
    by_contra hn
    rw [← hmd] at hn
    rw [if_neg hn] at this
    exact h2 this.symm
  · intro hv m hm'
    by_cases h0 : w.1 m = 0
    · simp [h0]
    · exact if_pos (hle _ (mem_image_of_mem _ (mem_filter.2 ⟨hm', h0⟩)) hv)

theorem exists_level_eq_zero (w : (boundaryDual s a 0).Space) :
    ∃ v < n + 2, level w v = 0 := by
  have h := isNatChain_support w
  obtain ⟨v, hv, hv'⟩ := exists_of_ssubset
    (h.2.1 _ (biUnion_mem_of_isChain h.2.2 h.nonempty_chain)).1
  exact ⟨v, mem_range.1 hv, by rw [level_eq_layerSum, layerSum_eq_zero hv']⟩

theorem continuous_level {K : StratifiedComplex L 0} (v : ℕ) :
    Continuous fun w : K.Space => level w v :=
  continuous_finsetSum _ fun m _ => by
    split_ifs
    exacts [(continuous_apply m).comp continuous_subtype_val, continuous_const]

theorem level_eq_zero (w : (boundaryDual s a 0).Space) {v : ℕ} (hv : n + 2 ≤ v) :
    level w v = 0 := by
  have h := isNatChain_support w
  rw [level_eq_layerSum]
  exact layerSum_eq_zero fun hv' => hv.not_gt (mem_range.1
    ((h.2.1 _ (biUnion_mem_of_isChain h.2.2 h.nonempty_chain)).1.1 hv'))

/-- The levels determine the point. -/
theorem level_injective {w w' : (boundaryDual s a 0).Space}
    (h : ∀ v < n + 2, level w v = level w' v) : w = w' := by
  have hpos (w : (boundaryDual s a 0).Space) : ∀ r ∈ natChainOf ((boundaryDual s a 0).support w.1),
      r.Nonempty ∧ 0 < (w.1 ∘ Finset.equivBitIndices.symm) r := fun r hr => by
    refine ⟨((isNatChain_support w).2.1 r hr).2, ?_⟩
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hr
    simpa using (w.2.1 m).lt_of_ne (mem_filter.1 hm).2.symm
  have he : level w = level w' := funext fun v => by
    rcases lt_or_ge v (n + 2) with hv | hv
    exacts [h v hv, (level_eq_zero w hv).trans (level_eq_zero w' hv).symm]
  rw [level_eq_layerSum, level_eq_layerSum] at he
  obtain ⟨h1, h2⟩ := layerSum_injective (isNatChain_support w).2.2 (isNatChain_support w').2.2
    (hpos w) (hpos w') he
  have h3 := image_injective Finset.equivBitIndices.injective h1
  refine Subtype.ext (funext fun m => ?_)
  by_cases hm : m ∈ (boundaryDual s a 0).support w.1
  · simpa using h2 _ (mem_image_of_mem _ hm)
  · rw [eq_zero_of_support_subset w subset_rfl hm, eq_zero_of_support_subset w' h3.ge hm]

/-- All functions with the smallest value `0` and the largest value `1` are levels. -/
theorem exists_level_eq {c : ℕ → ℝ} (h0 : ∀ v, 0 ≤ c v) (h1 : ∀ v, c v ≤ 1)
    (hc : ∀ v, n + 2 ≤ v → c v = 0) (hz : ∃ v < n + 2, c v = 0) (ho : ∃ v, c v = 1) :
    ∃ w : (boundaryDual s a 0).Space, level w = c := by
  obtain ⟨C, b, hC, hb, hCb⟩ := exists_layerSum ((range (n + 2)).filter (0 < c ·)) c
    (fun v hv => (mem_filter.1 hv).2) fun v hv => by
      by_contra h
      refine hv (mem_filter.2 ⟨mem_range.2 ?_, (h0 v).lt_of_ne (Ne.symm h)⟩)
      by_contra hn
      exact h (hc v (not_lt.1 hn))
  obtain ⟨v₁, hv₁⟩ := ho
  have hne : C.Nonempty := by
    by_contra h
    rw [← hCb, not_nonempty_iff_eq_empty.1 h] at hv₁
    exact zero_ne_one hv₁
  set u := C.image Finset.equivBitIndices.symm with hu
  have hCu : natChainOf u = C := by
    rw [natChainOf, hu, image_image, Equiv.self_comp_symm, image_id]
  have hchain : IsNatChain (properFaces (n + 2)) u := by
    refine ⟨hne.image _, ?_, hCu ▸ hC⟩
    rw [hCu]
    intro r hr
    obtain ⟨hrF, hrne, -⟩ := hb r hr
    obtain ⟨v, hv, hv0⟩ := hz
    refine ⟨(ssubset_iff_of_subset (hrF.trans (filter_subset _ _))).2
      ⟨v, mem_range.2 hv, fun h => ?_⟩, hrne⟩
    exact (mem_filter.1 (hrF h)).2.ne' hv0
  have hsum : ∑ r ∈ C, b r = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨hm, hle⟩ := dualCell_spec hC hne
      obtain ⟨v, hv⟩ := (hb _ hm).2.1
      refine le_of_eq_of_le ?_ (h1 v)
      rw [← hCb, layerSum]
      exact sum_congr rfl fun r hr => (if_pos (hle r hr hv)).symm
    · rw [← hv₁, ← hCb, layerSum]
      refine sum_le_sum fun r hr => ?_
      split_ifs
      exacts [le_rfl, (hb r hr).2.2.le]
  let w : ℕ → ℝ := fun m => if m ∈ u then b (Finset.equivBitIndices m) else 0
  have hf : u ∈ (boundaryDual s a 0).faces := by
    rw [mem_faces, show (boundaryDual s a 0).label u = _ from if_pos hchain]
    rfl
  have hw : w ∈ (boundaryDual s a 0).points := by
    refine mem_points_of_mem_faces hf (fun m => ?_) (fun m hm => if_neg hm) ?_
    · simp only [w]
      split_ifs with hm
      · exact (hb _ (hCu ▸ mem_image_of_mem _ hm)).2.2.le
      · exact le_rfl
    · rw [← hsum, ← hCu, natChainOf, sum_image Finset.equivBitIndices.injective.injOn]
      exact sum_congr rfl fun m hm => if_pos hm
  refine ⟨⟨w, hw⟩, funext fun v => ?_⟩
  rw [← hCb, layerSum, ← hCu, natChainOf, sum_image Finset.equivBitIndices.injective.injOn, level]
  refine (sum_subset (subset_vertexFinset hf) fun m _ hm => ?_).symm.trans
    (sum_congr rfl fun m hm => ?_)
  · simp [w, hm]
  · simp [w, hm]

theorem exists_level_eq_one (w : (boundaryDual s a 0).Space) : ∃ v < n + 2, level w v = 1 := by
  have h := isNatChain_support w
  obtain ⟨hm, -⟩ := dualCell_spec h.2.2 h.nonempty_chain
  obtain ⟨v, hv⟩ := (h.2.1 _ hm).2
  exact ⟨v, mem_range.1 ((h.2.1 _ hm).1.1 hv), (level_eq_one_iff w).2 hv⟩

/-- The differences of the levels determine the point, even up to a positive factor. -/
theorem eq_of_level_sub_eq {w w' : (boundaryDual s a 0).Space} {r : ℝ} (hr : 0 < r)
    (h : ∀ v v' : Fin (n + 2), level w v - level w v' = r * (level w' v - level w' v')) :
    w = w' := by
  obtain ⟨v, hv, hv1⟩ := exists_level_eq_one w
  obtain ⟨u, hu, hu0⟩ := exists_level_eq_zero w
  obtain ⟨v', hv', hv1'⟩ := exists_level_eq_one w'
  obtain ⟨u', hu', hu0'⟩ := exists_level_eq_zero w'
  have h1 := h ⟨v, hv⟩ ⟨u, hu⟩
  have h2 := h ⟨v', hv'⟩ ⟨u', hu'⟩
  simp only [hv1, hu0, hv1', hu0'] at h1 h2
  have hr1 : r = 1 := by
    nlinarith [level_le_one w v', level_nonneg w u', level_le_one w' v, level_nonneg w' u]
  subst hr1
  refine level_injective fun i hi => ?_
  have h3 := h ⟨i, hi⟩ ⟨v, hv⟩
  have h4 := h ⟨v, hv⟩ ⟨v', hv'⟩
  have h5 := h ⟨u, hu⟩ ⟨v', hv'⟩
  simp only [hv1, hv1', hu0] at h3 h4 h5
  linarith [level_le_one w v', level_le_one w' v]

/-- **The dual of the boundary of a simplex is a sphere.** A homeomorphism of the realisation with
the unit sphere carries the differences of the levels to those of the linear functions that the
vertices of a simplex give, up to a positive factor. -/
theorem exists_homeomorph_level {p : Fin (n + 2) → Euc (n + 1)} (hp : AffineIndependent ℝ p) :
    ∃ h : (boundaryDual s a 0).Space ≃ₜ UnitSphere n, ∀ w, ∃ r > 0, ∀ v v' : Fin (n + 2),
      ⟪p v, (h w : Euc (n + 1))⟫_ℝ - ⟪p v', (h w : Euc (n + 1))⟫_ℝ =
        r * (level w v - level w v') := by
  have hT0 : (signedDiff 1 p).det ≠ 0 := by
    rw [det_signedDiff, one_pow, sign_one, one_mul]
    exact (PL.det_simplexFrame_ne_zero_iff _ p).2 hp
  let B := (signedDiff 1 p).toContinuousLinearEquivOfDetNeZero hT0
  have hB (y) (i : Fin (n + 1)) : B y i = ⟪p i.succ, y⟫_ℝ - ⟪p 0, y⟫_ℝ :=
    (signedDiff_apply y i).trans (by rw [sign_one, one_mul])
  let F : (boundaryDual s a 0).Space → Euc (n + 1) := fun w =>
    B.symm (WithLp.toLp 2 fun i => level w (i + 1) - level w 0)
  have hF : Continuous F := by
    have := continuous_level (K := boundaryDual s a 0)
    fun_prop
  have hFv (w) (v v' : Fin (n + 2)) : ⟪p v, F w⟫_ℝ - ⟪p v', F w⟫_ℝ = level w v - level w v' := by
    have h (v : Fin (n + 2)) : ⟪p v, F w⟫_ℝ - ⟪p 0, F w⟫_ℝ = level w v - level w 0 := by
      induction v using Fin.cases with
      | zero => simp
      | succ i => rw [← hB, B.apply_symm_apply, Fin.val_succ]
    rw [← sub_sub_sub_cancel_right _ _ ⟪p 0, F w⟫_ℝ, h, h, sub_sub_sub_cancel_right]
  have hF0 (w) : F w ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv1⟩ := exists_level_eq_one w
    obtain ⟨v', hv', hv0⟩ := exists_level_eq_zero w
    have := hFv w ⟨v, hv⟩ ⟨v', hv'⟩
    simp [h0, hv1, hv0] at this
  let h : (boundaryDual s a 0).Space → UnitSphere n := fun w =>
    ⟨‖F w‖⁻¹ • F w, by simp [norm_smul, hF0]⟩
  have hc : Continuous h :=
    ((hF.norm.inv₀ fun w => norm_ne_zero_iff.2 (hF0 w)).smul hF).subtype_mk _
  have hb : Function.Bijective h := by
    constructor
    · intro w w' hw
      have hw' : F w = (‖F w‖ * ‖F w'‖⁻¹) • F w' := by
        have : ‖F w‖⁻¹ • F w = ‖F w'‖⁻¹ • F w' := congrArg Subtype.val hw
        rw [mul_smul, ← this, smul_inv_smul₀ (norm_ne_zero_iff.2 (hF0 w))]
      refine eq_of_level_sub_eq (mul_pos (norm_pos_iff.2 (hF0 w))
        (inv_pos.2 (norm_pos_iff.2 (hF0 w')))) fun v v' => ?_
      have := congrArg (fun z => ⟪p v, z⟫_ℝ - ⟪p v', z⟫_ℝ) hw'
      simpa only [inner_smul_right, ← mul_sub, hFv] using this
    · intro x
      obtain ⟨v, hv⟩ := Finite.exists_max fun v => ⟪p v, (x : Euc (n + 1))⟫_ℝ
      obtain ⟨u, hu⟩ := Finite.exists_min fun v => ⟪p v, (x : Euc (n + 1))⟫_ℝ
      have huv : ⟪p u, (x : Euc (n + 1))⟫_ℝ < ⟪p v, (x : Euc (n + 1))⟫_ℝ := by
        refine (hu v).lt_of_ne fun he => ?_
        have h0 : (x : Euc (n + 1)) = 0 := B.injective (by
          ext i
          rw [hB, map_zero]
          have h1 (w) : ⟪p w, (x : Euc (n + 1))⟫_ℝ = ⟪p u, (x : Euc (n + 1))⟫_ℝ :=
            ((hv w).trans he.ge).antisymm (hu w)
          rw [h1, h1 0, sub_self]
          rfl)
        have := x.2
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
        exact zero_ne_one this
      set m := ⟪p u, (x : Euc (n + 1))⟫_ℝ
      set k := ⟪p v, (x : Euc (n + 1))⟫_ℝ - m with hk
      have hk0 : 0 < k := sub_pos.2 huv
      let c : ℕ → ℝ := fun i =>
        if hi : i < n + 2 then (⟪p ⟨i, hi⟩, (x : Euc (n + 1))⟫_ℝ - m) / k else 0
      have hcv (i : Fin (n + 2)) : c i = (⟪p i, (x : Euc (n + 1))⟫_ℝ - m) / k := dif_pos i.2
      have hc0 (i) : 0 ≤ c i := by
        simp only [c]
        split_ifs with hi
        exacts [div_nonneg (sub_nonneg.2 (hu _)) hk0.le, le_rfl]
      have hc1 (i) : c i ≤ 1 := by
        simp only [c]
        split_ifs with hi
        exacts [(div_le_one hk0).2 (sub_le_sub_right (hv _) _), zero_le_one]
      obtain ⟨w, hw⟩ := exists_level_eq (s := s) (a := a) hc0 hc1 (fun i hi => dif_neg hi.not_gt)
        ⟨u, u.2, by rw [hcv, sub_self, zero_div]⟩ ⟨v, by rw [hcv, div_self hk0.ne']⟩
      have hFx : F w = k⁻¹ • (x : Euc (n + 1)) := B.injective (by
        ext i
        rw [map_smul, PiLp.smul_apply, hB, hB, hFv, hw, hcv, hcv, smul_eq_mul]
        ring)
      refine ⟨w, Subtype.ext ?_⟩
      have hx1 : ‖(x : Euc (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
      change ‖F w‖⁻¹ • F w = x
      rw [hFx, norm_smul, hx1, mul_one, Real.norm_of_nonneg (inv_pos.2 hk0).le, inv_inv,
        smul_inv_smul₀ hk0.ne']
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hb), fun w => ⟨‖F w‖⁻¹,
    inv_pos.2 (norm_pos_iff.2 (hF0 w)), fun v v' => ?_⟩⟩
  change ⟪p v, ‖F w‖⁻¹ • F w⟫_ℝ - ⟪p v', ‖F w‖⁻¹ • F w⟫_ℝ = _
  rw [inner_smul_right, inner_smul_right, ← mul_sub, hFv]

section Sphere

variable {p : Fin (n + 2) → Euc (n + 1)} {w : (boundaryDual s a 0).Space} {x : Euc (n + 1)} {r : ℝ}

/-- The largest linear functions are those of the least face. -/
theorem mem_largest_iff_of_level (hr : 0 < r)
    (h : ∀ v v' : Fin (n + 2), ⟪p v, x⟫_ℝ - ⟪p v', x⟫_ℝ = r * (level w v - level w v'))
    {v : Fin (n + 2)} : v ∈ largest (fun v => ⟪p v, x⟫_ℝ) ↔
      (v : ℕ) ∈ dualCell (natChainOf ((boundaryDual s a 0).support w.1)) := by
  rw [← level_eq_one_iff, mem_largest]
  constructor
  · intro hv
    obtain ⟨u, hu, hu1⟩ := exists_level_eq_one w
    have h1 := h v ⟨u, hu⟩
    have h2 := hv ⟨u, hu⟩
    refine (level_le_one w v).antisymm ?_
    rw [← hu1]
    by_contra hlt
    have := mul_neg_of_pos_of_neg hr (sub_neg.2 (not_le.1 hlt))
    simp only at h1
    linarith
  · intro hv u
    have h1 := h v u
    have := mul_nonneg hr.le (sub_nonneg.2 ((level_le_one w u).trans hv.ge))
    linarith

theorem card_largest_of_level (hr : 0 < r)
    (h : ∀ v v' : Fin (n + 2), ⟪p v, x⟫_ℝ - ⟪p v', x⟫_ℝ = r * (level w v - level w v')) :
    (largest fun v => ⟪p v, x⟫_ℝ).card =
      (dualCell (natChainOf ((boundaryDual s a 0).support w.1))).card := by
  have hw := isNatChain_support w
  obtain ⟨hm, -⟩ := dualCell_spec hw.2.2 hw.nonempty_chain
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext v
  rw [mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_largest_iff_of_level hr h).1 hv
  · intro hv
    exact ⟨⟨v, mem_range.1 ((hw.2.1 _ hm).1.1 hv)⟩, (mem_largest_iff_of_level hr h).2 hv, rfl⟩

/-- The homeomorphism keeps the labels. -/
theorem labelAt_of_level {hp : AffineIndependent ℝ p} {d : UnitSphere n} (hr : 0 < r)
    (h : ∀ v v' : Fin (n + 2), ⟪p v, (d : Euc (n + 1))⟫_ℝ - ⟪p v', (d : Euc (n + 1))⟫_ℝ =
      r * (level w v - level w v')) :
    (boundaryDual s a 0).labelAt w = some ((dualSphere s a hp).label d) := by
  have hc := card_largest_of_level hr h
  have hd := (mem_stratumOf_largestSkeleton (isTransverseAt_inner_sphere hp d).card_largest_le).1
    ((dualSphere s a hp).mem_stratum_dimAt d)
  have hi : (⟨n - ((dualCell (natChainOf ((boundaryDual s a 0).support w.1))).card - 1), by omega⟩ :
      Fin (n + 1)) = ⟨(dualSphere s a hp).dimAt d, Stratification.dimAt_lt _ _⟩ := by
    refine Fin.ext ?_
    have := card_dualCell_of_isNatChain (isNatChain_support w)
    simp only at hd ⊢
    omega
  exact (if_pos (isNatChain_support w)).trans
    (congrArg some (congrArg (fun i => (⟨i, a i⟩ : Σ i, L i)) hi))

/-- The levels of a point inside a top simplex, for the listing of the vertices by its flag. -/
theorem level_perm {u : Finset ℕ} {j c : ℕ} (hu : u.card = j + 1)
    (hw : (boundaryDual s a 0).support w.1 = u) {τ : Equiv.Perm (Fin (n + 2))}
    (hτ : ∀ (t : Fin (j + 1)) (i : Fin (n + 2)),
      (τ i : ℕ) ∈ Finset.equivBitIndices (u.orderEmbOfFin hu t) ↔ (i : ℕ) < c + t)
    (i : Fin (n + 2)) :
    level w (τ i) =
      ∑ t : Fin (j + 1), if (i : ℕ) < c + t then w.1 (u.orderEmbOfFin hu t) else 0 := by
  have h1 : level w (τ i) = ∑ m ∈ u, if (τ i : ℕ) ∈ Finset.equivBitIndices m then w.1 m else 0 := by
    rw [← hw, support, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : w.1 m = 0 <;> simp [hm]
  rw [h1]
  conv_lhs => rw [← map_orderEmbOfFin_univ u hu]
  rw [sum_map]
  exact sum_congr rfl fun t _ => if_congr (hτ t i) rfl rfl

end Sphere

end DefectTQFT.StratifiedComplex

end
