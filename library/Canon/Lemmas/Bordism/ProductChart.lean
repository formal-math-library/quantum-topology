/-
Product structures of bordisms: the cylinder is a product, and a product structure is unique.
-/
import Canon.Bordism.Bicategory
import Canon.Lemmas.Bordism.CylinderCollar

/-!
# Product structures of bordisms

A bordism `S` from `M` to `N` is a product `[0, 1] × M` through a diffeomorphism `c` and a map
`f : M → N` when `c` preserves orientation and carries the collars of the cylinder to the collars
of `S` (`BordismB.IsProduct`).

## Main results

* `BordismB.isProduct_cylinder`: the cylinder over `M` is a product through its own chart.
* `BordismB.IsProduct.chart_eq`, `BordismB.IsProduct.map_eq`: a bordism is a product in at most
  one way.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The point of the half-line whose image under the collar profile is `u`, for `u < 1 / 2`. -/
theorem exists_halfLine_collarProfile {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 / 2) :
    ∃ t : EuclideanHalfSpace 1, u = t.1 0 / (1 + 2 * t.1 0) := by
  refine ⟨Manifold.halfLineMk (collarProfileInv u), ?_⟩
  have hz : (Manifold.halfLineMk (collarProfileInv u)).1 0 = collarProfileInv u := by
    have := collarProfileInv_nonneg h0 h1
    simp [Manifold.halfLineMk, this]
  rw [hz]
  exact (collarProfile_collarProfileInv h1).symm

/-- The cylinder over `M` is the product `[0, 1] × M` through its own chart, with the outgoing
end read through the identity. -/
theorem isProduct_cylinder (M : ClosedOrientedManifold m) :
    IsProduct (cylinder M) id (cylinderDiffeomorph M).symm := by
  refine ⟨Manifold.ModelChange.preserves_equiv _ _ _, fun t x u hu => ?_, fun t x u hu => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((cylinderInCollar M.carrier (t, x)).1 : ℝ) = u
    rw [cylinderInCollar_fst, hu]
    rfl
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((cylinderOutCollar M.carrier (t, x)).1 : ℝ) = u
    rw [cylinderOutCollar_fst, hu]
    rfl

/-- A sequence of heights below `1 / 2` which tends to `1 / 2`. -/
theorem exists_seq_lt_half : ∃ a : ℕ → Icc (0 : ℝ) 1, (∀ n, (a n : ℝ) < 1 / 2) ∧
    Tendsto a atTop (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have hmem : ∀ n : ℕ, (1 / 2 - 1 / (2 * ((n : ℝ) + 1)) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    intro n
    have h1 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    constructor <;> linarith
  refine ⟨fun n => ⟨_, hmem n⟩, fun n => ?_, ?_⟩
  · have h1 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    change (1 / 2 - 1 / (2 * ((n : ℝ) + 1)) : ℝ) < 1 / 2
    linarith
  · rw [tendsto_subtype_rng]
    have h : Tendsto (fun n : ℕ => (1 / 2 - 1 / 2 * (1 / ((n : ℝ) + 1)) : ℝ)) atTop
        (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, sub_zero] at h
    refine h.congr fun n => ?_
    change (1 / 2 - 1 / 2 * (1 / ((n : ℝ) + 1)) : ℝ) = 1 / 2 - 1 / (2 * ((n : ℝ) + 1))
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-- A sequence of heights above `1 / 2` which tends to `1 / 2`. -/
theorem exists_seq_gt_half : ∃ a : ℕ → Icc (0 : ℝ) 1, (∀ n, 1 / 2 < (a n : ℝ)) ∧
    Tendsto a atTop (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have hmem : ∀ n : ℕ, (1 / 2 + 1 / (2 * ((n : ℝ) + 1)) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    intro n
    have h1 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    constructor <;> linarith
  refine ⟨fun n => ⟨_, hmem n⟩, fun n => ?_, ?_⟩
  · have h1 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    change (1 / 2 : ℝ) < 1 / 2 + 1 / (2 * ((n : ℝ) + 1))
    linarith
  · rw [tendsto_subtype_rng]
    have h : Tendsto (fun n : ℕ => (1 / 2 + 1 / 2 * (1 / ((n : ℝ) + 1)) : ℝ)) atTop
        (𝓝 (1 / 2 + 1 / 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    change (1 / 2 + 1 / 2 * (1 / ((n : ℝ) + 1)) : ℝ) = 1 / 2 + 1 / (2 * ((n : ℝ) + 1))
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp

namespace IsProduct

variable {S : BordismB M N} {f f' : M.carrier → N.carrier}
  {c c' : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}

/-- Below height `1 / 2` a product chart is the collar of the incoming end. -/
theorem apply_of_lt (h : IsProduct S f c) {u : Icc (0 : ℝ) 1} (hu : (u : ℝ) < 1 / 2)
    (x : M.carrier) : ∃ t : EuclideanHalfSpace 1, c (u, x) = S.inCollar (t, x) := by
  obtain ⟨t, ht⟩ := exists_halfLine_collarProfile u.2.1 hu
  exact ⟨t, (h.2.1 t x u ht).symm⟩

/-- Above height `1 / 2` a product chart is the collar of the outgoing end. -/
theorem apply_of_gt (h : IsProduct S f c) {u : Icc (0 : ℝ) 1} (hu : 1 / 2 < (u : ℝ))
    (x : M.carrier) :
    ∃ t : EuclideanHalfSpace 1, (u : ℝ) = 1 - t.1 0 / (1 + 2 * t.1 0) ∧
      c (u, x) = S.outCollar (t, f x) := by
  obtain ⟨t, ht⟩ := exists_halfLine_collarProfile (u := 1 - u) (by linarith [u.2.2]) (by linarith)
  exact ⟨t, by linarith, (h.2.2 t x u (by linarith)).symm⟩

/-- Two product charts of a bordism agree below height `1 / 2`. -/
theorem apply_eq_of_lt (h : IsProduct S f c) (h' : IsProduct S f' c') {u : Icc (0 : ℝ) 1}
    (hu : (u : ℝ) < 1 / 2) (x : M.carrier) : c (u, x) = c' (u, x) := by
  obtain ⟨t, ht⟩ := exists_halfLine_collarProfile u.2.1 hu
  rw [← h.2.1 t x u ht, ← h'.2.1 t x u ht]

/-- The map through which the outgoing end of a product is read is injective. -/
theorem injective_map (h : IsProduct S f c) : Function.Injective f := by
  intro x y hxy
  have h1 := h.2.2 (Manifold.halfLineMk 0) x ⟨1, by simp⟩ (by simp [Manifold.halfLineMk])
  have h2 := h.2.2 (Manifold.halfLineMk 0) y ⟨1, by simp⟩ (by simp [Manifold.halfLineMk])
  rw [hxy, h2] at h1
  exact (congrArg Prod.snd (c.injective h1)).symm

/-- Two product charts of a bordism agree at height `1 / 2`. -/
theorem apply_eq_half (h : IsProduct S f c) (h' : IsProduct S f' c') (x : M.carrier) :
    c (⟨1 / 2, by norm_num, by norm_num⟩, x) = c' (⟨1 / 2, by norm_num, by norm_num⟩, x) := by
  obtain ⟨a, ha, hlim⟩ := exists_seq_lt_half
  have h1 : Tendsto (fun n => c (a n, x)) atTop (𝓝 (c (⟨1 / 2, by norm_num, by norm_num⟩, x))) :=
    (c.continuous.tendsto _).comp (hlim.prodMk_nhds tendsto_const_nhds)
  have h2 : Tendsto (fun n => c' (a n, x)) atTop
      (𝓝 (c' (⟨1 / 2, by norm_num, by norm_num⟩, x))) :=
    (c'.continuous.tendsto _).comp (hlim.prodMk_nhds tendsto_const_nhds)
  have h3 : (fun n => c (a n, x)) = fun n => c' (a n, x) :=
    funext fun n => apply_eq_of_lt h h' (ha n) x
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

/-- Two product charts of a bordism agree up to height `1 / 2`. -/
theorem apply_eq_of_le (h : IsProduct S f c) (h' : IsProduct S f' c') {u : Icc (0 : ℝ) 1}
    (hu : (u : ℝ) ≤ 1 / 2) (x : M.carrier) : c (u, x) = c' (u, x) := by
  rcases hu.lt_or_eq with hlt | heq
  · exact apply_eq_of_lt h h' hlt x
  · have : u = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext heq
    rw [this]
    exact apply_eq_half h h' x

/-- Above height `1 / 2` two product charts of a bordism differ by a map of `M` which does not
depend on the height. -/
theorem exists_apply_eq_of_gt (h : IsProduct S f c) (h' : IsProduct S f' c')
    {u : Icc (0 : ℝ) 1} (hu : 1 / 2 < (u : ℝ)) (x : M.carrier) :
    ∃ x' : M.carrier, c (u, x) = c' (u, x') ∧ f x = f' x' := by
  obtain ⟨t, htu, ht⟩ := apply_of_gt h hu x
  obtain ⟨⟨u', x'⟩, hp⟩ : ∃ p, c' p = c (u, x) := c'.surjective _
  rcases le_or_gt (u' : ℝ) (1 / 2) with hle | hgt
  · rw [← apply_eq_of_le h h' hle x'] at hp
    have := congrArg (fun q : Icc (0 : ℝ) 1 × M.carrier => (q.1 : ℝ)) (c.injective hp)
    simp only at this
    linarith
  · obtain ⟨t', htu', ht'⟩ := apply_of_gt h' hgt x'
    rw [ht', ht] at hp
    have hinj := S.injective_outCollar hp
    have h1 : t' = t := congrArg Prod.fst hinj
    have h2 : f' x' = f x := congrArg Prod.snd hinj
    have huu : u' = u := Subtype.ext (by rw [htu', htu, h1])
    subst huu
    exact ⟨x', by rw [ht', ht, h1, h2], h2.symm⟩

/-- A bordism is a product in at most one way: the map through which the outgoing end is read
is determined. -/
theorem map_eq (h : IsProduct S f c) (h' : IsProduct S f' c') : f = f' := by
  funext x
  obtain ⟨a, ha, hlim⟩ := exists_seq_gt_half
  obtain ⟨x', -, hx'⟩ := exists_apply_eq_of_gt h h' (ha 0) x
  have key : ∀ n, c (a n, x) = c' (a n, x') := by
    intro n
    obtain ⟨y, hy, hfy⟩ := exists_apply_eq_of_gt h h' (ha n) x
    have : y = x' := injective_map h' (by rw [← hfy, hx'])
    rw [hy, this]
  have h1 : Tendsto (fun n => c (a n, x)) atTop (𝓝 (c (⟨1 / 2, by norm_num, by norm_num⟩, x))) :=
    (c.continuous.tendsto _).comp (hlim.prodMk_nhds tendsto_const_nhds)
  have h2 : Tendsto (fun n => c' (a n, x')) atTop
      (𝓝 (c' (⟨1 / 2, by norm_num, by norm_num⟩, x'))) :=
    (c'.continuous.tendsto _).comp (hlim.prodMk_nhds tendsto_const_nhds)
  rw [funext key] at h1
  have h3 := tendsto_nhds_unique h1 h2
  rw [← apply_eq_half h h' x'] at h3
  have : x = x' := congrArg Prod.snd (c.injective h3)
  rw [hx', ← this]

/-- A bordism is a product in at most one way: the chart is determined. -/
theorem chart_eq (h : IsProduct S f c) (h' : IsProduct S f' c') : c = c' := by
  have hf : f = f' := map_eq h h'
  subst hf
  ext ⟨u, x⟩
  rcases le_or_gt (u : ℝ) (1 / 2) with hle | hgt
  · exact apply_eq_of_le h h' hle x
  · obtain ⟨x', hx', hfx'⟩ := exists_apply_eq_of_gt h h' hgt x
    rw [hx', injective_map h hfx']

end IsProduct

end BordismB
