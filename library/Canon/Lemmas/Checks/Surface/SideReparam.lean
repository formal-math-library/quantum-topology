import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.Order.IntermediateValue

/-!
# New parameters on the sides of an ideal triangle

* `Checks.SideReparam.exists_orderIso`: two parametrisations of one open arc differ by an increasing
  change of parameter, after one of them is reversed if they run in opposite directions.
* `Checks.SideReparam.exists_homeomorph`: increasing changes of parameter on the three sides extend
  to a homeomorphism of the ideal triangle.
-/

open Set Topology Surface

noncomputable section

namespace Checks.SideReparam

/-- An increasing bijection of the open interval extends to the closed one. -/
theorem exists_orderIso_extend {h : ℝ → ℝ} (hmono : StrictMonoOn h (Ioo 0 1))
    (hmaps : MapsTo h (Ioo 0 1) (Ioo 0 1)) (hsurj : SurjOn h (Ioo 0 1) (Ioo 0 1)) :
    ∃ σ : unitInterval ≃o unitInterval, ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      (σ t : ℝ) = h t := by
  classical
  let f : unitInterval → unitInterval := fun t =>
    if ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then ⟨h t, (hmaps ht).1.le, (hmaps ht).2.le⟩ else t
  have hin : ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (f t : ℝ) = h t := fun t ht => by
    simp only [f, dif_pos ht]
  have hout : ∀ t : unitInterval, (t : ℝ) ∉ Ioo (0 : ℝ) 1 → f t = t := fun t ht => dif_neg ht
  have hend : ∀ t : unitInterval, (t : ℝ) ∉ Ioo (0 : ℝ) 1 → (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    intro t ht
    by_contra hne
    push Not at hne
    exact ht ⟨lt_of_le_of_ne t.2.1 (Ne.symm hne.1), lt_of_le_of_ne t.2.2 hne.2⟩
  have hf : StrictMono f := by
    intro s t hst
    have hst' : (s : ℝ) < t := hst
    rw [← Subtype.coe_lt_coe]
    by_cases hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 <;> by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
    · rw [hin s hs, hin t ht]
      exact hmono hs ht hst'
    · rw [hin s hs, hout t ht]
      rcases hend t ht with h0 | h1
      · exact absurd hst' (by rw [h0]; exact not_lt.2 s.2.1)
      · rw [h1]
        exact (hmaps hs).2
    · rw [hout s hs, hin t ht]
      rcases hend s hs with h0 | h1
      · rw [h0]
        exact (hmaps ht).1
      · exact absurd hst' (by rw [h1]; exact not_lt.2 t.2.2)
    · rw [hout s hs, hout t ht]
      exact hst'
  have hfs : Function.Surjective f := by
    intro t
    by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
    · obtain ⟨s, hs, hst⟩ := hsurj ht
      exact ⟨⟨s, hs.1.le, hs.2.le⟩, Subtype.ext ((hin _ hs).trans hst)⟩
    · exact ⟨t, hout t ht⟩
  exact ⟨hf.orderIsoOfSurjective f hfs, fun t ht => hin t ht⟩

/-- **Two parametrisations of an open arc.**  Let `a` and `b` run along the same open arc of a
Hausdorff space, each once, with their ends off it.  Then `b`, or `b` run backwards, is `a` after an
increasing change of parameter. -/
theorem exists_orderIso {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℝ → X}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Ioo 0 1)) (hai : InjOn a (Ioo 0 1))
    (hbi : InjOn b (Ioo 0 1)) (hab : a '' Ioo 0 1 = b '' Ioo 0 1) (h0 : a 0 ∉ a '' Ioo 0 1)
    (h1 : a 1 ∉ a '' Ioo 0 1) :
    ∃ σ : unitInterval ≃o unitInterval,
      (∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → a (σ t) = b t) ∨
        ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → a (σ t) = b (1 - t) := by
  classical
  have hex : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, a u = b t := fun t ht => by
    have : b t ∈ a '' Ioo 0 1 := hab ▸ mem_image_of_mem b ht
    exact this
  let h : ℝ → ℝ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then (hex t ht).choose else 0
  have hh : ∀ t ∈ Ioo (0 : ℝ) 1, h t ∈ Ioo (0 : ℝ) 1 ∧ a (h t) = b t := fun t ht => by
    simp only [h, dif_pos ht]
    exact (hex t ht).choose_spec
  have hsurj : SurjOn h (Ioo 0 1) (Ioo 0 1) := fun u hu => by
    obtain ⟨t, ht, htu⟩ : a u ∈ b '' Ioo 0 1 := hab ▸ mem_image_of_mem a hu
    exact ⟨t, ht, hai (hh t ht).1 hu ((hh t ht).2.trans htu)⟩
  have hinj : InjOn h (Ioo 0 1) := fun s hs t ht hst =>
    hbi hs ht ((hh s hs).2.symm.trans ((congrArg a hst).trans (hh t ht).2))
  have hc : ContinuousOn h (Ioo 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    have hK : IsClosed (a '' (C ∩ Icc 0 1)) :=
      ((isCompact_Icc.inter_left hC).image_of_continuousOn (ha.mono inter_subset_right)).isClosed
    obtain ⟨u, hu, hbu⟩ := continuousOn_iff_isClosed.1 hb _ hK
    refine ⟨u, hu, ?_⟩
    rw [← hbu]
    ext t
    constructor
    · rintro ⟨htC, ht⟩
      exact ⟨⟨h t, ⟨htC, Ioo_subset_Icc_self (hh t ht).1⟩, (hh t ht).2⟩, ht⟩
    · rintro ⟨⟨c, ⟨hcC, hc⟩, hct⟩, ht⟩
      refine ⟨?_, ht⟩
      have hbt : a c ∈ a '' Ioo 0 1 := hct ▸ ⟨h t, hh t ht⟩
      have hc' : c ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hc.1 fun e => ?_, lt_of_le_of_ne hc.2 fun e => ?_⟩
        · exact h0 (by rwa [← e] at hbt)
        · exact h1 (by rwa [e] at hbt)
      have : h t = c := hai (hh t ht).1 hc' ((hh t ht).2.trans hct.symm)
      rw [mem_preimage, this]
      exact hcC
  rcases hc.strictMonoOn_of_injOn_Ioo one_pos hinj with hm | hm
  · obtain ⟨σ, hσ⟩ := exists_orderIso_extend hm (fun t ht => (hh t ht).1) hsurj
    exact ⟨σ, Or.inl fun t ht => by rw [hσ t ht, (hh t ht).2]⟩
  · have hr : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨σ, hσ⟩ := exists_orderIso_extend (h := fun t => h (1 - t))
      (fun s hs t ht hst => hm (hr t ht) (hr s hs) (by linarith)) (fun t ht => (hh _ (hr t ht)).1)
      (fun u hu => by
        obtain ⟨t, ht, htu⟩ := hsurj hu
        exact ⟨1 - t, hr t ht, by simp only [sub_sub_cancel]; exact htu⟩)
    exact ⟨σ, Or.inr fun t ht => by rw [hσ t ht, (hh _ (hr t ht)).2]⟩

/-! ### Sliding the points of a side -/

variable {k : Fin 3} {σ : unitInterval ≃o unitInterval} {x : Fin 3 → ℝ}

/-- The position of a point of the triangle between the vertices `k` and `k + 1`, as seen from the
vertex `k + 2`. -/
def position (k : Fin 3) (x : Fin 3 → ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (x (k + 1) / (1 - x (k + 2)))

/-- The points of the triangle are moved by `σ` on the segments parallel to the side `k`. -/
def slideFun (k : Fin 3) (σ : unitInterval ≃o unitInterval) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if i = k + 2 then x (k + 2) else
    if i = k + 1 then (1 - x (k + 2)) * σ (position k x)
    else (1 - x (k + 2)) * (1 - σ (position k x))

/-- The height over the side is kept. -/
theorem slideFun_add_two : slideFun k σ x (k + 2) = x (k + 2) := if_pos rfl

/-- The new coordinate at the vertex `k + 1`. -/
theorem slideFun_add_one : slideFun k σ x (k + 1) = (1 - x (k + 2)) * σ (position k x) := by
  have : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  simp [slideFun, this]

/-- The new coordinate at the vertex `k`. -/
theorem slideFun_self : slideFun k σ x k = (1 - x (k + 2)) * (1 - σ (position k x)) := by
  have h1 : k ≠ k + 2 := by fin_cases k <;> decide
  have h2 : k ≠ k + 1 := by fin_cases k <;> decide
  simp [slideFun, h1, h2]

/-- The position as a quotient of coordinates. -/
theorem coe_position (hx : x ∈ idealTriangle) :
    (position k x : ℝ) = x (k + 1) / (1 - x (k + 2)) := by
  have hs := idealTriangle_sum hx k
  have h0 := idealTriangle_nonneg hx k
  have h1 := idealTriangle_nonneg hx (k + 1)
  have h2 := idealTriangle_lt_one hx (k + 2)
  rw [position, projIcc_of_mem zero_le_one
    ⟨div_nonneg h1 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩]

/-- The coordinate at the vertex `k + 1` in terms of the position. -/
theorem mul_position (hx : x ∈ idealTriangle) : (1 - x (k + 2)) * position k x = x (k + 1) := by
  rw [coe_position hx, mul_div_cancel₀]
  linarith [idealTriangle_lt_one hx (k + 2)]

/-- An increasing bijection of the interval fixes its end. -/
theorem map_one (σ : unitInterval ≃o unitInterval) : σ 1 = 1 := by
  obtain ⟨u, hu⟩ := σ.surjective 1
  refine le_antisymm unitInterval.le_one' ?_
  conv_lhs => rw [← hu]
  exact σ.monotone unitInterval.le_one'

/-- An increasing bijection of the interval fixes its start. -/
theorem map_zero (σ : unitInterval ≃o unitInterval) : σ 0 = 0 := by
  obtain ⟨u, hu⟩ := σ.surjective 0
  refine le_antisymm ?_ unitInterval.nonneg'
  conv_rhs => rw [← hu]
  exact σ.monotone unitInterval.nonneg'

/-- An increasing bijection keeps the open interval. -/
theorem map_pos_iff (σ : unitInterval ≃o unitInterval) (t : unitInterval) :
    0 < (σ t : ℝ) ↔ 0 < (t : ℝ) := by
  have h : 0 < σ t ↔ 0 < t := by
    conv_lhs => rw [← map_zero σ]
    exact σ.lt_iff_lt
  exact h

/-- An increasing bijection keeps the half-open interval. -/
theorem map_lt_one_iff (σ : unitInterval ≃o unitInterval) (t : unitInterval) :
    (σ t : ℝ) < 1 ↔ (t : ℝ) < 1 := by
  have h : σ t < 1 ↔ t < 1 := by
    conv_lhs => rw [← map_one σ]
    exact σ.lt_iff_lt
  exact h

/-- The three vertices, counted from one of them. -/
theorem eq_cyclic (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by
  fin_cases k <;> fin_cases i <;> decide

/-- Membership in the ideal triangle, with the coordinates counted from one vertex. -/
theorem mem_idealTriangle_of_cyclic (k : Fin 3) (h0 : 0 ≤ x k) (h1 : 0 ≤ x (k + 1))
    (h2 : 0 ≤ x (k + 2)) (hs : x k + x (k + 1) + x (k + 2) = 1) (h0' : x k < 1)
    (h1' : x (k + 1) < 1) (h2' : x (k + 2) < 1) : x ∈ idealTriangle := by
  refine mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · rcases eq_cyclic k i with rfl | rfl | rfl <;> assumption
  · fin_cases k <;> simp at hs <;> linarith
  · rcases eq_cyclic k i with rfl | rfl | rfl
    exacts [h0'.ne, h1'.ne, h2'.ne]

/-- The moved point is a point of the ideal triangle. -/
theorem slideFun_mem (hx : x ∈ idealTriangle) : slideFun k σ x ∈ idealTriangle := by
  have hs := idealTriangle_sum hx k
  have h0 := idealTriangle_nonneg hx k
  have h1 := idealTriangle_nonneg hx (k + 1)
  have h2 := idealTriangle_nonneg hx (k + 2)
  have h0' := idealTriangle_lt_one hx k
  have h1' := idealTriangle_lt_one hx (k + 1)
  have h2' := idealTriangle_lt_one hx (k + 2)
  have hp := mul_position (k := k) hx
  have a0 := (σ (position k x)).2.1
  have a1 := (σ (position k x)).2.2
  have hlt : (1 - x (k + 2)) * (σ (position k x) : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    have e1 : (σ (position k x) : ℝ) = 1 := le_antisymm a1 (by nlinarith)
    have e2 : ¬ (position k x : ℝ) < 1 := fun h => by
      have := (map_lt_one_iff σ _).2 h
      linarith
    have e3 : (position k x : ℝ) = 1 := le_antisymm (position k x).2.2 (not_lt.1 e2)
    rw [e1] at hge
    rw [e3] at hp
    linarith
  have hlt' : (1 - x (k + 2)) * (1 - (σ (position k x) : ℝ)) < 1 := by
    by_contra hge
    push Not at hge
    have e1 : (σ (position k x) : ℝ) = 0 := le_antisymm (by nlinarith) a0
    have e2 : ¬ 0 < (position k x : ℝ) := fun h => by
      have := (map_pos_iff σ _).2 h
      linarith
    have e3 : (position k x : ℝ) = 0 := le_antisymm (not_lt.1 e2) (position k x).2.1
    rw [e1] at hge
    rw [e3] at hp
    linarith
  refine mem_idealTriangle_of_cyclic k ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [slideFun_self, slideFun_add_one, slideFun_add_two]
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) a0
  · exact h2
  · ring
  · exact hlt'
  · exact hlt
  · exact h2'

/-- The position of the moved point. -/
theorem position_slideFun (hx : x ∈ idealTriangle) :
    position k (slideFun k σ x) = σ (position k x) := by
  have h2' := idealTriangle_lt_one hx (k + 2)
  refine Subtype.ext ?_
  rw [coe_position (slideFun_mem hx), slideFun_add_one, slideFun_add_two,
    mul_div_cancel_left₀ _ (by linarith)]

/-- The inverse change of parameter moves the point back. -/
theorem slideFun_symm (hx : x ∈ idealTriangle) : slideFun k σ.symm (slideFun k σ x) = x := by
  have hs := idealTriangle_sum hx k
  have hp := mul_position (k := k) hx
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [slideFun_self, position_slideFun hx, OrderIso.symm_apply_apply, slideFun_add_two]
    linarith
  · rw [slideFun_add_one, position_slideFun hx, OrderIso.symm_apply_apply, slideFun_add_two, hp]
  · rw [slideFun_add_two, slideFun_add_two]

/-- The moved point depends continuously on the point. -/
theorem continuous_slideFun (k : Fin 3) (σ : unitInterval ≃o unitInterval) :
    Continuous fun x : idealTriangle => (⟨slideFun k σ x, slideFun_mem x.2⟩ : idealTriangle) := by
  have hc : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hp : Continuous fun x : idealTriangle => position k x :=
    continuous_projIcc.comp ((hc _).div (continuous_const.sub (hc _)) fun x => by
      have := idealTriangle_lt_one x.2 (k + 2)
      exact (sub_pos.2 this).ne')
  have hσ : Continuous fun x : idealTriangle => (σ (position k x) : ℝ) :=
    continuous_subtype_val.comp (σ.continuous.comp hp)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  unfold slideFun
  split_ifs
  · exact hc _
  · exact (continuous_const.sub (hc _)).mul hσ
  · exact (continuous_const.sub (hc _)).mul (continuous_const.sub hσ)

/-- The homeomorphism of the ideal triangle that moves the points of the side `k` by `σ`. -/
def slide (k : Fin 3) (σ : unitInterval ≃o unitInterval) : idealTriangle ≃ₜ idealTriangle where
  toFun x := ⟨slideFun k σ x, slideFun_mem x.2⟩
  invFun x := ⟨slideFun k σ.symm x, slideFun_mem x.2⟩
  left_inv x := Subtype.ext (slideFun_symm x.2)
  right_inv x := Subtype.ext (slideFun_symm (σ := σ.symm) x.2)
  continuous_toFun := continuous_slideFun k σ
  continuous_invFun := continuous_slideFun k σ.symm

/-- The side `k` is moved by `σ`. -/
theorem slide_side {t : unitInterval} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) = sideAt k t) :
    (slide k σ x : Fin 3 → ℝ) = sideAt k (σ t) := by
  have hp : position k x = t := Subtype.ext (by rw [coe_position x.2, hx]; simp)
  change slideFun k σ x = _
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [slideFun_self, hp, hx]
    simp
  · rw [slideFun_add_one, hp, hx]
    simp
  · rw [slideFun_add_two, hx]
    simp

/-- The other two sides are fixed. -/
theorem slide_fixed {x : idealTriangle} (hx : (x : Fin 3 → ℝ) k = 0 ∨ (x : Fin 3 → ℝ) (k + 1) = 0) :
    slide k σ x = x := by
  have hs := idealTriangle_sum x.2 k
  have hm := mul_position (k := k) x.2
  have h2 := idealTriangle_lt_one x.2 (k + 2)
  have hσ : σ (position k x) = position k x := by
    rcases hx with h | h
    · have : position k x = 1 := Subtype.ext ((coe_position x.2).trans
        ((div_eq_one_iff_eq (by linarith)).2 (by linarith)))
      rw [this, map_one]
    · have : position k x = 0 := Subtype.ext (by rw [coe_position x.2, h, zero_div]; rfl)
      rw [this, map_zero]
  refine Subtype.ext (fin3_ext_cyclic k ?_ ?_ ?_)
  · change slideFun k σ x k = _
    rw [slideFun_self, hσ]
    linarith
  · change slideFun k σ x (k + 1) = _
    rw [slideFun_add_one, hσ, hm]
  · exact slideFun_add_two

/-- **New parameters on the three sides.**  Increasing changes of parameter on the three sides
extend to a homeomorphism of the ideal triangle, which keeps the open triangle. -/
theorem exists_homeomorph (σ : Fin 3 → unitInterval ≃o unitInterval) :
    ∃ θ : idealTriangle ≃ₜ idealTriangle,
      (∀ k (t : unitInterval) (x : idealTriangle), (x : Fin 3 → ℝ) = sideAt k t →
        (θ x : Fin 3 → ℝ) = sideAt k (σ k t)) ∧
      ∀ x : idealTriangle, (∀ i, 0 < (θ x : Fin 3 → ℝ) i) ↔ ∀ i, 0 < (x : Fin 3 → ℝ) i := by
  let θ : idealTriangle ≃ₜ idealTriangle :=
    (slide 0 (σ 0)).trans ((slide 1 (σ 1)).trans (slide 2 (σ 2)))
  have hθ : ∀ k (t : unitInterval) (x : idealTriangle), (x : Fin 3 → ℝ) = sideAt k t →
      (θ x : Fin 3 → ℝ) = sideAt k (σ k t) := by
    intro k t x hx
    have h2 : ∀ {s : ℝ} {y : idealTriangle}, (y : Fin 3 → ℝ) = sideAt k s →
        (y : Fin 3 → ℝ) (k + 2) = 0 := fun h => by rw [h, sideAt_add_two]
    change ((slide 2 (σ 2) (slide 1 (σ 1) (slide 0 (σ 0) x))) : Fin 3 → ℝ) = _
    fin_cases k
    · have e := slide_side (σ := σ 0) hx
      have e2 : ((slide 0 (σ 0) x : idealTriangle) : Fin 3 → ℝ) 2 = 0 := h2 e
      rw [slide_fixed (k := 1) (Or.inr e2), slide_fixed (k := 2) (Or.inl e2)]
      exact e
    · have e2 : (x : Fin 3 → ℝ) 0 = 0 := h2 hx
      rw [slide_fixed (k := 0) (Or.inl e2)]
      have e : (slide 1 (σ 1) x : Fin 3 → ℝ) = sideAt 1 (σ 1 t) := slide_side hx
      have e3 : ((slide 1 (σ 1) x : idealTriangle) : Fin 3 → ℝ) 0 = 0 := h2 e
      rw [slide_fixed (k := 2) (Or.inr e3)]
      exact e
    · have e2 : (x : Fin 3 → ℝ) 1 = 0 := h2 hx
      rw [slide_fixed (k := 0) (Or.inr e2), slide_fixed (k := 1) (Or.inl e2)]
      exact slide_side (σ := σ 2) hx
  refine ⟨θ, hθ, fun x => ⟨fun h i => ?_, fun h i => ?_⟩⟩
  · refine lt_of_le_of_ne (idealTriangle_nonneg x.2 i) fun h0 => ?_
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = k + 2 := ⟨i + 1, by fin_cases i <;> rfl⟩
    have hx := eq_sideAt x.2 h0.symm
    have hk := idealTriangle_pos_of_side x.2 h0.symm
    have := hθ k ⟨x.1 (k + 1), hk.2.le, (idealTriangle_lt_one x.2 _).le⟩ x hx
    have hp := h (k + 2)
    rw [this, sideAt_add_two] at hp
    exact lt_irrefl _ hp
  · refine lt_of_le_of_ne (idealTriangle_nonneg (θ x).2 i) fun h0 => ?_
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = k + 2 := ⟨i + 1, by fin_cases i <;> rfl⟩
    have hx := eq_sideAt (θ x).2 h0.symm
    have hk := idealTriangle_pos_of_side (θ x).2 h0.symm
    let u : unitInterval := ⟨(θ x).1 (k + 1), hk.2.le, (idealTriangle_lt_one (θ x).2 _).le⟩
    have ht : (((σ k).symm u : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨(map_pos_iff _ _).2 hk.2, (map_lt_one_iff _ _).2 (idealTriangle_lt_one (θ x).2 _)⟩
    have e := hθ k ((σ k).symm u) ⟨_, sideAt_mem k ht.1 ht.2⟩ rfl
    rw [OrderIso.apply_symm_apply] at e
    have e' := θ.injective (Subtype.ext (e.trans hx.symm))
    have hp := h (k + 2)
    rw [← e'] at hp
    simp at hp

end Checks.SideReparam

end
