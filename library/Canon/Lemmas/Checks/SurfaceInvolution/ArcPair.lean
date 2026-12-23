/-
An invariant Jordan curve through two fixed points of an involution of the plane.
-/
import Canon.Lemmas.Topology.ArcInPath
import Canon.Lemmas.Topology.SqrtSection

/-!
# Invariant Jordan curves through two fixed points

Let a path in the plane join two fixed points of an involution `σ` and meet no other fixed point.
The pairs `{z, σ z}` along the path form a path in the orbit space, which is embedded into `ℂ²` by
the sum and the square of the difference. An arc in that path lifts to an arc which meets its image
under `σ` in the two fixed points only, and the two arcs form a Jordan curve on which `σ` acts as
the conjugation on the unit circle.

## Main result

* `Checks.SurfaceInvolution.exists_reflected_curve`
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Checks.SurfaceInvolution

/-- A continuous function on the interval without zeros in the interior and with zeros at both
ends has a continuous square root. -/
theorem exists_sqrt_of_interior {v : I → ℂ} (hv : Continuous v)
    (h0 : ∀ t, v t = 0 ↔ t = 0 ∨ t = 1) : ∃ r : I → ℂ, Continuous r ∧ ∀ t, r t ^ 2 = v t := by
  classical
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := SqrtSection.exists_continuousMap_sq_eq
    (⟨fun t : Ioo (0 : ℝ) 1 => v ⟨t, t.2.1.le, t.2.2.le⟩, by fun_prop⟩ : C(Ioo (0 : ℝ) 1, ℂ))
    fun t h => by
      rcases (h0 _).1 h with h | h
      · exact t.2.1.ne' (congrArg Subtype.val h)
      · exact t.2.2.ne (congrArg Subtype.val h)
  let r : I → ℂ := fun t => if h : (t : ℝ) ∈ Ioo 0 1 then F ⟨t, h⟩ else 0
  have hin : ∀ (t : I) (ht : (t : ℝ) ∈ Ioo 0 1), r t = F ⟨t, ht⟩ := fun t ht => dif_pos ht
  have hend : ∀ t : I, (t : ℝ) ∉ Ioo 0 1 → v t = 0 := fun t ht => (h0 t).2 <| by
    by_contra hne
    rw [not_or] at hne
    exact ht ⟨lt_of_le_of_ne t.2.1 fun h => hne.1 (Subtype.ext h.symm),
      lt_of_le_of_ne t.2.2 fun h => hne.2 (Subtype.ext h)⟩
  have hr : ∀ t, r t ^ 2 = v t := fun t => by
    by_cases ht : (t : ℝ) ∈ Ioo 0 1
    · rw [hin t ht]
      exact hF ⟨t, ht⟩
    · rw [show r t = 0 from dif_neg ht, hend t ht, zero_pow two_ne_zero]
  refine ⟨r, continuous_iff_continuousAt.2 fun t => ?_, hr⟩
  by_cases ht : (t : ℝ) ∈ Ioo 0 1
  · have hU : IsOpen {t : I | (t : ℝ) ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hU.mem_nhds ht)
    refine (F.continuous.comp (by fun_prop : Continuous fun t : {t : I | (t : ℝ) ∈ Ioo 0 1} =>
      (⟨t, t.2⟩ : Ioo (0 : ℝ) 1))).congr fun s => ?_
    exact (hin s.1 s.2).symm
  · have h1 : r t = 0 := dif_neg ht
    rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
    have h2 : ∀ s, ‖r s‖ = √‖v s‖ := fun s => by
      rw [← hr s, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have h3 : Tendsto (fun s => √‖v s‖) (𝓝 t) (𝓝 √‖v t‖) :=
      (Real.continuous_sqrt.comp (continuous_norm.comp hv)).continuousAt
    rw [hend t ht, norm_zero, Real.sqrt_zero] at h3
    exact h3.congr fun s => (h2 s).symm

/-- The two arcs: `β` and its image `β'` meet in the end points only. -/
theorem exists_arc_pair {f : ℂ → ℂ} {a b : ℂ} (hab : a ≠ b) (α : Path a b)
    (hfc : Continuous (f ∘ α)) (hinv : ∀ t, f (f (α t)) = α t) (ha : f a = a) (hb : f b = b)
    (hfree : ∀ t, f (α t) = α t → t = 0 ∨ t = 1) :
    ∃ β β' : I → ℂ, Continuous β ∧ Continuous β' ∧
      (∀ t, f (β t) = β' t ∧ f (β' t) = β t) ∧
      (∀ s t, β s = β t → s = t) ∧ (∀ s t, β s = β' t → s = t ∧ (t = 0 ∨ t = 1)) ∧
      (β 0 = β' 0 ∧ β 1 = β' 1) ∧
      ∀ t, β t ∈ range α ∪ range (f ∘ α) ∧ β' t ∈ range α ∪ range (f ∘ α) := by
  let q : Path ((2 * a, 0) : ℂ × ℂ) (2 * b, 0) :=
    { toFun := fun t => (α t + f (α t), (α t - f (α t)) ^ 2)
      continuous_toFun := (α.continuous.add hfc).prodMk ((α.continuous.sub hfc).pow 2)
      source' := by simp [ha, two_mul]
      target' := by simp [hb, two_mul] }
  obtain ⟨γ, hγi, hγr⟩ := Path.exists_injective_range_subset q (by simpa using hab)
  have hγ : ∀ t, ∃ s, α s + f (α s) = (γ t).1 ∧ (α s - f (α s)) ^ 2 = (γ t).2 := fun t => by
    obtain ⟨s, hs⟩ := hγr (mem_range_self t)
    exact ⟨s, congrArg Prod.fst hs, congrArg Prod.snd hs⟩
  have h0 : ∀ t, (γ t).2 = 0 ↔ t = 0 ∨ t = 1 := fun t => by
    constructor
    · intro h
      obtain ⟨s, h1, h2⟩ := hγ t
      rw [h, sq_eq_zero_iff, sub_eq_zero] at h2
      rcases hfree s h2.symm with rfl | rfl
      · refine .inl (hγi (Prod.ext ?_ ?_))
        · simpa [ha, two_mul] using h1.symm
        · simpa using h
      · refine .inr (hγi (Prod.ext ?_ ?_))
        · simpa [hb, two_mul] using h1.symm
        · simpa using h
    · rintro (rfl | rfl) <;> simp
  obtain ⟨r, hr, hr2⟩ := exists_sqrt_of_interior (v := fun t => (γ t).2)
    (continuous_snd.comp γ.continuous) h0
  -- the two numbers of each pair
  have hpair : ∀ t, ∃ s, (((γ t).1 + r t) / 2 = α s ∧ ((γ t).1 - r t) / 2 = f (α s)) ∨
      (((γ t).1 + r t) / 2 = f (α s) ∧ ((γ t).1 - r t) / 2 = α s) := fun t => by
    obtain ⟨s, h1, h2⟩ := hγ t
    refine ⟨s, ?_⟩
    rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg] at h2
    rcases h2 with h2 | h2
    · exact .inl ⟨by linear_combination -(h1 + h2) / 2, by linear_combination (h2 - h1) / 2⟩
    · exact .inr ⟨by linear_combination (h2 - h1) / 2, by linear_combination -(h1 + h2) / 2⟩
  have hr0 : ∀ t, r t = 0 ↔ t = 0 ∨ t = 1 := fun t => by
    rw [← h0, ← hr2, sq_eq_zero_iff]
  have hswap : ∀ t, f (((γ t).1 + r t) / 2) = ((γ t).1 - r t) / 2 ∧
      f (((γ t).1 - r t) / 2) = ((γ t).1 + r t) / 2 := fun t => by
    obtain ⟨s, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpair t
    · simp only [h1, h2, hinv, and_self]
    · simp only [h1, h2, hinv, and_self]
  have hinj : ∀ s t, (γ s).1 = (γ t).1 → r s ^ 2 = r t ^ 2 → s = t := fun s t h1 h2 =>
    hγi (Prod.ext h1 (by rw [← hr2, ← hr2, h2]))
  refine ⟨fun t => ((γ t).1 + r t) / 2, fun t => ((γ t).1 - r t) / 2,
    ((continuous_fst.comp γ.continuous).add hr).div_const 2,
    ((continuous_fst.comp γ.continuous).sub hr).div_const 2, hswap, fun s t h => ?_,
    fun s t h => ?_, ?_, fun t => ?_⟩
  · have h' := congrArg f h
    simp only [(hswap _).1] at h h'
    exact hinj s t (by linear_combination h + h')
      (by rw [show r s = r t by linear_combination h - h'])
  · have h' := congrArg f h
    simp only [(hswap _).1, (hswap _).2] at h h'
    have h2 : r s = -r t := by linear_combination h - h'
    obtain rfl := hinj s t (by linear_combination h + h') (by rw [h2, neg_sq])
    exact ⟨rfl, (hr0 s).1 (self_eq_neg.1 h2)⟩
  · simp [(hr0 0).2 (.inl rfl), (hr0 1).2 (.inr rfl)]
  · obtain ⟨s, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpair t
    · simp only [h1, h2]
      exact ⟨.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩⟩
    · simp only [h1, h2]
      exact ⟨.inr ⟨s, rfl⟩, .inl ⟨s, rfl⟩⟩

/-- The distance of a point of the circle from `1` along the circle, in half turns. -/
def halfTurns (z : Circle) : I :=
  ⟨Real.arccos (z : ℂ).re / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

theorem continuous_halfTurns : Continuous halfTurns := by
  unfold halfTurns
  fun_prop

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

theorem halfTurns_eq_iff {z w : Circle} : halfTurns z = halfTurns w ↔ (z : ℂ).re = (w : ℂ).re := by
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  rw [Subtype.ext_iff]
  show Real.arccos _ / Real.pi = Real.arccos _ / Real.pi ↔ _
  rw [div_left_inj' Real.pi_ne_zero]
  exact Real.arccos_inj (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

theorem im_eq_zero_iff {z : Circle} : (z : ℂ).im = 0 ↔ halfTurns z = 0 ∨ halfTurns z = 1 := by
  have hz := re_sq_add_im_sq z
  rw [Subtype.ext_iff, Subtype.ext_iff]
  show _ ↔ Real.arccos _ / Real.pi = 0 ∨ Real.arccos _ / Real.pi = 1
  rw [div_eq_zero_iff, or_iff_left Real.pi_ne_zero, div_eq_one_iff_eq Real.pi_ne_zero,
    Real.arccos_eq_zero, Real.arccos_eq_pi]
  constructor
  · intro h
    rw [h] at hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : (z : ℂ).re ^ 2 = 1 ^ 2) with h | h
    · exact .inl h.ge
    · exact .inr h.le
  · rintro (h | h) <;> nlinarith [sq_nonneg (z : ℂ).im]

theorem coe_inv_re_im (z : Circle) :
    ((z⁻¹ : Circle) : ℂ).re = (z : ℂ).re ∧ ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
  rw [Circle.coe_inv_eq_conj]
  exact ⟨Complex.conj_re _, Complex.conj_im _⟩

/-- **Invariant Jordan curves.** Let the path `α` join two fixed points of `f` and meet no other
fixed point. Among the points of the path and their images there is a Jordan curve through the two
fixed points on which `f` acts as the conjugation on the unit circle. -/
theorem exists_reflected_curve {f : ℂ → ℂ} {a b : ℂ} (hab : a ≠ b) (α : Path a b)
    (hfc : Continuous (f ∘ α)) (hinv : ∀ t, f (f (α t)) = α t) (ha : f a = a) (hb : f b = b)
    (hfree : ∀ t, f (α t) = α t → t = 0 ∨ t = 1) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ (∀ z, f (γ z) = γ z⁻¹) ∧
      range γ ⊆ range α ∪ range (f ∘ α) := by
  obtain ⟨β, β', hβ, hβ', hswap, hinj, hmeet, ⟨h0, h1⟩, hr⟩ :=
    exists_arc_pair hab α hfc hinv ha hb hfree
  let γ : Circle → ℂ := fun z => if 0 ≤ (z : ℂ).im then β (halfTurns z) else β' (halfTurns z)
  have hreal : ∀ z : Circle, (z : ℂ).im = 0 → β (halfTurns z) = β' (halfTurns z) := fun z hz => by
    rcases im_eq_zero_iff.1 hz with h | h <;> rw [h]
    exacts [h0, h1]
  have hpos : ∀ z : Circle, 0 ≤ (z : ℂ).im → γ z = β (halfTurns z) := fun z hz => if_pos hz
  have hneg : ∀ z : Circle, (z : ℂ).im ≤ 0 → γ z = β' (halfTurns z) := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hpos z h.ge, hreal z h]
  have hext : ∀ z w : Circle, halfTurns z = halfTurns w → 0 ≤ (z : ℂ).im * (w : ℂ).im → z = w :=
    fun z w h h' => by
      have hre := halfTurns_eq_iff.1 h
      have hz := re_sq_add_im_sq z
      have hw := re_sq_add_im_sq w
      rw [hre] at hz
      refine Circle.ext (Complex.ext hre ?_)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2) with h | h
      · exact h
      · nlinarith
  refine ⟨γ, ?_, fun z w h => ?_, fun z => ?_, ?_⟩
  · exact (hβ.comp continuous_halfTurns).if_le (hβ'.comp continuous_halfTurns) continuous_const
      (Complex.continuous_im.comp continuous_subtype_val) fun z hz => hreal z hz.symm
  · have hzw : ∀ z w : Circle, 0 ≤ (z : ℂ).im → (w : ℂ).im ≤ 0 → γ z = γ w → z = w :=
      fun z w hz hw h => by
        rw [hpos z hz, hneg w hw] at h
        obtain ⟨h1, h2⟩ := hmeet _ _ h
        exact hext z w h1 (by rw [im_eq_zero_iff.2 h2, mul_zero])
    rcases le_total 0 (z : ℂ).im with hz | hz <;> rcases le_total 0 (w : ℂ).im with hw | hw
    · rw [hpos z hz, hpos w hw] at h
      exact hext z w (hinj _ _ h) (mul_nonneg hz hw)
    · exact hzw z w hz hw h
    · exact (hzw w z hw hz h.symm).symm
    · rw [hneg z hz, hneg w hw] at h
      have h' := congrArg f h
      rw [(hswap _).2, (hswap _).2] at h'
      exact hext z w (hinj _ _ h') (mul_nonneg_of_nonpos_of_nonpos hz hw)
  · have hz := coe_inv_re_im z
    have ht : halfTurns z⁻¹ = halfTurns z := halfTurns_eq_iff.2 hz.1
    rcases le_total 0 (z : ℂ).im with h | h
    · rw [hpos z h, hneg z⁻¹ (by linarith), ht, (hswap _).1]
    · rw [hneg z h, hpos z⁻¹ (by linarith), ht, (hswap _).2]
  · rintro _ ⟨z, rfl⟩
    rcases le_total 0 (z : ℂ).im with h | h
    · rw [hpos z h]
      exact (hr _).1
    · rw [hneg z h]
      exact (hr _).2

end Checks.SurfaceInvolution
