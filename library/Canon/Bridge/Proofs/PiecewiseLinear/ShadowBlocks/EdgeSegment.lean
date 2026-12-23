/-
The part of the block of an edge inside the edge.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks

/-!
# The segment in the block of an edge

The part of the block of an edge `{v, w}` inside the edge is the segment between the two centres
of the chains of an end and the edge, the centre of the edge lying between them.  It meets the
block of each end in one of these two points.

## Main results

* `HandleCalculus.lowChains_pair`: the three chains inside an edge.
* `HandleCalculus.chainSet_lowStar`: the point shared with the block of an end.
* `HandleCalculus.exists_segmentChart`: the segment.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {v w : E}

omit [DecidableEq E] in
/-- An inner point of a segment. -/
theorem exists_Ioo_of_mem_openFace_pair [DecidableEq E] {a b x : E} (hab : a ≠ b)
    (hx : x ∈ openFace ({a, b} : Finset E)) : ∃ t ∈ Ioo (0 : ℝ) 1, x = a + t • (b - a) := by
  obtain ⟨l, hl, hl1, rfl⟩ := hx
  rw [Finset.sum_pair hab] at hl1
  have ha := hl a (by simp)
  have hb := hl b (by simp)
  refine ⟨l b, ⟨hb, by linarith⟩, ?_⟩
  rw [Finset.sum_pair hab, show l a = 1 - l b by linarith]
  module

variable (hvw : v ≠ w) (he : ({v, w} : Finset E) ∈ K.faces)

include he

omit hvw in
/-- The two ends of an edge are vertices. -/
theorem singleton_mem_of_pair : ({v} : Finset E) ∈ K.faces ∧ ({w} : Finset E) ∈ K.faces :=
  ⟨K.down_closed he (by simp) (Finset.singleton_nonempty v),
    K.down_closed he (by simp) (Finset.singleton_nonempty w)⟩

include hvw

omit hvw in
/-- The chain of an end and the edge. -/
theorem pair_centre_mem_derived :
    ({c {v, w}, v} : Finset E) ∈ (derived K c hc).faces := by
  have hv := (singleton_mem_of_pair he).1
  refine mem_derived.2 ⟨{{v, w}, {v}}, ⟨by simp [he, hv], fun a ha b hb ↦ ?_⟩,
    Finset.insert_nonempty _ _, by simp [hc.apply_singleton hv]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The centre of an edge is not an end. -/
theorem centre_ne_of_pair (hc : IsCentreMap K c) : c {v, w} ≠ v ∧ c {v, w} ≠ w := by
  obtain ⟨hv, hw⟩ := singleton_mem_of_pair he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := hc.injOn he hv (h.trans (hc.apply_singleton hv).symm)
    exact hvw (Finset.mem_singleton.1 (this ▸ show w ∈ ({v, w} : Finset E) by simp)).symm
  · have := hc.injOn he hw (h.trans (hc.apply_singleton hw).symm)
    exact hvw (Finset.mem_singleton.1 (this ▸ show v ∈ ({v, w} : Finset E) by simp))

/-- The three chains inside an edge. -/
theorem lowChains_pair {r : Finset E} (hr : r ∈ (derived K c hc).faces)
    (hl : r ∈ lowChains K c {v, w}) :
    r = {c {v, w}} ∨ r = {c {v, w}, v} ∨ r = {c {v, w}, w} := by
  obtain ⟨hv, hw⟩ := singleton_mem_of_pair he
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hr
  have hmem : ∀ {z}, z ∈ C.image c → z = c {v, w} ∨ z = v ∨ z = w := fun {z} hz ↦ by
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
    have hsub := hl.2 τ (hC.1 τ hτ) hz
    have hne := K.nonempty_of_mem_faces (hC.1 τ hτ)
    by_cases hv' : v ∈ τ <;> by_cases hw' : w ∈ τ
    · exact .inl (congrArg c (hsub.antisymm (by simp [Finset.insert_subset_iff, hv', hw'])))
    · refine .inr (.inl ?_)
      rw [show τ = {v} from Finset.eq_singleton_iff_unique_mem.2 ⟨hv', fun x hx ↦ by
        rcases Finset.mem_insert.1 (hsub hx) with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h ▸ hx) hw'⟩, hc.apply_singleton hv]
    · refine .inr (.inr ?_)
      rw [show τ = {w} from Finset.eq_singleton_iff_unique_mem.2 ⟨hw', fun x hx ↦ by
        rcases Finset.mem_insert.1 (hsub hx) with h | h
        · exact absurd (h ▸ hx) hv'
        · exact Finset.mem_singleton.1 h⟩, hc.apply_singleton hw]
    · obtain ⟨x, hx⟩ := hne
      rcases Finset.mem_insert.1 (hsub hx) with h | h
      · exact absurd (h ▸ hx) hv'
      · exact absurd (Finset.mem_singleton.1 h ▸ hx) hw'
  have hboth : ¬ (v ∈ C.image c ∧ w ∈ C.image c) := fun ⟨h₁, h₂⟩ ↦ by
    obtain ⟨τ, hτ, hτv⟩ := Finset.mem_image.1 h₁
    obtain ⟨τ', hτ', hτw⟩ := Finset.mem_image.1 h₂
    obtain rfl := hc.injOn (hC.1 τ hτ) hv (hτv.trans (hc.apply_singleton hv).symm)
    obtain rfl := hc.injOn (hC.1 τ' hτ') hw (hτw.trans (hc.apply_singleton hw).symm)
    rcases hC.2 _ hτ _ hτ' with h | h <;> simp at h
    · exact hvw h
    · exact hvw h.symm
  have hp : c {v, w} ∈ C.image c := hl.1
  by_cases hv' : v ∈ C.image c
  · refine .inr (.inl (Finset.Subset.antisymm (fun z hz ↦ ?_) (by simp [Finset.insert_subset_iff, hp, hv'])))
    rcases hmem hz with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd ⟨hv', hz⟩ hboth
  by_cases hw' : w ∈ C.image c
  · refine .inr (.inr (Finset.Subset.antisymm (fun z hz ↦ ?_) (by simp [Finset.insert_subset_iff, hp, hw'])))
    rcases hmem hz with rfl | rfl | rfl
    · simp
    · exact absurd hz hv'
    · simp
  refine .inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun z hz ↦ ?_⟩)
  rcases hmem hz with h | rfl | rfl
  exacts [h, absurd hz hv', absurd hz hw']

/-- The chains inside an edge with an end make one point. -/
theorem chainSet_lowStar (hc₁ : IsCentreMap (derived K c hc) c₁) :
    chainSet (derived K c hc) c₁ {a ∈ lowChains K c {v, w} | v ∈ a} =
      {c₁ {c {v, w}, v}} := by
  have hp := pair_centre_mem_derived (hc := hc) he
  have hlow : ({c {v, w}, v} : Finset E) ∈ lowChains K c {v, w} := by
    refine ⟨by simp, fun τ hτ h ↦ ?_⟩
    rcases Finset.mem_insert.1 h with h | h
    · rw [hc.injOn hτ he h]
    · rw [hc.injOn hτ (singleton_mem_of_pair he).1
        ((Finset.mem_singleton.1 h).trans (hc.apply_singleton (singleton_mem_of_pair he).1).symm)]
      simp
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 ?_)
  · obtain ⟨C, l, hC, hCS, -, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    rw [mem_singleton_iff, Finset.sum_congr rfl fun r hr ↦
      show l r • c₁ r = l r • c₁ {c {v, w}, v} by
        rcases lowChains_pair hvw he (hC.1 r hr) (hCS hr).1 with h | h | h
        · have := (hCS hr).2
          rw [h, Finset.mem_singleton] at this
          exact absurd this.symm (centre_ne_of_pair hvw he hc).1
        · rw [h]
        · have := (hCS hr).2
          rw [h, Finset.mem_insert, Finset.mem_singleton] at this
          exact absurd this (by simp [(centre_ne_of_pair hvw he hc).1.symm, hvw]),
      ← Finset.sum_smul, hl1, one_smul]
  · exact mem_iUnion₂.2 ⟨{{c {v, w}, v}}, ⟨⟨by simp [hp], by simp⟩,
      by
        rw [Finset.coe_singleton, singleton_subset_iff]
        exact ⟨hlow, by simp⟩⟩, by simp⟩

/-- **The segment.**  The part of the block of an edge inside the edge is a segment around the
centre of the edge between the points shared with the blocks of the ends. -/
theorem exists_segmentChart [FiniteDimensional ℝ E] (hc₁ : IsCentreMap (derived K c hc) c₁) :
    ∃ j : ℝ →ᴬ[ℝ] E, j 0 = c₁ {c {v, w}, v} ∧ j 1 = c₁ {c {v, w}, w} ∧
      (∃ t₀ ∈ Ioo (0 : ℝ) 1, j t₀ = c {v, w}) ∧
      IsPiecewiseAffineBijOn j (Icc (0 : ℝ) 1)
        (chainSet (derived K c hc) c₁ (lowChains K c {v, w})) := by
  obtain ⟨hv, hw⟩ := singleton_mem_of_pair he
  have hev := pair_centre_mem_derived (hc := hc) he
  have hew : ({c {v, w}, w} : Finset E) ∈ (derived K c hc).faces := by
    have he' : ({w, v} : Finset E) ∈ K.faces := Finset.pair_comm v w ▸ he
    have := pair_centre_mem_derived (hc := hc) he'
    rwa [Finset.pair_comm w v] at this
  obtain ⟨hpv, hpw⟩ := centre_ne_of_pair hvw he hc
  obtain ⟨α, hα, hpα⟩ := exists_Ioo_of_mem_openFace_pair hvw (hc _ he)
  obtain ⟨s, hs, has⟩ := exists_Ioo_of_mem_openFace_pair (b := v) hpv (hc₁ _ hev)
  obtain ⟨u, hu, hau⟩ := exists_Ioo_of_mem_openFace_pair (b := w) hpw (hc₁ _ hew)
  set A := α * (1 - s)
  set B := α + u * (1 - α)
  have hav : c₁ {c {v, w}, v} = v + A • (w - v) := by rw [has, hpα]; module
  have haw : c₁ {c {v, w}, w} = v + B • (w - v) := by rw [hau, hpα]; module
  have hAB : A < α ∧ α < B := ⟨by simp only [A]; nlinarith [hs.1, hs.2, hα.1],
    by simp only [B]; nlinarith [mul_pos hu.1 (sub_pos.2 hα.2)]⟩
  let j : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ ℝ (v + A • (w - v)) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight ((B - A) • (w - v))).toContinuousAffineMap
  have hj : ∀ t, j t = v + (A + t * (B - A)) • (w - v) := fun t ↦ by
    simp [j, smul_smul]
    module
  have hline : ∀ a b θ, j a + θ • (j b - j a) = j (a + θ * (b - a)) := fun a b θ ↦ by
    simp only [hj]
    module
  set t₀ := (α - A) / (B - A)
  have hBA : 0 < B - A := by linarith
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hBA, (div_lt_one hBA).2 (by linarith)⟩
  have hj0 : j 0 = c₁ {c {v, w}, v} := by rw [hj, hav]; simp
  have hj1 : j 1 = c₁ {c {v, w}, w} := by rw [hj, haw]; simp
  have hjt : j t₀ = c {v, w} := by
    rw [hj, hpα, show t₀ * (B - A) = α - A from div_mul_cancel₀ _ hBA.ne', add_sub_cancel]
  refine ⟨j, hj0, hj1, ⟨t₀, ht₀, hjt⟩,
    isPiecewiseAffineOn_continuousAffineMap j _, fun t ht ↦ ?_, fun a _ b _ h ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hsingle : ({c {v, w}} : Finset E) ∈ (derived K c hc).faces :=
      singleton_mem_derived.2 ⟨_, he, rfl⟩
    have hlow : ∀ {z}, z = v ∨ z = w →
        ({c {v, w}, z} : Finset E) ∈ lowChains K c {v, w} := fun {z} hz ↦ by
      have hzK : ({z} : Finset E) ∈ K.faces := hz.elim (· ▸ hv) (· ▸ hw)
      refine ⟨by simp, fun τ hτ h ↦ ?_⟩
      rcases Finset.mem_insert.1 h with h | h
      · rw [hc.injOn hτ he h]
      · rw [hc.injOn hτ hzK ((Finset.mem_singleton.1 h).trans (hc.apply_singleton hzK).symm)]
        rcases hz with rfl | rfl <;> simp
    have key : ∀ z, (z = v ∨ z = w) → ({c {v, w}, z} : Finset E) ∈ (derived K c hc).faces →
        segment ℝ (c {v, w}) (c₁ {c {v, w}, z}) ⊆
          chainSet (derived K c hc) c₁ (lowChains K c {v, w}) := fun z hz hzf x hx ↦ by
      refine mem_iUnion₂.2 ⟨{{c {v, w}}, {c {v, w}, z}}, ⟨⟨by simp [hsingle, hzf],
        fun a ha b hb ↦ ?_⟩, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
      · intro r hr
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr) with rfl | h
        · exact singleton_mem_lowChains hc he
        · rw [Finset.mem_singleton.1 h]; exact hlow hz
      · rw [Finset.image_insert, Finset.image_singleton, hc₁.apply_singleton hsingle]
        rw [Finset.coe_pair, convexHull_pair]
        exact hx
    rcases le_total t t₀ with h | h
    · refine key v (.inl rfl) hev ?_
      rw [← hj0, ← hjt, segment_eq_image']
      refine ⟨1 - t / t₀, ⟨sub_nonneg.2 ((div_le_one ht₀.1).2 h),
        sub_le_self _ (div_nonneg ht.1 ht₀.1.le)⟩, ?_⟩
      have : t / t₀ * t₀ = t := div_mul_cancel₀ _ ht₀.1.ne'
      show j t₀ + _ • (_ - j t₀) = j t
      rw [hline]
      exact congrArg j (by linarith)
    · refine key w (.inr rfl) hew ?_
      rw [← hj1, ← hjt, segment_eq_image']
      have h0 : 0 < 1 - t₀ := by linarith [ht₀.2]
      refine ⟨(t - t₀) / (1 - t₀), ⟨div_nonneg (by linarith) h0.le,
        (div_le_one h0).2 (by linarith [ht.2])⟩, ?_⟩
      have : (t - t₀) / (1 - t₀) * (1 - t₀) = t - t₀ := div_mul_cancel₀ _ h0.ne'
      show j t₀ + _ • (_ - j t₀) = j t
      rw [hline]
      exact congrArg j (by linarith)
  · rw [hj, hj, add_left_cancel_iff] at h
    have := smul_left_injective ℝ (sub_ne_zero.2 (Ne.symm hvw)) h
    exact mul_right_cancel₀ hBA.ne' (by linarith)
  · obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
    refine convexHull_min ?_ ((convex_Icc (0 : ℝ) 1).affine_image (j : ℝ →ᵃ[ℝ] E)) hxC
    rw [Finset.coe_image]
    rintro _ ⟨r, hr, rfl⟩
    rcases lowChains_pair hvw he (hC.1 r hr) (hCS hr) with rfl | rfl | rfl
    · rw [hc₁.apply_singleton (hC.1 _ hr)]
      exact ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, hjt⟩
    · exact ⟨0, by simp, hj0⟩
    · exact ⟨1, by simp, hj1⟩

end HandleCalculus
