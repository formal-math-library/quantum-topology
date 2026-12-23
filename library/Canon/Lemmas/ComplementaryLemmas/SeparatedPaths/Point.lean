import Canon.Lemmas.ComplementaryLemmas.SeparatedPaths.Cubic

/-!
# Z-paths of a cubic function on a line

Over a point a Z-path is one flow-line. For `w³/3 - w²/2` the flow-lines from the maximum `0` lead
to the points `w ≤ 1` other than `0`, and the inverse flow-lines to the minimum `1` come from the
points `0 ≤ w` other than `1`.
-/

open Set Bundle Manifold
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

variable {f ξ : LineBundle Unit → ℝ} {h : Unit → ℝ} {η : (b : Unit) → TangentSpace 𝓘(ℝ, Unit) b}
  {x y : LineBundle Unit} {c d w : ℝ}

/-- Over a point all segments of a Z-path are vertical, if there are two critical points at most. -/
theorem vertical_eq_true (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (γ : ZPath 𝓘(ℝ, Unit) f ξ h η x y) (i : Fin γ.n) : γ.vertical i = true := by
  by_contra hv
  obtain ⟨hh, hlt, -⟩ := γ.horizontal i (by simpa using hv)
  exact hlt.ne (hh.1.2.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ (LineBundle.ext rfl
    (snd_eq_of_horizontal hf hh ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)))

/-- Over a point a Z-path has one segment. -/
theorem n_eq_one (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (γ : ZPath 𝓘(ℝ, Unit) f ξ h η x y) : γ.n = 1 := by
  have hpos := γ.pos
  by_contra hn
  have := γ.alternate ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  rw [vertical_eq_true hf, vertical_eq_true hf] at this
  exact absurd this (by decide)

/-- Over a point two Z-paths with the same ends are equivalent. -/
theorem equivalent_of_point (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (γ γ' : ZPath 𝓘(ℝ, Unit) f ξ h η x y) : γ.Equivalent γ' := by
  have hn := n_eq_one hf γ
  have hn' := n_eq_one hf γ'
  refine ⟨hn.trans hn'.symm, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  have e := isEmbedding_seg γ ⟨0, hi⟩
  have e' := isEmbedding_seg γ' ⟨0, by omega⟩
  exact reparam_of_injOn (fun z ↦ z.2) e.1 e'.1
    (LineBundle.continuous_snd.comp_continuousOn e.2.1)
    (LineBundle.continuous_snd.comp_continuousOn e'.2.1)
    (fun s hs t ht hst ↦ e.2.2 hs ht (LineBundle.ext rfl hst))
    (fun s hs t ht hst ↦ e'.2.2 hs ht (LineBundle.ext rfl hst))
    (fun s _ t _ hst ↦ LineBundle.ext rfl hst)
    ((γ.start ⟨0, hi⟩ rfl).trans (γ'.start ⟨0, by omega⟩ rfl).symm)
    ((γ.finish ⟨0, hi⟩ (by simp [hn])).trans (γ'.finish ⟨0, by omega⟩ (by simp [hn'])).symm)

/-- The Z-path over a point that consists of a flow-line from `c` to `w`. -/
def pointZPath (hcw : w ≠ c) (hf : f ⟨(), w⟩ ≤ f ⟨(), c⟩) (hξ : ∀ t ∈ Ioo 0 |w - c|,
      ξ ⟨(), c + SignType.sign (w - c) * t⟩ * SignType.sign (w - c) < 0) :
    ZPath 𝓘(ℝ, Unit) f ξ h η ⟨(), c⟩ ⟨(), w⟩ where
  n := 1
  seg _ := fibreSegment () c w
  vertical _ := true
  pos := one_pos
  descending _ := (congrArg f (fibreSegment_hi () c w)).le.trans
    (hf.trans (congrArg f (fibreSegment_lo () c w)).ge)
  start _ _ := fibreSegment_lo () c w
  finish _ _ := fibreSegment_hi () c w
  chain i j hij := by omega
  alternate i j hij := by omega
  flowLine _ _ := ⟨isFlowLine_fibreSegment hξ, fun h ↦ absurd (Fin.val_eq_zero _) h⟩
  horizontal _ hv := absurd hv (by decide)
  single _ _ := abs_pos.2 (sub_ne_zero.2 hcw)

/-- A flow-line that no flow-line from the section `w = d` continues ends before this section. -/
theorem not_crossing {B : Type*} [TopologicalSpace B] {ξ : LineBundle B → ℝ}
    (hd : ∀ σ : PathSegment (LineBundle B), σ.IsFlowLine ξ → ((σ.toFun σ.lo).2 : ℝ) = d →
      σ.lo = σ.hi) {σ : PathSegment (LineBundle B)} (hσ : σ.IsFlowLine ξ)
    (h : d ∈ uIcc ((σ.toFun σ.lo).2 : ℝ) (σ.toFun σ.hi).2) : ((σ.toFun σ.hi).2 : ℝ) = d := by
  obtain ⟨⟨⟨hle, hc, hinj⟩, b, hb⟩, hreg, hder⟩ := hσ
  have hc' : ContinuousOn (fun t ↦ ((σ.toFun t).2 : ℝ)) (uIcc σ.lo σ.hi) := by
    rw [uIcc_of_le hle]
    exact LineBundle.continuous_snd.comp_continuousOn hc
  obtain ⟨t, ht, htd⟩ := intermediate_value_uIcc hc' h
  rw [uIcc_of_le hle] at ht
  have hsub := Icc_subset_Icc_left ht.1 (b := σ.hi)
  rw [← hd ⟨t, σ.hi, σ.toFun⟩ ⟨⟨⟨ht.2, hc.mono hsub, hinj.mono hsub⟩, b, fun s hs ↦ hb s (hsub hs)⟩,
    PathSegment.isRegular_subset ht.1 le_rfl hreg,
    fun s hs ↦ hder s ⟨ht.1.trans_lt hs.1, hs.2⟩⟩ htd]
  exact htd

/-- The flow-lines from the maximum lead to the points `w ≤ 1` other than `0`. -/
theorem nonempty_zPath_cubic (hx : (x.2 : ℝ) = 0) :
    Nonempty (ZPath 𝓘(ℝ, Unit) cubic cubicField h η x y) ↔ (y.2 : ℝ) ≤ 1 ∧ (y.2 : ℝ) ≠ 0 := by
  constructor
  · rintro ⟨γ⟩
    have hf := fun z hz ↦ (mem_fiberwiseCriticalSet_cubic (B := Unit) z).1 hz
    have hn := n_eq_one hf γ
    have hs := γ.start ⟨0, γ.pos⟩ rfl
    have he := γ.finish ⟨0, γ.pos⟩ (by simp [hn])
    have hfl := (γ.flowLine ⟨0, γ.pos⟩ (vertical_eq_true hf γ _)).1
    have hlt := γ.single ⟨0, γ.pos⟩ hn
    constructor
    · by_contra hy
      refine hy ((not_crossing (fun _ ↦ lo_eq_hi_of_minimum) hfl ?_).le.trans' ?_)
      · rw [hs, he, hx]
        exact mem_uIcc.2 (Or.inl ⟨zero_le_one, (not_le.1 hy).le⟩)
      · rw [he]
    · intro hy
      exact hlt.ne (hfl.1.1.2.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ (LineBundle.ext rfl
        (by rw [hs, he, hx, hy])))
  · rintro ⟨h₁, h₂⟩
    obtain ⟨⟨⟩, x⟩ := x
    obtain ⟨⟨⟩, y⟩ := y
    obtain rfl : x = 0 := hx
    exact ⟨pointZPath h₂ (cubic_le () h₁) (cubicField_mul_sign_neg () h₁)⟩

/-- The inverse flow-lines to the minimum come from the points `0 ≤ w` other than `1`. -/
theorem nonempty_zPath_neg_cubic (hx : (x.2 : ℝ) = 1) :
    Nonempty (ZPath 𝓘(ℝ, Unit) (fun x ↦ -cubic x) (fun x ↦ -cubicField x) h η x y) ↔
      0 ≤ (y.2 : ℝ) ∧ (y.2 : ℝ) ≠ 1 := by
  constructor
  · rintro ⟨γ⟩
    have hf := fun z hz ↦ (mem_fiberwiseCriticalSet_cubic (B := Unit) z).1
      ((mem_fiberwiseCriticalSet_neg z).1 hz)
    have hn := n_eq_one hf γ
    have hs := γ.start ⟨0, γ.pos⟩ rfl
    have he := γ.finish ⟨0, γ.pos⟩ (by simp [hn])
    have hfl := (γ.flowLine ⟨0, γ.pos⟩ (vertical_eq_true hf γ _)).1
    have hlt := γ.single ⟨0, γ.pos⟩ hn
    constructor
    · by_contra hy
      refine hy ((not_crossing (fun _ ↦ lo_eq_hi_of_maximum) hfl ?_).ge.trans ?_)
      · rw [hs, he, hx]
        exact mem_uIcc.2 (Or.inr ⟨(not_le.1 hy).le, zero_le_one⟩)
      · rw [he]
    · intro hy
      exact hlt.ne (hfl.1.1.2.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ (LineBundle.ext rfl
        (by rw [hs, he, hx, hy])))
  · rintro ⟨h₁, h₂⟩
    obtain ⟨⟨⟩, x⟩ := x
    obtain ⟨⟨⟩, y⟩ := y
    obtain rfl : x = 1 := hx
    exact ⟨pointZPath h₂ (neg_cubic_le () h₁) (neg_cubicField_mul_sign_neg () h₁)⟩

end ComplementaryLemmas
