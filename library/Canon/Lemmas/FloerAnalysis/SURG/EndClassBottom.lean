/-
No triangle of a small translate runs through a bottom crossing.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles
import Canon.Lemmas.FloerAnalysis.SURG.SegmentJumps

/-!
# The bottom crossings of a small translate

Let a family `c` of graphs in disjoint positive bands about `b` fall through zero in the window
from `t₁` to `t₂` of the band `i`, and let a non-negative triangle domain of `(a, b, c)` vanish at
the four ends of the fibres over `t₁` and `t₂`.  Its jump across `b i` is then at least zero at
`t₁` and at most zero at `t₂`.  The edge along `b` ends on `a`, so it does not start in the window.

## Main results

* `FloerAnalysis.Surgery.not_nonneg_of_bottom`: no such domain starts at a crossing in the window.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsPositiveAt)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S}

/-- **No domain through a bottom crossing.** -/
theorem not_nonneg_of_bottom (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {G : Fin d → ℝ × ℝ → S}
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j)
    (hG : ∀ i, IsBand (G i)) (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0)) {h : Fin d → ℝ → ℝ}
    (hper : ∀ i, Periodic (h i) (2 * π)) (hGc : ∀ i s, c i (Circle.exp s) = G i (s, h i s))
    (hh : ∀ i s, |h i s| < 1) {i : Fin d} (hpos : IsPositiveAt (G i) 0) {t₁ t₂ φ τ : ℝ}
    (hφ : φ ∈ Ico t₁ t₂) (ht : t₂ < t₁ + 2 * π) (hτ : τ < 1) (h₁ : h i t₁ ∈ Ioo 0 τ)
    (h₂ : h i t₂ ∈ Ioo (-τ) 0)
    (hfib : ∀ t ∈ ({t₁, t₂} : Set ℝ), ∀ r ∈ Icc (-τ) τ, G i (t, r) ∉ circleSet a)
    (harc : ∀ s ∈ Icc t₁ t₂, G i (s, 0) ∉ circleSet a)
    {x v z : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a)) {Y : Fin d → S}
    (hY : SymmetricProductSpace.mk Y = v) (hYi : ∃ k, Y k = b i (Circle.exp φ)) {f : S → ℤ}
    (hf : HS.IsTriangleDomain a b c x v z f)
    (hzero : ∀ t ∈ ({t₁, t₂} : Set ℝ), f (G i (t, -τ)) = 0 ∧ f (G i (t, τ)) = 0) :
    ¬ ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u := by
  intro hnn
  classical
  set C := circleSet a ∪ circleSet b ∪ circleSet c with hC
  have hclosed : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → IsClosed (circleSet c') :=
    fun hc' => isClosed_iUnion_of_finite fun k => (isCompact_range (hc'.continuous k)).isClosed
  have hCc : IsClosed C := ((hclosed ha).union (hclosed hb)).union (hclosed hc)
  have hTC : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c = Cᶜ := by
    ext u; simp [hC, not_or]
  have hτ0 : 0 < τ := h₁.1.trans h₁.2
  -- a fibre meets the cores and the graphs once
  have hmeetb : ∀ {k u t r}, |r| < 1 → b k u = G i (t, r) → k = i ∧ r = 0 :=
    fun {k u t r} hr e => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hGb] at e
    obtain rfl := hGd k i (s, 0) (t, r) (by simp) hr e
    exact ⟨rfl, ((hG k).injective (s, 0) (t, r) (by simp) hr e).1.symm⟩
  have hmeetc : ∀ {k u t r}, |r| < 1 → c k u = G i (t, r) → k = i ∧ r = h i t :=
    fun {k u t r} hr e => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hGc] at e
    obtain rfl := hGd k i (s, h k s) (t, r) (hh k s) hr e
    obtain ⟨h2, m, hm⟩ := (hG k).injective (s, h k s) (t, r) (hh k s) hr e
    refine ⟨rfl, ?_⟩
    simp only at h2 hm
    rw [← h2, show s = t + m * (2 * π) by linarith, (hper k).int_mul m t]
  have hI : ∀ {r : ℝ}, r ∈ Icc (-τ) τ → |r| < 1 := fun hr => (abs_le.2 hr).trans_lt hτ
  have hoff : ∀ t ∈ ({t₁, t₂} : Set ℝ), ∀ r ∈ Icc (-τ) τ, r ≠ 0 → r ≠ h i t → G i (t, r) ∉ C := by
    rintro t ht r hr h0 hne ((hA | hB) | hC')
    · exact hfib t ht r hr hA
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hB
      exact h0 (hmeetb (hI hr) hu).2
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hC'
      exact hne (hmeetc (hI hr) hu).2
  -- the jump across the core
  obtain ⟨s, t, hs, ht', hjump⟩ := hf.upper
  set C' := circleSet a ∪ circleSet c ∪ ⋃ k ∈ {k | k ≠ i}, range (b k) with hC'
  have hC'c : IsClosed C' := ((hclosed ha).union (hclosed hc)).union
    ((Set.toFinite _).isClosed_biUnion fun k _ => (isCompact_range (hb.continuous k)).isClosed)
  have hCC' : C ⊆ range (b i) ∪ C' := by
    rintro u ((hA | hB) | hC₁)
    · exact Or.inr (Or.inl (Or.inl hA))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hB
      rcases eq_or_ne k i with rfl | hki
      · exact Or.inl hk
      · exact Or.inr (Or.inr (mem_biUnion hki hk))
    · exact Or.inr (Or.inl (Or.inr hC₁))
  have hnot : ∀ φ' ∈ ({t₁, t₂} : Set ℝ), h i φ' ≠ 0 → G i (φ', 0) ∉ C' := by
    rintro φ' hφ' hne ((hA | hC₁) | hB)
    · exact hfib φ' hφ' 0 ⟨by linarith, hτ0.le⟩ hA
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hC₁
      exact hne (hmeetc (by simp) hu).2.symm
    · obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 hB
      exact hk (hmeetb (by simp) hu).1
  have hparam : ∀ φ' : ℝ, ∀ᶠ r in 𝓝 φ', b i (Circle.exp r) = G i (r, (fun _ : ℝ => (0 : ℝ)) r) :=
    fun φ' => Eventually.of_forall fun r => hGb i r
  have hconst : ∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u := hTC ▸ hf.const
  have hjmp : ∀ φ' ∈ ({t₁, t₂} : Set ℝ), h i φ' ≠ 0 →
      HasJump f (b i) φ' (crossCount φ' (s i) (t i)) := fun φ' hφ' hne =>
    hjump i φ' (by rw [hGb]; exact fun hm => hnot φ' hφ' hne (Or.inl hm))
  have hup : 0 ≤ crossCount t₁ (s i) (t i) := by
    have hj := (hG i).sub_eq_of_segment hpos hCc hconst hb (k := i) (differentiableAt_const (0 : ℝ))
      (hparam t₁) (hjmp t₁ (Or.inl rfl) h₁.1.ne') hC'c hCC' (hnot t₁ (Or.inl rfl) h₁.1.ne')
      (r₁ := -τ) (r₂ := h i t₁ / 2) (by linarith) (by linarith) (by linarith [h₁.1])
      (by linarith [h₁.2]) fun r hr h0 => hoff t₁ (Or.inl rfl) r
        ⟨hr.1, by linarith [hr.2, h₁.1, h₁.2]⟩ h0 (by linarith [hr.2, h₁.1])
    rw [(hzero t₁ (Or.inl rfl)).1, sub_zero] at hj
    rw [← hj]
    refine hnn _ (hTC ▸ ?_)
    exact hoff t₁ (Or.inl rfl) _ ⟨by linarith [h₁.1], by linarith [h₁.1, h₁.2]⟩
      (by linarith [h₁.1]) (by linarith [h₁.1])
  have hdown : crossCount t₂ (s i) (t i) ≤ 0 := by
    have hj := (hG i).sub_eq_of_segment hpos hCc hconst hb (k := i) (differentiableAt_const (0 : ℝ))
      (hparam t₂) (hjmp t₂ (Or.inr rfl) h₂.2.ne) hC'c hCC' (hnot t₂ (Or.inr rfl) h₂.2.ne)
      (r₁ := h i t₂ / 2) (r₂ := τ) (by linarith [h₂.1]) (by linarith [h₂.2]) (by linarith)
      (by linarith) fun r hr h0 => hoff t₂ (Or.inr rfl) r
        ⟨by linarith [hr.1, h₂.1, h₂.2], hr.2⟩ h0 (by linarith [hr.1, h₂.2])
    rw [(hzero t₂ (Or.inr rfl)).2, zero_sub] at hj
    have : 0 ≤ f (G i (t₂, h i t₂ / 2)) := hnn _ (hTC ▸
      hoff t₂ (Or.inr rfl) _ ⟨by linarith [h₂.1, h₂.2], by linarith [h₂.2]⟩
        (by linarith [h₂.2]) (by linarith [h₂.2]))
    omega
  -- the ends of the edge
  have hsw : HS.windowCount t₁ t₂ (s i) = 1 := by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hY.trans hs.symm)
    obtain ⟨k, hk⟩ := hYi
    have e : b (σ.symm k) (Circle.exp (s (σ.symm k))) = b i (Circle.exp φ) := by
      have := congrFun hσ (σ.symm k)
      simp only [comp_apply, Equiv.apply_symm_apply] at this
      exact this.trans hk
    obtain rfl : σ.symm k = i := by
      by_contra hne
      exact disjoint_left.1 (hb.disjoint hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
    rw [HS.windowCount_eq_of_exp_eq (hb.injective _ e)]
    exact HS.windowCount_eq_one ht hφ
  have htw : HS.windowCount t₁ t₂ (t i) = 0 := by
    refine (HS.windowCount_eq_zero_of_forall (hφ.1.trans hφ.2.le) fun r hr he => ?_).1
    obtain ⟨P, hP, hPx⟩ := hx
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hPx.trans ht'.symm)
    refine harc r hr (mem_iUnion.2 ⟨σ i, ?_⟩)
    rw [← hGb, he, show b i (Circle.exp (t i)) = P (σ i) from congrFun hσ i]
    exact hP (σ i)
  have := HS.crossCount_sub_crossCount t₁ t₂ (s i) (t i)
  omega

end FloerAnalysis.Surgery

end
