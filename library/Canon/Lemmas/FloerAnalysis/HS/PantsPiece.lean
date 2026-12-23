/-
Domains on the pair of pants of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.AxisTest
import Canon.Lemmas.FloerAnalysis.HS.IndicatorValues
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding

/-!
# Domains on the pants

In a disc that holds the thickened pants the cuts of non-zero coefficient are round circles: the
translates of the old and of the kept circle and the slid one.  A lifted domain that is zero near
the three rims and non-negative near the test points of the axis has zero coefficient on all.

## Main results

* `FloerAnalysis.HS.exists_values_of_pants`: the values of the domain on the pants.
* `FloerAnalysis.HS.eq_zero_of_pants_axis`: the test on the axis kills the coefficients.
-/

noncomputable section

open Set Filter Topology Function
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {ψ : ℂ → S} {O W : Set ℂ} {α β κ ι : Type*} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
  {F : κ → CutFamily S ι} {φ : S → ℤ} {N : κ → ι → ℤ} {L : C(S, ℝ)}

/-- **The values on the pants.**  If the listed cuts are round circles of the disc in `W` and the
others of non-zero coefficient miss `W`, then at a point of `W` off the listed circles the domain is
a constant and a sum over the discs that hold the point, with the coefficients of the cuts. -/
theorem exists_values_of_pants
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) (h : BP.IsDisc ψ O)
    (hW : IsOpen W) (hWc : IsPreconnected W) (hWO : W ⊆ O) {s : α ⊕ β ⊕ Unit → κ × ι}
    (hs : Injective s) {l r : α ⊕ β ⊕ Unit → ℝ} (hlr : ∀ c, l c < r c)
    (hcurve : ∀ c, (F (s c).1).curve (s c).2 = ψ '' roundCircle (l c) (r c))
    (hsub : ∀ c, roundCircle (l c) (r c) ⊆ W)
    (hrest : ∀ a i, (a, i) ∉ range s → N a i = 0 ∨ Disjoint ((F a).curve i) (ψ '' W)) :
    ∃ (n : α ⊕ β ⊕ Unit → ℤ) (e : ℤ), (∀ c, n c = 0 ↔ N (s c).1 (s c).2 = 0) ∧
      ∀ z ∈ W, (∀ c, roundForm (l c) (r c) z ≠ 0) → ∀ P : ℤ → Prop,
        (∀ᶠ y in 𝓝 (ψ z), y ∉ ⋃ a, (F a).union → P (φ y)) →
          P (e + ∑ c, n c * if roundForm (l c) (r c) z < 0 then 1 else 0) := by
  obtain ⟨n, e, hn, hval⟩ := exists_sum_indicator_spec hL (h.isOpen_image hW hWO)
    (hWc.image ψ (h.contMDiffOn.continuousOn.mono hWO)) hs
    (g := fun c => insideIndicator ψ O (l c) (r c))
    (fun c => by
      rw [hcurve c, ← inter_eq_left.2 ((hsub c).trans hWO)]
      exact isSideIndicator_insideIndicator h hW hWO (hlr c))
    (fun c => by
      rw [hcurve c, inter_eq_left.2 (image_mono (hsub c)), ← range_roundCurve (hlr c),
        ← range_comp]
      exact isPreconnected_range ((h.contMDiffOn.continuousOn.mono
        ((range_roundCurve (hlr c)).le.trans ((hsub c).trans hWO))).comp_continuous
          (by unfold roundCurve; fun_prop) mem_range_self))
    hrest
  refine ⟨n, e, hn, fun z hz hne P hP => ?_⟩
  have hoff : ∀ c, ψ z ∉ (F (s c).1).curve (s c).2 := by
    intro c hc
    rw [hcurve c] at hc
    obtain ⟨z', hz', he⟩ := hc
    obtain rfl := h.injOn (hWO (hsub c hz')) (hWO hz) he
    exact hne c hz'
  simpa only [insideIndicator_apply h.injOn (hWO hz)] using
    hval _ (mem_image_of_mem ψ hz) hoff P hP

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **The pants.**  Let a combination of discs with real centres, `α` and `β` translates of the
kept and old circle and the last the slid circle, in the position of the plane model, take the
values of a domain off a set `U`.  If these are zero near the rims `x₀`, `x₂`, `x₄` and
non-negative near the test points, all coefficients vanish. -/
theorem eq_zero_of_pants_axis [TopologicalSpace S] {U : Set S} {l r : α ⊕ β ⊕ Unit → ℝ}
    (hlr : ∀ c, l c < r c) {n : α ⊕ β ⊕ Unit → ℤ} {e : ℤ}
    (hval : ∀ z ∈ W, (∀ c, roundForm (l c) (r c) z ≠ 0) → ∀ P : ℤ → Prop,
      (∀ᶠ y in 𝓝 (ψ z), y ∉ U → P (φ y)) →
        P (e + ∑ c, n c * if roundForm (l c) (r c) z < 0 then 1 else 0))
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (hAinj : Injective fun k => l (Sum.inl k))
    (hBinj : Injective fun k => l (Sum.inr (Sum.inl k)))
    (hAord : ∀ k k', l (Sum.inl k) < l (Sum.inl k') → r (Sum.inl k) < r (Sum.inl k'))
    (hBord : ∀ k k', l (Sum.inr (Sum.inl k)) < l (Sum.inr (Sum.inl k')) →
      r (Sum.inr (Sum.inl k)) < r (Sum.inr (Sum.inl k')))
    (hlA : ∀ k, x₃ < l (Sum.inl k) ∧ l (Sum.inl k) < x₄)
    (hrA : ∀ k, x₅ < r (Sum.inl k) ∧ r (Sum.inl k) < x₆)
    (hlB : ∀ k, x₀ < l (Sum.inr (Sum.inl k)) ∧ l (Sum.inr (Sum.inl k)) < x₁)
    (hrB : ∀ k, x₂ < r (Sum.inr (Sum.inl k)) ∧ r (Sum.inr (Sum.inl k)) < x₃)
    (h01 : x₀ < x₁) (h1S : x₁ < l (Sum.inr (Sum.inr ()))) (hS2 : l (Sum.inr (Sum.inr ())) < x₂)
    (h23 : x₂ < x₃) (h34 : x₃ < x₄) (h45 : x₄ ≤ x₅) (h56 : x₅ < x₆)
    (h6S : x₆ < r (Sum.inr (Sum.inr ())))
    (haxis : ∀ x ∈ Icc x₀ x₁ ∪ Icc x₂ x₄ ∪ Icc x₅ x₆, (x : ℂ) ∈ W)
    (hzero : ∀ x ∈ ({x₀, x₂, x₄} : Set ℝ), ∀ᶠ y in 𝓝 (ψ x), y ∉ U → φ y = 0)
    (hpos : ∀ x ∈ Icc x₀ x₁ ∪ Icc x₂ x₄ ∪ Icc x₅ x₆, (∀ c, x ≠ l c ∧ x ≠ r c) →
      ∀ᶠ y in 𝓝 (ψ x), y ∉ U → 0 ≤ φ y) :
    ∀ c, n c = 0 := by
  set V : ℝ → ℤ := fun x => e + ∑ c, n c * if l c < x ∧ x < r c then 1 else 0 with hV
  -- a property near a point of the axis off the ends holds of the value there
  have hat : ∀ x : ℝ, (x : ℂ) ∈ W → (∀ c, x ≠ l c ∧ x ≠ r c) → ∀ P : ℤ → Prop,
      (∀ᶠ y in 𝓝 (ψ x), y ∉ U → P (φ y)) → P (V x) := by
    intro x hxW hne P hP
    have hform : ∀ c, roundForm (l c) (r c) (x : ℂ) = (x - l c) * (x - r c) := fun c => by
      rw [roundForm_eq]; simp
    have hoff : ∀ c, roundForm (l c) (r c) (x : ℂ) ≠ 0 := fun c => by
      rw [hform]
      exact mul_ne_zero (sub_ne_zero.2 (hne c).1) (sub_ne_zero.2 (hne c).2)
    have hiff : ∀ c, roundForm (l c) (r c) (x : ℂ) < 0 ↔ l c < x ∧ x < r c := fun c => by
      rw [hform, mul_neg_iff]
      refine ⟨?_, fun h' => Or.inl ⟨sub_pos.2 h'.1, sub_neg.2 h'.2⟩⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨sub_pos.1 h1, sub_neg.1 h2⟩
      · linarith [hlr c]
    simpa only [if_congr (hiff _) rfl rfl] using hval _ hxW hoff P hP
  have hsum : ∀ x, V x = e + (diameterSum (fun k => n (Sum.inl k)) (fun k => l (Sum.inl k))
      (fun k => r (Sum.inl k)) x + diameterSum (fun k => n (Sum.inr (Sum.inl k)))
      (fun k => l (Sum.inr (Sum.inl k))) (fun k => r (Sum.inr (Sum.inl k))) x +
      if l (Sum.inr (Sum.inr ())) < x ∧ x < r (Sum.inr (Sum.inr ())) then
        n (Sum.inr (Sum.inr ())) else 0) := fun x => by
    simp [hV, diameterSum, Fintype.sum_sum_type, mul_ite, add_assoc]
  have hends : ∀ x, (∀ k, x ≠ l (Sum.inl k) ∧ x ≠ r (Sum.inl k)) →
      (∀ k, x ≠ l (Sum.inr (Sum.inl k)) ∧ x ≠ r (Sum.inr (Sum.inl k))) →
      x ≠ l (Sum.inr (Sum.inr ())) → x ≠ r (Sum.inr (Sum.inr ())) → ∀ c, x ≠ l c ∧ x ≠ r c := by
    rintro x hA hB hl hr (k | k | ⟨⟩)
    exacts [hA k, hB k, ⟨hl, hr⟩]
  have hneA : ∀ x, x ≤ x₃ ∨ x₄ ≤ x ∧ x ≤ x₅ →
      ∀ k, x ≠ l (Sum.inl k) ∧ x ≠ r (Sum.inl k) := by
    intro x hx k
    constructor <;> intro e <;> rcases hx with h' | h' <;>
      linarith [(hlA k).1, (hrA k).1, (hlA k).2, (hrA k).2]
  have hneB : ∀ x, x ≤ x₀ ∨ x₁ ≤ x ∧ x ≤ x₂ ∨ x₃ ≤ x →
      ∀ k, x ≠ l (Sum.inr (Sum.inl k)) ∧ x ≠ r (Sum.inr (Sum.inl k)) := by
    intro x hx k
    constructor <;> intro e <;> rcases hx with h' | h' | h' <;>
      linarith [(hlB k).1, (hrB k).1, (hlB k).2, (hrB k).2]
  have hmem₀ : ∀ {x}, x₀ ≤ x → x ≤ x₁ → x ∈ Icc x₀ x₁ ∪ Icc x₂ x₄ ∪ Icc x₅ x₆ :=
    fun h h' => Or.inl (Or.inl ⟨h, h'⟩)
  have hmem₂ : ∀ {x}, x₂ ≤ x → x ≤ x₄ → x ∈ Icc x₀ x₁ ∪ Icc x₂ x₄ ∪ Icc x₅ x₆ :=
    fun h h' => Or.inl (Or.inr ⟨h, h'⟩)
  have e₀ := hends x₀ (hneA _ (Or.inl (by linarith))) (hneB _ (Or.inl le_rfl)) (by linarith)
    (by linarith)
  have e₁ := hends x₁ (hneA _ (Or.inl (by linarith))) (hneB _ (Or.inr (Or.inl ⟨le_rfl, by
    linarith⟩))) (by linarith) (by linarith)
  have e₂ := hends x₂ (hneA _ (Or.inl h23.le)) (hneB _ (Or.inr (Or.inl ⟨by linarith, le_rfl⟩)))
    (by linarith) (by linarith)
  have e₃ := hends x₃ (hneA _ (Or.inl le_rfl)) (hneB _ (Or.inr (Or.inr le_rfl))) (by linarith)
    (by linarith)
  have e₄ := hends x₄ (hneA _ (Or.inr ⟨le_rfl, h45⟩)) (hneB _ (Or.inr (Or.inr h34.le)))
    (by linarith) (by linarith)
  have hv0 : ∀ x ∈ ({x₀, x₂, x₄} : Set ℝ), (x : ℂ) ∈ W → (∀ c, x ≠ l c ∧ x ≠ r c) → V x = 0 :=
    fun x hx hW' hne => hat x hW' hne (· = 0) (hzero x hx)
  have hv1 : ∀ x ∈ Icc x₀ x₁ ∪ Icc x₂ x₄ ∪ Icc x₅ x₆, (∀ c, x ≠ l c ∧ x ≠ r c) → 0 ≤ V x :=
    fun x hx hne => hat x (haxis x hx) hne (0 ≤ ·) (hpos x hx hne)
  obtain ⟨hA, hB, hm⟩ := eq_zero_of_axis hAinj hBinj hAord hBord hlA hrA hlB hrB h01 h1S hS2 h23
    h34 h45 h56 h6S hsum
    (hv0 x₀ (by simp) (haxis _ (hmem₀ le_rfl h01.le)) e₀)
    (hv0 x₂ (by simp) (haxis _ (hmem₂ le_rfl (h23.trans h34).le)) e₂)
    (hv0 x₄ (by simp) (haxis _ (hmem₂ (h23.trans h34).le le_rfl)) e₄)
    (hv1 x₁ (hmem₀ h01.le le_rfl) e₁) (hv1 x₃ (hmem₂ h23.le h34.le) e₃)
    (fun x hx hA hB => by
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact hv1 x (hmem₀ a.le b.le) (hends x hA hB (by linarith) (by linarith))
      · exact hv1 x (hmem₂ a.le (b.trans h34).le) (hends x hA hB (by linarith) (by linarith))
      · exact hv1 x (hmem₂ (h23.trans a).le b.le) (hends x hA hB (by linarith) (by linarith))
      · exact hv1 x (Or.inr ⟨a.le, b.le⟩) (hends x hA hB (by linarith) (by linarith)))
  intro c
  rcases c with k | k | ⟨⟩
  exacts [hA k, hB k, hm]

end FloerAnalysis.HS
