/-
Prolonging a straight neighbourhood in which a surface consists of parallel planes.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow

/-!
# Prolonging a straight neighbourhood

Let a segment cross a surface at each common point, and let the surface consist of parallel planes
near the last part of the segment.  Then the segment has a neighbourhood with coordinates in which
the surface consists of parallel planes altogether; the given planes are only moved along the axis
and contracted.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_prolongedWindow`: the neighbourhood.
-/

open Set Function Metric Topology Filter FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- An increasing function with values between `a` and `c`, where `0 ≤ c < 1`, may be continued
by the translation which carries `j + 1, …, j + k` to `1, …, k`. -/
theorem exists_prolongation {a b c : ℝ} {j k : ℕ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hk : 1 ≤ k)
    (hkb : k < b) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, 0 < deriv h y)
    (hhI : ∀ y, h y ∈ Ioo a c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ (∀ y, g y ∈ Icc a b) ∧
      (∀ y : ℝ, y ≤ j → g y = h y) ∧ ∀ y ∈ Icc ((j : ℝ) + 1) (j + k), g y = y - j := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨e, he, he', heI, hek⟩ := exists_increasing_embedding 0 (by linarith : (0 : ℝ) < k) hkb
  simp only [zero_sub, zero_add] at heI hek
  have hemono : StrictMono e := strictMono_of_deriv_pos he'
  have hec : ∀ y : ℝ, c ≤ y - j → c ≤ e (y - j) := fun y hy => by
    rw [← hek c ⟨by linarith, by linarith⟩]
    exact hemono.monotone hy
  let χ : ℝ → ℝ := fun y => Real.smoothTransition ((y - j - c) / (1 - c))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)
  have h1c : 0 < 1 - c := by linarith
  have hχm : Monotone χ := fun x y hxy => Real.smoothTransition.monotone <|
    div_le_div_of_nonneg_right (by linarith) h1c.le
  have hχ0 : ∀ y : ℝ, y - j ≤ c → χ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1c.le)
  have hχI : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let g : ℝ → ℝ := fun y => h y + χ y * (e (y - j) - h y)
  have hej : ContDiff ℝ ∞ fun y : ℝ => e (y - j) := he.comp (contDiff_id.sub contDiff_const)
  refine ⟨g, hh.add (hχ.mul (hej.sub hh)), fun y => ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : HasDerivAt g (deriv h y + (deriv χ y * (e (y - j) - h y) +
        χ y * (deriv e (y - j) - deriv h y))) y := by
      refine (hh.differentiable (by simp) y).hasDerivAt.add
        ((hχ.differentiable (by simp) y).hasDerivAt.mul
          (HasDerivAt.sub ?_ (hh.differentiable (by simp) y).hasDerivAt))
      exact (he.differentiable (by simp) (y - j)).hasDerivAt.comp_sub_const y (j : ℝ)
    have h2 : 0 ≤ deriv χ y * (e (y - j) - h y) := by
      rcases lt_or_ge (y - j) c with h3 | h3
      · have h4 : χ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [gt_mem_nhds (show y < c + j by linarith)] with z hz
          exact hχ0 z (by linarith)
        rw [h4.deriv_eq, deriv_const, zero_mul]
      · exact mul_nonneg hχm.deriv_nonneg (by linarith [hec y h3, (hhI y).2])
    rw [h1.deriv]
    obtain ⟨h3, h4⟩ := hχI y
    have h5 := hh' y
    have h6 := he' (y - j)
    nlinarith [mul_nonneg h3 h6.le, mul_nonneg (sub_nonneg.2 h4) h5.le]
  · obtain ⟨h3, h4⟩ := hχI y
    obtain ⟨h5, h6⟩ := hhI y
    rcases lt_or_ge (y - j) c with h7 | h7
    · simp only [g, hχ0 y h7.le, zero_mul, add_zero]
      exact ⟨h5.le, by linarith⟩
    · have h8 := hec y h7
      have h9 := (heI (y - j)).2
      simp only [g]
      constructor <;> nlinarith
  · simp only [g, hχ0 y (by linarith), zero_mul, add_zero]
  · have h1 : χ y = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [le_div_iff₀ h1c]
      linarith [hy.1]
    simp only [g, h1, one_mul, add_sub_cancel]
    exact hek _ ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Prolonging a straight neighbourhood.**  Let a surface cross the segment of the first axis
between `a` and `b` at each common point, and let it consist, near the part from `c` on, of the
parallel planes `1, …, k`.  Then there is a window about the segment in which the surface consists
of `j + k` planes, and which near the last `k` of them is a translation, followed by a contraction
of the planes. -/
theorem exists_prolongedWindow {X D : Set (ℂ × ℝ)} (hX : IsClosed X) (hD : IsOpen D) {a b c : ℝ}
    {k : ℕ} (hac : a < c) (hc : c < 1) (hk : 1 ≤ k) (hkb : k < b)
    (haD : ∀ x ∈ Icc a b, ((x : ℂ), (0 : ℝ)) ∈ D)
    (hon : ∀ x ∈ Icc a b, ((x : ℂ), (0 : ℝ)) ∈ X → CrossesAt X (1, 0) ((x : ℂ), (0 : ℝ)))
    (ha : ((a : ℂ), (0 : ℝ)) ∉ X)
    (hflat : ∀ x ∈ Icc c b, ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), q ∈ X ↔ q ∈ planes k) :
    ∃ (j : ℕ) (δ : ℝ) (f : ℂ × ℝ → ℂ × ℝ), 0 < δ ∧ IsWindow D f ∧ f ⁻¹' X = planes (j + k) ∧
      (∃ φ : ℝ → ℝ, StrictMono φ ∧ (∀ x : ℝ, φ x ∈ Icc a b ∧
        f ((x : ℂ), (0 : ℝ)) = ((φ x : ℂ), (0 : ℝ))) ∧
        ∀ x ∈ Icc a b, ((x : ℂ), (0 : ℝ)) ∈ X → ∃ i : ℕ, 1 ≤ i ∧ i ≤ j + k ∧ φ i = x) ∧
      ∀ q : ℂ × ℝ, q.1.re ∈ Icc (1 : ℝ) k → q.1.im ^ 2 + q.2 ^ 2 ≤ 4 →
        f (q.1 + j, q.2) = ((q.1.re : ℂ) + (δ * q.1.im : ℝ) * Complex.I, δ * q.2) := by
  have hs0 : ∀ x : ℝ, swapAxes (0, x) = ((x : ℂ), (0 : ℝ)) := fun x => by simp [swapAxes_apply]
  have hsc := swapAxes.continuous
  set S : Set (ℂ × ℝ) := swapAxes ⁻¹' X with hS
  have hmem : ∀ x : ℝ, ((0 : ℂ), x) ∈ S ↔ ((x : ℂ), (0 : ℝ)) ∈ X := fun x => by
    rw [hS, mem_preimage, hs0]
  have hoff : ∀ x : ℝ, ((0 : ℂ), x) ∉ S → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∉ S := fun x hx =>
    (hX.preimage hsc).isOpen_compl.mem_nhds hx
  have hon' : ∀ x ∈ Icc a b, ((0 : ℂ), x) ∈ S → CrossesAt S (0, 1) (0, x) := fun x hx hxS => by
    refine CrossesAt.preimage swapAxes.contDiff ?_
    rw [swapAxes.fderiv, hs0 1, hs0 x, Complex.ofReal_one]
    exact hon x hx ((hmem x).1 hxS)
  -- the flat part
  set c' : ℝ := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc one_pos
  have hac' : a < c' := hac.trans_le (le_max_left _ _)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hflat' : ∀ x ∈ Icc c' b, ∀ᶠ q in 𝓝 ((0 : ℂ), x),
      q ∈ S ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ q.2 = i := fun x hx => by
    have h1 := hflat x ⟨(le_max_left _ _).trans hx.1, hx.2⟩
    rw [← hs0] at h1
    filter_upwards [hsc.continuousAt.eventually h1] with q hq
    refine hq.trans ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ⟨i + 1, by omega, by omega, by simpa [swapAxes_apply] using hi⟩
    · rintro ⟨i, h1, h2, h3⟩
      refine ⟨⟨i - 1, by omega⟩, ?_⟩
      push_cast [Nat.cast_sub h1]
      simpa [swapAxes_apply] using h3
  have hflat0 : ∀ x ∈ Icc c' b, ((0 : ℂ), x) ∈ S ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = i := fun x hx =>
    (hflat' x hx).self_of_nhds
  have hc'S : ((0 : ℂ), c') ∉ S := fun h => by
    obtain ⟨i, h1, -, h2⟩ := (hflat0 c' ⟨le_rfl, by linarith⟩).1 h
    have : (1 : ℝ) ≤ i := by exact_mod_cast h1
    linarith
  obtain ⟨j, h, hh, hh', hhI, hhS⟩ := exists_heights hac' (fun x _ => hoff x)
    (fun x hx => hon' x ⟨hx.1, by linarith [hx.2]⟩) (fun h => ha ((hmem a).1 h)) hc'S
  obtain ⟨g, hg, hg', hgI, hgh, hgj⟩ := exists_prolongation (j := j) hc'0 hc'1 hk hkb hh hh' hhI
  have hgi : ∀ i : ℕ, 1 ≤ i → i ≤ k → g (j + i : ℕ) = i := fun i h1 h2 => by
    have h3 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h4 : (i : ℝ) ≤ k := by exact_mod_cast h2
    push_cast
    rw [hgj _ ⟨by linarith, by linarith⟩]
    ring
  have hgi' : ∀ i : ℕ, 1 ≤ i → i ≤ j + k → (i ≤ j ∧ g i = h i ∧ g i < c') ∨
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ i = j + l ∧ g i = l := fun i h1 h2 => by
    rcases le_or_gt i j with h3 | h3
    · have h4 := hgh i (by exact_mod_cast h3)
      exact Or.inl ⟨h3, h4, h4 ▸ (hhI i).2⟩
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h3
      exact Or.inr ⟨l + 1, by omega, by omega, by omega, hgi (l + 1) (by omega) (by omega)⟩
  have hgS : ∀ x ∈ Icc a b, ((0 : ℂ), x) ∈ S ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ j + k ∧ g i = x := by
    intro x hx
    rcases le_or_gt x c' with hxc | hxc
    · rw [hhS x ⟨hx.1, hxc⟩]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, h1, h2, h3⟩
        exact ⟨i, h1, by omega, (hgh i (by exact_mod_cast h2)).trans h3⟩
      · rintro ⟨i, h1, h2, h3⟩
        rcases hgi' i h1 h2 with ⟨h4, h5, -⟩ | ⟨l, h4, -, -, h5⟩
        · exact ⟨i, h1, h4, h5.symm.trans h3⟩
        · have : (1 : ℝ) ≤ l := by exact_mod_cast h4
          linarith
    · rw [hflat0 x ⟨hxc.le, hx.2⟩]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, h1, h2, h3⟩
        exact ⟨j + i, by omega, by omega, (hgi i h1 h2).trans h3.symm⟩
      · rintro ⟨i, h1, h2, h3⟩
        rcases hgi' i h1 h2 with ⟨-, -, h5⟩ | ⟨l, h4, h5, -, h6⟩
        · linarith
        · exact ⟨l, h4, h5, h3.symm.trans h6⟩
  obtain ⟨δ, f, hδ, hf, hfS, hf0, hfδ, hfT⟩ := exists_axisWindow hg hg' hgI (hD.preimage hsc)
    (fun x hx => by rw [mem_preimage, hs0]; exact haD x hx) (fun x _ => hoff x) hon' hgS
  refine ⟨j, δ, swapAxes ∘ f ∘ swapAxes, hδ, ?_, ?_, ⟨g, strictMono_of_deriv_pos hg', fun x =>
    ⟨hgI x, ?_⟩, fun x hx hxX => (hgS x hx).1 ((hmem x).2 hxX)⟩, fun q hq hq4 => ?_⟩
  · exact (ComparisonTheorems.WehrliEmbedded.isWindow_comp hf (hD.preimage hsc)
      swapAxes.contDiff.contDiffOn (LeftInverse.injective swapAxes_swapAxes).injOn
      (fun x _ => by
        rw [swapAxes.fderiv]
        exact bijective_iff_has_inverse.2 ⟨_, swapAxes_swapAxes, swapAxes_swapAxes⟩)
      fun q hq => hq).comp_of_inverse swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes
        swapAxes_swapAxes
  · ext q
    refine (hfS (swapAxes q)).trans ⟨?_, ?_⟩
    · rintro ⟨i, h1, h2, h3⟩
      refine ⟨⟨i - 1, by omega⟩, ?_⟩
      push_cast [Nat.cast_sub h1]
      simpa [swapAxes_apply] using h3
    · rintro ⟨i, hi⟩
      exact ⟨i + 1, by omega, by omega, by simpa [swapAxes_apply] using hi⟩
  · have h1 : swapAxes ((x : ℂ), (0 : ℝ)) = (0, x) := by simp [swapAxes_apply]
    rw [comp_apply, comp_apply, h1, hf0, hs0]
  · set p : ℂ × ℝ := swapAxes (q.1 + j, q.2) with hp
    have hp' : p = ((q.2 : ℂ) + q.1.im * Complex.I, q.1.re + j) := by simp [hp, swapAxes_apply]
    have h1 : ‖p.1‖ ≤ 2 := by
      rw [hp', Complex.norm_add_mul_I]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have h2 : (f p).2 = q.1.re := by
      rw [hfT p fun i h3 h4 h5 => ?_, hp', hgj _ ⟨by linarith [hq.1], by linarith [hq.2]⟩]
      · ring
      rw [hp', abs_lt] at h5
      simp only at h5
      rcases hgi' i h3 h4 with ⟨h6, -⟩ | ⟨l, h6, h7, -, h8⟩
      · have : (i : ℝ) ≤ j := by exact_mod_cast h6
        linarith [hq.1]
      · have h9 : (1 : ℝ) ≤ l := by exact_mod_cast h6
        have h10 : (l : ℝ) ≤ k := by exact_mod_cast h7
        rw [h8]
        filter_upwards [hflat' l ⟨by linarith, by linarith⟩,
          continuousAt_snd.eventually (Ioo_mem_nhds (show (l : ℝ) - 1 < l by linarith)
            (show (l : ℝ) < l + 1 by linarith))] with y hy hyl
        refine hy.trans ⟨?_, fun h => ⟨l, h6, h7, h⟩⟩
        rintro ⟨i', -, -, h11⟩
        rw [h11] at hyl ⊢
        have h12 : l < i' + 1 := by exact_mod_cast (by linarith [hyl.1] : (l : ℝ) < i' + 1)
        have h13 : i' < l + 1 := by exact_mod_cast hyl.2
        exact_mod_cast (by omega : i' = l)
    have h3 : (f p).1.im = δ * q.1.im := by rw [hfδ _ h1, hp']; simp
    have h4 : (f p).1.re = δ * q.2 := by rw [hfδ _ h1, hp']; simp
    show swapAxes (f p) = _
    rw [swapAxes_apply, h2, h3, h4]

end RefinedNotions.EmbeddedLocal
