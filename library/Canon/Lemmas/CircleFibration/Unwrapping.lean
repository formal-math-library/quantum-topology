/-
A locally trivial map to the circle is the mapping torus of a homeomorphism of its fibre.
-/
import Canon.Lemmas.CircleFibration.Defs
import Canon.Lemmas.Topology.CircleBundleFibre
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Unwrapping a locally trivial map to the circle

Let `f : N → S¹` be locally trivial.  Its fibre product with `Circle.exp : ℝ → S¹` is a bundle
over the line, hence trivial, and the trivialisation can be chosen so that the shift of the line
by `2π` acts on the fibre by one homeomorphism, the monodromy: `f` is a mapping torus.

## Main results

* `Topology.CircleBundle.continuous_of_forall_continuousOn_preimage_Icc`: a map that is
  continuous over each of the intervals `[a + k c, a + (k + 1) c]` of a real coordinate is
  continuous.
* `Topology.CircleBundle.exists_isTransport_exp`: over one period the pullback of `f` along
  `Circle.exp` is trivial, by maps that are the identity at the beginning of the period.
* `Topology.CircleBundle.exists_isUnwrapping`: a locally trivial map to the circle has an
  unwrapping (`Topology.CircleBundle.IsUnwrapping`).
-/

open Set Bundle Topology Real

namespace Topology.CircleBundle

section Pasting

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The intervals `[a + k c, a + (k + 1) c]`, for `k` an integer and `c > 0`, form a locally
finite family of subsets of the line. -/
theorem locallyFinite_Icc_add_int_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    LocallyFinite fun k : ℤ => Icc (a + k * c) (a + (k + 1) * c) := by
  intro x
  refine ⟨Ioo (x - c) (x + c), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (Set.finite_Icc (⌊(x - a) / c⌋ - 2) (⌊(x - a) / c⌋ + 2)).subset ?_
  rintro k ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩
  have hm : (x - a) / c * c = x - a := div_mul_cancel₀ _ hc.ne'
  have h1 : (k : ℝ) < (x - a) / c + 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hc.le
    nlinarith
  have h2 : (x - a) / c - 2 < (k : ℝ) := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hc.le
    nlinarith
  have h3 := Int.floor_le ((x - a) / c)
  have h4 := Int.lt_floor_add_one ((x - a) / c)
  have h5 : ((⌊(x - a) / c⌋ - 2 : ℤ) : ℝ) < k := by push_cast; linarith
  have h6 : (k : ℝ) < ((⌊(x - a) / c⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  exact ⟨(Int.cast_lt.1 h5).le, (Int.cast_lt.1 h6).le⟩

/-- A map is continuous if, for a continuous real coordinate `q` and a period `c > 0`, it
agrees over each interval `[a + k c, a + (k + 1) c]` of the coordinate with a map that is
continuous over that interval. -/
theorem continuous_of_forall_continuousOn_preimage_Icc {q : X → ℝ} (hq : Continuous q) (a : ℝ)
    {c : ℝ} (hc : 0 < c) {G : X → Y} (g : ℤ → X → Y)
    (hg : ∀ k : ℤ, ContinuousOn (g k) (q ⁻¹' Icc (a + k * c) (a + (k + 1) * c)))
    (hG : ∀ (k : ℤ) (x : X), q x ∈ Icc (a + k * c) (a + (k + 1) * c) → G x = g k x) :
    Continuous G := by
  refine ((locallyFinite_Icc_add_int_mul a hc).preimage_continuous hq).continuous ?_
    (fun k => isClosed_Icc.preimage hq) fun k => (hg k).congr fun x hx => hG k x hx
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌊(q x - a) / c⌋, ?_⟩
  have hm : (q x - a) / c * c = q x - a := div_mul_cancel₀ _ hc.ne'
  have h3 := mul_le_mul_of_nonneg_right (Int.floor_le ((q x - a) / c)) hc.le
  have h4 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((q x - a) / c)) hc
  exact ⟨by linarith, by linarith⟩

end Pasting

variable {N : Type*} [TopologicalSpace N] (f : C(N, Circle))

/-- Over one period `[r₀, r₀ + 2π]`, where `r₀ = arg (f x₀)`, the pullback of a locally trivial
map `f : N → S¹` along `Circle.exp` is trivial with fibre `f⁻¹(f x₀)`, by maps `A` and `B` that
are the identity of that fibre at `r₀`. -/
theorem exists_isTransport_exp
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) :
    ∃ (A : N × ℝ → ↥(f ⁻¹' {f x₀})) (B : ↥(f ⁻¹' {f x₀}) × ℝ → N),
      IsTransport f (fun t => Circle.exp t) (Complex.arg (f x₀ : ℂ))
        (Complex.arg (f x₀ : ℂ) + 2 * Real.pi) A B ∧
      (∀ y : ↥(f ⁻¹' {f x₀}), A (y, Complex.arg (f x₀ : ℂ)) = y) ∧
      ∀ y : ↥(f ⁻¹' {f x₀}), B (y, Complex.arg (f x₀ : ℂ)) = y := by
  have hexp : Circle.exp (Complex.arg (f x₀ : ℂ)) = f x₀ := Circle.exp_arg (f x₀)
  have hf' : ∀ w : Circle, ∃ e : Trivialization (f ⁻¹' {f x₀}) f, w ∈ e.baseSet := fun w => by
    obtain ⟨e, he⟩ := hf w
    obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf w (f x₀)
    exact ⟨e.transFiberHomeomorph g, he⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hi⟩ := exists_isTransport hf' (c := fun t => Circle.exp t)
    Circle.exp.continuous (a := Complex.arg (f x₀ : ℂ))
    (b := Complex.arg (f x₀ : ℂ) + 2 * Real.pi) (by linarith [Real.two_pi_pos])
  set r₀ : ℝ := Complex.arg (f x₀ : ℂ) with hr₀
  have hr₀m : r₀ ∈ Icc r₀ (r₀ + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
  obtain ⟨h1, h2, h3⟩ := hi r₀ hr₀m
  have hy : ∀ y : ↥(f ⁻¹' {f x₀}), f (y : N) = Circle.exp r₀ := fun y => y.2.trans hexp.symm
  have hmem : ∀ z : ↥(f ⁻¹' {f x₀}), Ψ (z, r₀) ∈ f ⁻¹' {f x₀} := fun z => (h1 z).trans hexp
  have hθ : Continuous fun y : ↥(f ⁻¹' {f x₀}) => Φ ((y : N), r₀) :=
    hΦ.comp_continuous (by fun_prop) fun y => ⟨hr₀m, hy y⟩
  refine ⟨fun q => ⟨Ψ (Φ q, r₀), hmem _⟩, fun q => Ψ (Φ ((q.1 : N), r₀), q.2),
    ⟨?_, ?_, fun t ht => ⟨fun y => ?_, fun y => ?_, fun x hx => ?_⟩⟩, fun y => ?_, fun y => ?_⟩
  · rw [IsEmbedding.subtypeVal.continuousOn_iff]
    refine hΨ.comp (hΦ.prodMk continuousOn_const) fun q _ => hr₀m
  · exact hΨ.comp ((hθ.comp continuous_fst).prodMk continuous_snd).continuousOn fun q hq => hq
  · exact (hi t ht).1 _
  · apply Subtype.ext
    change Ψ (Φ (Ψ (Φ ((y : N), r₀), t), t), r₀) = y
    rw [(hi t ht).2.1, h3 _ (hy y)]
  · change Ψ (Φ (Ψ (Φ (x, t), r₀), r₀), t) = x
    rw [h2, (hi t ht).2.2 x hx]
  · exact Subtype.ext (h3 _ (hy y))
  · exact h3 _ (hy y)

/-- **A locally trivial map to the circle is a mapping torus.**  The fibre product of `f` with
`Circle.exp` is trivial over the line, with fibre `f⁻¹(f x₀)`, by a homeomorphism that is the
identity of the fibre over `arg (f x₀)` and that carries the shift `(x, r) ↦ (x, r + 2π)` to
`(r, y) ↦ (r + 2π, h y)` for a homeomorphism `h` of the fibre.  Over the `k`-th period
`[r₀ + 2πk, r₀ + 2π(k + 1)]` the homeomorphism is the trivialisation over the first period
followed by `h ^ k`, and `h` is the transport once around the circle. -/
theorem exists_isUnwrapping
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) :
    ∃ Φ h, IsUnwrapping f x₀ Φ h := by
  obtain ⟨A, B, ⟨hA, hB, hi⟩, hA₀, hB₀⟩ := exists_isTransport_exp f hf x₀
  have hexp : Circle.exp (Complex.arg (f x₀ : ℂ)) = f x₀ := Circle.exp_arg (f x₀)
  set r₀ : ℝ := Complex.arg (f x₀ : ℂ) with hr₀
  have hc : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hper : ∀ (s : ℝ) (k : ℤ), Circle.exp (s - k * (2 * π)) = Circle.exp s := fun s k => by
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  have hr₁m : r₀ + 2 * π ∈ Icc r₀ (r₀ + 2 * π) := ⟨by linarith, le_rfl⟩
  have hexp₁ : Circle.exp (r₀ + 2 * π) = f x₀ := by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, hexp]
  -- the monodromy: the transport once around the circle
  let h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀}) :=
    { toFun := fun y => A ((y : N), r₀ + 2 * π)
      invFun := fun z => ⟨B (z, r₀ + 2 * π), ((hi _ hr₁m).1 z).trans hexp₁⟩
      left_inv := fun y => Subtype.ext ((hi _ hr₁m).2.2 _ (y.2.trans hexp₁.symm))
      right_inv := fun z => (hi _ hr₁m).2.1 z
      continuous_toFun :=
        hA.comp_continuous (by fun_prop) fun y => ⟨hr₁m, y.2.trans hexp₁.symm⟩
      continuous_invFun := (hB.comp_continuous (by fun_prop) fun z => hr₁m).subtype_mk _ }
  have hinv : ∀ (k : ℤ) (y : ↥(f ⁻¹' {f x₀})), (h ^ (-k)) ((h ^ k) y) = y := fun k y => by
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  have hinv' : ∀ (k : ℤ) (y : ↥(f ⁻¹' {f x₀})), (h ^ k) ((h ^ (-k)) y) = y := fun k y => by
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  -- the number of the period that contains a point of the line
  let κ : ℝ → ℤ := fun s => ⌊(s - r₀) / (2 * π)⌋
  have hκ : ∀ s : ℝ, (κ s : ℝ) * (2 * π) ≤ s - r₀ ∧ s - r₀ < (κ s + 1) * (2 * π) := fun s => by
    have hm : (s - r₀) / (2 * π) * (2 * π) = s - r₀ := div_mul_cancel₀ _ hc.ne'
    have h3 := mul_le_mul_of_nonneg_right (Int.floor_le ((s - r₀) / (2 * π))) hc.le
    have h4 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((s - r₀) / (2 * π))) hc
    exact ⟨by linarith, by linarith⟩
  have hκm : ∀ s : ℝ, s - κ s * (2 * π) ∈ Icc r₀ (r₀ + 2 * π) := fun s =>
    ⟨by linarith [(hκ s).1], by linarith [(hκ s).2]⟩
  have hκcase : ∀ (k : ℤ) (s : ℝ), s ∈ Icc (r₀ + k * (2 * π)) (r₀ + (k + 1) * (2 * π)) →
      κ s = k ∨ (s = r₀ + (k + 1) * (2 * π) ∧ κ s = k + 1) := by
    intro k s hs
    rcases hs.2.eq_or_lt with heq | hlt
    · refine Or.inr ⟨heq, ?_⟩
      have h1 : (s - r₀) / (2 * π) = ((k + 1 : ℤ) : ℝ) := by
        rw [heq, div_eq_iff hc.ne']
        push_cast
        ring
      change ⌊(s - r₀) / (2 * π)⌋ = k + 1
      rw [h1, Int.floor_intCast]
    · refine Or.inl (Int.floor_eq_iff.2 ⟨?_, ?_⟩)
      · rw [le_div_iff₀ hc]
        linarith [hs.1]
      · rw [div_lt_iff₀ hc]
        linarith
  have hκadd : ∀ s : ℝ, κ (s + 2 * π) = κ s + 1 := fun s => by
    change ⌊(s + 2 * π - r₀) / (2 * π)⌋ = ⌊(s - r₀) / (2 * π)⌋ + 1
    rw [← Int.floor_add_one]
    congr 1
    field_simp
    ring
  have hκ₀ : κ r₀ = 0 := by simp [κ]
  -- the two maps are continuous: over each period they are given by one formula
  have hcont₁ : Continuous fun p : Unwrapped f =>
      (h ^ κ p.1.2) (A (p.1.1, p.1.2 - κ p.1.2 * (2 * π))) := by
    refine continuous_of_forall_continuousOn_preimage_Icc (q := fun p : Unwrapped f => p.1.2)
      (by fun_prop) r₀ hc (fun k p => (h ^ k) (A (p.1.1, p.1.2 - k * (2 * π)))) (fun k => ?_)
      fun k p hp => ?_
    · refine (h ^ k).continuous.comp_continuousOn (hA.comp
        (by fun_prop : Continuous fun p : Unwrapped f =>
          (p.1.1, p.1.2 - k * (2 * π))).continuousOn fun p hp => ⟨?_, ?_⟩)
      · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
      · exact p.2.trans (hper _ _).symm
    · rcases hκcase k _ hp with hk | ⟨hs, hk⟩
      · simp only [hk]
      · have e1 : p.1.2 - ((k + 1 : ℤ) : ℝ) * (2 * π) = r₀ := by
          rw [hs]
          push_cast
          ring
        have e2 : p.1.2 - k * (2 * π) = r₀ + 2 * π := by
          rw [hs]
          ring
        have hx : p.1.1 ∈ f ⁻¹' {f x₀} := by
          rw [mem_preimage, mem_singleton_iff, p.2, ← hper p.1.2 (k + 1), e1, hexp]
        change (h ^ κ p.1.2) (A (p.1.1, p.1.2 - κ p.1.2 * (2 * π))) =
          (h ^ k) (A (p.1.1, p.1.2 - k * (2 * π)))
        rw [hk, e1, e2, zpow_add_one, Homeomorph.mul_apply]
        exact congrArg _ (congrArg _ (hA₀ ⟨p.1.1, hx⟩))
  have hcont₂ : Continuous fun q : ℝ × ↥(f ⁻¹' {f x₀}) =>
      B ((h ^ (-κ q.1)) q.2, q.1 - κ q.1 * (2 * π)) := by
    refine continuous_of_forall_continuousOn_preimage_Icc
      (q := fun q : ℝ × ↥(f ⁻¹' {f x₀}) => q.1) continuous_fst r₀ hc
      (fun k q => B ((h ^ (-k)) q.2, q.1 - k * (2 * π))) (fun k => ?_) fun k q hq => ?_
    · exact hB.comp (((h ^ (-k)).continuous.comp continuous_snd).prodMk
        (by fun_prop)).continuousOn fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
    · rcases hκcase k _ hq with hk | ⟨hs, hk⟩
      · simp only [hk]
      · have e1 : q.1 - ((k + 1 : ℤ) : ℝ) * (2 * π) = r₀ := by
          rw [hs]
          push_cast
          ring
        have e2 : q.1 - k * (2 * π) = r₀ + 2 * π := by
          rw [hs]
          ring
        have e3 : (h ^ (-k)) q.2 = h ((h ^ (-(k + 1))) q.2) := by
          rw [← Homeomorph.mul_apply, ← zpow_one_add]
          congr 2
          ring
        change B ((h ^ (-κ q.1)) q.2, q.1 - κ q.1 * (2 * π)) =
          B ((h ^ (-k)) q.2, q.1 - k * (2 * π))
        rw [hk, e1, e2, e3, hB₀]
        exact ((hi _ hr₁m).2.2 _ (((h ^ (-(k + 1))) q.2).2.trans hexp₁.symm)).symm
  refine ⟨
    { toFun := fun p => (p.1.2, (h ^ κ p.1.2) (A (p.1.1, p.1.2 - κ p.1.2 * (2 * π))))
      invFun := fun q => ⟨(B ((h ^ (-κ q.1)) q.2, q.1 - κ q.1 * (2 * π)), q.1),
        ((hi _ (hκm q.1)).1 _).trans (hper q.1 (κ q.1))⟩
      left_inv := fun p => ?_
      right_inv := fun q => ?_
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).prodMk hcont₁
      continuous_invFun := (hcont₂.prodMk continuous_fst).subtype_mk _ }, h,
    ⟨fun p => rfl, fun y => ?_, fun p q hx hs => ?_⟩⟩
  · refine Subtype.ext (Prod.ext ?_ rfl)
    change B ((h ^ (-κ p.1.2)) ((h ^ κ p.1.2) (A (p.1.1, p.1.2 - κ p.1.2 * (2 * π)))),
      p.1.2 - κ p.1.2 * (2 * π)) = p.1.1
    rw [hinv]
    exact (hi _ (hκm _)).2.2 _ (p.2.trans (hper _ _).symm)
  · refine Prod.ext rfl ?_
    change (h ^ κ q.1) (A (B ((h ^ (-κ q.1)) q.2, q.1 - κ q.1 * (2 * π)),
      q.1 - κ q.1 * (2 * π))) = q.2
    rw [(hi _ (hκm q.1)).2.1, hinv']
  · change B ((h ^ (-κ r₀)) y, r₀ - κ r₀ * (2 * π)) = y
    rw [hκ₀, neg_zero, zpow_zero, Homeomorph.one_apply, Int.cast_zero, zero_mul, sub_zero]
    exact hB₀ y
  · refine Prod.ext hs ?_
    have e : p.1.2 + 2 * π - ((κ p.1.2 + 1 : ℤ) : ℝ) * (2 * π) =
        p.1.2 - κ p.1.2 * (2 * π) := by
      push_cast
      ring
    change (h ^ κ q.1.2) (A (q.1.1, q.1.2 - κ q.1.2 * (2 * π))) =
      h ((h ^ κ p.1.2) (A (p.1.1, p.1.2 - κ p.1.2 * (2 * π))))
    rw [hx, hs, hκadd, e, add_comm (κ p.1.2) 1, zpow_one_add, Homeomorph.mul_apply]

end Topology.CircleBundle
