/-
Conversions of the collapses of a gap shift into collapses that are the identity from `-2/3` on.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.JunctionTwists
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Conversions of collapses

The passes use collapses that are the identity from `-2/3` on, the flip uses the two collapses of
a gap shift. They differ by diffeomorphisms supported inside the white part, and these can be
chosen to be commutators, so that they have distinguished implementations. Mirrored, such a
commutator lies inside the black part.

## Main definitions

* `FieldTheoryResults.ConformalNets.Conversion`: a commutator that converts a collapse.

## Main results

* `FieldTheoryResults.ConformalNets.Conversion.exists_whiteEmbs`,
  `FieldTheoryResults.ConformalNets.Conversion.exists_blackEmbs`: its diffeomorphisms of the two intervals.
* `FieldTheoryResults.ConformalNets.GapShift.nonempty_leftConversion`,
  `FieldTheoryResults.ConformalNets.GapShift.nonempty_rightConversion`: both collapses have conversions.
-/

open Set ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The step from `0` before `-5/6` to `1` after `-2/3`, as a function. -/
theorem exists_step : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ deriv χ x) ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, x ≤ -(5 / 6) → χ x = 0) ∧
      (∀ x, -(2 / 3) ≤ x → χ x = 1) ∧ ∀ x, deriv χ x ≠ 0 → x ∈ Icc (-(5 / 6) : ℝ) (-(2 / 3)) := by
  refine ⟨fun x => Real.smoothTransition (6 * x + 5),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
    fun x => (Real.smoothTransition.monotone.comp
      (fun a b h => by linarith : Monotone fun x : ℝ => 6 * x + 5)).deriv_nonneg,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun x hx => Real.smoothTransition.one_of_one_le (by linarith), fun x hx => ?_⟩
  by_contra h
  rcases not_and_or.1 h with h | h
  · refine hx (Filter.EventuallyEq.deriv_eq (f₁ := fun x => Real.smoothTransition (6 * x + 5))
      (f := fun _ => (0 : ℝ)) ?_ |>.trans (deriv_const _ _))
    filter_upwards [eventually_lt_nhds (not_le.1 h)] with y hy
      using Real.smoothTransition.zero_of_nonpos (by linarith)
  · refine hx (Filter.EventuallyEq.deriv_eq (f₁ := fun x => Real.smoothTransition (6 * x + 5))
      (f := fun _ => (1 : ℝ)) ?_ |>.trans (deriv_const _ _))
    filter_upwards [eventually_gt_nhds (not_le.1 h)] with y hy
      using Real.smoothTransition.one_of_one_le (by linarith)

/-- Restricted to an interval whose ends it fixes, a diffeomorphism of the line is one of the
interval, fixed near the ends where it is the identity there. -/
theorem exists_intervalEmb {F F' : ℝ → ℝ} (hs : ContDiff ℝ ∞ F) (hd : ∀ x, 0 < deriv F x)
    (hd' : ∀ x, 0 < deriv F' x) (hFF' : ∀ x, F (F' x) = x) (K : Interval) {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ x, x ≤ K.lo + ε ∨ K.hi - ε ≤ x → F x = x) :
    ∃ f : Interval.Emb K K, (∀ x, (f x : ℝ) = F x) ∧ f.IsPreserving ∧ f.range = K.carrier ∧
      ∃ δ > (0 : ℝ), ∀ x : K.carrier,
        (x : ℝ) < K.lo + δ ∨ K.hi - δ < (x : ℝ) → f x = x := by
  have hm := strictMono_of_deriv_pos hd
  have hlo : F K.lo = K.lo := hfix _ (Or.inl (by linarith))
  have hhi : F K.hi = K.hi := hfix _ (Or.inr (by linarith))
  have hmem : ∀ x ∈ K.carrier, F x ∈ K.carrier := fun x hx =>
    ⟨hlo.symm.le.trans (hm.monotone hx.1), (hm.monotone hx.2).trans_eq hhi⟩
  have hm' := strictMono_of_deriv_pos hd'
  refine ⟨Interval.Emb.ofFun F hs (fun x _ => (hd x).ne') hmem, fun _ => rfl, fun x y h => hm h,
    Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hmem x x.2) fun y hy => ?_,
    ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
  have h₁ : F' K.lo = K.lo := hm.injective ((hFF' _).trans hlo.symm)
  have h₂ : F' K.hi = K.hi := hm.injective ((hFF' _).trans hhi.symm)
  exact ⟨⟨F' y, h₁.symm.le.trans (hm'.monotone hy.1), (hm'.monotone hy.2).trans_eq h₂⟩, hFF' y⟩

/-- Supported diffeomorphisms of an interval, two inverse to the other two, as embeddings of the
interval in itself with their commutator. -/
theorem exists_commutatorEmbs (K : Interval) {F G F' G' : ℝ → ℝ}
    (h : ∀ f ∈ [F, G, F', G'], ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
      ∃ ε > (0 : ℝ), ∀ x, x ≤ K.lo + ε ∨ K.hi - ε ≤ x → f x = x)
    (hF : ∀ x, F (F' x) = x ∧ F' (F x) = x) (hG : ∀ x, G (G' x) = x ∧ G' (G x) = x) :
    ∃ a b a' b' : Interval.Emb K K,
      (a.range = K.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : K.carrier,
        (x : ℝ) < K.lo + ε ∨ K.hi - ε < (x : ℝ) → a x = x) ∧
      (b.range = K.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : K.carrier,
        (x : ℝ) < K.lo + ε ∨ K.hi - ε < (x : ℝ) → b x = x) ∧
      a.comp a' = Interval.Emb.id K ∧ b.comp b' = Interval.Emb.id K ∧
      ∀ x : K.carrier, ((((a.comp b).comp a').comp b').toFun x : ℝ) = F (G (F' (G' x))) := by
  obtain ⟨s₁, d₁, ε₁, h₁, f₁⟩ := h F (by simp)
  obtain ⟨s₂, d₂, ε₂, h₂, f₂⟩ := h G (by simp)
  obtain ⟨s₃, d₃, ε₃, h₃, f₃⟩ := h F' (by simp)
  obtain ⟨s₄, d₄, ε₄, h₄, f₄⟩ := h G' (by simp)
  obtain ⟨a, ha, -, har, hafix⟩ := exists_intervalEmb s₁ d₁ d₃ (fun x => (hF x).1) K h₁ f₁
  obtain ⟨b, hb, -, hbr, hbfix⟩ := exists_intervalEmb s₂ d₂ d₄ (fun x => (hG x).1) K h₂ f₂
  obtain ⟨a', ha', -, -, -⟩ := exists_intervalEmb s₃ d₃ d₁ (fun x => (hF x).2) K h₃ f₃
  obtain ⟨b', hb', -, -, -⟩ := exists_intervalEmb s₄ d₄ d₂ (fun x => (hG x).2) K h₄ f₄
  refine ⟨a, b, a', b', ⟨har, hafix⟩, ⟨hbr, hbfix⟩,
    Interval.Emb.ext (funext fun x => Subtype.ext ((ha _).trans ((congrArg F (ha' x)).trans
      (hF x).1))),
    Interval.Emb.ext (funext fun x => Subtype.ext ((hb _).trans ((congrArg G (hb' x)).trans
      (hG x).1))), fun x => ?_⟩
  show ((a (b (a' (b' x)))) : ℝ) = _
  rw [ha, hb, ha', hb']

/-- The mirror image of a supported diffeomorphism is supported in the mirrored interval. -/
theorem mirror_supported {f : ℝ → ℝ} {lo hi : ℝ}
    (h : ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
      ∃ ε > (0 : ℝ), ∀ x, x ≤ lo + ε ∨ hi - ε ≤ x → f x = x) :
    ContDiff ℝ ∞ (fun x => -f (-x)) ∧ (∀ x, 0 < deriv (fun x => -f (-x)) x) ∧
      ∃ ε > (0 : ℝ), ∀ x, x ≤ -hi + ε ∨ -lo - ε ≤ x → -f (-x) = x := by
  obtain ⟨hs, hd, ε, hε, hf⟩ := h
  refine ⟨(hs.comp contDiff_neg).neg, fun x => ?_, ε, hε, fun x hx => ?_⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hd _
  · rw [hf (-x) (hx.elim (fun h => Or.inr (by linarith)) fun h => Or.inl (by linarith)), neg_neg]

/-- Four diffeomorphisms of the line, two inverse to the other two and all fixed outside an
interval inside the white part, whose commutator turns the collapse `φ` into one that is the
identity from `-2/3` on. -/
structure Conversion (φ : ℝ → ℝ) where
  /-- The interval. -/
  K : Interval
  /-- It lies inside the white part. -/
  neg_one_lt : -1 < K.lo
  /-- It lies inside the white part. -/
  hi_lt_zero : K.hi < 0
  /-- The first diffeomorphism. -/
  first : ℝ → ℝ
  /-- The second diffeomorphism. -/
  second : ℝ → ℝ
  /-- The inverse of the first. -/
  firstInv : ℝ → ℝ
  /-- The inverse of the second. -/
  secondInv : ℝ → ℝ
  /-- All four are smooth and increasing, and fixed near and beyond the ends. -/
  supported : ∀ f ∈ [first, second, firstInv, secondInv], ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
    ∃ ε > (0 : ℝ), ∀ x, x ≤ K.lo + ε ∨ K.hi - ε ≤ x → f x = x
  /-- The first has its inverse. -/
  first_inv : ∀ x, first (firstInv x) = x ∧ firstInv (first x) = x
  /-- The second has its inverse. -/
  second_inv : ∀ x, second (secondInv x) = x ∧ secondInv (second x) = x
  /-- The commutator after the collapse is a collapse. -/
  isGapCollapse : IsGapCollapse fun y => first (second (firstInv (secondInv (φ y))))
  /-- It is the identity from `-2/3` on. -/
  collapse_id : ∀ y, -(2 / 3) ≤ y → first (second (firstInv (secondInv (φ y)))) = y

namespace Conversion

variable {φ : ℝ → ℝ} (C : Conversion φ)

/-- The commutator. -/
def fn (x : ℝ) : ℝ := C.first (C.second (C.firstInv (C.secondInv x)))

/-- The converted collapse. -/
def collapse (y : ℝ) : ℝ := C.fn (φ y)

/-- The converted collapse is one. -/
theorem isGapCollapse_collapse : IsGapCollapse C.collapse := C.isGapCollapse

/-- The commutator is smooth and increasing, and fixed outside the interval. -/
theorem fn_supported : ContDiff ℝ ∞ C.fn ∧ (∀ x, 0 < deriv C.fn x) ∧
    ∀ x, x ≤ C.K.lo ∨ C.K.hi ≤ x → C.fn x = x := by
  obtain ⟨s₁, d₁, ε₁, h₁, f₁⟩ := C.supported C.first (by simp)
  obtain ⟨s₂, d₂, ε₂, h₂, f₂⟩ := C.supported C.second (by simp)
  obtain ⟨s₃, d₃, ε₃, h₃, f₃⟩ := C.supported C.firstInv (by simp)
  obtain ⟨s₄, d₄, ε₄, h₄, f₄⟩ := C.supported C.secondInv (by simp)
  refine ⟨s₁.comp (s₂.comp (s₃.comp s₄)), fun x => ?_, fun x hx => ?_⟩
  · have d : HasDerivAt C.fn _ x := (s₁.differentiable (by simp) _).hasDerivAt.comp x
      ((s₂.differentiable (by simp) _).hasDerivAt.comp x
        ((s₃.differentiable (by simp) _).hasDerivAt.comp x
          (s₄.differentiable (by simp) x).hasDerivAt))
    rw [d.deriv]
    exact mul_pos (d₁ _) (mul_pos (d₂ _) (mul_pos (d₃ _) (d₄ _)))
  · show C.first (C.second (C.firstInv (C.secondInv x))) = x
    rw [f₄ x (hx.imp (fun h => by linarith) fun h => by linarith),
      f₃ x (hx.imp (fun h => by linarith) fun h => by linarith),
      f₂ x (hx.imp (fun h => by linarith) fun h => by linarith),
      f₁ x (hx.imp (fun h => by linarith) fun h => by linarith)]

/-- **The commutator inside the white part**, as one of diffeomorphisms of the interval. -/
theorem exists_whiteEmbs : ∃ a b a' b' : Interval.Emb C.K C.K,
    (a.range = C.K.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : C.K.carrier,
      (x : ℝ) < C.K.lo + ε ∨ C.K.hi - ε < (x : ℝ) → a x = x) ∧
    (b.range = C.K.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : C.K.carrier,
      (x : ℝ) < C.K.lo + ε ∨ C.K.hi - ε < (x : ℝ) → b x = x) ∧
    a.comp a' = Interval.Emb.id C.K ∧ b.comp b' = Interval.Emb.id C.K ∧
    ∀ x : C.K.carrier, ((((a.comp b).comp a').comp b').toFun x : ℝ) = C.fn x :=
  exists_commutatorEmbs C.K C.supported C.first_inv C.second_inv

/-- The mirror image of the interval. -/
def mirrorInterval : Interval := ⟨-C.K.hi, -C.K.lo, neg_lt_neg C.K.lt⟩

/-- **The mirrored commutator inside the black part**, as one of diffeomorphisms of the mirrored
interval. -/
theorem exists_blackEmbs : ∃ a b a' b' : Interval.Emb C.mirrorInterval C.mirrorInterval,
    (a.range = C.mirrorInterval.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : C.mirrorInterval.carrier,
      (x : ℝ) < C.mirrorInterval.lo + ε ∨ C.mirrorInterval.hi - ε < (x : ℝ) → a x = x) ∧
    (b.range = C.mirrorInterval.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : C.mirrorInterval.carrier,
      (x : ℝ) < C.mirrorInterval.lo + ε ∨ C.mirrorInterval.hi - ε < (x : ℝ) → b x = x) ∧
    a.comp a' = Interval.Emb.id C.mirrorInterval ∧ b.comp b' = Interval.Emb.id C.mirrorInterval ∧
    ∀ x : C.mirrorInterval.carrier, ((((a.comp b).comp a').comp b').toFun x : ℝ) = -C.fn (-x) := by
  obtain ⟨a, b, a', b', ha, hb, ha', hb', h⟩ := exists_commutatorEmbs C.mirrorInterval
    (F := fun x => -C.first (-x)) (G := fun x => -C.second (-x))
    (F' := fun x => -C.firstInv (-x)) (G' := fun x => -C.secondInv (-x))
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact mirror_supported (C.supported C.first (by simp))
      · exact mirror_supported (C.supported C.second (by simp))
      · exact mirror_supported (C.supported C.firstInv (by simp))
      · exact mirror_supported (C.supported C.secondInv (by simp)))
    (fun x => by simp [C.first_inv]) (fun x => by simp [C.second_inv])
  exact ⟨a, b, a', b', ha, hb, ha', hb', fun x => (h x).trans (by simp [Conversion.fn])⟩

end Conversion

/-- **A collapse that translates near the ends has a conversion.** -/
theorem nonempty_conversion {φ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφd : ∀ x, 0 < deriv φ x) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 12) (hφlo : ∀ y, y ≤ -1 → φ y = y + 2 / 3)
    (hφ₂ : ∀ y, -(2 * δ) ≤ y → φ y = y) : Nonempty (Conversion φ) := by
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφ₁ : φ (-1) = -(1 / 3) := by rw [hφlo _ le_rfl]; norm_num
  -- the inverse of the second diffeomorphism
  obtain ⟨χ, hχs, hχd, hχ, hχ₀, hχ₁, hχ'⟩ := exists_step
  let h : ℝ → ℝ := fun x => x + χ x * (φ x - x)
  have hhs : ContDiff ℝ ∞ h := contDiff_id.add (hχs.mul (hφs.sub contDiff_id))
  have hhd : ∀ x, 0 < deriv h x := fun x => by
    have d₁ := (hχs.differentiable (by simp) x).hasDerivAt
    have d₂ := (hφs.differentiable (by simp) x).hasDerivAt
    have d : HasDerivAt h (1 + (deriv χ x * (φ x - x) + χ x * (deriv φ x - 1))) x :=
      (hasDerivAt_id' x).fun_add (d₁.fun_mul (d₂.fun_sub (hasDerivAt_id' x)))
    rw [d.deriv]
    have h₁ : 0 ≤ deriv χ x * (φ x - x) := by
      by_cases hx : deriv χ x = 0
      · rw [hx, zero_mul]
      · obtain ⟨hx₁, hx₂⟩ := hχ' x hx
        have := hφm.monotone (show (-1 : ℝ) ≤ x by linarith)
        exact mul_nonneg (hχd x) (by linarith)
    obtain ⟨h₂, h₃⟩ := hχ x
    rcases h₂.lt_or_eq with h₄ | h₄
    · nlinarith [mul_pos h₄ (hφd x)]
    · rw [← h₄] at *
      linarith
  have hhlo : ∀ x, x ≤ -(5 / 6) → h x = x := fun x hx => by
    show x + χ x * (φ x - x) = x
    rw [hχ₀ x hx, zero_mul, add_zero]
  have hhmid : ∀ x, -(2 / 3) ≤ x → h x = φ x := fun x hx => by
    show x + χ x * (φ x - x) = φ x
    rw [hχ₁ x hx, one_mul, add_sub_cancel]
  have hhhi : ∀ x, -(2 * δ) ≤ x → h x = x := fun x hx => by
    rw [hhmid x (by linarith), hφ₂ x hx]
  have hhfar : ∀ x, 1 ≤ |x| → h x = x := fun x hx => (le_abs.1 hx).elim
    (fun h => hhhi x (by linarith)) fun h => hhlo x (by linarith)
  obtain ⟨B, hBs, hBd, hBh, hhB, -⟩ := exists_inverse_fun hhs hhd hhfar
  have hBlo : ∀ x, x ≤ -(5 / 6) → B x = x := fun x hx => by
    have := hBh x
    rwa [hhlo x hx] at this
  have hBhi : ∀ x, -(2 * δ) ≤ x → B x = x := fun x hx => by
    have := hBh x
    rwa [hhhi x hx] at this
  -- the push
  obtain ⟨A, hAs, hAd, hAp, ε, hε, hAfix⟩ :=
    Interval.Emb.exists_moving_fun (a := -(7 / 8 : ℝ)) (b := -(3 / 2 * δ))
      (p := -(2 * δ)) (q := -(1 / 2)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hAfar : ∀ x, 1 ≤ |x| → A x = x := fun x hx => hAfix x <| (le_abs.1 hx).elim
    (fun h => Or.inr (by linarith)) fun h => Or.inl (by linarith)
  obtain ⟨A', hA's, hA'd, hA'A, hAA', -⟩ := exists_inverse_fun hAs hAd hAfar
  have hA'fix : ∀ x, x ≤ -(7 / 8) ∨ -(3 / 2 * δ) ≤ x → A' x = x := fun x hx => by
    have := hA'A x
    rwa [hAfix x (hx.imp (fun h => by linarith) fun h => by linarith)] at this
  let w : ℝ → ℝ := fun x => B (A (h (A' x)))
  have hws : ContDiff ℝ ∞ w := hBs.comp (hAs.comp (hhs.comp hA's))
  have hwd : ∀ x, 0 < deriv w x := fun x => by
    have d : HasDerivAt w
        (deriv B (A (h (A' x))) * (deriv A (h (A' x)) * (deriv h (A' x) * deriv A' x))) x :=
      (hBs.differentiable (by simp) _).hasDerivAt.comp x
        ((hAs.differentiable (by simp) _).hasDerivAt.comp x
          ((hhs.differentiable (by simp) _).hasDerivAt.comp x
            (hA's.differentiable (by simp) x).hasDerivAt))
    rw [d.deriv]
    exact mul_pos (hBd _) (mul_pos (hAd _) (mul_pos (hhd _) (hA'd _)))
  let K : Interval := ⟨-(11 / 12), -δ, by linarith⟩
  have hwfix : ∀ x : ℝ, x ≤ K.lo ∨ K.hi ≤ x → w x = x := fun x hx => by
    show B (A (h (A' x))) = x
    rcases hx with hx | hx
    · replace hx : x ≤ -(11 / 12) := hx
      rw [hA'fix x (Or.inl (by linarith)), hhlo x (by linarith),
        hAfix x (Or.inl (by linarith)), hBlo x (by linarith)]
    · replace hx : -δ ≤ x := hx
      rw [hA'fix x (Or.inr (by linarith)), hhhi x (by linarith),
        hAfix x (Or.inr (by linarith)), hBhi x (by linarith)]
  have hid : ∀ y, -(2 / 3) ≤ y → w (φ y) = y := fun y hy => by
    have h₁ : -(1 / 3) ≤ φ y := by
      rw [← hφ₁]
      exact hφm.monotone (by linarith)
    have h₂ : -(2 * δ) ≤ A' (φ y) := by
      by_contra hlt
      have := (strictMono_of_deriv_pos hAd) (not_le.1 hlt)
      rw [hAp, hAA'] at this
      linarith
    show B (A (h (A' (φ y)))) = y
    rw [hhhi _ h₂, hAA', ← hhmid y hy, hBh]
  have hclo : ∀ y, y < -(5 / 3) + 1 / 24 → w (φ y) = y + 2 / 3 := fun y hy => by
    rw [hφlo _ (by linarith), hwfix _ (Or.inl ?_)]
    show y + 2 / 3 ≤ -(11 / 12)
    linarith
  refine ⟨⟨K, show (-1 : ℝ) < -(11 / 12) by norm_num, show -δ < 0 by linarith, B, A, h, A',
    fun f hf => ?_, fun x => ⟨hBh x, hhB x⟩, fun x => ⟨hAA' x, hA'A x⟩,
    ⟨⟨hws.comp hφs, fun x => ?_, ⟨δ, hδ, fun x hx => hid x ?_⟩, fun x hx => hclo x ?_,
        fun x hx => ?_⟩,
      min (1 / 24) (2 / 3), by norm_num, fun y hy => hclo y (by
        linarith [min_le_left (1 / 24 : ℝ) (2 / 3)]),
      fun y hy => hid y (by linarith [min_le_right (1 / 24 : ℝ) (2 / 3)])⟩, hid⟩⟩
  · have hfix : ∀ {F : ℝ → ℝ}, (∀ x, x ≤ -(7 / 8) ∨ -(3 / 2 * δ) ≤ x → F x = x) →
        ∃ ε > (0 : ℝ), ∀ x, x ≤ K.lo + ε ∨ K.hi - ε ≤ x → F x = x := fun {F} hF =>
      ⟨min (δ / 2) (1 / 24), lt_min (half_pos hδ) (by norm_num), fun x hx => hF x <| hx.imp
        (fun h => by linarith [min_le_right (δ / 2) (1 / 24), show K.lo = -(11 / 12) from rfl])
        fun h => by linarith [min_le_left (δ / 2) (1 / 24), show K.hi = -δ from rfl]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨hBs, hBd, hfix fun x hx => hx.elim (fun h => hBlo x (by linarith))
        fun h => hBhi x (by linarith)⟩
    · exact ⟨hAs, hAd, hfix fun x hx => hAfix x (hx.imp (fun h => by linarith) fun h => by
        linarith)⟩
    · exact ⟨hhs, hhd, hfix fun x hx => hx.elim (fun h => hhlo x (by linarith))
        fun h => hhhi x (by linarith)⟩
    · exact ⟨hA's, hA'd, hfix fun x hx => hA'fix x hx⟩
  · show 0 < deriv (fun y => w (φ y)) x
    rw [show deriv (fun y => w (φ y)) x = deriv w (φ x) * deriv φ x from
      ((hws.differentiable (by simp) _).hasDerivAt.comp x
        (hφs.differentiable (by simp) x).hasDerivAt).deriv]
    exact mul_pos (hwd _) (hφd x)
  · linarith [(abs_lt.1 hx).1]
  · rw [coe_unitGap] at hx
    linarith
  · rw [NNReal.coe_zero] at hx ⊢
    show w (φ x) = x - 0
    rw [hid x (by linarith), sub_zero]

/-- **The left collapse of a gap shift has a conversion.** -/
theorem GapShift.nonempty_leftConversion (G : GapShift) :
    Nonempty (Conversion fun y => G.left (y + 1 / 3)) :=
  nonempty_conversion G.isGapCollapse_left.1.contDiff G.isGapCollapse_left.1.deriv_pos G.margin_pos
    G.margin_lt (fun _ hy => G.left_translation hy) fun y hy => by
      rw [G.left_hi _ (by linarith)]
      ring

/-- **The mirror collapse of the right one has a conversion.** -/
theorem GapShift.nonempty_rightConversion (G : GapShift) :
    Nonempty (Conversion fun y => -G.right (-(y + 1 / 3))) :=
  nonempty_conversion G.isGapCollapse_right.1.contDiff G.isGapCollapse_right.1.deriv_pos
    G.margin_pos G.margin_lt (fun _ hy => G.right_translation hy) fun y hy => by
      rw [G.right_lo _ (by linarith)]
      ring

end FieldTheoryResults.ConformalNets

end
