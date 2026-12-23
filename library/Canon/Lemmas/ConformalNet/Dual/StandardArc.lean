/-
Standard forms of the algebra of an interval along arcs of the circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance

/-!
# An interval in standard form on the circle

When an increasing coordinate carries an interval onto the upper half and `Φ` is a diffeomorphism
of the circle, a vacuum representation is a standard form of the algebra of the interval: it acts
from the left along the composite, from the right along the composite with the reflection in
between.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_standardForm_along`: this standard form.
-/

open Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net.CircleRep

variable {A : Net} {C : CircleRep A}

/-- **An interval in standard form along an arc and its complement.** -/
theorem IsVacuum.exists_standardForm_along (hC : C.IsVacuum) (hA : A.IsConformal) {Φ σ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ) (hσ : IsCircleDiffeo σ) {g : Interval} (h₁ : σ g.lo = -1)
    (h₂ : σ g.hi = 1) :
    ∃ (S : StandardForm (A.alg g).alg) (U : S.space ≃ₗᵢ[ℂ] C.space),
      (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb g J) (k : ℤ),
        (∀ t, (f t : ℝ) = Φ (σ t) + 4 * (k : ℝ)) →
          ∀ x v, U (S.rep x v) = C.act J hJ (A.map f x) (U v)) ∧
      ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb g J) (k : ℤ),
        (∀ t, (f t : ℝ) = Φ (2 - σ t) + 4 * (k : ℝ)) →
          ∀ x v, U ((S.right x).unop v) = C.act J hJ (A.map f x) (U v) := by
  obtain ⟨S, U, hl, hr⟩ := hC.exists_unitary_reflected hA hΦ
  let s : Interval.Emb g upperHalf := Interval.Emb.ofFun σ hσ.contDiff
    (fun t _ => (hσ.deriv_pos t).ne') fun t ht =>
      ⟨h₁.symm.trans_le (hσ.strictMono.monotone ht.1),
        (hσ.strictMono.monotone ht.2).trans_eq h₂⟩
  have hsp : s.IsPreserving := fun _ _ h => hσ.strictMono h
  have hsr : s.range = upperHalf.carrier := by
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (s t).2) fun y hy => ?_
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc g.lt.le hσ.contDiff.continuous.continuousOn
      (show y ∈ Icc (σ g.lo) (σ g.hi) by rw [h₁, h₂]; exact hy)
    exact ⟨⟨t, ht⟩, e⟩
  have hb : Function.Bijective (A.normalMapHom s hsp).toStarAlgHom :=
    ⟨A.map_injective s, hA.map_surjective_of_range s hsp hsr⟩
  refine ⟨S.pullback (A.normalMapHom s hsp) hb, U, fun {J} hJ f k hf x v => ?_,
    fun {J} hJ f k hf x v => ?_⟩
  · let J₀ : Interval := ⟨Φ (-1), Φ 1, hΦ.strictMono (by norm_num)⟩
    have hJ₀ : J₀.hi - J₀.lo < 4 := by
      have h := hΦ.strictMono (show (1 : ℝ) < -1 + 4 by norm_num)
      rw [hΦ.map_add_four] at h
      show Φ 1 - Φ (-1) < 4
      linarith
    let f₀ : Interval.Emb upperHalf J₀ := Interval.Emb.ofFun Φ hΦ.contDiff
      (fun t _ => (hΦ.deriv_pos t).ne') fun t ht =>
        ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
    let i : Interval.Emb J₀ J := Interval.Emb.shift (4 * (k : ℝ))
      (show J.lo ≤ Φ (-1) + 4 * (k : ℝ) by
        rw [← h₁]
        exact (f ⟨g.lo, g.lo_mem⟩).2.1.trans_eq (hf _))
      (show Φ 1 + 4 * (k : ℝ) ≤ J.hi by
        rw [← h₂]
        exact (hf ⟨g.hi, g.hi_mem⟩).symm.trans_le (f ⟨g.hi, g.hi_mem⟩).2.2)
    refine (hl hJ₀ f₀ (fun _ => rfl) (A.map s x) v).trans ?_
    rw [← C.act_translate_int hJ₀ hJ k i (fun _ => rfl), ← A.map_comp, ← A.map_comp]
    exact congrArg (fun y => C.act J hJ y (U v)) (A.map_congr (fun t => (hf t).symm) x)
  · let J₀ : Interval := ⟨Φ 1, Φ 3, hΦ.strictMono (by norm_num)⟩
    have hJ₀ : J₀.hi - J₀.lo < 4 := by
      have h := hΦ.strictMono (show (3 : ℝ) < 1 + 4 by norm_num)
      rw [hΦ.map_add_four] at h
      show Φ 3 - Φ 1 < 4
      linarith
    let f₀ : Interval.Emb upperHalf J₀ := Interval.Emb.ofFun (fun t => Φ (2 - t))
      (hΦ.contDiff.comp (contDiff_const.sub contDiff_id))
      (fun t _ => by
        rw [deriv_comp_const_sub]
        exact (neg_neg_of_pos (hΦ.deriv_pos _)).ne)
      fun t ht => ⟨hΦ.strictMono.monotone (by linarith [show t ≤ 1 from ht.2]),
        hΦ.strictMono.monotone (by linarith [show (-1 : ℝ) ≤ t from ht.1])⟩
    let i : Interval.Emb J₀ J := Interval.Emb.shift (4 * (k : ℝ))
      (show J.lo ≤ Φ 1 + 4 * (k : ℝ) by
        have h := (f ⟨g.hi, g.hi_mem⟩).2.1.trans_eq (hf _)
        rw [h₂, show (2 : ℝ) - 1 = 1 by norm_num] at h
        exact h)
      (show Φ 3 + 4 * (k : ℝ) ≤ J.hi by
        have h := (hf ⟨g.lo, g.lo_mem⟩).symm.trans_le (f ⟨g.lo, g.lo_mem⟩).2.2
        rw [h₁, show (2 : ℝ) - -1 = 3 by norm_num] at h
        exact h)
    refine (hr hJ₀ f₀ (fun _ => rfl) (A.map s x) v).trans ?_
    rw [← C.act_translate_int hJ₀ hJ k i (fun _ => rfl), ← A.map_comp, ← A.map_comp]
    exact congrArg (fun y => C.act J hJ y (U v)) (A.map_congr (fun t => (hf t).symm) x)

end Net.CircleRep

end ConformalNet
