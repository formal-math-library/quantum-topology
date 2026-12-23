import Canon.Lemmas.FlatTangle.Bridge
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Strands and rings in the plane

A *strand* from `P` to `Q` is the image of a smooth immersed arc that leaves `P` and arrives at
`Q` along vertical lines and meets itself at most in `P = Q`; a *ring* is the image of a smooth
immersed simple closed curve of height strictly between `0` and `1`.  Two strands with a common
end, which meet nowhere else but possibly in their other ends, form one strand
(`FlatTangle.IsStrand.merge`), and a strand that returns to its starting point is a ring
(`FlatTangle.IsStrand.isRing`).  These are the two steps by which the arcs of two flat tangles
are glued along the middle line of a composition.
-/

open Set

namespace FlatTangle

/-- The set `X` is a strand from `P` to `Q`: the image of `[0, 1]` under a smooth immersion
that runs from `P` to `Q`, is vertical near both ends, and is injective except that `P` and `Q`
may coincide. -/
def IsStrand (X : Set (ℝ × ℝ)) (P Q : ℝ × ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ (⊤ : ℕ∞) γ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, deriv (fun s => (γ s).1) s ≠ 0 ∨ deriv (fun s => (γ s).2) s ≠ 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ s = γ s' →
      s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) ∧
    γ 0 = P ∧ γ 1 = Q ∧ γ '' Icc 0 1 = X ∧
    ∃ ε > 0, ∀ s ∈ Icc 0 ε, (γ s).1 = P.1 ∧ (γ (1 - s)).1 = Q.1

/-- The set `Y` is a ring: the range of a smooth immersion of period `1` that is injective on
each period and has height strictly between `0` and `1`. -/
def IsRing (Y : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ 1 ∧
    (∀ s, deriv (fun s => (γ s).1) s ≠ 0 ∨ deriv (fun s => (γ s).2) s ≠ 0) ∧
    (∀ s s', γ s = γ s' → ∃ k : ℤ, s' = s + k) ∧ (∀ s, (γ s).2 ∈ Ioo (0 : ℝ) 1) ∧ range γ = Y

/-- The chain rule for an affine change of parameter. -/
theorem deriv_comp_mul_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b t : ℝ) :
    deriv (fun t => f (a * t - b)) t = a * deriv f (a * t - b) := by
  have h1 : HasDerivAt (fun t : ℝ => a * t - b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).sub_const b
  have h2 := (hf (a * t - b)).hasDerivAt.comp t h1
  rw [show (fun t => f (a * t - b)) = f ∘ fun t => a * t - b from rfl, h2.deriv]
  ring

/-- A curve run backwards is immersed where the curve is. -/
theorem immersed_comp_const_sub {γ : ℝ → ℝ × ℝ} (a s : ℝ)
    (h : deriv (fun s => (γ s).1) (a - s) ≠ 0 ∨ deriv (fun s => (γ s).2) (a - s) ≠ 0) :
    deriv (fun s => (γ (a - s)).1) s ≠ 0 ∨ deriv (fun s => (γ (a - s)).2) s ≠ 0 := by
  have e1 : deriv (fun s => (γ (a - s)).1) s = -deriv (fun s => (γ s).1) (a - s) :=
    deriv_comp_const_sub (fun s => (γ s).1) a s
  have e2 : deriv (fun s => (γ (a - s)).2) s = -deriv (fun s => (γ s).2) (a - s) :=
    deriv_comp_const_sub (fun s => (γ s).2) a s
  rw [e1, e2, neg_ne_zero, neg_ne_zero]
  exact h

/-- A strand from `P` to `Q` is a strand from `Q` to `P`. -/
theorem IsStrand.symm {X : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} (h : IsStrand X P Q) : IsStrand X Q P := by
  obtain ⟨γ, hγ, hγi, hγinj, hγ0, hγ1, hγX, ε, hε, hγv⟩ := h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => γ (1 - s), hγ.comp (contDiff_const.sub contDiff_id), fun s hs => ?_,
    fun s hs s' hs' he => ?_, by simp [hγ1], by simp [hγ0], ?_, ε, hε, fun s hs => ?_⟩
  · exact immersed_comp_const_sub 1 s (hγi (1 - s) (hmem s hs))
  · rcases hγinj (1 - s) (hmem s hs) (1 - s') (hmem s' hs') he with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · rw [← hγX, ← image_image γ (fun s => 1 - s), image_const_sub_Icc]
    simp
  · refine ⟨(hγv s hs).2, ?_⟩
    show (γ (1 - (1 - s))).1 = P.1
    rw [sub_sub_cancel]
    exact (hγv s hs).1

/-- A strand contains its first end. -/
theorem IsStrand.left_mem {X : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} (h : IsStrand X P Q) : P ∈ X := by
  obtain ⟨γ, -, -, -, hγ0, -, hγX, -⟩ := h
  rw [← hγX, ← hγ0]
  exact mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩

/-- Along a vertical piece of an immersed curve the height has nonzero derivative. -/
theorem deriv_snd_ne_zero_of_vertical {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    {a b c s : ℝ} (hab : a < b) (hs : s ∈ Icc a b) (hc : ∀ t ∈ Icc a b, (γ t).1 = c)
    (hi : deriv (fun s => (γ s).1) s ≠ 0 ∨ deriv (fun s => (γ s).2) s ≠ 0) :
    deriv (fun s => (γ s).2) s ≠ 0 := by
  rcases hi with h | h
  · exact absurd (Bridge.deriv_eq_zero_of_forall_eq
      ((contDiff_fst.comp hγ).differentiable (by simp)).differentiableAt hab hs hc) h
  · exact h

/-- Where two curves agree near a parameter, one is immersed if the other is. -/
theorem immersed_congr {f g : ℝ → ℝ × ℝ} {u : ℝ} (h : f =ᶠ[nhds u] g)
    (hg : deriv (fun s => (g s).1) u ≠ 0 ∨ deriv (fun s => (g s).2) u ≠ 0) :
    deriv (fun s => (f s).1) u ≠ 0 ∨ deriv (fun s => (f s).2) u ≠ 0 := by
  have e1 : deriv (fun s => (f s).1) u = deriv (fun s => (g s).1) u :=
    Filter.EventuallyEq.deriv_eq (h.fun_comp Prod.fst)
  have e2 : deriv (fun s => (f s).2) u = deriv (fun s => (g s).2) u :=
    Filter.EventuallyEq.deriv_eq (h.fun_comp Prod.snd)
  rw [e1, e2]
  exact hg

section Left

variable {Ψ A : ℝ → ℝ × ℝ} {ε : ℝ}

/-- Each point of the left half of a bridge is a point of the curve `A`, with its parameter
under control at both ends. -/
theorem exists_left_code (hε1 : ε < 1) (hΨl : ∀ u, u ≤ -ε → Ψ u = A (-u))
    (hΨim : Ψ '' Icc (-ε) 0 = A '' Icc 0 ε) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, Ψ u = A s ∧ (u ≤ -ε → s = -u) ∧ (-ε ≤ u → s ≤ ε) := by
  rcases le_or_gt u (-ε) with h | h
  · exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, hΨl u h, fun _ => rfl,
      fun h' => by linarith⟩
  · have hm : Ψ u ∈ A '' Icc 0 ε := hΨim ▸ mem_image_of_mem Ψ ⟨h.le, hu.2⟩
    obtain ⟨s, hs, hs'⟩ := hm
    exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hs'.symm, fun h' => absurd h' (not_le.2 h),
      fun _ => hs.2⟩

/-- A bridge is injective on its left half. -/
theorem injOn_left (hε1 : ε < 1) (hAinj : InjOn A (Icc 0 1))
    (hΨl : ∀ u, u ≤ -ε → Ψ u = A (-u)) (hΨinj : InjOn Ψ (Icc (-ε) ε))
    (hΨim : Ψ '' Icc (-ε) 0 = A '' Icc 0 ε) : InjOn Ψ (Icc (-1 : ℝ) 0) := by
  intro u hu u' hu' he
  obtain ⟨s, hs, hsA, hsl, hsr⟩ := exists_left_code hε1 hΨl hΨim hu
  obtain ⟨s', hs', hsA', hsl', hsr'⟩ := exists_left_code hε1 hΨl hΨim hu'
  have hss : s = s' := hAinj hs hs' (by rw [← hsA, ← hsA', he])
  rcases le_or_gt u (-ε) with h | h <;> rcases le_or_gt u' (-ε) with h' | h'
  · linarith [hsl h, hsl' h']
  · have h1 := hsl h
    have h2 := hsr' h'.le
    have hu0 : u = -ε := by linarith
    exact hΨinj ⟨hu0.ge, by linarith [hu.2]⟩ ⟨h'.le, by linarith [hu'.2]⟩ he
  · have h1 := hsl' h'
    have h2 := hsr h.le
    have hu0 : u' = -ε := by linarith
    exact hΨinj ⟨h.le, by linarith [hu.2]⟩ ⟨hu0.ge, by linarith [hu'.2]⟩ he
  · exact hΨinj ⟨h.le, by linarith [hu.2]⟩ ⟨h'.le, by linarith [hu'.2]⟩ he

end Left

/-- Two strands with the common end `J` that otherwise meet at most in their other ends, when
these coincide, form a strand. -/
theorem IsStrand.merge {X Y : Set (ℝ × ℝ)} {P J Q : ℝ × ℝ} (hX : IsStrand X P J)
    (hY : IsStrand Y J Q) (hPJ : P ≠ J) (hQJ : Q ≠ J)
    (hXY : ∀ x ∈ X, x ∈ Y → x = J ∨ (x = P ∧ x = Q)) : IsStrand (X ∪ Y) P Q := by
  obtain ⟨A, hA, hAi, hAinj, hA0, hA1, hAX, ε₁, hε₁, hAv⟩ := hX.symm
  obtain ⟨B, hB, hBi, hBinj, hB0, hB1, hBY, ε₂, hε₂, hBv⟩ := hY
  have hAinj' : InjOn A (Icc 0 1) := by
    intro s hs s' hs' h
    rcases hAinj s hs s' hs' h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd (hA1.symm.trans (h.symm.trans hA0)) hPJ
    · exact absurd (hA1.symm.trans (h.trans hA0)) hPJ
  have hBinj' : InjOn B (Icc 0 1) := by
    intro s hs s' hs' h
    rcases hBinj s hs s' hs' h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd (hB1.symm.trans (h.symm.trans hB0)) hQJ
    · exact absurd (hB1.symm.trans (h.trans hB0)) hQJ
  obtain ⟨ε, hε, hε1, hε2, hεh⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ 1 / 2 :=
    ⟨min (min ε₁ ε₂) (1 / 2), lt_min (lt_min hε₁ hε₂) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hsub : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have hA1' : ∀ s ∈ Icc 0 ε, (A s).1 = J.1 := fun s hs => (hAv s ⟨hs.1, hs.2.trans hε1⟩).1
  have hB1' : ∀ s ∈ Icc 0 ε, (B s).1 = J.1 := fun s hs => (hBv s ⟨hs.1, hs.2.trans hε2⟩).1
  have hA' : ∀ s ∈ Icc 0 ε, deriv (fun s => (A s).2) s ≠ 0 := fun s hs =>
    deriv_snd_ne_zero_of_vertical hA hε hs hA1' (hAi s (hsub hs))
  have hB' : ∀ s ∈ Icc 0 ε, deriv (fun s => (B s).2) s ≠ 0 := fun s hs =>
    deriv_snd_ne_zero_of_vertical hB hε hs hB1' (hBi s (hsub hs))
  have hAm : ∀ s ∈ Icc (0 : ℝ) 1, A s ∈ X := fun s hs => hAX ▸ mem_image_of_mem A hs
  have hBm : ∀ s ∈ Icc (0 : ℝ) 1, B s ∈ Y := fun s hs => hBY ▸ mem_image_of_mem B hs
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a common point of the two strands has parameters `0`, `0` or `1`, `1`
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A s = B s' →
      (s = 0 ∧ s' = 0) ∨ (s = 1 ∧ s' = 1) := by
    intro s hs s' hs' he
    rcases hXY (A s) (hAm s hs) (he ▸ hBm s' hs') with h | ⟨h, h'⟩
    · exact Or.inl ⟨hAinj' hs h01 (h.trans hA0.symm),
        hBinj' hs' h01 (he.symm.trans (h.trans hB0.symm))⟩
    · exact Or.inr ⟨hAinj' hs h11 (h.trans hA1.symm),
        hBinj' hs' h11 (he.symm.trans (h'.trans hB1.symm))⟩
  have hAB : ∀ s ∈ Ioc 0 ε, ∀ s' ∈ Ioc 0 ε, A s ≠ B s' := by
    intro s hs s' hs' he
    rcases hcross s ⟨hs.1.le, by linarith [hs.2]⟩ s' ⟨hs'.1.le, by linarith [hs'.2]⟩ he with
      h | h
    · exact hs.1.ne' h.1
    · linarith [hs.2, h.1]
  obtain ⟨Ψ, hΨ, hΨl, hΨr, hΨd, hΨinj, hΨimL, hΨimR⟩ :=
    Bridge.exists_bridge hA hB hA0 hB0 hε hA1' hB1' hA' hB' hAB
  -- the mirrored bridge, with `B` on its left
  have hΨ'l : ∀ u, u ≤ -ε → (fun u => Ψ (-u)) u = B (-u) := fun u hu => hΨr (-u) (by linarith)
  have hΨ'inj : InjOn (fun u => Ψ (-u)) (Icc (-ε) ε) := fun u hu u' hu' he => by
    have := hΨinj (show -u ∈ Icc (-ε) ε from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (show -u' ∈ Icc (-ε) ε from ⟨by linarith [hu'.2], by linarith [hu'.1]⟩) he
    linarith
  have hΨ'im : (fun u => Ψ (-u)) '' Icc (-ε) 0 = B '' Icc 0 ε := by
    have e : Icc (-ε) 0 = Neg.neg '' Icc 0 ε := by rw [image_neg_Icc, neg_zero]
    rw [← hΨimR, e, image_image]
    simp
  have hε1' : ε < 1 := by linarith
  have hinjL : InjOn Ψ (Icc (-1 : ℝ) 0) := injOn_left hε1' hAinj' hΨl hΨinj hΨimL
  have hinjR' : InjOn (fun u => Ψ (-u)) (Icc (-1 : ℝ) 0) :=
    injOn_left hε1' hBinj' hΨ'l hΨ'inj hΨ'im
  have hinjR : InjOn Ψ (Icc (0 : ℝ) 1) := fun u hu u' hu' he => by
    have := hinjR' (show -u ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (show -u' ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)
      (by simpa using he)
    linarith
  have hcrossΨ : ∀ u ∈ Icc (-1 : ℝ) 0, ∀ u' ∈ Icc (0 : ℝ) 1, Ψ u = Ψ u' →
      u = u' ∨ (u = -1 ∧ u' = 1) := by
    intro u hu u' hu' he
    obtain ⟨s, hs, hsA, hsl, hsr⟩ := exists_left_code hε1' hΨl hΨimL hu
    obtain ⟨s', hs', hsB, hsl', hsr'⟩ := exists_left_code (u := -u') hε1' hΨ'l hΨ'im
      ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    simp only [neg_neg] at hsB hsl' hsr'
    rcases hcross s hs s' hs' (by rw [← hsA, ← hsB, he]) with ⟨h, h'⟩ | ⟨h, h'⟩
    · left
      have h1 : -ε ≤ u := by
        by_contra hcon
        linarith [hsl (not_le.1 hcon).le]
      have h2 : u' ≤ ε := by
        by_contra hcon
        linarith [hsl' (by linarith [not_le.1 hcon])]
      exact hΨinj ⟨h1, by linarith [hu.2]⟩ ⟨by linarith [hu'.1], h2⟩ he
    · right
      have h1 : u ≤ -ε := by
        by_contra hcon
        linarith [hsr (not_le.1 hcon).le]
      have h2 : ε ≤ u' := by
        by_contra hcon
        linarith [hsr' (by linarith [not_le.1 hcon])]
      exact ⟨by linarith [hsl h1], by linarith [hsl' (by linarith)]⟩
  have himm : ∀ u ∈ Icc (-1 : ℝ) 1,
      deriv (fun u => (Ψ u).1) u ≠ 0 ∨ deriv (fun u => (Ψ u).2) u ≠ 0 := by
    intro u hu
    rcases lt_or_ge u (-ε) with h | h
    · have hev : Ψ =ᶠ[nhds u] fun u => A (-u) := by
        filter_upwards [Iio_mem_nhds h] with v hv using hΨl v (le_of_lt hv)
      refine immersed_congr hev ?_
      have e1 : deriv (fun u => (A (-u)).1) u = -deriv (fun s => (A s).1) (-u) :=
        deriv_comp_neg (fun s => (A s).1) u
      have e2 : deriv (fun u => (A (-u)).2) u = -deriv (fun s => (A s).2) (-u) :=
        deriv_comp_neg (fun s => (A s).2) u
      rw [e1, e2, neg_ne_zero, neg_ne_zero]
      exact hAi (-u) ⟨by linarith, by linarith [hu.1]⟩
    · rcases le_or_gt u ε with h' | h'
      · exact Or.inr (hΨd u ⟨h, h'⟩)
      · have hev : Ψ =ᶠ[nhds u] B := by
          filter_upwards [Ioi_mem_nhds h'] with v hv using hΨr v (le_of_lt hv)
        exact immersed_congr hev (hBi u ⟨by linarith, hu.2⟩)
  have hu01 : ∀ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t => Ψ (2 * t - 1), hΨ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    fun t ht => ?_, fun t ht t' ht' he => ?_, ?_, ?_, ?_, min (min ε₁ ε₂ / 2) (1 / 4),
    lt_min (by linarith [lt_min hε₁ hε₂]) (by norm_num), fun t ht => ⟨?_, ?_⟩⟩
  · have e1 : deriv (fun t => (Ψ (2 * t - 1)).1) t = 2 * deriv (fun u => (Ψ u).1) (2 * t - 1) :=
      deriv_comp_mul_sub ((contDiff_fst.comp hΨ).differentiable (by simp)) 2 1 t
    have e2 : deriv (fun t => (Ψ (2 * t - 1)).2) t = 2 * deriv (fun u => (Ψ u).2) (2 * t - 1) :=
      deriv_comp_mul_sub ((contDiff_snd.comp hΨ).differentiable (by simp)) 2 1 t
    rw [e1, e2]
    rcases himm (2 * t - 1) (hu01 t ht) with h | h
    · exact Or.inl (mul_ne_zero two_ne_zero h)
    · exact Or.inr (mul_ne_zero two_ne_zero h)
  · have he' : Ψ (2 * t - 1) = Ψ (2 * t' - 1) := he
    rcases le_total (2 * t - 1) 0 with h | h <;> rcases le_total (2 * t' - 1) 0 with h' | h'
    · exact Or.inl (by
        linarith [hinjL ⟨(hu01 t ht).1, h⟩ ⟨(hu01 t' ht').1, h'⟩ he'])
    · rcases hcrossΨ _ ⟨(hu01 t ht).1, h⟩ _ ⟨h', (hu01 t' ht').2⟩ he' with h1 | ⟨h1, h2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · rcases hcrossΨ _ ⟨(hu01 t' ht').1, h'⟩ _ ⟨h, (hu01 t ht).2⟩ he'.symm with h1 | ⟨h1, h2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (by
        linarith [hinjR ⟨h, (hu01 t ht).2⟩ ⟨h', (hu01 t' ht').2⟩ he'])
  · show Ψ (2 * 0 - 1) = P
    rw [hΨl _ (by linarith), ← hA1]
    norm_num
  · show Ψ (2 * 1 - 1) = Q
    rw [hΨr _ (by linarith), ← hB1]
    norm_num
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hu := hu01 t ht
      show Ψ (2 * t - 1) ∈ X ∪ Y
      rcases le_total (2 * t - 1) 0 with h | h
      · obtain ⟨s, hs, hsA, -, -⟩ := exists_left_code hε1' hΨl hΨimL ⟨hu.1, h⟩
        exact Or.inl (hsA ▸ hAm s hs)
      · obtain ⟨s, hs, hsB, -, -⟩ := exists_left_code (u := -(2 * t - 1)) hε1' hΨ'l hΨ'im
          ⟨by linarith [hu.2], by linarith⟩
        simp only [neg_neg] at hsB
        exact Or.inr (hsB ▸ hBm s hs)
    · rintro (hx | hx)
      · rw [← hAX] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        rcases le_total s ε with h | h
        · have hm : A s ∈ Ψ '' Icc (-ε) 0 := hΨimL ▸ mem_image_of_mem A ⟨hs.1, h⟩
          obtain ⟨u, hu, hu'⟩ := hm
          exact ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by
            show Ψ (2 * ((u + 1) / 2) - 1) = A s
            rw [← hu']
            congr 1
            ring⟩
        · exact ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
            show Ψ (2 * ((1 - s) / 2) - 1) = A s
            rw [hΨl _ (by linarith)]
            congr 1
            ring⟩
      · rw [← hBY] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        rcases le_total s ε with h | h
        · have hm : B s ∈ Ψ '' Icc 0 ε := hΨimR ▸ mem_image_of_mem B ⟨hs.1, h⟩
          obtain ⟨u, hu, hu'⟩ := hm
          exact ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by
            show Ψ (2 * ((u + 1) / 2) - 1) = B s
            rw [← hu']
            congr 1
            ring⟩
        · exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
            show Ψ (2 * ((s + 1) / 2) - 1) = B s
            rw [hΨr _ (by linarith)]
            congr 1
            ring⟩
  · have ht1 : 2 * t ≤ ε₁ := by
      have := ht.2.trans (min_le_left _ _)
      linarith [min_le_left ε₁ ε₂]
    have ht4 : t ≤ 1 / 4 := ht.2.trans (min_le_right _ _)
    show (Ψ (2 * t - 1)).1 = P.1
    rw [hΨl _ (by linarith), ← (hAv (2 * t) ⟨by linarith [ht.1], ht1⟩).2]
    congr 2
    ring
  · have ht2 : 2 * t ≤ ε₂ := by
      have := ht.2.trans (min_le_left _ _)
      linarith [min_le_right ε₁ ε₂]
    have ht4 : t ≤ 1 / 4 := ht.2.trans (min_le_right _ _)
    show (Ψ (2 * (1 - t) - 1)).1 = Q.1
    rw [hΨr _ (by linarith), ← (hBv (2 * t) ⟨by linarith [ht.1], ht2⟩).2]
    congr 2
    ring

/-- A smooth curve that agrees with its shift by `1` on `[δ, 1 - δ]` extends to a smooth curve
of period `1`. -/
theorem exists_periodic_of_shift {Ψ : ℝ → ℝ × ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hshift : ∀ u ∈ Icc δ (1 - δ), Ψ (u - 1) = Ψ u) :
    ∃ Λ : ℝ → ℝ × ℝ, ContDiff ℝ (⊤ : ℕ∞) Λ ∧ Function.Periodic Λ 1 ∧
      ∀ (t : ℝ) (k : ℤ), |t - k| ≤ 1 - δ → Λ t = Ψ (t - k) := by
  have key : ∀ (t : ℝ) (k : ℤ), |t - k| ≤ 1 - δ → Ψ (t - round t) = Ψ (t - k) := by
    intro t k hk
    have hr := abs_sub_round t
    have hkr : |((k - round t : ℤ) : ℝ)| < 2 := by
      have e : ((k - round t : ℤ) : ℝ) = (t - round t) - (t - k) := by push_cast; ring
      rw [e]
      calc |t - round t - (t - k)| ≤ |t - round t| + |t - k| := abs_sub _ _
        _ < 2 := by linarith
    have hkr' : |k - round t| < 2 := by exact_mod_cast hkr
    rw [abs_lt] at hkr'
    rw [abs_le] at hk hr
    have hcases : k = round t ∨ k = round t + 1 ∨ k = round t - 1 := by omega
    rcases hcases with h | h | h
    · rw [h]
    · rw [h]
      have hk1 : -(1 - δ) ≤ t - (round t + 1 : ℤ) := by rw [← h]; exact hk.1
      push_cast at hk1 ⊢
      have := hshift (t - round t) ⟨by linarith, by linarith [hr.2]⟩
      rw [← this]
      congr 1
      ring
    · rw [h]
      have hk1 : t - (round t - 1 : ℤ) ≤ 1 - δ := by rw [← h]; exact hk.2
      push_cast at hk1 ⊢
      have := hshift (t - round t + 1) ⟨by linarith [hr.1], by linarith⟩
      rw [show t - (round t - 1 : ℝ) = t - round t + 1 by ring, ← this]
      congr 1
      ring
  refine ⟨fun t => Ψ (t - round t), ?_, fun t => ?_, key⟩
  · rw [contDiff_iff_contDiffAt]
    intro t₀
    have hΨ' : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Ψ (t - round t₀)) t₀ :=
      (hΨ.comp (contDiff_id.sub contDiff_const)).contDiffAt
    refine hΨ'.congr_of_eventuallyEq ?_
    have hopen : IsOpen {t : ℝ | |t - round t₀| < 1 - δ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hmem : t₀ ∈ {t : ℝ | |t - round t₀| < 1 - δ} := by
      show |t₀ - round t₀| < 1 - δ
      linarith [abs_sub_round t₀]
    filter_upwards [hopen.mem_nhds hmem] with t ht using key t (round t₀) (le_of_lt ht)
  · show Ψ (t + 1 - round (t + 1)) = Ψ (t - round t)
    rw [round_add_one]
    congr 1
    push_cast
    ring

/-- A strand that returns to its starting point, of height strictly between `0` and `1`, is a
ring. -/
theorem IsStrand.isRing {X : Set (ℝ × ℝ)} {J : ℝ × ℝ} (hX : IsStrand X J J)
    (hmem : ∀ x ∈ X, x.2 ∈ Ioo (0 : ℝ) 1) : IsRing X := by
  obtain ⟨γ, hγ, hγi, hγinj, hγ0, hγ1, hγX, ε₁, hε₁, hγv⟩ := hX
  obtain ⟨ε, hε, hε1, hεq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ 1 / 4 :=
    ⟨min ε₁ (1 / 4), lt_min hε₁ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hA : ContDiff ℝ (⊤ : ℕ∞) fun s => γ (1 - s) := hγ.comp (contDiff_const.sub contDiff_id)
  have hA0 : (fun s => γ (1 - s)) 0 = J := by simp [hγ1]
  have hA1' : ∀ s ∈ Icc 0 ε, ((fun s => γ (1 - s)) s).1 = J.1 := fun s hs =>
    (hγv s ⟨hs.1, hs.2.trans hε1⟩).2
  have hB1' : ∀ s ∈ Icc 0 ε, (γ s).1 = J.1 := fun s hs => (hγv s ⟨hs.1, hs.2.trans hε1⟩).1
  have hγm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ X := fun s hs => hγX ▸ mem_image_of_mem γ hs
  have hA' : ∀ s ∈ Icc 0 ε, deriv (fun s => ((fun s => γ (1 - s)) s).2) s ≠ 0 := fun s hs =>
    deriv_snd_ne_zero_of_vertical hA hε hs hA1'
      (immersed_comp_const_sub 1 s (hγi (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  have hB' : ∀ s ∈ Icc 0 ε, deriv (fun s => (γ s).2) s ≠ 0 := fun s hs =>
    deriv_snd_ne_zero_of_vertical hγ hε hs hB1' (hγi s ⟨hs.1, by linarith [hs.2]⟩)
  have hAB : ∀ s ∈ Ioc 0 ε, ∀ s' ∈ Ioc 0 ε, (fun s => γ (1 - s)) s ≠ γ s' := by
    intro s hs s' hs' he
    rcases hγinj (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ s'
      ⟨hs'.1.le, by linarith [hs'.2]⟩ he with h | ⟨-, h⟩ | ⟨-, h⟩
    · linarith [hs.2, hs'.2]
    · linarith [hs'.2]
    · exact hs'.1.ne' h
  obtain ⟨Ψ, hΨ, hΨl, hΨr, hΨd, hΨinj, hΨimL, hΨimR⟩ :=
    Bridge.exists_bridge hA hγ hA0 hγ0 hε hA1' hB1' hA' hB' hAB
  have hΨl' : ∀ u, u ≤ -ε → Ψ u = γ (1 + u) := fun u hu => by
    rw [hΨl u hu]
    show γ (1 - -u) = γ (1 + u)
    rw [sub_neg_eq_add]
  have hshift : ∀ u ∈ Icc ε (1 - ε), Ψ (u - 1) = Ψ u := fun u hu => by
    rw [hΨl' _ (by linarith [hu.2]), hΨr u hu.1]
    congr 1
    ring
  obtain ⟨Λ, hΛ, hΛp, hΛk⟩ := exists_periodic_of_shift hΨ hε (by linarith) hshift
  -- each point of the bridge over the two ends is a point of `γ` near one of its ends
  have hmid : ∀ v ∈ Icc (-ε) ε, ∃ s, (s ∈ Icc 0 ε ∨ s ∈ Icc (1 - ε) 1) ∧ Ψ v = γ s := by
    intro v hv
    rcases le_total v 0 with h | h
    · have hm : Ψ v ∈ (fun s => γ (1 - s)) '' Icc 0 ε := hΨimL ▸ mem_image_of_mem Ψ ⟨hv.1, h⟩
      obtain ⟨s, hs, hs'⟩ := hm
      exact ⟨1 - s, Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩, hs'.symm⟩
    · have hm : Ψ v ∈ γ '' Icc 0 ε := hΨimR ▸ mem_image_of_mem Ψ ⟨h, hv.2⟩
      obtain ⟨s, hs, hs'⟩ := hm
      exact ⟨s, Or.inl hs, hs'.symm⟩
  have hΨX : ∀ v ∈ Icc (-ε) (1 - ε), Ψ v ∈ X := by
    intro v hv
    rcases le_total v ε with h | h
    · obtain ⟨s, hs, hs'⟩ := hmid v ⟨hv.1, h⟩
      rw [hs']
      rcases hs with hs | hs
      · exact hγm s ⟨hs.1, by linarith [hs.2]⟩
      · exact hγm s ⟨by linarith [hs.1], hs.2⟩
    · rw [hΨr v h]
      exact hγm v ⟨by linarith, by linarith [hv.2]⟩
  have hΨinj' : ∀ v ∈ Ico (-ε) (1 - ε), ∀ v' ∈ Ico (-ε) (1 - ε), Ψ v = Ψ v' → v = v' := by
    have hcross : ∀ v ∈ Icc (-ε) ε, ∀ v' ∈ Ioo ε (1 - ε), Ψ v ≠ Ψ v' := by
      intro v hv v' hv' he
      obtain ⟨s, hs, hs'⟩ := hmid v hv
      rw [hs', hΨr v' hv'.1.le] at he
      have hs01 : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with hs | hs
        · exact ⟨hs.1, by linarith [hs.2]⟩
        · exact ⟨by linarith [hs.1], hs.2⟩
      rcases hγinj s hs01 v' ⟨by linarith [hv'.1], by linarith [hv'.2]⟩ he with
        h | ⟨-, h⟩ | ⟨-, h⟩
      · rcases hs with hs | hs
        · linarith [hs.2, hv'.1]
        · linarith [hs.1, hv'.2]
      · linarith [hv'.2]
      · linarith [hv'.1]
    intro v hv v' hv' he
    rcases le_or_gt v ε with h | h <;> rcases le_or_gt v' ε with h' | h'
    · exact hΨinj ⟨hv.1, h⟩ ⟨hv'.1, h'⟩ he
    · exact absurd he (hcross v ⟨hv.1, h⟩ v' ⟨h', hv'.2⟩)
    · exact absurd he.symm (hcross v' ⟨hv'.1, h'⟩ v ⟨h, hv.2⟩)
    · rw [hΨr v h.le, hΨr v' h'.le] at he
      rcases hγinj v ⟨by linarith, by linarith [hv.2]⟩ v' ⟨by linarith, by linarith [hv'.2]⟩
        he with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
      · exact h1
      · linarith
      · linarith
  -- every parameter reduces to the fundamental domain `[-ε, 1 - ε)`
  have hred : ∀ t : ℝ, t - ⌊t + ε⌋ ∈ Ico (-ε) (1 - ε) ∧ Λ t = Ψ (t - ⌊t + ε⌋) := by
    intro t
    have h1 := Int.floor_le (t + ε)
    have h2 := Int.lt_floor_add_one (t + ε)
    have hm : t - ⌊t + ε⌋ ∈ Ico (-ε) (1 - ε) := ⟨by linarith, by linarith⟩
    exact ⟨hm, hΛk t _ (abs_le.2 ⟨by linarith [hm.1], hm.2.le⟩)⟩
  have hΛX : ∀ t, Λ t ∈ X := fun t => by
    rw [(hred t).2]
    exact hΨX _ ⟨(hred t).1.1, (hred t).1.2.le⟩
  refine ⟨Λ, hΛ, hΛp, fun t => ?_, fun t t' he => ?_, fun t => hmem _ (hΛX t), ?_⟩
  · obtain ⟨hm, -⟩ := hred t
    have hev : Λ =ᶠ[nhds t] fun t' => Ψ (t' - ⌊t + ε⌋) := by
      have hopen : IsOpen {t' : ℝ | |t' - ⌊t + ε⌋| < 1 - ε} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hmem' : t ∈ {t' : ℝ | |t' - ⌊t + ε⌋| < 1 - ε} :=
        abs_lt.2 ⟨by linarith [hm.1], hm.2⟩
      filter_upwards [hopen.mem_nhds hmem'] with t' ht' using hΛk t' _ (le_of_lt ht')
    refine immersed_congr hev ?_
    have e1 : deriv (fun t' => (Ψ (t' - ⌊t + ε⌋)).1) t = deriv (fun u => (Ψ u).1) (t - ⌊t + ε⌋) :=
      deriv_comp_sub_const (fun u => (Ψ u).1) _ t
    have e2 : deriv (fun t' => (Ψ (t' - ⌊t + ε⌋)).2) t = deriv (fun u => (Ψ u).2) (t - ⌊t + ε⌋) :=
      deriv_comp_sub_const (fun u => (Ψ u).2) _ t
    rw [e1, e2]
    rcases le_or_gt (t - ⌊t + ε⌋) ε with h | h
    · exact Or.inr (hΨd _ ⟨hm.1, h⟩)
    · have hev' : Ψ =ᶠ[nhds (t - ⌊t + ε⌋)] γ := by
        filter_upwards [Ioi_mem_nhds h] with v hv using hΨr v (le_of_lt hv)
      exact immersed_congr hev' (hγi _ ⟨by linarith, by linarith [hm.2]⟩)
  · have h := hΨinj' _ (hred t).1 _ (hred t').1 (by rw [← (hred t).2, ← (hred t').2, he])
    refine ⟨⌊t' + ε⌋ - ⌊t + ε⌋, ?_⟩
    push_cast
    linarith
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact hΛX t
    · intro x hx
      have hΛΨ : ∀ v ∈ Icc (-ε) (1 - ε), Λ v = Ψ v := fun v hv => by
        have := hΛk v 0 (by
          rw [Int.cast_zero, sub_zero]
          exact abs_le.2 ⟨by linarith [hv.1], hv.2⟩)
        rwa [Int.cast_zero, sub_zero] at this
      rw [← hγX] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      rcases le_total s ε with h | h
      · have hm : γ s ∈ Ψ '' Icc 0 ε := hΨimR ▸ mem_image_of_mem γ ⟨hs.1, h⟩
        obtain ⟨v, hv, hv'⟩ := hm
        exact ⟨v, by rw [hΛΨ v ⟨by linarith [hv.1], by linarith [hv.2]⟩, hv']⟩
      · rcases le_total s (1 - ε) with h' | h'
        · exact ⟨s, by rw [hΛΨ s ⟨by linarith, h'⟩, hΨr s h]⟩
        · have hm : γ s ∈ Ψ '' Icc (-ε) 0 := by
            rw [hΨimL]
            exact ⟨1 - s, ⟨by linarith [hs.2], by linarith⟩, by simp⟩
          obtain ⟨v, hv, hv'⟩ := hm
          exact ⟨v, by rw [hΛΨ v ⟨hv.1, by linarith [hv.2]⟩, hv']⟩

end FlatTangle
