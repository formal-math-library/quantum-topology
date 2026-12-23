import Canon.FoamCategories.Webster.Proofs.StrandWindow
import Mathlib.Tactic.NoncommRing

/-!
# A strand slides across a window

A strand taken across a window of strands commutes with the dots and crossings in the window, and
with the dots and the crossings outside it, up to what factors in the moved window through a
triple with a black strand at the edge where the sliding strand left. Below a cap this edge is
the place of a red end of the cap, so these terms are killed by the box of the cap.

## Main statements

* `FloerLinks.Webster.Stendhal.slide_mul_tau`, `FloerLinks.Webster.Stendhal.slide_mul_x`,
  `FloerLinks.Webster.Stendhal.slide_mul_x_last`:
  crossings and dots pass a slide; likewise for `slideBack`.
* `FloerLinks.Webster.Stendhal.slide_mul_mem_badSpan`,
  `FloerLinks.Webster.Stendhal.slideBack_mul_mem_badSpan`: slides keep
  what is killed.
* `FloerLinks.Webster.Stendhal.slide_slide_mul_tau`,
  `FloerLinks.Webster.Stendhal.slideBack_slideBack_mul_tau`: the
  crossing of two strands that slide together.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ} {a b c m n p q r : ℕ}

/-- Elements between which every triple of a sum is killed give a killed product. -/
lemma mul_mul_mem_of_forall {S : Submodule k (StendhalAlgebra P lam ν)} {L d R :
    StendhalAlgebra P lam ν}
    (H : ∀ w, L * (d * e P lam w) * R ∈ S) : L * d * R ∈ S := by
  rw [← mul_one d, ← StendhalAlgebra.sum_e P lam, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact sum_mem fun w _ => H w

/-- The defect of the braid relation between two factors: it needs black outer strands and is made
of dots. -/
lemma mul_braid_mul_mem {S : Submodule k (StendhalAlgebra P lam ν)} {L R : StendhalAlgebra P lam ν}
    (H : ∀ w, IsBlackAt p w → IsBlackAt (p + 2) w → ∀ i j l : ℕ,
      L * (x P lam ν p ^ i * x P lam ν (p + 1) ^ j * x P lam ν (p + 2) ^ l * e P lam w) * R ∈ S) :
    L * (tau P lam ν p * tau P lam ν (p + 1) * tau P lam ν p -
      tau P lam ν (p + 1) * tau P lam ν p * tau P lam ν (p + 1)) * R ∈ S := by
  classical
  refine mul_mul_mem_of_forall fun w => ?_
  rcases lt_or_ge (p + 2) (KLR.size ν + ℓ) with h | h
  swap
  · simp [StendhalAlgebra.tau_out P lam (a := p + 1) h]
  obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ (Nat.lt_of_succ_lt h)
  obtain ⟨o'', l₂, rfl⟩ := List.exists_cons_of_ne_nil (l := l₂) fun h0 => by
    have := w.length_eq
    rw [hw, h0] at this
    simp at this
    omega
  by_cases hout : o = none ∨ o'' = none
  · simp [StendhalAlgebra.braid_red_outer P lam hw hout ha]
  obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 fun hp => hout (.inl hp)
  obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 fun hr => hout (.inr hr)
  have h0 : IsBlackAt p w := ⟨i, by simp [hw, ha]⟩
  have h2 : IsBlackAt (p + 2) w := ⟨l, by simp [hw, ha]⟩
  rcases o' with _ | o'
  · obtain ⟨m, hm⟩ := w.exists_label (l₁ := l₁ ++ [some i]) (l₂ := some l :: l₂) (by simp [hw])
    rw [StendhalAlgebra.braid_red_middle P lam hw (m := m)
      (by simpa [redCount_eq_card] using hm) ha]
    split_ifs
    · simp only [Finset.sum_mul, Finset.mul_sum]
      exact sum_mem fun c _ => by simpa using H w h0 h2 c 0 _
    · simp
  · rw [StendhalAlgebra.braid_black P lam hw ha]
    split_ifs
    · simp only [KLR.dividedDiff, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        Finset.smul_sum]
      refine sum_mem fun c _ => sum_mem fun d _ => Submodule.smul_mem _ _ ?_
      convert H w h0 h2 d (c 1) (c 0 - 1 - d) using 4
      rw [mul_assoc, mul_assoc,
        (Commute.pow_pow (StendhalAlgebra.x_mul_x P lam (p + 1) (p + 2)) _ _).eq]
    · simp

/-- The defects of the slides of a dot between two factors: they need a black strand. -/
lemma mul_dot_mul_mem {S : Submodule k (StendhalAlgebra P lam ν)} {L R : StendhalAlgebra P lam ν}
    (H : ∀ w, IsBlackAt p w → IsBlackAt (p + 1) w → L * e P lam w * R ∈ S) :
    L * (tau P lam ν p * x P lam ν p - x P lam ν (p + 1) * tau P lam ν p) * R ∈ S ∧
      L * (x P lam ν p * tau P lam ν p - tau P lam ν p * x P lam ν (p + 1)) * R ∈ S := by
  classical
  rcases lt_or_ge (p + 1) (KLR.size ν + ℓ) with h | h
  swap
  · simp [StendhalAlgebra.tau_out P lam h]
  constructor <;>
  · refine mul_mul_mem_of_forall fun w => ?_
    obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ h
    simp only [StendhalAlgebra.tau_mul_x_left P lam hw ha,
      StendhalAlgebra.x_mul_tau_left P lam hw ha]
    split_ifs with ho
    · obtain ⟨rfl, ho⟩ := ho
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      exact H w ⟨i, by simp [hw, ha]⟩ ⟨i, by simp [hw, ha]⟩
    · simp

/-- A dot or crossing away from a slide passes it. -/
lemma commute_slide {h : StendhalAlgebra P lam ν} (hd : c + m ≤ a ∨ a + n < c) (hh : h ∈
    windowAlg P lam ν c m) :
    Commute h (slide P lam ν a n) :=
  commute_windowAlg (a := a) (n := n + 1) (by omega) hh (slide_mem_windowAlg le_rfl n (by omega))

/-- A dot or crossing away from a slide back passes it. -/
lemma commute_slideBack {h : StendhalAlgebra P lam ν} (hd : c + m ≤ a ∨ a + n < c) (hh : h ∈
    windowAlg P lam ν c m) :
    Commute h (slideBack P lam ν a n) :=
  commute_windowAlg (a := a) (n := n + 1) (by omega) hh
    (slideBack_mem_windowAlg le_rfl n (by omega))

/-- A crossing in the window passes a slide. -/
theorem slide_mul_tau (h₁ : a ≤ p) (h₂ : p + 2 ≤ a + n) :
    slide P lam ν a n * tau P lam ν p - tau P lam ν (p + 1) * slide P lam ν a n ∈
      badSpan (windowAlg P lam ν (a + 1) n) (a + n) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨t, rfl⟩ : ∃ t, n = s + 2 + t := ⟨n - s - 2, by omega⟩
  have hR : slide P lam ν (a + s + 2) t * tau P lam ν (a + s) =
      tau P lam ν (a + s) * slide P lam ν (a + s + 2) t :=
    (commute_slide (c := a + s) (m := 2) (by omega) (tau_mem_windowAlg le_rfl (by omega))).eq.symm
  have hL : tau P lam ν (a + s + 1) * slide P lam ν a s =
      slide P lam ν a s * tau P lam ν (a + s + 1) :=
    (commute_slide (c := a + s + 1) (m := 2) (by omega) (tau_mem_windowAlg le_rfl (by omega))).eq
  have hd : slide P lam ν a (s + 2 + t) * tau P lam ν (a + s) -
      tau P lam ν (a + s + 1) * slide P lam ν a (s + 2 + t) = slide P lam ν a s *
        (tau P lam ν (a + s) * tau P lam ν (a + s + 1) * tau P lam ν (a + s) -
          tau P lam ν (a + s + 1) * tau P lam ν (a + s) * tau P lam ν (a + s + 1)) *
        slide P lam ν (a + s + 2) t := by
    have hsl : slide P lam ν a (s + 2 + t) = slide P lam ν a s *
        (tau P lam ν (a + s) * tau P lam ν (a + s + 1)) * slide P lam ν (a + s + 2) t := by
      rw [slide_add, slide_add]
      simp [slide, Nat.add_assoc]
    rw [hsl, mul_assoc _ _ (tau P lam ν (a + s)), hR, ← mul_assoc (tau P lam ν (a + s + 1)),
      ← mul_assoc (tau P lam ν (a + s + 1)), hL]
    noncomm_ring
  rw [hd]
  refine mul_braid_mul_mem fun w _ hw i j l => ?_
  rw [← mul_assoc (slide P lam ν a s), mul_assoc _ (e P lam w), ← mul_assoc (slide P lam ν a s),
    mul_assoc _ (x P lam ν (a + s + 2) ^ l), show a + (s + 2 + t) = a + s + 2 + t by omega]
  refine badSpan_mono (windowAlg_mono (c := a + s + 2) (m := t + 1) (by omega) (by omega)) ?_
  refine windowAlg_mul_mem_badSpan (c := a) (m := s + 2) (Or.inl (by omega)) (Or.inl (by omega))
    (mul_mem (slide_mem_windowAlg le_rfl s (by omega)) (mul_mem
      (pow_mem (x_mem_windowAlg (by omega) (by omega)) i)
      (pow_mem (x_mem_windowAlg (by omega) (by omega)) j))) ?_
  exact mul_mem_badSpan_left (pow_mem (x_mem_windowAlg le_rfl (by omega)) l)
    (e_mul_slide_mem t _ w hw)

/-- A crossing in the window passes a slide back. -/
theorem slideBack_mul_tau (h₁ : a ≤ p) (h₂ : p + 2 ≤ a + n) :
    slideBack P lam ν a n * tau P lam ν (p + 1) - tau P lam ν p * slideBack P lam ν a n ∈
      badSpan (windowAlg P lam ν a n) a := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨t, rfl⟩ : ∃ t, n = s + 2 + t := ⟨n - s - 2, by omega⟩
  have hR : slideBack P lam ν a s * tau P lam ν (a + s + 1) =
      tau P lam ν (a + s + 1) * slideBack P lam ν a s :=
    (commute_slideBack (c := a + s + 1) (m := 2) (by omega)
      (tau_mem_windowAlg le_rfl (by omega))).eq.symm
  have hL : tau P lam ν (a + s) * slideBack P lam ν (a + s + 2) t =
      slideBack P lam ν (a + s + 2) t * tau P lam ν (a + s) :=
    (commute_slideBack (c := a + s) (m := 2) (by omega) (tau_mem_windowAlg le_rfl (by omega))).eq
  have hd : slideBack P lam ν a (s + 2 + t) * tau P lam ν (a + s + 1) -
      tau P lam ν (a + s) * slideBack P lam ν a (s + 2 + t) = -(slideBack P lam ν (a + s + 2) t *
        (tau P lam ν (a + s) * tau P lam ν (a + s + 1) * tau P lam ν (a + s) -
          tau P lam ν (a + s + 1) * tau P lam ν (a + s) * tau P lam ν (a + s + 1)) *
        slideBack P lam ν a s) := by
    have hsl : slideBack P lam ν a (s + 2 + t) = slideBack P lam ν (a + s + 2) t *
        (tau P lam ν (a + s + 1) * tau P lam ν (a + s)) * slideBack P lam ν a s := by
      rw [slideBack_add, slideBack_add]
      simp [slideBack, Nat.add_assoc, mul_assoc]
    rw [hsl, mul_assoc _ _ (tau P lam ν (a + s + 1)), hR, ← mul_assoc (tau P lam ν (a + s)),
      ← mul_assoc (tau P lam ν (a + s)), hL]
    noncomm_ring
  rw [hd]
  refine neg_mem (mul_braid_mul_mem fun w hw _ i j l => ?_)
  rw [mul_assoc (x P lam ν (a + s) ^ i),
    (Commute.mul_right (Commute.pow_pow (StendhalAlgebra.x_mul_x P lam _ _) i j)
      (Commute.pow_pow (StendhalAlgebra.x_mul_x P lam _ _) i l)).eq, mul_assoc _ (x P lam ν (a + s)
          ^ i),
    ← mul_assoc (slideBack P lam ν (a + s + 2) t), mul_assoc _ (x P lam ν (a + s) ^ i * _),
    mul_assoc (x P lam ν (a + s) ^ i)]
  refine badSpan_mono (windowAlg_mono (c := a) (m := s + 1) le_rfl (by omega)) ?_
  refine windowAlg_mul_mem_badSpan (c := a + s + 1) (m := t + 2) (Or.inr (by omega))
    (Or.inr (by omega))
    (mul_mem (slideBack_mem_windowAlg (by omega) t (by omega)) (mul_mem
      (pow_mem (x_mem_windowAlg (by omega) (by omega)) j)
      (pow_mem (x_mem_windowAlg (by omega) (by omega)) l))) ?_
  exact mul_mem_badSpan_left (pow_mem (x_mem_windowAlg (by omega) (by omega)) i)
    (e_mul_slideBack_mem s a _ hw)

/-- A dot in the window passes a slide. -/
theorem slide_mul_x (h₁ : a ≤ p) (h₂ : p < a + n) :
    slide P lam ν a n * x P lam ν p - x P lam ν (p + 1) * slide P lam ν a n ∈
      badSpan (windowAlg P lam ν (a + 1) n) (a + n) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨t, rfl⟩ : ∃ t, n = s + 1 + t := ⟨n - s - 1, by omega⟩
  have hR : slide P lam ν (a + s + 1) t * x P lam ν (a + s) =
      x P lam ν (a + s) * slide P lam ν (a + s + 1) t :=
    (commute_slide (c := a + s) (m := 1) (by omega) (x_mem_windowAlg le_rfl (by omega))).eq.symm
  have hL : x P lam ν (a + s + 1) * slide P lam ν a s =
      slide P lam ν a s * x P lam ν (a + s + 1) :=
    (commute_slide (c := a + s + 1) (m := 1) (by omega) (x_mem_windowAlg le_rfl (by omega))).eq
  have hd : slide P lam ν a (s + 1 + t) * x P lam ν (a + s) -
      x P lam ν (a + s + 1) * slide P lam ν a (s + 1 + t) = slide P lam ν a s *
        (tau P lam ν (a + s) * x P lam ν (a + s) - x P lam ν (a + s + 1) * tau P lam ν (a + s)) *
        slide P lam ν (a + s + 1) t := by
    rw [slide_add, slide, mul_assoc _ _ (x P lam ν (a + s)), Nat.add_assoc a s 1] at *
    rw [hR, ← mul_assoc (x P lam ν (a + (s + 1))), ← mul_assoc (x P lam ν (a + (s + 1))), hL]
    noncomm_ring
  rw [hd]
  refine (mul_dot_mul_mem fun w _ hw => ?_).1
  rw [show a + (s + 1 + t) = a + s + 1 + t by omega, mul_assoc]
  refine badSpan_mono (windowAlg_mono (c := a + s + 1) (m := t + 1) (by omega) (by omega)) ?_
  exact windowAlg_mul_mem_badSpan (c := a) (m := s + 1) (Or.inl (by omega)) (Or.inl (by omega))
    (slide_mem_windowAlg le_rfl s (by omega)) (e_mul_slide_mem t _ w hw)

/-- A dot in the window passes a slide back. -/
theorem slideBack_mul_x (h₁ : a ≤ p) (h₂ : p < a + n) :
    slideBack P lam ν a n * x P lam ν (p + 1) - x P lam ν p * slideBack P lam ν a n ∈
      badSpan (windowAlg P lam ν a n) a := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨t, rfl⟩ : ∃ t, n = s + 1 + t := ⟨n - s - 1, by omega⟩
  have hR : slideBack P lam ν a s * x P lam ν (a + s + 1) =
      x P lam ν (a + s + 1) * slideBack P lam ν a s :=
    (commute_slideBack (c := a + s + 1) (m := 1) (by omega)
      (x_mem_windowAlg le_rfl (by omega))).eq.symm
  have hL : x P lam ν (a + s) * slideBack P lam ν (a + s + 1) t =
      slideBack P lam ν (a + s + 1) t * x P lam ν (a + s) :=
    (commute_slideBack (c := a + s) (m := 1) (by omega) (x_mem_windowAlg le_rfl (by omega))).eq
  have hd : slideBack P lam ν a (s + 1 + t) * x P lam ν (a + s + 1) -
      x P lam ν (a + s) * slideBack P lam ν a (s + 1 + t) = -(slideBack P lam ν (a + s + 1) t *
        (x P lam ν (a + s) * tau P lam ν (a + s) - tau P lam ν (a + s) * x P lam ν (a + s + 1)) *
        slideBack P lam ν a s) := by
    have hsl : slideBack P lam ν a (s + 1 + t) = slideBack P lam ν (a + s + 1) t *
        tau P lam ν (a + s) * slideBack P lam ν a s := by
      rw [slideBack_add, slideBack, ← mul_assoc, Nat.add_assoc a s 1]
    rw [hsl, mul_assoc _ _ (x P lam ν (a + s + 1)), hR, ← mul_assoc (x P lam ν (a + s)),
      ← mul_assoc (x P lam ν (a + s)), hL]
    noncomm_ring
  rw [hd]
  refine neg_mem (mul_dot_mul_mem fun w hw _ => ?_).2
  rw [mul_assoc]
  refine badSpan_mono (windowAlg_mono (c := a) (m := s + 1) le_rfl (by omega)) ?_
  exact windowAlg_mul_mem_badSpan (c := a + s + 1) (m := t + 1) (Or.inr (by omega))
    (Or.inr (by omega))
    (slideBack_mem_windowAlg le_rfl t (by omega)) (e_mul_slideBack_mem s a _ hw)

/-- A dot on the sliding strand passes a slide, before a further slide. -/
theorem slide_mul_x_last_mul : ∀ n r : ℕ,
    (slide P lam ν a n * x P lam ν (a + n) - x P lam ν a * slide P lam ν a n) *
      slide P lam ν (a + n) r ∈ badSpan (windowAlg P lam ν (a + 1) (n + r)) (a + n + r)
  | 0, r => by simp [slide]
  | n + 1, r => by
    have hn : slide P lam ν (a + n) (r + 1) =
        tau P lam ν (a + n) * slide P lam ν (a + (n + 1)) r := by
      rw [Nat.add_comm r 1, slide_add]
      simp [slide, Nat.add_assoc]
    have hd : (slide P lam ν a (n + 1) * x P lam ν (a + (n + 1)) -
        x P lam ν a * slide P lam ν a (n + 1)) * slide P lam ν (a + (n + 1)) r =
        -(slide P lam ν a n * (x P lam ν (a + n) * tau P lam ν (a + n) -
          tau P lam ν (a + n) * x P lam ν (a + n + 1)) * slide P lam ν (a + (n + 1)) r) +
        (slide P lam ν a n * x P lam ν (a + n) - x P lam ν a * slide P lam ν a n) *
          slide P lam ν (a + n) (r + 1) := by
      rw [hn, slide, Nat.add_assoc a n 1]
      noncomm_ring
    rw [hd, show a + (n + 1) + r = a + n + 1 + r by omega, show a + (n + 1) = a + n + 1 by omega,
      show n + 1 + r = n + (r + 1) by omega]
    refine add_mem (neg_mem (mul_dot_mul_mem fun w _ hw => ?_).2) ?_
    · rw [mul_assoc]
      refine badSpan_mono (windowAlg_mono (c := a + n + 1) (m := r + 1) (by omega) (by omega)) ?_
      exact windowAlg_mul_mem_badSpan (c := a) (m := n + 1) (Or.inl (by omega)) (Or.inl (by omega))
        (slide_mem_windowAlg le_rfl n (by omega)) (e_mul_slide_mem r _ w hw)
    · rw [show a + n + 1 + r = a + n + (r + 1) by omega]
      exact slide_mul_x_last_mul n (r + 1)

/-- A dot on the sliding strand passes a slide. -/
theorem slide_mul_x_last :
    slide P lam ν a n * x P lam ν (a + n) - x P lam ν a * slide P lam ν a n ∈
      badSpan (windowAlg P lam ν (a + 1) n) (a + n) := by
  simpa [slide] using slide_mul_x_last_mul (P := P) (lam := lam) (ν := ν) (a := a) n 0

/-- A dot on the strand sliding back passes the slide, after a further one. -/
theorem slideBack_mul_x_first_mul : ∀ n r : ℕ,
    (slideBack P lam ν (a + r) n * x P lam ν (a + r) -
        x P lam ν (a + r + n) * slideBack P lam ν (a + r) n) * slideBack P lam ν a r ∈
      badSpan (windowAlg P lam ν a (n + r)) a
  | 0, r => by simp [slideBack]
  | n + 1, r => by
    have h1 : slideBack P lam ν (a + r) (n + 1) =
        slideBack P lam ν (a + r + 1) n * tau P lam ν (a + r) := by
      rw [Nat.add_comm n 1, slideBack_add]
      simp [slideBack]
    have hd : (slideBack P lam ν (a + r) (n + 1) * x P lam ν (a + r) -
        x P lam ν (a + r + (n + 1)) * slideBack P lam ν (a + r) (n + 1)) * slideBack P lam ν a r =
        slideBack P lam ν (a + r + 1) n * (tau P lam ν (a + r) * x P lam ν (a + r) -
          x P lam ν (a + r + 1) * tau P lam ν (a + r)) * slideBack P lam ν a r +
        (slideBack P lam ν (a + (r + 1)) n * x P lam ν (a + (r + 1)) -
          x P lam ν (a + (r + 1) + n) * slideBack P lam ν (a + (r + 1)) n) *
          slideBack P lam ν a (r + 1) := by
      rw [h1, slideBack, show a + r + (n + 1) = a + (r + 1) + n by omega, Nat.add_assoc a r 1]
      noncomm_ring
    rw [hd, show n + 1 + r = n + (r + 1) by omega]
    refine add_mem ((mul_dot_mul_mem fun w hw _ => ?_).1) (slideBack_mul_x_first_mul n (r + 1))
    rw [mul_assoc]
    refine badSpan_mono (windowAlg_mono (c := a) (m := r + 1) le_rfl (by omega)) ?_
    exact windowAlg_mul_mem_badSpan (c := a + r + 1) (m := n + 1) (Or.inr (by omega))
      (Or.inr (by omega)) (slideBack_mem_windowAlg le_rfl n (by omega))
      (e_mul_slideBack_mem r a _ hw)

/-- A dot on the strand sliding back passes the slide. -/
theorem slideBack_mul_x_first :
    slideBack P lam ν a n * x P lam ν a - x P lam ν (a + n) * slideBack P lam ν a n ∈
      badSpan (windowAlg P lam ν a n) a := by
  simpa [slideBack] using slideBack_mul_x_first_mul (P := P) (lam := lam) (ν := ν) (a := a) n 0

/-- Vertical strands pass a slide, which moves a black strand next to the sliding one. -/
lemma slide_mul_e (w : Triple ν ℓ) (hw : IsBlackAt (a + n) w) :
    slide P lam ν a (n + 1) * e P lam w = 0 ∨
      ∃ w', IsBlackAt (a + n + 1) w' ∧
        slide P lam ν a (n + 1) * e P lam w = e P lam w' * slide P lam ν a (n + 1) := by
  suffices h : ∀ (m : ℕ) (w : Triple ν ℓ), m ≤ n → IsBlackAt (a + n + 1) w →
      ∃ w', IsBlackAt (a + n + 1) w' ∧
        slide P lam ν a m * e P lam w = e P lam w' * slide P lam ν a m by
    rcases lt_or_ge (a + n + 1) (KLR.size ν + ℓ) with hlt | hlt
    · obtain ⟨w', h', he⟩ := h n (w.swap (a + n)) le_rfl (hw.swap_succ hlt)
      refine Or.inr ⟨w', h', ?_⟩
      rw [slide, mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc, he, mul_assoc]
    · exact Or.inl (by simp [slide, StendhalAlgebra.tau_out P lam hlt])
  intro m
  induction m with
  | zero => exact fun w _ hw => ⟨w, hw, by simp [slide]⟩
  | succ m ih =>
    intro w hm hw
    obtain ⟨w', h', he⟩ := ih (w.swap (a + m)) (by omega) (hw.swap (by omega) (by omega))
    exact ⟨w', h', by rw [slide, mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc, he, mul_assoc]⟩

/-- Vertical strands pass a slide back, which moves a black strand next to the sliding one. -/
lemma slideBack_mul_e (w : Triple ν ℓ) (hw : IsBlackAt (a + 1) w) :
    ∃ w', IsBlackAt a w' ∧
      slideBack P lam ν a (n + 1) * e P lam w = e P lam w' * slideBack P lam ν a (n + 1) := by
  induction n with
  | zero => exact ⟨w.swap a, hw.swap_pred, by simp [slideBack, StendhalAlgebra.tau_mul_e]⟩
  | succ n ih =>
    obtain ⟨w', h', he⟩ := ih
    refine ⟨w'.swap (a + (n + 1)), h'.swap (by omega) (by omega), ?_⟩
    rw [slideBack, mul_assoc, he, ← mul_assoc, StendhalAlgebra.tau_mul_e, mul_assoc]

/-- A slide carries the window along, up to what factors through a black strand at its edge. -/
theorem exists_slide_mul_sub_mem {u : StendhalAlgebra P lam ν} (hu : u ∈ windowAlg P lam ν a n) :
    ∃ u' ∈ windowAlg P lam ν (a + 1) n, slide P lam ν a n * u - u' * slide P lam ν a n ∈
      badSpan (windowAlg P lam ν (a + 1) n) (a + n) := by
  induction hu using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩
    · exact ⟨_, x_mem_windowAlg (by omega) (by omega), slide_mul_x h1 h2⟩
    · exact ⟨_, tau_mem_windowAlg (by omega) (by omega), slide_mul_tau h1 (by omega)⟩
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.commutes]⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨⟨u, hu, h⟩, ⟨u', hu', h'⟩⟩ := And.intro hg hg'
    exact ⟨u + u', add_mem hu hu', by simpa [mul_add, add_mul, add_sub_add_comm] using add_mem h h'⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨⟨u, hu, h⟩, ⟨u', hu', h'⟩⟩ := And.intro hg hg'
    refine ⟨u * u', mul_mem hu hu', ?_⟩
    rw [show slide P lam ν a n * (g * g') - u * u' * slide P lam ν a n =
      (slide P lam ν a n * g - u * slide P lam ν a n) * g' +
        u * (slide P lam ν a n * g' - u' * slide P lam ν a n) by noncomm_ring]
    exact add_mem (mul_mem_badSpan_right h _) (mul_mem_badSpan_left hu h')

/-- A slide back carries the window along, up to what factors through a black strand at its
edge. -/
theorem exists_slideBack_mul_sub_mem {u : StendhalAlgebra P lam ν} (hu : u ∈
    windowAlg P lam ν (a + 1) n) :
    ∃ u' ∈ windowAlg P lam ν a n, slideBack P lam ν a n * u - u' * slideBack P lam ν a n ∈
      badSpan (windowAlg P lam ν a n) a := by
  induction hu using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩ <;>
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    · exact ⟨_, x_mem_windowAlg (by omega) (by omega), slideBack_mul_x (by omega) (by omega)⟩
    · exact ⟨_, tau_mem_windowAlg (by omega) (by omega), slideBack_mul_tau (by omega) (by omega)⟩
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.commutes]⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨⟨u, hu, h⟩, ⟨u', hu', h'⟩⟩ := And.intro hg hg'
    exact ⟨u + u', add_mem hu hu', by simpa [mul_add, add_mul, add_sub_add_comm] using add_mem h h'⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨⟨u, hu, h⟩, ⟨u', hu', h'⟩⟩ := And.intro hg hg'
    refine ⟨u * u', mul_mem hu hu', ?_⟩
    rw [show slideBack P lam ν a n * (g * g') - u * u' * slideBack P lam ν a n =
      (slideBack P lam ν a n * g - u * slideBack P lam ν a n) * g' +
        u * (slideBack P lam ν a n * g' - u' * slideBack P lam ν a n) by noncomm_ring]
    exact add_mem (mul_mem_badSpan_right h _) (mul_mem_badSpan_left hu h')

/-- A slide keeps what factors through a black strand at the edge. -/
theorem slide_mul_mem_badSpan {y : StendhalAlgebra P lam ν} (hy : y ∈
    badSpan (windowAlg P lam ν a (n + 1)) (a + n)) :
    slide P lam ν a (n + 1) * y ∈ badSpan (windowAlg P lam ν (a + 1) (n + 1)) (a + n + 1) := by
  refine badSpan_induction (P := P) (lam := lam) (ν := ν)
    (LinearMap.mulLeft k (slide P lam ν a (n + 1))) (fun u hu w hw z => ?_) hy
  obtain ⟨u', hu', h⟩ := exists_slide_mul_sub_mem hu
  rw [LinearMap.mulLeft_apply, show slide P lam ν a (n + 1) * (u * e P lam w * z) =
    (slide P lam ν a (n + 1) * u - u' * slide P lam ν a (n + 1)) * (e P lam w * z) +
      u' * (slide P lam ν a (n + 1) * e P lam w) * z by noncomm_ring]
  refine add_mem (mul_mem_badSpan_right h _) ?_
  rcases slide_mul_e (P := P) (lam := lam) w hw with he | ⟨w', h', he⟩
  · rw [he, mul_zero, zero_mul]
    exact zero_mem _
  · rw [he, ← mul_assoc, mul_assoc _ (slide P lam ν a (n + 1)) z]
    exact mem_badSpan hu' h' _

/-- A slide back keeps what factors through a black strand at the edge. -/
theorem slideBack_mul_mem_badSpan {y : StendhalAlgebra P lam ν} (hy : y ∈
    badSpan (windowAlg P lam ν (a + 1) (n + 1)) (a + 1)) :
    slideBack P lam ν a (n + 1) * y ∈ badSpan (windowAlg P lam ν a (n + 1)) a := by
  refine badSpan_induction (P := P) (lam := lam) (ν := ν)
    (LinearMap.mulLeft k (slideBack P lam ν a (n + 1)))
    (fun u hu w hw z => ?_) hy
  obtain ⟨u', hu', h⟩ := exists_slideBack_mul_sub_mem hu
  rw [LinearMap.mulLeft_apply, show slideBack P lam ν a (n + 1) * (u * e P lam w * z) =
    (slideBack P lam ν a (n + 1) * u - u' * slideBack P lam ν a (n + 1)) * (e P lam w * z) +
      u' * (slideBack P lam ν a (n + 1) * e P lam w) * z by noncomm_ring]
  refine add_mem (mul_mem_badSpan_right h _) ?_
  obtain ⟨w', h', he⟩ := slideBack_mul_e (P := P) (lam := lam) (n := n) w hw
  rw [he, ← mul_assoc, mul_assoc _ (slideBack P lam ν a (n + 1)) z]
  exact mem_badSpan hu' h' _

/-- The crossing of two strands that slide together passes them, before further slides. -/
theorem slide_slide_mul_tau_mul : ∀ n r : ℕ,
    (slide P lam ν (a + 1) n * slide P lam ν a n * tau P lam ν (a + n) -
        tau P lam ν a * (slide P lam ν (a + 1) n * slide P lam ν a n)) *
      (slide P lam ν (a + n + 1) r * slide P lam ν (a + n) r) ∈
      badSpan (windowAlg P lam ν (a + 2) (n + r)) (a + n + r + 1)
  | 0, r => by simp [slide]
  | n + 1, r => by
    have h1 : tau P lam ν (a + n + 1) * slide P lam ν a n =
        slide P lam ν a n * tau P lam ν (a + n + 1) :=
      (commute_slide (c := a + n + 1) (m := 2) (by omega)
        (tau_mem_windowAlg le_rfl (by omega))).eq
    have hCC : slide P lam ν (a + 1) (n + 1) * slide P lam ν a (n + 1) =
        slide P lam ν (a + 1) n * slide P lam ν a n *
          (tau P lam ν (a + n + 1) * tau P lam ν (a + n)) := by
      rw [slide, slide, show a + 1 + n = a + n + 1 by omega, mul_assoc (slide P lam ν (a + 1) n),
        ← mul_assoc (tau P lam ν (a + n + 1)), h1]
      simp only [mul_assoc]
    have hRR : slide P lam ν (a + n + 1) (r + 1) * slide P lam ν (a + n) (r + 1) =
        tau P lam ν (a + n + 1) * tau P lam ν (a + n) *
          (slide P lam ν (a + n + 2) r * slide P lam ν (a + n + 1) r) := by
      have hc : slide P lam ν (a + n + 2) r * tau P lam ν (a + n) =
          tau P lam ν (a + n) * slide P lam ν (a + n + 2) r :=
        (commute_slide (c := a + n) (m := 2) (by omega)
          (tau_mem_windowAlg le_rfl (by omega))).eq.symm
      rw [Nat.add_comm r 1, slide_add, slide_add]
      simp only [slide, one_mul, Nat.add_zero]
      rw [mul_assoc, ← mul_assoc (slide P lam ν (a + n + 2) r), hc]
      simp only [mul_assoc]
    have hd : (slide P lam ν (a + 1) (n + 1) * slide P lam ν a (n + 1) * tau P lam ν (a + n + 1) -
        tau P lam ν a * (slide P lam ν (a + 1) (n + 1) * slide P lam ν a (n + 1))) *
        (slide P lam ν (a + n + 2) r * slide P lam ν (a + n + 1) r) =
        -(slide P lam ν (a + 1) n * slide P lam ν a n *
          (tau P lam ν (a + n) * tau P lam ν (a + n + 1) * tau P lam ν (a + n) -
            tau P lam ν (a + n + 1) * tau P lam ν (a + n) * tau P lam ν (a + n + 1)) *
          (slide P lam ν (a + n + 2) r * slide P lam ν (a + n + 1) r)) +
        (slide P lam ν (a + 1) n * slide P lam ν a n * tau P lam ν (a + n) -
          tau P lam ν a * (slide P lam ν (a + 1) n * slide P lam ν a n)) *
          (slide P lam ν (a + n + 1) (r + 1) * slide P lam ν (a + n) (r + 1)) := by
      rw [hCC, hRR]
      noncomm_ring
    rw [show a + (n + 1) = a + n + 1 by omega, show a + n + 1 + 1 = a + n + 2 by omega, hd,
      show n + 1 + r = n + (r + 1) by omega]
    refine add_mem (neg_mem (mul_braid_mul_mem fun w _ hw i j l => ?_)) ?_
    · rw [← mul_assoc, ← mul_assoc (slide P lam ν (a + 1) n * slide P lam ν a n),
        ← mul_assoc (slide P lam ν (a + 1) n * slide P lam ν a n), mul_assoc _ (e P lam w),
        show a + n + 1 + r + 1 = a + n + 2 + r by omega]
      refine mul_mem_badSpan_right ?_ _
      rw [mul_assoc _ (x P lam ν (a + n + 2) ^ l)]
      refine badSpan_mono (windowAlg_mono (c := a + n + 2) (m := r + 1) (by omega) (by omega)) ?_
      refine windowAlg_mul_mem_badSpan (c := a) (m := n + 2) (Or.inl (by omega))
        (Or.inl (by omega)) (mul_mem (mul_mem (slide_mem_windowAlg (by omega) n (by omega))
          (slide_mem_windowAlg le_rfl n (by omega))) (mul_mem
          (pow_mem (x_mem_windowAlg (by omega) (by omega)) i)
          (pow_mem (x_mem_windowAlg (by omega) (by omega)) j))) ?_
      exact mul_mem_badSpan_left (pow_mem (x_mem_windowAlg le_rfl (by omega)) l)
        (e_mul_slide_mem r _ w hw)
    · rw [show a + n + 1 + r + 1 = a + n + (r + 1) + 1 by omega]
      exact slide_slide_mul_tau_mul n (r + 1)

/-- The crossing of two strands that slide together passes them. -/
theorem slide_slide_mul_tau :
    slide P lam ν (a + 1) n * slide P lam ν a n * tau P lam ν (a + n) -
      tau P lam ν a * (slide P lam ν (a + 1) n * slide P lam ν a n) ∈
      badSpan (windowAlg P lam ν (a + 2) n) (a + n + 1) := by
  simpa [slide] using slide_slide_mul_tau_mul (P := P) (lam := lam) (ν := ν) (a := a) n 0

/-- The crossing of two strands that slide back together passes them, after further slides. -/
theorem slideBack_slideBack_mul_tau_mul : ∀ n r : ℕ,
    (slideBack P lam ν (a + r) n * slideBack P lam ν (a + r + 1) n * tau P lam ν (a + r) -
        tau P lam ν (a + r + n) *
          (slideBack P lam ν (a + r) n * slideBack P lam ν (a + r + 1) n)) *
      (slideBack P lam ν a r * slideBack P lam ν (a + 1) r) ∈
          badSpan (windowAlg P lam ν a (n + r)) a
  | 0, r => by simp [slideBack]
  | n + 1, r => by
    have h1 : tau P lam ν (a + r) * slideBack P lam ν (a + r + 2) n =
        slideBack P lam ν (a + r + 2) n * tau P lam ν (a + r) :=
      (commute_slideBack (c := a + r) (m := 2) (by omega)
        (tau_mem_windowAlg le_rfl (by omega))).eq
    have h2 : tau P lam ν (a + r + 1) * slideBack P lam ν a r =
        slideBack P lam ν a r * tau P lam ν (a + r + 1) :=
      (commute_slideBack (c := a + r + 1) (m := 2) (by omega)
        (tau_mem_windowAlg le_rfl (by omega))).eq
    have hCC : slideBack P lam ν (a + r) (n + 1) * slideBack P lam ν (a + r + 1) (n + 1) =
        slideBack P lam ν (a + r + 1) n * slideBack P lam ν (a + r + 2) n *
          (tau P lam ν (a + r) * tau P lam ν (a + r + 1)) := by
      rw [Nat.add_comm n 1, slideBack_add, slideBack_add]
      simp only [slideBack, mul_one, Nat.add_zero]
      rw [mul_assoc, ← mul_assoc (tau P lam ν (a + r)), h1]
      simp only [mul_assoc]
    have hRR : slideBack P lam ν a (r + 1) * slideBack P lam ν (a + 1) (r + 1) =
        tau P lam ν (a + r) * tau P lam ν (a + r + 1) *
          (slideBack P lam ν a r * slideBack P lam ν (a + 1) r) := by
      rw [slideBack, slideBack, show a + 1 + r = a + r + 1 by omega, mul_assoc,
        ← mul_assoc (slideBack P lam ν a r), ← h2]
      simp only [mul_assoc]
    have hd : (slideBack P lam ν (a + r) (n + 1) * slideBack P lam ν (a + r + 1) (n + 1) *
          tau P lam ν (a + r) - tau P lam ν (a + r + (n + 1)) *
            (slideBack P lam ν (a + r) (n + 1) * slideBack P lam ν (a + r + 1) (n + 1))) *
        (slideBack P lam ν a r * slideBack P lam ν (a + 1) r) =
        slideBack P lam ν (a + r + 1) n * slideBack P lam ν (a + r + 2) n *
          (tau P lam ν (a + r) * tau P lam ν (a + r + 1) * tau P lam ν (a + r) -
            tau P lam ν (a + r + 1) * tau P lam ν (a + r) * tau P lam ν (a + r + 1)) *
          (slideBack P lam ν a r * slideBack P lam ν (a + 1) r) +
        (slideBack P lam ν (a + (r + 1)) n * slideBack P lam ν (a + (r + 1) + 1) n *
            tau P lam ν (a + (r + 1)) - tau P lam ν (a + (r + 1) + n) *
              (slideBack P lam ν (a + (r + 1)) n * slideBack P lam ν (a + (r + 1) + 1) n)) *
          (slideBack P lam ν a (r + 1) * slideBack P lam ν (a + 1) (r + 1)) := by
      rw [hCC, hRR, show a + r + (n + 1) = a + r + 1 + n by omega,
        show a + (r + 1) = a + r + 1 by omega, show a + r + 1 + 1 = a + r + 2 by omega]
      noncomm_ring
    rw [hd, show n + 1 + r = n + (r + 1) by omega]
    refine add_mem (mul_braid_mul_mem fun w hw _ i j l => ?_)
      (slideBack_slideBack_mul_tau_mul n (r + 1))
    rw [mul_assoc (x P lam ν (a + r) ^ i),
      (Commute.mul_right (Commute.pow_pow (StendhalAlgebra.x_mul_x P lam _ _) i j)
        (Commute.pow_pow (StendhalAlgebra.x_mul_x P lam _ _) i l)).eq,
      mul_assoc _ (x P lam ν (a + r) ^ i), ← mul_assoc (slideBack P lam ν (a + r + 1) n * _),
      mul_assoc _ (x P lam ν (a + r) ^ i * _), mul_assoc (x P lam ν (a + r) ^ i),
      ← mul_assoc (e P lam w)]
    refine badSpan_mono (windowAlg_mono (c := a) (m := r + 1) le_rfl (by omega)) ?_
    refine windowAlg_mul_mem_badSpan (c := a + r + 1) (m := n + 2) (Or.inr (by omega))
      (Or.inr (by omega))
      (mul_mem (mul_mem (slideBack_mem_windowAlg le_rfl n (by omega))
        (slideBack_mem_windowAlg (by omega) n (by omega))) (mul_mem
        (pow_mem (x_mem_windowAlg (by omega) (by omega)) j)
        (pow_mem (x_mem_windowAlg (by omega) (by omega)) l))) ?_
    exact mul_mem_badSpan_left (pow_mem (x_mem_windowAlg (by omega) (by omega)) i)
      (mul_mem_badSpan_right (e_mul_slideBack_mem r a _ hw) _)

/-- The crossing of two strands that slide back together passes them. -/
theorem slideBack_slideBack_mul_tau :
    slideBack P lam ν a n * slideBack P lam ν (a + 1) n * tau P lam ν a -
      tau P lam ν (a + n) * (slideBack P lam ν a n * slideBack P lam ν (a + 1) n) ∈
      badSpan (windowAlg P lam ν a n) a := by
  simpa [slideBack] using slideBack_slideBack_mul_tau_mul (P := P) (lam := lam) (ν := ν) (a := a) n
      0

end FloerLinks.Webster.Stendhal

end
