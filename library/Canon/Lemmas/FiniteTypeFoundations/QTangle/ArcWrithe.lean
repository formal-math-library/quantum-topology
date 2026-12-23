/-
The framing number of a drawn arc in the blackboard framing is its writhe.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ClosedWrithe
import Canon.Lemmas.Tangle.DepthJump
import Canon.Lemmas.Tangle.PushCrossings

/-!
# The framing number of a drawn arc is its writhe

The framing number of an arc in the blackboard framing is the number of its crossings with itself,
with signs, wherever the arc ends. For the arcs of a drawn tangle this is the writhe of the strand.

## Main results

* `FramedTangleB.framingNumber_eq_sum`: the sum of the signs of the double points.
* `FiniteTypeFoundations.QTangleDecomposition.Draws.framingNumber_eq_writhe`.
-/

open Set GaussLinking

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-- **The framing number of an arc in the blackboard framing** is the number of its double points,
with signs. -/
theorem framingNumber_eq_sum (L : FramedTangleB a c) (i : Fin a)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, L.arcFrame i t = (0, -1, 0)) (Q : Finset (ℝ × ℝ))
    (hQ : ∀ q, q ∈ Q ↔ ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ σ' ∈ Ioo (0 : ℝ) 1,
      L.arc i σ ≠ L.arc i σ' ∧ proj (L.arc i σ) = q ∧ proj (L.arc i σ') = q)
    (ε : ℝ × ℝ → ℤ) (hε : ∀ q ∈ Q, ∃ p b b', L.toTangleB.IsCross q p b b' ∧
      ε q = if (p = true ↔ b = b') then 1 else -1) :
    L.framingNumber i = ∑ q ∈ Q, ε q := by
  classical
  have hfr : IsFramedArc (L.arc i) fun _ => (0, -1, 0) := by
    have h := L.isFramedArc i
    refine ⟨h.injOn, fun t ht => ?_, rfl, rfl, h.snd_zero, h.snd_one, h.abs_snd_lt, h.eq_of_line⟩
    rw [← hL t ht]
    exact h.indep t ht
  have hjet : ∀ t ∈ Icc (0 : ℝ) 1, (L.arc i t, deriv (L.arc i) t) ∈ L.toTangleB.jets :=
    fun t ht => Or.inl ⟨i, t, ht, rfl⟩
  -- the front and the back time of a double point
  have hex : ∀ q ∈ Q, ∃ f : ℝ × ℝ, (f.1 ∈ Icc (0 : ℝ) 1 ∧ f.2 ∈ Icc (0 : ℝ) 1) ∧
      proj (L.arc i f.1) = q ∧ proj (L.arc i f.2) = q ∧ (L.arc i f.1).2.1 < (L.arc i f.2).2.1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (L.arc i s) = q → proj (L.arc i t) = q →
        (L.arc i s).2.1 < (L.arc i t).2.1 → f = (s, t)) ∧
      det2 (proj (deriv (L.arc i) f.1)) (proj (deriv (L.arc i) f.2)) ≠ 0 ∧
      Real.sign (det2 (proj (deriv (L.arc i) f.1)) (proj (deriv (L.arc i) f.2))) = ε q := by
    intro q hq
    obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne, hq₁, hq₂⟩ := (hQ q).1 hq
    obtain ⟨σ, hσ, σ', hσ', hlt, hσq, hσq'⟩ : ∃ σ ∈ Icc (0 : ℝ) 1, ∃ σ' ∈ Icc (0 : ℝ) 1,
        (L.arc i σ).2.1 < (L.arc i σ').2.1 ∧ proj (L.arc i σ) = q ∧ proj (L.arc i σ') = q := by
      have m₁ := Ioo_subset_Icc_self hσ₁
      have m₂ := Ioo_subset_Icc_self hσ₂
      rcases lt_trichotomy (L.arc i σ₁).2.1 (L.arc i σ₂).2.1 with h | h | h
      · exact ⟨σ₁, m₁, σ₂, m₂, h, hq₁, hq₂⟩
      · have hp := hq₁.trans hq₂.symm
        simp only [proj, Prod.mk.injEq] at hp
        exact absurd (Prod.ext hp.1 (Prod.ext h hp.2)) hne
      · exact ⟨σ₂, m₂, σ₁, m₁, h, hq₂, hq₁⟩
    obtain ⟨p, b, b', hcr, hεq⟩ := hε q hq
    obtain ⟨hdet, hsgn, hall⟩ := hcr.sign_of_branches (hjet σ hσ) (hjet σ' hσ') hσq hσq'
      fun e => hlt.ne (congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) e)
    refine ⟨(σ, σ'), ⟨hσ, hσ'⟩, hσq, hσq', hlt, fun s hs t ht hsq htq hst => ?_, hdet, ?_⟩
    · rcases hall _ (hjet s hs) hsq with h₁ | h₁ <;>
        rcases hall _ (hjet t ht) htq with h₂ | h₂ <;> simp only at h₁ h₂
      · exact absurd hst (by rw [h₁, h₂]; exact lt_irrefl _)
      · exact Prod.ext (hfr.injOn hσ hs h₁.symm) (hfr.injOn hσ' ht h₂.symm)
      · exact absurd hst (by rw [h₁, h₂]; exact hlt.not_gt)
      · exact absurd hst (by rw [h₁, h₂]; exact lt_irrefl _)
    · simp only [sign_pos (sub_pos.2 hlt), SignType.coe_one, one_mul] at hsgn
      rw [hεq]
      push_cast
      rw [← hsgn]
      rcases lt_or_gt_of_ne hdet with h | h
      · rw [sign_neg h, Real.sign_of_neg h]; simp
      · rw [sign_pos h, Real.sign_of_pos h]; simp
  choose! f hmem hf₁ hf₂ hy huniq hdet hsign using hex
  have hlist : ListsCrossings (L.arc i) (Q.image f) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun s hs t ht e1 e3 hlt => ?_,
      fun x hx => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact hmem q hq
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      have h := (hf₁ q hq).trans (hf₂ q hq).symm
      simpa only [proj, Prod.mk.injEq] using h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact hy q hq
    · have inner : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, r ≠ r' →
          (L.arc i r').1 = (L.arc i r).1 → (L.arc i r').2.2 = (L.arc i r).2.2 →
          r ∈ Ioo (0 : ℝ) 1 := by
        intro r hr r' hr' hne h1 h3
        refine ⟨hr.1.lt_of_ne' fun h => ?_, hr.2.lt_of_ne fun h => ?_⟩
        · exact hne (hfr.eq_of_line r' hr' r (Or.inl h) h1 h3).symm
        · exact hne (hfr.eq_of_line r' hr' r (Or.inr h) h1 h3).symm
      have hst : s ≠ t := by
        rintro rfl
        exact hlt.ne rfl
      have hp : proj (L.arc i t) = proj (L.arc i s) := Prod.ext e1.symm e3.symm
      have hq : proj (L.arc i s) ∈ Q := (hQ _).2 ⟨s, inner s hs t ht hst e1.symm e3.symm, t,
        inner t ht s hs hst.symm e1 e3, fun e => hlt.ne (by rw [e]), rfl, hp⟩
      exact Finset.mem_image.2 ⟨_, hq, huniq _ hq s hs t ht rfl hp hlt⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [det3_viewer]
      exact hdet q hq
  have hc : ContDiff ℝ 2 (L.arc i) :=
    (L.arc_contDiff i).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : Differentiable ℝ (L.arc i) := hc.differentiable (by norm_num)
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_pushLinking_eq_sum hc hfr hlist
    (fun x hx y hy e => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hy
      rw [show q = q' by rw [← hf₂ q hq, e, hf₂ q' hq']])
    (fun x hx y hy' e => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hy'
      obtain rfl : q = q' := by rw [← hf₁ q hq, e, hf₂ q' hq']
      exact (hy q hq).ne (by rw [e]))
  refine framingNumber_eq_of_forall hε₀ fun η hη => ?_
  rw [framingIntegral, pushLinking_congr (v := fun _ => (0, -1, 0)) hd hd (fun _ _ => rfl)
    (fun t ht => hL t ht) η, h η hη, mul_div_cancel_left₀ _ (by positivity),
    Finset.sum_image fun q hq q' hq' e => by rw [← hf₁ q hq, e, hf₁ q' hq'], Int.cast_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [det3_viewer, hsign q hq]

end FramedTangleB

namespace FiniteTypeFoundations.QTangleDecomposition

open TangleB

variable {X : Type} [DecidableEq X] {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- **The framing number of a drawn arc in the blackboard framing is its writhe.** -/
theorem Draws.framingNumber_eq_writhe {L : FramedTangleB a c} (hD : D.Draws e L.toTangleB)
    (hL : L.IsBlackboard) (i : Fin a) :
    L.framingNumber i = D.writhe (e.symm (Sum.inl i)) (e.symm (Sum.inl i)) := by
  obtain ⟨z, hz⟩ := hD.exists_isPictureAt
  obtain ⟨Q, ε, hQ, hQc, hε, hsum⟩ := hz.exists_doublePoints (Sum.inl i) (Sum.inl i)
  rw [hsum]
  refine L.framingNumber_eq_sum i (hL.1 i) Q (fun q => ?_) ε fun q hq => ?_
  · rw [hQ, show familyDomain (Sum.inl i : Fin a ⊕ Fin c) = Icc (0 : ℝ) 1 from rfl, interior_Icc]
    rfl
  · obtain ⟨p, b, b', h⟩ := hQc q hq
    exact ⟨p, b, b', h, hε q p b b' h⟩

end FiniteTypeFoundations.QTangleDecomposition
