import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.SaddleShape

/-!
# The square of a saddle

Over the square of a saddle each level but that of the change consists of arcs, so that no
component of its link lies wholly over the square.

## Main results

* `Knot.exists_half_eq_of_profile`;
* `Canon.LinkCobordism.IsSaddleShape.exists_notMem_square`.
-/

noncomputable section

open scoped Manifold
open Real Set Diagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A function of period one takes equal values at two parameters a half apart. -/
theorem exists_eq_add_half {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ t, f (t + 1) = f t) :
    ∃ t, f (t + 1 / 2) = f t := by
  set g : ℝ → ℝ := fun t => f (t + 1 / 2) - f t
  have hg : Continuous g := by fun_prop
  have h2 : g (1 / 2) = -g 0 := by
    simp only [g]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num, hper, zero_add]
    ring
  obtain ⟨t, ht⟩ : ∃ t, g t = 0 := by
    rcases le_total (g 0) 0 with h | h
    · exact intermediate_value_univ 0 (1 / 2) hg ⟨h, by linarith⟩
    · exact intermediate_value_univ (1 / 2) 0 hg ⟨by linarith, h⟩
  exact ⟨t, sub_eq_zero.1 ht⟩

/-- A continuous closed curve of the square on the curve of a through or cut profile takes a
place twice, half a turn apart. -/
theorem exists_half_eq_of_profile {γ : ℝ → ℝ} (hγ : IsThroughProfile γ ∨ IsCutProfile γ)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (hpp : ∀ t, p (t + 1) = p t)
    (hqp : ∀ t, q (t + 1) = q t) (hq1 : ∀ t, q t ∈ Icc (-1 : ℝ) 1)
    (hon : ∀ t, p t ^ 2 = γ (q t)) : ∃ t, p (t + 1 / 2) = p t ∧ q (t + 1 / 2) = q t := by
  rcases hγ with h | ⟨q₁, q₂, hq₁, h12, hq₂, h⟩
  · have hne : ∀ t, p t ≠ 0 := fun t e => by
      have := h _ (hq1 t)
      rw [← hon, e] at this
      simp at this
    obtain ⟨t, ht⟩ := exists_eq_add_half hq hqp
    refine ⟨t, ?_, ht⟩
    have hsq : p (t + 1 / 2) ^ 2 = p t ^ 2 := by rw [hon, hon, ht]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · obtain ⟨u, hu⟩ : ∃ u, p u = 0 := by
        rcases le_total (p t) 0 with h0 | h0
        · exact intermediate_value_univ t (t + 1 / 2) hp ⟨h0, by linarith⟩
        · exact intermediate_value_univ (t + 1 / 2) t hp ⟨by linarith, h0⟩
      exact absurd hu (hne u)
  · have hout : ∀ t, q t ≤ q₁ ∨ q₂ ≤ q t := fun t => by
      by_contra hc
      push Not at hc
      exact absurd ((h _ (hq1 t)).1.2 ⟨hc.1, hc.2⟩) (not_lt.2 (hon t ▸ sq_nonneg _))
    have hall : (∀ t, q t ≤ q₁) ∨ ∀ t, q₂ ≤ q t := by
      by_contra hc'
      push Not at hc'
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hc'
      have ha' : q₂ ≤ q a := (hout a).resolve_left (not_le.2 ha)
      have hb' : q b ≤ q₁ := (hout b).resolve_right (not_le.2 hb)
      obtain ⟨u, hu⟩ := intermediate_value_univ b a hq
        (show (q₁ + q₂) / 2 ∈ Icc (q b) (q a) from ⟨by linarith, by linarith⟩)
      rcases hout u with h' | h' <;> linarith
    have hzero : ∀ t, q t = q₁ ∨ q t = q₂ → p t = 0 := fun t e => by
      have := ((h _ (hq1 t)).2).2 e
      rw [← hon] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    -- a coordinate along the folded arc
    have key : ∀ d : ℝ → ℝ, Continuous d → (∀ t, 0 ≤ d t) → (∀ t, d (t + 1) = d t) →
        (∀ t, d t = 0 → p t = 0) → (∀ s t, d s = d t → q s = q t) →
        (∀ s t, d s = d t → d s ≠ 0 → p s ≠ 0) →
        ∃ t, p (t + 1 / 2) = p t ∧ q (t + 1 / 2) = q t := by
      intro d hd hd0 hdp hdz hdq hdn
      set u : ℝ → ℝ := fun t => if 0 ≤ p t then d t else -d t
      have hu : Continuous u := by
        refine continuous_if (fun t ht => ?_) hd.continuousOn hd.neg.continuousOn
        have ht0 : p t = 0 := (frontier_le_subset_eq continuous_const hp ht).symm
        suffices d t = 0 by rw [this, neg_zero]
        by_contra hne
        exact hdn t t rfl hne ht0
      obtain ⟨t, ht⟩ := exists_eq_add_half hu fun t => by simp only [u, hpp, hdp]
      refine ⟨t, ?_, ?_⟩ <;> simp only [u] at ht <;>
        split_ifs at ht with h₁ h₂ h₂
      all_goals first
        | exact hdq _ _ ht
        | exact hdq _ _ (neg_injective ht)
        | (have hd1 : d (t + 1 / 2) = d t := by first | exact ht | exact neg_injective ht
           have hsq : p (t + 1 / 2) ^ 2 = p t ^ 2 := by rw [hon, hon, hdq _ _ hd1]
           rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
           · exact e
           · linarith)
        | (have := hd0 (t + 1 / 2)
           have := hd0 t
           have e₁ : d (t + 1 / 2) = 0 := by linarith
           have e₂ : d t = 0 := by linarith
           first
           | rw [hdz _ e₁, hdz _ e₂]
           | exact hdq _ _ (e₁.trans e₂.symm))
    have hn : ∀ {t : ℝ}, p t = 0 → q t = q₁ ∨ q t = q₂ := fun {t} e => by
      refine ((h _ (hq1 t)).2).1 ?_
      rw [← hon, e]
      simp
    rcases hall with hl | hr
    · refine key (fun t => q₁ - q t) (by fun_prop) (fun t => by linarith [hl t])
        (fun t => by simp only [hqp]) (fun t e => hzero t (.inl (by linarith)))
        (fun _ _ e => by linarith) fun t _ _ hne e => hne ?_
      rcases hn e with e' | e'
      · linarith
      · linarith [hl t]
    · refine key (fun t => q t - q₂) (by fun_prop) (fun t => by linarith [hr t])
        (fun t => by simp only [hqp]) (fun t e => hzero t (.inr (by linarith)))
        (fun _ _ e => by linarith) fun t _ _ hne e => hne ?_
      rcases hn e with e' | e'
      · linarith [hr t]
      · linarith

end Knot

namespace Canon.LinkCobordism.IsSaddleShape

open _root_.Knot

variable {L₀ L₁ : Canon.Link} {S : Canon.LinkCobordism L₀ L₁} {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ}
  {h τ σ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- No component of a level other than that of the change lies wholly over the square. -/
theorem exists_notMem_square (hS : S.IsSaddleShape e h τ σ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ τ) {L : Canon.Link} (hL : ∀ x, x ∈ L.image ↔ (x, t) ∈ S.carrier)
    (i : Fin L.numComponents) : ∃ u, L.shadow i u ∉ e.symm ⁻¹' profileSquare := by
  by_contra hall
  push Not at hall
  set z : ℝ → ℝ × ℝ := fun u => e.symm (L.shadow i u)
  have hz : ∀ u, z u ∈ profileSquare ∧ L.curve i u 2 = h ∧ (z u).1 ^ 2 = γ (z u).2 t := fun u =>
    have hu := (hS.inside t ht _ (hall u)).1 ((hL _).1 (mem_iUnion.2 ⟨i, u, rfl⟩))
    ⟨hall u, hu.1, hu.2⟩
  have hzc : Continuous z := by
    have hL' := (L.smooth i).continuous
    exact e.symm.continuous.comp (by unfold Link.shadow; fun_prop)
  have hper : ∀ u, z (u + 1) = z u := fun u => by simp only [z, Link.shadow, L.periodic i u]
  have hshape : IsThroughProfile (fun q => γ q t) ∨ IsCutProfile fun q => γ q t := by
    have hside : σ * (t - τ) ≠ 0 := mul_ne_zero
      (by rcases hS.sign with rfl | rfl <;> norm_num) (sub_ne_zero.2 hne)
    exact hside.lt_or_gt.imp (hS.through t ht) (hS.cut t ht)
  obtain ⟨u, e₀, e₁⟩ := exists_half_eq_of_profile hshape
    (p := fun u => (z u).1) (q := fun u => (z u).2) (by fun_prop) (by fun_prop)
    (fun u => by simp only [hper]) (fun u => by simp only [hper])
    (fun u => (hz u).1.2) (fun u => (hz u).2.2)
  have he : L.shadow i (u + 1 / 2) = L.shadow i u := e.symm.injective (Prod.ext e₀ e₁)
  have hc : L.curve i (u + 1 / 2) = L.curve i u := by
    ext j
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
    · exact (hz _).2.1.trans (hz _).2.1.symm
  obtain ⟨-, k, hk⟩ := L.eq_imp _ _ _ _ hc
  have : (2 * k : ℝ) = -1 := by linarith
  have hk' : (2 * k : ℤ) = -1 := by exact_mod_cast this
  omega

end Canon.LinkCobordism.IsSaddleShape

end
