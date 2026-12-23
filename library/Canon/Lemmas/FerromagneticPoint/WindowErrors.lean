/-
Errors that are found with the bonds in a window.
-/
import Canon.Lemmas.FerromagneticPoint.GateRecord

/-!
# The error of a guess, seen through a window

A bond says nothing about the relative sign of two told sets if it is erased, or if it joins two
spins that are told with the same sign.  If all bonds outside a window are of this kind, then the
error of the best guess depends on the window only.

## Main results

* `AdditionalLemmas.RandomBond.setError_eq_of_inside`: what is told outside a window does not matter.
* `AdditionalLemmas.RandomBond.dependsOn_setError`: the error depends on the bonds in the window.
* `AdditionalLemmas.RandomBond.le_noiseMean_setError_of_not_tells`: what a window does not tell is often
  guessed wrong.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {P Q : E → ℝ}
  {A S A' S' W : Set V} {H : Set E} {ρ ε : ℝ}

/-- Bonds that are erased, or join two spins that are told with the same sign, can be left out. -/
theorem toldRatio_seen (hP : ∀ e, 0 < P e ∧ P e < 1) (hAS : Disjoint A S)
    (h : ∀ e ∉ H, P e = 1 / 2 ∨ e ∈ inside ends A ∨ e ∈ inside ends S) (c : E → ZMod 2) :
    toldRatio ends (seen P H) (A ∪ S) A c = toldRatio ends P (A ∪ S) A c := by
  obtain ⟨K, hK⟩ : ∃ K, K = A ∪ S := ⟨_, rfl⟩
  have hAK : A ⊆ K := hK ▸ Set.subset_union_left
  have hSK : S ⊆ K := hK ▸ Set.subset_union_right
  rw [← hK]
  -- the factor of the bonds that are left out
  set D : ℝ := ∏ e, if e ∈ H then 1 else 2 * if c e = 0 then 1 - P e else P e with hD
  have hD₀ : 0 < D := prod_pos fun e _ => by
    have := hP e
    split_ifs <;> linarith
  have h₁ : ∀ g σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, g u = g v) → (∀ v ∈ S, g v = 0) →
      (∀ v ∈ K, σ v = 0) → noise P (c + cut ends g + cut ends σ) =
        D * noise (seen P H) (c + cut ends g + cut ends σ) := fun g σ hg hg' hσ => by
    simp only [noise, hD, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ H
    · simp only [seen, if_pos he, one_mul]
    · simp only [seen, if_neg he]
      rcases h e he with he' | he' | he'
      · rw [he']
        split_ifs <;> norm_num
      · simp only [Pi.add_apply, cut_apply, hg _ he'.1 _ he'.2, hσ _ (hAK he'.1),
          hσ _ (hAK he'.2), CharTwo.add_self_eq_zero, add_zero]
        split_ifs <;> ring
      · simp only [Pi.add_apply, cut_apply, hg' _ he'.1, hg' _ he'.2, hσ _ (hSK he'.1),
          hσ _ (hSK he'.2), add_zero]
        split_ifs <;> ring
  have h₂ : ∀ g : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, g u = g v) → (∀ v ∈ S, g v = 0) →
      toldWeight ends P K (c + cut ends g) =
        D * toldWeight ends (seen P H) K (c + cut ends g) := fun g hg hg' => by
    rw [toldWeight_eq_sum, toldWeight_eq_sum, mul_sum]
    exact sum_congr rfl fun σ hσ => h₁ g σ hg hg' (mem_filter.1 hσ).2
  have h₃ := h₂ 0 (fun _ _ _ _ => rfl) fun _ _ => rfl
  rw [map_zero, add_zero] at h₃
  rw [toldRatio, toldRatio, h₃, border, h₂ _ (fun u hu v hv => ?_) fun v hv => ?_,
    mul_div_mul_left _ _ hD₀.ne']
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hv]; rfl
  · exact Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv) _

/-- The error of the best guess in terms of the likelihood ratio. -/
theorem setError_eq (hP : ∀ e, 0 < P e ∧ P e < 1) (c : E → ZMod 2) : setError ends P A S c =
    min 1 (toldRatio ends P (A ∪ S) A c) / (1 + toldRatio ends P (A ∪ S) A c) := by
  have h := toldWeight_pos (ends := ends) (K := A ∪ S) hP c
  have h' : toldWeight ends P (A ∪ S) (c + border ends A) =
      toldWeight ends P (A ∪ S) c * toldRatio ends P (A ∪ S) A c := (mul_div_cancel₀ _ h.ne').symm
  rw [setError, h', ← mul_one_add, ← mul_div_mul_left _ (1 + _) h.ne', mul_min_of_nonneg _ _ h.le,
    mul_one]

/-- **What is told outside a window does not matter**, if all bonds outside it are erased or join
spins that are told with the same sign. -/
theorem setError_eq_of_inside (hP : ∀ e, 0 < P e ∧ P e < 1) (hQ : ∀ e, 0 < Q e ∧ Q e < 1)
    (hPQ : ∀ e ∈ inside ends W, P e = Q e) (hAS : Disjoint A S) (hAS' : Disjoint A' S')
    (hA : A' ∩ W = A ∩ W) (hS : S' ∩ W = S ∩ W)
    (h : ∀ e ∉ inside ends W, P e = 1 / 2 ∨ e ∈ inside ends A ∨ e ∈ inside ends S)
    (h' : ∀ e ∉ inside ends W, Q e = 1 / 2 ∨ e ∈ inside ends A' ∨ e ∈ inside ends S') :
    setError ends P A S = setError ends Q A' S' := by
  have h₁ : seen P (inside ends W) = seen Q (inside ends W) := funext fun e => by
    by_cases he : e ∈ inside ends W
    · simp only [seen, if_pos he, hPQ e he]
    · simp only [seen, if_neg he]
  have h₂ : ∀ v ∈ touched ends (inside ends W), v ∈ W := by
    rintro v ⟨e, he, rfl | rfl⟩
    exacts [he.1, he.2]
  have h₃ : ∀ v ∈ W, (v ∈ A ↔ v ∈ A') ∧ (v ∈ S ↔ v ∈ S') := fun v hv =>
    ⟨⟨fun hv' => (hA.symm.subset ⟨hv', hv⟩).1, fun hv' => (hA.subset ⟨hv', hv⟩).1⟩,
      fun hv' => (hS.symm.subset ⟨hv', hv⟩).1, fun hv' => (hS.subset ⟨hv', hv⟩).1⟩
  funext c
  rw [setError_eq hP, setError_eq hQ, ← toldRatio_seen hP hAS h, ← toldRatio_seen hQ hAS' h', h₁,
    toldRatio_congr (K := A ∪ S) (K' := A' ∪ S') hQ
      (fun v hv => or_congr (h₃ v (h₂ v hv)).1 (h₃ v (h₂ v hv)).2) fun v hv => (h₃ v (h₂ v hv)).1]

/-- The error depends on the bonds in the window. -/
theorem dependsOn_setError (hQ : ∀ e, 0 < Q e ∧ Q e < 1) (hAS' : Disjoint A' S')
    (h' : ∀ e ∉ H, Q e = 1 / 2 ∨ e ∈ inside ends A' ∨ e ∈ inside ends S') :
    DependsOn (setError ends Q A' S') H := fun c c' hc => by
  rw [setError_eq hQ, setError_eq hQ, ← toldRatio_seen hQ hAS' h', ← toldRatio_seen hQ hAS' h',
    dependsOn_toldRatio H _ _ hc]

/-- **What a window does not tell** is often guessed wrong. -/
theorem le_noiseMean_setError_of_not_tells [DecidableEq E] (hρ : 0 < ρ ∧ ρ < 1)
    (h : ¬Tells ends (fun _ => ρ) W A S ε) :
    ε / 2 ≤ noiseMean (seen (fun _ => ρ) (inside ends W))
      (setError ends (seen (fun _ => ρ) (inside ends W)) A S) := by
  set P := seen (fun _ => ρ) (inside ends W) with hP
  have hP₀ : ∀ e, 0 < P e ∧ P e < 1 := seen_mem (fun _ => hρ) _
  by_contra! h₁
  refine h ((tells_posterior fun _ => hρ).mono subset_rfl subset_rfl subset_rfl ?_)
  rw [← hP]
  have hw := fun c => toldWeight_pos (ends := ends) (K := A ∪ S) hP₀ c
  rw [noiseMean_setError hP₀] at h₁
  have hN : (0 : ℝ) < Fintype.card (vanishing (A ∪ S)) := Nat.cast_pos.2 Fintype.card_pos
  rw [noiseMean, sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing (A ∪ S)).subtype) _
    fun t x => ?_, div_le_iff₀ hN]
  · rw [div_lt_iff₀ (by positivity)] at h₁
    have h₂ : ∀ c, likelihood (noise P) ((cut ends).comp (vanishing (A ∪ S)).subtype) c *
        (toldWeight ends P (A ∪ S) (c + border ends A) /
          (toldWeight ends P (A ∪ S) c + toldWeight ends P (A ∪ S) (c + border ends A))) ≤
        min (toldWeight ends P (A ∪ S) c) (toldWeight ends P (A ∪ S) (c + border ends A)) :=
      fun c => by
        have h₃ := hw c
        have h₄ := hw (c + border ends A)
        change toldWeight ends P (A ∪ S) c * _ ≤ _
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        rcases le_total (toldWeight ends P (A ∪ S) c)
          (toldWeight ends P (A ∪ S) (c + border ends A)) with h₅ | h₅
        · rw [min_eq_left h₅]; nlinarith
        · rw [min_eq_right h₅]; nlinarith
    refine (sum_le_sum fun c _ => h₂ c).trans ?_
    linarith
  · have h₂ : ∀ c, toldWeight ends P (A ∪ S) (c + cut ends x) = toldWeight ends P (A ∪ S) c :=
      toldWeight_add x.2
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype, add_right_comm,
      h₂]

end AdditionalLemmas.RandomBond
