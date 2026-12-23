/-
Two rooms beside a told line.
-/
import Canon.Lemmas.FerromagneticPoint.SameWindow
import Canon.Lemmas.FerromagneticPoint.TwoSidedGates

/-!
# Two rooms beside a told line

If the spins on a line are told, up to a sign for each of its two parts, then the bonds on either
side of the line speak independently about the relative sign of the parts.

## Main definitions

* `ComparisonTheorems.RandomBond.touched`: the vertices at some of the bonds.
* `ComparisonTheorems.RandomBond.hidden`: the law of the spins that are not told.

## Main results

* `ComparisonTheorems.RandomBond.toldRatio_union`: the likelihood ratios of two rooms are multiplied.
* `ComparisonTheorems.RandomBond.toldRatio_comp`: the likelihood ratio in another network.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

section Hidden

variable {V E : Type*} {ends : E → V × V} {p : E → ℝ} {K U : Set V} {S T : Set E}

/-- The vertices at the bonds in `S`. -/
def touched (ends : E → V × V) (S : Set E) : Set V :=
  {v | ∃ e ∈ S, v = (ends e).1 ∨ v = (ends e).2}

/-- The law of the spins when those in `K` are told and the others are not. -/
noncomputable def hidden (K : Set V) (v : V) : ℝ :=
  if v ∈ K then 0 else 1 / 2

variable [Fintype V]

/-- The spins that are not told are uniform. -/
theorem noise_hidden (K : Set V) (σ : V → ZMod 2) :
    noise (hidden K) σ = if ∀ v ∈ K, σ v = 0 then noise (hidden K) 0 else 0 := by
  split_ifs with h
  · refine prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ K
    · rw [h v hv, Pi.zero_apply]
    · simp only [hidden, if_neg hv]
      norm_num
  · push Not at h
    obtain ⟨v, hv, hσ⟩ := h
    exact prod_eq_zero (mem_univ v) (by rw [if_neg hσ, hidden, if_pos hv])

/-- The weight of a configuration that vanishes on `K` is positive. -/
theorem noise_hidden_zero_pos (K : Set V) : 0 < noise (hidden K) 0 :=
  prod_pos fun v _ => by
    rw [if_pos (Pi.zero_apply v), hidden]
    split_ifs <;> norm_num

/-- A mean over the spins that are not told. -/
theorem noiseMean_hidden_congr [DecidableEq V] {F F' : (V → ZMod 2) → ℝ}
    (h : ∀ σ, (∀ v ∈ K, σ v = 0) → F σ = F' σ) :
    noiseMean (hidden K) F = noiseMean (hidden K) F' :=
  sum_congr rfl fun σ _ => by
    rw [noise_hidden]
    split_ifs with hσ
    · rw [h σ hσ]
    · rw [zero_mul, zero_mul]

variable [DecidableEq V] [Fintype E]

/-- The likelihood is a mean over the spins that are not told. -/
theorem noiseMean_hidden (c : E → ZMod 2) :
    noiseMean (hidden K) (fun σ => noise p (c + cut ends σ)) =
      noise (hidden K) 0 * toldWeight ends p K c := by
  rw [toldWeight_eq_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [noise_hidden]
  split_ifs <;> simp

/-- The likelihood ratio in terms of means. -/
theorem toldRatio_eq (U : Set V) (c : E → ZMod 2) : toldRatio ends p K U c =
    noiseMean (hidden K) (fun σ => noise p (c + border ends U + cut ends σ)) /
      noiseMean (hidden K) fun σ => noise p (c + cut ends σ) := by
  rw [noiseMean_hidden, noiseMean_hidden, mul_div_mul_left _ _ (noise_hidden_zero_pos K).ne',
    toldRatio]

omit [Fintype V] [DecidableEq V] in
/-- The noise in a window depends on the spins at its bonds only. -/
theorem noise_seen_congr {c c' : E → ZMod 2} (h : ∀ e ∈ S, c e = c' e) :
    noise (seen p S) c = noise (seen p S) c' :=
  prod_congr rfl fun e _ => by
    by_cases he : e ∈ S
    · rw [h e he]
    · simp only [seen, if_neg he]
      norm_num

/-- Functions of spins that are not told at different vertices are independent. -/
theorem noiseMean_hidden_mul {A B : Set V} (hAB : A ∩ B ⊆ K) {F G : (V → ZMod 2) → ℝ}
    (hF : DependsOn F A) (hG : DependsOn G B) : noiseMean (hidden K) (fun σ => F σ * G σ) =
      noiseMean (hidden K) F * noiseMean (hidden K) G := by
  -- the told spins are set to zero
  have key : ∀ {F : (V → ZMod 2) → ℝ} {A : Set V}, DependsOn F A →
      DependsOn (fun σ => F (Kᶜ.indicator σ)) (A \ K) := fun hF σ σ' h => hF fun v hv => by
    by_cases hvK : v ∈ K
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hvK),
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hvK)]
    · rw [Set.indicator_of_mem hvK, Set.indicator_of_mem hvK, h v ⟨hv, hvK⟩]
  have h1 : ∀ σ : V → ZMod 2, (∀ v ∈ K, σ v = 0) → Kᶜ.indicator σ = σ := fun σ h =>
    Set.indicator_eq_self.2 fun v hv hvK => hv (h v hvK)
  rw [noiseMean_hidden_congr (F := F) fun σ h => congrArg F (h1 σ h).symm,
    noiseMean_hidden_congr (F := G) fun σ h => congrArg G (h1 σ h).symm,
    ← noiseMean_mul (Set.disjoint_left.2 fun v hv hv' => hv.2 (hAB ⟨hv.1, hv'.1⟩)) (key hF)
      (key hG)]
  exact noiseMean_hidden_congr fun σ h => by rw [h1 σ h]

/-- **Two rooms.** If all vertices at which two sets of bonds meet are told, then the two sets speak
independently. -/
theorem toldWeight_union (hST : Disjoint S T) (hK : touched ends S ∩ touched ends T ⊆ K)
    (c : E → ZMod 2) : toldWeight ends (seen p (S ∪ T)) K c * toldWeight ends (seen p ∅) K c =
      toldWeight ends (seen p S) K c * toldWeight ends (seen p T) K c := by
  have h1 : ∀ H : Set E, DependsOn (fun σ => noise (seen p H) (c + cut ends σ)) (touched ends H) :=
    fun H σ σ' h => noise_seen_congr fun e he => by
      rw [Pi.add_apply, Pi.add_apply, cut_apply, cut_apply, h _ ⟨e, he, .inl rfl⟩,
        h _ ⟨e, he, .inr rfl⟩]
  have h2 : ∀ c, noise (seen p (S ∪ T)) c * noise (seen p ∅) 0 =
      noise (seen p S) c * noise (seen p T) c := fun c => by
    rw [noise_seen_congr (S := ∅) (c' := c) fun e he => he.elim]
    simp only [noise, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    have h3 : e ∈ S → e ∉ T := fun h => Set.disjoint_left.1 hST h
    simp only [seen, Set.mem_union, Set.mem_empty_iff_false, if_false]
    split_ifs <;> first | exact absurd ‹e ∈ T› (h3 ‹_›) | (exfalso; tauto) | ring
  have h3 := noiseMean_hidden_mul hK (h1 S) (h1 T)
  have h4 := noise_hidden_zero_pos K
  have h5 : noise (hidden K) 0 * toldWeight ends (seen p ∅) K c = noise (seen p ∅) 0 := by
    rw [← noiseMean_hidden, noiseMean, sum_congr rfl fun σ _ => congrArg (_ * ·)
      (noise_seen_congr (S := ∅) (c' := 0) fun e he => he.elim), ← sum_mul, sum_noise, one_mul]
  simp only [← h2] at h3
  have h6 : noiseMean (hidden K) (fun σ => noise (seen p (S ∪ T)) (c + cut ends σ) *
      noise (seen p ∅) 0) = noiseMean (hidden K) (fun σ => noise (seen p (S ∪ T))
        (c + cut ends σ)) * noise (seen p ∅) 0 := by
    simp only [noiseMean, sum_mul, mul_assoc]
  rw [h6, ← h5, noiseMean_hidden, noiseMean_hidden, noiseMean_hidden] at h3
  refine mul_left_cancel₀ (pow_pos h4 2).ne' ?_
  linear_combination h3

/-- **Two rooms.** The likelihood ratios are multiplied. -/
theorem toldRatio_union (hST : Disjoint S T) (hK : touched ends S ∩ touched ends T ⊆ K)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (c : E → ZMod 2) : toldRatio ends (seen p (S ∪ T)) K U c =
      toldRatio ends (seen p S) K U c * toldRatio ends (seen p T) K U c := by
  have h1 := toldWeight_union (p := p) hST hK c
  have h2 := toldWeight_union (p := p) hST hK (c + border ends U)
  have h3 : toldWeight ends (seen p ∅) K (c + border ends U) = toldWeight ends (seen p ∅) K c :=
    dependsOn_toldWeight ∅ K fun e he => he.elim
  have h4 : ∀ H c, toldWeight ends (seen p H) K c ≠ 0 := fun H c =>
    (toldWeight_pos (seen_mem hp H) c).ne'
  rw [h3] at h2
  rw [toldRatio, toldRatio, toldRatio, div_mul_div_comm, ← h1, ← h2,
    mul_div_mul_right _ _ (h4 ∅ c)]

end Hidden

section Transfer

variable {V E V' E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype V'] [DecidableEq V']
  [Fintype E'] {ends : E → V × V} {ends' : E' → V' × V'} {p : E → ℝ} {p' : E' → ℝ} {ψ : E' → E}
  {φ : V' → V} {S : Set E'} {K U : Set V} {K' U' : Set V'}

/-- **The likelihood ratio in another network.** -/
theorem toldRatio_comp (h : ∀ e, 0 < p e ∧ p e < 1) (h' : ∀ e, 0 < p' e ∧ p' e < 1)
    (hψ : Set.InjOn ψ S) (hp : ∀ e ∈ S, p (ψ e) = p' e)
    (hends : ∀ e ∈ S, ends (ψ e) = Prod.map φ φ (ends' e) ∨
      ends (ψ e) = (Prod.map φ φ (ends' e)).swap)
    (hφ : Set.InjOn φ (touched ends' S)) (hK : ∀ v ∈ touched ends' S, φ v ∈ K ↔ v ∈ K')
    (hU : ∀ v ∈ touched ends' S, φ v ∈ U ↔ v ∈ U') (c : E → ZMod 2) :
    toldRatio ends' (seen p' S) K' U' (c ∘ ψ) = toldRatio ends (seen p (ψ '' S)) K U c := by
  -- the noise in the window
  have h1 : ∀ c : E → ZMod 2, noise (seen p (ψ '' S)) c = noise (seen p (ψ '' S)) 0 /
      noise (seen p' S) 0 * noise (seen p' S) (c ∘ ψ) := fun c => by
    have h2 := prod_exchange (w := fun e a => if a = 0 then 1 - seen p (ψ '' S) e else
      seen p (ψ '' S) e) (w' := fun e a => if a = (0 : ZMod 2) then 1 - seen p' S e else
        seen p' S e) hψ (fun e he => by
          simp only [seen, if_pos he, if_pos (Set.mem_image_of_mem ψ he), hp e he]) (c, 0)
    have h3 : noise (seen p (ψ '' S)) (exchange ψ S (c, 0)).1 = noise (seen p (ψ '' S)) 0 :=
      noise_seen_congr fun e he => by
        obtain ⟨e, he, rfl⟩ := he
        exact exchange_fst_apply hψ _ he
    have h4 : noise (seen p' S) (exchange ψ S (c, 0)).2 = noise (seen p' S) (c ∘ ψ) :=
      noise_seen_congr fun e he => exchange_snd_apply _ he
    change noise (seen p (ψ '' S)) (exchange ψ S (c, 0)).1 *
      noise (seen p' S) (exchange ψ S (c, 0)).2 = noise (seen p (ψ '' S)) c * noise (seen p' S) 0
      at h2
    rw [h3, h4] at h2
    rw [div_mul_eq_mul_div, h2, mul_div_cancel_right₀ _ (noise_pos (seen_mem h' S) 0).ne']
  -- configurations and their restrictions
  have h2 : ∀ σ : V → ZMod 2, ∀ e ∈ S, cut ends σ (ψ e) = cut ends' (σ ∘ φ) e := fun σ e he => by
    rcases hends e he with h | h <;>
      simp only [Function.comp_apply, cut_apply, h, Prod.map_fst, Prod.map_snd, Prod.fst_swap,
        Prod.snd_swap, add_comm]
  have h3 : ∀ e ∈ S, border ends U (ψ e) = border ends' U' e := fun e he => by
    have h4 : ∀ v ∈ touched ends' S, (U.indicator 1 ∘ φ) v = (U'.indicator 1 : V' → ZMod 2) v :=
      fun v hv => by
        by_cases hv' : v ∈ U'
        · rw [Function.comp_apply, Set.indicator_of_mem hv', Set.indicator_of_mem ((hU v hv).2 hv')]
          rfl
        · rw [Function.comp_apply, Set.indicator_of_notMem hv',
            Set.indicator_of_notMem fun h => hv' ((hU v hv).1 h)]
    rw [border, border, h2 _ e he, cut_apply, cut_apply, h4 _ ⟨e, he, .inl rfl⟩,
      h4 _ ⟨e, he, .inr rfl⟩]
  have h4 : ∀ (c : E → ZMod 2) (c' : E' → ZMod 2), (∀ e ∈ S, c (ψ e) = c' e) →
      noiseMean (hidden K) (fun σ => noise (seen p (ψ '' S)) (c + cut ends σ)) =
        noise (seen p (ψ '' S)) 0 / noise (seen p' S) 0 *
          noiseMean (hidden K') fun σ => noise (seen p' S) (c' + cut ends' σ) := fun c c' hc => by
    have h5 : DependsOn (fun σ => noise (seen p' S) (c' + cut ends' σ)) (touched ends' S) :=
      fun σ σ' h => noise_seen_congr fun e he => by
        rw [Pi.add_apply, Pi.add_apply, cut_apply, cut_apply, h _ ⟨e, he, .inl rfl⟩,
          h _ ⟨e, he, .inr rfl⟩]
    rw [← noiseMean_comp_of_injOn (p := hidden K) hφ
      (fun v hv => by simp only [hidden, hK v hv]) h5, noiseMean, noiseMean, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [h1, mul_left_comm]
    congr 2
    exact noise_seen_congr fun e he => by
      rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, hc e he, h2 σ e he]
  have h5 : noise (seen p (ψ '' S)) 0 / noise (seen p' S) 0 ≠ 0 :=
    (div_pos (noise_pos (seen_mem h _) 0) (noise_pos (seen_mem h' S) 0)).ne'
  rw [toldRatio_eq, toldRatio_eq, h4 (c + border ends U) (c ∘ ψ + border ends' U') fun e he => by
      rw [Pi.add_apply, Pi.add_apply, h3 e he, Function.comp_apply],
    h4 c (c ∘ ψ) fun _ _ => rfl, mul_div_mul_left _ _ h5]

end Transfer

end ComparisonTheorems.RandomBond
