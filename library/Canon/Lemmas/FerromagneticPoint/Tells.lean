/-
What the bonds in a window tell.
-/
import Canon.Lemmas.FerromagneticPoint.Windows

/-!
# What the bonds in a window tell

The configurations on two sets `A` and `B` of vertices are given up to a sign each, and the bonds in
a window `W` tell their relative sign with a certain error.  Nothing is known about the other
vertices of the window.

## Main definitions

* `ComparisonTheorems.RandomBond.Tells`: a window tells the relative sign of two sets.

## Main results

* `ComparisonTheorems.RandomBond.Tells.shorten`: a part of the window tells as much.
* `ComparisonTheorems.RandomBond.Tells.parallel`: three disjoint windows err by the square only.
* `ComparisonTheorems.RandomBond.Tells.glue`: gluing of two windows.
-/

open Finset
open scoped Classical Function

namespace ComparisonTheorems.RandomBond

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The bonds in the window `W` tell the relative sign of the configurations on `A` and `B` with
error at most `ε`: there is a rule that looks at these bonds and decides between a configuration and
every other one that agrees with it on one of the two sets and differs from it by a sign on the
other, or the same up to a common sign. -/
def Tells (ends : E → V × V) (p : E → ℝ) (W A B : Set V) (ε : ℝ) : Prop :=
  ∃ F : (E → ZMod 2) → ℝ, (∀ c, 0 ≤ F c) ∧ DependsOn F (inside ends W) ∧
    (∀ c σ a b, a ≠ b → (∀ v ∈ A, σ v = a) → (∀ v ∈ B, σ v = b) →
      1 ≤ F c + F (c + cut ends σ)) ∧ noiseMean p F ≤ ε

variable {ends : E → V × V} {p : E → ℝ} {W W' A A' B B' : Set V} {ε ε' : ℝ}

omit [Fintype E] [DecidableEq E] in
/-- Bonds of a larger window. -/
theorem inside_mono (h : W ⊆ W') : inside ends W ⊆ inside ends W' :=
  fun _ he => ⟨h he.1, h he.2⟩

/-- A larger window tells more, and more about larger sets. -/
theorem Tells.mono (h : Tells ends p W A B ε) (hW : W ⊆ W') (hA : A ⊆ A') (hB : B ⊆ B')
    (hε : ε ≤ ε') : Tells ends p W' A' B' ε' := by
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  exact ⟨F, h0, h1.mono (inside_mono hW), fun c σ a b hab ha hb =>
    h2 c σ a b hab (fun v hv => ha v (hA hv)) fun v hv => hb v (hB hv), h3.trans hε⟩

/-- The relative sign is symmetric. -/
theorem Tells.symm (h : Tells ends p W A B ε) : Tells ends p W B A ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  exact ⟨F, h0, h1, fun c σ a b hab ha hb => h2 c σ b a hab.symm hb ha, h3⟩

/-- The names of the bonds do not matter. -/
theorem noiseMean_comp {E' : Type*} [Fintype E'] [DecidableEq E'] {p' : E' → ℝ} (ψ : E ≃ E')
    (hp : ∀ e, p' (ψ e) = p e) (F : (E → ZMod 2) → ℝ) :
    noiseMean p' (fun c => F (c ∘ ψ)) = noiseMean p F := by
  refine Fintype.sum_equiv (ψ.symm.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  refine congrArg (· * _) (Fintype.prod_equiv ψ.symm _ _ fun e => ?_)
  simp [← hp]

/-- An isomorphic network tells the same. -/
theorem Tells.map {V' E' : Type*} [Fintype E'] [DecidableEq E'] {ends' : E' → V' × V'} {p' : E' → ℝ}
    {W' A' B' : Set V'} (h : Tells ends p W A B ε) (φ : V → V') (ψ : E ≃ E')
    (hends : ∀ e, ends' (ψ e) = Prod.map φ φ (ends e) ∨
      ends' (ψ e) = (Prod.map φ φ (ends e)).swap) (hp : ∀ e, p' (ψ e) = p e)
    (hW : Set.MapsTo φ W W') (hA : Set.MapsTo φ A A') (hB : Set.MapsTo φ B B') :
    Tells ends' p' W' A' B' ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  refine ⟨fun c => F (c ∘ ψ), fun c => h0 _, fun c c' hc => h1 fun e he => hc _ ?_,
    fun c σ a b hab ha hb => ?_, (noiseMean_comp ψ hp F).trans_le h3⟩
  · simp only [inside, Set.mem_ofPred_eq]
    rcases hends e with h | h <;> rw [h]
    exacts [⟨hW he.1, hW he.2⟩, ⟨hW he.2, hW he.1⟩]
  · have := h2 (c ∘ ψ) (σ ∘ φ) a b hab (fun v hv => ha _ (hA hv)) fun v hv => hb _ (hB hv)
    convert this using 3
    ext e
    rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, cut_apply, cut_apply]
    rcases hends e with h | h <;> rw [h]
    exacts [rfl, congrArg _ (add_comm _ _)]

/-- The wrong bonds of `c` in `S`, and those of `n` elsewhere. -/
def mix (S : Set E) [DecidablePred (· ∈ S)] (c n : E → ZMod 2) (e : E) : ZMod 2 :=
  if e ∈ S then c e else n e

/-- Two independent sets of wrong bonds can be exchanged outside `S`, where their laws agree. -/
theorem sum_noise_mix {p p' : E → ℝ} (S : Set E) (hp : ∀ e ∉ S, p e = p' e)
    (Φ : (E → ZMod 2) → (E → ZMod 2) → ℝ) :
    ∑ c, ∑ n, noise p c * noise p' n * Φ (mix S c n) (mix S n c) =
      ∑ c, ∑ n, noise p c * noise p' n * Φ c n := by
  have h : Function.Involutive fun z : (E → ZMod 2) × (E → ZMod 2) =>
      (mix S z.1 z.2, mix S z.2 z.1) := fun z => by
    ext e <;> by_cases he : e ∈ S <;> simp [mix, he]
  simp only [← Fintype.sum_prod_type' fun c n => noise p c * noise p' n * Φ (mix S c n) (mix S n c),
    ← Fintype.sum_prod_type' fun c n => noise p c * noise p' n * Φ c n]
  refine Fintype.sum_equiv (h.toPerm _) _ _ fun z => ?_
  simp only [Function.Involutive.coe_toPerm]
  congr 1
  simp only [noise, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ S
  · simp only [mix, if_pos he]
  · simp only [mix, if_neg he, hp e he]
    ring

/-- The mean of a function depends on the noise of the bonds only that the function looks at. -/
theorem noiseMean_congr {p' : E → ℝ} {S : Set E} {F : (E → ZMod 2) → ℝ} (hF : DependsOn F S)
    (hp : ∀ e ∈ S, p e = p' e) : noiseMean p F = noiseMean p' F := by
  obtain ⟨T, hT⟩ : ∃ T : Set E, ∀ e, e ∈ T ↔ e ∉ S := ⟨Sᶜ, fun _ => Iff.rfl⟩
  have h1 := sum_noise_mix T (fun e he => hp e (not_not.1 ((hT e).not.1 he))) fun _ n => F n
  have h2 : ∀ c n, F (mix T n c) = F c := fun c n => hF fun e he =>
    if_neg fun he' => (hT e).1 he' he
  simp only [h2] at h1
  calc noiseMean p F = ∑ c, ∑ n, noise p c * noise p' n * F c := by
        simp only [← sum_mul, ← mul_sum, sum_noise, mul_one, noiseMean]
    _ = _ := by
        rw [h1, sum_comm]
        simp only [← sum_mul, sum_noise, one_mul, noiseMean]

/-- Functions of different bonds are independent. -/
theorem noiseMean_mul {S T : Set E} (hST : Disjoint S T) {F G : (E → ZMod 2) → ℝ}
    (hF : DependsOn F S) (hG : DependsOn G T) :
    noiseMean p (fun c => F c * G c) = noiseMean p F * noiseMean p G := by
  have h1 : ∀ c n, F (mix S c n) = F c := fun c n => hF fun e he => if_pos he
  have h2 : ∀ c n, G (mix S c n) = G n := fun c n => hG fun e he =>
    if_neg fun he' => Set.disjoint_left.1 hST he' he
  have h3 := sum_noise_mix (p := p) S (fun _ _ => rfl) fun c _ => F c * G c
  simp only [h1, h2] at h3
  simp only [noiseMean, sum_mul_sum]
  refine .trans ?_ (h3.symm.trans (sum_congr rfl fun c _ => sum_congr rfl fun n _ => by ring))
  refine sum_congr rfl fun c _ => ?_
  rw [← one_mul (noise p c * _), ← sum_noise p, sum_mul]
  exact sum_congr rfl fun n _ => by ring

/-- A rule that does not look at the bonds outside `S` any more. -/
theorem exists_dependsOn (h : ∀ e, 0 < p e ∧ p e < 1) (S : Set E) {F : (E → ZMod 2) → ℝ}
    (hF : ∀ c, 0 ≤ F c) : ∃ F' : (E → ZMod 2) → ℝ, (∀ c, 0 ≤ F' c) ∧ DependsOn F' S ∧
      noiseMean p F' = noiseMean p F ∧
      ∀ g, (∀ e ∉ S, g e = 0) → (∀ c, 1 ≤ F c + F (c + g)) → ∀ c, 1 ≤ F' c + F' (c + g) := by
  refine ⟨fun c => ∑ n, noise p n * F (mix S c n), fun c => sum_nonneg fun n _ =>
    mul_nonneg (noise_pos h n).le (hF _), fun c c' hc => ?_, ?_, fun g hg h1 c => ?_⟩
  · have : ∀ n, mix S c n = mix S c' n := fun n => funext fun e => by
      by_cases he : e ∈ S
      · simp only [mix, if_pos he, hc e he]
      · simp only [mix, if_neg he]
    simp only [this]
  · have h1 := sum_noise_mix (p := p) S (fun _ _ => rfl) fun c _ => F c
    simp only [noiseMean, mul_sum, ← mul_assoc]
    refine h1.trans (sum_congr rfl fun c _ => ?_)
    rw [← one_mul (noise p c * _), ← sum_noise p, sum_mul]
    exact sum_congr rfl fun n _ => by ring
  · rw [← sum_add_distrib, ← sum_noise p]
    refine sum_le_sum fun n _ => ?_
    have : mix S (c + g) n = mix S c n + g := funext fun e => by
      by_cases he : e ∈ S
      · simp only [mix, if_pos he, Pi.add_apply]
      · simp only [mix, if_neg he, Pi.add_apply, hg e he, add_zero]
    rw [this, ← mul_add]
    exact le_mul_of_one_le_right (noise_pos h n).le (h1 _)

/-- A part `W'` of the window `W` tells as much about the set `B'`, through which it is connected to
the rest of the window. -/
theorem Tells.shorten (h : ∀ e, 0 < p e ∧ p e < 1) (hF : Tells ends p W A B ε)
    (hW : ∀ e ∈ inside ends W, e ∉ inside ends W' →
      ((ends e).1 ∈ W' → (ends e).1 ∈ B') ∧ ((ends e).2 ∈ W' → (ends e).2 ∈ B'))
    (hA : A ⊆ W') (hB : ∀ v ∈ B, v ∈ W' → v ∈ B') : Tells ends p W' A B' ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := hF
  obtain ⟨F', h0', h1', h3', h4⟩ := exists_dependsOn h (inside ends W') h0
  refine ⟨F', h0', h1', fun c σ a b hab ha hb => ?_, h3'.trans_le h3⟩
  -- the configuration is constant outside `W'`
  set σ' : V → ZMod 2 := fun v => if v ∈ W' then σ v else b with hσ
  set g : E → ZMod 2 := fun e => if e ∈ inside ends W' then cut ends σ e else 0 with hg
  have h5 := h4 g (fun e he => if_neg he) (fun c => ?_) c
  · have : F' (c + cut ends σ) = F' (c + g) := h1' fun e he => by
      simp only [Pi.add_apply, hg, if_pos he]
    rwa [this]
  · have : F (c + g) = F (c + cut ends σ') := h1 fun e he => by
      by_cases he' : e ∈ inside ends W'
      · simp only [Pi.add_apply, hg, hσ, if_pos he', cut_apply, if_pos he'.1, if_pos he'.2]
      · have h5 : ∀ v, (v ∈ W' → v ∈ B') → σ' v = b := fun v hv => by
          by_cases hv' : v ∈ W'
          · simp only [hσ, if_pos hv', hb v (hv hv')]
          · simp only [hσ, if_neg hv']
        simp only [Pi.add_apply, hg, if_neg he', cut_apply, h5 _ (hW e he he').1,
          h5 _ (hW e he he').2, CharTwo.add_self_eq_zero]
    rw [this]
    refine h2 c σ' a b hab (fun v hv => ?_) fun v hv => ?_
    · simp only [hσ, if_pos (hA hv), ha v hv]
    · by_cases hv' : v ∈ W'
      · simp only [hσ, if_pos hv', hb v (hB v hv hv')]
      · simp only [hσ, if_neg hv']

omit [Fintype E] [DecidableEq E] in
/-- Disjoint windows have different bonds. -/
theorem disjoint_inside (h : Disjoint W W') : Disjoint (inside ends W) (inside ends W') :=
  Set.disjoint_left.2 fun _ he he' => Set.disjoint_left.1 h he.1 he'.1

/-- The majority of three votes, when one of them is certain. -/
theorem one_le_majority_of_one_le {x y z x' y' z' : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hz' : 0 ≤ z') (h2 : 1 ≤ y + y') (h3 : 1 ≤ z + z') :
    1 ≤ x * y + y * z + z * x + (x' * y' + y' * z' + z' * x') := by
  have h4 : y ≤ x * y := le_mul_of_one_le_left hy hx
  have h5 : z ≤ z * x := le_mul_of_one_le_right hz hx
  have h6 := mul_nonneg hy hz
  have h7 := mul_nonneg hx' hy'
  have h8 := mul_nonneg hz' hx'
  rcases le_total 1 (y + z) with h | h
  · linarith [mul_nonneg hy' hz']
  · have h9 : (1 - y) * (1 - z) ≤ y' * z' :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hy'
    linarith

/-- The majority of three votes. -/
theorem one_le_majority {x y z x' y' z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx' : 0 ≤ x')
    (hy' : 0 ≤ y') (hz' : 0 ≤ z') (h1 : 1 ≤ x + x') (h2 : 1 ≤ y + y') (h3 : 1 ≤ z + z') :
    1 ≤ x * y + y * z + z * x + (x' * y' + y' * z' + z' * x') := by
  rcases le_total 1 x with h | hx1
  · exact one_le_majority_of_one_le h hy hz hx' hy' hz' h2 h3
  rcases le_total 1 y with h | hy1
  · linarith [one_le_majority_of_one_le h hz hx hy' hz' hx' h3 h1]
  rcases le_total 1 z with h | hz1
  · linarith [one_le_majority_of_one_le h hx hy hz' hx' hy' h1 h2]
  have h4 : (1 - x) * (1 - y) ≤ x' * y' :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hx'
  have h5 : (1 - y) * (1 - z) ≤ y' * z' :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hy'
  have h6 : (1 - z) * (1 - x) ≤ z' * x' :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hz'
  have h7 : 0 ≤ (1 - x) * (1 - y) * (1 - z) := by
    have := sub_nonneg.2 hx1; have := sub_nonneg.2 hy1; have := sub_nonneg.2 hz1
    positivity
  nlinarith [mul_nonneg (mul_nonneg hx hy) hz]

/-- **Parallel windows.** If three disjoint windows tell the same relative sign, then their majority
is wrong only if two of them are wrong. -/
theorem Tells.parallel (h : ∀ e, 0 < p e ∧ p e < 1) {w : Fin 3 → Set V}
    (hw : Pairwise (Disjoint on w)) (hF : ∀ i, Tells ends p (w i) A B ε) (hW : ∀ i, w i ⊆ W) :
    Tells ends p W A B (3 * ε ^ 2) := by
  choose F h0 h1 h2 h3 using hF
  have h4 : ∀ i j, i ≠ j → noiseMean p (fun c => F i c * F j c) ≤ ε ^ 2 := fun i j hij => by
    rw [noiseMean_mul (disjoint_inside (hw hij)) (h1 i) (h1 j), pow_two]
    exact mul_le_mul (h3 i) (h3 j) (noiseMean_nonneg h (h0 j))
      ((noiseMean_nonneg h (h0 i)).trans (h3 i))
  refine ⟨fun c => F 0 c * F 1 c + F 1 c * F 2 c + F 2 c * F 0 c, fun c => ?_, fun c c' hc => ?_,
    fun c σ a b hab ha hb => ?_, ?_⟩
  · have := h0 0 c; have := h0 1 c; have := h0 2 c
    positivity
  · have : ∀ i, F i c = F i c' := fun i => h1 i fun e he => hc e (inside_mono (hW i) he)
    simp only [this]
  · have h5 := fun i => h2 i c σ a b hab ha hb
    exact one_le_majority (h0 0 _) (h0 1 _) (h0 2 _) (h0 0 _) (h0 1 _) (h0 2 _) (h5 0) (h5 1) (h5 2)
  · have h5 : noiseMean p (fun c => F 0 c * F 1 c + F 1 c * F 2 c + F 2 c * F 0 c) =
        noiseMean p (fun c => F 0 c * F 1 c) + noiseMean p (fun c => F 1 c * F 2 c) +
          noiseMean p fun c => F 2 c * F 0 c := by
      simp only [noiseMean, mul_add, sum_add_distrib]
    rw [h5]
    have := h4 0 1 (by decide)
    have := h4 1 2 (by decide)
    have := h4 2 0 (by decide)
    linarith

variable [Fintype V] [DecidableEq V]

/-- If the bonds in `S` tell the relative sign of `A` and `B`, then the difference between the truth
and the sample of a witness is constant along a path from `A` to `B`, but for twice the error. -/
theorem Tells.witnessMean_le (h : ∀ e, 0 < p e ∧ p e < 1) {S : Set V} (hF : Tells ends p S A B ε)
    (hA : A ⊆ S) {H : Set E} (hS : inside ends S ⊆ H)
    (hH : ∀ e ∈ H, e ∉ inside ends S → (ends e).1 ∉ S ∧ (ends e).2 ∉ S) :
    witnessMean ends p H (fun _ τ =>
      if ∃ a, ∃ u ∈ A, ∃ v ∈ B, Linked ends S (fun w => τ w = a) u v then 0 else 1) ≤ 2 * ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := hF
  exact (witnessMean_not_linked_le h hS hH h0 h1 h2 hA).trans (by linarith)

/-- **Gluing.** The window `W₁` tells the relative sign of `A` and of the side `B₁` of a witness set
`S`, and is connected to `S` through the opposite side `A₁` only; in the same way `W₂` tells the
relative sign of the side `B₂` of `S` and of `B`.  Then the union of the windows tells the relative
sign of `A` and `B`, unless there are no barriers with the same value between the sides of `S`. -/
theorem Tells.glue (h : ∀ e, 0 < p e ∧ p e < 1) {W₁ W₂ S A₁ A₂ B₁ B₂ : Set V} {ε₁ ε₂ δ : ℝ}
    (h₁ : Tells ends p W₁ A B₁ ε₁) (h₂ : Tells ends p W₂ B₂ B ε₂) (hB₁ : B₁ ⊆ S) (hB₂ : B₂ ⊆ S)
    (hA₁ : ∀ e ∈ inside ends W₁, e ∉ inside ends S →
      ((ends e).1 ∈ S → (ends e).1 ∈ A₁) ∧ ((ends e).2 ∈ S → (ends e).2 ∈ A₁))
    (hA₂ : ∀ e ∈ inside ends W₂, e ∉ inside ends S →
      ((ends e).1 ∈ S → (ends e).1 ∈ A₂) ∧ ((ends e).2 ∈ S → (ends e).2 ∈ A₂))
    (hA : ∀ v ∈ A, v ∈ S → v ∈ A₁) (hB : ∀ v ∈ B, v ∈ S → v ∈ A₂)
    (hδ : witnessMean ends p (inside ends S) (fun _ τ =>
      if ∃ a, (∀ u ∈ A₁, ∀ v ∈ B₁, ¬Linked ends S (fun w => τ w ≠ a) u v) ∧
        ∀ u ∈ A₂, ∀ v ∈ B₂, ¬Linked ends S (fun w => τ w ≠ a) u v then 0 else 1) ≤ δ)
    (hS : S ⊆ W) (hW₁ : W₁ ⊆ W) (hW₂ : W₂ ⊆ W) : Tells ends p W A B (ε₁ + ε₂ + δ) := by
  obtain ⟨F₁, h₁0, h₁1, h₁2, h₁3⟩ := h₁
  obtain ⟨F₂, h₂0, h₂1, h₂2, h₂3⟩ := h₂
  have key := exists_rule_of_barriers (ends := ends) (J := Bool) (K := Unit)
    (F := fun j => cond j F₁ F₂) (Q := fun j => cond j (inside ends W₁) (inside ends W₂))
    (W := fun _ => S) (A := fun j _ => cond j A₁ A₂) (B := fun j _ => cond j B₁ B₂)
    (X := {z | z.1 = cut ends z.2 ∧ ∃ a b, a ≠ b ∧ (∀ v ∈ A, z.2 v = a) ∧ ∀ v ∈ B, z.2 v = b}) h
    (Bool.forall_bool.2 ⟨h₂0, h₁0⟩) (Bool.forall_bool.2 ⟨h₂1, h₁1⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (Bool.forall_bool.2 ⟨fun _ => hB₂, fun _ => hB₁⟩)
    (Bool.forall_bool.2 ⟨fun _ => hA₂, fun _ => hA₁⟩) fun z hz _ e _ => congrFun hz.1 e
  obtain ⟨F, h0, h1, h2, h3⟩ := key <| by
    rintro ⟨g, σ⟩ ⟨hg, a, b, hab, ha, hb⟩ s
    obtain rfl : g = cut ends σ := hg
    by_cases hs : a = s ()
    · refine ⟨false, fun χ hχ hχ' c => ?_⟩
      rw [add_assoc, ← map_add]
      refine h₂2 c _ (s ()) b (hs ▸ hab) (fun v hv => ?_) fun v hv => ?_
      · rw [Pi.add_apply, hχ () v hv]
        linear_combination CharTwo.add_self_eq_zero (σ v)
      · rw [Pi.add_apply, hχ' v fun _ => hB v hv, add_zero]
        exact hb v hv
    · refine ⟨true, fun χ hχ hχ' c => ?_⟩
      rw [add_assoc, ← map_add]
      refine h₁2 c _ a (s ()) hs (fun v hv => ?_) fun v hv => ?_
      · rw [Pi.add_apply, hχ' v fun _ => hA v hv, add_zero]
        exact ha v hv
      · rw [Pi.add_apply, hχ () v hv]
        linear_combination CharTwo.add_self_eq_zero (σ v)
  refine ⟨F, h0, h1.mono ?_, fun c σ a b hab ha hb =>
    h2 (cut ends σ, σ) ⟨rfl, a, b, hab, ha, hb⟩ c, h3.trans (add_le_add ?_ ?_)⟩
  · refine Set.union_subset (Set.iUnion_subset fun _ => inside_mono hS) (Set.iUnion_subset ?_)
    exact Bool.forall_bool.2 ⟨inside_mono hW₂, inside_mono hW₁⟩
  · rw [Fintype.sum_bool]
    exact add_le_add h₁3 h₂3
  · refine le_of_eq_of_le ?_ hδ
    simp only [Set.iUnion_const, forall_const, Bool.forall_bool, cond_true, cond_false, and_comm]

end ComparisonTheorems.RandomBond
