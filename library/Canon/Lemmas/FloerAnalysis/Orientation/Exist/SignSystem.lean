/-
Coherent orientations of all normal forms.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Cocycle

/-!
# Sign systems

Orientations of the normal forms can be chosen for all pairs of generic ends so that gluing is
multiplicative up to the sign of reordering and translations and turns change nothing.

## Main results

* `FloerAnalysis.Orientation.exists_isSignSystem`: sign systems exist.
-/

open scoped Topology
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- An orientation times a sign is an orientation. -/
theorem IsModelSign.const_mul {a b : Fin d → ℝ}
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a b sgn) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    IsModelSign a b fun S f => η * sgn S f :=
  ⟨fun S f hS hf => by rcases hη with rfl | rfl <;> rcases h.eq_one_or S f hS hf with e | e <;>
      simp [e],
    fun S f g hS hf hg => by rw [h.mul_relSign S f g hS hf hg, mul_assoc],
    fun S f g σ hS hc hf hg hσ => by rw [h.transport S f g σ hS hc hf hg hσ]; ring⟩

open Classical in
/-- A sign on generic vectors is a coboundary for the shift of the first component. -/
theorem exists_turn_sign (hd : 0 < d) (χ : (Fin d → ℝ) → ℤ)
    (hχ : ∀ a, IsGeneric a → χ a = 1 ∨ χ a = -1) :
    ∃ τ : (Fin d → ℝ) → ℤ, (∀ a, τ a = 1 ∨ τ a = -1) ∧
      ∀ a, IsGeneric a → τ (shiftEnd 1 a) = χ a * τ a := by
  set χ₁ : (Fin d → ℝ) → ℤ := fun a => if IsGeneric a then χ a else 1
  have hχ₁ : ∀ a, IsUnit (χ₁ a) := fun a => by
    simp only [χ₁]
    split_ifs with h
    · exact Int.isUnit_iff.2 (hχ a h)
    · exact isUnit_one
  let F : (Fin d → ℝ) → ℤ → ℤ := fun b n =>
    (∏ j ∈ Finset.Ico 0 n, χ₁ (shiftEnd j b)) * ∏ j ∈ Finset.Ico n 0, χ₁ (shiftEnd j b)
  have hF : ∀ b n, F b (n + 1) = χ₁ (shiftEnd n b) * F b n := fun b n => by
    rcases lt_or_ge n 0 with h | h
    · have e : Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      simp only [F, Finset.Ico_eq_empty (show ¬(0 : ℤ) < n by omega),
        Finset.Ico_eq_empty (show ¬(0 : ℤ) < n + 1 by omega), Finset.prod_empty, one_mul, e,
        Finset.prod_insert (show n ∉ Finset.Ico (n + 1) 0 by simp)]
      rw [← mul_assoc, Int.isUnit_mul_self (hχ₁ _), one_mul]
    · have e : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      simp only [F, Finset.Ico_eq_empty (show ¬n < (0 : ℤ) by omega),
        Finset.Ico_eq_empty (show ¬n + 1 < (0 : ℤ) by omega), Finset.prod_empty, mul_one, e,
        Finset.prod_insert (show n ∉ Finset.Ico 0 n by simp)]
  let N : (Fin d → ℝ) → ℤ := fun a => ⌊a ⟨0, hd⟩ / (2 * Real.pi)⌋
  refine ⟨fun a => F (shiftEnd (-N a) a) (N a), fun a => Int.isUnit_iff.1 ?_, fun a ha => ?_⟩
  · exact (IsUnit.prod_iff.2 fun j _ => hχ₁ _).mul (IsUnit.prod_iff.2 fun j _ => hχ₁ _)
  · have hN : N (shiftEnd 1 a) = N a + 1 := by
      simp only [N, shiftEnd, if_true, Int.cast_one, mul_one]
      rw [add_div, div_self (by positivity), Int.floor_add_one]
    show F _ (N (shiftEnd 1 a)) = χ a * F _ _
    rw [hN, shiftEnd_add, show -(N a + 1) + 1 = -N a by ring, hF, shiftEnd_add,
      add_neg_cancel, shiftEnd_zero]
    simp [χ₁, ha]

/-- A system that glues and is invariant under the turn by one is invariant under all turns. -/
theorem turn_of_turn_one
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ}
    (h : ∀ a b, IsGeneric a → IsGeneric b → ∀ S (f : StripBorder d), IsPotential a b S →
      IsModelFraming f S → sgn (shiftEnd 1 a) (shiftEnd 1 b) (turnPotential 1 S)
        (f.transport (turnSection 1) (turnSection (-1))) = sgn a b S f)
    {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d} (hS : IsPotential a b S)
    (hf : IsModelFraming f S) (k : ℤ) :
    sgn (shiftEnd k a) (shiftEnd k b) (turnPotential k S)
      (f.transport (turnSection k) (turnSection (-k))) = sgn a b S f := by
  have step : ∀ n : ℤ, sgn (shiftEnd (n + 1) a) (shiftEnd (n + 1) b) (turnPotential (n + 1) S)
      (f.transport (turnSection (n + 1)) (turnSection (-(n + 1)))) =
      sgn (shiftEnd n a) (shiftEnd n b) (turnPotential n S)
        (f.transport (turnSection n) (turnSection (-n))) := fun n => by
    have e := h _ _ (ha.shiftEnd n) (hb.shiftEnd n) _ _ (hS.turn n)
      (hf.turn ha hb hS n)
    have e₁ : (turnSection 1 ∘ turnSection n : (ℝ × ℝ → Fin d → ℂ) → _) = turnSection (n + 1) :=
      funext fun u => by rw [Function.comp_apply, turnSection_add, add_comm]
    have e₂ : (turnSection (-n) ∘ turnSection (-1) : (ℝ × ℝ → Fin d → ℂ) → _) =
        turnSection (-(n + 1)) := funext fun u => by
      rw [Function.comp_apply, turnSection_add, show -n + -1 = -(n + 1) by ring]
    rwa [shiftEnd_add, shiftEnd_add, turnPotential_add, transport_transport, e₁, e₂,
      add_comm 1 n] at e
  induction k with
  | zero =>
    rw [neg_zero, shiftEnd_zero, shiftEnd_zero, turnPotential_zero,
      show (turnSection (0 : ℤ) : (ℝ × ℝ → Fin d → ℂ) → _) = id from funext turnSection_zero,
      transport_id]
  | succ n ih => rw [step, ih]
  | pred n ih =>
    rw [← ih]
    have := step (-(n : ℤ) - 1)
    rwa [sub_add_cancel, eq_comm] at this

/-- **Sign systems exist.** -/
theorem exists_isSignSystem (d : ℕ) :
    ∃ sgn, IsSignSystem (d := d) sgn := by
  have hM := stripModel d
  choose! s hs using fun (a : Fin d → ℝ) (ha : IsGeneric a) (b : Fin d → ℝ) (hb : IsGeneric b) =>
    hM.exists_isModelSign ha hb
  choose! κ hκ hglue using fun (a : Fin d → ℝ) (ha : IsGeneric a) (b : Fin d → ℝ) (hb : IsGeneric b)
      (c : Fin d → ℝ) (hc : IsGeneric c) =>
    (hs a ha b hb).exists_isGlueSign ha hb hc (hs b hb c hc) (hs a ha c hc)
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  set s₁ := fun a b S f => κ o a b * s a b S f with hs₁def
  have hs₁ : ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (s₁ a b) := fun a b ha hb =>
    (hs a ha b hb).const_mul (hκ o ho a ha b hb)
  have hg₁ : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      IsGlueSign a b c (s₁ a b) (s₁ b c) (s₁ a c) 1 := by
    intro a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf'
    obtain ⟨T₀, hT⟩ := hglue a ha b hb c hc R S S' f f' hS hR hS' hR' hf hf'
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    have hcy := IsGlueSign.cocycle ho ha hb hc (hs o ho a ha) (hs a ha b hb) (hs b hb c hc)
      (hs o ho c hc) (hglue o ho a ha b hb) (hglue o ho b hb c hc) (hglue a ha b hb c hc)
      (hglue o ho a ha c hc)
    show κ o a c * s a c _ _ = 1 * (_ * (κ o a b * _ * (κ o b c * _)))
    rw [(hT T hT').2]
    linear_combination ((-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * (s a b S f * s b c S' f')) * -hcy
  choose! η hη hηeq using fun (a : Fin d → ℝ) (ha : IsGeneric a) (b : Fin d → ℝ) (hb : IsGeneric b) =>
    (hs₁ a b ha hb).exists_eq_mul hM ha hb
      ((hs₁ _ _ (ha.shiftEnd 1) (hb.shiftEnd 1)).pullback_turn hM ha hb 1)
  have hmul : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → η a c = η a b * η b c := by
    intro a b c ha hb hc
    obtain ⟨S, hS, hR⟩ := exists_static_potential a b
    obtain ⟨S', hS', hR'⟩ := exists_static_potential b c
    obtain ⟨f, hf⟩ : ∃ f : StripBorder d, IsModelFraming f S :=
      (realisation d).exists_framing (hM.realises a b S ha hb hS)
      (hM.isFredholm a b S ha hb hS)
    obtain ⟨f', hf'⟩ : ∃ f : StripBorder d, IsModelFraming f S' :=
      (realisation d).exists_framing (hM.realises b c S' hb hc hS')
      (hM.isFredholm b c S' hb hc hS')
    obtain ⟨A, hA⟩ := hg₁ a b c ha hb hc 1 S S' f f' hS hR hS' hR' hf hf'
    obtain ⟨B, hB⟩ := hg₁ _ _ _ (ha.shiftEnd 1) (hb.shiftEnd 1) (hc.shiftEnd 1) 1 _ _ _ _
      (hS.turn 1) (hR.turn 1) (hS'.turn 1) (hR'.turn 1) (hf.turn ha hb hS 1)
      (hf'.turn hb hc hS' 1)
    set T := max (max A B) 2
    obtain ⟨hfr, e⟩ := hA T ((le_max_left _ _).trans (le_max_left _ _))
    have e' := (hB T ((le_max_right _ _).trans (le_max_left _ _))).2
    have hlev : ∀ g : StripBorder d, (g.transport (turnSection 1) (turnSection (-1))).m = g.m ∧
        (g.transport (turnSection 1) (turnSection (-1))).n = g.n := fun ⟨_, _, _, _, _⟩ => ⟨rfl, rfl⟩
    rw [← turnPotential_glueField, ← gluedBorder_turn, (hlev f).1, (hlev f').1, (hlev f').2,
      hηeq a ha c hc _ _ (hS.glue hR hS' hR'
        (by rw [abs_one]; exact lt_of_lt_of_le one_lt_two (le_max_right _ _))) hfr,
      hηeq a ha b hb S f hS hf, hηeq b hb c hc S' f' hS' hf', e] at e'
    refine mul_right_cancel₀ (b := (1 : ℤ) * ((-1) ^ (f.m * (f'.m + f'.n)) *
      (s₁ a b S f * s₁ b c S' f'))) ?_ (by linear_combination e')
    rcases (hs₁ a b ha hb).eq_one_or S f hS hf with h | h <;>
      rcases (hs₁ b c hb hc).eq_one_or S' f' hS' hf' with h' | h' <;> simp [h, h']
  obtain ⟨τ, hτ, hτ₁⟩ : ∃ τ : (Fin d → ℝ) → ℤ, (∀ a, τ a = 1 ∨ τ a = -1) ∧
      ∀ a, IsGeneric a → τ (shiftEnd 1 a) = η o a * τ a := by
    rcases d.eq_zero_or_pos with rfl | hd
    · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun a _ => ?_⟩
      rw [Subsingleton.elim a o]
      rcases hη o ho o ho with h | h
      · simp [h]
      · have := hmul o o o ho ho ho
        simp [h] at this
    · exact exists_turn_sign hd (η o) fun a ha => hη o ho a ha
  set sgn := fun a b S f => τ a * τ b * s₁ a b S f with hsgn
  have hsgn₁ : ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (sgn a b) := fun a b ha hb =>
    (hs₁ a b ha hb).const_mul (by rcases hτ a with h | h <;> rcases hτ b with h' | h' <;> simp [h, h'])
  refine ⟨sgn, hsgn₁, fun a b ha hb S f t hS hf =>
    (hsgn₁ a b ha hb).translate hM ha hb t f hS hf, fun a b ha hb S f k hS hf => ?_,
    fun a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' => ?_⟩
  · refine turn_of_turn_one (fun a b ha hb S f hS hf => ?_) ha hb hS hf k
    show τ _ * τ _ * s₁ _ _ _ _ = τ a * τ b * s₁ a b S f
    have e : η a b = η o a * η o b := by
      have h := hmul o a b ho ha hb
      have h' := mul_self_of_eq_one_or (hη o ho a ha)
      linear_combination (-(η o a)) * h - η a b * h'
    have h₁ := mul_self_of_eq_one_or (hη o ho a ha)
    have h₂ := mul_self_of_eq_one_or (hη o ho b hb)
    rw [hτ₁ a ha, hτ₁ b hb, hηeq a ha b hb S f hS hf, e]
    linear_combination τ a * τ b * s₁ a b S f * (η o b * η o b) * h₁ +
      τ a * τ b * s₁ a b S f * h₂
  · obtain ⟨T₀, hT⟩ := hg₁ a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf'
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    show τ a * τ c * s₁ a c _ _ = _ * (τ a * τ b * _ * (τ b * τ c * _))
    have h := mul_self_of_eq_one_or (hτ b)
    linear_combination τ a * τ c * (hT T hT').2 -
      τ a * τ c * (-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * (s₁ a b S f * s₁ b c S' f') * h

end FloerAnalysis.Orientation
