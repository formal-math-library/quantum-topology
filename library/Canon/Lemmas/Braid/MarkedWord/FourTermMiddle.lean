/-
The four-term identity between the alternating sums over four marked braid words that differ in a
middle part.
-/
import Canon.Lemmas.Braid.MarkedWord.AltSum

/-!
# The four-term identity for the middle parts of marked words

Let `a` and `b` be two neighbouring Artin generators. The braid relation makes `a` commute with
`b * a * a * b`. For marked words this gives an identity between the alternating sums of any
function of braids over four marked words `U ++ Mᵣ ++ V` whose middle parts `Mᵣ` carry two marks
`j₁` and `j₂`, the second of which is not carried by `U` and `V`: the four alternating sums, taken
with the signs plus, minus, plus, minus, add up to zero
(`Braid.MarkedWord.altSum_fourTerm_middle`).

For every choice of signs `ε` of the marked letters the combination of the four terms vanishes if
`ε j₁` is false, and does not depend on `ε j₂` otherwise, so that the terms cancel in pairs under
the change of `ε j₂`.
-/

namespace Braid

namespace MarkedWord

open BraidGroup

variable {n k : ℕ}

/-- The braid words of a marked word depend only on the signs of the marks that it carries. -/
private theorem resolve_eq_of_forall_mem {w : MarkedWord n k} {ε ε' : Fin k → Bool}
    (h : ∀ l ∈ w, ∀ j, l.2 = Sum.inr j → ε j = ε' j) : w.resolve ε = w.resolve ε' := by
  refine List.map_congr_left fun l hl => ?_
  rcases l with ⟨i, x | j⟩
  · rfl
  · exact congrArg (Prod.mk i) (h _ hl j rfl)

/-- Changing the sign of a mark does not change the braid words of a marked word that does not
carry this mark. -/
theorem resolve_update {w : MarkedWord n k} {j : Fin k} (hw : ∀ l ∈ w, l.2 ≠ Sum.inr j)
    (ε : Fin k → Bool) (b : Bool) : w.resolve (Function.update ε j b) = w.resolve ε :=
  resolve_eq_of_forall_mem fun l hl j' hj' =>
    Function.update_of_ne (by rintro rfl; exact hw l hl hj') _ _

/-- The sign of a term of an alternating sum changes with the sign of one mark. -/
theorem neg_one_pow_card_update (ε : Fin k → Bool) (j : Fin k) :
    (-1 : ℤ) ^ (Finset.univ.filter fun j' => Function.update ε j (!ε j) j' = false).card =
      -(-1 : ℤ) ^ (Finset.univ.filter fun j' => ε j' = false).card := by
  have key : ∀ ε₁ ε₂ : Fin k → Bool, ε₁ j = false → ε₂ j = true →
      (∀ j', j' ≠ j → ε₁ j' = ε₂ j') →
      (Finset.univ.filter fun j' => ε₁ j' = false).card =
        (Finset.univ.filter fun j' => ε₂ j' = false).card + 1 := by
    intro ε₁ ε₂ h1 h2 h
    have hins : (Finset.univ.filter fun j' => ε₁ j' = false) =
        insert j (Finset.univ.filter fun j' => ε₂ j' = false) := by
      ext j'
      by_cases hj : j' = j
      · subst hj
        simp [h1]
      · simp [hj, h j' hj]
    rw [hins, Finset.card_insert_of_notMem (by simp [h2])]
  cases hε : ε j
  · rw [key ε (Function.update ε j (!false)) hε (by simp)
      fun j' hj' => (Function.update_of_ne hj' _ _).symm, pow_succ]
    simp
  · rw [key (Function.update ε j (!true)) ε (by simp) hε
      fun j' hj' => Function.update_of_ne hj' _ _, pow_succ]
    simp

/-- An Artin generator commutes with the product `b * a * a * b`, where `b` is the next
generator. -/
theorem commute_σ_mul_mul_mul {i i' : Fin (n - 1)} (hi : i.val + 1 = i'.val) :
    Commute (σ i) (σ i' * σ i * σ i * σ i') := by
  have hb := σ_braid hi
  calc σ i * (σ i' * σ i * σ i * σ i') = σ i * σ i' * σ i * (σ i * σ i') := by
        simp only [mul_assoc]
    _ = σ i' * σ i * (σ i' * σ i * σ i') := by rw [hb]; simp only [mul_assoc]
    _ = σ i' * σ i * σ i * σ i' * σ i := by rw [← hb]; simp only [mul_assoc]

/-- The four-term identity for middle parts: let `i` and `i'` be neighbouring generators, and let
`U` and `V` be marked words that do not carry the mark `j₂`. The alternating sums of a function
of braids over the four marked words `U ++ M ++ V` with the middle parts `a₁ a b₂ b`,
`b₂ b a₁ a`, `a₁ a b a₂ a b` and `b a₂ a b a₁ a`, where `a` and `b` are the generators `i` and
`i'` and the index is the mark of a marked letter, taken with the signs plus, minus, plus, minus,
add up to zero. -/
theorem altSum_fourTerm_middle {A : Type*} [AddCommGroup A] (g : BraidGroup n → A)
    (U V : MarkedWord n k) (i i' : Fin (n - 1)) (hi : i.val + 1 = i'.val) {j₁ j₂ : Fin k}
    (hj : j₁ ≠ j₂) (hU : ∀ l ∈ U, l.2 ≠ Sum.inr j₂) (hV : ∀ l ∈ V, l.2 ≠ Sum.inr j₂) :
    (U ++ [(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inr j₂), (i', Sum.inl true)] ++ V).altSum
          (fun u => g (mk n (FreeGroup.mk u))) -
        (U ++ [(i', Sum.inr j₂), (i', Sum.inl true), (i, Sum.inr j₁), (i, Sum.inl true)] ++
          V).altSum (fun u => g (mk n (FreeGroup.mk u))) +
        (U ++ [(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inl true), (i, Sum.inr j₂),
          (i, Sum.inl true), (i', Sum.inl true)] ++ V).altSum
          (fun u => g (mk n (FreeGroup.mk u))) -
        (U ++ [(i', Sum.inl true), (i, Sum.inr j₂), (i, Sum.inl true), (i', Sum.inl true),
          (i, Sum.inr j₁), (i, Sum.inl true)] ++ V).altSum
          (fun u => g (mk n (FreeGroup.mk u))) = 0 := by
  have hc := commute_σ_mul_mul_mul (n := n) hi
  have h33 : σ i * (σ i * (σ i' * (σ i * (σ i * σ i')))) =
      σ i' * (σ i * (σ i * (σ i' * (σ i * σ i)))) := by
    simpa only [mul_assoc] using (hc.mul_left hc).eq
  -- the combination of the four terms for given signs of the marked letters
  set F : (Fin k → Bool) → A := fun ε =>
    if ε j₁ then
      g (mk n (FreeGroup.mk (U.resolve ε)) * (σ i * (σ i * (σ i' * σ i'))) *
          mk n (FreeGroup.mk (V.resolve ε))) -
        g (mk n (FreeGroup.mk (U.resolve ε)) * (σ i' * (σ i' * (σ i * σ i))) *
          mk n (FreeGroup.mk (V.resolve ε)))
    else 0 with hF
  have hterm : ∀ ε : Fin k → Bool,
      g (mk n (FreeGroup.mk ((U ++ [(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inr j₂),
          (i', Sum.inl true)] ++ V).resolve ε))) -
        g (mk n (FreeGroup.mk ((U ++ [(i', Sum.inr j₂), (i', Sum.inl true), (i, Sum.inr j₁),
          (i, Sum.inl true)] ++ V).resolve ε))) +
        g (mk n (FreeGroup.mk ((U ++ [(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inl true),
          (i, Sum.inr j₂), (i, Sum.inl true), (i', Sum.inl true)] ++ V).resolve ε))) -
        g (mk n (FreeGroup.mk ((U ++ [(i', Sum.inl true), (i, Sum.inr j₂), (i, Sum.inl true),
          (i', Sum.inl true), (i, Sum.inr j₁), (i, Sum.inl true)] ++ V).resolve ε))) = F ε := by
    intro ε
    have h1 : resolve ([(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inr j₂),
        (i', Sum.inl true)] : MarkedWord n k) ε =
        [(i, ε j₁), (i, true), (i', ε j₂), (i', true)] := rfl
    have h2 : resolve ([(i', Sum.inr j₂), (i', Sum.inl true), (i, Sum.inr j₁),
        (i, Sum.inl true)] : MarkedWord n k) ε =
        [(i', ε j₂), (i', true), (i, ε j₁), (i, true)] := rfl
    have h3 : resolve ([(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inl true),
        (i, Sum.inr j₂), (i, Sum.inl true), (i', Sum.inl true)] : MarkedWord n k) ε =
        [(i, ε j₁), (i, true), (i', true), (i, ε j₂), (i, true), (i', true)] := rfl
    have h4 : resolve ([(i', Sum.inl true), (i, Sum.inr j₂), (i, Sum.inl true),
        (i', Sum.inl true), (i, Sum.inr j₁), (i, Sum.inl true)] : MarkedWord n k) ε =
        [(i', true), (i, ε j₂), (i, true), (i', true), (i, ε j₁), (i, true)] := rfl
    simp only [resolve_append, mk_mk_append, h1, h2, h3, h4, hF]
    cases ε j₁ <;> cases ε j₂ <;>
      simp only [mk_mk_cons_true, mk_mk_cons_false, mk_mk_nil, mul_one, inv_mul_cancel_left,
        inv_mul_cancel, h33, sub_self, zero_add, add_sub_cancel_right, Bool.false_eq_true,
        if_false, if_true]
  -- the alternating sums as one sum
  have hsum : (U ++ [(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inr j₂), (i', Sum.inl true)] ++
        V).altSum (fun u => g (mk n (FreeGroup.mk u))) -
      (U ++ [(i', Sum.inr j₂), (i', Sum.inl true), (i, Sum.inr j₁), (i, Sum.inl true)] ++
        V).altSum (fun u => g (mk n (FreeGroup.mk u))) +
      (U ++ [(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inl true), (i, Sum.inr j₂),
        (i, Sum.inl true), (i', Sum.inl true)] ++ V).altSum
        (fun u => g (mk n (FreeGroup.mk u))) -
      (U ++ [(i', Sum.inl true), (i, Sum.inr j₂), (i, Sum.inl true), (i', Sum.inl true),
        (i, Sum.inr j₁), (i, Sum.inl true)] ++ V).altSum
        (fun u => g (mk n (FreeGroup.mk u))) =
      ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • F ε := by
    unfold altSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← smul_sub, ← smul_add, ← smul_sub, hterm ε]
  rw [hsum]
  refine Finset.sum_ninvolution (fun ε => Function.update ε j₂ (!ε j₂)) (fun ε => ?_)
    (fun ε _ h => ?_) (fun _ => Finset.mem_univ _) (fun ε => ?_)
  · have hFε : F (Function.update ε j₂ (!ε j₂)) = F ε := by
      simp only [hF, resolve_update hU, resolve_update hV, Function.update_of_ne hj]
    rw [neg_one_pow_card_update, hFε, neg_smul, add_neg_cancel]
  · have := congrFun h j₂
    simp at this
  · simp

end MarkedWord

end Braid
