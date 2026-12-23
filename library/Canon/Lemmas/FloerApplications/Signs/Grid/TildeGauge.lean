/-
Signs that make all the squares of empty rectangles anticommute are unique up to gauge.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.ThinRectangles
import Canon.Lemmas.Grid.ConnectedSum.SquareRelation
import Canon.Lemmas.Grid.HomologyGauge
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The signs of the tilde complex of a knot are unique up to gauge

The signs that a coherent orientation gives to the rectangles of the torus diagram make every
square anticommute, but say nothing about the annuli.  Against a sign assignment they differ by a
function on the cells and a gauge.  For a knot that function can be moved onto the squares with an
`O` or an `X`, the sum of all columns being the sum of all rows.  So on the rectangles free of
markings only the gauge is left (Manolescu, Ozsváth, Szabó and
Thurston, Section 4; Sarkar, *A note on sign conventions in link Floer homology*).

## Main results

* `FarFloer.Signs.IsSquareFlat.exists_markingSigns`: the function on the markings.
* `FarFloer.Signs.exists_gauge_of_anticommuting`: the signs agree with a sign assignment up to
  gauge on the rectangles free of markings.
-/

namespace FarFloer.Signs

open Equiv Grid

variable {n : ℕ}

/-- Around one cycle a function with product `1` is a quotient of neighbours. -/
theorem exists_mul_apply_eq {π : Perm (Fin n)} (hπ : π.IsCycleOn Set.univ) {g : Fin n → ℤˣ}
    (hg : ∏ a, g a = 1) : ∃ o : Fin n → ℤˣ, ∀ a, o (π a) = o a * g a := by
  cases n with
  | zero => exact ⟨fun _ => 1, fun a => a.elim0⟩
  | succ m =>
    have hπ' : π.IsCycleOn ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
      rwa [Finset.coe_univ]
    have hsurj : Function.Surjective fun k : Fin (m + 1) => (π ^ (k : ℕ)) 0 := fun b => by
      obtain ⟨k, hk, h⟩ := hπ'.exists_pow_eq (Finset.mem_univ (0 : Fin (m + 1))) (Finset.mem_univ b)
      exact ⟨⟨k, by simpa using hk⟩, h⟩
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
      Equiv.ofBijective _ (Finite.surjective_iff_bijective.1 hsurj)
    let P : ℕ → ℤˣ := fun k => ∏ j ∈ Finset.range k, g ((π ^ j) 0)
    refine ⟨fun a => P (e.symm a), fun a => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective a
    have hne : π (e k) = (π ^ ((k : ℕ) + 1)) 0 := by
      rw [pow_succ', Perm.mul_apply]
      rfl
    simp only [symm_apply_apply]
    by_cases hk : (k : ℕ) + 1 < m + 1
    · rw [hne, show (π ^ ((k : ℕ) + 1)) 0 = e ⟨k + 1, hk⟩ from rfl, symm_apply_apply]
      exact Finset.prod_range_succ _ _
    · have hkm : (k : ℕ) + 1 = m + 1 := by omega
      have h0 : (π ^ (m + 1)) 0 = 0 := by
        simpa using hπ'.pow_card_apply (Finset.mem_univ (0 : Fin (m + 1)))
      rw [hne, hkm, h0, show (0 : Fin (m + 1)) = e 0 from rfl, symm_apply_apply]
      show P 0 = _
      rw [show P (k : ℕ) * g (e k) = P ((k : ℕ) + 1) from (Finset.prod_range_succ _ _).symm, hkm]
      show (1 : ℤˣ) = ∏ j ∈ Finset.range (m + 1), g ((π ^ j) 0)
      rw [Finset.prod_range fun j => g ((π ^ j) 0), ← hg, ← Equiv.prod_comp e g]
      rfl

/-- The value of a function on the cells on a chain, multiplicatively. -/
def chainValue (χ : Fin n × Fin n → ℤˣ) (D : Fin n × Fin n → ℤ) : ℤˣ :=
  ∏ p, χ p ^ D p

/-- The value on a sum of chains. -/
theorem chainValue_add (χ : Fin n × Fin n → ℤˣ) (D D' : Fin n × Fin n → ℤ) :
    chainValue χ (D + D') = chainValue χ D * chainValue χ D' := by
  simp only [chainValue, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- The value on a column. -/
theorem chainValue_vAnnulus (hn : 2 ≤ n) (χ : Fin n × Fin n → ℤˣ) (a : Fin n) :
    chainValue χ (vAnnulus a (finRotate n a)) = ∏ l, χ (a, l) := by
  rw [chainValue, Fintype.prod_prod_type, Finset.prod_eq_single a]
  · exact Finset.prod_congr rfl fun l _ => by
      rw [vAnnulus_finRotate_apply hn, if_pos rfl, zpow_one]
  · intro b _ hb
    exact Finset.prod_eq_one fun l _ => by
      rw [vAnnulus_finRotate_apply hn, if_neg hb, zpow_zero]
  · simp

/-- The value on a row. -/
theorem chainValue_hAnnulus (hn : 2 ≤ n) (χ : Fin n × Fin n → ℤˣ) (c : Fin n) :
    chainValue χ (hAnnulus c (finRotate n c)) = ∏ a, χ (a, c) := by
  rw [chainValue, Fintype.prod_prod_type_right, Finset.prod_eq_single c]
  · exact Finset.prod_congr rfl fun l _ => by
      rw [hAnnulus_finRotate_apply hn, if_pos rfl, zpow_one]
  · intro b _ hb
    exact Finset.prod_eq_one fun l _ => by
      rw [hAnnulus_finRotate_apply hn, if_neg hb, zpow_zero]
  · simp

/-- For a knot, the products around the thin annuli are those of signs at the markings. -/
theorem IsSquareFlat.exists_markingSigns {hn : 2 ≤ n} {T : EmptyRectB n → ℤˣ}
    (hT : IsSquareFlat T) (G : Diagram n) [Subsingleton G.Component] :
    ∃ χ : Fin n × Fin n → ℤˣ, (∀ a l, l ≠ G.O a → l ≠ G.X a → χ (a, l) = 1) ∧
      (∀ a, ∏ l, χ (a, l) = colValue hn T a) ∧ ∀ c, ∏ a, χ (a, c) = rowValue hn T c := by
  set v := colValue hn T
  set h := rowValue hn T
  have hπ : G.next.IsCycleOn Set.univ :=
    ⟨G.next.bijective.bijOn_univ, fun a _ b _ =>
      Quotient.exact (Subsingleton.elim (G.comp a) (G.comp b))⟩
  obtain ⟨o, ho⟩ := exists_mul_apply_eq hπ (g := fun a => h (G.O a) * v (G.next a)) (by
    rw [Finset.prod_mul_distrib, Equiv.prod_comp G.O h, Equiv.prod_comp G.next v,
      hT.prod_colValue_eq_prod_rowValue, Int.units_mul_self])
  let χ : Fin n × Fin n → ℤˣ := fun p =>
    (if p.2 = G.O p.1 then o p.1 else 1) * if p.2 = G.X p.1 then v p.1 * o p.1 else 1
  refine ⟨χ, fun a l hO hX => by simp [χ, hO, hX], fun a => ?_, fun c => ?_⟩
  · simp only [χ, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    rw [mul_left_comm, Int.units_mul_self, mul_one]
  · obtain ⟨a, rfl⟩ := G.O.surjective c
    simp only [χ, Finset.prod_mul_distrib]
    rw [Fintype.prod_eq_single a fun b hb => if_neg fun e => hb (G.O.injective e).symm, if_pos rfl,
      Fintype.prod_eq_single (G.next a) fun b hb => if_neg fun e => hb (by
        simp [Diagram.next, e]),
      if_pos (by simp [Diagram.next]), ho]
    generalize o a = p, h (G.O a) = q, v (G.next a) = r
    revert p q r
    decide

/-- For a knot, a function that respects squares is a gauge on the rectangles free of
markings. -/
theorem IsSquareFlat.exists_gauge {T : EmptyRectB n → ℤˣ} (hT : IsSquareFlat T) (G : Diagram n)
    [Subsingleton G.Component] :
    ∃ f : Perm (Fin n) → ℤˣ, ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.X i) = 0) →
      (∀ i, r.rect.chain (i, G.O i) = 0) → T r = f r.src * f r.tgt := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    exact ⟨fun _ => 1, fun r => isEmptyElim r⟩
  obtain ⟨χ, hχ, hcol, hrow⟩ := hT.exists_markingSigns (hn := hn) G
  let W : EmptyRectB n → ℤˣ := fun r => T r * chainValue χ r.rect.chain
  have hW : ∀ r₁ r₂, W r₁ * W r₂ = T r₁ * T r₂ * chainValue χ (juxt r₁ r₂) := fun r₁ r₂ => by
    rw [juxt, chainValue_add, mul_mul_mul_comm]
  have hthin : ∀ q : EmptyRectB n × EmptyRectB n, q.1.tgt = q.2.src → q.2.tgt = q.1.src →
      W q.1 * W q.2 = 1 := by
    intro q h1 h2
    rw [hW]
    rcases eq_colPair_or_eq_rowPair hn h1 h2 with h | h <;>
      generalize q.1.src = x at h <;> [generalize q.1.rect.left = i at h;
        generalize q.1.rect.bottom = i at h] <;> subst h
    · rw [juxt_colPair, chainValue_vAnnulus hn, hcol, hT.mul_colPair]
      exact Int.units_mul_self _
    · rw [juxt_rowPair, chainValue_hAnnulus hn, hrow, hT.mul_rowPair]
      exact Int.units_mul_self _
  have hflat : IsFlat W := by
    refine ⟨fun r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 => ?_, fun r₁ r₂ h1 ⟨a, b, _, h2⟩ => ?_,
      fun r₁ r₂ h1 ⟨a, b, _, h2⟩ => ?_⟩
    · rw [hW, hW, h5, hT r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6]
    · refine hthin (r₁, r₂) h1 ?_
      obtain ⟨el, er⟩ := cols_of_juxt_eq_vAnnulus h1 h2
      show r₂.tgt = r₁.src
      rw [r₂.tgt_eq, ← h1, r₁.tgt_eq, el, er, mul_assoc, swap_mul_self, mul_one]
    · refine hthin (r₁, r₂) h1 ?_
      obtain ⟨el, er⟩ := cols_of_juxt_eq_hAnnulus h2
      show r₂.tgt = r₁.src
      rw [r₂.tgt_eq, ← h1, r₁.tgt_eq, el, er, mul_assoc, swap_comm r₁.rect.right, swap_mul_self,
        mul_one]
  obtain ⟨f, hf⟩ := hflat.exists_gauge
  refine ⟨f, fun r hX hO => ?_⟩
  have h1 : chainValue χ r.rect.chain = 1 := Finset.prod_eq_one fun p _ => by
    obtain ⟨a, l⟩ := p
    by_cases hl : l = G.O a ∨ l = G.X a
    · rcases hl with rfl | rfl <;> simp [hX, hO]
    · rw [hχ a l (fun h => hl (Or.inl h)) fun h => hl (Or.inr h), one_zpow]
  rw [← hf r]
  exact (mul_one _).symm.trans (congrArg (T r * ·) h1.symm)

variable (G : Diagram n) [Subsingleton G.Component]

/-- **Anticommuting signs are a sign assignment up to gauge away from the markings of a knot.** -/
theorem exists_gauge_of_anticommuting (S : SignAssignment n) (σ : EmptyRectB n → ℤˣ)
    (hσ : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
      r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
      juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup → σ r₁ * σ r₂ = -(σ r₁' * σ r₂')) :
    ∃ f : Perm (Fin n) → ℤˣ, ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.X i) = 0) →
      (∀ i, r.rect.chain (i, G.O i) = 0) → σ r = f r.src * f r.tgt * S.sign r := by
  have hT : IsSquareFlat fun r => σ r * S.sign r := fun r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 => by
    rw [mul_mul_mul_comm, hσ r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6,
      S.sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6, neg_mul_neg, mul_mul_mul_comm]
  obtain ⟨f, hf⟩ := hT.exists_gauge G
  exact ⟨f, fun r hX hO => by rw [← hf r hX hO, mul_assoc, Int.units_mul_self, mul_one]⟩

end FarFloer.Signs
