/-
A graded bimodule below a graded type D structure, for arbitrary arcs.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Transport
import Canon.Lemmas.BorderedKnot.RowProduct

/-!
# Arcs through a bimodule and the pairing above it

The arcs of a bimodule and the pairs of the type D structure above it make chains.  When the
chains of the outgoing points realise a pairing, the product is graded by it.  So equivalences of
such bimodules give equivalent type D structures.

## Main results

* `BorderedKnot.DAOperations.isGradedBy_box_of_chains`: the product is graded.
* `BorderedKnot.DAOperations.IsEquivalentAlong.box_chains`: equivalences pass to the products.
-/

namespace BorderedKnot

namespace DAOperations

open SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m k : ℕ} {S₂ S : Finset ℕ} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f f' : ℕ → ℕ}
variable {X : DAOperations m₂ k₂ S₂ m k S} {A : DAOperations m k S 0 0 ∅}

/-- Along a chain the gradings on the arcs and on the pairs change with the weights `o` at the two
ends of the chain, whatever the weights `i` between the lines are. -/
theorem exists_chain_balance {G H : Type} (hW : IsOrientedMatching m₂ S₂ m S W)
    (hm : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (gr : G → ℕ ⊕ ℕ → ℚ) (γ : H → ℕ → ℚ)
    {p : ℕ ⊕ ℕ} {u : ℕ} (hc : Chain W f p u) :
    ∀ q ∈ boundaryPoints m₂ m, W q = p → ∃ R : G × H → ℚ,
      ∀ (g g' : G) (h h' : H) (o i : ℕ → ℚ),
        (∀ p ∈ boundaryPoints m₂ m,
          let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
            (fun t => if t ∈ S then -1 else 1)
          let out : ℕ ⊕ ℕ → ℚ := Sum.elim o (fun _ => 0)
          let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) i
          gr g p + (σ p * inp p + σ (W p) * inp (W p)) =
            gr g' p + (σ p * out p + σ (W p) * out (W p))) →
        (∀ t ∈ Finset.Icc 1 m, γ h t = γ h' t +
          ((if t ∈ S then -1 else 1) * i t + (if f t ∈ S then -1 else 1) * i (f t))) →
          R (g, h) = R (g', h') + Sum.elim (fun t => (if t ∈ S₂ then -1 else 1) * o t)
            (fun s => -((if s ∈ S then -1 else 1) * i s)) q +
            (if u ∈ S₂ then -1 else 1) * o u := by
  induction hc with
  | out u =>
    refine fun q hq hp => ⟨fun z => gr z.1 q, fun g g' h h' o i hgr _ => ?_⟩
    have e := hgr q hq
    rcases q with t | s <;>
      simp only [hp, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at e ⊢ <;> linarith
  | turn r u hc ih =>
    intro q hq hp
    have h1 := (hW q hq).1
    rw [hp] at h1
    have hr := Finset.inr_mem_disjSum.1 h1
    obtain ⟨R, hR⟩ := ih (Sum.inr (f r))
      (Finset.inr_mem_disjSum.2 (pairing_spec hm hr).1) rfl
    refine ⟨fun z => gr z.1 q + γ z.2 r + R z, fun g g' h h' o i hgr hγ => ?_⟩
    have e := hgr q hq
    have e' := hR g g' h h' o i hgr hγ
    have e'' := hγ r hr
    rcases q with t | s <;>
      simp only [hp, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at e e' ⊢ <;>
        linarith

/-- The product is graded by a pairing that the chains of the outgoing points realise. -/
theorem isGradedBy_box_of_chains (hX : X.IsGradedBy W) (hAf : A.IsGradedBy (Sum.map f id))
    (hm₂ : 1 ≤ m₂) (hf' : IsOrientedMatching m₂ S₂ 0 ∅ (Sum.map f' id))
    (hch : ∀ t ∈ Finset.Icc 1 m₂, Chain W f (W (Sum.inl t)) (f' t))
    (hB : (X.box A).IsDABimodule) : (X.box A).IsGradedBy (Sum.map f' id) := by
  obtain ⟨hW, -, gr, -, -, hgr⟩ := hX
  obtain ⟨hm, γ, -, -, hγ⟩ := exists_pairing_grading hAf
  choose R hR using fun t : {t // t ∈ Finset.Icc 1 m₂} => exists_chain_balance hW hm gr γ
    (hch t.1 t.2) (Sum.inl t.1) (Finset.inl_mem_disjSum.2 t.2) rfl
  let P : ℕ → X.Gen × A.Gen → ℚ := fun t z =>
    if ht : t ∈ Finset.Icc 1 m₂ then R ⟨t, ht⟩ z else 0
  have hP : ∀ (p q : (X.box A).Gen) (as : List (PureElement 0 0 ∅)) (b : PureElement m₂ k₂ S₂),
      coeff ((X.box A).op p as q) b ≠ 0 → ∀ t ∈ Finset.Icc 1 m₂,
        P t p.1 = P t q.1 + ((if t ∈ S₂ then -1 else 1) * (b.totalWeight t : ℚ) +
          (if f' t ∈ S₂ then -1 else 1) * (b.totalWeight (f' t) : ℚ)) / 2 :=
    fun p q as b hb t ht => by
      obtain ⟨steps, -, hc, hx⟩ := exists_steps_of_box hb
      have e := hR ⟨t, ht⟩ p.1.1 q.1.1 p.1.2 q.1.2 (fun t => (b.totalWeight t : ℚ) / 2)
        (fun s => (inputWeight (A.outputsOf steps) s : ℚ) / 2) (hgr _ _ _ b hx) fun s hs => by
          have := hγ steps _ _ hc s hs
          linarith
      simp only [Sum.elim_inl] at e
      simp only [P, dif_pos ht]
      linarith
  let H : (X.box A).Gen → ℕ → ℚ := fun g t => (P t g.1 + P (f' t) g.1) / 4
  let D : (X.box A).Gen → ℚ := fun g => (X.box A).alexander g - ∑ t ∈ Finset.Icc 1 m₂, H g t
  have ht₀ : 1 ∈ Finset.Icc 1 m₂ := Finset.mem_Icc.2 ⟨le_rfl, hm₂⟩
  refine isGradedBy_of_halves hB hf' (fun g t => H g t + if t = 1 then D g else 0) (fun g => ?_)
    fun g as h b hb t ht => ?_
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ht₀]
    show _ = _ + ((X.box A).alexander g - _)
    ring
  · have hH : ∀ t ∈ Finset.Icc 1 m₂, H g t = H h t +
        ((if t ∈ S₂ then -1 else 1) * (b.totalWeight t : ℚ) +
          (if f' t ∈ S₂ then -1 else 1) * (b.totalWeight (f' t) : ℚ)) / 4 := fun t ht => by
      obtain ⟨hu, huu, -⟩ := pairing_spec hf' ht
      have e := hP g h as b hb t ht
      have e' := hP g h as b hb (f' t) hu
      rw [huu] at e'
      simp only [H]
      linarith
    have hD : D g = D h := by
      have e := hB.alexander_op g as h b hb
      rw [sum_alexander_eq, PureElement.alexander] at e
      simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, add_zero] at e
      have h2 : ∑ t ∈ Finset.Icc 1 m₂,
          (if f' t ∈ S₂ then -1 else 1) * ((b.totalWeight (f' t) : ℚ) / 2) =
          ∑ t ∈ Finset.Icc 1 m₂, (if t ∈ S₂ then -1 else 1) * ((b.totalWeight t : ℚ) / 2) :=
        Finset.sum_nbij' f' f' (fun t ht => (pairing_spec hf' ht).1)
          (fun t ht => (pairing_spec hf' ht).1) (fun t ht => (pairing_spec hf' ht).2.1)
          (fun t ht => (pairing_spec hf' ht).2.1) fun _ _ => rfl
      simp only [D]
      rw [Finset.sum_congr rfl hH, Finset.sum_add_distrib, ← e]
      simp only [add_div, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div] at h2 ⊢
      linarith
    obtain ⟨hu, huu, -⟩ := pairing_spec hf' ht
    have e := hH t ht
    have e' := hH (f' t) hu
    rw [huu] at e'
    simp only [hD]
    linarith

/-- Equivalent bimodules below a graded type D structure give equivalent products. -/
theorem IsEquivalentAlong.box_chains {P Q : DAOperations m₂ k₂ S₂ m k S}
    (h : P.IsEquivalentAlong W Q) (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id))
    (hm₂ : 1 ≤ m₂) (hf' : IsOrientedMatching m₂ S₂ 0 ∅ (Sum.map f' id))
    (hout : ∀ t ∈ Finset.Icc 1 m₂, Chain W f (W (Sum.inl t)) (f' t))
    (hin : ∀ s ∈ S ∩ Finset.Icc 1 m, ∃ u, Chain W f (W (Sum.inr s)) u) :
    (P.box A).IsEquivalentAlong (Sum.map f' id) (Q.box A) :=
  h.box_outer A fun _ hT hTW =>
    have hB := (settled_of_chains hTW hA hAf hin).isDABimodule_box hT hA
    ⟨hB, isGradedBy_box_of_chains hTW hAf hm₂ hf' hout hB⟩

end DAOperations

end BorderedKnot
