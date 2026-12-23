/-
Associativity when chains bound what the outer bimodule reads.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Associativity
import Canon.Lemmas.BorderedKnot.Invariance.Chains

/-!
# Associativity below a type D structure

An outer bimodule with operations of any length, like the one of a minimum, may be bracketed
either way when the chains through the middle bimodule realise a pairing that it settles: then it
reads boundedly many outputs of the middle bimodule, however many steps the type D structure
takes.

## Main results

* `BorderedKnot.DAOperations.exists_middle_bound`: the bound.
* `BorderedKnot.DAOperations.box_assoc_of_chains`: the two bracketings.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra Coefficients

attribute [local instance] Classical.propDecidable

variable {m₄ k₄ m₃ k₃ m₂ k₂ : ℕ} {S₄ S₃ S₂ : Finset ℕ} {WX WP : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f f₁ : ℕ → ℕ}
variable {X : DAOperations m₄ k₄ S₄ m₃ k₃ S₃} {P : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
  {A : DAOperations m₂ k₂ S₂ 0 0 ∅}

/-- What is in an iterate comes from steps. -/
theorem exists_steps_of_mem_iterate {m k m₁ k₁ : ℕ} {S S₁ : Finset ℕ}
    {Y : DAOperations m k S m₁ k₁ S₁} {n : ℕ} {h : Y.Gen} {as : List (PureElement m₁ k₁ S₁)}
    {q : List (PureElement m k S) × Y.Gen} (hq : q ∈ (iterate Y.opSum n h as).support) :
    ∃ steps : List Y.Step, (steps.map fun s => s.1).flatten = as ∧
      Y.pathCoeff h steps q.2 ≠ 0 ∧ Y.outputsOf steps = q.1 := by
  rw [iterate_eq_sum_steps] at hq
  obtain ⟨steps, hsteps, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hq)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  obtain rfl := length_of_mem_stepsOf n h as steps hsteps
  exact ⟨steps, ((mem_stepsOf h steps as).1 hsteps).1, ((mem_stepsOf h steps as).1 hsteps).2, rfl⟩

/-- The refined grading of a graded bimodule, with the balance along steps. -/
theorem exists_arc_grading (hP : P.IsGradedBy WP) :
    IsOrientedMatching m₃ S₃ m₂ S₂ WP ∧ ∃ gr : P.Gen → ℕ ⊕ ℕ → ℚ,
      ∀ (steps : List P.Step) h h', P.pathCoeff h steps h' ≠ 0 →
        ∀ p ∈ boundaryPoints m₃ m₂,
          let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₃ then -1 else 1)
            (fun t => if t ∈ S₂ then -1 else 1)
          let out : ℕ ⊕ ℕ → ℚ :=
            Sum.elim (fun t => (inputWeight (P.outputsOf steps) t : ℚ) / 2) (fun _ => 0)
          let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0)
            (fun t => (inputWeight (steps.map fun s => s.1).flatten t : ℚ) / 2)
          gr h p + (σ p * inp p + σ (WP p) * inp (WP p)) =
            gr h' p + (σ p * out p + σ (WP p) * out (WP p)) := by
  obtain ⟨hW, -, gr, -, -, hgr⟩ := hP
  refine ⟨hW, gr, fun steps h h' hc p hp => ?_⟩
  exact path_induction (fun h u l h' =>
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₃ then -1 else 1)
        (fun t => if t ∈ S₂ then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (inputWeight l t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight u t : ℚ) / 2)
      gr h p + (σ p * inp p + σ (WP p) * inp (WP p)) =
        gr h' p + (σ p * out p + σ (WP p) * out (WP p)))
    (fun h => by
      generalize WP p = q
      rcases p with t | t <;> rcases q with s | s <;> simp [inputWeight])
    (fun h u b z v l h' hb hv => by
      have := hgr h u z b hb p hp
      generalize WP p = q at this hv ⊢
      rcases p with t | t <;> rcases q with s | s <;>
        simp only [Sum.elim_inl, Sum.elim_inr, inputWeight, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, Nat.cast_add, add_div, mul_add, mul_zero, zero_add,
          add_zero] at this hv ⊢ <;> linarith) steps h h' hc

/-- The outer bimodule reads boundedly many outputs of the middle one, however many steps the
type D structure takes. -/
theorem exists_middle_bound (hX : X.IsGradedBy WX) (hP : P.IsDABimodule) (hPW : P.IsGradedBy WP)
    (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id))
    (hmid : IsOrientedMatching m₃ S₃ 0 ∅ (Sum.map f₁ id))
    (hout : ∀ t ∈ Finset.Icc 1 m₃, Chain WP f (WP (Sum.inl t)) (f₁ t))
    (hXch : ∀ s ∈ S₃ ∩ Finset.Icc 1 m₃, ∃ u, Chain WX f₁ (WX (Sum.inr s)) u)
    (g : X.Gen) (h : P.Gen) (c : A.Gen) (as : List (PureElement 0 0 ∅)) :
    ∃ K, ∀ k ≥ K, ∀ N, term (term X.opSum P.opSum k) A.opSum N ((g, h), c) as = 0 := by
  obtain ⟨hWP, gr, hgr⟩ := exists_arc_grading hPW
  obtain ⟨hm, γ, -, -, hγ⟩ := exists_pairing_grading hAf
  choose R hR using fun t : {t // t ∈ Finset.Icc 1 m₃} => exists_chain_balance hWP hm gr γ
    (hout t.1 t.2) (Sum.inl t.1) (Finset.inl_mem_disjSum.2 t.2) rfl
  choose B hB using fun z : X.Gen × (P.Gen × A.Gen) => exists_length_bound hX hmid hXch
    (fun l => ∃ (sA : List A.Step) (sP : List P.Step), (sA.map fun s => s.1).flatten = as ∧
      A.pathCoeff c sA z.2.2 ≠ 0 ∧ (sP.map fun s => s.1).flatten = A.outputsOf sA ∧
        P.pathCoeff h sP z.2.1 ≠ 0 ∧ P.outputsOf sP = l)
    (P.maslov h - P.maslov z.2.1 + (A.maslov c - A.maslov z.2.2) +
      (as.map PureElement.maslov).sum + as.length)
    (fun t => if ht : t ∈ Finset.Icc 1 m₃ then R ⟨t, ht⟩ (h, c) - R ⟨t, ht⟩ z.2 else 0)
    (by
      rintro l ⟨sA, sP, hflA, hcA, hflP, hcP, rfl⟩
      have h1 := path_maslov hA sA _ _ hcA
      have h2 := path_maslov hP sP _ _ hcP
      rw [hflA] at h1
      rw [hflP] at h2
      omega)
    (by
      rintro l ⟨sA, sP, -, hcA, hflP, hcP, rfl⟩ t ht
      have e := hR ⟨t, ht⟩ h z.2.1 c z.2.2
        (fun s => (inputWeight (P.outputsOf sP) s : ℚ) / 2)
        (fun s => (inputWeight (A.outputsOf sA) s : ℚ) / 2)
        (fun p hp => by
          have := hgr sP _ _ hcP p hp
          rw [hflP] at this
          exact this)
        fun s hs => by
          have := hγ sA _ _ hcA s hs
          linarith
      simp only [Sum.elim_inl] at e
      simp only [dif_pos ht]
      linarith) g z.1
  refine ⟨Finset.univ.sup B + 1, fun k hk N => spread_eq_zero fun q hq => ?_⟩
  obtain ⟨sA, hflA, hcA, hoA⟩ := exists_steps_of_mem_iterate hq
  have hterm : term X.opSum P.opSum k (g, h) q.1 = 0 := spread_eq_zero fun r hr => by
    obtain ⟨sP, hflP, hcP, hoP⟩ := exists_steps_of_mem_iterate hr
    rw [thenOp, opSum_eq_zero fun g' => ?_, Finsupp.mapDomain_zero]
    by_contra hne
    have h1 := hB (g', (r.2, q.2)) r.1 ⟨sA, sP, hflA, hcA, hflP.trans hoA.symm, hcP, hoP⟩
      r.1 (fun _ => rfl) rfl (Nat.le_succ _) hne
    have h2 := Finset.le_sup (f := B) (Finset.mem_univ (g', (r.2, q.2)))
    rw [length_of_mem_iterate P.opSum k h q.1 r hr] at h1
    omega
  simp [thenOp, hterm]

/-- Bracketing below a type D structure, when the chains through the middle bimodule realise a
pairing that the outer one settles. -/
theorem box_assoc_of_chains (hX : X.IsDABimodule) (hXW : X.IsGradedBy WX) (hP : P.IsDABimodule)
    (hPW : P.IsGradedBy WP) (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id))
    (hm₃ : 1 ≤ m₃) (hmid : IsOrientedMatching m₃ S₃ 0 ∅ (Sum.map f₁ id))
    (hout : ∀ t ∈ Finset.Icc 1 m₃, Chain WP f (WP (Sum.inl t)) (f₁ t))
    (hin : ∀ s ∈ S₂ ∩ Finset.Icc 1 m₂, ∃ u, Chain WP f (WP (Sum.inr s)) u)
    (hXch : ∀ s ∈ S₃ ∩ Finset.Icc 1 m₃, ∃ u, Chain WX f₁ (WX (Sum.inr s)) u)
    (hXP : Settled X P) (hleft : Settled (X.box P) A) :
    ((X.box P).box A).IsRelabelledTo (X.box (P.box A)) := by
  have hPA := settled_of_chains hPW hA hAf hin
  have hB := hPA.isDABimodule_box hP hA
  exact box_assoc hX hP hA hXP hPA hleft
    (settled_of_chains hXW hB (isGradedBy_box_of_chains hPW hAf hm₃ hmid hout hB) hXch)
    (exists_middle_bound hXW hP hPW hA hAf hmid hout hXch)

end BorderedKnot.DAOperations
