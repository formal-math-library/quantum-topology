/-
Lemmas only: hat groups of a link from the groups of two diagrams of the knot that it becomes.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.GridCopies

/-!
# Cancelling the copies on a belted diagram

On a diagram of a knot with `n` pairs of basepoints the groups are copies of those on a diagram with
one pair.  For the knot that a link with `m + 1` components becomes in a connected sum there is a
diagram with `n` pairs whose groups in one level are copies of the tilde groups of a grid diagram
of the link.  The tilde groups are copies of the hat groups, so after cancelling copies the groups
on the diagram with one pair are the hat groups, up to a shift of the gradings.  The greatest
degrees of all groups fix the shift of the Maslov grading.

## Main results

* `ComparisonTheorems.HatHomology.finsum_finrank_eq_of_copies`: the total ranks.
* `ComparisonTheorems.HatHomology.nonempty_addEquiv_hatGroup_of_belted`: the hat groups.
-/

open Set Function FarFloer.Signs FurtherNotions.SignedKnotFloer Module
open _root_.Grid (Diagram SignAssignment)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {n : ℕ} {G : Diagram n} {S : SignAssignment n}
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- Copies that go up are copies that go down from the top. -/
theorem nonempty_copies_addEquiv (M : ℤ → Type) [∀ b, AddCommGroup (M b)] (r : ℕ) (b : ℤ) :
    Nonempty ((∀ s : Finset (Fin r), M (b + s.card)) ≃+ copiedGroup (fun b => M (b + r)) r b) := by
  refine ⟨(LinearEquiv.piCongrLeft ℤ (fun s : Finset (Fin r) => M (b + s.card))
    (Equiv.ofBijective _ compl_bijective)).symm.toAddEquiv.trans
      (AddEquiv.piCongrRight fun s => levelCongr M ?_)⟩
  have h : s.card ≤ r := by simpa using s.card_le_univ
  simp only [Equiv.ofBijective_apply, Finset.card_compl, Fintype.card_fin]
  omega

/-- **The hat groups from copies that go up.**  If a family has with `r + m` copies the tilde groups
with `m` copies, up to a shift, it is the family of the hat groups, up to this shift. -/
theorem nonempty_addEquiv_hatGroup_of_copies_up {m r : ℕ} (hm : Fintype.card G.Component = m + 1)
    (hr : r + m + 1 = n) {M : ℤ × ℤ → Type} [∀ b, AddCommGroup (M b)] {c : ℤ × ℤ}
    (h : ∀ b, Nonempty ((∀ s : Finset (Fin (r + m)), M (b + c + ((s.card : ℤ), (s.card : ℤ)))) ≃+
      ∀ s : Finset (Fin m), tildeGroup G S (b + ((s.card : ℤ), (s.card : ℤ))))) (b : ℤ × ℤ) :
    Nonempty (M b ≃+ hatGroup G S u (b - c)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_hatGroup_of_copies G S u (M := M) (r := r) (s := m) (by omega)
    (c := -c - ((r : ℤ), (r : ℤ))) (fun b => by
      let b' : ℤ × ℤ := b - c - (((r + m : ℕ) : ℤ), ((r + m : ℕ) : ℤ))
      obtain ⟨e₁⟩ := nonempty_copies_addEquiv (fun k => M (b' + c + (k, k))) (r + m) 0
      obtain ⟨e₂⟩ := nonempty_copies_addEquiv (fun k => tildeGroup G S (b' + (k, k))) m 0
      exact ⟨(copiesCongr M fun t => by ext <;> simp [b'] <;> ring).trans (e₁.symm.trans
        ((AddEquiv.piCongrRight fun s => AddEquiv.cast (M := M) (by simp)).trans
          ((h b').some.trans ((AddEquiv.piCongrRight fun s =>
            AddEquiv.cast (M := tildeGroup G S) (by simp)).trans (e₂.trans
              (copiesCongr (tildeGroup G S) fun t => by ext <;> simp [b'] <;> ring))))))⟩) b
  exact ⟨e.trans (AddEquiv.cast (M := hatGroup G S u) (by ext <;> simp <;> ring))⟩

/-- The rank of a product of two finitely generated groups. -/
theorem finrank_prod_int (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module.Finite ℤ V]
    [Module.Finite ℤ W] : finrank ℤ (V × W) = finrank ℤ V + finrank ℤ W := by
  rw [← (LinearMap.ker (LinearMap.fst ℤ V W)).finrank_quotient_add_finrank,
    ((LinearMap.fst ℤ V W).quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq,
    LinearMap.ker_fst, (LinearEquiv.ofInjective _ LinearMap.inr_injective).finrank_eq.symm]

/-- **The total rank of copies.** -/
theorem finsum_finrank_copiedGroup {C : ℤ → Type} [∀ d, AddCommGroup (C d)]
    [∀ d, Module.Finite ℤ (C d)] (h : (support fun d => finrank ℤ (C d)).Finite) (r : ℕ) :
    (support fun d => finrank ℤ (copiedGroup C r d)).Finite ∧
      ∑ᶠ d, finrank ℤ (copiedGroup C r d) = 2 ^ r * ∑ᶠ d, finrank ℤ (C d) := by
  induction r with
  | zero =>
    have e : ∀ d, finrank ℤ (copiedGroup C 0 d) = finrank ℤ (C d) := fun d =>
      (nonempty_copiedGroup_zero C d).some.toIntLinearEquiv.finrank_eq
    simp only [e, pow_zero, one_mul]
    exact ⟨h, trivial⟩
  | succ r ih =>
    have e : ∀ d, finrank ℤ (copiedGroup C (r + 1) d) =
        finrank ℤ (copiedGroup C r d) + finrank ℤ (copiedGroup C r (d - 1)) := fun d =>
      ((nonempty_copiedGroup_succ C r d).some.toIntLinearEquiv.finrank_eq).trans
        (finrank_prod_int _ _)
    have h' : (support fun d => finrank ℤ (copiedGroup C r (d - 1))).Finite :=
      ih.1.preimage (sub_left_injective (b := (1 : ℤ))).injOn
    simp only [e]
    refine ⟨(ih.1.union h').subset (support_add _ _), ?_⟩
    have hs : ∑ᶠ d, finrank ℤ (copiedGroup C r (d - 1)) = ∑ᶠ d, finrank ℤ (copiedGroup C r d) :=
      finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := fun d => finrank ℤ (copiedGroup C r d))
    rw [finsum_add_distrib ih.1 h', hs, ih.2, pow_succ]
    ring

/-- Copies of groups whose ranks vanish above `t` have rank zero above `t + r`. -/
theorem finrank_copiedGroup_eq_zero {C : ℤ → Type} [∀ d, AddCommGroup (C d)]
    [∀ d, Module.Finite ℤ (C d)] {t : ℤ} (h : ∀ d, t < d → finrank ℤ (C d) = 0) (r : ℕ) {d : ℤ}
    (hd : t + r < d) : finrank ℤ (copiedGroup C r d) = 0 := by
  induction r generalizing d with
  | zero =>
    rw [(nonempty_copiedGroup_zero C d).some.toIntLinearEquiv.finrank_eq]
    exact h d (by simpa using hd)
  | succ r ih =>
    rw [(nonempty_copiedGroup_succ C r d).some.toIntLinearEquiv.finrank_eq, finrank_prod_int,
      ih (by push_cast at hd; omega), ih (by push_cast at hd; omega)]

/-- The total rank of groups that are copies, going up, of groups of rank a power of two. -/
theorem finsum_finrank_eq_of_copies {C W : ℤ → Type} [∀ d, AddCommGroup (C d)]
    [∀ d, AddCommGroup (W d)] [∀ d, Module.Finite ℤ (C d)] {m r : ℕ}
    (hW : ∀ d, Nonempty (W d ≃+ ∀ s : Finset (Fin r), C (d + s.card)))
    (h : ∑ᶠ d, finrank ℤ (C d) = 2 ^ m) : ∑ᶠ d, finrank ℤ (W d) = 2 ^ (m + r) := by
  have hfin : (support fun d => finrank ℤ (C d)).Finite := by
    by_contra hinf
    rw [finsum_of_infinite_support hinf] at h
    exact (pow_ne_zero m two_ne_zero) h.symm
  have hs : ∑ᶠ d, finrank ℤ (C (d + r)) = ∑ᶠ d, finrank ℤ (C d) :=
    finsum_comp_equiv (Equiv.addRight (r : ℤ)) (f := fun d => finrank ℤ (C d))
  have e : ∀ d, finrank ℤ (W d) = finrank ℤ (copiedGroup (fun d => C (d + r)) r d) := fun d =>
    ((hW d).some.trans (nonempty_copies_addEquiv C r d).some).toIntLinearEquiv.finrank_eq
  rw [finsum_congr e, (finsum_finrank_copiedGroup (C := fun d => C (d + r))
    (hfin.preimage (add_left_injective (r : ℤ)).injOn) r).2, hs, h, pow_add, mul_comm]

/-- **The groups of a diagram of a knot from a belted diagram.**  Let the groups `W` of one diagram
be copies of the groups `C` of another, and let those of `W` in one level be copies of the tilde
groups of the grid diagram, up to a shift.  If the shift and zero are the greatest degrees in which
the ranks of all of `W` and of all of `C` are not zero, then the groups `C` of one level are the hat
groups, up to a shift of the levels. -/
theorem nonempty_addEquiv_hatGroup_of_belted {m : ℕ} (hm : Fintype.card G.Component = m + 1)
    {C W : Set ℤ → ℤ → Type} [∀ U d, AddCommGroup (C U d)] [∀ U d, AddCommGroup (W U d)]
    [∀ U d, Module.Finite ℤ (C U d)]
    (hW : ∀ U : Set ℤ, U.OrdConnected → ∀ d, Nonempty (W U d ≃+
      ∀ s : Finset (Fin (n - 1)), C ((· - (s.card : ℤ)) ⁻¹' U) (d + s.card))) {c : ℤ × ℤ}
    (hc : ∀ b : ℤ × ℤ, Nonempty (W {b.2 + c.2} (b.1 + c.1) ≃+
      ∀ s : Finset (Fin m), tildeGroup G S (b + ((s.card : ℤ), (s.card : ℤ)))))
    (hW₀ : finrank ℤ (W univ c.1) ≠ 0) (hW₁ : ∀ d, c.1 < d → finrank ℤ (W univ d) = 0)
    (hC₀ : finrank ℤ (C univ 0) ≠ 0) (hC₁ : ∀ d, 0 < d → finrank ℤ (C univ d) = 0) (b : ℤ × ℤ) :
    Nonempty (C {b.2} b.1 ≃+ hatGroup G S u (b - (0, c.2))) := by
  classical
  obtain ⟨c, k⟩ := c
  have hcop : ∀ d, Nonempty (W univ d ≃+ ∀ s : Finset (Fin (n - 1)), C univ (d + s.card)) :=
    hW univ ordConnected_univ
  obtain rfl : c = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => hW₀ ?_) (not_lt.1 fun hlt => hC₀ ?_)
    · rw [((hcop c).some.trans
        (nonempty_copies_addEquiv (C univ) (n - 1) c).some).toIntLinearEquiv.finrank_eq]
      exact finrank_copiedGroup_eq_zero (C := fun d => C univ (d + (n - 1 : ℕ)))
        (t := -(n - 1 : ℕ)) (fun d hd => hC₁ _ (by omega)) (n - 1) (by omega)
    · have h := hW₁ 0 hlt
      rw [(hcop 0).some.toIntLinearEquiv.finrank_eq] at h
      have hle := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.single ℤ
        (fun s : Finset (Fin (n - 1)) => C univ (0 + s.card)) ∅)
        (LinearMap.ker_eq_bot.1 (LinearMap.ker_single ..))
      exact Nat.le_zero.1 (h ▸ hle)
  obtain ⟨r, rfl⟩ : ∃ r, n = r + m + 1 := by
    have hinj : Injective u.1 := fun c c' h => by rw [← u.2 c, ← u.2 c', h]
    have := Fintype.card_le_of_injective _ hinj
    rw [hm, Fintype.card_fin] at this
    exact ⟨n - (m + 1), by omega⟩
  refine nonempty_addEquiv_hatGroup_of_copies_up u hm rfl (M := fun b => C {b.2} b.1)
    (fun b => ?_) b
  obtain ⟨f⟩ := hW {b.2 + k} ordConnected_singleton (b.1 + 0)
  have hset : ∀ s : Finset (Fin (r + m)), (({b.2 + (0, k).2 + (s.card : ℤ)} : Set ℤ),
      b.1 + (0, k).1 + (s.card : ℤ)) = ((· - (s.card : ℤ)) ⁻¹' {b.2 + k}, b.1 + 0 + s.card) :=
    fun s => Prod.ext (Set.ext fun i => by simp [sub_eq_iff_eq_add]) rfl
  exact ⟨(AddEquiv.piCongrRight fun s => AddEquiv.cast (M := fun p : Set ℤ × ℤ => C p.1 p.2)
    (hset s)).trans (f.symm.trans (hc b).some)⟩

end ComparisonTheorems.HatHomology

end
