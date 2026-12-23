import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.BlockPerm
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Degree

/-!
# The pairing of naive homotopy groups and the order of the factors

When the factors of a multimorphism are brought into another order, the pairing of naive homotopy
groups changes by the Koszul sign.

## Main results

* `ComplementaryLemmas.Multimorphism.IsPermuted.pairing_eq`
-/

open OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas.Multimorphism

variable {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {Z : SymmetricSpectrum.{u}}

/-- The multimorphism `b'` is `b` with the factors in the order `τ`. -/
def IsPermuted (b : Multimorphism X Z) (τ : Equiv.Perm (Fin r))
    (b' : Multimorphism (fun j => X (τ j)) Z) : Prop :=
  ∀ (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) (h' : ∑ j, d (τ j) = n) (x : ∀ i, (X i).X (d i)),
    b'.map (fun j => d (τ j)) n h' (fun j => x (τ j)) =
      Z.act n (permuteBlocks d τ h h') (b.map d n h x)

/-- **The Koszul sign** `(-1)^(∑ kᵢkⱼ)` of elements of degrees `kᵢ` that are brought into the order
`τ`, the sum over the pairs that change their order. -/
def koszulSign (k : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) : ℤˣ :=
  (∑ i, ∑ j, if i < j ∧ τ.symm j < τ.symm i then k i * k j else 0).negOnePow

/-- The exchange of two elements of degrees `k₀` and `k₁` has the sign `(-1)^(k₀k₁)`. -/
theorem koszulSign_swap (k : Fin 2 → ℤ) :
    koszulSign k (Equiv.swap 0 1) = (k 0 * k 1).negOnePow := by
  simp [koszulSign, Fin.sum_univ_two]

/-- The signs of the pairings of factors in two orders. -/
theorem pairingSign_perm (d n : Fin r → ℕ) (k : Fin r → ℤ) (hn : ∀ i, (n i : ℤ) = k i + d i)
    (τ : Equiv.Perm (Fin r)) :
    pairingSign (fun j => d (τ j)) (fun j => k (τ j)) * Equiv.Perm.sign (orderPerm n τ) *
        Equiv.Perm.sign (orderPerm d τ) = koszulSign k τ * pairingSign d k := by
  -- the sum over the pairs that change their order
  let S (F : Fin r → Fin r → ℤ) : ℤ :=
    ∑ i, ∑ j, if i < j ∧ τ.symm j < τ.symm i then F i j else 0
  have hS (F G : Fin r → Fin r → ℤ) : S (fun i j => F i j + G i j) = S F + S G := by
    simp only [S, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have h₁ : (∑ i, ∑ j, if i < j then (d (τ i) : ℤ) * k (τ j) else 0) +
      S (fun i j => d i * k j) = (∑ i, ∑ j, if i < j then (d i : ℤ) * k j else 0) +
        S fun i j => d j * k i := by
    have e₁ : (∑ i, ∑ j, if i < j then (d (τ i) : ℤ) * k (τ j) else 0) =
        ∑ i, ∑ j, if τ.symm i < τ.symm j then (d i : ℤ) * k j else 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp τ fun i =>
        ∑ j, if τ.symm i < τ.symm j then (d i : ℤ) * k j else 0)
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp τ fun j =>
        if τ.symm (τ i) < τ.symm j then (d (τ i) : ℤ) * k j else 0)
      simp only [Equiv.symm_apply_apply]
    have e₂ : S (fun i j => d j * k i) =
        ∑ i, ∑ j, if j < i ∧ τ.symm i < τ.symm j then (d i : ℤ) * k j else 0 :=
      Finset.sum_comm
    rw [e₁, e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · rcases lt_or_gt_of_ne (τ.symm.injective.ne h.ne) with h' | h' <;>
        simp [h, h', h.not_gt, h'.not_gt]
    · simp
    · rcases lt_or_gt_of_ne (τ.symm.injective.ne h.ne) with h' | h' <;>
        simp [h, h', h.not_gt, h'.not_gt]
  have h₂ (m : Fin r → ℕ) :
      Equiv.Perm.sign (orderPerm m τ) = (S fun i j => m i * m j).negOnePow := by
    rw [sign_permuteBlocks, ← zpow_natCast, ← Int.negOnePow_def]
    congr 1
    push_cast
    rfl
  have h₃ : (S fun i j => n i * n j) = S (fun i j => k i * k j) + S (fun i j => d i * k j) +
      S (fun i j => d j * k i) + S fun i j => d i * d j := by
    rw [← hS, ← hS, ← hS]
    congr 1
    funext i j
    rw [hn, hn]
    ring
  rw [h₂, h₂, koszulSign, pairingSign, pairingSign, ← Int.negOnePow_add, ← Int.negOnePow_add,
    ← Int.negOnePow_add, Int.negOnePow_eq_iff, h₃]
  refine ⟨S (fun i j => d j * k i) + S fun i j => d i * d j, ?_⟩
  change _ - (S (fun i j => k i * k j) + _) = _
  linarith

variable {b : Multimorphism X Z} {τ : Equiv.Perm (Fin r)}
  {b' : Multimorphism (fun j => X (τ j)) Z} {k : Fin r → ℤ}

/-- The product of loops in another order. -/
theorem IsPermuted.cls_mulRep (hb : IsPermuted b τ b') (p : ∀ i, LoopRep (X i) (k i)) :
    (b'.mulRep fun j => p (τ j)).cls = degreeCast Z (Equiv.sum_comp τ k).symm
      (((Equiv.Perm.sign (orderPerm (fun i => (p i).dim) τ) : ℤˣ) : ℤ) •
        ((b.mulRep p).perm (orderPerm (fun i => (p i).level) τ)).cls) := by
  set s := orderPerm (fun i => (p i).dim) τ
  have hd := Equiv.sum_comp τ fun i => (p i).dim
  have hn := Equiv.sum_comp τ fun i => (p i).level
  let q := b'.mulRep' (fun j => p (τ j)) hn hd
  have hq (t) : q.loop t =
      ((b.mulRep p).perm (orderPerm (fun i => (p i).level) τ)).loop (t ∘ s) := by
    refine Eq.trans ?_ (hb (fun i => (p i).level) _ rfl hn fun i =>
      (p i).loop fun a => t (s (finSigmaFinEquiv ⟨i, a⟩)))
    refine congrArg (b'.map _ _ hn) (funext fun j => congrArg (p (τ j)).loop (funext fun a => ?_))
    exact congrArg t (permuteBlocks_apply (fun i => (p i).dim) τ rfl hd j a).symm
  rw [← b'.mulRep'_eq _ hn hd]
  exact (cls_inDegree (Equiv.sum_comp τ k).symm ((b.mulRep p).withLoop q.loop)).trans
    (congrArg _ (LoopRep.cls_comp_perm ((b.mulRep p).perm _) s q.loop hq))

/-- **The factors in another order**: the pairing changes by the Koszul sign. -/
theorem IsPermuted.pairing_eq (hb : IsPermuted b τ b') (φ φ' : ℕ × Fin r ↪ ℕ)
    (hφ : ∀ a j, φ' (a, j) = φ (a, τ j)) (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    b'.pairing φ' (fun j => k (τ j)) (fun j => x (τ j)) =
      (koszulSign k τ : ℤ) • degreeCast Z (Equiv.sum_comp τ k).symm (b.pairing φ k x) := by
  obtain ⟨p, rfl⟩ := exists_cls_eq_family x
  obtain ⟨f, hf⟩ := exists_admissible φ' fun j => (p (τ j)).level
  set β := orderPerm (fun i => (p i).level) τ with hβ
  obtain ⟨g, hg⟩ := exists_injectionMonoid (fun j => (β j : ℕ))
    (Fin.val_injective.comp β.injective)
  have h₁ := b'.pairing_cls φ' (fun j => p (τ j)) f hf
  have h₂ := hb.cls_mulRep p
  have h₃ := (b.mulRep p).cls_perm β g hg
  have h₄ := b.pairing_cls φ p (f * g) fun i a => by
    obtain ⟨j, rfl⟩ := τ.surjective i
    exact (congrArg f.1 ((hg _).trans (congrArg Fin.val
      (permuteBlocks_apply (fun i => (p i).level) τ rfl _ j a)))).trans ((hf j a).trans (hφ _ _))
  have h₅ := pairingSign_perm (fun i => (p i).level) (fun i => (p i).dim) k
    (fun i => (p i).dim_eq) τ
  refine h₁.trans ?_
  rw [h₂, ← hβ, h₃, h₄, injectionRep_degreeCast, ← map_zsmul (degreeCast Z _),
    ← map_zsmul (degreeCast Z _)]
  refine congrArg _ ?_
  rw [map_zsmul, map_zsmul, smul_smul, smul_smul, smul_smul, map_mul, Module.End.mul_apply]
  refine congrArg (· • _) ((congrArg Units.val h₅).symm.trans ?_).symm
  rfl

end ComplementaryLemmas.Multimorphism
