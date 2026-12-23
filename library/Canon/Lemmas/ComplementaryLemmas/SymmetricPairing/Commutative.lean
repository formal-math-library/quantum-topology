import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Exchange

/-!
# Commutative symmetric ring spectra

In a commutative symmetric ring spectrum the products `x₁ ⋯ xᵣ` in all orders agree up to the order
of the places, and the pairings of naive homotopy groups up to the Koszul sign.

## Main results

* `ComplementaryLemmas.iterMul_pairing_perm`
-/

open OnePoint SymmetricSpectrum SymmetricRingSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

namespace RingPlaces

variable {R : SymmetricRingSpectrum.{u}} {r : ℕ}

/-- In a commutative symmetric ring spectrum every element is central. -/
theorem central_of_comm {b : ℕ} (y : R.R b)
    (hR : ∀ a (x : R.R a), R.act (a + b) (Equiv.Perm.blockShuffle a b) (R.μ a b (a + b) rfl x y) =
      R.μ b a (a + b) (Nat.add_comm b a) y x) : Central y := fun a k h h' x => by
  subst h
  refine Eq.trans ?_ (hR a x)
  rw [move_perm]
  refine congrArg (fun γ => R.act (a + b) γ _) (Equiv.ext fun i => ?_)
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [sumLabel, Equiv.Perm.blockShuffle, finAddFlip]

/-- A permutation of the factors after the first one. -/
def consPerm (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.cases 0 fun j => (τ j).succ
  invFun := Fin.cases 0 fun j => (τ.symm j).succ
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

/-- The exchange of the first two factors. -/
def swapFirst : Equiv.Perm (Fin (r + 2)) where
  toFun := Fin.cases (Fin.succ 0) (Fin.cases 0 fun j => j.succ.succ)
  invFun := Fin.cases (Fin.succ 0) (Fin.cases 0 fun j => j.succ.succ)
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl
  right_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl

/-- Every permutation comes from these. -/
theorem perm_induction {P : ∀ r, Equiv.Perm (Fin r) → Prop} (h₁ : ∀ r, P r 1)
    (hm : ∀ r σ τ, P r σ → P r τ → P r (σ * τ)) (hc : ∀ r τ, P r τ → P (r + 1) (consPerm τ))
    (hs : ∀ r, P (r + 2) swapFirst) (τ : Equiv.Perm (Fin r)) : P r τ := by
  cases r with
  | zero => exact Subsingleton.elim (1 : Equiv.Perm (Fin 0)) τ ▸ h₁ 0
  | succ r =>
    have h : ∀ r (i : Fin r), P (r + 1) (Equiv.swap i.castSucc i.succ) := fun r => by
      induction r with
      | zero => exact fun i => i.elim0
      | succ r ih =>
        refine Fin.cases ?_ fun i => ?_
        · convert hs r
          refine Equiv.ext (Fin.cases ?_ (Fin.cases ?_ fun j => ?_))
          · exact Equiv.swap_apply_left _ _
          · exact Equiv.swap_apply_right _ _
          · exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _))
        · convert hc _ _ (ih i)
          refine Equiv.ext (Fin.cases ?_ fun j => ?_)
          · exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.castSucc).symm
              (Fin.succ_ne_zero i.succ).symm
          · exact (Fin.succ_injective _).swap_apply i.castSucc i.succ j
    have hτ := Submonoid.mem_top τ
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ r] at hτ
    induction hτ using Submonoid.closure_induction with
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      exact h r i
    | one => exact h₁ _
    | mul σ τ _ _ hσ hτ => exact hm _ _ _ hσ hτ

/-- Commuting elements with labelled places can be multiplied in the order `τ`. -/
def Exchanges (R : SymmetricRingSpectrum.{u}) (r : ℕ) (τ : Equiv.Perm (Fin r)) : Prop :=
  ∀ (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) (h' : ∑ j, d (τ j) = n) (x : ∀ i, R.R (d i)),
    Same R ((Equiv.sigmaCongrLeft (β := fun i => Fin (d i)) τ).trans (blocks d h))
      (prodAll d n h x) (blocks (fun j => d (τ j)) h')
        (prodAll (fun j => d (τ j)) n h' fun j => x (τ j))

/-- In a commutative symmetric ring spectrum the factors can be multiplied in all orders. -/
theorem exchanges (hR : ∀ b (y : R.R b), Central y) (τ : Equiv.Perm (Fin r)) :
    Exchanges R r τ := by
  refine perm_induction (P := Exchanges R) (fun r => ?_) (fun r σ τ hσ hτ => ?_)
    (fun r τ hτ => ?_) (fun r => ?_) τ
  · exact fun d n h h' x => same_refl _ _
  · intro d n h h' x
    have h₁ := (Equiv.sum_comp σ d).trans h
    have s₁ := (hσ d n h h₁ x).relabel (Equiv.sigmaCongrLeft (β := fun i => Fin (d (σ i))) τ)
    have s₂ := hτ (fun i => d (σ i)) n h₁ h' fun i => x (σ i)
    have s₃ := s₁.trans s₂
    refine s₃.of_relabel (Equiv.refl _) ?_ ?_
    · rintro ⟨j, a⟩
      rfl
    · rintro ⟨j, a⟩
      rfl
  · intro d n h h' x
    have hs : ∑ j, d (τ j).succ = ∑ i : Fin r, d i.succ := Equiv.sum_comp τ fun i => d i.succ
    have hn := (Fin.sum_univ_succ d).symm.trans h
    have s₁ := hτ (fun i => d i.succ) _ rfl hs fun i => x i.succ
    have s₂ := (same_refl (Equiv.refl (Fin (d 0))) (x 0)).mul s₁ hn hn
    rw [← prodAll_succ d h rfl hn] at s₂
    rw [prodAll_succ (fun j => d (consPerm τ j)) h' hs hn]
    refine s₂.of_relabel (sigmaFinSucc fun j => Fin (d (consPerm τ j))) ?_ ?_
    · rintro (a | ⟨j, a⟩)
      · exact Fin.ext (blocks_zero h a).symm
      · exact Fin.ext (blocks_succ h rfl (τ j) a).symm
    · rintro (a | ⟨j, a⟩)
      · exact Fin.ext (blocks_zero h' a).symm
      · exact Fin.ext (blocks_succ h' hs j a).symm
  · intro d n h h' x
    let P := prodAll (fun i => d i.succ.succ) _ rfl fun i => x i.succ.succ
    have hn := (Fin.sum_univ_succ d).symm.trans h
    have hn' := (Fin.sum_univ_succ fun j => d (swapFirst j)).symm.trans h'
    have hc := (Fin.sum_univ_succ fun i => d i.succ).symm
    have hc' := (Fin.sum_univ_succ fun j => d (swapFirst j.succ)).symm
    let e := Equiv.refl (Fin (d 0))
    let f := Equiv.refl (Fin (d (Fin.succ 0)))
    let g := blocks (fun i => d i.succ.succ) rfl
    have hk : d 0 + d (Fin.succ 0) + ∑ i : Fin r, d i.succ.succ = n := by omega
    have hk' : d (Fin.succ 0) + d 0 + ∑ i : Fin r, d i.succ.succ = n := by omega
    have s₁ := (same_assoc rfl hc hk hn e f g (x 0) (x (Fin.succ 0)) P).symm
    have s₂ := ((hR _ (x (Fin.succ 0))).same rfl (Nat.add_comm _ _) e f (x 0)).mul
      (same_refl g P) hk hk
    have s₃ := (same_assoc (Nat.add_comm _ _) hc' hk hn' f e g (x (Fin.succ 0)) (x 0) P).relabel
      ((Equiv.sumComm _ _).sumCongr (Equiv.refl _))
    have s₄ := (s₁.trans' s₂ (by rintro ((a | a) | a) <;> rfl)).trans' s₃
      (by rintro ((a | a) | a) <;> rfl)
    rw [prodAll_succ d h rfl hn, prodAll_succ (fun i => d i.succ) rfl rfl hc,
      prodAll_succ (fun j => d (swapFirst j)) h' rfl hn',
      prodAll_succ (fun j => d (swapFirst j.succ)) rfl rfl hc']
    let A (j : Fin (r + 2)) := Fin (d (swapFirst j))
    refine s₄.of_relabel (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl (A 0)).sumCongr
        (sigmaFinSucc fun j => A j.succ)).trans (sigmaFinSucc A)))) ?_ ?_
    · rintro ((a | a) | ⟨j, a⟩)
      · exact Fin.ext (blocks_zero h a).symm
      · exact Fin.ext ((congrArg (d 0 + ·) (blocks_zero (d := fun i => d i.succ) rfl a)).symm.trans
          (blocks_succ h rfl 0 a).symm)
      · exact Fin.ext ((congrArg (d 0 + ·)
          (blocks_succ (d := fun i => d i.succ) rfl rfl j a)).symm.trans
            (blocks_succ h rfl j.succ a).symm)
    · rintro ((a | a) | ⟨j, a⟩)
      · exact Fin.ext ((congrArg (d (Fin.succ 0) + ·)
          (blocks_zero (d := fun j => d (swapFirst j.succ)) rfl a)).symm.trans
            (blocks_succ h' rfl 0 a).symm)
      · exact Fin.ext (blocks_zero h' a).symm
      · exact Fin.ext ((congrArg (d (Fin.succ 0) + ·)
          (blocks_succ (d := fun j => d (swapFirst j.succ)) rfl rfl j a)).symm.trans
            (blocks_succ h' rfl j.succ a).symm)

end RingPlaces

open RingPlaces

variable {R : SymmetricRingSpectrum.{u}}

/-- The multiplication of a commutative symmetric ring spectrum allows every order of the
factors. -/
theorem isPermuted_iterMul (hR : ∀ a b (x : R.R a) (y : R.R b),
      R.act (a + b) (Equiv.Perm.blockShuffle a b) (R.μ a b (a + b) rfl x y) =
        R.μ b a (a + b) (Nat.add_comm b a) y x) {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    Multimorphism.IsPermuted (iterMulMultimorphism R r) τ (iterMulMultimorphism R r) :=
  fun d n h h' x => by
    exact Eq.symm (exchanges (fun b y => central_of_comm y fun a x => hR a b x y) τ d n h h' x)

/-- **The symmetry of the pairings** for a commutative symmetric ring spectrum. -/
theorem iterMul_pairing_perm (hR : ∀ a b (x : R.R a) (y : R.R b),
      R.act (a + b) (Equiv.Perm.blockShuffle a b) (R.μ a b (a + b) rfl x y) =
        R.μ b a (a + b) (Nat.add_comm b a) y x) {r : ℕ} (τ : Equiv.Perm (Fin r)) {k : Fin r → ℤ}
    (φ φ' : ℕ × Fin r ↪ ℕ) (hφ : ∀ a j, φ' (a, j) = φ (a, τ j))
    (x : ∀ i, (forgetToSpectrum.obj R).naiveHomotopyGroup (k i)) :
    (iterMulMultimorphism R r).pairing φ' (fun j => k (τ j)) (fun j => x (τ j)) =
      (Multimorphism.koszulSign k τ : ℤ) • degreeCast _ (Equiv.sum_comp τ k).symm
        ((iterMulMultimorphism R r).pairing φ k x) :=
  (isPermuted_iterMul hR τ).pairing_eq φ φ' hφ x

end ComplementaryLemmas
