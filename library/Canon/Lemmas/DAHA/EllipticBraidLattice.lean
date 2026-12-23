/-
The double affine Hecke algebra at `q = t = 1`.
-/
import Canon.Topology.EllipticBraid.Presentation
import Canon.Lemmas.Coxeter.SymmetricGroup
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.SemidirectProduct

/-!
# `H_n(1, 1)` is the group algebra of `S_n ⋉ ℤ²ⁿ`

The elliptic braid group maps onto the semidirect product of the symmetric group and `n` copies of
the lattice `ℤ²`: `X_i` and `Y_i` are the two translations of the `i`th copy and `T_i` exchanges
the copies `i` and `i + 1`. A homomorphism from the elliptic braid group under which the `T_i`
become involutions factors through it, as the images of all `X_i` and `Y_j` then commute. So the
algebra at `q = t = 1`, where the quadratic relations say `T_i² = 1`, is the group algebra of the
semidirect product.

## Main results

* `EllipticBraid.LatticeGroup.exists_lift`: the factorisation.
* `EllipticBraid.LatticeGroup.exists_mulEquiv`: the relators and the squares of the `T_i` present
  the semidirect product.
* `EllipticBraid.LatticeGroup.exists_algEquiv`: the isomorphism of algebras.
-/

namespace EllipticBraid.LatticeGroup

open SemidirectProduct TorusBraidGroup

/-- The semidirect product of the symmetric group and `n` copies of the lattice `ℤ²`. -/
abbrev W (n : ℕ) : Type :=
  (Fin n → Multiplicative (ℤ × ℤ)) ⋊[mulAutArrow] Equiv.Perm (Fin n)

variable {n : ℕ}

/-- The exchange of the points `i` and `i + 1`. -/
abbrev exch (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩

/-- The symmetric group moves the translations of one copy to those of another. -/
theorem mulAutArrow_mulSingle (σ : Equiv.Perm (Fin n)) (i : Fin n) (v : Multiplicative (ℤ × ℤ)) :
    mulAutArrow σ (Pi.mulSingle i v : Fin n → Multiplicative (ℤ × ℤ)) = Pi.mulSingle (σ i) v := by
  funext j
  change (Pi.mulSingle i v : Fin n → Multiplicative (ℤ × ℤ)) (σ⁻¹ j) = _
  simp only [Pi.mulSingle_apply]
  exact if_congr (Equiv.Perm.inv_eq_iff_eq.trans Iff.rfl) rfl rfl

/-- A translation of the `i`th copy is a product of powers of the two generating ones. -/
theorem mulSingle_eq (i : Fin n) (v : Multiplicative (ℤ × ℤ)) :
    (Pi.mulSingle i v : Fin n → Multiplicative (ℤ × ℤ)) =
      Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) ^ v.toAdd.1 *
        Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) ^ v.toAdd.2 := by
  rw [← Pi.mulSingle_zpow, ← Pi.mulSingle_zpow, ← Pi.mulSingle_mul, ← ofAdd_zsmul, ← ofAdd_zsmul,
    ← ofAdd_add]
  congr 1
  simp

/-- Homomorphisms from the semidirect product that agree on the generators are equal. -/
theorem hom_ext {H : Type*} [Group H] {f g : W n →* H}
    (hx : ∀ i, f (inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))) =
      g (inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))))
    (hy : ∀ i, f (inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))) =
      g (inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))))
    (ht : ∀ i, f (inr (exch i)) = g (inr (exch i))) : f = g := by
  refine SemidirectProduct.hom_ext (MonoidHom.pi_ext fun i v => ?_) ?_
  · simp only [MonoidHom.comp_apply]
    rw [mulSingle_eq]
    simp only [map_mul, map_zpow, hx, hy]
  · cases n with
    | zero => exact MonoidHom.ext fun σ => by rw [Subsingleton.elim σ 1, map_one, map_one]
    | succ m =>
      refine MonoidHom.eq_of_eqOn_denseM (Equiv.Perm.mclosure_swap_castSucc_succ m) ?_
      rintro _ ⟨i, rfl⟩
      exact ht i

/-- A relation among the relators holds in the group. -/
theorem mk_eq_of_mem {a b : FreeGroup (Generator n)} (h : rel a b ∈ relators n) :
    PresentedGroup.mk (relators n) a = PresentedGroup.mk _ b := by
  have := PresentedGroup.one_of_mem h
  rwa [rel, map_mul, map_inv, mul_inv_eq_one] at this

/-- `T_i` commutes with the `X_j` of the other points. -/
theorem t_mul_x_comm (i : Fin (n - 1)) (j : Fin n) (h : (j : ℕ) ≠ i) (h' : (j : ℕ) ≠ i + 1) :
    (T i * X j : TorusBraidGroup n) = X j * T i := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, h, h', Or.inl rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i` commutes with the `Y_j` of the other points. -/
theorem t_mul_y_comm (i : Fin (n - 1)) (j : Fin n) (h : (j : ℕ) ≠ i) (h' : (j : ℕ) ≠ i + 1) :
    (T i * Y j : TorusBraidGroup n) = Y j * T i := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, h, h', Or.inr rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i X_i T_i = X_{i+1}`. -/
theorem t_mul_x_mul_t (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) :
    (T i * X a * T i : TorusBraidGroup n) = X b := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, a, b, ha, hb, Or.inl rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i Y_i T_i = Y_{i+1}`. -/
theorem t_mul_y_mul_t (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) :
    (T i * Y a * T i : TorusBraidGroup n) = Y b := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, a, b, ha, hb, Or.inr rfl⟩)
  simp only [map_mul] at h
  exact h

/-- The cross relation of the first two points. -/
theorem x_mul_y (i : Fin (n - 1)) (a b : Fin n) (hi : (i : ℕ) = 0) (ha : (a : ℕ) = 0)
    (hb : (b : ℕ) = 1) : (X a * Y b : TorusBraidGroup n) = Y b * X a * T i ^ 2 := by
  have h := mk_eq_of_mem (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, a, b, hi, ha, hb, rfl⟩)
  simp only [map_mul, map_pow] at h
  exact h

/-- `Ỹ = Y_1 ⋯ Y_n` commutes with every `X_i`. -/
theorem prod_y_mul_x (i : Fin n) :
    (List.ofFn fun j => (Y j : TorusBraidGroup n)).prod * X i =
      X i * (List.ofFn fun j => (Y j : TorusBraidGroup n)).prod := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨i, rfl⟩)
  simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def] at h
  exact h

section Lift

variable {H : Type*} [Group H] {m : ℕ} (u : TorusBraidGroup (m + 1) →* H)
  (hT : ∀ i, u (T i) * u (T i) = 1)
include hT

/-- The images of the exchanges define a homomorphism from the symmetric group. -/
theorem exists_permHom : ∃ φ : Equiv.Perm (Fin (m + 1)) →* H,
    ∀ i : Fin (m + 1 - 1), φ (exch i) = u (T i) := by
  refine Equiv.Perm.exists_lift_of_coxeter_relations (n := m) (fun i => u (T (n := m + 1) i)) hT
    (fun i j hij => ?_) fun i j hij => ?_
  · have h := mk_eq_of_mem (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, hij, rfl⟩)
    simp only [map_mul] at h
    exact (map_mul u _ _).symm.trans ((congrArg u h).trans (map_mul u _ _))
  · have h := mk_eq_of_mem (n := m + 1) (Or.inr <| Or.inr <| Or.inl ⟨i, j, hij, rfl⟩)
    simp only [map_mul] at h
    have h' := congrArg u h
    rw [map_mul, map_mul, map_mul, map_mul] at h'
    exact h'

variable {φ : Equiv.Perm (Fin (m + 1)) →* H} (hφ : ∀ i : Fin (m + 1 - 1), φ (exch i) = u (T i))
include hφ

/-- Elements that the exchanges permute are permuted by the symmetric group. -/
theorem conj_eq (z : Fin (m + 1) → TorusBraidGroup (m + 1))
    (h₁ : ∀ (i : Fin (m + 1 - 1)) (j : Fin (m + 1)), (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 →
      T i * z j = z j * T i)
    (h₂ : ∀ (i : Fin (m + 1 - 1)) (a b : Fin (m + 1)), (a : ℕ) = i → (b : ℕ) = i + 1 →
      T i * z a * T i = z b) (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    φ σ * u (z j) = u (z (σ j)) * φ σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction generalizing j with
  | one => simp
  | mul σ τ _ _ hσ hτ =>
    rw [map_mul, mul_assoc, hτ, ← mul_assoc, hσ, mul_assoc, Equiv.Perm.mul_apply]
  | mem σ h =>
    obtain ⟨i, rfl⟩ := h
    have h0 : φ (Equiv.swap i.castSucc i.succ) = u (T (n := m + 1) i) := hφ i
    rw [h0]
    have key := h₂ i i.castSucc i.succ rfl rfl
    obtain rfl | hj := eq_or_ne j i.castSucc
    · rw [Equiv.swap_apply_left, ← key]
      simp only [map_mul, mul_assoc, hT, mul_one]
    · obtain rfl | hj' := eq_or_ne j i.succ
      · rw [Equiv.swap_apply_right, ← key]
        simp only [map_mul, ← mul_assoc, hT, one_mul]
      · rw [Equiv.swap_apply_of_ne_of_ne hj hj', ← map_mul, ← map_mul]
        exact congrArg u (h₁ i j (fun h => hj (Fin.ext h)) fun h => hj' (Fin.ext h))

/-- `X_i` and `Y_j` commute for different points. -/
theorem commute_x_y_of_ne {i j : Fin (m + 1)} (hij : i ≠ j) : Commute (u (X i)) (u (Y j)) := by
  have hx := conj_eq u hT hφ X (fun i j => t_mul_x_comm i j) fun i a b => t_mul_x_mul_t i a b
  have hy := conj_eq u hT hφ Y (fun i j => t_mul_y_comm i j) fun i a b => t_mul_y_mul_t i a b
  cases m with
  | zero => exact absurd (Fin.ext (by omega)) hij
  | succ m =>
    have h01 : (0 : Fin (m + 1 + 1)) ≠ 1 := Fin.zero_ne_one
    have hj : Equiv.swap 0 i j ≠ 0 := fun h => hij (by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
      exact h.symm)
    have h0 := hx (Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j)) 0
    have h1 := hy (Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j)) 1
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hj.symm, Equiv.swap_apply_left] at h0
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
    have hc : u (X (0 : Fin (m + 1 + 1))) * u (Y 1) = u (Y 1) * u (X 0) := by
      rw [← map_mul, x_mul_y (n := m + 1 + 1) ⟨0, by omega⟩ 0 1 rfl rfl rfl, map_mul, map_mul,
        map_pow, pow_two, hT, mul_one]
    refine mul_right_cancel (b := φ (Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j))) ?_
    rw [mul_assoc, ← h1, ← mul_assoc, ← h0, mul_assoc, hc, ← mul_assoc, h1, mul_assoc, h0,
      mul_assoc]

/-- `X_i` and `Y_i` commute, as `X_i` commutes with the other `Y_j` and with their product. -/
theorem commute_x_y (i j : Fin (m + 1)) : Commute (u (X i)) (u (Y j)) := by
  obtain rfl | hij := eq_or_ne i j
  · have hl : ∀ l : List (Fin (m + 1)), i ∉ l →
        Commute (u (X i)) (u (l.map fun j => Y j).prod) := fun l hl => by
      rw [map_list_prod, List.map_map]
      refine Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact commute_x_y_of_ne u hT hφ fun h => hl (h ▸ hj)
    obtain ⟨l, l', hll⟩ := List.append_of_mem (List.mem_finRange i)
    have hnd := List.nodup_finRange (m + 1)
    rw [hll, List.nodup_append, List.nodup_cons] at hnd
    have h := prod_y_mul_x i
    rw [List.ofFn_eq_map, hll, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons] at h
    have h' := congrArg u h
    simp only [map_mul] at h'
    have h1 := hl l fun hi => hnd.2.2 i hi i List.mem_cons_self rfl
    have h2 := hl l' hnd.2.1.1
    have h3 := (h1.inv_right.mul_right (Commute.symm h')).mul_right h2.inv_right
    rwa [inv_mul_cancel_left, mul_assoc, mul_inv_cancel, mul_one] at h3
  · exact commute_x_y_of_ne u hT hφ hij

omit hφ hT in
/-- `X_i` and `X_j` commute. -/
theorem commute_x_x (i j : Fin (m + 1)) : Commute (u (X i)) (u (X j)) := by
  have h := mk_eq_of_mem (n := m + 1) (Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul] at h
  have h' := congrArg u h
  rwa [map_mul, map_mul] at h'

omit hφ hT in
/-- `Y_i` and `Y_j` commute. -/
theorem commute_y_y (i j : Fin (m + 1)) : Commute (u (Y i)) (u (Y j)) := by
  have h := mk_eq_of_mem (n := m + 1) (Or.inr <| Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul] at h
  have h' := congrArg u h
  rwa [map_mul, map_mul] at h'

/-- If the squares of the `T_i` go to `1`, then the homomorphism factors through the semidirect
product. -/
theorem exists_lift_succ : ∃ ψ : W (m + 1) →* H,
    (∀ i, ψ (inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))) = u (X i)) ∧
      (∀ i, ψ (inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))) = u (Y i)) ∧
        ∀ i, ψ (inr (exch i)) = u (T i) := by
  have hxy := commute_x_y u hT hφ
  let ϕ : ∀ _ : Fin (m + 1), Multiplicative (ℤ × ℤ) →* H := fun i =>
    { toFun := fun p => u (X i) ^ p.toAdd.1 * u (Y i) ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p p' => by
        have hc := ((hxy i i).zpow_zpow p'.toAdd.1 p.toAdd.2).eq
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc, ← mul_assoc (u (X i) ^ p'.toAdd.1), hc]
        simp only [mul_assoc] }
  have hϕ : Pairwise fun i j => ∀ p q, Commute (ϕ i p) (ϕ j q) := fun i j _ p q =>
    (((commute_x_x u i j).zpow_zpow _ _).mul_right ((hxy i j).zpow_zpow _ _)).mul_left
      (((hxy j i).symm.zpow_zpow _ _).mul_right ((commute_y_y u i j).zpow_zpow _ _))
  have hx := conj_eq u hT hφ X (fun i j => t_mul_x_comm i j) fun i a b => t_mul_x_mul_t i a b
  have hy := conj_eq u hT hφ Y (fun i j => t_mul_y_comm i j) fun i a b => t_mul_y_mul_t i a b
  refine ⟨SemidirectProduct.lift (MonoidHom.noncommPiCoprod ϕ hϕ) φ fun σ =>
    MonoidHom.pi_ext fun i v => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, mulAutArrow_mulSingle,
      MonoidHom.noncommPiCoprod_mulSingle, MulAut.conj_apply]
    refine eq_mul_inv_of_mul_eq ?_
    have h1 : SemiconjBy (φ σ) (u (X i)) (u (X (σ i))) := hx σ i
    have h2 : SemiconjBy (φ σ) (u (Y i)) (u (Y (σ i))) := hy σ i
    exact ((h1.zpow_right v.toAdd.1).mul_right (h2.zpow_right v.toAdd.2)).eq.symm
  · rw [SemidirectProduct.lift_inl, MonoidHom.noncommPiCoprod_mulSingle]
    simp [ϕ]
  · rw [SemidirectProduct.lift_inl, MonoidHom.noncommPiCoprod_mulSingle]
    simp [ϕ]
  · rw [SemidirectProduct.lift_inr, hφ]

end Lift

/-- If the squares of the `T_i` go to `1`, then a homomorphism from the elliptic braid group factors
through the semidirect product of the symmetric group and the lattice. -/
theorem exists_lift {H : Type*} [Group H] (u : TorusBraidGroup n →* H)
    (hT : ∀ i, u (T i) * u (T i) = 1) : ∃ ψ : W n →* H,
    (∀ i, ψ (inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))) = u (X i)) ∧
      (∀ i, ψ (inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))) = u (Y i)) ∧
        ∀ i, ψ (inr (exch i)) = u (T i) := by
  cases n with
  | zero => exact ⟨1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m =>
    obtain ⟨φ, hφ⟩ := exists_permHom u hT
    exact exists_lift_succ u hT hφ

/-- An exchange carries a translation to that of the exchanged point. -/
theorem inr_mul_inl_mul_inr (i : Fin (n - 1)) (a : Fin n) (v : Multiplicative (ℤ × ℤ)) :
    (inr (exch i) * inl (Pi.mulSingle a v) * inr (exch i) : W n) =
      inl (Pi.mulSingle (exch i a) v) := by
  rw [← mulAutArrow_mulSingle, inl_aut, Equiv.swap_inv]

/-- The elliptic braid group maps to the semidirect product. -/
theorem exists_toLattice (n : ℕ) : ∃ θ : TorusBraidGroup n →* W n,
    (∀ i, θ (X i) = inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))) ∧
      (∀ i, θ (Y i) = inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))) ∧
        ∀ i, θ (T i) = inr (exch i) := by
  let f : Generator n → W n :=
    Sum.elim (fun i => inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))))
      (Sum.elim (fun i => inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))))
        fun i => inr (exch i))
  have hsq : ∀ i : Fin (n - 1), (inr (exch i) * inr (exch i) : W n) = 1 := fun i => by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hinl : ∀ p q : Fin n → Multiplicative (ℤ × ℤ), (inl p * inl q : W n) = inl q * inl p :=
    fun p q => by rw [← map_mul, mul_comm, map_mul]
  have hc : ∀ (i : Fin (n - 1)) (j : Fin n) (v : Multiplicative (ℤ × ℤ)), (j : ℕ) ≠ i →
      (j : ℕ) ≠ i + 1 → (inr (exch i) * inl (Pi.mulSingle j v) : W n) =
        inl (Pi.mulSingle j v) * inr (exch i) := fun i j v h h' => by
    have key := inr_mul_inl_mul_inr i j v
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Fin.val e))
      fun e => h' (congrArg Fin.val e)] at key
    calc (inr (exch i) * inl (Pi.mulSingle j v) : W n)
        = inr (exch i) * inl (Pi.mulSingle j v) * (inr (exch i) * inr (exch i)) := by
          rw [hsq, mul_one]
      _ = inl (Pi.mulSingle j v) * inr (exch i) := by rw [← mul_assoc, key]
  have hr : ∀ r ∈ relators n, FreeGroup.lift f r = 1 := by
    rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
      ⟨i, rfl⟩)
    all_goals
      simp only [rel, map_mul, map_pow, map_inv, map_list_prod, List.map_ofFn,
        Function.comp_def, gen, FreeGroup.lift_apply_of, f, Sum.elim_inl, Sum.elim_inr]
      rw [mul_inv_eq_one]
    · exact hinl _ _
    · exact hinl _ _
    · simp only [← map_mul]
      refine congrArg inr (Equiv.ext fun c => Fin.ext ?_)
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      grind
    · simp only [← map_mul]
      refine congrArg inr (Equiv.ext fun c => Fin.ext ?_)
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      grind
    · exact hc i j _ h1 h2
    · exact hc i j _ h1 h2
    · rw [inr_mul_inl_mul_inr, show a = ⟨i, by omega⟩ from Fin.ext ha, Equiv.swap_apply_left,
        show b = ⟨i + 1, by omega⟩ from Fin.ext hb]
    · rw [inr_mul_inl_mul_inr, show a = ⟨i, by omega⟩ from Fin.ext ha, Equiv.swap_apply_left,
        show b = ⟨i + 1, by omega⟩ from Fin.ext hb]
    · rw [pow_two, hsq, mul_one]
      exact hinl _ _
    · refine (Commute.list_prod_left _ _ fun g hg => ?_).eq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
      exact hinl _ _
  exact ⟨PresentedGroup.toGroup hr, fun i => PresentedGroup.toGroup.of hr,
    fun i => PresentedGroup.toGroup.of hr, fun i => PresentedGroup.toGroup.of hr⟩

/-- The relators of the elliptic braid group and the squares of the `T_i` present the semidirect
product of the symmetric group and the lattice. -/
theorem exists_mulEquiv (n : ℕ) :
    ∃ e : PresentedGroup (relators n ∪ Set.range fun i => gen (Generator.T i) ^ 2) ≃* W n,
      (∀ i, e (.of (Generator.X i)) =
        inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))) ∧
      (∀ i, e (.of (Generator.Y i)) =
        inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))) ∧
      ∀ i, e (.of (Generator.T i)) = inr (exch i) := by
  let R : Set (FreeGroup (Generator n)) :=
    relators n ∪ Set.range fun i => gen (Generator.T i) ^ 2
  obtain ⟨θ, hX, hY, hT⟩ := exists_toLattice n
  have hu : ∀ r ∈ relators n, FreeGroup.lift (PresentedGroup.of (rels := R)) r = 1 := fun r hr =>
    (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (PresentedGroup.of (rels := R)))
      (PresentedGroup.mk R) fun _ => FreeGroup.lift_apply_of) r).trans
        (PresentedGroup.one_of_mem (Or.inl hr))
  let u : TorusBraidGroup n →* PresentedGroup R := PresentedGroup.toGroup hu
  have hof (g : Generator n) : u (PresentedGroup.of g) = PresentedGroup.of g :=
    PresentedGroup.toGroup.of hu
  obtain ⟨ψ, hx, hy, ht⟩ := exists_lift u fun i => by
    rw [hof, ← pow_two]
    exact PresentedGroup.one_of_mem (rels := R) (Or.inr ⟨i, rfl⟩)
  let f : Generator n → W n := fun g => θ (PresentedGroup.of g)
  have hf (r : FreeGroup (Generator n)) : FreeGroup.lift f r = θ (PresentedGroup.mk _ r) :=
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift f) (θ.comp (PresentedGroup.mk _))
      fun _ => FreeGroup.lift_apply_of) r
  have hr : ∀ r ∈ R, FreeGroup.lift f r = 1 := by
    rintro r (hr | ⟨i, rfl⟩)
    · rw [hf, PresentedGroup.one_of_mem hr, map_one]
    · rw [map_pow, FreeGroup.lift_apply_of, pow_two]
      exact (congrArg (fun w => w * w) (hT i)).trans
        (by rw [← map_mul, Equiv.swap_mul_self, map_one])
  have hof' (g : Generator n) : PresentedGroup.toGroup hr (PresentedGroup.of g) = f g :=
    PresentedGroup.toGroup.of hr
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hr) ψ ?_ ?_, fun i => (hof' _).trans (hX i),
    fun i => (hof' _).trans (hY i), fun i => (hof' _).trans (hT i)⟩
  · refine PresentedGroup.ext ?_
    rintro (i | i | i)
    · exact (congrArg ψ ((hof' _).trans (hX i))).trans ((hx i).trans (hof _))
    · exact (congrArg ψ ((hof' _).trans (hY i))).trans ((hy i).trans (hof _))
    · exact (congrArg ψ ((hof' _).trans (hT i))).trans ((ht i).trans (hof _))
  · refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · exact (congrArg (PresentedGroup.toGroup hr) ((hx i).trans (hof _))).trans
        ((hof' _).trans (hX i))
    · exact (congrArg (PresentedGroup.toGroup hr) ((hy i).trans (hof _))).trans
        ((hof' _).trans (hY i))
    · exact (congrArg (PresentedGroup.toGroup hr) ((ht i).trans (hof _))).trans
        ((hof' _).trans (hT i))

/-- At `q = t = 1` the squares of the `T_i` are `1`. -/
theorem ofGroup_t_mul_self (k : Type*) [CommRing k] (i : Fin (n - 1)) :
    DAHA.ofGroup k n 1 1 (T i) * DAHA.ofGroup k n 1 1 (T i) = 1 := by
  have h : (DAHA.ofGroup k n 1 1 (T i) - 1) * (DAHA.ofGroup k n 1 1 (T i) + 1) = 0 := by
    have h := RingQuot.mkAlgHom_rel k (s := DAHA.Rel k n 1 1) ⟨i, rfl, rfl⟩
    simp only [map_mul, map_sub, map_add, map_zero, mul_one, inv_one, Units.val_one, map_one] at h
    exact h
  simp only [sub_mul, mul_add, one_mul, mul_one] at h
  refine sub_eq_zero.1 (Eq.trans ?_ h)
  abel

/-- **The double affine Hecke algebra at `q = t = 1`** is the group algebra of the semidirect
product of the symmetric group and the lattice: `X_i` and `Y_i` are the two translations of the
`i`th copy of `ℤ²` and `T_i` exchanges the copies `i` and `i + 1`. -/
theorem exists_algEquiv (k : Type*) [CommRing k] (n : ℕ) :
    ∃ e : DAHA k n 1 1 ≃ₐ[k] MonoidAlgebra k (W n),
      (∀ i, e (DAHA.ofGroup k n 1 1 (X i)) =
        MonoidAlgebra.of k _ (inl (Pi.mulSingle i (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))))) ∧
      (∀ i, e (DAHA.ofGroup k n 1 1 (Y i)) =
        MonoidAlgebra.of k _ (inl (Pi.mulSingle i (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))))) ∧
      ∀ i, e (DAHA.ofGroup k n 1 1 (T i)) = MonoidAlgebra.of k _ (inr (exch i)) := by
  obtain ⟨θ, hX, hY, hT⟩ := exists_toLattice n
  let u : TorusBraidGroup n →* (DAHA k n 1 1)ˣ := (DAHA.ofGroup k n 1 1).toHomUnits
  obtain ⟨ψ, hx, hy, ht⟩ := exists_lift u fun i => Units.ext (ofGroup_t_mul_self k i)
  let F := MonoidAlgebra.lift k (MonoidAlgebra k (W n)) (TorusBraidGroup n)
    ((MonoidAlgebra.of k (W n)).comp θ)
  have hF : ∀ g, F (MonoidAlgebra.of k _ g) = MonoidAlgebra.of k _ (θ g) := fun g => by simp [F]
  let f : DAHA k n 1 1 →ₐ[k] MonoidAlgebra k (W n) :=
    RingQuot.liftAlgHom k ⟨F, fun a b ⟨i, ha, hb⟩ => by
      have hsq : F (DAHA.t k n i) * F (DAHA.t k n i) = 1 := by
        rw [DAHA.t, hF, ← map_mul]
        change MonoidAlgebra.of k _ (θ (T i) * θ (T i)) = 1
        rw [hT, ← map_mul, Equiv.swap_mul_self, map_one, map_one]
      rw [ha, hb, map_zero, map_mul, map_sub, map_add, AlgHom.commutes, AlgHom.commutes]
      simp only [mul_one, inv_one, Units.val_one, map_one, sub_mul, mul_add, one_mul, hsq]
      abel⟩
  have hf : ∀ g, f (DAHA.ofGroup k n 1 1 g) = MonoidAlgebra.of k _ (θ g) := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ F _ (MonoidAlgebra.of k _ g)).trans (hF g)
  let h : MonoidAlgebra k (W n) →ₐ[k] DAHA k n 1 1 :=
    MonoidAlgebra.lift k _ (W n) ((Units.coeHom _).comp ψ)
  have hh : ∀ w, h (MonoidAlgebra.of k _ w) = ψ w := fun w => by simp [h]
  have hfψ : (Units.map (f : DAHA k n 1 1 →* MonoidAlgebra k (W n))).comp ψ =
      (MonoidAlgebra.of k (W n)).toHomUnits := by
    refine hom_ext (fun i => Units.ext ?_) (fun i => Units.ext ?_) fun i => Units.ext ?_
    · change f (ψ _) = MonoidAlgebra.of k _ _
      rw [hx]
      exact (hf _).trans (by rw [hX])
    · change f (ψ _) = MonoidAlgebra.of k _ _
      rw [hy]
      exact (hf _).trans (by rw [hY])
    · change f (ψ _) = MonoidAlgebra.of k _ _
      rw [ht]
      exact (hf _).trans (by rw [hT])
  have hψθ : ψ.comp θ = u := by
    refine PresentedGroup.ext ?_
    rintro (i | i | i)
    · exact (congrArg ψ (hX i)).trans (hx i)
    · exact (congrArg ψ (hY i)).trans (hy i)
    · exact (congrArg ψ (hT i)).trans (ht i)
  refine ⟨AlgEquiv.ofAlgHom f h ?_ ?_, fun i => (hf _).trans (by rw [hX]),
    fun i => (hf _).trans (by rw [hY]), fun i => (hf _).trans (by rw [hT])⟩
  · refine (MonoidAlgebra.lift k _ _).symm.injective (MonoidHom.ext fun w => ?_)
    exact (congrArg f (hh w)).trans (congrArg Units.val (DFunLike.congr_fun hfψ w))
  · refine RingQuot.ringQuot_ext' k _ _
      ((MonoidAlgebra.lift k _ _).symm.injective (MonoidHom.ext fun g => ?_))
    exact (congrArg h (hf g)).trans ((hh _).trans (congrArg Units.val (DFunLike.congr_fun hψθ g)))

end EllipticBraid.LatticeGroup
