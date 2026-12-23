/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RelativeDeRham
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Growth of a module tensored with a transfer module

Let `Φ` and `Φ'` be frames of ranks `n` and `d`, let `T` be a left module over the operators of
`Φ` and a module over the functions of `Φ'`, generated over these functions by the monomials of
`Φ` applied to one element `e`, on which the functions of `Φ` act through a map `φ` to those of
`Φ'` and on which each derivation of `Φ'` acts from the right as a combination of derivations of
`Φ`. The transfer module of a map between affine schemes with coordinates is of this kind, in the
coordinates of source and target. If a module `M` over `Φ'` has
growth `d`, then `T ⊗ M` with the coordinates and derivations of `Φ'` has fibre growth over `Φ`:
no properness and no finiteness of the map is needed.

## Main results

* `DifferentialFrame.transferDerivation`: the derivations acting on `T ⊗ M`.
* `DifferentialFrame.hasFibreGrowth_transfer`
-/

noncomputable section

open Module TensorProduct

namespace DifferentialFrame

variable {k R D R' D' : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  [CommRing R'] [Algebra k R'] [Ring D'] [Algebra k D'] {n d : ℕ}
  (Φ : DifferentialFrame R D n) (Φ' : DifferentialFrame R' D' d)
  {T M : Type*} [AddCommGroup T] [Module D T] [Module R' T] [SMulCommClass R' D T]
  [AddCommGroup M] [Module D' M] [Module R' M]
  (hM : ∀ (r : R') (m : M), Φ'.coeff r • m = r • m)

section Derivation

variable (i : Fin d) (θ : T →ₗ[D] T) (hθ : ∀ (r : R') t, θ (r • t) = r • θ t - Φ'.der i r • t)

/-- A derivation of `Φ'` on `T ⊗ M`: `t ⊗ m ↦ t ⊗ ∂ m - θ t ⊗ m`, where `θ` is the right action
of the derivation on `T`. -/
def transferDerivationAddHom : T ⊗[R'] M →+ T ⊗[R'] M :=
  liftAddHom
    (AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk' (fun m => t ⊗ₜ[R'] (Φ'.op i • m) - θ t ⊗ₜ[R'] m)
        fun a b => by simp only [smul_add, tmul_add]; abel)
      fun s t => AddMonoidHom.ext fun m => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul]; abel)
    fun r t m => by
      have e : Φ'.op i • r • m = r • Φ'.op i • m + Φ'.der i r • m := by
        rw [← hM r, smul_smul, Φ'.op_coeff, add_smul, mul_smul, hM, hM]
      simp only [AddMonoidHom.mk'_apply, e, hθ, tmul_add, sub_tmul, smul_tmul]
      abel

/-- The derivation commutes with the operators acting on `T`. -/
def transferDerivation : T ⊗[R'] M →ₗ[D] T ⊗[R'] M where
  __ := transferDerivationAddHom Φ' hM i θ hθ
  map_smul' P z := by
    change transferDerivationAddHom Φ' hM i θ hθ (P • z) =
      P • transferDerivationAddHom Φ' hM i θ hθ z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t m =>
      simp [transferDerivationAddHom, liftAddHom_tmul, smul_tmul', map_smul, smul_sub]
    | add a b ha hb => simp [smul_add, ha, hb]

@[simp]
theorem transferDerivation_tmul (t : T) (m : M) :
    transferDerivation Φ' hM i θ hθ (t ⊗ₜ[R'] m) = t ⊗ₜ[R'] (Φ'.op i • m) - θ t ⊗ₜ[R'] m :=
  rfl

end Derivation

section Degree

variable {σ : Type*} [Finite σ] (g : σ → R)

/-- The derivations of a frame raise degrees in finitely many generators by a bounded amount. -/
theorem exists_forall_der_mem_degreeLE (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    ∃ K, 1 ≤ K ∧ ∀ (l : Fin n) p, ∀ r ∈ Submodule.span k (insert 1 (Set.range g)) ^ p,
      Φ.der l r ∈ Submodule.span k (insert 1 (Set.range g)) ^ (p + K) := by
  have := Fintype.ofFinite σ
  let G : Submodule k R := Submodule.span k (insert 1 (Set.range g))
  have hG1 : (1 : R) ∈ G := Submodule.subset_span (Set.mem_insert _ _)
  have hGmono : ∀ {p q : ℕ}, p ≤ q → G ^ p ≤ G ^ q := fun {p q} hpq => by
    induction q, hpq using Nat.le_induction with
    | base => exact le_rfl
    | succ q _ ih =>
      refine ih.trans fun y hy => ?_
      rw [pow_succ]
      simpa using Submodule.mul_mem_mul hy hG1
  have hGex : ∀ r : R, ∃ p, r ∈ G ^ p := fun r => by
    have hr : r ∈ Algebra.adjoin k (Set.range g) := hg ▸ trivial
    induction hr using Algebra.adjoin_induction with
    | mem y hy => exact ⟨1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ hy)⟩
    | algebraMap b => exact ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem b⟩
    | add y z _ _ hy hz =>
      obtain ⟨p, hp⟩ := hy
      obtain ⟨q, hq⟩ := hz
      exact ⟨p + q, add_mem (hGmono (by omega) hp) (hGmono (by omega) hq)⟩
    | mul y z _ _ hy hz =>
      obtain ⟨p, hp⟩ := hy
      obtain ⟨q, hq⟩ := hz
      exact ⟨p + q, by rw [pow_add]; exact Submodule.mul_mem_mul hp hq⟩
  choose deg hdeg using hGex
  let K := (∑ l, ∑ s, deg (Φ.der l (g s))) + 1
  refine ⟨K, Nat.le_add_left 1 _, ?_⟩
  have hder0 : ∀ l b, Φ.der l (algebraMap k R b) = 0 := fun l b => by
    refine Φ.coeff_injective ?_
    have := Φ.op_coeff l (algebraMap k R b)
    rw [hk, ← Algebra.commutes] at this
    rw [map_zero]
    exact left_eq_add.1 this
  have hderG : ∀ l p, ∀ r ∈ G ^ p, Φ.der l r ∈ G ^ (p + K) := by
    intro l p
    have hgen : ∀ r ∈ G, Φ.der l r ∈ G ^ (1 + K) := fun r hr => by
      induction hr using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | ⟨s, rfl⟩
        · simp
        · refine hGmono ?_ (hdeg _)
          have := Finset.single_le_sum (f := fun s => deg (Φ.der l (g s)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          have := Finset.single_le_sum (f := fun l => ∑ s, deg (Φ.der l (g s)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          omega
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul b y _ hy =>
        rw [Algebra.smul_def, Derivation.leibniz, hder0, smul_zero, add_zero, smul_eq_mul,
          ← Algebra.smul_def]
        exact Submodule.smul_mem _ b hy
    induction p with
    | zero =>
      intro r hr
      rw [pow_zero, Submodule.mem_one] at hr
      obtain ⟨b, rfl⟩ := hr
      rw [hder0]
      exact zero_mem _
    | succ p ih =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr (fun y hy z hz => ?_) fun y z hy hz => ?_
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine add_mem ?_ ?_
        · exact hGmono (show p + (1 + K) ≤ p + 1 + K by omega)
            (by rw [pow_add]; exact Submodule.mul_mem_mul hy (hgen z hz))
        · refine hGmono (show 1 + (p + K) ≤ p + 1 + K by omega) ?_
          rw [pow_add, pow_one]
          exact Submodule.mul_mem_mul hz (ih y hy)
      · rw [map_add]
        exact add_mem hy hz
  exact hderG

end Degree

/-- The dimension of a finite sum of subspaces is at most the sum of the dimensions. -/
theorem finrank_finset_sup_le {V ι : Type*} [AddCommGroup V] [Module k V]
    (W : ι → Submodule k V) [∀ i, Module.Finite k (W i)] (t : Finset ι) :
    Module.Finite k ↥(t.sup W) ∧ finrank k ↥(t.sup W) ≤ ∑ i ∈ t, finrank k (W i) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨by rw [Finset.sup_empty]; infer_instance, by simp⟩
  | insert β t hβ ih =>
    obtain ⟨hfin, hle⟩ := ih
    rw [Finset.sup_insert, Finset.sum_insert hβ]
    exact ⟨inferInstance,
      (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hle _)⟩

section BoxLevel

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (L : (Fin n →₀ ℕ) → V →ₗ[k] W) (F : ℕ → Submodule k V) (K B : ℕ)

/-- The step `j` of the filtration of a module spanned by images `L α` of a filtered space, an
index `α` weighing `K |α|` and the level `B i` weighing `i`. -/
def weightedLevel (j : ℕ) : Submodule k W :=
  ⨆ β : Fin n → Fin (j + 1), Submodule.map (L (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)))
    (if K * Finsupp.degree (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) ≤ j then
      F (B * (j - K * Finsupp.degree (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ))))
    else ⊥)

variable {L F K B}

theorem mem_weightedLevel (hF : Monotone F) (hK : 1 ≤ K) {α : Fin n →₀ ℕ} {i j : ℕ} {m : V}
    (hj : K * Finsupp.degree α + i ≤ j) (hm : m ∈ F (B * i)) :
    L α m ∈ weightedLevel L F K B j := by
  have hα : ∀ l, α l < j + 1 := fun l => by
    have h₁ : α l ≤ Finsupp.degree α := Finsupp.le_degree l α
    have h₂ : Finsupp.degree α ≤ K * Finsupp.degree α := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine Submodule.mem_iSup_of_mem (fun l => ⟨α l, hα l⟩) ?_
  have he' : (Finsupp.equivFunOnFinite.symm fun l => α l) = α := Finsupp.ext fun _ => rfl
  simp only [he']
  rw [if_pos (by omega)]
  exact ⟨m, hF (Nat.mul_le_mul_left _ (by omega)) hm, rfl⟩

theorem weightedLevel_le {j : ℕ} {Z : Submodule k W}
    (hZ : ∀ α i m, K * Finsupp.degree α + i ≤ j → m ∈ F (B * i) → L α m ∈ Z) :
    weightedLevel L F K B j ≤ Z :=
  iSup_le fun β => by
    rintro _ ⟨m, hm, rfl⟩
    split_ifs at hm with hβ
    · exact hZ _ _ m (Nat.add_sub_cancel' hβ).le hm
    · rw [(Submodule.mem_bot k).1 hm, map_zero]
      exact zero_mem _

theorem finite_weightedLevel_and_finrank_le (hF : ∀ i, Module.Finite k (F i)) {c d : ℕ}
    (hc : ∀ i, finrank k (F i) ≤ c * (i + 1) ^ d) (j : ℕ) :
    Module.Finite k (weightedLevel L F K B j) ∧
      finrank k (weightedLevel L F K B j) ≤ c * (B * j + 1) ^ d * (j + 1) ^ n := by
  let U : (Fin n → Fin (j + 1)) → Submodule k V := fun β =>
    if K * Finsupp.degree (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) ≤ j then
      F (B * (j - K * Finsupp.degree (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ))))
    else ⊥
  have hU : ∀ β, Module.Finite k (U β) ∧ finrank k (U β) ≤ c * (B * j + 1) ^ d := fun β => by
    suffices ∃ i ≤ B * j, U β = F i ∨ U β = ⊥ by
      obtain ⟨i, hi, e | e⟩ := this <;> rw [e]
      · exact ⟨hF i, (hc i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
      · exact ⟨inferInstance, by simp⟩
    simp only [U]
    by_cases hβ : K * Finsupp.degree (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) ≤ j
    · exact ⟨_, Nat.mul_le_mul_left _ (Nat.sub_le _ _), Or.inl (if_pos hβ)⟩
    · exact ⟨0, Nat.zero_le _, Or.inr (if_neg hβ)⟩
  have := fun β => (hU β).1
  let P : (Fin n → Fin (j + 1)) → Submodule k W := fun β =>
    (U β).map (L (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)))
  have hS : weightedLevel L F K B j = Finset.univ.sup P := (Finset.sup_univ_eq_iSup P).symm
  obtain ⟨h₁, h₂⟩ := finrank_finset_sup_le P Finset.univ
  rw [hS]
  refine ⟨h₁, h₂.trans ((Finset.sum_le_card_nsmul _ _ (c * (B * j + 1) ^ d) fun β _ =>
    (Submodule.finrank_map_le _ _).trans (hU β).2).trans (le_of_eq ?_))⟩
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    mul_comm]

end BoxLevel

variable [Module k M] [IsScalarTower k D' M] [Module k (T ⊗[R'] M)]
  [IsScalarTower k D (T ⊗[R'] M)] {σ σ' : Type*} [Finite σ] (g : σ → R) (g' : σ' → R')

include hM in
/-- **Fibre growth of `T ⊗ M`.** -/
theorem hasFibreGrowth_transfer (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (hk' : ∀ c, Φ'.coeff (algebraMap k R' c) = algebraMap k D' c)
    (hg' : Algebra.adjoin k (Set.range g') = ⊤) (h : Φ'.HasGrowth k g' M d)
    (φ : R →+* R') (hφ : ∀ c, φ (algebraMap k R c) = algebraMap k R' c)
    (e : T) (he : ∀ r, Φ.coeff r • e = φ r • e)
    (hspan : Submodule.span R' (Set.range fun a => Φ.opMonomial a • e) = ⊤)
    (θ : Fin d → (T →ₗ[D] T)) (hθ : ∀ i (r : R') t, θ i (r • t) = r • θ i t - Φ'.der i r • t)
    (a : Fin d → Fin n → R') (hθe : ∀ i, θ i e = ∑ l, a i l • (Φ.op l • e))
    (x : Fin d → R') (X : Fin d → (T ⊗[R'] M →ₗ[D] T ⊗[R'] M))
    (hX : ∀ i t m, X i (t ⊗ₜ m) = t ⊗ₜ[R'] (x i • m)) :
    Φ.HasFibreGrowth k g X fun i => transferDerivation Φ' hM i (θ i) (hθ i) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨F, c, hF, hc⟩ := h
  -- the functions of `Φ` of bounded degree
  obtain ⟨K, hK, hderG⟩ := exists_forall_der_mem_degreeLE Φ g hk hg
  let G : Submodule k R := Submodule.span k (insert 1 (Set.range g))
  -- the steps of the filtration of `M`
  choose w hw using hF.exists_coeff_mem hk' hg'
  let B := (∑ s, w (φ (g s))) + (∑ i, w (x i)) + (∑ i, ∑ l, w (a i l)) + 1
  have hstep : ∀ r : R', w r ≤ B → ∀ i, ∀ m ∈ F (B * i), r • m ∈ F (B * (i + 1)) :=
    fun r hr i m hm => by
      rw [← hM]
      exact hF.mono (by rw [Nat.mul_succ]; omega) (hw r _ m hm)
  have hGM : ∀ p, ∀ r ∈ G ^ p, ∀ i, ∀ m ∈ F (B * i), φ r • m ∈ F (B * (i + p)) := by
    intro p
    induction p with
    | zero =>
      intro r hr i m hm
      rw [pow_zero, Submodule.mem_one] at hr
      obtain ⟨b, rfl⟩ := hr
      rw [hφ, ← hM, hk', algebraMap_smul]
      exact Submodule.smul_mem _ b hm
    | succ p ih =>
      intro r hr i m hm
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr (fun y hy z hz => ?_) fun y z hy hz => ?_
      · rw [map_mul, mul_smul, ← Nat.add_assoc, Nat.add_right_comm]
        refine ih y hy (i + 1) _ ?_
        induction hz using Submodule.span_induction with
        | mem z hz =>
          rcases hz with rfl | ⟨s, rfl⟩
          · rw [map_one, one_smul]
            exact hF.mono (Nat.mul_le_mul_left _ (Nat.le_succ i)) hm
          · exact hstep _ (by
              have := Finset.single_le_sum (f := fun s => w (φ (g s)))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
              omega) i m hm
        | zero => simp
        | add y z _ _ hy hz => rw [map_add, add_smul]; exact add_mem hy hz
        | smul b y _ hy =>
          rw [Algebra.smul_def, map_mul, hφ, mul_smul, ← hM, hk', algebraMap_smul]
          exact Submodule.smul_mem _ b hy
      · rw [map_add, add_smul]
        exact add_mem hy hz
  -- the filtration of the tensor product
  let L (α : Fin n →₀ ℕ) : M →ₗ[k] T ⊗[R'] M :=
    { toFun := fun m => Φ.opMonomial α • (e ⊗ₜ[R'] m)
      map_add' := fun m m' => by rw [tmul_add, smul_add]
      map_smul' := fun b m => by
        rw [RingHom.id_apply, ← algebraMap_smul D' b m, ← hk', hM, ← smul_tmul, ← hφ, ← he,
          ← smul_tmul', hk, smul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul] }
  let S (j : ℕ) : Submodule k (T ⊗[R'] M) := weightedLevel L F K B j
  have memS : ∀ {α i j m}, K * Finsupp.degree α + i ≤ j → m ∈ F (B * i) → L α m ∈ S j :=
    mem_weightedLevel hF.mono hK
  have leS : ∀ {j} {Z : Submodule k (T ⊗[R'] M)},
      (∀ α i m, K * Finsupp.degree α + i ≤ j → m ∈ F (B * i) → L α m ∈ Z) → S j ≤ Z :=
    weightedLevel_le
  have hS : Monotone S := fun p q hpq => leS fun α i m hj hm => memS (hj.trans hpq) hm
  have hop : ∀ l j, ∀ z ∈ S j, Φ.op l • z ∈ S (j + K) := fun l j z hz => by
    let f : T ⊗[R'] M →ₗ[k] T ⊗[R'] M :=
      { toFun := (Φ.op l • ·)
        map_add' := smul_add _
        map_smul' := fun b y => by
          rw [RingHom.id_apply, ← algebraMap_smul D b y, smul_smul, ← Algebra.commutes, mul_smul,
            algebraMap_smul] }
    refine (leS (Z := (S (j + K)).comap f) fun α i m hj hm => ?_) hz
    change Φ.op l • Φ.opMonomial α • (e ⊗ₜ[R'] m) ∈ S (j + K)
    rw [smul_smul, ← Φ.opMonomial_single, ← opMonomial_add]
    exact memS (i := i) (by rw [map_add, Finsupp.degree_single, Nat.mul_add]; omega) hm
  have hcoeff : ∀ α p, ∀ r ∈ G ^ p, ∀ i, ∀ m ∈ F (B * i),
      Φ.coeff r • L α m ∈ S (K * Finsupp.degree α + i + p) := by
    intro α
    induction hN : Finsupp.degree α generalizing α with
    | zero =>
      intro p r hr i m hm
      rw [(Finsupp.degree_eq_zero_iff α).1 hN]
      change Φ.coeff r • Φ.opMonomial 0 • (e ⊗ₜ[R'] m) ∈ _
      rw [opMonomial_zero, one_smul, smul_tmul', he, smul_tmul]
      have := memS (α := 0) (j := K * 0 + i + p) (by simp) (hGM p r hr i m hm)
      simpa [L, opMonomial_zero] using this
    | succ N ih =>
      intro p r hr i m hm
      obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 (show α ≠ 0 by rintro rfl; simp at hN)
      obtain ⟨β, rfl⟩ : ∃ β, α = Finsupp.single l 1 + β :=
        ⟨α - Finsupp.single l 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2
          (Nat.one_le_iff_ne_zero.2 hl))).symm⟩
      have hβ : Finsupp.degree β = N := by
        rw [map_add, Finsupp.degree_single] at hN
        omega
      have e₁ : Φ.coeff r • L (Finsupp.single l 1 + β) m =
          Φ.op l • (Φ.coeff r • L β m) - Φ.coeff (Φ.der l r) • L β m := by
        change Φ.coeff r • Φ.opMonomial (Finsupp.single l 1 + β) • (e ⊗ₜ[R'] m) =
          Φ.op l • Φ.coeff r • Φ.opMonomial β • (e ⊗ₜ[R'] m) -
            Φ.coeff (Φ.der l r) • Φ.opMonomial β • (e ⊗ₜ[R'] m)
        rw [smul_smul (Φ.op l), Φ.op_coeff, add_smul, add_sub_cancel_right, opMonomial_add,
          opMonomial_single, mul_smul, mul_smul]
      rw [e₁]
      refine sub_mem ?_ ?_
      · exact hS (by rw [Nat.mul_succ]; omega) (hop l _ _ (ih β hβ p r hr i m hm))
      · exact hS (by rw [Nat.mul_succ]; omega) (ih β hβ _ _ (hderG l p r hr) i m hm)
  refine ⟨fun j => S ((K + 1) * j), c * ((B + 1) * (K + 1)) ^ (n + d), ⟨fun p q hpq =>
    hS (Nat.mul_le_mul_left _ hpq), fun j => ?_, fun s j z hz => ?_, fun l j z hz => ?_,
    fun z => ?_⟩, fun i j z hz => ?_, fun i j z hz => ?_, fun j => ?_⟩
  · exact (finite_weightedLevel_and_finrank_le hF.finite hc _).1
  · let f : T ⊗[R'] M →ₗ[k] T ⊗[R'] M :=
      { toFun := (Φ.coeff (g s) • ·)
        map_add' := smul_add _
        map_smul' := fun b y => by
          rw [RingHom.id_apply, ← algebraMap_smul D b y, smul_smul, ← Algebra.commutes, mul_smul,
            algebraMap_smul] }
    refine (leS (Z := (S ((K + 1) * (j + 1))).comap f) fun α i m hj hm => ?_) hz
    have hs : g s ∈ G ^ 1 := by
      rw [pow_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩)
    exact hS (by rw [Nat.mul_succ]; omega) (hcoeff α 1 _ hs i m hm)
  · exact hS (by rw [Nat.mul_succ]; omega) (hop l _ z hz)
  · have key : ∀ t m, ∃ j, t ⊗ₜ[R'] m ∈ S j := by
      intro t
      have ht : t ∈ Submodule.span R' (Set.range fun α => Φ.opMonomial α • e) := hspan ▸ trivial
      induction ht using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨α, rfl⟩ := hy
        intro m
        obtain ⟨i, hi⟩ := hF.exhaustive m
        refine ⟨K * Finsupp.degree α + i, ?_⟩
        rw [← smul_tmul']
        exact memS le_rfl (hF.mono (Nat.le_mul_of_pos_left i (by omega)) hi)
      | zero => exact fun m => ⟨0, by simp⟩
      | add y y' _ _ hy hy' =>
        intro m
        obtain ⟨p, hp⟩ := hy m
        obtain ⟨q, hq⟩ := hy' m
        exact ⟨p + q, by rw [add_tmul]; exact add_mem (hS (by omega) hp) (hS (by omega) hq)⟩
      | smul r y _ hy => exact fun m => by rw [smul_tmul]; exact hy (r • m)
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _⟩
    | tmul t m =>
      obtain ⟨j, hj⟩ := key t m
      exact ⟨j, hS (Nat.le_mul_of_pos_left j (by omega)) hj⟩
    | add y y' hy hy' =>
      obtain ⟨p, hp⟩ := hy
      obtain ⟨q, hq⟩ := hy'
      exact ⟨p + q, add_mem (hS (Nat.mul_le_mul_left _ (by omega)) hp)
        (hS (Nat.mul_le_mul_left _ (by omega)) hq)⟩
  · let f : T ⊗[R'] M →ₗ[k] T ⊗[R'] M :=
      { toFun := X i
        map_add' := map_add _
        map_smul' := fun b y => by
          rw [RingHom.id_apply, ← algebraMap_smul D b y, map_smul, algebraMap_smul] }
    refine (leS (Z := (S ((K + 1) * (j + 1))).comap f) fun α p m hj hm => ?_) hz
    change X i (Φ.opMonomial α • (e ⊗ₜ[R'] m)) ∈ S ((K + 1) * (j + 1))
    rw [map_smul, hX]
    exact memS (i := p + 1) (by rw [Nat.mul_succ]; omega) (hstep _ (by
      have := Finset.single_le_sum (f := fun i => w (x i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega) p m hm)
  · let f : T ⊗[R'] M →ₗ[k] T ⊗[R'] M :=
      { toFun := transferDerivation Φ' hM i (θ i) (hθ i)
        map_add' := map_add _
        map_smul' := fun b y => by
          rw [RingHom.id_apply, ← algebraMap_smul D b y, map_smul, algebraMap_smul] }
    refine (leS (Z := (S ((K + 1) * (j + 1))).comap f) fun α p m hj hm => ?_) hz
    change transferDerivation Φ' hM i (θ i) (hθ i) (Φ.opMonomial α • (e ⊗ₜ[R'] m)) ∈
      S ((K + 1) * (j + 1))
    rw [map_smul, transferDerivation_tmul, hθe, sum_tmul, smul_sub, Finset.smul_sum]
    refine sub_mem ?_ (sum_mem fun l _ => ?_)
    · exact memS (i := p + 1) (by rw [Nat.mul_succ]; omega)
        (hF.mono (by rw [Nat.mul_succ]; omega) (hF.op_mem i _ m hm))
    · rw [smul_tmul, ← smul_tmul', smul_smul, ← Φ.opMonomial_single, ← opMonomial_add]
      exact memS (i := p + 1)
        (by simp only [map_add, Finsupp.degree_single, Nat.mul_add, mul_one]; omega)
        (hstep _ (by
          have := Finset.single_le_sum (f := fun l => w (a i l))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have := Finset.single_le_sum (f := fun i => ∑ l, w (a i l))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega) p m hm)
  · let J := (K + 1) * j
    refine (finite_weightedLevel_and_finrank_le hF.finite hc J).2.trans ?_
    have h₀ : J + 1 ≤ (K + 1) * (j + 1) := by
      simp only [J, Nat.mul_succ]
      omega
    have key : ∀ b x y : ℕ, x + 1 ≤ y → x + 1 ≤ (b + 1) * y ∧ b * x + 1 ≤ (b + 1) * y :=
      fun b x y h => ⟨h.trans (Nat.le_mul_of_pos_left y (Nat.succ_pos b)), by nlinarith⟩
    have h₁ : J + 1 ≤ (B + 1) * (K + 1) * (j + 1) :=
      (mul_assoc (B + 1) (K + 1) (j + 1)).symm ▸ (key B J _ h₀).1
    have h₂ : B * J + 1 ≤ (B + 1) * (K + 1) * (j + 1) :=
      (mul_assoc (B + 1) (K + 1) (j + 1)).symm ▸ (key B J _ h₀).2
    rw [mul_assoc, mul_assoc, ← mul_pow, pow_add, mul_comm ((_ : ℕ) ^ n)]
    gcongr

end DifferentialFrame
