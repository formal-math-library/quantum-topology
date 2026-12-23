/-
Functions on the simple braids that are multiplicative extend to the braid group.
-/
import Canon.Lemmas.Braid.DualGarsideValues
import Mathlib.Data.Set.Finite.List

/-!
# Extending multiplicative functions on the dual simple elements

A contiguous factor of a positive factorisation of `δ` is simple. So the products `σ j * a` of an
Artin generator with a band on lower strands are simple, and a function on the braid group with
values in a group that is multiplicative on pairs of simple elements with simple product agrees on
the simple elements with a homomorphism. Also, there are finitely many simple elements.

## Main results

* `Braid.DualGarside.mem_simples_of_mul_mul_eq`: factors of `δ` are simple.
* `Braid.DualGarside.exists_hom_eqOn_simples`: the extension to a homomorphism.
* `Braid.DualGarside.finite_simples`: the simple elements form a finite set.
-/

namespace Braid.DualGarside

open BraidGroup ArtinFamily

variable {n : ℕ}

/-- A contiguous factor of a positive factorisation of `δ` is a simple element. -/
theorem mem_simples_of_mul_mul_eq {P X Q : BraidGroup n} (hP : P ∈ bandSubmonoid n)
    (hX : X ∈ bandSubmonoid n) (hQ : Q ∈ bandSubmonoid n) (h : P * X * Q = dualGarside n) :
    X ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  refine ⟨hX, ?_⟩
  rw [show X⁻¹ * dualGarside n = Q * ((dualGarside n)⁻¹ * P * dualGarside n) by rw [← h]; group]
  exact mul_mem hQ (dualGarside_inv_conj_mem hP)

/-- The product of `σ j` and a band on the strands up to `j` is simple. -/
theorem σNat_mul_mem_simples {j : ℕ} (hj : j < n - 1) {x : BraidGroup n}
    (hx : x ∈ bands (σNat n) j) :
    σNat n j * x ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  have hsub : bands (σNat n) j ⊆ bands (σNat n) (n - 1) := fun y ⟨r, k, hk, hrk, e⟩ =>
    ⟨r, k, hk, hrk.trans hj.le, e⟩
  have hmem : ∀ i, σNat n i ∈ bandSubmonoid n := fun i => by
    by_cases hi : i < n - 1
    · rw [σNat_of_lt hi]
      exact σ_mem_bandSubmonoid _
    · rw [σNat_of_le (not_lt.1 hi)]
      exact one_mem _
  obtain ⟨R, hR, e⟩ := ((σNat_rel n).mono hj.le).exists_descProd_eq_band_mul hx
  refine mem_simples_of_mul_mul_eq (P := descProd (shift (j + 1) (σNat n)) (n - 1 - (j + 1)))
    (Q := R) ?_ (mul_mem (hmem j) ?_) ?_ ?_
  · rw [descProd_shift_eq_prod]
    exact list_prod_mem fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact hmem i
  · rw [bandSubmonoid_eq_closure_bands]
    exact Submonoid.subset_closure (hsub hx)
  · rw [bandSubmonoid_eq_closure_bands]
    exact Submonoid.closure_mono hsub hR
  · conv_rhs => rw [dualGarside_eq_descProd, show n - 1 = j + 1 + (n - 1 - (j + 1)) by omega,
      descProd_add, descProd_succ, e]
    simp only [mul_assoc]

variable {G : Type*} [Group G]

/-- A function that is multiplicative on pairs of simple elements with simple product agrees on
the simple elements with a homomorphism. -/
theorem exists_hom_eqOn_simples (p : BraidGroup n → G)
    (hp : ∀ s ∈ Garside.simples (bandGenerators n) (dualGarside n),
      ∀ t ∈ Garside.simples (bandGenerators n) (dualGarside n),
        s * t ∈ Garside.simples (bandGenerators n) (dualGarside n) → p s * p t = p (s * t)) :
    ∃ f : BraidGroup n →* G,
      Set.EqOn f p (Garside.simples (bandGenerators n) (dualGarside n)) := by
  set S := Garside.simples (bandGenerators n) (dualGarside n)
  have hb : ∀ {t s : Fin n}, s < t → band t s ∈ S := fun h => dual_band_mem_simples h
  have hσ : ∀ i : Fin (n - 1), σ i ∈ S := dual_σ_mem_simples
  have hband : ∀ {t s : Fin n} {j : ℕ}, s < t → t.val ≤ j → band t s ∈ bands (σNat n) j := by
    intro t s j hst htj
    have h : s.val < t.val := hst
    exact ⟨s.val, t.val - s.val, by omega, by omega, band_eq_artinBand hst⟩
  have hmul : ∀ (j : Fin (n - 1)) {t s : Fin n}, s < t → t.val ≤ j.val →
      σ j * band t s ∈ S := fun j t s hst htj => by
    rw [← σNat_val j]
    exact σNat_mul_mem_simples j.isLt (hband hst htj)
  have hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      p (σ i) * p (σ j) = p (σ j) * p (σ i) := fun i j h => by
    have hs : σ j * σ i ∈ S := by
      rw [← band_succ i]
      exact hmul j (Fin.mk_lt_mk.2 (by omega)) (by simpa using (by omega : i.val + 1 ≤ j.val))
    rw [hp _ (hσ j) _ (hσ i) hs, hp _ (hσ i) _ (hσ j) (by rwa [σ_comm h]), σ_comm h]
  have hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      p (σ i) * p (σ j) * p (σ i) = p (σ j) * p (σ i) * p (σ j) := fun i j h => by
    set t : Fin n := ⟨i.val + 2, by omega⟩
    set s : Fin n := ⟨i.val + 1, by omega⟩
    set r : Fin n := ⟨i.val, by omega⟩
    have hrs : r < s := Fin.mk_lt_mk.2 (by omega)
    have hst : s < t := Fin.mk_lt_mk.2 (by omega)
    have hi : band s r = σ i := band_succ i
    have hj : band t s = σ j := by
      rw [← band_succ j]
      congr 1 <;> exact Fin.ext (by simp [s, t]; omega)
    have hs : σ j * σ i ∈ S := by
      rw [← hi]
      exact hmul j hrs (by simp [s]; omega)
    have e1 : σ j * σ i = band t r * σ j := by rw [← hi, ← hj, band_mul_band hrs hst]
    have e2 : band t r * σ j = σ i * band t r := by rw [← hi, ← hj, band_mul_band' hrs hst]
    have hc := hb (hrs.trans hst)
    have q1 := hp _ hc _ (hσ j) (e1 ▸ hs)
    have q2 := hp _ (hσ i) _ hc (e2 ▸ e1 ▸ hs)
    have q3 : p (σ j) * p (σ i) = p (σ i) * p (band t r) := by
      rw [hp _ (hσ j) _ (hσ i) hs, q2, e1, e2]
    calc p (σ i) * p (σ j) * p (σ i) = p (σ i) * (p (σ j) * p (σ i)) := mul_assoc _ _ _
      _ = p (σ i) * (p (band t r) * p (σ j)) := by rw [hp _ (hσ j) _ (hσ i) hs, q1, ← e1]
      _ = p (σ i) * p (band t r) * p (σ j) := (mul_assoc _ _ _).symm
      _ = p (σ j) * p (σ i) * p (σ j) := by rw [q3]
  refine ⟨BraidGroup.lift (fun i => p (σ i)) hfar hbraid, ?_⟩
  set f := BraidGroup.lift (fun i => p (σ i)) hfar hbraid
  have hf1 : p 1 = 1 := by
    have := hp 1 (dual_one_mem_simples n) 1 (dual_one_mem_simples n)
      (by rw [mul_one]; exact dual_one_mem_simples n)
    rwa [mul_one, mul_eq_left] at this
  have hfband : ∀ {t s : Fin n}, s < t → f (band t s) = p (band t s) := by
    suffices h : ∀ (d : ℕ) (t s : Fin n), t.val = s.val + d + 1 → f (band t s) = p (band t s) from
      fun {t s} hst => h (t.val - s.val - 1) t s (by have : s.val < t.val := hst; omega)
    intro d
    induction d with
    | zero =>
      intro t s h
      have e : band t s = σ ⟨s.val, by omega⟩ := by
        rw [← band_succ ⟨s.val, by omega⟩]
        congr 1
        exact Fin.ext (by simpa using h)
      rw [e]
      exact BraidGroup.lift_σ _ _ _ _
    | succ d ih =>
      intro t s h
      set u : Fin n := ⟨s.val + d + 1, by omega⟩
      have hsu : s < u := Fin.mk_lt_mk.2 (by omega)
      set j : Fin (n - 1) := ⟨u.val, by simp [u]; omega⟩
      have hu : u.val + 1 < n := by simp [u]; omega
      have ht : t = ⟨u.val + 1, hu⟩ := Fin.ext (by simp [u]; omega)
      have e : band t s * σ j = σ j * band u s := by
        rw [ht, band_succ_left hsu hu, inv_mul_cancel_right]
      have hs : σ j * band u s ∈ S := hmul j hsu le_rfl
      have q := hp _ (hb (show s < t by rw [ht]; exact Fin.mk_lt_mk.2 (by simp [u]; omega))) _
        (hσ j) (e ▸ hs)
      rw [← mul_left_inj (p (σ j)), q, e, ← hp _ (hσ j) _ (hb hsu) hs,
        ← show f (σ j) = p (σ j) from BraidGroup.lift_σ _ _ _ _, ← ih u s rfl, ← map_mul,
        ← map_mul, e]
  intro x hx
  obtain ⟨Q, hQ, rfl⟩ := exists_list_of_mem_bandSubmonoid hx.1
  induction Q with
  | nil => simp [hf1]
  | cons y Q ih =>
    simp only [List.map_cons, List.prod_cons] at hx ⊢
    have hy : y.2 < y.1 := hQ y (by simp)
    have hQ' : ∀ z ∈ Q, z.2 < z.1 := fun z hz => hQ z (by simp [hz])
    have hmem : (Q.map fun z => band z.1 z.2).prod ∈ bandSubmonoid n :=
      list_prod_mem fun z hz => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
        exact band_mem_bandSubmonoid _ _
    have hrest : (Q.map fun z => band z.1 z.2).prod ∈ S :=
      mem_simples_of_mul_mul_eq (band_mem_bandSubmonoid y.1 y.2) hmem hx.2
        (mul_inv_cancel_left _ _)
    rw [map_mul, hfband hy, ih hQ' hrest, hp _ (hb hy) _ hrest hx]

/-- There are finitely many simple elements. -/
theorem finite_simples (n : ℕ) :
    (Garside.simples (bandGenerators n) (dualGarside n)).Finite := by
  refine ((List.finite_length_le (Fin n × Fin n) (n - 1)).image
    fun Q => (Q.map fun x => band x.1 x.2).prod).subset fun x hx => ?_
  obtain ⟨Q, hQ, rfl⟩ := exists_list_of_mem_bandSubmonoid hx.1
  refine ⟨Q, ?_, rfl⟩
  have h := toAdd_exponentSum_nonneg hx.2
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
    toAdd_exponentSum_bandWord Q hQ, toAdd_exponentSum_dualGarside] at h
  show Q.length ≤ n - 1
  omega

end Braid.DualGarside
