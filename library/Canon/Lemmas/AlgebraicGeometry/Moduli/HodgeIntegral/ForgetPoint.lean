/-
The string and the dilaton equation of Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Integral
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.PointPushforward

/-!
# The string and the dilaton equation of Hodge integrals

## Main results

* `GromovWitten.hodgeIntegral_zero_cons`: the string equation.
* `GromovWitten.hodgeIntegral_one_cons`: the dilaton equation.
-/

open Finset FurtherTheory FurtherTheory.DeligneMumford Function MvPolynomial
  StableMappingClass.Moduli StableNodalCurve

noncomputable section

namespace GromovWitten

variable {n : ℕ}

/-- The values of a family with one of them changed. -/
theorem univ_val_map_update (k : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    univ.val.map (update k i x) = x ::ₘ (univ.val.map k).erase (k i) := by
  rw [← insert_erase (mem_univ i), insert_val_of_notMem (notMem_erase i univ), Multiset.map_cons,
    Multiset.map_cons, Multiset.erase_cons_head, update_self]
  exact congrArg _ (Multiset.map_congr rfl fun a ha =>
    update_of_ne (ne_of_mem_erase (mem_def.2 ha)) _ _)

/-- The values of a family with one more. -/
theorem univ_val_map_snoc (k : Fin n → ℕ) (x : ℕ) :
    univ.val.map (Fin.snoc k x : Fin (n + 1) → ℕ) = x ::ₘ univ.val.map k := by
  rw [Fin.univ_castSuccEmb, cons_val, Multiset.map_cons, Fin.snoc_last, map_val, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => Fin.snoc_castSucc _ _ _)

/-- Every multiset is that of the values of a family. -/
theorem exists_univ_val_map_eq (d : Multiset ℕ) :
    ∃ k : Fin d.card → ℕ, univ.val.map k = d := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = d := Quot.exists_rep d
  exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩

variable (g : ℕ) (s d : Multiset ℕ)

/-- The rational number of a product of classes is the integral of a product in the even ring. -/
theorem monomialIntegral_eq (k : Fin n → ℕ) :
    (monomialIntegral g s (univ.val.map k) : ℂ) = DeligneMumford.integral g n
      ((s.map (hodgeClass g n)).prod.1 * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = s := Quot.exists_rep s
  refine (monomialIntegral_eq_integral (isHodgeClasses_hodgeClass g n) l k).trans ?_
  refine congrArg _ (congrArg (· * _) ?_)
  rw [Multiset.map_coe, Multiset.prod_coe, SubmonoidClass.coe_list_prod,
    List.map_map]
  rfl

/-- Products of the classes of the Hodge bundle are pulled back when a point is forgotten. -/
theorem evenPullback_prod_hodgeClass (h : 2 < 2 * g + n) :
    evenPullback (DeligneMumford.forget h) (s.map (hodgeClass g n)).prod =
      (s.map (hodgeClass g (n + 1))).prod := by
  have key {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      {z : ℕ → evenRing Y} {w : ℕ → evenRing X} (hw : ∀ j, evenPullback f (z j) = w j) :
      evenPullback f (s.map z).prod = (s.map w).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun j _ => hw j)
  exact key _ (isHodgeFamily_hodgeClass.forget g n h)

/-- The string equation at the values of a family. -/
theorem monomialIntegral_zero_cons_map (hs : 2 < 2 * g + n) (k : Fin n → ℕ) :
    monomialIntegral g s (0 ::ₘ univ.val.map k) = ∑ i, if k i = 0 then 0 else
      monomialIntegral g s ((k i - 1) ::ₘ (univ.val.map k).erase (k i)) := by
  have h := integral_mul_psi_snoc_zero hs (evenPullback_prod_hodgeClass g s hs) k
  simp only [← monomialIntegral_eq, univ_val_map_snoc, univ_val_map_update] at h
  refine Rat.cast_injective (α := ℂ) (h.trans ?_)
  rw [Rat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [apply_ite (Rat.cast (K := ℂ)), Rat.cast_zero]

/-- **The string equation** for a product of classes. -/
theorem monomialIntegral_zero_cons (hs : 2 < 2 * g + d.card) :
    monomialIntegral g s (0 ::ₘ d) =
      (d.map fun k => if k = 0 then 0 else monomialIntegral g s ((k - 1) ::ₘ d.erase k)).sum := by
  obtain ⟨k, hk⟩ := exists_univ_val_map_eq d
  have h := monomialIntegral_zero_cons_map g s hs k
  rw [hk] at h
  refine h.trans ((congrArg Multiset.sum (Multiset.map_map (fun j => if j = 0 then 0 else
    monomialIntegral g s ((j - 1) ::ₘ d.erase j)) k univ.val)).symm.trans ?_)
  rw [hk]

/-- **The dimension**: products of another degree than that of `M̄_{g,n}` have the integral zero. -/
theorem monomialIntegral_eq_zero (h : s.sum + d.sum + 3 ≠ 3 * g + d.card) :
    monomialIntegral g s d = 0 := by
  obtain ⟨k, hk⟩ := exists_univ_val_map_eq d
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = s := Quot.exists_rep s
  have := monomialIntegral_eq_integral (isHodgeClasses_hodgeClass g d.card) l k
  rw [hk, integral_prod_mul_psi_eq_zero (isHodgeClasses_hodgeClass g d.card) l k (by
    rwa [show ∑ i, k i = d.sum from congrArg Multiset.sum hk])] at this
  exact Rat.cast_eq_zero.1 this

/-- **Unstable integrals are zero**: there are no curves. -/
theorem monomialIntegral_of_le_two (h : 2 * g + d.card ≤ 2) : monomialIntegral g s d = 0 := by
  obtain ⟨k, hk⟩ := exists_univ_val_map_eq d
  have hk' := monomialIntegral_eq g s k
  have := isEmpty_moduli_of_le_two h
  have := subsingleton_cohomology_of_isEmpty (X := Moduli g d.card)
  rw [hk, Subsingleton.elim (_ * _) (0 : ComplexCohomology (Moduli g d.card)), map_zero] at hk'
  exact Rat.cast_eq_zero.1 hk'

/-- The dilaton equation at the values of a family. -/
theorem monomialIntegral_one_cons_map (hs : 2 < 2 * g + n) (k : Fin n → ℕ) :
    monomialIntegral g s (1 ::ₘ univ.val.map k) =
      (2 * g - 2 + n) * monomialIntegral g s (univ.val.map k) := by
  have h := integral_mul_psi_snoc_one hs (evenPullback_prod_hodgeClass g s hs) k
  rw [← monomialIntegral_eq, ← monomialIntegral_eq, univ_val_map_snoc] at h
  exact Rat.cast_injective (α := ℂ) (h.trans (by push_cast; rfl))

/-- **The dilaton equation** for a product of classes. -/
theorem monomialIntegral_one_cons (he : ¬(g = 1 ∧ d = 0)) :
    monomialIntegral g s (1 ::ₘ d) = (2 * g - 2 + d.card) * monomialIntegral g s d := by
  by_cases hs : 2 < 2 * g + d.card
  · obtain ⟨k, hk⟩ := exists_univ_val_map_eq d
    have h := monomialIntegral_one_cons_map g s hs k
    rwa [hk] at h
  · rw [monomialIntegral_of_le_two g s d (not_lt.1 hs), mul_zero]
    refine monomialIntegral_eq_zero g s _ ?_
    rw [Multiset.sum_cons, Multiset.card_cons]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · omega
    · exact absurd ⟨by omega, Multiset.card_eq_zero.1 (by omega)⟩ he

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The string equation of Hodge integrals** over a stable space. -/
theorem hodgeIntegral_zero_cons (hs : 2 < 2 * g + d.card) (P : MvPolynomial ℕ R) :
    hodgeIntegral g (0 ::ₘ d) P =
      (d.map fun k => if k = 0 then 0 else hodgeIntegral g ((k - 1) ::ₘ d.erase k) P).sum := by
  induction P using MvPolynomial.induction_on' with
  | monomial s x =>
    simp only [hodgeIntegral_monomial]
    rw [monomialIntegral_zero_cons g _ d hs, map_multiset_sum, Multiset.map_map,
      ← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun k _ => by
      rw [Function.comp_apply, apply_ite (algebraMap ℚ R), map_zero, mul_ite, mul_zero])
  | add P Q hP hQ =>
    simp only [hodgeIntegral_add]
    rw [hP, hQ, ← Multiset.sum_map_add]
    exact congrArg _ (Multiset.map_congr rfl fun k _ => by split_ifs <;> simp)

/-- **The dilaton equation of Hodge integrals** off the exceptional case. -/
theorem hodgeIntegral_one_cons (he : ¬(g = 1 ∧ d = 0)) (P : MvPolynomial ℕ R) :
    hodgeIntegral g (1 ::ₘ d) P = (2 * g - 2 + (Multiset.card d : R)) * hodgeIntegral g d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s x =>
    rw [hodgeIntegral_monomial, hodgeIntegral_monomial, monomialIntegral_one_cons g _ d he, map_mul,
      mul_left_comm]
    simp [map_ofNat (algebraMap ℚ R) 2]
  | add P Q hP hQ => rw [hodgeIntegral_add, hodgeIntegral_add, hP, hQ, mul_add]

end GromovWitten
