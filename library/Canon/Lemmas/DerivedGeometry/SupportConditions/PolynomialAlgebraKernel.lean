import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedModuleKernel
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The kernel of the polynomial algebra is the identity

The Koszul kernel of `B[x₁, …, xₙ]` is the exterior algebra with polynomial coefficients,
differential `∑ xᵢ cᵢ`. Dividing by one variable after another contracts it onto the constant
class killed by all contractions, over any ring. So twisting by it gives back the module.
-/

open scoped TensorProduct
open MvPolynomial

namespace DerivedGeometry.SupportConditions

variable {B : Type*} [CommRing B] {n : ℕ}

/-- The polynomials. -/
abbrev Poly (B : Type*) [CommRing B] (n : ℕ) := MvPolynomial (Fin n) B

/-- Families of polynomials indexed by finite sets of generators. -/
abbrev PolyFamily (B : Type*) [CommRing B] (n : ℕ) := Finset (Fin n) → MvPolynomial (Fin n) B

/-- Division by a variable, forgetting what is free of it. -/
noncomputable def divVariable (k : Fin n) : Poly B n →ₗ[B] Poly B n where
  toFun a := a.divMonomial (Finsupp.single k 1)
  map_add' a b := add_divMonomial a b _
  map_smul' r a := by
    ext m
    simp [coeff_divMonomial]

/-- Division commutes with the other variables. -/
theorem divVariable_X_mul {i k : Fin n} (h : i ≠ k) (a : MvPolynomial (Fin n) B) :
    divVariable k (X i * a) = X i * divVariable k a := by
  ext m
  have hm : (i ∈ (Finsupp.single k 1 + m).support) ↔ i ∈ m.support := by simp [h]
  simp only [divVariable, LinearMap.coe_mk, AddHom.coe_mk, coeff_divMonomial, coeff_X_mul', hm]
  split_ifs with h' <;> [congr 1; rfl]
  ext j
  by_cases hj : j = i
  · subst hj
    simp [h]
  · simp [Ne.symm hj]

/-- The part of a family free of a variable and of its generator. -/
noncomputable def freePart (k : Fin n) : PolyFamily B n →ₗ[B] PolyFamily B n where
  toFun η s := if k ∈ s then 0 else (η s).modMonomial (Finsupp.single k 1)
  map_add' η η' := by
    ext s m
    simp only [Pi.add_apply]
    split_ifs <;> by_cases hm : Finsupp.single k 1 ≤ m <;>
      simp [coeff_modMonomial_of_le, coeff_modMonomial_of_not_le, hm]
  map_smul' r η := by
    ext s m
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> by_cases hm : Finsupp.single k 1 ≤ m <;>
      simp [coeff_modMonomial_of_le, coeff_modMonomial_of_not_le, hm]

/-- The Koszul differential of the variables. -/
noncomputable def variableDifferential : PolyFamily B n →ₗ[B] PolyFamily B n :=
  ((koszulFamily (MvPolynomial (Fin n) B) n (MvPolynomial (Fin n) B)).d X n).restrictScalars B

/-- The differential is the sum of the contractions times the variables. -/
theorem variableDifferential_apply (v : (PolyFamily B n)) :
    variableDifferential v =
      ∑ i, (X i : Poly B n) • familyContract (Poly B n) (Poly B n) i v := by
  rw [variableDifferential, LinearMap.restrictScalars_apply, KoszulOperators.d_apply]
  simp only [Fin.is_lt, Finset.filter_true]
  rfl

/-- Division of a family by a variable. -/
noncomputable def divFamily (k : Fin n) : PolyFamily B n →ₗ[B] PolyFamily B n :=
  LinearMap.pi fun s => divVariable k ∘ₗ LinearMap.proj s

/-- Division commutes with the contractions. -/
theorem divFamily_contract (i k : Fin n) (v : (PolyFamily B n)) :
    familyContract (Poly B n) (Poly B n) i (divFamily k v) =
      divFamily k (familyContract (Poly B n) (Poly B n) i v) := by
  funext s
  simp only [familyContract_apply, divFamily, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  split_ifs
  · rw [map_zero]
  · rw [koszulSign]
    rcases neg_one_pow_eq_or (MvPolynomial (Fin n) B) (s.filter (· < i)).card with h | h <;>
      simp [h]

/-- The homotopy of one variable. -/
noncomputable def variableHomotopy (k : Fin n) : PolyFamily B n →ₗ[B] PolyFamily B n :=
  divFamily k ∘ₗ (familyWedge (Poly B n) (Poly B n) k).restrictScalars B

/-- The homotopy of one variable joins the identity to the part free of it. -/
theorem variableHomotopy_spec (k : Fin n) (η : PolyFamily B n) :
    variableDifferential (variableHomotopy k η) + variableHomotopy k (variableDifferential η) =
      η - freePart k η := by
  have hX : ∀ i, i ≠ k → ∀ v : PolyFamily B n, divFamily k ((X i : Poly B n) • v) =
      (X i : Poly B n) • divFamily k v := fun i hi v => by
    funext s
    simp [divFamily, divVariable_X_mul hi]
  have hk : ∀ v : PolyFamily B n, divFamily k ((X k : Poly B n) • v) = v := fun v => by
    funext s
    simp [divFamily, divVariable, X_mul_divMonomial]
  have hcw := fun i =>
    (koszulFamily (MvPolynomial (Fin n) B) n (MvPolynomial (Fin n) B)).c_w i k η
  simp only [variableHomotopy, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    variableDifferential_apply, map_sum, map_smul, divFamily_contract,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single k (fun i _ hik => ?_) (by simp), hk]
  · funext s
    have h := congrFun (hcw k) s
    simp only [koszulFamily, if_true, one_smul, Pi.add_apply] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, divFamily,
      LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, freePart, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases hs : k ∈ s
    · have hc : ∀ v : PolyFamily B n, familyContract (Poly B n) _ k v s = 0 :=
        fun v => if_pos hs
      rw [hc, zero_add] at h
      rw [hc, map_zero, mul_zero, zero_add, h, if_pos hs, sub_zero]
    · have hw : ∀ v : PolyFamily B n, familyWedge (Poly B n) _ k v s = 0 :=
        fun v => if_neg hs
      rw [hw, add_zero] at h
      rw [hw, add_zero, h, if_neg hs]
      exact eq_sub_of_add_eq (divMonomial_add_modMonomial_single _ _)
  · have h := hcw i
    rw [if_neg hik] at h
    rw [hX i hik, ← smul_add, ← map_add]
    exact (congrArg (fun v => (X i : Poly B n) • divFamily k v) h).trans (by simp)

/-- The part of a family free of the first `m` variables and of their generators. -/
noncomputable def freePartBelow : ℕ → ((PolyFamily B n) →ₗ[B] PolyFamily B n)
  | 0 => LinearMap.id
  | m + 1 => if hm : m < n then freePart ⟨m, hm⟩ ∘ₗ freePartBelow m else freePartBelow m

/-- The coefficients of the free part. -/
theorem coeff_freePartBelow (m : ℕ) (hm : m ≤ n) (η : PolyFamily B n) (s : Finset (Fin n))
    (μ : Fin n →₀ ℕ) :
    coeff μ (freePartBelow m η s) =
      if ∀ j : Fin n, j.val < m → j ∉ s ∧ μ j = 0 then coeff μ (η s) else 0 := by
  induction m with
  | zero => simp [freePartBelow]
  | succ m ih =>
    simp only [freePartBelow, dif_pos (Nat.lt_of_succ_le hm), LinearMap.comp_apply]
    set k : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
    have key : (∀ j : Fin n, j.val < m + 1 → j ∉ s ∧ μ j = 0) ↔
        (k ∉ s ∧ μ k = 0) ∧ ∀ j : Fin n, j.val < m → j ∉ s ∧ μ j = 0 :=
      ⟨fun h => ⟨h k (Nat.lt_succ_self m), fun j hj => h j (by omega)⟩, fun h j hj => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
        · exact h.2 j hj
        · obtain rfl : j = k := Fin.ext hj
          exact h.1⟩
    show coeff μ (if k ∈ s then 0 else
      (freePartBelow m η s).modMonomial (Finsupp.single k 1)) = _
    by_cases hs : k ∈ s
    · rw [if_pos hs, coeff_zero, if_neg fun h => (key.1 h).1.1 hs]
    · rw [if_neg hs]
      by_cases hk : μ k = 0
      · rw [coeff_modMonomial_of_not_le _ (fun h => by have := h k; simp [hk] at this),
          ih (by omega)]
        simp only [key, hs, hk, not_false_eq_true, true_and]
      · rw [coeff_modMonomial_of_le _ (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hk)),
          if_neg fun h => hk (key.1 h).1.2]

/-- A homotopy from the identity to the free part. -/
theorem exists_homotopy_freePartBelow (m : ℕ) : ∃ H : PolyFamily B n →ₗ[B] PolyFamily B n,
    ∀ η,
    variableDifferential (H η) + H (variableDifferential η) = η - freePartBelow m η := by
  induction m with
  | zero => exact ⟨0, fun η => by simp [freePartBelow]⟩
  | succ m ih =>
    by_cases hm : m < n
    · obtain ⟨H, hH⟩ := ih
      refine ⟨variableHomotopy ⟨m, hm⟩ + freePart ⟨m, hm⟩ ∘ₗ H, fun η => ?_⟩
      have h₁ := variableHomotopy_spec (B := B) ⟨m, hm⟩
      -- the free part of one variable commutes with the differential
      have hcomm : ∀ v : PolyFamily B n, variableDifferential (freePart ⟨m, hm⟩ v) =
          freePart ⟨m, hm⟩ (variableDifferential v) := fun v => by
        have dd : ∀ u : (PolyFamily B n), variableDifferential (variableDifferential u) = 0 :=
          fun u => KoszulOperators.d_d _ X n u
        have a := congrArg variableDifferential (h₁ v)
        have b := h₁ (variableDifferential v)
        rw [map_add, dd, zero_add, map_sub] at a
        rw [dd, map_zero, add_zero] at b
        rw [b] at a
        exact (sub_right_inj.1 a).symm
      have h₂ := congrArg (freePart (B := B) ⟨m, hm⟩) (hH η)
      rw [map_add, map_sub] at h₂
      simp only [freePartBelow, dif_pos hm, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        hcomm]
      rw [add_add_add_comm, h₁, h₂, sub_add_sub_cancel]
    · simpa [freePartBelow, hm] using ih

/-- The parity of families. -/
noncomputable def familyParity : PolyFamily B n →ₗ[Poly B n] PolyFamily B n where
  toFun η s := (-1) ^ s.card * η s
  map_add' η η' := by ext1 s; simp [mul_add]
  map_smul' r η := by ext1 s; simp [mul_left_comm]

/-- The kernel of the polynomial algebra. -/
noncomputable def polynomialAlgebraKernel : KoszulModule (0 : Fin n → B) (PolyFamily B n) :=
  KoszulModule.ofOperators (koszulFamily (MvPolynomial (Fin n) B) n (MvPolynomial (Fin n) B)) X
    familyParity
    (fun η => by
      funext s
      simp [familyParity, ← mul_assoc, ← mul_pow])
    (fun i η => by
      funext s
      show (-1) ^ s.card * familyContract (Poly B n) (Poly B n) i η s +
        familyContract (Poly B n) (Poly B n) i (familyParity η) s = 0
      simp only [familyContract_apply]
      split_ifs with hi
      · simp
      · simp [familyParity, Finset.card_insert_of_notMem hi, pow_succ, mul_left_comm])

/-- A constant in the degree of no generator. -/
noncomputable def constantClass : B →ₗ[B] PolyFamily B n :=
  LinearMap.single B (fun _ => (Poly B n)) ∅ ∘ₗ monomial 0

/-- The constant term in the degree of no generator. -/
noncomputable def constantTerm : PolyFamily B n →ₗ[B] B :=
  MvPolynomial.lcoeff B 0 ∘ₗ LinearMap.proj ∅

/-- The contractions kill the constant class. -/
theorem familyContract_constantClass (l : Fin n) (r : B) :
    familyContract (Poly B n) (Poly B n) l (constantClass r) = 0 := by
  funext s
  rw [familyContract_apply]
  split_ifs
  · rfl
  · simp [constantClass]

/-- The kernel of the polynomial algebra contracts onto its constant class: with
`KoszulModule.twist_contraction`, twisting by it gives back the module. -/
theorem polynomialAlgebraKernel_contraction :
    let L := polynomialAlgebraKernel (B := B) (n := n)
    (∀ r, L.d (constantClass r) = 0) ∧ (∀ l r, L.e l (constantClass r) = 0) ∧
      (∀ q, constantTerm (L.d q) = 0) ∧
      ∃ h : PolyFamily B n →ₗ[B] PolyFamily B n, ∀ q,
        L.d (h q) + h (L.d q) = q - constantClass (constantTerm q) := by
  intro L
  refine ⟨fun r => KoszulOperators.d_eq_zero _ _ fun l _ => familyContract_constantClass l r,
    familyContract_constantClass, fun q => ?_, ?_⟩
  · show coeff 0 (variableDifferential q ∅) = 0
    simp [variableDifferential_apply, Finset.sum_apply, coeff_sum, coeff_X_mul']
  · obtain ⟨h, hh⟩ := exists_homotopy_freePartBelow (B := B) (n := n) n
    refine ⟨h, fun q => (hh q).trans (congrArg (q - ·) (funext fun s => MvPolynomial.ext _ _
      fun μ => ?_))⟩
    show _ = coeff μ (Pi.single (M := fun _ => MvPolynomial (Fin n) B) (∅ : Finset (Fin n))
      (monomial 0 (coeff 0 (q ∅))) s)
    rw [coeff_freePartBelow n le_rfl]
    by_cases hs : s = ∅
    · subst hs
      by_cases hμ : μ = 0
      · subst hμ
        simp
      · rw [if_neg fun h => hμ (Finsupp.ext fun j => (h j j.isLt).2), Pi.single_eq_same,
          coeff_monomial, if_neg (Ne.symm hμ)]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hs
      rw [if_neg fun h => (h j j.isLt).1 hj, Pi.single_eq_of_ne hs, coeff_zero]

end DerivedGeometry.SupportConditions
