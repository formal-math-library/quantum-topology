import Canon.Lemmas.Cluster.Mutation

/-!
# Mutation of quantum seeds without the rule for the compatibility matrix

A mutation of a quantum seed at an exchangeable index mutates the exchange matrix, keeps the
monomials of the vectors that vanish there, and replaces one variable by the quantum exchange
relation.  These three conditions determine the new compatibility matrix when the parameter is not
a root of unity: it is the one of Berenstein and Zelevinsky.  When the parameter is a root of unity
they never do, since a suitable multiple of this matrix serves as well.

## Main results

* `Checks.QuantumExchange.isMutation_iff`: the three conditions are enough when the parameter is not
  a root of unity.
* `Checks.QuantumExchange.existsUnique_iff`: they determine the new seed only in this case.
-/

namespace Checks.QuantumExchange

open Cluster QuantumSeed Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The seed `S'` comes from the seed `S` by the exchange relation at `i`: its exchange matrix is
the mutated one, the monomials of vectors vanishing at `i` are unchanged, and the new variable at
`i` is given by the quantum exchange relation.  Nothing is required of the compatibility matrix. -/
def IsExchange (i : ex) (S S' : QuantumSeed v F ex) : Prop :=
  S'.B = matrixMutation (fun j : ex => (j : ι)) S.B i ∧
  (∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α) ∧ S'.M (Pi.single (i : ι) 1) = S.exch i

/-- A non-zero element of the skew field of a seed has equal multiples by two powers of the
parameter only if these powers are equal. -/
theorem zpow_eq_of_smul_eq (S : QuantumSeed v F ex) {a b : ℤ} {x : F} (hx : x ≠ 0)
    (h : v ^ a • x = v ^ b • x) : v ^ a = v ^ b := by
  rw [← sub_eq_zero, Units.smul_def, Units.smul_def, ← sub_smul, S.smul_eq_zero_iff _ hx,
    sub_eq_zero] at h
  exact Units.ext h

/-- When the parameter is not a root of unity, the three conditions give the compatibility matrix
of Berenstein and Zelevinsky. -/
theorem IsExchange.compatibility_eq {S S' : QuantumSeed v F ex} {i : ex} (h : IsExchange i S S')
    (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) : S'.Λ = (mutationE S.B i)ᵀ * S.Λ * mutationE S.B i := by
  have hinj : ∀ a b : ℤ, v ^ a = v ^ b → a = b := fun a b hab =>
    sub_eq_zero.1 (hv _ (by rw [zpow_sub, hab, mul_inv_cancel]))
  obtain ⟨-, hM, hi⟩ := h
  have hzero : ∀ α β : ι → ℤ, α i = 0 → β i = 0 → S'.form α β = S.form α β := by
    intro α β hα hβ
    refine hinj _ _ (zpow_eq_of_smul_eq S (S.M_ne_zero (α + β)) ?_)
    rw [← S.M_mul_M, ← hM α hα, ← hM β hβ, S'.M_mul_M, hM (α + β) (by simp [hα, hβ])]
  have hone : ∀ α : ι → ℤ, α i = 0 → S'.form (Pi.single (i : ι) 1) α = S.form (S.ePlus i) α := by
    intro α hα
    have h2 : 2 * S'.form (Pi.single (i : ι) 1) α = 2 * S.form (S.ePlus i) α := by
      refine hinj _ _ (zpow_eq_of_smul_eq S (mul_ne_zero (S.M_ne_zero α) (S.exch_ne_zero i)) ?_)
      rw [← S.exch_mul_M i hα, ← hi, ← hM α hα, ← S'.M_comm]
    omega
  refine matrix_eq_of_dotProduct_eq fun α β => ?_
  rw [S.dotProduct_mutationE]
  have hsplit : ∀ α : ι → ℤ, α = Function.update α (i : ι) 0 + α i • (Pi.single (i : ι) 1) := by
    intro α
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have h0 : ∀ α : ι → ℤ, Function.update α (i : ι) 0 i = 0 := fun α => Function.update_self _ _ _
  change S'.form α β = _
  conv_lhs => rw [hsplit α, hsplit β]
  simp only [mutE, S'.form_add_left, S'.form_add_right, S'.form_smul_left, S'.form_smul_right,
    S.form_add_left, S.form_add_right, S.form_smul_left, S.form_smul_right, S.form_self,
    S'.form_self, hzero _ _ (h0 α) (h0 β), hone _ (h0 β),
    S'.form_skew _ (Pi.single (i : ι) 1), S.form_skew _ (S.ePlus i), hone _ (h0 α)]

/-- When the parameter is not a root of unity, the mutations of a quantum seed are the seeds that
come from it by the exchange relation. -/
theorem isMutation_iff {S S' : QuantumSeed v F ex} {i : ex} (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) :
    S.IsMutation i S' ↔ IsExchange i S S' :=
  ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.compatibility_eq hv, h.2.1, h.2.2⟩⟩

/-- When the power of the parameter with exponent `n` is `1`, a seed stays one after its
compatibility matrix is multiplied by `n + 1`. -/
noncomputable def rescale (S : QuantumSeed v F ex) (n : ℕ) (hv : v ^ n = 1) :
    QuantumSeed v F ex where
  B := S.B
  Λ := ((n : ℤ) + 1) • S.Λ
  M := S.M
  principal_skew := S.principal_skew
  Λ_skew i j := by rw [Matrix.smul_apply, Matrix.smul_apply, S.Λ_skew i j, smul_neg]
  compatible := by
    obtain ⟨D, hD, h⟩ := S.compatible
    refine ⟨((n : ℤ) + 1) • D, fun i => mul_pos (by positivity) (hD i), ?_⟩
    rw [Matrix.smul_mul, h, Matrix.diagonal_smul, Matrix.smul_mul]
  M_mul α β := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_mul, one_mul, zpow_add, zpow_mul,
      zpow_natCast, hv, one_zpow, one_mul]
    exact S.M_mul α β
  M_linearIndependent := S.M_linearIndependent
  M_fractions := S.M_fractions

/-- The mutated seed is determined by the exchange relation, without a rule for the compatibility
matrix, exactly when the parameter is not a root of unity. -/
theorem existsUnique_iff (S : QuantumSeed v F ex) (i : ex) :
    (∃! S', IsExchange i S S') ↔ ∀ n : ℤ, v ^ n = 1 → n = 0 := by
  have hmut : IsExchange i S (S.mutate i) :=
    ⟨rfl, (S.isMutation_mutate i).2.2.1, (S.isMutation_mutate i).2.2.2⟩
  refine ⟨fun h => ?_, fun hv => ⟨S.mutate i, hmut, fun S' h =>
    ((isMutation_iff hv).2 h).unique (S.isMutation_mutate i)⟩⟩
  by_contra hno
  push Not at hno
  obtain ⟨n, hn, hn0⟩ := hno
  have hv : v ^ n.natAbs = 1 := by
    obtain h | h := n.natAbs_eq
    · rwa [h, zpow_natCast] at hn
    · rwa [h, zpow_neg, zpow_natCast, inv_eq_one] at hn
  have heq := congrArg QuantumSeed.Λ (h.unique hmut (y₂ := rescale (S.mutate i) _ hv) hmut)
  obtain ⟨D, hD, hcol⟩ := (S.mutate i).exists_form_col
  have h1 := hcol (Pi.single (i : ι) 1) i
  have h2 : (n.natAbs : ℤ) * (S.mutate i).form (Pi.single (i : ι) 1) ((S.mutate i).col i) = 0 := by
    have h3 := congrArg (fun A : Matrix ι ι ℤ =>
      (Pi.single (i : ι) 1 : ι → ℤ) ⬝ᵥ A *ᵥ (S.mutate i).col i) heq
    simp only [rescale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h3
    rw [form]
    linarith
  rw [h1, Pi.single_eq_same, one_mul] at h2
  rcases mul_eq_zero.1 h2 with h2 | h2
  · exact hn0 (by simpa using h2)
  · exact (hD i).ne' h2

end Checks.QuantumExchange
