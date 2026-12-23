import Canon.Lemmas.Cluster.Freezing

/-!
# Sources, sinks and the intersection of two localisations

Two steps of Muller's criterion for the equality of a quantum cluster algebra with its upper
cluster algebra: at a source or a sink with an exchangeable neighbour, the two cluster
variables generate the unit ideal of the quantum cluster algebra; and an element that lands in
a subalgebra after multiplication by powers of two such elements lies in the subalgebra.
-/

namespace Cluster

variable {k : Type*} [CommRing k] {F : Type*} [DivisionRing F] [Algebra k F]

/-- Natural powers inherit commutation up to a unit scalar. -/
theorem pow_mul_of_mul_eq_smulB {x y : F} {c : kˣ} (h : x * y = c • (y * x)) (m : ℕ) :
    x ^ m * y = c ^ m • (y * x ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_succ']

/-- Natural powers of two elements that commute up to a unit scalar commute up to a power of
it. -/
theorem pow_mul_pow_of_mul_eq_smul {x y : F} {c : kˣ} (h : x * y = c • (y * x)) (m n : ℕ) :
    x ^ m * y ^ n = (c ^ m) ^ n • (y ^ n * x ^ m) := by
  have h1 : y * x ^ m = (c ^ m)⁻¹ • (x ^ m * y) := by
    rw [pow_mul_of_mul_eq_smulB h m, smul_smul, inv_mul_cancel, one_smul]
  rw [pow_mul_of_mul_eq_smulB h1 n, smul_smul, ← mul_pow, mul_inv_cancel, one_pow, one_smul]

/-- An element of a skew field lies in a subalgebra as soon as its products with powers of two
elements of the subalgebra do, when these two elements commute up to a unit scalar and generate
the unit left ideal of the subalgebra. -/
theorem mem_of_pow_mul_mem (A : Subalgebra k F) {X Y u w x : F} {c : kˣ} (hu : u ∈ A)
    (hw : w ∈ A) (hX : X ∈ A) (hY : Y ∈ A) (hXY : X * Y = c • (Y * X))
    (h1 : u * X + w * Y = 1) {a b : ℕ} (ha : X ^ a * x ∈ A) (hb : Y ^ b * x ∈ A) : x ∈ A := by
  have hD1 : ∀ a' b' : ℕ, a ≤ a' → X ^ a' * (Y ^ b' * x) ∈ A := by
    intro a' b' hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [pow_add, mul_assoc, ← mul_assoc (X ^ a), pow_mul_pow_of_mul_eq_smul hXY a b',
      smul_mul_assoc, mul_assoc]
    exact A.mul_mem (A.pow_mem hX d) (A.smul_mem (A.mul_mem (A.pow_mem hY b') ha) _)
  have hD2 : ∀ a' b' : ℕ, b ≤ b' → X ^ a' * (Y ^ b' * x) ∈ A := by
    intro a' b' hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [pow_add, mul_assoc]
    exact A.mul_mem (A.pow_mem hX a') (A.mul_mem (A.pow_mem hY d) hb)
  have hstep : ∀ a' b' : ℕ, X ^ (a' + 1) * (Y ^ b' * x) ∈ A → X ^ a' * (Y ^ (b' + 1) * x) ∈ A →
      X ^ a' * (Y ^ b' * x) ∈ A := by
    intro a' b' h1' h2'
    have e1 : X * (X ^ a' * (Y ^ b' * x)) = X ^ (a' + 1) * (Y ^ b' * x) := by
      rw [← mul_assoc, ← pow_succ']
    have hYX : Y * X ^ a' = (c ^ a')⁻¹ • (X ^ a' * Y) := by
      rw [pow_mul_of_mul_eq_smulB hXY a', smul_smul, inv_mul_cancel, one_smul]
    have e2 : Y * (X ^ a' * (Y ^ b' * x)) = (c ^ a')⁻¹ • (X ^ a' * (Y ^ (b' + 1) * x)) := by
      calc Y * (X ^ a' * (Y ^ b' * x)) = Y * X ^ a' * (Y ^ b' * x) := by rw [mul_assoc]
        _ = (c ^ a')⁻¹ • (X ^ a' * Y * (Y ^ b' * x)) := by rw [hYX, smul_mul_assoc]
        _ = (c ^ a')⁻¹ • (X ^ a' * (Y ^ (b' + 1) * x)) := by
          rw [mul_assoc (X ^ a'), ← mul_assoc Y, ← pow_succ']
    have e3 : X ^ a' * (Y ^ b' * x) =
        u * (X * (X ^ a' * (Y ^ b' * x))) + w * (Y * (X ^ a' * (Y ^ b' * x))) := by
      calc X ^ a' * (Y ^ b' * x) = (u * X + w * Y) * (X ^ a' * (Y ^ b' * x)) := by
            rw [h1, one_mul]
        _ = _ := by rw [add_mul, mul_assoc, mul_assoc]
    rw [e3, e1, e2]
    exact A.add_mem (A.mul_mem hu h1') (A.mul_mem hw (A.smul_mem h2' _))
  have key : ∀ n a' b' : ℕ, a + b ≤ a' + b' + n → X ^ a' * (Y ^ b' * x) ∈ A := by
    intro n
    induction n with
    | zero =>
      intro a' b' hle
      rcases le_or_gt a a' with h | h
      · exact hD1 a' b' h
      · exact hD2 a' b' (by omega)
    | succ n ih =>
      intro a' b' hle
      rcases le_or_gt a a' with h | h
      · exact hD1 a' b' h
      · rcases le_or_gt b b' with h' | h'
        · exact hD2 a' b' h'
        · exact hstep a' b' (ih (a' + 1) b' (by omega)) (ih a' (b' + 1) (by omega))
  simpa using key (a + b) 0 0 (by omega)

namespace QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The cluster monomials of a seed reached by mutations lie in the quantum cluster algebra. -/
theorem Reachable.M_mem_clusterAlgebra {S S' : QuantumSeed v F ex} (h : Reachable S S')
    {α : ι → ℤ} (hα : ∀ l ∈ ex, 0 ≤ α l) : S'.M α ∈ S.clusterAlgebra :=
  Algebra.subset_adjoin ⟨S', h.mutationEquiv, α, hα, rfl⟩

/-- The cluster monomials of a seed lie in its quantum cluster algebra. -/
theorem M_mem_clusterAlgebra (S : QuantumSeed v F ex) {α : ι → ℤ} (hα : ∀ l ∈ ex, 0 ≤ α l) :
    S.M α ∈ S.clusterAlgebra :=
  (Reachable.refl S).M_mem_clusterAlgebra hα

/-- The exchange binomials of a seed lie in its quantum cluster algebra. -/
theorem exch_mem_clusterAlgebra (S : QuantumSeed v F ex) (i : ex) :
    S.exch i ∈ S.clusterAlgebra := by
  have h := (S.isMutation_mutate i).reachable.M_mem_clusterAlgebra
    (α := Pi.single (i : ι) 1) (fun l _ => by
      by_cases hl : l = i
      · subst hl
        simp
      · simp [hl])
  exact S.mutM_single i ▸ h

/-- If an element of the quantum cluster algebra times `X` is a combination, with unit
coefficients, of a monomial supported on the frozen indices and of a cluster monomial divisible
by the cluster variable of `j`, then `X` and that cluster variable generate the unit left ideal
of the quantum cluster algebra. -/
theorem exists_mul_add_mul_eq_one_of_mul_eq (S : QuantumSeed v F ex) {j : ι} (hj : j ∈ ex)
    {X y : F} (β γ : ι → ℤ) (c₁ c₂ : kˣ) (hy : y ∈ S.clusterAlgebra)
    (h : y * X = c₁ • S.M β + c₂ • S.M γ) (hγ : ∀ l ∈ ex, γ l = 0) (hβ : ∀ l ∈ ex, 0 ≤ β l)
    (hβj : 1 ≤ β j) :
    ∃ u ∈ S.clusterAlgebra, ∃ w ∈ S.clusterAlgebra, u * X + w * S.M (Pi.single j 1) = 1 := by
  have hf : S.M (-γ) ∈ S.clusterAlgebra := S.M_mem_clusterAlgebra fun l hl => by
    simp [hγ l hl]
  have hg : S.M (-γ + β - Pi.single j 1) ∈ S.clusterAlgebra := S.M_mem_clusterAlgebra
    fun l hl => by
      by_cases hlj : l = j
      · subst hlj
        simp [hγ l hl, hβj]
      · simpa [hγ l hl, hlj] using hβ l hl
  have e1 : S.M (-γ) * S.M γ = 1 := by
    rw [S.M_neg, inv_mul_cancel₀ (S.M_ne_zero γ)]
  have e2 : S.M (-γ) * S.M β = (v ^ S.form (-γ) β *
      v ^ (-S.form (-γ + β - Pi.single j 1) (Pi.single j 1))) •
        (S.M (-γ + β - Pi.single j 1) * S.M (Pi.single j 1)) := by
    rw [S.M_mul_M, ← smul_smul, ← S.M_add, sub_add_cancel]
  refine ⟨c₂⁻¹ • (S.M (-γ) * y), S.clusterAlgebra.smul_mem (S.clusterAlgebra.mul_mem hf hy) _,
    -((c₂⁻¹ * c₁ * (v ^ S.form (-γ) β *
      v ^ (-S.form (-γ + β - Pi.single j 1) (Pi.single j 1)))) • S.M (-γ + β - Pi.single j 1)),
    S.clusterAlgebra.neg_mem (S.clusterAlgebra.smul_mem hg _), ?_⟩
  rw [smul_mul_assoc, mul_assoc, h, mul_add, mul_smul_comm, mul_smul_comm, e1, e2, smul_add,
    smul_smul, smul_smul, smul_smul, inv_mul_cancel, one_smul, neg_mul, smul_mul_assoc,
    ← mul_assoc]
  abel

/-- At a source or a sink `i` of the principal part of the exchange matrix with an exchangeable
neighbour `j`, the cluster variables of `i` and `j` generate the unit left ideal of the quantum
cluster algebra. -/
theorem exists_mul_add_mul_eq_one_of_sink (S : QuantumSeed v F ex) (i j : ex)
    (hij : S.B j i ≠ 0) (hsink : (∀ l : ex, 0 ≤ S.B l i) ∨ (∀ l : ex, S.B l i ≤ 0)) :
    ∃ u ∈ S.clusterAlgebra, ∃ w ∈ S.clusterAlgebra,
      u * S.M (Pi.single (i : ι) 1) + w * S.M (Pi.single (j : ι) 1) = 1 := by
  have hP : ∀ l : ι, (S.ePlus i + (Pi.single (i : ι) 1 : ι → ℤ)) l = max (S.B l i) 0 := by
    intro l
    simp [ePlus]
  have hN : ∀ l : ι, (S.eMinus i + (Pi.single (i : ι) 1 : ι → ℤ)) l = max (-S.B l i) 0 := by
    intro l
    simp [eMinus]
  rcases hsink with hs | hs
  · refine S.exists_mul_add_mul_eq_one_of_mul_eq j.2 _ _ _ _ (S.exch_mem_clusterAlgebra i)
      (S.exch_mul_M_single i) (fun l hl => ?_) (fun l hl => ?_) ?_
    · rw [hN]
      have := hs ⟨l, hl⟩
      exact max_eq_right (by simpa using this)
    · rw [hP]
      exact le_max_right _ _
    · rw [hP]
      have := hs j
      have h2 : 1 ≤ S.B j i := by omega
      exact le_trans h2 (le_max_left _ _)
  · refine S.exists_mul_add_mul_eq_one_of_mul_eq j.2 _ _ _ _ (S.exch_mem_clusterAlgebra i)
      ((S.exch_mul_M_single i).trans (add_comm _ _)) (fun l hl => ?_) (fun l hl => ?_) ?_
    · rw [hP]
      have := hs ⟨l, hl⟩
      exact max_eq_right this
    · rw [hN]
      exact le_max_right _ _
    · rw [hN]
      have := hs j
      have h2 : 1 ≤ -S.B j i := by omega
      exact le_trans h2 (le_max_left _ _)

end QuantumSeed

end Cluster
