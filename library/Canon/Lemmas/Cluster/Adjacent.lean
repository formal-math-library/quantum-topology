import Canon.Lemmas.Cluster.Graded
import Canon.Lemmas.Cluster.Mutation

/-!
# A quantum seed and its mutation at one index

Lemmas that compare the based quantum torus of a quantum seed `S` with that of its mutation at
an exchangeable index `i`: the monomials of the mutation with non-negative exponent at `i` are
homogeneous elements of the torus of `S`, and an element of both tori is the sum of an element of
the torus of `S` with non-negative exponents at `i` and of a combination of monomials of the
mutation with positive exponents at `i` (Berenstein and Zelevinsky, Lemma 5.5).
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The toric frame of the constructed mutation is the frame built from the exchange binomial. -/
theorem mutate_M (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) :
    (S.mutate i).M α = S.mutM i α := rfl

/-- The constructed mutation has the old monomials at the exponents vanishing at `i`. -/
theorem mutate_M_of_eq_zero (S : QuantumSeed v F ex) (i : ex) {α : ι → ℤ} (h : α i = 0) :
    (S.mutate i).M α = S.M α :=
  S.mutM_of_eq_zero i h

/-- The new variable of the constructed mutation is the exchange binomial. -/
theorem mutate_M_single (S : QuantumSeed v F ex) (i : ex) :
    (S.mutate i).M (Pi.single (i : ι) 1) = S.exch i :=
  S.mutM_single i

/-- A seed and its mutation at `i` have the same spans of monomials over sets of exponents
vanishing at `i`. -/
theorem Mspan_mutate (S : QuantumSeed v F ex) (i : ex) {C : Set (ι → ℤ)}
    (hC : ∀ α ∈ C, α i = 0) : (S.mutate i).Mspan C = S.Mspan C := by
  unfold Mspan
  congr 1
  exact Set.image_congr fun α hα => S.mutate_M_of_eq_zero i (hC α hα)

/-- Integer powers of the exchange binomial are monomials of the mutation. -/
theorem exch_zpow (S : QuantumSeed v F ex) (i : ex) (s : ℤ) :
    S.exch i ^ s = (S.mutate i).M (s • Pi.single (i : ι) 1) := by
  rw [← (S.mutate i).M_zpow, S.mutate_M_single]

/-- Multiplication on the right by an integer power of the exchange binomial shifts the
exponents at `i` in the spans of monomials of the mutation. -/
theorem mul_exch_zpow_mem_Mspan_mutate (S : QuantumSeed v F ex) (i : ex) (s : ℤ)
    {C E : Set (ι → ℤ)} {x : F} (hx : x ∈ (S.mutate i).Mspan C)
    (h : ∀ α ∈ C, α + s • Pi.single (i : ι) 1 ∈ E) :
    x * S.exch i ^ s ∈ (S.mutate i).Mspan E := by
  rw [S.exch_zpow]
  refine (S.mutate i).mul_mem_Mspan_of hx ((S.mutate i).M_mem_Mspan (Set.mem_singleton _)) ?_
  intro α hα β hβ
  rw [Set.mem_singleton_iff.mp hβ]
  exact h α hα

/-- Natural powers of the exchange binomial at `i` are homogeneous of degree `-n` at `i`, and of
degree zero for every additive degree that vanishes on the two exponents of the binomial. -/
theorem exch_pow_mem_Mspan (S : QuantumSeed v F ex) (i : ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) (h₁ : d (S.ePlus i) = 0) (h₂ : d (S.eMinus i) = 0)
    (n : ℕ) : S.exch i ^ n ∈ S.Mspan {β | β i = -(n : ℤ) ∧ d β = 0} := by
  have hd0 : d 0 = 0 := by
    have h := hd 0 0
    rw [add_zero] at h
    omega
  have hx : S.exch i ∈ S.Mspan {β | β i = -1 ∧ d β = 0} :=
    Submodule.add_mem _ (S.M_mem_Mspan ⟨S.ePlus_self i, h₁⟩) (S.M_mem_Mspan ⟨S.eMinus_self i, h₂⟩)
  refine S.pow_mem_Mspan (fun n => {β | β i = -(n : ℤ) ∧ d β = 0}) ⟨by simp, hd0⟩ ?_ hx n
  rintro n α ⟨hα₁, hα₂⟩ β ⟨hβ₁, hβ₂⟩
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, hα₁, hβ₁]
    push_cast
    ring
  · rw [hd, hα₂, hβ₂, add_zero]

/-- The monomials of the mutation at `i` with non-negative exponent at `i` lie in the based
quantum torus of the seed; they are homogeneous of the opposite degree at `i`, and keep the
degree of their part away from `i` for every additive degree that vanishes on the two exponents
of the exchange binomial. -/
theorem mutate_M_mem_Mspan (S : QuantumSeed v F ex) (i : ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) (h₁ : d (S.ePlus i) = 0) (h₂ : d (S.eMinus i) = 0)
    {α : ι → ℤ} (hα : 0 ≤ α i) :
    (S.mutate i).M α ∈ S.Mspan {β | β i = -α i ∧ d β = d (Function.update α (i : ι) 0)} := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hα
  rw [S.mutate_M, mutM, hn, zpow_natCast]
  refine Submodule.smul_mem _ _ (S.mul_mem_Mspan_of
    (S.M_mem_Mspan (C := {β | β i = 0 ∧ d β = d (Function.update α (i : ι) 0)})
      ⟨Function.update_self _ _ _, rfl⟩) (S.exch_pow_mem_Mspan i d hd h₁ h₂ n) ?_)
  rintro β ⟨hβ₁, hβ₂⟩ γ ⟨hγ₁, hγ₂⟩
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, hβ₁, hγ₁, zero_add]
  · rw [hd, hβ₂, hγ₂, add_zero]

/-- A span of monomials of the mutation at `i` with non-negative exponents at `i` lies in the
span of the monomials of the seed with the corresponding degrees. -/
theorem Mspan_mutate_le (S : QuantumSeed v F ex) (i : ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) (h₁ : d (S.ePlus i) = 0) (h₂ : d (S.eMinus i) = 0)
    {D E : Set (ι → ℤ)} (hD : ∀ α ∈ D, 0 ≤ α i)
    (hE : ∀ α ∈ D, ∀ β : ι → ℤ, β i = -α i → d β = d (Function.update α (i : ι) 0) → β ∈ E) :
    (S.mutate i).Mspan D ≤ S.Mspan E := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, hα, rfl⟩
  exact S.Mspan_mono (fun β hβ => hE α hα β hβ.1 hβ.2)
    (S.mutate_M_mem_Mspan i d hd h₁ h₂ (hD α hα))

/-- A span of monomials of the mutation at `i` with non-negative exponents at `i` lies in the
span of the monomials of the seed with the opposite exponents at `i`. -/
theorem Mspan_mutate_le' (S : QuantumSeed v F ex) (i : ex) {D E : Set (ι → ℤ)}
    (hD : ∀ α ∈ D, 0 ≤ α i) (hE : ∀ α ∈ D, ∀ β : ι → ℤ, β i = -α i → β ∈ E) :
    (S.mutate i).Mspan D ≤ S.Mspan E :=
  S.Mspan_mutate_le i (fun _ => 0) (fun _ _ => (add_zero 0).symm) rfl rfl hD
    fun α hα β hβ _ => hE α hα β hβ

/-- An element of a span of monomials of the mutation at `i` with exponent `s` at `i` is the
product of an element of the based quantum torus of the seed with exponents vanishing at `i` and
of the power `s` of the exchange binomial. -/
theorem mul_inv_exch_zpow_mem_Mspan (S : QuantumSeed v F ex) (i : ex) (s : ℤ)
    {D : Set (ι → ℤ)} (hD : ∀ α ∈ D, α i = s) {u : F} (hu : u ∈ (S.mutate i).Mspan D) :
    u * (S.exch i ^ s)⁻¹ ∈ S.Mspan {β | β i = 0 ∧ β + s • Pi.single (i : ι) 1 ∈ D} := by
  rw [← S.Mspan_mutate i (fun β hβ => hβ.1), ← zpow_neg]
  refine S.mul_exch_zpow_mem_Mspan_mutate i (-s) hu fun α hα => ⟨?_, ?_⟩
  · simp [hD α hα]
  · rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    exact hα

/-- An element of the based quantum tori of a seed and of its mutation at `i` is the sum of an
element of the torus of the seed with non-negative exponents at `i` and of a combination of
monomials of the mutation with positive exponents at `i`. -/
theorem mem_sup_of_mem_torus_of_mem_torus_mutate (S : QuantumSeed v F ex) (i : ex) {y : F}
    (hy : y ∈ S.torus) (hy' : y ∈ (S.mutate i).torus) :
    y ∈ S.Mspan {α | 0 ≤ α i} ⊔ (S.mutate i).Mspan {α | 1 ≤ α i} := by
  rw [mem_torus_iff] at hy hy'
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := (S.mutate i).exists_add_of_mem_Mspan {α | 1 ≤ α i} hy'
  have hy₁' : y₁ ∈ (S.mutate i).Mspan {α | 1 ≤ α i} := (S.mutate i).Mspan_mono
    Set.inter_subset_right hy₁
  have hy₁S : y₁ ∈ S.Mspan Set.univ := by
    refine S.Mspan_mutate_le' i (fun α hα => ?_) (fun _ _ β _ => Set.mem_univ β) hy₁'
    have h1 : 1 ≤ α i := hα
    omega
  have hy₂S : y₂ ∈ S.Mspan Set.univ := by
    have h1 : y₂ = y₁ + y₂ - y₁ := by abel
    rw [h1]
    exact Submodule.sub_mem _ hy hy₁S
  obtain ⟨n₀, n₁, hb⟩ := (S.mutate i).exists_bounds_of_mem_Mspan (fun α => α i) hy₂
  have h1 : y₂ * S.exch i ^ (((-n₀).toNat : ℕ) : ℤ) ∈
      (S.mutate i).Mspan {α | 0 ≤ α i ∧ α i ≤ (-n₀).toNat} := by
    refine S.mul_exch_zpow_mem_Mspan_mutate i _ hb fun α hα => ?_
    have h2 : ¬ 1 ≤ α i := hα.1.2
    have h3 : n₀ ≤ α i := hα.2.1
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      omega
  rw [zpow_natCast] at h1
  have h2 : y₂ * S.exch i ^ (-n₀).toNat ∈ S.Mspan {β | -((-n₀).toNat : ℤ) ≤ β i} := by
    refine S.Mspan_mutate_le' i (fun α hα => hα.1) (fun α hα β hβ => ?_) h1
    have h3 : α i ≤ (-n₀).toNat := hα.2
    change -((-n₀).toNat : ℤ) ≤ β i
    omega
  have h3 : y₂ * (S.exch i ^ (-n₀).toNat * S.M (((-n₀).toNat : ℤ) • Pi.single (i : ι) 1)) ∈
      S.Mspan {β | 0 ≤ β i} := by
    rw [← mul_assoc]
    refine S.mul_mem_Mspan_of h2 (S.M_mem_Mspan (Set.mem_singleton _)) fun α hα β hβ => ?_
    have h4 : -((-n₀).toNat : ℤ) ≤ α i := hα
    rw [Set.mem_singleton_iff.mp hβ]
    change 0 ≤ (α + ((-n₀).toNat : ℤ) • (Pi.single (i : ι) 1 : ι → ℤ)) i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    omega
  have h4 : S.exch i ^ (-n₀).toNat * S.M (((-n₀).toNat : ℤ) • Pi.single (i : ι) 1) ∈
      S.Mspan {β | β i = 0} := by
    refine S.mul_mem_Mspan_of (S.exch_pow_mem_Mspan i (fun _ => 0) (fun _ _ => (add_zero 0).symm)
      rfl rfl _) (S.M_mem_Mspan (Set.mem_singleton _)) fun α hα β hβ => ?_
    have h5 : α i = -((-n₀).toNat : ℤ) := hα.1
    rw [Set.mem_singleton_iff.mp hβ]
    change (α + ((-n₀).toNat : ℤ) • (Pi.single (i : ι) 1 : ι → ℤ)) i = 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    omega
  have h5 : S.exch i ^ (-n₀).toNat * S.M (((-n₀).toNat : ℤ) • Pi.single (i : ι) 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (S.exch_ne_zero i)) (S.M_ne_zero _)
  have h6 : y₂ ∈ S.Mspan {β | 0 ≤ β i} := by
    refine S.mem_Mspan_of_mul_mem (Z := {β | β i = 0}) (fun α ζ hζ => ?_) hy₂S h4 h5 h3
    have h7 : ζ i = 0 := hζ
    change 0 ≤ (α + ζ) i ↔ 0 ≤ α i
    rw [Pi.add_apply, h7, add_zero]
  exact Submodule.add_mem _ (Submodule.mem_sup_right hy₁') (Submodule.mem_sup_left h6)

/-- The old cluster variable at `i` lies in the based quantum torus of the mutation at `i`. -/
theorem M_single_mem_torus_mutate (S : QuantumSeed v F ex) (i : ex) :
    S.M (Pi.single (i : ι) 1) ∈ (S.mutate i).torus := by
  have h1 : S.M (Pi.single (i : ι) 1) =
      S.exch i ^ (-1 : ℤ) * (S.exch i * S.M (Pi.single (i : ι) 1)) := by
    rw [zpow_neg_one, inv_mul_cancel_left₀ (S.exch_ne_zero i)]
  have hzero : ∀ α : ι → ℤ, α i = 0 → S.M α ∈ (S.mutate i).torus := fun α hα =>
    (S.mutate i).Mspan_le_torus {α} (S.mutate_M_of_eq_zero i hα ▸ (S.mutate i).M_mem_Mspan rfl)
  rw [h1, S.exch_mul_M_single, S.exch_zpow]
  refine Subalgebra.mul_mem _ ((S.mutate i).Mspan_le_torus _ ((S.mutate i).M_mem_Mspan
    (Set.mem_singleton _))) (Subalgebra.add_mem _ ?_ ?_)
  · refine Subalgebra.smul_mem _ (hzero _ ?_) ((v ^ _ : kˣ) : k)
    simp [S.ePlus_self i]
  · refine Subalgebra.smul_mem _ (hzero _ ?_) ((v ^ _ : kˣ) : k)
    simp [S.eMinus_self i]

/-- The monomials of a seed with non-negative exponent at `i` lie in the based quantum torus of
the mutation at `i`. -/
theorem Mspan_le_torus_mutate (S : QuantumSeed v F ex) (i : ex) {x : F}
    (hx : x ∈ S.Mspan {α | 0 ≤ α i}) : x ∈ (S.mutate i).torus := by
  have key : S.Mspan {α | 0 ≤ α i} ≤ Subalgebra.toSubmodule (S.mutate i).torus := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ α i from hα)
    have hα' : α = Function.update α (i : ι) 0 + α i • (Pi.single (i : ι) 1 : ι → ℤ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hα', S.M_add, ← S.M_zpow, hn, zpow_natCast]
    refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_
      (Subalgebra.pow_mem _ (S.M_single_mem_torus_mutate i) n)) ((v ^ _ : kˣ) : k)
    exact (S.mutate i).Mspan_le_torus {Function.update α (i : ι) 0}
      (S.mutate_M_of_eq_zero i (Function.update_self _ _ _) ▸ (S.mutate i).M_mem_Mspan rfl)
  exact key hx

end QuantumSeed

end Cluster
