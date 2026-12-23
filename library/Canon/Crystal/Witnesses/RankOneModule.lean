/-
The crystal basis of the integrable modules of quantum `𝔰𝔩₂`.
-/
import Canon.Lemmas.Crystal.RootFormCrystal
import Canon.Crystal.Witnesses.RankOne
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# Rank one: the crystal basis of the modules `V(m)` of quantum `𝔰𝔩₂`

Let the index set have exactly one element, so that the Cartan datum is that of `𝔰𝔩₂`, and let
`m = n default`. The module `V(λ) = IntegrableModule.RootForm C n` has the `ℚ(q)`-basis of the vectors
`θ^(k) v_λ`, `0 ≤ k ≤ m`; the lattice `L(λ)` is their `A₀`-span, `B(λ)` is the set of their
classes modulo `q L(λ)`, and `(L(λ), B(λ))` is a crystal basis for Kashiwara's operators, which
act by `f̃ θ^(k) v_λ = θ^(k+1) v_λ` and `ẽ θ^(k+1) v_λ = θ^(k) v_λ` for `k < m`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.RankOne.linearIndependent_dividedPower_smul_vector`,
  `QuantumGroup.IntegrableModule.RootForm.RankOne.span_dividedPower_smul_vector`: the basis of `V(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.RankOne.isCrystalBasis`: `(L(λ), B(λ))` is a crystal basis.
* `QuantumGroup.IntegrableModule.RootForm.RankOne.exists_isNormal_abstractCrystal`: `B(λ)` is a normal
  highest weight crystal.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

namespace RankOne

open scoped Pointwise

variable {I : Type*} [Unique I] (C : CartanDatum I) (n : I → ℕ)

/-- The functional `x ↦ coefficient of v_λ in ẽ^k x`, `k ≤ m`, is `1` on `θ^(k) v_λ` and `0` on
the vectors `θ^(j) v_λ` with `j ≠ k`. -/
theorem counit_kashiwaraE_pow_dividedPower_smul_vector (j : ℕ) {k : ℕ} (hk : k ≤ n default) :
    counit C n ((kashiwaraE C n default ^ k)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) j • vector C n)) = if j = k then 1 else 0 := by
  classical
  rw [← monomial_replicate, counit_kashiwaraE_pow_monomial C n default hk]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg]
    intro h3
    exact h (by simpa using congrArg List.length h3)

/-- In rank one the vectors `θ^(k) v_λ`, `k ≤ m`, are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_dividedPower_smul_vector :
    LinearIndependent (RatFunc ℚ) (fun k : Fin (n default + 1) =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) (k : ℕ) • vector C n) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc k hk
  have h := congrArg (fun x => counit C n ((kashiwaraE C n default ^ (k : ℕ)) x)) hc
  simp only [map_sum, map_smul, map_zero,
    counit_kashiwaraE_pow_dividedPower_smul_vector C n _ (Nat.lt_succ_iff.mp k.2), smul_eq_mul,
    mul_ite, mul_one, mul_zero, Fin.val_inj] at h
  rwa [Finset.sum_ite_eq' s k, if_pos hk] at h

/-- In rank one the vectors `θ^(k) v_λ`, `k ≤ m`, span `V(λ)` over `ℚ(q)`. -/
theorem span_dividedPower_smul_vector :
    Submodule.span (RatFunc ℚ) (Set.range fun k : Fin (n default + 1) =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) (k : ℕ) • vector C n) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective (relations C n) x
  rw [mk_eq_smul_vector]
  have hP : P ∈ Submodule.span (RatFunc ℚ) (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k) := by
    rw [LusztigAlgebraB.RankOne.span_dividedPower]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun P _ => P • vector C n ∈
    Submodule.span (RatFunc ℚ) (Set.range fun k : Fin (n default + 1) =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) (k : ℕ) • vector C n)) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨k, rfl⟩
    rcases Nat.lt_or_ge (n default) k with hk | hk
    · rw [dividedPower_theta_smul_vector_eq_zero C n default hk]
      exact zero_mem _
    · exact Submodule.subset_span ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, rfl⟩
  · rw [zero_smul]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [add_smul]
    exact add_mem ha hb
  · intro c a _ ha
    rw [smul_assoc]
    exact Submodule.smul_mem _ c ha

/-- In rank one `L(λ)` is the `A₀`-span of the vectors `θ^(k) v_λ`, `k ≤ m`. -/
theorem crystalLattice_eq :
    crystalLattice C n = Submodule.span Crystal.regularAtZero
      (Set.range fun k : Fin (n default + 1) =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (LusztigAlgebraB.theta C default) (k : ℕ) • vector C n) := by
  rw [crystalLattice_eq_of_unique]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rcases Nat.lt_or_ge (n default) k with hk | hk
    · rw [SetLike.mem_coe, dividedPower_theta_smul_vector_eq_zero C n default hk]
      exact zero_mem _
    · exact Submodule.subset_span ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, rfl⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- In rank one `ẽ θ^(k+1) v_λ = θ^(k) v_λ` for `k < m`. -/
theorem kashiwaraE_dividedPower_succ_smul_vector {k : ℕ} (hk : k + 1 ≤ n default) :
    kashiwaraE C n default
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (LusztigAlgebraB.theta C default) (k + 1) • vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • vector C n :=
  kashiwaraE_dividedPower_succ_smul C n default hk (opE_vector C n default)
    (opK_vector C n default)

/-- In rank one `f̃ θ^(k) v_λ = θ^(k+1) v_λ`; both sides vanish for `k ≥ m`. -/
theorem kashiwaraF_dividedPower_smul_vector (k : ℕ) :
    kashiwaraF C n default
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (LusztigAlgebraB.theta C default) k • vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) (k + 1) • vector C n := by
  rcases Nat.lt_or_ge (n default) k with hk | hk
  · rw [dividedPower_theta_smul_vector_eq_zero C n default hk,
      dividedPower_theta_smul_vector_eq_zero C n default (by omega : n default < k + 1), map_zero]
  · exact kashiwaraF_dividedPower_smul C n default hk (opE_vector C n default)
      (opK_vector C n default)

/-- In rank one `L(λ)` is stable under `ẽ`. -/
theorem kashiwaraE_mem_crystalLattice (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ crystalLattice C n) : kashiwaraE C n i x ∈ crystalLattice C n := by
  rw [Subsingleton.elim i default]
  rw [crystalLattice_eq] at hx
  refine Submodule.span_induction (p := fun x _ => kashiwaraE C n default x ∈ crystalLattice C n)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    dsimp only
    rcases k with _ | k
    · rw [dividedPower_zero, one_smul, kashiwaraE_vector]
      exact zero_mem _
    · rw [kashiwaraE_dividedPower_succ_smul_vector C n (by omega)]
      exact dividedPower_theta_smul_vector_mem_crystalLattice C n default k
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hb

/-- In rank one the classes of the vectors `θ^(k) v_λ`, `k ≤ m`, modulo `q L(λ)` are linearly
independent over `ℚ`. -/
theorem linearIndependent_mk_dividedPower_smul_vector :
    LinearIndependent ℚ (fun k : Fin (n default + 1) =>
      (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (LusztigAlgebraB.theta C default) (k : ℕ) • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc k hk
  have hc' : ∑ j ∈ s, c j •
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) (j : ℕ) • vector C n) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] using hc
  obtain ⟨y, hy, hxy⟩ := counit_kashiwaraE_pow_of_mem_smul C n default (k : ℕ) hc'
  have h1 : ∀ j ∈ s, counit C n ((kashiwaraE C n default ^ (k : ℕ)) (c j •
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) (j : ℕ) • vector C n))) =
        if j = k then algebraMap ℚ (RatFunc ℚ) (c j) else 0 := by
    intro j _
    rw [← algebraMap_smul (RatFunc ℚ) (c j), map_smul, map_smul,
      counit_kashiwaraE_pow_dividedPower_smul_vector C n _ (Nat.lt_succ_iff.mp k.2), smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    simp only [Fin.val_inj]
  rw [map_sum, map_sum, Finset.sum_congr rfl h1, Finset.sum_ite_eq' s k, if_pos hk] at hxy
  exact Crystal.rat_eq_zero_of_eq_X_mul hy hxy

/-- In rank one `B(λ)` is the set of the classes of the vectors `θ^(k) v_λ`, `k ≤ m`. -/
theorem crystalImage_eq :
    crystalImage C n = Set.range fun k : Fin (n default + 1) =>
      (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (LusztigAlgebraB.theta C default) (k : ℕ) • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) := by
  rw [crystalImage_eq_of_unique]
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.mp k.2, rfl⟩

/-- In rank one, if the class of `x` modulo `q L(λ)` belongs to `B(λ)`, then `x` is congruent to
a vector `θ^(k) v_λ` with `k ≤ m`. -/
theorem exists_sub_mem_of_mk_mem_crystalImage {x : IntegrableModule.RootForm C n}
    (hx : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    ∃ k ≤ n default,
      x - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • vector C n ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [crystalImage_eq_of_unique] at hx
  obtain ⟨k, hk, hkx⟩ := hx
  exact ⟨k, hk, (Submodule.Quotient.eq _).mp hkx.symm⟩

/-- **The crystal basis of the modules of quantum `𝔰𝔩₂`.** In rank one `(L(λ), B(λ))` is a
crystal basis of `V(λ)` for Kashiwara's operators `ẽ`, `f̃` and the weight spaces. -/
theorem isCrystalBasis :
    Crystal.IsCrystalBasis (weightSpace C n) (kashiwaraE C n) (kashiwaraF C n)
      (crystalLattice C n) (crystalImage C n) where
  lattice := ⟨_, LinearIndependent.linearIndepOn_id
    (linearIndependent_dividedPower_smul_vector C n), span_dividedPower_smul_vector C n,
    crystalLattice_eq C n⟩
  basis_indep :=
    LinearIndependent.linearIndepOn_id' (linearIndependent_mk_dividedPower_smul_vector C n)
      (crystalImage_eq C n).symm
  basis_span := fun _ hx => mk_mem_span_crystalImage C n hx
  basis_mem := fun _ hb => exists_mem_weightSpace_of_mem_crystalImage C n hb
  weight_sum := crystalLattice_eq_iSup C n
  stable_e := fun i _ hx => kashiwaraE_mem_crystalLattice C n i hx
  stable_f := fun i _ hx => kashiwaraF_mem_crystalLattice C n i hx
  e_basis := fun i x _ hxB => by
    rw [Subsingleton.elim i default]
    obtain ⟨k, hk, hkx⟩ := exists_sub_mem_of_mk_mem_crystalImage C n hxB
    have h1 := Crystal.apply_mem_X_smul (kashiwaraE C n default)
      (fun z hz => kashiwaraE_mem_crystalLattice C n default hz) hkx
    rw [map_sub] at h1
    rcases k with _ | k
    · rw [dividedPower_zero, one_smul, kashiwaraE_vector, sub_zero] at h1
      exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr h1)
    · rw [kashiwaraE_dividedPower_succ_smul_vector C n hk] at h1
      rw [(Submodule.Quotient.eq _).mpr h1]
      exact Or.inl (mk_dividedPower_theta_smul_vector_mem_crystalImage C n default (by omega))
  f_basis := fun i x _ hxB => by
    rw [Subsingleton.elim i default]
    obtain ⟨k, hk, hkx⟩ := exists_sub_mem_of_mk_mem_crystalImage C n hxB
    have h1 := Crystal.apply_mem_X_smul (L := crystalLattice C n) (kashiwaraF C n default)
      (fun z hz => kashiwaraF_mem_crystalLattice C n default hz) hkx
    rw [map_sub, kashiwaraF_dividedPower_smul_vector] at h1
    rw [(Submodule.Quotient.eq _).mpr h1]
    rcases Nat.lt_or_ge k (n default) with hlt | hge
    · exact Or.inl (mk_dividedPower_theta_smul_vector_mem_crystalImage C n default (by omega))
    · right
      rw [dividedPower_theta_smul_vector_eq_zero C n default (by omega),
        Submodule.Quotient.mk_zero]
  f_eq_iff := fun i x _ y _ hxB hyB => by
    rw [Subsingleton.elim i default]
    obtain ⟨k, hk, hkx⟩ := exists_sub_mem_of_mk_mem_crystalImage C n hxB
    obtain ⟨j, hj, hjy⟩ := exists_sub_mem_of_mk_mem_crystalImage C n hyB
    have hf := Crystal.apply_mem_X_smul (L := crystalLattice C n) (kashiwaraF C n default)
      (fun z hz => kashiwaraF_mem_crystalLattice C n default hz) hkx
    rw [map_sub, kashiwaraF_dividedPower_smul_vector] at hf
    have he := Crystal.apply_mem_X_smul (kashiwaraE C n default)
      (fun z hz => kashiwaraE_mem_crystalLattice C n default hz) hjy
    rw [map_sub] at he
    rw [(Submodule.Quotient.eq _).mpr hf, (Submodule.Quotient.eq _).mpr hkx,
      (Submodule.Quotient.eq _).mpr hjy]
    constructor
    · intro h
      have hjk : j = k + 1 := by
        by_contra hne
        exact mk_dividedPower_theta_smul_vector_ne C n default hj hne h.symm
      subst hjk
      rw [kashiwaraE_dividedPower_succ_smul_vector C n hj] at he
      exact (Submodule.Quotient.eq _).mpr he
    · intro h
      rcases j with _ | j
      · rw [dividedPower_zero, one_smul, kashiwaraE_vector, sub_zero] at he
        rw [(Submodule.Quotient.mk_eq_zero _).mpr he] at h
        exact absurd ((Submodule.Quotient.mk_eq_zero _).mp h.symm)
          (dividedPower_theta_smul_vector_not_mem_smul_crystalLattice C n default hk)
      · rw [kashiwaraE_dividedPower_succ_smul_vector C n hj] at he
        rw [(Submodule.Quotient.eq _).mpr he] at h
        have hjk : j = k := by
          by_contra hne
          exact mk_dividedPower_theta_smul_vector_ne C n default (by omega : j ≤ n default) hne h
        rw [hjk]

/-- **The crystal `B(m)` of quantum `𝔰𝔩₂`.** In rank one, for a weight lattice with
`⟨h, α⟩ = 2` and a weight `lam` with `⟨h, lam⟩ = m`, the set `B(λ)` is a normal highest weight
crystal of highest weight `lam`: the operators are induced by Kashiwara's operators, the classes
of the vectors of weight `λ - ν` have weight `lam - ∑ ν_i α_i`, and the highest weight element
is the class of `v_λ`. -/
theorem exists_isNormal_abstractCrystal {P : Type*} [AddCommGroup P] {α : I → P}
    {h : I → P →+ ℤ} (hC : ∀ i j, h i (α j) = C.cartan i j) (lam : P)
    (hn : ∀ i, h i lam = n i) :
    ∃ K : AbstractCrystal α h (crystalImage C n), K.IsNormal ∧
      (∀ b : crystalImage C n, ∀ x ∈ crystalLattice C n, Submodule.Quotient.mk x = b.1 →
        (∀ ν, x ∈ weightSpace C n ν → K.wt b = lam - ν.sum fun i k => k • α i) ∧
          ∀ i, (K.e i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraE C n i x) ∧
            (K.f i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraF C n i x)) ∧
      ∃ u : crystalImage C n, u.1 = Submodule.Quotient.mk (vector C n) ∧
        K.IsHighestWeight lam u := by
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_abstractCrystal C n (α := α) (h := h)
    (fun i => by rw [hC, C.cartan_diag]) lam (isCrystalBasis C n)
  exact ⟨K, ⟨hK1, isLowerNormal_of_forall C n lam hn hC
    (fun i _ hx => kashiwaraE_mem_crystalLattice C n i hx) K hK1 hK2⟩, hK2, hK3⟩

end RankOne

end IntegrableModule.RootForm

end QuantumGroup
