import Canon.FurtherNotions.StronglyAmenable.Witnesses.NotExtremal
import Canon.FurtherNotions.StronglyAmenable.Witnesses.WordCommutant

/-!
# Counting words in the relative commutants of a diagonal inclusion

The relative commutant `(T 0)' ∩ T k` in the tower of words consists of the matrices that vanish
between configurations of `k` sites with different words. So its dimension is the number of pairs of
configurations with equal words. For a set `Z` of elements of the group the diagonal projection to
the configurations with a word in `Z` lies in its centre, and its trace is the proportion of these
configurations.

## Main results

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.finrank_relativeCommutant_wordLevel`: the dimension.
* `ComparisonTheorems.StronglyAmenable.DiagonalTower.not_isExtremalTraceOn_wordLevel`: if half of the
  words lie in `Z` and at most every eighth leaves `Z` again, the trace is not extremal on the union
  of the relative commutants.
-/

open scoped TensorProduct
open TensorTower Subfactor Module

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

variable {n : ℕ}

/-- The families of `k` indices are the configurations of the sites below `k`. -/
def configEquiv (n k : ℕ) : (Fin k → Fin n) ≃ Config n (Finset.range k) :=
  (Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_range.symm)).arrowCongr
    (Equiv.refl _)

variable [NeZero n]

/-- A family of `k` indices and its configuration have the same continuation by zero. -/
theorem extend_configEquiv {k : ℕ} (p : Fin k → Fin n) :
    extend (configEquiv n k p) = Function.extend Fin.val p 0 := by
  funext a
  by_cases ha : a < k
  · rw [extend, dif_pos (Finset.mem_range.2 ha)]
    exact (Fin.val_injective.extend_apply p 0 ⟨a, ha⟩).symm
  · rw [extend, dif_neg (mt Finset.mem_range.1 ha), Function.extend_apply' _ _ _ fun ⟨b, hb⟩ =>
      ha (hb ▸ b.2)]
    rfl

/-! ### Diagonal projections -/

open Classical in
/-- The diagonal projection to the configurations of the sites below `k` with the property `P`. -/
noncomputable def diagProj (k : ℕ) (P : (ℕ → Fin n) → Prop) : TensorTower n :=
  of (Finset.range k) (Matrix.diagonal fun c => if P (extend c) then 1 else 0)

/-- The product of two diagonal projections. -/
theorem diagProj_mul (k : ℕ) (P Q : (ℕ → Fin n) → Prop) :
    diagProj k P * diagProj k Q = diagProj k fun s => P s ∧ Q s := by
  classical
  rw [diagProj, diagProj, diagProj, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext c
  by_cases hP : P (extend c) <;> simp [hP]

/-- A diagonal projection is a projection. -/
theorem isStarProjection_diagProj (k : ℕ) (P : (ℕ → Fin n) → Prop) :
    IsStarProjection (diagProj k P) := by
  classical
  refine ⟨(diagProj_mul k P P).trans (by simp only [and_self]), ?_⟩
  rw [diagProj, isSelfAdjoint_iff, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext c
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The trace of a diagonal projection is the proportion of the configurations. -/
theorem tr_diagProj (k : ℕ) (P : (ℕ → Fin n) → Prop) :
    tr (diagProj k P) =
      Nat.card {p : Fin k → Fin n // P (Function.extend Fin.val p 0)} / (n : ℂ) ^ k := by
  classical
  have h1 : Nat.card {p : Fin k → Fin n // P (Function.extend Fin.val p 0)} =
      Fintype.card {c : Config n (Finset.range k) // P (extend c)} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((configEquiv n k).subtypeEquiv fun p => by rw [extend_configEquiv])
  rw [h1, diagProj, tr_of, locTr, Matrix.trace_diagonal, Finset.sum_boole, Fintype.card_subtype]
  simp

/-- Splitting the configurations of a diagonal projection by a second property. -/
theorem diagProj_eq_add (k : ℕ) (P Q : (ℕ → Fin n) → Prop) :
    diagProj k P = diagProj k (fun s => P s ∧ Q s) + diagProj k fun s => P s ∧ ¬ Q s := by
  classical
  rw [diagProj, diagProj, diagProj, ← map_add, Matrix.diagonal_add]
  congr 2
  funext c
  by_cases hP : P (extend c) <;> by_cases hQ : Q (extend c) <;> simp [hP, hQ]

/-- A property of the first `j` sites gives the same projection over more sites. -/
theorem diagProj_of_le {j k : ℕ} (hjk : j ≤ k) {P : (ℕ → Fin n) → Prop}
    (hP : ∀ s t : ℕ → Fin n, (∀ a < j, s a = t a) → P s → P t) :
    diagProj j P = diagProj k P := by
  classical
  have h : Finset.range j ⊆ Finset.range k := Finset.range_mono hjk
  rw [diagProj, diagProj, ← of_incl h]
  congr 1
  ext p q
  have hp : P (extend (res h p)) ↔ P (extend p) := by
    have h1 : ∀ a < j, extend (res h p) a = extend p a := fun a ha => by
      rw [extend, extend, dif_pos (Finset.mem_range.2 ha), dif_pos (h (Finset.mem_range.2 ha))]
      rfl
    exact ⟨hP _ _ h1, hP _ _ fun a ha => (h1 a ha).symm⟩
  rw [incl_apply, inclFun_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have h2 := eq_iff_agreeOff_and_res h p q
  simp only [hp]
  split_ifs <;> simp_all

/-! ### The relative commutants -/

section Commutant

variable {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] {A : StarSubalgebra ℂ C}
  {G : Type*} [Group G] {u : G →* unitary C} {g : Fin n → G} {φ : C →ₗ[ℂ] ℂ}

/-- **Counting words.** The relative commutant `(T 0)' ∩ T k` in the tower of words has as its
dimension the number of pairs of words of length `k` with equal values. -/
theorem finrank_relativeCommutant_wordLevel
    (hu : ∀ γ, ∀ a ∈ A, (u γ : C) * a * star (u γ : C) ∈ A)
    (hA : ∀ a ∈ A, (∀ b ∈ A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : C))
    (hout : ∀ γ, γ ≠ 1 → ∀ y ∈ A,
      (∀ x ∈ A, x * y = y * ((u γ : C) * x * star (u γ : C))) → y = 0)
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) [Nontrivial C] (k : ℕ) :
    finrank ℂ (relativeCommutant (wordLevel A (fun p => u (g p)) 0)
        (wordLevel A (fun p => u (g p)) k)) =
      Nat.card {q : (Fin k → Fin n) × (Fin k → Fin n) //
        word g k (Function.extend Fin.val q.1 0) = word g k (Function.extend Fin.val q.2 0)} := by
  classical
  let ι : Loc n (Finset.range k) →ₗ[ℂ] TensorTower n ⊗[ℂ] C :=
    (TensorProduct.mk ℂ (TensorTower n) C).flip 1 ∘ₗ (of (Finset.range k)).toAlgHom.toLinearMap
  have hι : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.2
    ((Algebra.TensorProduct.includeLeft_injective (S := ℂ) (algebraMap ℂ C).injective).comp
      (of_injective (Finset.range k)))
  let P := {q : Config n (Finset.range k) × Config n (Finset.range k) //
    word g k (extend q.1) = word g k (extend q.2)}
  let b : P → TensorTower n ⊗[ℂ] C := fun q => ι (Matrix.single q.1.1 q.1.2 1)
  have hb : LinearIndependent ℂ b := by
    have h : b = ι ∘ Matrix.stdBasis ℂ (Config n (Finset.range k)) (Config n (Finset.range k)) ∘
        Subtype.val := funext fun q => congrArg ι (Matrix.stdBasis_eq_single ..).symm
    rw [h]
    exact ((Matrix.stdBasis ℂ _ _).linearIndependent.comp _ Subtype.val_injective).map' ι hι
  have hspan : (relativeCommutant (wordLevel A (fun p => u (g p)) 0)
      (wordLevel A (fun p => u (g p)) k)).toSubalgebra.toSubmodule =
        Submodule.span ℂ (Set.range b) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨m, hm, rfl⟩ := (mem_relativeCommutant_wordLevel_iff hu hA hout hφpos k x).1 hx
      rw [of_tmul_one_eq_sum]
      refine sum_mem fun j _ => ?_
      rw [TensorProduct.tmul_smul]
      by_cases h0 : m j.1 j.2 = 0
      · rw [h0, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hm _ _ h0⟩, rfl⟩)
    · rintro _ ⟨q, rfl⟩
      refine (mem_relativeCommutant_wordLevel_iff hu hA hout hφpos k _).2
        ⟨Matrix.single q.1.1 q.1.2 1, fun p p' h => ?_, rfl⟩
      obtain ⟨rfl, rfl⟩ : q.1.1 = p ∧ q.1.2 = p' := by
        by_contra h'
        exact h (Matrix.single_apply_of_ne _ _ _ _ _ h')
      exact q.2
  calc _ = finrank ℂ (relativeCommutant (wordLevel A (fun p => u (g p)) 0)
        (wordLevel A (fun p => u (g p)) k)).toSubalgebra.toSubmodule := rfl
    _ = Fintype.card P := by rw [hspan, finrank_span_eq_card hb]
    _ = _ := by
      rw [← Nat.card_eq_fintype_card]
      refine (Nat.card_congr (((configEquiv n k).prodCongr (configEquiv n k)).subtypeEquiv
        fun q => ?_)).symm
      rw [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, extend_configEquiv, extend_configEquiv]

/-- **A diagonal inclusion whose trace is not extremal.** Let `Z` be a set of elements of the group
that contains half of the words of each length, and let `j` be such that at most every eighth longer
word starts with a word of length `j` in `Z` and does not lie in `Z` itself. Then the trace is not
extremal on the union of the relative commutants `(T 0)' ∩ T k` in the tower of words. -/
theorem not_isExtremalTraceOn_wordLevel
    (hu : ∀ γ, ∀ a ∈ A, (u γ : C) * a * star (u γ : C) ∈ A)
    (hA : ∀ a ∈ A, (∀ b ∈ A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : C))
    (hout : ∀ γ, γ ≠ 1 → ∀ y ∈ A,
      (∀ x ∈ A, x * y = y * ((u γ : C) * x * star (u γ : C))) → y = 0)
    (hφ1 : φ 1 = 1) (hφ : ∀ a b, φ (a * b) = φ (b * a))
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) {Z : Set G}
    (hhalf : ∀ k, 0 < k →
      2 * Nat.card {p : Fin k → Fin n // word g k (Function.extend Fin.val p 0) ∈ Z} = n ^ k)
    (hset : ∃ j, 0 < j ∧ ∀ k, j ≤ k → 8 * Nat.card {p : Fin k → Fin n //
      word g j (Function.extend Fin.val p 0) ∈ Z ∧ word g k (Function.extend Fin.val p 0) ∉ Z} ≤
        n ^ k) :
    ¬ IsExtremalTraceOn (JonesAmplification.ampTr TensorTower.tr φ)
      (⨆ k, relativeCommutant (wordLevel A (fun p => u (g p)) 0)
        (wordLevel A (fun p => u (g p)) k)) := by
  classical
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hmem := mem_relativeCommutant_wordLevel_iff (g := g) hu hA hout hφpos
  have htr : ∀ x : TensorTower n, JonesAmplification.ampTr TensorTower.tr φ (x ⊗ₜ[ℂ] (1 : C)) =
      TensorTower.tr x := fun x => by rw [JonesAmplification.ampTr_tmul, hφ1, mul_one]
  have htr' : ∀ k, 0 < k → TensorTower.tr (diagProj k fun s => word g k s ∈ Z) = 1 / 2 := by
    intro k hk
    have h := congrArg (Nat.cast (R := ℂ)) (hhalf k hk)
    rw [tr_diagProj, div_eq_div_iff (pow_ne_zero k hn) two_ne_zero, one_mul, mul_comm]
    exact_mod_cast h
  refine not_isExtremalTraceOn (isAlgebraicJonesTower_wordLevel (fun p a ha => ⟨hu _ a ha, ?_⟩)
    hφ1 hφ hφpos) (fun k => diagProj k (fun s => word g k s ∈ Z) ⊗ₜ[ℂ] (1 : C)) (fun k => ?_)
    (fun k => ⟨?_, ?_⟩) (fun k x hx => ?_) (fun k hk => (htr _).trans (htr' k hk)) ?_
  · have h := hu (g p)⁻¹ a ha
    rwa [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_star] at h
  · exact (hmem k _).2 ⟨_, fun p q h => by rw [of_not_not (mt (Matrix.diagonal_apply_ne _) h)], rfl⟩
  · rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      (isStarProjection_diagProj k _).1.eq]
  · rw [isSelfAdjoint_iff, TensorProduct.star_tmul, star_one,
      (isStarProjection_diagProj k _).2.star_eq]
  · obtain ⟨m, hm, rfl⟩ := (hmem k x).1 hx
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, diagProj,
      ← map_mul, ← map_mul]
    congr 2
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    by_cases h0 : m p q = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hm p q h0]
  · obtain ⟨j, hj, hset⟩ := hset
    refine ⟨j, hj, fun k hjk => ?_⟩
    have h1 : diagProj j (fun s => word g j s ∈ Z) = diagProj k fun s => word g j s ∈ Z :=
      diagProj_of_le hjk fun s t hst hs => word_congr g hst ▸ hs
    have h2 := congrArg TensorTower.tr (diagProj_eq_add k (fun s => word g j s ∈ Z)
      fun s => word g k s ∈ Z)
    rw [map_add, ← diagProj_mul, ← h1, htr' j hj, tr_diagProj] at h2
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, htr, ← sub_eq_iff_eq_add.2 h2]
    have h3 : (8 * Nat.card {p : Fin k → Fin n // word g j (Function.extend Fin.val p 0) ∈ Z ∧
        word g k (Function.extend Fin.val p 0) ∉ Z} : ℝ) ≤ n ^ k := by
      exact_mod_cast hset k hjk
    have h4 : (0 : ℝ) < n ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos n)) k
    have h5 := (div_le_iff₀ h4).2 (h3.trans_eq (one_mul _).symm)
    have h6 : ∀ N : ℕ, (1 / 2 - N / (n : ℂ) ^ k : ℂ) = ((1 / 2 - N / n ^ k : ℝ) : ℂ) :=
      fun N => by push_cast; rfl
    rw [h6, Complex.ofReal_re]
    rw [mul_div_assoc] at h5
    linarith

end Commutant

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
