import Canon.Lemmas.Subfactor.TowerWords
import Canon.FurtherNotions.StronglyAmenable.Witnesses.WordTower
import Canon.Subfactor.RelativeCommutant

/-!
# The relative commutants of the tower of words

Let the unitaries `W p = u (g p)` come from a homomorphism `u` of a group `G`, and let no `u γ` with
`γ ≠ 1` act on `A` as an inner automorphism. Then the relative commutant of the level `0` of the
tower of words in the level `k` is the algebra of the matrices of the first `k` tensor factors whose
entries vanish between configurations with different words in `G`.

## Main result

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.mem_relativeCommutant_wordLevel_iff`
-/

open scoped TensorProduct
open TensorTower Subfactor

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

variable {n : ℕ} [NeZero n] {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  {A : StarSubalgebra ℂ C}

/-- The configuration `p` of the sites below `k`, continued by zero. -/
def extend {k : ℕ} (p : Config n (Finset.range k)) (a : ℕ) : Fin n :=
  if h : a ∈ Finset.range k then p ⟨a, h⟩ else 0

/-- A configuration is recovered from its continuation. -/
theorem cut_extend {k : ℕ} (p : Config n (Finset.range k)) : cut k (extend p) = p :=
  funext fun a => dif_pos a.2

/-- Every element of a level is a combination of the matrix units with twisted coefficients. -/
theorem exists_eq_sum_of_mem_wordLevel {W : Fin n → unitary C} {k : ℕ} {x : TensorTower n ⊗[ℂ] C}
    (hx : x ∈ wordLevel A W k) :
    ∃ a : Config n (Finset.range k) × Config n (Finset.range k) → C, (∀ j, a j ∈ A) ∧
      x = ∑ j, of (Finset.range k) (Matrix.single j.1 j.2 (1 : ℂ)) ⊗ₜ[ℂ]
        (wordElem W k (extend j.1) * a j * star (wordElem W k (extend j.2))) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, t, a, ha, rfl⟩ := hx
    refine ⟨Pi.single (cut k s, cut k t) a, fun j => ?_, ?_⟩
    · by_cases hj : j = (cut k s, cut k t)
      · rw [hj, Pi.single_eq_same]
        exact ha
      · rw [Pi.single_eq_of_ne hj]
        exact zero_mem A
    · rw [Finset.sum_eq_single (cut k s, cut k t)]
      · rw [Pi.single_eq_same, wordElem_congr W (cut_extend (cut k s)),
          wordElem_congr W (cut_extend (cut k t))]
        rfl
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, mul_zero, zero_mul, TensorProduct.tmul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  | zero => exact ⟨0, fun _ => zero_mem A, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨a + b, fun j => add_mem (ha j) (hb j), ?_⟩
    simp only [Pi.add_apply, mul_add, add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib]
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨c • a, fun j => A.smul_mem (ha j) c, ?_⟩
    simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul,
      Finset.smul_sum]

omit [NeZero n] in
/-- The matrix unit of no site is the unit. -/
theorem seqUnit_zero (s t : ℕ → Fin n) : seqUnit 0 s t = 1 := by
  have h : ∀ p q : Config n (Finset.range 0), Matrix.single p q (1 : ℂ) = 1 := by
    intro p q
    ext i j
    have e : ∀ r r' : Config n (Finset.range 0), r = r' := fun r r' =>
      funext fun a => absurd a.2 (by simp)
    rw [Matrix.single_apply, if_pos ⟨e _ _, e _ _⟩, e i j, Matrix.one_apply_eq]
  rw [seqUnit, h, map_one]

/-- The level `0` consists of the elements `1 ⊗ a` with `a` in `A`. -/
theorem mem_wordLevel_zero_iff {W : Fin n → unitary C} {x : TensorTower n ⊗[ℂ] C} :
    x ∈ wordLevel A W 0 ↔ ∃ a ∈ A, x = (1 : TensorTower n) ⊗ₜ[ℂ] a := by
  have h1 : ∀ s, wordElem W 0 s = 1 := fun s => rfl
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, t, a, ha, rfl⟩ := hx
      exact ⟨a, ha, by rw [seqUnit_zero, h1, h1, one_mul, star_one, mul_one]⟩
    | zero => exact ⟨0, zero_mem A, by rw [TensorProduct.tmul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, by rw [TensorProduct.tmul_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨c • a, A.smul_mem ha c, by rw [TensorProduct.tmul_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨fun _ => 0, fun _ => 0, a, ha, by
      rw [seqUnit_zero, h1, one_mul, star_one, mul_one]⟩

section Commutant

variable {G : Type*} [Group G] {u : G →* unitary C} {g : Fin n → G} {φ : C →ₗ[ℂ] ℂ}

omit [NeZero n] [Algebra ℂ C] [StarModule ℂ C] in
/-- The words in the unitaries of a homomorphism are the unitaries of the words. -/
theorem wordElem_eq_map (u : G →* unitary C) (g : Fin n → G) (k : ℕ) (s : ℕ → Fin n) :
    wordElem (fun p => u (g p)) k s = (u (word g k s) : C) :=
  congrArg Subtype.val (map_word u g k s).symm

omit [NeZero n] [StarRing C] [StarModule ℂ C] in
/-- The element `m ⊗ 1` as a combination of the matrix units. -/
theorem of_tmul_one_eq_sum (S : Finset ℕ) (m : Loc n S) :
    of S m ⊗ₜ[ℂ] (1 : C) = ∑ j : Config n S × Config n S,
      of S (Matrix.single j.1 j.2 (1 : ℂ)) ⊗ₜ[ℂ] (m j.1 j.2 • (1 : C)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single m]
  rw [Fintype.sum_prod_type, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **The relative commutants of a diagonal inclusion.** Let the unitaries `u γ` normalise `A`, let
`A` have trivial centre, and let no `u γ`, `γ ≠ 1`, act on `A` as an inner automorphism. Then
`(T 0)' ∩ T k` consists of the elements `m ⊗ 1` where the entries of the matrix `m` of the sites
below `k` vanish between configurations with different words. -/
theorem mem_relativeCommutant_wordLevel_iff
    (hu : ∀ γ, ∀ a ∈ A, (u γ : C) * a * star (u γ : C) ∈ A)
    (hA : ∀ a ∈ A, (∀ b ∈ A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : C))
    (hout : ∀ γ, γ ≠ 1 → ∀ y ∈ A,
      (∀ x ∈ A, x * y = y * ((u γ : C) * x * star (u γ : C))) → y = 0)
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (k : ℕ)
    (x : TensorTower n ⊗[ℂ] C) :
    x ∈ relativeCommutant (wordLevel A (fun p => u (g p)) 0) (wordLevel A (fun p => u (g p)) k) ↔
      ∃ m : Loc n (Finset.range k),
        (∀ p q, m p q ≠ 0 → word g k (extend p) = word g k (extend q)) ∧
          x = of (Finset.range k) m ⊗ₜ[ℂ] (1 : C) := by
  have hcard : (0 : ℝ) < (Fintype.card (Config n (Finset.range k)) : ℝ)⁻¹ := by
    have : Nonempty (Config n (Finset.range k)) := ⟨fun _ => 0⟩
    exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  rw [Tower.mem_relativeCommutant_iff]
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨a, ha, rfl⟩ := exists_eq_sum_of_mem_wordLevel hx
    simp only [wordElem_eq_map] at hc ⊢
    -- every coefficient commutes with `A`
    have hcomm : ∀ j : Config n (Finset.range k) × Config n (Finset.range k), ∀ b ∈ A,
        b * ((u (word g k (extend j.1)) : C) * a j * star (u (word g k (extend j.2)) : C)) =
          (u (word g k (extend j.1)) : C) * a j * star (u (word g k (extend j.2)) : C) * b := by
      intro j b hb
      have h1 := hc _ (mem_wordLevel_zero_iff.2 ⟨b, hb, rfl⟩)
      rw [Finset.mul_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← TensorProduct.tmul_sub]
        at h1
      exact sub_eq_zero.1 (JonesAmplification.eq_zero_of_sum_tmul_eq_zero hcard
        (JonesAmplification.tr_star_of_single_mul_of_single (Finset.range k)) hφpos _ h1 j)
    have key : ∀ j : Config n (Finset.range k) × Config n (Finset.range k), ∃ c : ℂ,
        (u (word g k (extend j.1)) : C) * a j * star (u (word g k (extend j.2)) : C) =
          c • (1 : C) ∧ (c ≠ 0 → word g k (extend j.1) = word g k (extend j.2)) := by
      intro j
      by_cases hj : word g k (extend j.1) = word g k (extend j.2)
      · have hmem := hu (word g k (extend j.1)) _ (ha j)
        have hcj := hcomm j
        rw [← hj] at hcj ⊢
        obtain ⟨c, hc⟩ := hA _ hmem hcj
        exact ⟨c, hc, fun _ => rfl⟩
      · refine ⟨0, ?_, fun h => absurd rfl h⟩
        set γ := word g k (extend j.1)
        set δ := word g k (extend j.2)
        have hv : (u (γ * δ⁻¹) : C) = (u γ : C) * star (u δ : C) := by
          rw [map_mul, map_inv, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star]
        have hb : (u γ : C) * a j * star (u δ : C) =
            (u γ : C) * a j * star (u γ : C) * (u (γ * δ⁻¹) : C) := by
          rw [hv]
          simp only [mul_assoc]
          rw [← mul_assoc (star (u γ : C)), Unitary.star_mul_self_of_mem (u γ).2, one_mul]
        have hy : (u γ : C) * a j * star (u γ : C) = 0 := by
          refine hout (γ * δ⁻¹) (fun h => hj (mul_inv_eq_one.1 h)) _ (hu γ _ (ha j)) fun x hx => ?_
          have h1 := hcomm j x hx
          rw [hb] at h1
          calc x * ((u γ : C) * a j * star (u γ : C))
              = x * ((u γ : C) * a j * star (u γ : C) * (u (γ * δ⁻¹) : C)) *
                  star (u (γ * δ⁻¹) : C) := by
                rw [mul_assoc x, mul_assoc _ (u (γ * δ⁻¹) : C),
                  Unitary.mul_star_self_of_mem (u (γ * δ⁻¹)).2, mul_one]
            _ = _ := by
                rw [h1]
                simp only [mul_assoc]
        rw [hb, hy, zero_mul, zero_smul]
    choose c hc hcw using key
    refine ⟨Matrix.of fun p q => c (p, q), fun p q hpq => hcw (p, q) hpq, ?_⟩
    rw [of_tmul_one_eq_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hc j)
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, fun y hy => ?_⟩
    · rw [of_tmul_one_eq_sum]
      refine sum_mem fun j _ => ?_
      by_cases h0 : m j.1 j.2 = 0
      · rw [h0, zero_smul, TensorProduct.tmul_zero]
        exact zero_mem _
      · refine Submodule.subset_span ⟨extend j.1, extend j.2, m j.1 j.2 • 1,
          A.smul_mem (one_mem A) _, ?_⟩
        rw [wordElem_eq_map, wordElem_eq_map, hm _ _ h0, seqUnit, cut_extend, cut_extend,
          mul_smul_comm, mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem (u _).2]
    · obtain ⟨a, -, rfl⟩ := mem_wordLevel_zero_iff.1 hy
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, mul_one, one_mul]

end Commutant

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
