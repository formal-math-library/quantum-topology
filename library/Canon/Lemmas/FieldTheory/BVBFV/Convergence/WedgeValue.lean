/-
Values of wedge products of lists of forms: naturality, bounds and continuity.
-/
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Values of wedge products of lists of forms

For lists of forms of fixed degrees the value of the wedge product is given by a recursion over
permutations.  It follows that it is natural in the maps of the arguments, bounded where the
factors are bounded, and continuous in the forms and arguments.

* `BVBFV.wedgeValue_cons`: the recursion.
* `BVBFV.wedgeValue_map_congr`: naturality.
* `BVBFV.exists_wedgeValue_bound`: boundedness.
* `BVBFV.continuousOn_wedgeValue`: continuity.
-/

open Equiv

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The value of the empty product. -/
theorem wedgeValue_nil {N : ℕ} (w : Fin N → V) :
    wedgeValue ([] : List (HomForm V)) w = if N = 0 then 1 else 0 := by
  unfold wedgeValue
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [dif_pos (by rfl : degreeSum ([] : List (HomForm V)) = 0), if_pos rfl]
    rfl
  · rw [dif_neg (by simp [degreeSum]; omega), if_neg (by omega)]

/-- The value of a product with a first factor: a signed sum over permutations. -/
theorem wedgeValue_cons (a : HomForm V) (l : List (HomForm V)) {d N : ℕ} (hd : degreeSum l = d)
    (h : a.1 + d = N) (w : Fin N → V) :
    wedgeValue (a :: l) w = ((a.1.factorial : ℝ) * d.factorial)⁻¹ *
      ∑ σ : Perm (Fin (a.1 + d)), ((Perm.sign σ : ℤ) : ℝ) *
        (a.2 (w ∘ Fin.cast h ∘ σ ∘ Fin.castAdd d) *
          wedgeValue l (w ∘ Fin.cast h ∘ σ ∘ Fin.natAdd a.1)) := by
  subst hd h
  rw [wedgeValue, dif_pos (by rfl : degreeSum (a :: l) = a.1 + degreeSum l)]
  refine (Manifold.WedgeAlgebra.wedgeAt_apply a.2 (wedgeList l) _).trans ?_
  simp [Manifold.WedgeAlgebra.altSum, wedgeValue, Function.comp_def, mul_comm]
  left
  rfl

/-- The value of a product on a number of vectors different from the degree is zero. -/
theorem wedgeValue_of_degree_ne (l : List (HomForm V)) {N : ℕ} (h : degreeSum l ≠ N) (w : Fin N → V) :
    wedgeValue l w = 0 :=
  dif_neg h

/-- The value of a product on a fixed number of vectors is an alternating map of these. -/
theorem exists_alternatingMap_eq_wedgeValue (l : List (HomForm V)) (N : ℕ) :
    ∃ Ω : V [⋀^Fin N]→ₗ[ℝ] ℝ, ∀ w, Ω w = wedgeValue l w := by
  by_cases h : degreeSum l = N
  · subst h
    exact ⟨(wedgeList l).toAlternatingMap, fun w => by simp [wedgeValue]⟩
  · exact ⟨0, fun w => (wedgeValue_of_degree_ne l h w).symm⟩

/-- The degree of a list of forms given by a map. -/
theorem degreeSum_map {J : Type*} (L : List J) (q : J → ℕ) (a : ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ) :
    degreeSum (L.map fun i => (⟨q i, a i⟩ : HomForm V)) = (L.map q).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [degreeSum, ih]

/-- Products of factors with equal values on corresponding vectors have equal values. -/
theorem wedgeValue_map_congr {J : Type*} (L : List J) (q : J → ℕ)
    (a : ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ) (b : ∀ i, W [⋀^Fin (q i)]→L[ℝ] ℝ) (A : U → V) (B : U → W)
    (h : ∀ i ∈ L, ∀ u : Fin (q i) → U, a i (A ∘ u) = b i (B ∘ u)) {N : ℕ} (w : Fin N → U) :
    wedgeValue (L.map fun i => (⟨q i, a i⟩ : HomForm V)) (A ∘ w) =
      wedgeValue (L.map fun i => (⟨q i, b i⟩ : HomForm W)) (B ∘ w) := by
  induction L generalizing N with
  | nil => rw [List.map_nil, List.map_nil, wedgeValue_nil, wedgeValue_nil]
  | cons i L ih =>
    rw [List.map_cons, List.map_cons]
    by_cases hN : q i + (L.map q).sum = N
    · rw [wedgeValue_cons _ _ (degreeSum_map L q a) hN,
        wedgeValue_cons _ _ (degreeSum_map L q b) hN]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
      simp only [Function.comp_assoc]
      rw [h i (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem i hj))]
    · rw [wedgeValue_of_degree_ne _ (by rw [degreeSum, degreeSum_map]; exact hN),
        wedgeValue_of_degree_ne _ (by rw [degreeSum, degreeSum_map]; exact hN)]

/-- The value of a product of factors bounded on a set of vectors is bounded on this set. -/
theorem exists_wedgeValue_bound {J : Type*} (L : List J) (q : J → ℕ) (R : ℝ) (hR : 0 ≤ R)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set V) (a : ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ),
      (∀ i ∈ L, ∀ u : Fin (q i) → V, (∀ j, u j ∈ S) → |a i u| ≤ R) →
      ∀ w : Fin N → V, (∀ j, w j ∈ S) →
        |wedgeValue (L.map fun i => (⟨q i, a i⟩ : HomForm V)) w| ≤ C := by
  induction L generalizing N with
  | nil =>
    refine ⟨1, zero_le_one, fun S a _ w _ => ?_⟩
    rw [List.map_nil, wedgeValue_nil]
    split <;> simp
  | cons i L ih =>
    obtain ⟨C, hC0, hC⟩ := ih (L.map q).sum
    refine ⟨(((q i).factorial : ℝ) * ((L.map q).sum).factorial)⁻¹ *
      ∑ _σ : Perm (Fin (q i + (L.map q).sum)), R * C,
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg hR hC0),
      fun S a ha w hw => ?_⟩
    rw [List.map_cons]
    by_cases hN : q i + (L.map q).sum = N
    · rw [wedgeValue_cons _ _ (degreeSum_map L q a) hN, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ => ?_)) (by positivity)
      have hσ : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hσ, one_mul, abs_mul]
      exact mul_le_mul (ha i (List.mem_cons_self ..) _ fun j => hw _)
        (hC S a (fun j hj => ha j (List.mem_cons_of_mem i hj)) _ fun j => hw _) (abs_nonneg _) hR
    · rw [wedgeValue_of_degree_ne _ (by rw [degreeSum, degreeSum_map]; exact hN), abs_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg hR hC0)

/-- The value of a product is continuous in continuously varying factors and vectors. -/
theorem continuousOn_wedgeValue {X : Type*} [TopologicalSpace X] {s : Set X} {J : Type*}
    (L : List J) (q : J → ℕ) (a : X → ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ)
    (ha : ∀ i ∈ L, ContinuousOn (fun x => a x i) s) {N : ℕ} (w : X → Fin N → V)
    (hw : ContinuousOn w s) :
    ContinuousOn (fun x => wedgeValue (L.map fun i => (⟨q i, a x i⟩ : HomForm V)) (w x)) s := by
  induction L generalizing N with
  | nil =>
    simp only [List.map_nil, wedgeValue_nil]
    exact continuousOn_const
  | cons i L ih =>
    simp only [List.map_cons]
    by_cases hN : q i + (L.map q).sum = N
    · have hterm : ∀ σ : Perm (Fin (q i + (L.map q).sum)), ContinuousOn (fun x =>
          a x i (w x ∘ Fin.cast hN ∘ σ ∘ Fin.castAdd (L.map q).sum) *
            wedgeValue (L.map fun j => (⟨q j, a x j⟩ : HomForm V))
              (w x ∘ Fin.cast hN ∘ σ ∘ Fin.natAdd (q i))) s := by
        intro σ
        have hu : ContinuousOn (fun x => w x ∘ Fin.cast hN ∘ σ ∘ Fin.castAdd (L.map q).sum) s :=
          continuousOn_pi.2 fun j => continuousOn_pi.1 hw _
        exact (continuous_eval.comp_continuousOn ((ha i (List.mem_cons_self ..)).prodMk hu)).mul
          (ih (fun j hj => ha j (List.mem_cons_of_mem i hj)) _
            (continuousOn_pi.2 fun j => continuousOn_pi.1 hw _))
      have hsum : ContinuousOn (fun x => (((q i).factorial : ℝ) * (L.map q).sum.factorial)⁻¹ *
          ∑ σ : Perm (Fin (q i + (L.map q).sum)), ((Perm.sign σ : ℤ) : ℝ) *
            (a x i (w x ∘ Fin.cast hN ∘ σ ∘ Fin.castAdd (L.map q).sum) *
              wedgeValue (L.map fun j => (⟨q j, a x j⟩ : HomForm V))
                (w x ∘ Fin.cast hN ∘ σ ∘ Fin.natAdd (q i)))) s :=
        continuousOn_const.mul (continuousOn_finsetSum _ fun σ _ =>
          continuousOn_const.mul (hterm σ))
      exact hsum.congr fun x _ => wedgeValue_cons (⟨q i, a x i⟩ : HomForm V)
        (L.map fun j => ⟨q j, a x j⟩) (degreeSum_map L q (a x)) hN (w x)
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ => ?_
      exact wedgeValue_of_degree_ne _ (by rw [degreeSum, degreeSum_map]; exact hN) _

end BVBFV
