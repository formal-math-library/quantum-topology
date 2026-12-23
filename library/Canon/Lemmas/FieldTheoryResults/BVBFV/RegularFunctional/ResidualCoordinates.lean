/-
Formal functions expanded in the residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Permutations
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor

/-!
# Expansion in the residual coordinates

In each degree in the residual fields a formal function of residual and boundary fields is a finite
sum of products: monomials in the residual coordinates times functions of the boundary fields.

## Main result

* `FieldTheoryResults.BVBFV.exists_residual_expansion`: the expansion.
-/

open scoped Manifold ContDiff Nat
open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ} {j : ℕ}

open scoped Classical in
/-- The residual coordinate `i`. -/
private def coordinate (i : Bool × ι × ρ) : List (compositeSpace n N ι ρ aPart deg).Point → ℂ
  | [⟨Sum.inl i', t⟩] => if i = i' then ((show ℝ from t : ℝ) : ℂ) else 0
  | _ => 0

private theorem coordinate_of_length_ne (i : Bool × ι × ρ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (hl : l.length ≠ 1) :
    coordinate i l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd rfl hl
  · obtain ⟨i | i, a⟩ := x <;> rfl

private theorem coordinate_mem (i : Bool × ι × ρ) :
    coordinate i ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ := by
  refine mem_formalFunctionals_of_length (coordinate_of_length_ne i) (fun i' v v' => ?_)
    fun i' c v => ?_
  · obtain i' | i' := i'
    · by_cases h : i = i'
      · simp only [coordinate, h, if_true]
        exact Complex.ofReal_add _ _
      · simp [coordinate, h]
    · exact (add_zero _).symm
  · obtain i' | i' := i'
    · by_cases h : i = i'
      · simp only [coordinate, h, if_true]
        exact (Complex.ofReal_mul _ _).trans (Complex.real_smul).symm
      · simp [coordinate, h]
    · exact (smul_zero _).symm

/-- A product of coordinates is a formal function on lists of its length. -/
private theorem singlesProduct_mem : ∀ {j : ℕ} (μ : Fin j → Bool × ι × ρ),
    singlesProduct (fun a => coordinate (μ a)) ∈
        formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ ∧
      ∀ l : List (compositeSpace n N ι ρ aPart deg).Point, l.length ≠ j →
        singlesProduct (fun a => coordinate (μ a)) l = 0
  | 0, _ => ⟨one_mem, fun _ hl => if_neg hl⟩
  | j + 1, μ => by
    have h := singlesProduct_mem fun a => μ a.succ
    rw [singlesProduct, List.ofFn_succ, List.foldr_cons]
    exact ⟨mul_mem (coordinate_mem _) h.1, fun l hl =>
      mul_eq_zero_of_length (coordinate_of_length_ne _) h.2 l (by omega)⟩

/-- A formal function on residual vectors is its value on unit vectors times their lengths. -/
private theorem apply_residual (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    ∀ {j : ℕ} (r : Fin j → (Bool × ι × ρ) × ℝ),
      ∀ F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ,
        F (List.ofFn (fun a => residualVariable (r a)) ++ l) = (∏ a, ((r a).2 : ℂ)) *
          F (List.ofFn (fun a => residualVariable ((r a).1, (1 : ℝ))) ++ l)
  | 0, _, F, _ => by simp
  | j + 1, r, F, hF => by
    have h := apply_residual l (fun a => r a.succ) _
      (insertion_mem hF (residualVariable ((r 0).1, (1 : ℝ))))
    have h1 := hF.2.1 [] (List.ofFn (fun a => residualVariable (r a.succ)) ++ l) (Sum.inl (r 0).1)
      (r 0).2 (1 : ℝ)
    rw [List.ofFn_succ, List.ofFn_succ, Fin.prod_univ_succ, mul_assoc]
    refine Eq.trans ?_ (congrArg (((r 0).2 : ℂ) * ·) h)
    exact (congrArg (fun t : ℝ => F (residualVariable ((r 0).1, t) ::
      (List.ofFn (fun a => residualVariable (r a.succ)) ++ l))) (mul_one _).symm).trans
        (h1.trans Complex.real_smul)

/-- **Expansion in the residual coordinates**: the value of a formal function on `j` residual
vectors followed by other variables is a combination of its values on lists `s μ` of unit vectors
followed by these variables.  The coefficients `E μ` are products of residual coordinates, the same
for all formal functions. -/
theorem exists_residual_expansion [Finite ι] [Finite ρ] (j : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (E : M → List (compositeSpace n N ι ρ aPart deg).Point → ℂ)
      (s : M → List (Bool × ι × ρ)),
      (∀ μ, E μ ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ ∧
        (∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E μ l = 0) ∧ (s μ).length = j ∧
          ∀ l, l.length ≠ j → E μ l = 0) ∧
      ∀ F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ,
        ∀ (r : List ((Bool × ι × ρ) × ℝ)) (l : List (compositeSpace n N ι ρ aPart deg).Point),
          r.length = j → F (r.map residualVariable ++ l) =
            ∑ μ, E μ (r.map residualVariable) *
              F ((s μ).map (fun i => residualVariable (i, (1 : ℝ))) ++ l) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ρ
  refine ⟨Fin j → Bool × ι × ρ, inferInstance, fun μ l =>
    (j ! : ℂ)⁻¹ * singlesProduct (fun a => coordinate (μ a)) l, List.ofFn, fun μ =>
      ⟨Submodule.smul_mem _ (j ! : ℂ)⁻¹ (singlesProduct_mem μ).1,
        fun l hl => mul_eq_zero_of_right _ ?_, List.length_ofFn,
        fun l hl => mul_eq_zero_of_right _ ((singlesProduct_mem μ).2 l hl)⟩, fun F hF r l hr => ?_⟩
  · by_cases hj : l.length = j
    · obtain ⟨⟨k, v⟩, rfl⟩ := List.equivSigmaTuple.symm.surjective l
      obtain rfl : k = j := (List.length_ofFn (f := v)).symm.trans hj
      obtain ⟨x, hx, hx'⟩ := hl
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
      refine (singlesProduct_ofFn _ (fun a => coordinate_of_length_ne _) v).trans
        (Finset.sum_eq_zero fun π _ => mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_univ a) ?_))
      change CompositeIndex.block? (v a).1 ≠ none at hx'
      generalize v a = x at hx'
      obtain ⟨i | c, t⟩ := x
      exacts [absurd rfl hx', rfl]
    · exact (singlesProduct_mem μ).2 l hj
  · obtain ⟨⟨k, r⟩, rfl⟩ := List.equivSigmaTuple.symm.surjective r
    obtain rfl : k = j := (List.length_ofFn (f := r)).symm.trans hr
    let u (μ : Fin k → Bool × ι × ρ) : ℂ :=
      F (List.ofFn (fun a => residualVariable (μ a, (1 : ℝ))) ++ l)
    let x (a : Fin k) : (compositeSpace n N ι ρ aPart deg).Point := residualVariable (r a)
    let σ (π : Equiv.Perm (Fin k)) : ℂ := (((permutationExponent π fun a =>
      (compositeSpace n N ι ρ aPart deg).degree (x a).1).negOnePow : ℤˣ) : ℤ)
    have h1 (π : Equiv.Perm (Fin k)) : ∑ μ, (∏ a, coordinate (μ (π a)) [x a]) * u μ =
        (∏ a, ((r a).2 : ℂ)) * u fun a => (r (π.symm a)).1 := by
      refine (Finset.sum_eq_single (fun a => (r (π.symm a)).1) (fun μ _ hμ => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_
      · obtain ⟨a, ha⟩ := Function.ne_iff.1 hμ
        refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (π.symm a)) (if_neg ?_)) _
        rwa [π.apply_symm_apply]
      · exact congrArg (· * _) (Finset.prod_congr rfl fun a _ => if_pos (by simp))
    have h2 (π : Equiv.Perm (Fin k)) :
        u (fun a => (r a).1) = σ π * u fun a => (r (π.symm a)).1 :=
      apply_ofFn_eq_permutation (fun m => F (m ++ l)) (fun pre post y z => by
        simpa only [List.append_assoc, List.cons_append] using hF.2.2 pre (post ++ l) y z)
          (fun a => residualVariable ((r a).1, (1 : ℝ))) π
    calc F ((List.ofFn r).map residualVariable ++ l)
      _ = (∏ a, ((r a).2 : ℂ)) * u fun a => (r a).1 := by
        rw [List.map_ofFn]
        exact apply_residual l r F hF
      _ = (k ! : ℂ)⁻¹ * ∑ π, σ π * ∑ μ, (∏ a, coordinate (μ (π a)) [x a]) * u μ := by
        simp only [h1, mul_left_comm (σ _), ← h2]
        simp [Fintype.card_perm, Nat.factorial_ne_zero]
      _ = ∑ μ, (k ! : ℂ)⁻¹ * singlesProduct (fun a => coordinate (μ a)) (List.ofFn x) * u μ := by
        simp only [singlesProduct_ofFn _ fun a => coordinate_of_length_ne _, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [σ, mul_assoc]
      _ = _ := Finset.sum_congr rfl fun μ _ => by
        change _ = _ * singlesProduct _ ((List.ofFn r).map residualVariable) *
          F ((List.ofFn μ).map _ ++ l)
        rw [List.map_ofFn, List.map_ofFn]
        rfl

end FieldTheoryResults.BVBFV
