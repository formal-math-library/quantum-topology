/-
Tests for the exponential expansion and the expansions of tangential automorphisms.
-/
import Canon.GoldmanTuraev.Homomorphic
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.ExponentialExpansion
import Canon.Lemmas.GoldmanTuraev.Assembly.Operations
import Canon.Lemmas.GoldmanTuraev.TwoHoles
import Canon.Lemmas.FurtherTheorems.GoldmanTuraev.Expansions
import Canon.FurtherTheorems.GoldmanTuraev.Expansions

/-!
# Tests for the exponential expansion and the expansions of tangential automorphisms

* The exponential expansion is the homomorphism with `γᵢ ↦ e^{xᵢ}`.  Its values are exponentials of
  Lie series, the outer circle goes to `e^{x₁} ⋯ e^{xₙ}`, and for two or more holes it is not
  special.
* The automorphism `F` carries `θ_F` to the exponential expansion, and `θ_F` determines the action
  of `F` on series.  The values for `F = exp (x₂, 0)` are written out.
* The expansions `θ_F` are group-like, and they are all the tangential ones, those that send `γᵢ` to
  a conjugate of `e^{xᵢ}`.  The special ones among them are those of the solutions of the first
  equation of the Kashiwara–Vergne problem, and the solutions of both give homomorphic ones.
-/

noncomputable section

namespace FurtherTheorems.GoldmanTuraev.ExpansionsSanity

open KV GradedCompletion _root_.GoldmanTuraev

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

omit [CharZero K] in
/-- The letters have no constant term. -/
theorem coeff_nil_gen {m : ℕ} (i : Fin m) : Ass.coeff [] (Ass.gen i : Ass K (Fin m)) = 0 := by
  simp [Ass.coeff_gen]

/-- Tangential automorphisms commute with the exponential of a letter. -/
theorem tanExp_exp_gen (u : Fin n → Ass K (Fin n)) (i : Fin n) :
    tanExp u (exp (Ass.gen i)) = exp (tanExp u (Ass.gen i)) :=
  (isFilteredAlgHom_tanExp u).map_exp (coeff_nil_gen i)

/-- Tangential automorphisms commute with the logarithm of the exponential of a letter. -/
theorem log_tanExp_exp_gen (u : Fin n → Ass K (Fin n)) (i : Fin n) :
    log (tanExp u (exp (Ass.gen i))) = tanExp u (Ass.gen i) := by
  rw [tanExp_exp_gen, log_exp (Ass.component_zero_eq_zero_iff.2
    ((isFilteredAlgHom_tanExp u).coeff_nil (coeff_nil_gen i)))]

/-- The exponential of a conjugate of a letter. -/
theorem exp_conj_gen {v : Ass K (Fin n)} (hv : Ass.coeff [] v = 0) (i : Fin n) :
    exp (exp v * Ass.gen i * exp (-v)) = exp v * exp (Ass.gen i) * exp (-v) := by
  have h := (Ass.isFilteredAlgHom_conj (Ass.exp_mul_exp_neg hv)
    (Ass.exp_neg_mul_exp hv)).map_exp (coeff_nil_gen i)
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← mul_assoc] using h.symm

/-! ### The exponential expansion -/

/-- Characterisation: the exponential expansion is the homomorphism with `γᵢ ↦ e^{xᵢ}`. -/
theorem eq_exponentialExpansion_iff (hγ : P.IsStandardSystem γ) (θ : P.Pi →* Ass K (Fin n)) :
    θ = exponentialExpansion K hγ ↔ ∀ i, θ (γ i) = exp (Ass.gen i) := by
  refine ⟨?_, fun h => hom_ext hγ fun i => (h i).trans (exponentialExpansion_apply hγ i).symm⟩
  rintro rfl i
  exact exponentialExpansion_apply hγ i

/-- Value: the outer circle goes to `e^{x₁} ⋯ e^{xₙ}`. -/
theorem exponentialExpansion_outerLoop (hγ : P.IsStandardSystem γ) :
    exponentialExpansion K hγ P.outerLoop = (List.ofFn fun i => exp (Ass.gen i)).prod := by
  rw [← hγ.2.2, map_list_prod, List.map_ofFn]
  exact congrArg (fun l => (List.ofFn l).prod) (funext (exponentialExpansion_apply hγ))

/-- Property: the values are exponentials of Lie series. -/
theorem exists_exp_eq_exponentialExpansion (hγ : P.IsStandardSystem γ) (α : P.Pi) :
    ∃ v ∈ lie K (Fin n), exponentialExpansion K hγ α = exp v := by
  obtain ⟨θ, h, hθ⟩ := FurtherTheory.exists_exponentialExpansion K hγ
  rw [← (eq_exponentialExpansion_iff hγ θ).2 hθ]
  exact h α

/-- Example: on a disc with two holes the values of the exponential expansion at the two products of
the loops are different. -/
theorem exponentialExpansion_twoHoles :
    ∃ (γ : Fin 2 → TwoHoles.twoHoles.Pi) (hγ : TwoHoles.twoHoles.IsStandardSystem γ),
      Ass.coeff [0, 1] (exponentialExpansion ℚ hγ (γ 0 * γ 1)) = 1 ∧
        Ass.coeff [0, 1] (exponentialExpansion ℚ hγ (γ 1 * γ 0)) = 0 := by
  obtain ⟨γ, hγ⟩ := TwoHoles.twoHoles.exists_isStandardSystem
  refine ⟨γ, hγ, ?_, ?_⟩ <;>
  · rw [map_mul, exponentialExpansion_apply, exponentialExpansion_apply]
    simp [Ass.coeff_mul, Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen, sq]

/-! ### The expansions of tangential automorphisms -/

/-- Characterisation: the automorphism `F` carries `θ_F` to the exponential expansion. -/
theorem eq_tangentialExpansion_iff (hγ : P.IsStandardSystem γ) (u : ↥(tangentialDerivations K n))
    (θ : P.Pi →* Ass K (Fin n)) :
    θ = tangentialExpansion hγ u ↔ ∀ α, tanExp u.1 (θ α) = exponentialExpansion K hγ α := by
  constructor
  · rintro rfl α
    exact LinearMap.congr_fun (tanExp_mul_tanExp_neg u.1) _
  · refine fun h => MonoidHom.ext fun α => ?_
    change _ = tanExp (-u.1) (exponentialExpansion K hγ α)
    rw [← h α]
    exact (LinearMap.congr_fun (tanExp_neg_mul_tanExp u.1) _).symm

/-- Value: for two holes and `F = exp (x₂, 0)`, with `F(x₁) = e^{-x₂} x₁ e^{x₂}` and `F(x₂) = x₂`,
the first loop goes to `e^{x₂} e^{x₁} e^{-x₂}` and the second to `e^{x₂}`. -/
theorem tangentialExpansion_conj {P : PlanarSurface 2} {γ : Fin 2 → P.Pi}
    (hγ : P.IsStandardSystem γ) (u : ↥(tangentialDerivations K 2)) (hu : u.1 = ![Ass.gen 1, 0]) :
    tangentialExpansion hγ u (γ 0) =
        exp (Ass.gen 1) * exp (Ass.gen 0) * exp (-Ass.gen 1 : Ass K (Fin 2)) ∧
      tangentialExpansion hγ u (γ 1) = exp (Ass.gen 1) := by
  have h1 : tanExp (-u.1) (Ass.gen 1) = Ass.gen 1 :=
    tanExp_apply_of_tupleDer_eq_zero _ (by simp [tupleDer_gen, hu])
  have h2 : tanExp (-u.1) (Ass.gen 0) = exp (- -Ass.gen 1) * Ass.gen 0 * exp (-Ass.gen 1) :=
    tanExp_apply_eq_conj _ (by simp [coeff_nil_gen]) (by simp [tupleDer_gen, hu])
      (by simp [tupleDer_gen, hu])
  constructor
  · rw [tangentialExpansion_apply, tanExp_exp_gen, h2, neg_neg, exp_conj_gen (coeff_nil_gen 1)]
  · rw [tangentialExpansion_apply, tanExp_exp_gen, h1]

/-- Property: the expansion determines the action of `F` on series. -/
theorem tangentialExpansion_eq_iff (hγ : P.IsStandardSystem γ)
    (u u' : ↥(tangentialDerivations K n)) :
    tangentialExpansion hγ u = tangentialExpansion hγ u' ↔ tanExp u.1 = tanExp u'.1 := by
  constructor
  · intro h
    have h1 : tanExp (-u.1) = tanExp (-u'.1) :=
      (isFilteredAlgHom_tanExp _).ext_gen (isFilteredAlgHom_tanExp _) fun i => by
        rw [← log_tanExp_exp_gen, ← log_tanExp_exp_gen, ← tangentialExpansion_apply hγ,
          ← tangentialExpansion_apply hγ, h]
    calc tanExp u.1 = tanExp u.1 * (tanExp (-u'.1) * tanExp u'.1) := by
          rw [tanExp_neg_mul_tanExp, mul_one]
      _ = tanExp u'.1 := by rw [← h1, ← mul_assoc, tanExp_mul_tanExp_neg, one_mul]
  · refine fun h => (eq_tangentialExpansion_iff hγ u' _).2 fun α => ?_
    rw [← h]
    exact (eq_tangentialExpansion_iff hγ u _).1 rfl α

/-- Property: the expansions `θ_F` are the tangential ones, in which every loop `γᵢ` goes to a
conjugate of `e^{xᵢ}` by the exponential of a Lie series. -/
theorem exists_eq_tangentialExpansion_iff (hγ : P.IsStandardSystem γ) (θ : P.Pi →* Ass K (Fin n)) :
    (∃ u : ↥(tangentialDerivations K n), θ = tangentialExpansion hγ u) ↔
      ∀ i, ∃ v ∈ lie K (Fin n), θ (γ i) = exp v * exp (Ass.gen i) * exp (-v) := by
  constructor
  · rintro ⟨u, rfl⟩ i
    rw [tangentialExpansion_apply]
    exact exists_tanExp_exp_gen_eq_exp_conj
      (fun j => neg_mem (mem_tangentialDerivations_iff.1 u.2 j)) i
  · intro h
    choose v hv hθ using h
    obtain ⟨a, ha, hav⟩ := exists_tanExp_gen_eq_exp_conj v hv
    refine ⟨⟨-a, mem_tangentialDerivations_iff.2 fun i => neg_mem (ha i)⟩, hom_ext hγ fun i => ?_⟩
    rw [tangentialExpansion_apply, neg_neg, tanExp_exp_gen, hav,
      exp_conj_gen (coeff_nil_of_mem_lie (hv i)), hθ]

/-- Property: all these expansions are group-like. -/
theorem isGroupLikeExpansion_tangentialExpansion (hγ : P.IsStandardSystem γ)
    (u : ↥(tangentialDerivations K n)) : IsGroupLikeExpansion γ (tangentialExpansion hγ u) := by
  have hexp : ∀ α, ∃ v ∈ lie K (Fin n), tangentialExpansion hγ u α = exp v := fun α => by
    obtain ⟨v, hv, h⟩ := exists_exp_eq_exponentialExpansion (K := K) hγ α
    refine ⟨tanExp (-u.1) v,
      tanExp_mem_lie (fun i => neg_mem (mem_tangentialDerivations_iff.1 u.2 i)) hv, ?_⟩
    rw [← (isFilteredAlgHom_tanExp (-u.1)).map_exp (coeff_nil_of_mem_lie hv), ← h]
    rfl
  exact ⟨hexp, hγ, coeff_singleton_apply_lift hexp
    ((exists_eq_tangentialExpansion_iff hγ _).1 ⟨u, rfl⟩)⟩

/-- Property: the expansion `θ_F` is special exactly when `F` satisfies the first equation of the
Kashiwara–Vergne problem. -/
theorem isSpecialExpansion_tangentialExpansion_iff (hγ : P.IsStandardSystem γ)
    (u : ↥(tangentialDerivations K n)) : IsSpecialExpansion γ (tangentialExpansion hγ u) ↔
      tanExp u.1 (∑ i, Ass.gen i) = bchList n := by
  refine ⟨fun h => tanExp_sum_eq_bchList_of_fits h fun i => ?_, fun h => ?_⟩
  · rw [tangentialExpansion_apply, log_tanExp_exp_gen]
  · obtain ⟨θ, hθ, hv, -⟩ := exists_isSpecialExpansion_tanExp hγ
      (mem_tangentialDerivations_iff.1 u.2) h
    rwa [← hom_ext hγ fun i => (hv i).trans (tangentialExpansion_apply hγ u i).symm]

/-- Property: a solution of the Kashiwara–Vergne problem gives a homomorphic expansion. -/
theorem isHomomorphicExpansion_tangentialExpansion (hγ : P.IsStandardSystem γ)
    {u : ↥(tangentialDerivations K n)} (hu : IsKVSolution u.1) :
    IsHomomorphicExpansion γ (tangentialExpansion hγ u) :=
  ((isSpecialExpansion_tangentialExpansion_iff hγ u).2 hu.2.1).isHomomorphic
    (mem_tangentialDerivations_iff.1 u.2)
    (fun i => by rw [tangentialExpansion_apply, log_tanExp_exp_gen]) hu.2.2

/-- Property: for two or more holes the exponential expansion is not special, since
`e^{x₁} ⋯ e^{xₙ}` is not `e^{x₁ + ⋯ + xₙ}`. -/
theorem isSpecialExpansion_exponentialExpansion_iff (hγ : P.IsStandardSystem γ) :
    IsSpecialExpansion γ (exponentialExpansion K hγ) ↔ n ≤ 1 := by
  have h0 : (0 : Fin n → Ass K (Fin n)) ∈ tangentialDerivations K n :=
    mem_tangentialDerivations_iff.2 fun _ => zero_mem _
  have h1 : exponentialExpansion K hγ = tangentialExpansion hγ ⟨0, h0⟩ :=
    (eq_tangentialExpansion_iff hγ _ _).2 fun α => by rw [tanExp_zero, Module.End.one_apply]
  rw [h1, isSpecialExpansion_tangentialExpansion_iff, tanExp_zero, Module.End.one_apply]
  constructor
  · intro h
    by_contra hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 hn)
    have h2 : exp (∑ i, Ass.gen i) =
        (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin (m + 2)))).prod := by
      rw [h]
      exact exp_log (component_zero_tailProd 0)
    let b : Fin (m + 2) → Ass K (Fin 2) := Fin.cons (Ass.gen 0) (Fin.cons (Ass.gen 1) 0)
    have hb : ∀ i, Ass.coeff [] (b i) = 0 :=
      Fin.cases (coeff_nil_gen 0) (Fin.cases (coeff_nil_gen 1) fun i => map_zero _)
    have hT := Ass.isFilteredAlgHom_subst b
    have h3 : exp (∑ i, b i) = (List.ofFn fun i => exp (b i)).prod := by
      have h4 := congrArg (Ass.subst b) h2
      rw [hT.map_exp (by simp [coeff_nil_gen]), map_sum, map_list_prod_of_isFilteredAlgHom hT,
        List.map_ofFn] at h4
      simp only [Ass.subst_gen_of_coeff_nil (hb _)] at h4
      rw [h4]
      refine congrArg _ (congrArg _ (funext fun i => ?_))
      rw [Function.comp_apply, hT.map_exp (coeff_nil_gen i), Ass.subst_gen_of_coeff_nil (hb i)]
    have h5 := congrArg (Ass.coeff [1, 0]) h3
    simp [Fin.sum_univ_succ, List.ofFn_succ, b, exp_zero, Ass.coeff_mul, Ass.coeff_exp,
      Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen] at h5
    simp [pow_two, Ass.coeff_mul, Finset.sum_range_succ, Ass.coeff_gen] at h5
  · intro hn
    interval_cases n
    · simp [bchList, log_one]
    · simp [bchList, log_exp (Ass.component_zero_eq_zero_iff.2 (coeff_nil_gen _))]

end FurtherTheorems.GoldmanTuraev.ExpansionsSanity

end
