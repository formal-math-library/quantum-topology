/-
A group-like associator with rational coefficients.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.StrandChord.EvenAssociatorExists
import Canon.Lemmas.FiniteTypeFoundations.Associator.CoproductDescent

/-!
# A group-like associator over the rational numbers

A group-like associator below degree `n` agrees below degree `n` with the twist of a given
group-like associator by exponentials of primitive elements, so with a group-like associator.
Applying a linear form `ℂ → ℚ` with value `1` at `1` to the coefficients of the latter gives a
group-like associator over `ℚ` one degree further, and the limit is a group-like associator.

## Main statements

* `FiniteTypeFoundations.exists_isComulSquare_sub_mem_degreeGE`
* `FiniteTypeFoundations.exists_isAssociator_isGroupLike_rat`
-/

open scoped TensorProduct

namespace FiniteTypeFoundations

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A symmetric primitive element of positive degree that vanishes on deleting a strand gives an
element `1 - g + ⋯` that may twist group-like associators. -/
theorem exists_primitive_twist {n : ℕ} (hn : 1 ≤ n) (g : ChordAlgebra R (Fin 2))
    (hg : g ∈ ChordAlgebra.degreePart R (Fin 2) n)
    (hp : ChordAlgebra.comul R (Fin 2) g = g ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g)
    (hsym : ChordAlgebra.pull R (fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a)) g = g)
    (hdel : ∀ i : Fin 2, ChordAlgebra.pull R (fun a => some (i.succAbove a)) g = 0) :
    ∃ G : (CompletedChordAlgebra R (Fin 2))ˣ, IsComulSquare R G.val ∧
      permute R (Equiv.swap 0 1) G.val = G.val ∧ (∀ i : Fin 2, delete R i G.val = 1) ∧
      component (ChordAlgebra.degreePart R (Fin 2)) 0 G.val = 1 ∧
      G.val - 1 ∈ degreeGE (ChordAlgebra.degreePart R (Fin 2)) n ∧
      component (ChordAlgebra.degreePart R (Fin 2)) n (G.val - 1) = -g := by
  obtain ⟨x, hxc, hxm⟩ : ∃ x : CompletedChordAlgebra R (Fin 2),
      (∀ d, component (ChordAlgebra.degreePart R (Fin 2)) d x = if d = n then -g else 0) ∧
        x ∈ degreeGE (ChordAlgebra.degreePart R (Fin 2)) n :=
    ⟨ofHomogeneous (ChordAlgebra.degreePart R (Fin 2)) n ⟨-g, neg_mem hg⟩,
      fun d => component_ofHomogeneous _ _ _, ofHomogeneous_mem_degreeGE _ _⟩
  have hx0 : component (ChordAlgebra.degreePart R (Fin 2)) 0 x = 0 := by
    rw [hxc, if_neg (by omega)]
  let G : (CompletedChordAlgebra R (Fin 2))ˣ :=
    ⟨exp x, exp (-x), exp_mul_exp_neg hx0, by
      have h := exp_mul_exp_neg (x := -x) (by rw [map_neg, hx0, neg_zero])
      rwa [neg_neg] at h⟩
  have hpull : ∀ {m : ℕ} (p : Fin m → Option (Fin 2)),
      pull R p G.val = exp (pull R p x) := fun p =>
    map_exp _ (ChordAlgebra.pull_mem_degreePart R _) x
  refine ⟨G, isComulSquare_exp hx0 fun d => ?_, ?_, fun i => ?_, component_zero_exp x, ?_⟩
  · rw [hxc]
    split_ifs
    · rw [map_neg, hp, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      abel
    · rw [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  · rw [permute, hpull]
    congr 1
    refine GradedCompletion.ext fun d => ?_
    simp only [pull, component_map]
    rw [hxc]
    split_ifs
    · rw [map_neg, hsym]
    · exact map_zero _
  · rw [delete, hpull, show pull R (fun a => some (i.succAbove a)) x = 0 from
      GradedCompletion.ext fun d => by
        simp only [pull, component_map]
        rw [hxc, map_zero]
        split_ifs
        · rw [map_neg, hdel, neg_zero]
        · exact map_zero _, exp_zero]
  have hsq : x * x ∈ degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) := by
    refine mem_degreeGE.mpr fun e he => ?_
    rw [component_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 < n
    · rw [mem_degreeGE.mp hxm p.1 h1, zero_mul]
    · rw [mem_degreeGE.mp hxm p.2 (by omega), mul_zero]
  have hexp : ∀ d ≤ n, component (ChordAlgebra.degreePart R (Fin 2)) d (G.val - 1) =
      if d = n then -g else 0 := by
    intro d hd
    show component _ d (exp x - 1) = _
    rw [map_sub, component_exp, component_one]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [show (0 : ℕ) ≠ n by omega]
    · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)), if_neg hd0.ne', sub_zero]
      · rw [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_one, hxc]
      · intro k _ hk
        rcases k with _ | _ | k
        · rw [pow_zero, component_one, if_neg hd0.ne', smul_zero]
        · omega
        · rw [show x ^ (k + 1 + 1) = x ^ k * (x * x) by rw [pow_succ, pow_succ, mul_assoc],
            mem_degreeGE.mp (mul_mem_degreeGE_of_mem_right _ hsq) d (by omega), smul_zero]
  exact ⟨mem_degreeGE.mpr fun d hd => (hexp d hd.le).trans (if_neg hd.ne),
    (hexp n le_rfl).trans (if_pos rfl)⟩

/-- An associator below degree `n` that is group-like there agrees below degree `n` with an
associator with coproduct equal to its square, if one exists. -/
theorem exists_isComulSquare_sub_mem_degreeGE {Φ₀ Φ' : CompletedChordAlgebra R (Fin 3)}
    (h₀ : IsAssociator R Φ₀) (hsq₀ : IsComulSquare R Φ₀) (n : ℕ)
    (h : IsAssociatorBelow R n Φ')
    (hsq : ∀ d < n, ChordAlgebra.comul R (Fin 3)
        (component (ChordAlgebra.degreePart R (Fin 3)) d Φ') =
      ∑ p ∈ Finset.antidiagonal d, component (ChordAlgebra.degreePart R (Fin 3)) p.1 Φ' ⊗ₜ[R]
        component (ChordAlgebra.degreePart R (Fin 3)) p.2 Φ') :
    ∃ Ψ : CompletedChordAlgebra R (Fin 3), IsAssociator R Ψ ∧ IsComulSquare R Ψ ∧
      Φ' - Ψ ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
  induction n with
  | zero => exact ⟨Φ₀, h₀, hsq₀, by rw [degreeGE_zero]; exact Submodule.mem_top⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Φ₀, h₀, hsq₀, mem_degreeGE.mpr fun d hd => ?_⟩
      obtain rfl : d = 0 := by omega
      rw [map_sub, h.component_zero R le_rfl, h₀.component_zero, sub_self]
    obtain ⟨Ψ, hΨ, hΨsq, hdiff⟩ :=
      ih (h.mono R (Nat.le_succ n)) fun d hd => hsq d (hd.trans (Nat.lt_succ_self n))
    set ψ := component (ChordAlgebra.degreePart R (Fin 3)) n (Φ' - Ψ) with hψ
    have heq : ∀ d < n, component (ChordAlgebra.degreePart R (Fin 3)) d Φ' =
        component (ChordAlgebra.degreePart R (Fin 3)) d Ψ := fun d hd =>
      component_eq_of_sub_mem_degreeGE hdiff hd
    have hprim : ChordAlgebra.comul R (Fin 3) ψ = ψ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ψ := by
      rw [hψ, map_sub, map_sub, hsq n (Nat.lt_succ_self n), hΨsq n, ← Finset.sum_sub_distrib,
        Finset.sum_eq_add (n, 0) (0, n) (by simp; omega)]
      · simp only [h.component_zero R (Nat.succ_pos n), hΨ.component_zero,
          ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        obtain ⟨h1, h2⟩ := hne
        have hp1 : p.1 ≠ 0 := fun h' => h2 (Prod.ext h' (by simp only; omega))
        have hp2 : p.2 ≠ 0 := fun h' => h1 (Prod.ext (by simp only; omega) h')
        rw [heq p.1 (by omega), heq p.2 (by omega), sub_self]
      · exact fun h' => absurd (by simp) h'
      · exact fun h' => absurd (by simp) h'
    obtain ⟨ha, hb, hc, hd⟩ := (hΨ.isAssociatorBelow R (n + 1)).linearised R h hdiff ψ hψ
    have hψm : ψ ∈ ChordAlgebra.degreePart R (Fin 3) n := component_mem n _
    obtain ⟨f, hf, hfsym, hfdel, hfψ⟩ :=
      ChordAlgebra.exists_symmetric_coboundary R hn ψ hψm ha hb hc hd
    set g := ChordAlgebra.primitivePart R (Fin 2) n f with hg
    have hgpull : ∀ {m : ℕ} (p : Fin m → Option (Fin 2)), ChordAlgebra.pull R p g =
        ChordAlgebra.primitivePart R (Fin m) n (ChordAlgebra.pull R p f) := fun p =>
      (ChordAlgebra.primitivePart_pull p n f).symm
    obtain ⟨G, hGsq, hGsym, hGdel, hG0, hGm, hGc⟩ :=
      exists_primitive_twist hn g (ChordAlgebra.primitivePart_mem_degreePart n hf)
        (ChordAlgebra.comul_primitivePart n hf) (by rw [hgpull, hfsym])
        (fun i => by rw [hgpull, hfdel, map_zero])
    obtain ⟨htm, htc⟩ := component_twist_sub R G g hG0 hGm hGc hΨ.component_zero
    refine ⟨twist R G Ψ,
      isAssociator_twist R hΨ G hGsym ⟨1, by rw [hGdel, map_one]⟩ ⟨1, by rw [hGdel, map_one]⟩,
      ?_, ?_⟩
    · have hGi : IsComulSquare R G⁻¹.val := hGsq.of_mul_eq_one G.mul_inv G.inv_mul
      exact ((((hGi.pull _).mul (hGi.pull _)).mul hΨsq).mul (hGsq.pull _)).mul (hGsq.pull _)
    · have e : Φ' - twist R G Ψ = (Φ' - Ψ) - (twist R G Ψ - Ψ) := by abel
      rw [e]
      refine mem_degreeGE_succ (Submodule.sub_mem _ hdiff htm) ?_
      rw [map_sub, htc, hgpull, hgpull, hgpull, hgpull, ← map_sub, ← map_add, ← map_sub, hfψ,
        ChordAlgebra.primitivePart_of_primitive hn hψm hprim, ← hψ, sub_self]

section Descent

variable (ρ : R →ₗ[ℚ] ℚ) {ι : Type*} [DecidableEq ι]

/-- The element over `ℚ` got by applying `ρ` to the coefficients of each term. -/
noncomputable def completedRetract (x : CompletedChordAlgebra R ι) : CompletedChordAlgebra ℚ ι :=
  GradedCompletion.mk (ChordAlgebra.degreePart ℚ ι) fun d =>
    ⟨ChordAlgebra.coeffRetract ρ (component (ChordAlgebra.degreePart R ι) d x),
      coeffRetract_mem_degreePart ρ (component_mem d x)⟩

/-- Its terms. -/
theorem component_completedRetract (d : ℕ) (x : CompletedChordAlgebra R ι) :
    component (ChordAlgebra.degreePart ℚ ι) d (completedRetract ρ x) =
      ChordAlgebra.coeffRetract ρ (component (ChordAlgebra.degreePart R ι) d x) :=
  component_mk _ d

/-- Its change of coefficients is the rational part. -/
theorem baseChange_completedRetract (x : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.baseChange (algebraMap ℚ R) (completedRetract ρ x) = ratPart ρ x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_baseChange, component_completedRetract, component_ratPart]
  generalize component (ChordAlgebra.degreePart R ι) d x = y
  induction y using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    rw [ChordAlgebra.coeffRetract_smul_of, ChordAlgebra.baseChange_smul_of,
      ChordAlgebra.ratPart_smul_of]

/-- The step of the descent. -/
theorem exists_next {Φ₀ : CompletedChordAlgebra R (Fin 3)} (h₀ : IsAssociator R Φ₀)
    (hsq₀ : IsComulSquare R Φ₀) (hρ : ρ 1 = 1) (n : ℕ) (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h : IsAssociatorBelow R (n + 1) (CompletedChordAlgebra.baseChange (algebraMap ℚ R) Φ))
    (hsq : ∀ d < n + 1, ChordAlgebra.comul ℚ (Fin 3)
        (component (ChordAlgebra.degreePart ℚ (Fin 3)) d Φ) =
      ∑ p ∈ Finset.antidiagonal d, component (ChordAlgebra.degreePart ℚ (Fin 3)) p.1 Φ ⊗ₜ[ℚ]
        component (ChordAlgebra.degreePart ℚ (Fin 3)) p.2 Φ) :
    ∃ Φ' : CompletedChordAlgebra ℚ (Fin 3),
      (IsAssociatorBelow R (n + 2) (CompletedChordAlgebra.baseChange (algebraMap ℚ R) Φ') ∧
        ∀ d < n + 2, ChordAlgebra.comul ℚ (Fin 3)
            (component (ChordAlgebra.degreePart ℚ (Fin 3)) d Φ') =
          ∑ p ∈ Finset.antidiagonal d,
            component (ChordAlgebra.degreePart ℚ (Fin 3)) p.1 Φ' ⊗ₜ[ℚ]
              component (ChordAlgebra.degreePart ℚ (Fin 3)) p.2 Φ') ∧
      Φ' - Φ ∈ degreeGE (ChordAlgebra.degreePart ℚ (Fin 3)) (n + 1) := by
  obtain ⟨Ψ, hΨ, hΨsq, hdiff⟩ := exists_isComulSquare_sub_mem_degreeGE h₀ hsq₀ (n + 1) h
    fun d hd => by
      rw [component_baseChange, comul_baseChange, hsq d hd, map_sum]
      simp only [tensorBaseChange_tmul, component_baseChange]
  have hbc : ∀ d < n + 1, component (ChordAlgebra.degreePart R (Fin 3)) d Ψ =
      ChordAlgebra.baseChange (algebraMap ℚ R)
        (component (ChordAlgebra.degreePart ℚ (Fin 3)) d Φ) := fun d hd => by
    rw [← component_baseChange, component_eq_of_sub_mem_degreeGE hdiff hd]
  have hlow : ∀ d < n + 1,
      component (ChordAlgebra.degreePart ℚ (Fin 3)) d (completedRetract ρ Ψ) =
        component (ChordAlgebra.degreePart ℚ (Fin 3)) d Φ := fun d hd => by
    rw [component_completedRetract, hbc d hd, ChordAlgebra.coeffRetract_baseChange ρ hρ]
  refine ⟨completedRetract ρ Ψ, ⟨?_, fun d hd => ?_⟩,
    mem_degreeGE.mpr fun d hd => by rw [map_sub, hlow d hd, sub_self]⟩
  · rw [baseChange_completedRetract]
    refine hΨ.isAssociatorBelow_ratPart R ρ hρ (mem_degreeGE.mpr fun d hd => ?_)
    rw [map_sub, component_ratPart, ← component_ratPart, ← baseChange_completedRetract,
      component_baseChange, hlow d hd, hbc d hd, sub_self]
  · rw [component_completedRetract, comul_coeffRetract, hΨsq d, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [component_completedRetract, component_completedRetract]
    by_cases h1 : p.1 < n + 1
    · rw [hbc p.1 h1, tensorRetract_baseChange_tmul, ChordAlgebra.coeffRetract_baseChange ρ hρ]
    · rw [hbc p.2 (by omega), tensorRetract_tmul_baseChange,
        ChordAlgebra.coeffRetract_baseChange ρ hρ]

/-- The descent: a group-like associator over `R` gives one over `ℚ`. -/
theorem exists_isGroupLike_of_isComulSquare {Φ₀ : CompletedChordAlgebra R (Fin 3)}
    (h₀ : IsAssociator R Φ₀) (hsq₀ : IsComulSquare R Φ₀) (hρ : ρ 1 = 1) :
    ∃ Φ : CompletedChordAlgebra ℚ (Fin 3),
      IsAssociator ℚ Φ ∧ StrandChord.IsGroupLike Φ := by
  have step := exists_next ρ h₀ hsq₀ hρ
  choose! next hnext using step
  let S : ℕ → CompletedChordAlgebra ℚ (Fin 3) := fun n => Nat.rec 1 (fun k X => next k X) n
  have hS : ∀ n, IsAssociatorBelow R (n + 1)
      (CompletedChordAlgebra.baseChange (algebraMap ℚ R) (S n)) ∧
      ∀ d < n + 1, ChordAlgebra.comul ℚ (Fin 3)
          (component (ChordAlgebra.degreePart ℚ (Fin 3)) d (S n)) =
        ∑ p ∈ Finset.antidiagonal d, component (ChordAlgebra.degreePart ℚ (Fin 3)) p.1 (S n) ⊗ₜ[ℚ]
          component (ChordAlgebra.degreePart ℚ (Fin 3)) p.2 (S n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨(h₀.isAssociatorBelow R 1).congr R (mem_degreeGE.mpr fun d hd => ?_), fun d hd => ?_⟩
      · obtain rfl : d = 0 := by omega
        show component _ 0 (CompletedChordAlgebra.baseChange _ 1 - Φ₀) = 0
        rw [map_one, map_sub, component_zero_one, h₀.component_zero, sub_self]
      · obtain rfl : d = 0 := by omega
        show ChordAlgebra.comul ℚ (Fin 3) (component _ 0 (1 : CompletedChordAlgebra ℚ (Fin 3))) =
          ∑ p ∈ Finset.antidiagonal 0,
            component _ p.1 (1 : CompletedChordAlgebra ℚ (Fin 3)) ⊗ₜ[ℚ]
              component _ p.2 (1 : CompletedChordAlgebra ℚ (Fin 3))
        simp [ChordAlgebra.comul_one, Algebra.TensorProduct.one_def]
    | succ k ih => exact (hnext k _ ih.1 ih.2).1
  obtain ⟨L, hL⟩ := GradedCompletion.exists_forall_sub_mem_degreeGE S
    fun n => (hnext n _ (hS n).1 (hS n).2).2
  have hc : ∀ {d n : ℕ}, d < n + 1 → component (ChordAlgebra.degreePart ℚ (Fin 3)) d L =
      component (ChordAlgebra.degreePart ℚ (Fin 3)) d (S n) := fun {d n} hd =>
    component_eq_of_sub_mem_degreeGE (hL n) hd
  have hA : IsAssociator ℚ L := IsAssociator.of_baseChange ρ hρ <|
    IsAssociatorBelow.isAssociator R fun n => (hS n).1.congr R (mem_degreeGE.mpr fun d hd => by
      rw [map_sub, component_baseChange, component_baseChange, hc hd, sub_self])
  refine ⟨L, hA, hA.component_zero, fun d => ?_⟩
  rw [hc (Nat.lt_succ_self d), (hS d).2 d (Nat.lt_succ_self d)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hc (n := d) (by omega), hc (n := d) (by omega)]

end Descent

/-- There is a group-like associator with rational coefficients. -/
theorem exists_isAssociator_isGroupLike_rat :
    ∃ Φ : CompletedChordAlgebra ℚ (Fin 3), IsAssociator ℚ Φ ∧ StrandChord.IsGroupLike Φ := by
  obtain ⟨ρ, hρ⟩ := exists_rat_linear_form_complex
  obtain ⟨Φ₀, h₀, hsq₀, -⟩ := exists_isAssociator_even_complex
  exact exists_isGroupLike_of_isComulSquare ρ h₀ hsq₀ hρ

end FiniteTypeFoundations
