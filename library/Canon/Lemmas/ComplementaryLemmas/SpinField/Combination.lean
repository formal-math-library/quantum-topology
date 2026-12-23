import Canon.Lemmas.ComplementaryLemmas.SpinField.Operator

/-!
# Infinite combinations of operators

Operators `a_j` on a vector space with `{a_i, a_j} = δ_{i+j,0} - δ_{i+j,1}`: on the vectors that
almost all `a_j` with `j > 0` kill, the infinite combinations `∑ e_j a_j` make sense for every
Laurent series `e`, and their anticommutators are read off from the products of the series.
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open HahnSeries

variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- The vectors that almost all `a_j` with `j > 0` kill. -/
def smoothPart (a : ℤ → Module.End F X) : Submodule F X where
  carrier := {u | ∃ N : ℤ, ∀ j, N ≤ j → a j u = 0}
  zero_mem' := ⟨0, fun j _ => map_zero _⟩
  add_mem' := by
    rintro u v ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun j hj => by
      rw [map_add, hN j ((le_max_left _ _).trans hj), hM j ((le_max_right _ _).trans hj),
        add_zero]⟩
  smul_mem' := by
    rintro c u ⟨N, hN⟩
    exact ⟨N, fun j hj => by rw [map_smul, hN j hj, smul_zero]⟩

variable {a : ℤ → Module.End F X}

/-- The sum `∑ e_j a_j u` is finite. -/
theorem finite_support_comb (e : HahnSeries ℤ F) (u : smoothPart a) :
    Function.HasFiniteSupport fun j => e.coeff j • a j u := by
  obtain ⟨u, N, hN⟩ := u
  refine (Set.finite_Icc e.order N).subset fun j hj => ⟨?_, ?_⟩
  · by_contra h
    exact hj (by simp [coeff_eq_zero_of_lt_order (not_le.1 h)])
  · by_contra h
    exact hj (by simp [hN j (by omega)])

variable (a) in
/-- The infinite combinations `∑ e_j a_j`, on the vectors on which they are finite. -/
def comb : HahnSeries ℤ F →ₗ[F] smoothPart a →ₗ[F] X :=
  LinearMap.mk₂ F (fun e u => ∑ᶠ j, e.coeff j • a j u)
    (fun e e' u => by
      rw [← finsum_add_distrib (finite_support_comb e u) (finite_support_comb e' u)]
      simp [add_smul])
    (fun c e u => by
      rw [smul_finsum' c (finite_support_comb e u)]
      simp [mul_smul])
    (fun e u v => by
      rw [← finsum_add_distrib (finite_support_comb e u) (finite_support_comb e v)]
      simp)
    (fun c e u => by
      rw [smul_finsum' c (finite_support_comb e u)]
      simp only [Submodule.coe_smul, map_smul]
      exact finsum_congr fun j => smul_comm _ _ _)

theorem comb_apply (e : HahnSeries ℤ F) (u : smoothPart a) :
    comb a e u = ∑ᶠ j, e.coeff j • a j u := rfl

/-- An operator may be applied to each term. -/
theorem map_comb (f : X →ₗ[F] X) (e : HahnSeries ℤ F) (u : smoothPart a) :
    f (comb a e u) = ∑ᶠ j, e.coeff j • f (a j u) := by
  rw [comb_apply, map_finsum f (finite_support_comb e u)]
  simp

variable (ha : ∀ i j, a i * a j + a j * a i =
  algebraMap F _ ((if i + j = 0 then 1 else 0) - if i + j = 1 then 1 else 0))

include ha in
/-- The anticommutation relation, on a vector. -/
theorem apply_apply_add (i j : ℤ) (u : X) : a i (a j u) + a j (a i u) =
    ((if i + j = 0 then 1 else 0) - if i + j = 1 then 1 else 0 : F) • u := by
  have := LinearMap.congr_fun (ha i j) u
  simpa [Algebra.algebraMap_eq_smul_one] using this

include ha in
theorem apply_mem_smoothPart (i : ℤ) {u : X} (hu : u ∈ smoothPart a) : a i u ∈ smoothPart a := by
  obtain ⟨N, hN⟩ := hu
  refine ⟨max N (2 - i), fun j hj => ?_⟩
  have h := apply_apply_add ha j i u
  rw [hN j ((le_max_left _ _).trans hj), map_zero, add_zero, if_neg (by omega),
    if_neg (by omega), sub_zero, zero_smul] at h
  exact h

include ha in
/-- The anticommutator of `a_i` with an infinite combination. -/
theorem apply_comb_add (i : ℤ) (e : HahnSeries ℤ F) (u : smoothPart a) :
    a i (comb a e u) + comb a e ⟨a i u, apply_mem_smoothPart ha i u.2⟩ =
      (e.coeff (-i) - e.coeff (1 - i)) • (u : X) := by
  rw [map_comb, comb_apply, ← finsum_add_distrib]
  · have h : ∀ j, e.coeff j • a i (a j u) + e.coeff j • a j (a i u) =
        (if j = -i then e.coeff (-i) • (u : X) else 0) -
          if j = 1 - i then e.coeff (1 - i) • (u : X) else 0 := fun j => by
      rw [← smul_add, apply_apply_add ha, smul_smul, mul_sub, sub_smul]
      congr 1
      · by_cases hj : j = -i
        · subst hj; simp
        · rw [if_neg hj, if_neg (by omega), mul_zero, zero_smul]
      · by_cases hj : j = 1 - i
        · subst hj; simp
        · rw [if_neg hj, if_neg (by omega), mul_zero, zero_smul]
    rw [finsum_congr h, finsum_sub_distrib, finsum_eq_single _ (-i) fun j hj => if_neg hj,
      finsum_eq_single _ (1 - i) fun j hj => if_neg hj, if_pos rfl, if_pos rfl, sub_smul]
    · exact (Set.finite_singleton (-i)).subset fun j hj => by
        by_contra h; exact hj (if_neg h)
    · exact (Set.finite_singleton (1 - i)).subset fun j hj => by
        by_contra h; exact hj (if_neg h)
  · exact (finite_support_comb e u).subset fun j hj h => hj (by
      simp only at h ⊢
      rw [← map_smul, h, map_zero])
  · exact finite_support_comb e ⟨a i u, apply_mem_smoothPart ha i u.2⟩

include ha in
theorem comb_mem_smoothPart (e : HahnSeries ℤ F) (u : smoothPart a) :
    comb a e u ∈ smoothPart a := by
  obtain ⟨N, hN⟩ := u.2
  refine ⟨max N (2 - e.order), fun j hj => ?_⟩
  have h := apply_comb_add ha j e u
  have h0 : (⟨a j u, apply_mem_smoothPart ha j u.2⟩ : smoothPart a) = 0 :=
    Subtype.ext (hN j ((le_max_left _ _).trans hj))
  rw [h0, map_zero, add_zero, coeff_eq_zero_of_lt_order (by omega),
    coeff_eq_zero_of_lt_order (by omega), sub_zero, zero_smul] at h
  exact h

/-- The anticommutator of two infinite combinations. -/
theorem comb_comb_add (p q : HahnSeries ℤ F) (u : smoothPart a) :
    comb a p ⟨comb a q u, comb_mem_smoothPart ha q u⟩ +
      comb a q ⟨comb a p u, comb_mem_smoothPart ha p u⟩ =
        ((p * q).coeff 0 - (p * q).coeff 1) • (u : X) := by
  have hf : Function.HasFiniteSupport fun i =>
      p.coeff i • (⟨a i u, apply_mem_smoothPart ha i u.2⟩ : smoothPart a) :=
    (finite_support_comb p u).subset fun i hi h => hi (Subtype.ext h)
  have h1 : (⟨comb a p u, comb_mem_smoothPart ha p u⟩ : smoothPart a) =
      ∑ᶠ i, p.coeff i • ⟨a i u, apply_mem_smoothPart ha i u.2⟩ := by
    refine Subtype.ext ?_
    change comb a p u = (smoothPart a).subtype _
    rw [map_finsum _ hf]
    rfl
  have hq : Function.HasFiniteSupport fun i =>
      p.coeff i • comb a q ⟨a i u, apply_mem_smoothPart ha i u.2⟩ :=
    hf.subset fun i hi h => hi (by
      simp only at h ⊢
      rw [← map_smul, h, map_zero])
  have hp := finite_support_comb p ⟨comb a q u, comb_mem_smoothPart ha q u⟩
  rw [h1, map_finsum _ hf, comb_apply]
  simp only [map_smul]
  rw [← finsum_add_distrib hp hq]
  simp only [← smul_add, apply_comb_add ha, smul_smul]
  rw [← finsum_smul', coeff_mul_eq_finsum, coeff_mul_eq_finsum, ← finsum_sub_distrib]
  · simp [mul_sub]
  · exact finite_support_mul p q 0
  · exact finite_support_mul p q 1
  · refine ((finite_support_mul p q 0).union (finite_support_mul p q 1)).subset fun i hi => ?_
    by_contra h
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
    exact hi (by simpa [mul_sub, sub_eq_zero] using h.1.trans h.2.symm)

/-- Moving the index of the operators moves the series. -/
theorem finsum_smul_apply_add (e : HahnSeries ℤ F) (m : ℤ) (u : smoothPart a) :
    ∑ᶠ j, e.coeff j • a (j + m) u = comb a (single m 1 * e) u := by
  refine Eq.trans (finsum_congr fun j => ?_) (finsum_comp_equiv (Equiv.addRight m))
  simp [coeff_single_mul]

/-- The terms of `finsum_smul_apply_add` are almost all zero. -/
theorem finite_support_smul_apply_add (e : HahnSeries ℤ F) (m : ℤ) (u : smoothPart a) :
    Function.HasFiniteSupport fun j => e.coeff j • a (j + m) u := by
  refine ((finite_support_comb (single m 1 * e) u).preimage
    (Equiv.addRight m).injective.injOn).subset fun j hj => ?_
  simpa [coeff_single_mul] using hj

section Commutator

variable {D : X →ₗ[F] X} {α γ δ : F} {m p : ℤ}
  (hD : ∀ (j : ℤ) (u : X), D (a j u) = a j (D u) - ((j : F) + α) • a (j + m) u +
    γ • a (j + p) u + ((j : F) + δ) • a j u)

include hD in
/-- An operator whose commutators with the `a_j` are finite combinations preserves the smooth
part. -/
theorem map_mem_smoothPart {u : X} (hu : u ∈ smoothPart a) : D u ∈ smoothPart a := by
  obtain ⟨N, hN⟩ := hu
  refine ⟨max N (max (N - m) (N - p)), fun j hj => ?_⟩
  have h := hD j u
  rw [hN j (by omega), hN (j + m) (by omega), hN (j + p) (by omega)] at h
  simpa using h.symm

include hD in
/-- The commutator with an infinite combination. -/
theorem map_comb_eq (e : HahnSeries ℤ F) (u : smoothPart a) :
    D (comb a e u) = comb a e ⟨D u, map_mem_smoothPart hD u.2⟩ +
      comb a (-(single m 1 * (euler F e + α • e)) + γ • (single p 1 * e) +
        (euler F e + δ • e)) u := by
  have h : ∀ j, e.coeff j • D (a j u) = e.coeff j • a j (D u) +
      (-((euler F e + α • e).coeff j • a (j + m) u) + γ • (e.coeff j • a (j + p) u) +
        (euler F e + δ • e).coeff j • a j u) := fun j => by
    rw [hD, coeff_add, coeff_add, coeff_euler, coeff_smul, coeff_smul]
    module
  have h1 := finite_support_comb e ⟨D u, map_mem_smoothPart hD u.2⟩
  have h2 := finite_support_smul_apply_add (euler F e + α • e) m u
  have h3 := finite_support_smul_apply_add e p u
  have h4 := finite_support_comb (euler F e + δ • e) u
  rw [map_comb, finsum_congr h, finsum_add_distrib h1, finsum_add_distrib, finsum_add_distrib,
    finsum_neg_distrib, ← smul_finsum' _ h3, finsum_smul_apply_add, finsum_smul_apply_add,
    ← comb_apply, ← comb_apply]
  · simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply]
  all_goals fun_prop

end Commutator

end ComplementaryLemmas.SpinField
