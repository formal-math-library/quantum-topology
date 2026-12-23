import Canon.Lemmas.Links3.Coxeter.Parabolic

/-!
# The longest element of a finite parabolic subgroup

Let `J` be a set of indices of a Coxeter system `(W, S)` with `W_J` finite.

* `ComplementaryLemmas.Coxeter.length_add_length_inv_mul`: `ℓ(x) + ℓ(x⁻¹ w₀^J) = ℓ(w₀^J)` for `x ∈ W_J`.
* `ComplementaryLemmas.Coxeter.eq_parabolicLongestElement`: `w₀^J` is the only element of `W_J` with all
  `j ∈ J` as left descents, so the choice in its definition is harmless.
* `ComplementaryLemmas.Coxeter.parabolicLongestElement_mul_self`: it is an involution.
* `ComplementaryLemmas.Coxeter.map_parabolicLongestElement`: an automorphism of `W` that preserves `J`
  fixes `w₀^J`.
* `ComplementaryLemmas.Coxeter.length_conj_parabolicLongestElement`: conjugation by `w₀^J` preserves the
  length on `W_J`.
-/

namespace ComplementaryLemmas.Coxeter

open CoxeterSystem Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {J : Set B}

theorem parabolicLongestElement_mem (hJ : Finite (cs.parabolicSubgroup J)) :
    cs.parabolicLongestElement J hJ ∈ cs.parabolicSubgroup J :=
  (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length (Set.toFinite _)
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec.1

theorem length_le_parabolicLongestElement (hJ : Finite (cs.parabolicSubgroup J)) {x : W}
    (hx : x ∈ cs.parabolicSubgroup J) : cs.length x ≤ cs.length (cs.parabolicLongestElement J hJ) :=
  (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length (Set.toFinite _)
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec.2 x hx

/-- Every `j ∈ J` is a left descent of `w₀^J`. -/
theorem isLeftDescent_parabolicLongestElement (hJ : Finite (cs.parabolicSubgroup J)) {j : B}
    (hj : j ∈ J) : cs.IsLeftDescent (cs.parabolicLongestElement J hJ) j :=
  lt_of_le_of_ne (length_le_parabolicLongestElement cs hJ
    (mul_mem (Subgroup.subset_closure ⟨j, hj, rfl⟩) (parabolicLongestElement_mem cs hJ)))
    (cs.length_simple_mul_ne _ j)

/-- Every reduced word with letters in `J` is the beginning of a reduced word of an element that
has all `j ∈ J` as left descents. -/
theorem exists_isReduced_append {u : W} (h : ∀ j ∈ J, cs.IsLeftDescent u j) {ω : List B}
    (hω : cs.IsReduced ω) (hJ : ∀ j ∈ ω, j ∈ J) :
    ∃ ω', cs.IsReduced (ω ++ ω') ∧ cs.wordProd (ω ++ ω') = u := by
  induction ω with
  | nil =>
    obtain ⟨ω', hr, he⟩ := cs.exists_isReduced u
    exact ⟨ω', hr, he.symm⟩
  | cons i ω ih =>
    obtain ⟨ω', hr, he⟩ := ih (hω.drop 1) fun j hj => hJ j (List.mem_cons_of_mem i hj)
    obtain ⟨j, hj, hij⟩ := exists_eraseIdx_of_isLeftDescent cs (he.symm ▸ h i (hJ i (by simp)))
    rw [List.length_append] at hj
    have hj' : ω.length ≤ j := by
      by_contra hlt
      rw [not_le] at hlt
      rw [List.eraseIdx_append_of_lt_length hlt, wordProd_append, wordProd_append, ← mul_assoc,
        mul_left_inj, ← wordProd_cons] at hij
      have h1 := cs.length_wordProd_le (ω.eraseIdx j)
      rw [← hij, hω.eq, List.length_eraseIdx_of_lt hlt, List.length_cons] at h1
      omega
    rw [List.eraseIdx_append_of_length_le hj', he] at hij
    have he' : cs.wordProd (i :: ω ++ ω'.eraseIdx (j - ω.length)) = u := by
      rw [List.cons_append, wordProd_cons, ← hij, cs.simple_mul_simple_cancel_left]
    refine ⟨_, ?_, he'⟩
    rw [CoxeterSystem.IsReduced, he', ← he, hr.eq, List.length_append, List.length_append,
      List.length_cons, List.length_eraseIdx_of_lt (by omega)]
    omega

/-- Lengths add up to that of an element with all `j ∈ J` as left descents. -/
theorem length_add_of_forall_isLeftDescent {u x : W} (h : ∀ j ∈ J, cs.IsLeftDescent u j)
    (hx : x ∈ cs.parabolicSubgroup J) : cs.length x + cs.length (x⁻¹ * u) = cs.length u := by
  obtain ⟨ω, hT, hω, rfl⟩ := exists_isReduced_of_mem_parabolicSubgroup cs hx
  obtain ⟨ω', hr, rfl⟩ := exists_isReduced_append cs h hω hT
  have h1 : cs.IsReduced ω' := by
    have h1 := hr.drop ω.length
    rwa [List.drop_left] at h1
  rw [hr.eq, wordProd_append, inv_mul_cancel_left, hω.eq, h1.eq, List.length_append]

/-- `ℓ(x) + ℓ(x⁻¹ w₀^J) = ℓ(w₀^J)` for `x ∈ W_J`. -/
theorem length_add_length_inv_mul (hJ : Finite (cs.parabolicSubgroup J)) {x : W}
    (hx : x ∈ cs.parabolicSubgroup J) :
    cs.length x + cs.length (x⁻¹ * cs.parabolicLongestElement J hJ) =
      cs.length (cs.parabolicLongestElement J hJ) :=
  length_add_of_forall_isLeftDescent cs
    (fun _ => isLeftDescent_parabolicLongestElement cs hJ) hx

/-- `w₀^J` is the only element of `W_J` that has all `j ∈ J` as left descents. -/
theorem eq_parabolicLongestElement (hJ : Finite (cs.parabolicSubgroup J)) {u : W}
    (hu : u ∈ cs.parabolicSubgroup J) (h : ∀ j ∈ J, cs.IsLeftDescent u j) :
    u = cs.parabolicLongestElement J hJ := by
  have h1 := length_add_of_forall_isLeftDescent cs h (parabolicLongestElement_mem cs hJ)
  have h2 := length_le_parabolicLongestElement cs hJ hu
  exact (inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))).symm

/-- `w₀^J` is the only element of `W_J` of maximal length. -/
theorem eq_parabolicLongestElement_of_length_le (hJ : Finite (cs.parabolicSubgroup J)) {u : W}
    (hu : u ∈ cs.parabolicSubgroup J)
    (h : cs.length (cs.parabolicLongestElement J hJ) ≤ cs.length u) :
    u = cs.parabolicLongestElement J hJ := by
  have h1 := length_add_length_inv_mul cs hJ hu
  exact inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))

/-- The left descents of the elements of `W_J` lie in `J`. -/
theorem mem_of_isLeftDescent {x : W} (hx : x ∈ cs.parabolicSubgroup J) {i : B}
    (h : cs.IsLeftDescent x i) : i ∈ J := by
  obtain ⟨ω, hT, hω, rfl⟩ := exists_isReduced_of_mem_parabolicSubgroup cs hx
  obtain ⟨j, -, hj⟩ := exists_eraseIdx_of_isLeftDescent cs h
  refine (simple_mem_parabolicSubgroup_iff cs).1 ((Subgroup.mul_mem_cancel_right _ hx).1 ?_)
  rw [hj]
  exact wordProd_mem_parabolicSubgroup cs fun y hy => hT y (List.mem_of_mem_eraseIdx hy)

/-- `w₀^J` is an involution. -/
theorem parabolicLongestElement_mul_self (hJ : Finite (cs.parabolicSubgroup J)) :
    cs.parabolicLongestElement J hJ * cs.parabolicLongestElement J hJ = 1 := by
  have h := eq_parabolicLongestElement_of_length_le cs hJ
    (inv_mem (parabolicLongestElement_mem cs hJ)) (by rw [length_inv])
  nth_rw 1 [← h]
  exact inv_mul_cancel _

/-- `ℓ(w₀^J x) + ℓ(x) = ℓ(w₀^J)` for `x ∈ W_J`. -/
theorem length_mul_add_length (hJ : Finite (cs.parabolicSubgroup J)) {x : W}
    (hx : x ∈ cs.parabolicSubgroup J) :
    cs.length (cs.parabolicLongestElement J hJ * x) + cs.length x =
      cs.length (cs.parabolicLongestElement J hJ) := by
  have h := length_add_length_inv_mul cs hJ hx
  rw [← cs.length_inv (x⁻¹ * _), mul_inv_rev, inv_inv,
    inv_eq_of_mul_eq_one_left (parabolicLongestElement_mul_self cs hJ)] at h
  omega

/-- Conjugation by `w₀^J` preserves the length of the elements of `W_J`. -/
theorem length_conj_parabolicLongestElement (hJ : Finite (cs.parabolicSubgroup J)) {x : W}
    (hx : x ∈ cs.parabolicSubgroup J) :
    cs.length (cs.parabolicLongestElement J hJ * x * (cs.parabolicLongestElement J hJ)⁻¹) =
      cs.length x := by
  have h0 := parabolicLongestElement_mem cs hJ
  have h1 := length_mul_add_length cs hJ (mul_mem hx h0)
  have h2 := length_add_length_inv_mul cs hJ (inv_mem hx)
  rw [cs.length_inv, inv_inv] at h2
  rw [← mul_assoc] at h1
  rw [inv_eq_of_mul_eq_one_left (parabolicLongestElement_mul_self cs hJ)]
  omega

/-- An automorphism of `W` that preserves a set of simple reflections preserves the parabolic
subgroup. -/
theorem map_mem_parabolicSubgroup {u : MulAut W} (h : u '' (cs.simple '' J) = cs.simple '' J)
    {x : W} (hx : x ∈ cs.parabolicSubgroup J) : u x ∈ cs.parabolicSubgroup J := by
  have hle : cs.parabolicSubgroup J ≤ (cs.parabolicSubgroup J).comap u.toMonoidHom :=
    (Subgroup.closure_le _).2 fun y hy => Subgroup.subset_closure (h.subset ⟨y, hy, rfl⟩)
  exact hle hx

/-- An automorphism of `W` that maps the simple reflections of `J` to simple reflections does not
increase the length of the elements of `W_J`. -/
theorem length_map_le {u : W ≃* W} (hu : ∀ i ∈ J, ∃ j, u (cs.simple i) = cs.simple j) {x : W}
    (hx : x ∈ cs.parabolicSubgroup J) : cs.length (u x) ≤ cs.length x := by
  obtain ⟨ω, hT, hω, rfl⟩ := exists_isReduced_of_mem_parabolicSubgroup cs hx
  have h : ∃ ω' : List B, ω'.length = ω.length ∧ u (cs.wordProd ω) = cs.wordProd ω' := by
    clear hω hx
    induction ω with
    | nil => exact ⟨[], rfl, by rw [wordProd_nil, map_one]⟩
    | cons i ω ih =>
      obtain ⟨ω', hl, he⟩ := ih fun j hj => hT j (List.mem_cons_of_mem i hj)
      obtain ⟨j, hj⟩ := hu i (hT i List.mem_cons_self)
      exact ⟨j :: ω', by rw [List.length_cons, hl, List.length_cons],
        by rw [wordProd_cons, map_mul, hj, he, wordProd_cons]⟩
  obtain ⟨ω', hl, he⟩ := h
  rw [he, hω.eq, ← hl]
  exact cs.length_wordProd_le ω'

/-- An automorphism of `W` that preserves `J` preserves the length of the elements of `W_J`. -/
theorem length_map {u : MulAut W} (h : u '' (cs.simple '' J) = cs.simple '' J) {x : W}
    (hx : x ∈ cs.parabolicSubgroup J) : cs.length (u x) = cs.length x := by
  refine le_antisymm (length_map_le cs (fun i hi => ?_) hx) ?_
  · obtain ⟨j, -, hj⟩ := h.subset ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨j, hj.symm⟩
  · have h' := length_map_le cs (u := u.symm) (fun i hi => ?_) (map_mem_parabolicSubgroup cs h hx)
    · rwa [MulEquiv.symm_apply_apply] at h'
    · obtain ⟨_, ⟨j, -, rfl⟩, hj⟩ := h.superset ⟨i, hi, rfl⟩
      exact ⟨j, by rw [← hj, MulEquiv.symm_apply_apply]⟩

/-- An automorphism of `W` that preserves `J` fixes `w₀^J`. -/
theorem map_parabolicLongestElement (hJ : Finite (cs.parabolicSubgroup J)) {u : MulAut W}
    (h : u '' (cs.simple '' J) = cs.simple '' J) :
    u (cs.parabolicLongestElement J hJ) = cs.parabolicLongestElement J hJ :=
  eq_parabolicLongestElement_of_length_le cs hJ
    (map_mem_parabolicSubgroup cs h (parabolicLongestElement_mem cs hJ))
    (length_map cs h (parabolicLongestElement_mem cs hJ)).ge

end ComplementaryLemmas.Coxeter
