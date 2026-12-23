import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandDimension

/-!
# Dots on strands of colours that occur once

If a colour occurs once in the black content, the dot on the strand of that colour is central in
`T̃^lam`, of degree the square of the colour. For a set `S` of such colours the quotient of `T^lam`
by these dots lets the strands of these colours behave like red strands that may cross one
another. Its homogeneous corners are the images of those of `T^lam`.

## Main definitions

* `FloerLinks.Webster.RedOrder.singleDot`: the dot on the strand of a colour.
* `FloerLinks.Webster.RedOrder.dotSpace`: the multiples of the dots of a set of colours.
* `FloerLinks.Webster.RedOrder.modCorner`: the homogeneous corners of the quotient.
* `FloerLinks.Webster.RedOrder.modGdim`: their graded dimension.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The sum over the triples of the dot in the position of the first strand of colour `i`. -/
def singleDot (i : I) : StendhalAlgebra P lam ν :=
  ∑ w : Triple ν ℓ, x P lam ν (w.1.idxOf (some i)) * e P lam w

variable {P lam ν}

/-- A colour occurs in a triple as often as in its content. -/
theorem count_some (w : Triple ν ℓ) (i : I) : w.1.count (some i) = ν i := by
  rw [← Multiset.coe_count, w.2, Multiset.count_add,
    Multiset.count_map_eq_count' _ _ (Option.some_injective I), Finsupp.count_toMultiset,
    Multiset.count_replicate]
  simp

/-- The dot of a colour, on the idempotent of a triple. -/
theorem singleDot_mul_e (i : I) (w : Triple ν ℓ) :
    singleDot P lam ν i * e P lam w = x P lam ν (w.1.idxOf (some i)) * e P lam w := by
  rw [singleDot, Finset.sum_mul, Finset.sum_eq_single w]
  · rw [mul_assoc, StendhalAlgebra.e_mul_self]
  · intro z _ h
    rw [mul_assoc, StendhalAlgebra.e_mul_of_ne P lam h, mul_zero]
  · simp

/-- An idempotent of a triple passes the dot of a colour. -/
theorem e_mul_singleDot (i : I) (w : Triple ν ℓ) :
    e P lam w * singleDot P lam ν i = x P lam ν (w.1.idxOf (some i)) * e P lam w := by
  rw [singleDot, Finset.mul_sum, Finset.sum_eq_single w]
  · rw [StendhalAlgebra.x_mul_e, ← mul_assoc, StendhalAlgebra.e_mul_self]
  · intro z _ h
    rw [StendhalAlgebra.x_mul_e, ← mul_assoc, StendhalAlgebra.e_mul_of_ne P lam (Ne.symm h),
      zero_mul]
  · simp

/-- Where a colour does not occur its dot is zero. -/
theorem singleDot_eq_zero {i : I} (h : ν i = 0) : singleDot P lam ν i = 0 :=
  Finset.sum_eq_zero fun w _ => by
    have hw : some i ∉ w.1 := List.count_eq_zero.1 ((count_some w i).trans h)
    rw [List.idxOf_of_notMem hw, StendhalAlgebra.x_out P lam (by simp), zero_mul]

/-- The dot on the strand of a colour that occurs once is central. -/
theorem commute_singleDot {i : I} (hi : ν i ≤ 1) (r : StendhalAlgebra P lam ν) :
    Commute (singleDot P lam ν i) r := by
  induction r using StendhalAlgebra.induction with
  | algebraMap c => exact (Algebra.commutes c _).symm
  | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_right hb
  | e w => exact (singleDot_mul_e i w).trans (e_mul_singleDot i w).symm
  | x a =>
    refine Commute.sum_left _ _ _ fun t _ => ?_
    rw [commute_iff_eq, mul_assoc, ← StendhalAlgebra.x_mul_e, ← mul_assoc, ← mul_assoc,
      StendhalAlgebra.x_mul_x]
  | tau a =>
    rw [commute_iff_eq, singleDot, Finset.sum_mul, Finset.mul_sum]
    have hinv : Function.Involutive fun w : Triple ν ℓ => w.swap a :=
      fun w => Triple.ext (KLR.swapAt_swapAt w.1 a)
    refine Fintype.sum_bijective (fun w : Triple ν ℓ => w.swap a) hinv.bijective _ _ fun w => ?_
    have hsw : e P lam w * tau P lam ν a = tau P lam ν a * e P lam (w.swap a) := by
      rw [StendhalAlgebra.tau_mul_e, show (w.swap a).swap a = w from hinv w]
    rw [mul_assoc (x P lam ν _) (e P lam w), hsw, ← mul_assoc, ← mul_assoc]
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with h | h
    swap
    · simp [StendhalAlgebra.tau_out P lam h]
    obtain ⟨l₁, l₂, p, q, hs, ha⟩ := (w.swap a).exists_split₂ h
    have hs' : w.1 = l₁ ++ q :: p :: l₂ := by
      rw [← show (w.swap a).swap a = w from hinv w]
      exact Triple.swap_val_append hs ha
    have hcount := count_some (w.swap a) i
    rw [hs] at hcount
    simp only [List.count_append, List.count_cons] at hcount
    by_cases hl : some i ∈ l₁
    · have hlt := List.idxOf_lt_length_of_mem hl
      rw [hs', hs, List.idxOf_append_of_mem hl, List.idxOf_append_of_mem hl,
        StendhalAlgebra.tau_mul_x P lam (by omega) (by omega)]
    rw [hs', hs, List.idxOf_append_of_notMem hl, List.idxOf_append_of_notMem hl]
    by_cases hp : p = some i
    · have hq : q ≠ some i := fun hq => by simp [hp, hq] at hcount; omega
      subst hp
      have e := StendhalAlgebra.tau_mul_x_left P lam hs ha
      rw [if_neg (fun hh => hq hh.1.symm), sub_mul, sub_eq_zero] at e
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hq, List.idxOf_cons_self, add_zero,
        ← ha, e]
    by_cases hq : q = some i
    · subst hq
      have e := StendhalAlgebra.x_mul_tau_left P lam hs ha
      rw [if_neg (fun hh => hp hh.1), sub_mul, sub_eq_zero] at e
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hp, List.idxOf_cons_self, add_zero,
        ← ha, e]
    rw [List.idxOf_cons_ne _ hp, List.idxOf_cons_ne _ hq, List.idxOf_cons_ne _ hp,
      List.idxOf_cons_ne _ hq, StendhalAlgebra.tau_mul_x P lam (by omega) (by omega)]

/-- The degree of the dot of a colour. -/
theorem singleDot_mem_degreePiece (i : I) :
    singleDot P lam ν i ∈ StendhalAlgebra.degreePiece P lam ν (D.dot i i) := by
  refine sum_mem fun w _ => ?_
  by_cases h : some i ∈ w.1
  · have hget : w.1[w.1.idxOf (some i)]? = some (some i) := List.getElem?_idxOf h
    have hd : dotDegree D w.1 (w.1.idxOf (some i)) = D.dot i i := by
      simp [dotDegree, hget]
    exact hd ▸ Submodule.subset_span (HasDegree.x _ w)
  · rw [List.idxOf_of_notMem h, StendhalAlgebra.x_out P lam (by simp), zero_mul]
    exact zero_mem _

variable (P lam ν)

/-- The elements of `T^lam` that are combinations of multiples of the dots of colours in `S`. -/
def dotSpace (S : Set I) : Submodule k (TensorProductAlgebra P lam ν) :=
  ⨆ i : S, LinearMap.range (LinearMap.mulLeft k (ofStendhal P lam ν (singleDot P lam ν i)))

/-- The quotient of `T^lam` by the dots of colours in `S`. -/
abbrev ModDots (S : Set I) : Type (max u v) :=
  TensorProductAlgebra P lam ν ⧸ dotSpace P lam ν S

variable {ν}

/-- The diagrams of degree `n` between two triples, modulo the dots of colours in `S`. -/
def modCorner (S : Set I) (w z : Triple ν ℓ) (n : ℤ) : Submodule k (ModDots P lam ν S) :=
  (corner P lam w z n).map (dotSpace P lam ν S).mkQ

/-- Only finitely many degrees occur. -/
theorem finite_setOf_finrank_modCorner_ne_zero (S : Set I) (w z : Triple ν ℓ) :
    {n : ℤ | Module.finrank k (modCorner P lam S w z n) ≠ 0}.Finite := by
  refine (TensorProductAlgebra.gdim P lam w z).coeff.support.finite_toSet.subset fun n hn => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, TensorProductAlgebra.coeff_gdim, Nat.cast_ne_zero]
  intro h0
  have := Submodule.finrank_eq_zero.1 h0
  exact hn (by rw [modCorner, this, Submodule.map_bot, finrank_bot])

/-- The graded dimension of the diagrams between two triples modulo the dots of colours in
`S`. -/
def modGdim (S : Set I) (w z : Triple ν ℓ) : LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset
    (finite_setOf_finrank_modCorner_ne_zero P lam S w z).toFinset
    (fun n => (Module.finrank k (modCorner P lam S w z n) : ℤ))
    fun _ hn => (Set.Finite.mem_toFinset _).2 (Nat.cast_ne_zero.1 hn)

/-- Its coefficients are the dimensions. -/
@[simp] theorem coeff_modGdim (S : Set I) (w z : Triple ν ℓ) (n : ℤ) :
    (modGdim P lam S w z).coeff n = Module.finrank k (modCorner P lam S w z n) := rfl

variable {P lam} {S : Set I}

/-- Multiples of the dots lie in their space. -/
theorem singleDot_mul_mem_dotSpace {i : I} (hi : i ∈ S) (a : TensorProductAlgebra P lam ν) :
    ofStendhal P lam ν (singleDot P lam ν i) * a ∈ dotSpace P lam ν S :=
  le_iSup (fun i : S =>
    LinearMap.range (LinearMap.mulLeft k (ofStendhal P lam ν (singleDot P lam ν i))))
    ⟨i, hi⟩ ⟨a, rfl⟩

/-- The space of the dots is a right ideal. -/
theorem mul_mem_dotSpace {y : TensorProductAlgebra P lam ν} (hy : y ∈ dotSpace P lam ν S)
    (a : TensorProductAlgebra P lam ν) : y * a ∈ dotSpace P lam ν S := by
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [LinearMap.mulLeft_apply, mul_assoc]
    exact singleDot_mul_mem_dotSpace i.2 _
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz

/-- The dot of a colour that occurs once is central in `T^lam`. -/
theorem commute_ofStendhal_singleDot {i : I} (hi : ν i ≤ 1)
    (a : TensorProductAlgebra P lam ν) :
    Commute (ofStendhal P lam ν (singleDot P lam ν i)) a := by
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam a
  exact (commute_singleDot hi r).map _

/-- For colours that occur once the space of their dots is a left ideal. -/
theorem mul_mem_dotSpace_left (hS : ∀ i ∈ S, ν i ≤ 1) {y : TensorProductAlgebra P lam ν}
    (hy : y ∈ dotSpace P lam ν S) (a : TensorProductAlgebra P lam ν) :
    a * y ∈ dotSpace P lam ν S := by
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [LinearMap.mulLeft_apply, ← mul_assoc, ← (commute_ofStendhal_singleDot (hS i i.2) a).eq,
      mul_assoc]
    exact singleDot_mul_mem_dotSpace i.2 _
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz

/-- A multiple of a dot keeps the corner, the degree rising by the square of the colour. -/
theorem singleDot_mul_mem_corner {i : I} (hi : ν i ≤ 1) {w z : Triple ν ℓ} {n : ℤ}
    {a : TensorProductAlgebra P lam ν} (ha : a ∈ corner P lam w z (n - D.dot i i)) :
    ofStendhal P lam ν (singleDot P lam ν i) * a ∈ corner P lam w z n := by
  refine ⟨?_, ?_, by rw [mul_assoc, ha.2.2]⟩
  · have h := SetLike.GradedMul.mul_mem
      (show ofStendhal P lam ν (singleDot P lam ν i) ∈ degreePiece P lam ν (D.dot i i) from
        ⟨_, singleDot_mem_degreePiece i, rfl⟩) ha.1
    rwa [add_sub_cancel] at h
  · rw [← mul_assoc, ← (commute_ofStendhal_singleDot hi _).eq, mul_assoc, ha.2.1]

/-- A homogeneous element of a corner that is a combination of multiples of the dots is one of
multiples by homogeneous elements of the corner. -/
theorem exists_eq_sum_of_mem_dotSpace (hS : ∀ i ∈ S, ν i ≤ 1) {w z : Triple ν ℓ} {n : ℤ}
    {y : TensorProductAlgebra P lam ν} (hy : y ∈ corner P lam w z n)
    (hd : y ∈ dotSpace P lam ν S) :
    ∃ a : S →₀ TensorProductAlgebra P lam ν, (∀ i : S, a i ∈ corner P lam w z (n - D.dot i i)) ∧
      (a.sum fun i b => ofStendhal P lam ν (singleDot P lam ν i) * b) = y := by
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hd
  choose b hb using hf
  let E := TensorProductAlgebra.e P lam w
  let E' := TensorProductAlgebra.e P lam z
  let c : S → TensorProductAlgebra P lam ν := fun i =>
    E * GradedAlgebra.proj (degreePiece P lam ν) (n - D.dot i i) (b i) * E'
  refine ⟨Finsupp.onFinset f.support (fun i => if i ∈ f.support then c i else 0)
    (fun i hi => by by_contra h; exact hi (if_neg h)), fun i => ?_, ?_⟩
  · rw [Finsupp.onFinset_apply]
    split_ifs
    swap
    · exact zero_mem _
    refine ⟨?_, by simp only [c, E, ← mul_assoc, TensorProductAlgebra.e_mul_self],
      by simp only [c, E', mul_assoc, TensorProductAlgebra.e_mul_self]⟩
    have h := SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (TensorProductAlgebra.e_mem_degreePiece P lam w)
        (GradedAlgebra.proj_mem (degreePiece P lam ν) (n - D.dot i i) (b i)))
      (TensorProductAlgebra.e_mem_degreePiece P lam z)
    simpa [c, E, E'] using h
  rw [Finsupp.onFinset_sum _ (fun i => by simp)]
  have hpr : ∀ i : S, GradedAlgebra.proj (degreePiece P lam ν) n (f i) =
      ofStendhal P lam ν (singleDot P lam ν i) *
        GradedAlgebra.proj (degreePiece P lam ν) (n - D.dot i i) (b i) := fun i => by
    rw [← hb i, LinearMap.mulLeft_apply, (commute_ofStendhal_singleDot (hS i i.2) (b i)).eq,
      GradedAlgebra.proj_mul_of_right_mem (degreePiece P lam ν)
        (show ofStendhal P lam ν (singleDot P lam ν i) ∈ degreePiece P lam ν (D.dot i i) from
          ⟨_, singleDot_mem_degreePiece (i : I), rfl⟩),
      (commute_ofStendhal_singleDot (hS i i.2) _).eq]
  conv_rhs => rw [← hy.2.2, ← hy.2.1, ← GradedAlgebra.proj_of_mem (degreePiece P lam ν) hy.1,
    ← hsum]
  rw [Finsupp.sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos hi, hpr]
  simp only [c, E, E']
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
    (commute_ofStendhal_singleDot (hS i i.2) (TensorProductAlgebra.e P lam w)).eq]

end FloerLinks.Webster.RedOrder

end
