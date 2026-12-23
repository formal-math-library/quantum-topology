import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Operators

/-!
# Weights and the generators

The root groups add multiples of a root to the weights, and the elements
`x_i(u) x_{-i}(-1/u) x_i(u)` act on the weights by the simple reflection.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} {R : Type*} [CommRing R]

/-- The divided powers of the Chevalley generators add multiples of a root to the weights. -/
lemma moves_chevalley (s : ℤˣ) (i : I) (n : ℕ) : Moves weight
    (fun a b ↦ b = a + n • (s : ℤ) • (gradedRoots D).root i) ((chevalley D R s i).op n) := by
  refine moves_sigmaEnd fun M b b' hb ↦ ?_
  rw [baseChange_single, ofInt_apply] at hb
  have h : M.divPow s i n (single b 1) b' ≠ 0 := fun h ↦ hb (by rw [h, Int.cast_zero])
  refine Prod.ext ?_ ?_
  · refine (M.weight_of_ne_zero s i n b b' h).trans ?_
    change _ = M.weight b + n • (s : ℤ) • D.root i
    rw [mul_comm, mul_smul, natCast_zsmul]
  · refine (M.degree_of_ne_zero s i n b b' h).trans ?_
    change _ = M.degree b + n • (s : ℤ) • single i 1
    rw [smul_single, smul_single, nsmul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- The root groups are unipotent. -/
lemma rootElt_mem_unipotentGroup (s : ℤˣ) (i : I) (a : Multiplicative R) : rootElt D R s i a ∈
    unipotentGroup R weight (Along ((s : ℤ) • (gradedRoots D).root i)) :=
  expUnits_mem_unipotentGroup _ (moves_chevalley s i) a

/-- The matrix entries of an element of a root group along the root. -/
lemma rootElt_apply (s : ℤˣ) (i : I) (a : R) {p q : Vectors D}
    (h : weight q = weight p + (s : ℤ) • (gradedRoots D).root i) :
    (rootElt D R s i (.ofAdd a) : Operators D R) (single p 1) q =
      a * (chevalley D R s i).op 1 (single p 1) q := by
  obtain ⟨N, hN⟩ := (chevalley D R s i).finite (single p 1)
  have h1 := (chevalley D R s i).expUnits_apply a (N := N + 2) fun n hn ↦
    hN n ((Nat.le_add_right N 2).trans hn)
  refine (DFunLike.congr_fun h1 q).trans ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 1, pow_one, Finsupp.smul_apply, smul_eq_mul]
  · intro n _ hn
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_contra h2
    have h3 := moves_chevalley s i n p q (right_ne_zero_of_mul h2)
    rw [h, add_right_inj] at h3
    have h4 := congrArg (gradedRoots D |>.coroot i) h3
    rw [map_nsmul, map_zsmul, GradedRoots.coroot_root, (gradedRoots D).isGeneralizedCartan.diag,
      smul_eq_mul, nsmul_eq_mul] at h4
    have h5 : (s : ℤ) * 2 ≠ 0 := mul_ne_zero s.ne_zero two_ne_zero
    have h6 : (n : ℤ) = 1 := mul_right_cancel₀ h5 (by rw [one_mul]; exact h4.symm)
    exact hn (by exact_mod_cast h6)
  · intro h2
    exact absurd (Finset.mem_range.2 (by omega)) h2

omit [DecidableEq I] in
/-- The torus keeps the weights. -/
lemma moves_torusElt (t : Multiplicative X →* Rˣ) :
    Moves weight (· = ·) (torusElt D R t : Operators D R) :=
  moves_sigmaEnd fun M ↦ .diag (fun _ ↦ rfl) fun b ↦ (t (.ofAdd (M.weight b)) : R)

/-- The element `x_i(u) x_{-i}(-1/u) x_i(u)` acts on the weights by the simple reflection. -/
lemma moves_weylElt (i : I) (u : Rˣ) : Moves weight
    (fun a b ↦ b = (gradedRoots D).reflection i a) (weylElt D i u : Operators D R) := by
  have h1 (s : ℤˣ) (a : Multiplicative R) : Moves weight (fun a b ↦
      ∃ k : ℤ, b = a + k • (gradedRoots D).root i) (rootElt D R s i a : Operators D R) := by
    refine (moves_of_mem_unipotentGroup (rootElt_mem_unipotentGroup s i a)).mono ?_
    rintro a b (rfl | ⟨n, rfl⟩)
    · exact ⟨0, by rw [zero_smul, add_zero]⟩
    · exact ⟨(n + 1 : ℕ) * s, by rw [mul_smul, natCast_zsmul]⟩
  have h2 (a b c : X × (I →₀ ℤ)) (h : ∃ k : ℤ, b = a + k • (gradedRoots D).root i)
      (h' : ∃ k : ℤ, c = b + k • (gradedRoots D).root i) :
      ∃ k : ℤ, c = a + k • (gradedRoots D).root i := by
    obtain ⟨k, rfl⟩ := h
    obtain ⟨l, rfl⟩ := h'
    exact ⟨k + l, by rw [add_smul, add_assoc]⟩
  have h3 : Moves weight (fun a b ↦ (gradedRoots D).coroot i b = -(gradedRoots D).coroot i a)
      (weylElt D i (1 : Rˣ) : Operators D R) := by
    refine (congrArg (Moves _ _) (val_weylElt i 1)).mpr (moves_sigmaEnd fun M b b' hb ↦ ?_)
    rw [M.weylEnd_one, baseChange_single, ofInt_apply] at hb
    exact (M.weight_of_weylOp_ne_zero fun h ↦ hb (by rw [h, Int.cast_zero])).1
  have h4 : Moves weight (fun a b ↦ (gradedRoots D).coroot i b = -(gradedRoots D).coroot i a)
      (weylElt D i u : Operators D R) := by
    rw [weylElt_eq]
    exact (moves_torusElt _).mul h3 fun a b c h h' ↦ h' ▸ h
  intro p p' hp
  obtain ⟨k, hk⟩ := ((h1 1 _).mul (h1 (-1) _) h2).mul (h1 1 _) h2 p p' hp
  have h5 := h4 p p' hp
  rw [hk, map_add, map_zsmul, GradedRoots.coroot_root, (gradedRoots D).isGeneralizedCartan.diag,
    smul_eq_mul] at h5
  rw [hk, GradedRoots.reflection_apply, show k = -(gradedRoots D).coroot i (weight p) by linarith,
    neg_smul, sub_eq_add_neg]

omit [DecidableEq I] in
/-- The inverses in the root groups. -/
lemma rootElt_neg (s : ℤˣ) (i : I) (a : R) :
    rootElt D R s i (.ofAdd (-a)) = (rootElt D R s i (.ofAdd a))⁻¹ := by
  rw [ofAdd_neg, map_inv]

omit [DecidableEq I] in
/-- The inverse of `x_i(u) x_{-i}(-1/u) x_i(u)`. -/
lemma weylElt_neg (i : I) (u : Rˣ) : weylElt D i (-u) = (weylElt D i u)⁻¹ := by
  rw [weylElt, weylElt, inv_neg, Units.val_neg, Units.val_neg, rootElt_neg, rootElt_neg,
    mul_inv_rev, mul_inv_rev, mul_assoc]

end ComplementaryLemmas.KacMoodyGroup
