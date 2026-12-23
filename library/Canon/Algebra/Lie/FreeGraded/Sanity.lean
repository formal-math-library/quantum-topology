import Canon.Algebra.Lie.FreeGraded
import Canon.Lemmas.Algebra.Lie.FreeGraded

/-!
# Tests for the grading of a free Lie algebra

Generators have degree one and no other degree, the bracket of two distinct generators is a
nonzero element of degree two, the bracket adds degrees, the homogeneous parts span the free
Lie algebra and, over a field of characteristic zero, it is their direct sum. The map to the
noncommutative polynomials respects degrees and is injective in characteristic zero, by the
Dynkin–Specht–Wever identity. For two generators the parts of degrees one to five have the
dimensions `2`, `1`, `2`, `3` and `6`.
-/

namespace FreeLieAlgebra.gradedPart.Sanity

variable {R : Type*} [CommRing R] {X : Type*}

/-! ### Examples and values -/

/-- Example: a generator is homogeneous of degree one. -/
theorem of_mem_one (x : X) : of R x ∈ gradedPart R X 1 :=
  of_mem_gradedPart_one x

/-- Example: the bracket of two generators is homogeneous of degree two. -/
theorem lie_of_of_mem_two (x y : X) : ⁅of R x, of R y⁆ ∈ gradedPart R X 2 :=
  lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one x) (of_mem_gradedPart_one y)

/-- Example: an iterated bracket `⁅x, ⁅y, z⁆⁆` of three generators is the Lie monomial of the
bracketing pattern `x * (y * z)` and is homogeneous of degree three. -/
theorem lie_of_lie_of_of_mem_three (x y z : X) :
    monomial R X (FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z)) =
        ⁅of R x, ⁅of R y, of R z⁆⁆ ∧
      ⁅of R x, ⁅of R y, of R z⁆⁆ ∈ gradedPart R X 3 :=
  ⟨rfl, lie_mem_gradedPart (p := 1) (q := 2) (of_mem_gradedPart_one x)
    (lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one y) (of_mem_gradedPart_one z))⟩

/-- The noncommutative polynomial of the bracket of two generators is the commutator of the two
variables. -/
theorem toFreeAlgebra_lie_of_of (x y : X) :
    toFreeAlgebra R X ⁅of R x, of R y⁆ =
      FreeAlgebra.ι R x * FreeAlgebra.ι R y - FreeAlgebra.ι R y * FreeAlgebra.ι R x := by
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, toFreeAlgebra_of]

/-- The Lie monomial of the pattern `x * y` is the bracket of `x` with `y`, in this order: its
noncommutative polynomial begins with the word `x y`. -/
theorem toFreeAlgebra_monomial_of_mul_of (x y : X) :
    toFreeAlgebra R X (monomial R X (FreeMagma.of x * FreeMagma.of y)) =
      FreeAlgebra.ι R x * FreeAlgebra.ι R y - FreeAlgebra.ι R y * FreeAlgebra.ι R x :=
  toFreeAlgebra_lie_of_of x y

/-- The map to the noncommutative polynomials sends a generator to its variable. -/
theorem toFreeAlgebra_of_eq (x : X) : toFreeAlgebra R X (of R x) = FreeAlgebra.ι R x :=
  toFreeAlgebra_of x

/-- A generator is not zero. -/
theorem of_ne_zero [Nontrivial R] (x : X) : of R x ≠ 0 :=
  FreeLieAlgebra.of_ne_zero x

/-- Value: the bracket of two distinct generators is not zero. -/
theorem lie_of_of_ne_zero [Nontrivial R] {x y : X} (hxy : x ≠ y) : ⁅of R x, of R y⁆ ≠ 0 :=
  FreeLieAlgebra.lie_of_of_ne_zero hxy

/-- A generator is homogeneous of degree `n` only for `n = 1`. -/
theorem of_mem_iff [Nontrivial R] (x : X) (n : ℕ) : of R x ∈ gradedPart R X n ↔ n = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ of_mem_gradedPart_one x⟩
  by_contra hn
  have h1 := toFreeAlgebra_mem_gradedPart h
  have h2 := toFreeAlgebra_mem_gradedPart (of_mem_gradedPart_one (R := R) x)
  have h3 := FreeAlgebra.eq_zero_of_mem_gradedPart_of_mem_gradedPart hn h1 h2
  rw [toFreeAlgebra_of] at h3
  exact FreeAlgebra.ι_ne_zero x h3

/-- Fails: a generator is not homogeneous of degree two. -/
theorem of_notMem_two [Nontrivial R] (x : X) : of R x ∉ gradedPart R X 2 := fun h =>
  absurd ((of_mem_iff x 2).mp h) (by decide)

/-- Fails: the bracket of two distinct generators is not homogeneous of degree one. -/
theorem lie_of_of_notMem_one [Nontrivial R] {x y : X} (hxy : x ≠ y) :
    ⁅of R x, of R y⁆ ∉ gradedPart R X 1 := by
  intro h
  have h1 := toFreeAlgebra_mem_gradedPart h
  have h2 := toFreeAlgebra_mem_gradedPart (lie_of_of_mem_two (R := R) x y)
  have h3 := FreeAlgebra.eq_zero_of_mem_gradedPart_of_mem_gradedPart (by decide) h1 h2
  rw [toFreeAlgebra_lie_of_of, sub_eq_zero] at h3
  exact FreeAlgebra.ι_mul_ι_ne_ι_mul_ι hxy h3

/-! ### Properties -/

/-- There is nothing in degree zero. -/
theorem zero : gradedPart R X 0 = ⊥ :=
  gradedPart_zero

/-- The part of degree one is spanned by the generators. -/
theorem one : gradedPart R X 1 = Submodule.span R (Set.range (of R)) :=
  gradedPart_one

/-- The bracket adds degrees. -/
theorem lie_mem {p q : ℕ} {a b : FreeLieAlgebra R X} (ha : a ∈ gradedPart R X p)
    (hb : b ∈ gradedPart R X q) : ⁅a, b⁆ ∈ gradedPart R X (p + q) :=
  lie_mem_gradedPart ha hb

/-- The homogeneous parts span the free Lie algebra. -/
theorem iSup_eq_top : ⨆ n, gradedPart R X n = ⊤ :=
  iSup_gradedPart

/-- Left-normed brackets span: the part of degree `n + 2` is spanned by the brackets `⁅s, x⁆` of
the elements `s` of degree `n + 1` with the generators `x`. -/
theorem succ_eq_span_lie_of (n : ℕ) :
    gradedPart R X (n + 2) = Submodule.span R
      ((fun p : FreeLieAlgebra R X × X => ⁅p.1, of R p.2⁆) ''
        {p | p.1 ∈ gradedPart R X (n + 1)}) := by
  rw [gradedPart_succ_eq_leftNormed, gradedPart_succ_eq_leftNormed, leftNormed]

/-- For one generator the part of degree one consists of the multiples of the generator, and the
noncommutative polynomial of a multiple is the same multiple of the variable. -/
theorem exists_smul_of_mem_one (ℓ : FreeLieAlgebra R Unit) (hℓ : ℓ ∈ gradedPart R Unit 1) :
    ∃ r : R, r • of R () = ℓ ∧ toFreeAlgebra R Unit ℓ = r • FreeAlgebra.ι R () := by
  rw [gradedPart_one, Set.range_unique, Submodule.mem_span_singleton] at hℓ
  obtain ⟨r, rfl⟩ := hℓ
  exact ⟨r, rfl, by rw [map_smul, toFreeAlgebra_of_eq]⟩

/-- The map to the noncommutative polynomials respects degrees: the polynomial of a Lie element
of degree `n` is homogeneous of degree `n`. -/
theorem toFreeAlgebra_mem {n : ℕ} {ℓ : FreeLieAlgebra R X} (hℓ : ℓ ∈ gradedPart R X n) :
    toFreeAlgebra R X ℓ ∈ FreeAlgebra.gradedPart R X n :=
  toFreeAlgebra_mem_gradedPart hℓ

/-- The Dynkin–Specht–Wever identity: bracketing the words of the noncommutative polynomial of a
Lie element of degree `n` from the right, `x₁ ⋯ xₙ ↦ ⁅x₁, ⁅x₂, … ⁅xₙ₋₁, xₙ⁆⁆⁆`, gives `n` times
the element. -/
theorem dynkin_toFreeAlgebra {n : ℕ} {ℓ : FreeLieAlgebra R X} (hℓ : ℓ ∈ gradedPart R X n) :
    dynkin R X (toFreeAlgebra R X ℓ) = n • ℓ :=
  dynkin_toFreeAlgebra_of_mem hℓ

/-- Value: the right-normed bracketing of the word `x * y` is `⁅x, y⁆`, and that of the
commutator `x * y - y * x` is `2 • ⁅x, y⁆`. -/
theorem dynkin_ι_mul_ι (x y : X) :
    dynkin R X (FreeAlgebra.ι R x * FreeAlgebra.ι R y) = ⁅of R x, of R y⁆ ∧
      dynkin R X (FreeAlgebra.ι R x * FreeAlgebra.ι R y - FreeAlgebra.ι R y * FreeAlgebra.ι R x) =
        2 • ⁅of R x, of R y⁆ := by
  have h : ∀ a b : X, dynkin R X (FreeAlgebra.ι R a * FreeAlgebra.ι R b) = ⁅of R a, of R b⁆ := by
    intro a b
    rw [dynkin_mul, ← toFreeAlgebra_of, ← toFreeAlgebra_of, algebraMapInv_toFreeAlgebra,
      zero_smul, add_zero, adjointRep_toFreeAlgebra, dynkin_toFreeAlgebra_of, LieAlgebra.ad_apply]
  refine ⟨h x y, ?_⟩
  rw [map_sub, h x y, h y x, ← lie_skew (of R y) (of R x), sub_neg_eq_add, two_nsmul]

/-! ### Dimensions -/

section Field

variable {K : Type*} [Field K]

/-- Value: for finitely many generators the part of degree one has the generators as a basis, so
its dimension is their number; for two generators it is `2`. -/
theorem finrank_one [Fintype X] : Module.finrank K (gradedPart K X 1) = Fintype.card X :=
  finrank_gradedPart_one

/-- Value: for two generators `x`, `y` the part of degree two is the line spanned by `⁅x, y⁆`;
its dimension is `1`. -/
theorem finrank_two_fin_two :
    gradedPart K (Fin 2) 2 = Submodule.span K {⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆} ∧
      Module.finrank K (gradedPart K (Fin 2) 2) = 1 :=
  ⟨gradedPart_two_fin_two, finrank_gradedPart_two_fin_two⟩

/-- Value: for two generators `x`, `y` the part of degree three has the basis `⁅⁅x, y⁆, x⁆`,
`⁅⁅x, y⁆, y⁆`; its dimension is `2`. -/
theorem finrank_three_fin_two :
    gradedPart K (Fin 2) 3 = Submodule.span K (Set.range
      ![⁅⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K (0 : Fin 2)⁆,
        ⁅⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K (1 : Fin 2)⁆]) ∧
      Module.finrank K (gradedPart K (Fin 2) 3) = 2 :=
  ⟨gradedPart_three_fin_two, finrank_gradedPart_three_fin_two⟩

/-- A word of length four, as a basis vector of the noncommutative polynomials. -/
theorem word_four {X : Type*} (a b c d : X) :
    FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c * FreeAlgebra.ι K d =
      FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList [a, b, c, d]) := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
  simp [mul_assoc]

/-- A word of length five, as a basis vector of the noncommutative polynomials. -/
theorem word_five {X : Type*} (a b c d e : X) :
    FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c * FreeAlgebra.ι K d *
        FreeAlgebra.ι K e =
      FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList [a, b, c, d, e]) := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
  simp [mul_assoc]

/-- When finitely many elements span a part, their brackets with the generators span the next. -/
theorem succ_eq_span_range {X ι : Type*} {n : ℕ} {v : ι → FreeLieAlgebra K X}
    (h : gradedPart K X (n + 1) = Submodule.span K (Set.range v)) :
    gradedPart K X (n + 2) =
      Submodule.span K (Set.range fun p : ι × X => ⁅v p.1, of K p.2⁆) := by
  rw [succ_eq_span_lie_of, h]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨⟨s, i⟩, hs, rfl⟩
    change s ∈ Submodule.span K (Set.range v) at hs
    change ⁅s, of K i⁆ ∈ _
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨j, rfl⟩ := hs
      exact Submodule.subset_span ⟨(j, i), rfl⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
    | smul r a _ ha => simpa using Submodule.smul_mem _ r ha
  · rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨(v p.1, p.2), Submodule.subset_span ⟨p.1, rfl⟩, rfl⟩

/-- Value: for two generators `x`, `y` the part of degree four has the basis `⁅⁅⁅x, y⁆, x⁆, x⁆`,
`⁅⁅⁅x, y⁆, x⁆, y⁆`, `⁅⁅⁅x, y⁆, y⁆, y⁆`; its dimension is `3`. -/
theorem finrank_four_fin_two : let x := of K (0 : Fin 2); let y := of K (1 : Fin 2)
    gradedPart K (Fin 2) 4 = Submodule.span K (Set.range
      ![⁅⁅⁅x, y⁆, x⁆, x⁆, ⁅⁅⁅x, y⁆, x⁆, y⁆, ⁅⁅⁅x, y⁆, y⁆, y⁆]) ∧
      Module.finrank K (gradedPart K (Fin 2) 4) = 3 := by
  intro x y
  have hs : gradedPart K (Fin 2) 4 = Submodule.span K (Set.range
      ![⁅⁅⁅x, y⁆, x⁆, x⁆, ⁅⁅⁅x, y⁆, x⁆, y⁆, ⁅⁅⁅x, y⁆, y⁆, y⁆]) := by
    have h : ⁅⁅⁅x, y⁆, y⁆, x⁆ = ⁅⁅⁅x, y⁆, x⁆, y⁆ := by
      have h1 := leibniz_lie ⁅x, y⁆ x y
      rw [lie_self, ← lie_skew x ⁅⁅x, y⁆, y⁆] at h1
      exact (add_neg_eq_zero.1 h1.symm).symm
    rw [succ_eq_span_range finrank_three_fin_two.1]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      fin_cases i <;> fin_cases j
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨1, h.symm⟩, Submodule.subset_span ⟨2, rfl⟩]
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      exacts [Submodule.subset_span ⟨(0, 0), rfl⟩, Submodule.subset_span ⟨(0, 1), rfl⟩,
        Submodule.subset_span ⟨(1, 1), rfl⟩]
  refine ⟨hs, ?_⟩
  rw [hs, finrank_span_eq_card, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro g h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  have h1 := congrArg (toFreeAlgebra K (Fin 2)) h
  simp only [x, y, map_add, map_smul, toFreeAlgebra_lie, toFreeAlgebra_of, map_zero, sub_mul,
    mul_sub, ← mul_assoc, word_four] at h1
  have h2 := fun w => congrArg (fun t => (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr t w) h1
  classical
  simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, map_zero, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, Finsupp.single_apply] at h2
  have h3 := h2 (FreeMonoid.ofList [0, 0, 0, 1])
  have h4 := h2 (FreeMonoid.ofList [0, 0, 1, 1])
  have h5 := h2 (FreeMonoid.ofList [0, 1, 1, 1])
  simp only [FreeMonoid.ofList.injective.eq_iff] at h3 h4 h5
  simp at h3 h4 h5
  intro i
  fin_cases i <;> assumption

/-- Value: for two generators `x`, `y` the part of degree five has dimension `6`: its basis are the
brackets of the three basis elements of degree four with `x` and `y`. -/
theorem finrank_five_fin_two : let x := of K (0 : Fin 2); let y := of K (1 : Fin 2)
    gradedPart K (Fin 2) 5 = Submodule.span K (Set.range
      ![⁅⁅⁅⁅x, y⁆, x⁆, x⁆, x⁆, ⁅⁅⁅⁅x, y⁆, x⁆, x⁆, y⁆, ⁅⁅⁅⁅x, y⁆, x⁆, y⁆, x⁆,
        ⁅⁅⁅⁅x, y⁆, x⁆, y⁆, y⁆, ⁅⁅⁅⁅x, y⁆, y⁆, y⁆, x⁆, ⁅⁅⁅⁅x, y⁆, y⁆, y⁆, y⁆]) ∧
      Module.finrank K (gradedPart K (Fin 2) 5) = 6 := by
  intro x y
  have hs : gradedPart K (Fin 2) 5 = Submodule.span K (Set.range
      ![⁅⁅⁅⁅x, y⁆, x⁆, x⁆, x⁆, ⁅⁅⁅⁅x, y⁆, x⁆, x⁆, y⁆, ⁅⁅⁅⁅x, y⁆, x⁆, y⁆, x⁆,
        ⁅⁅⁅⁅x, y⁆, x⁆, y⁆, y⁆, ⁅⁅⁅⁅x, y⁆, y⁆, y⁆, x⁆, ⁅⁅⁅⁅x, y⁆, y⁆, y⁆, y⁆]) := by
    rw [succ_eq_span_range finrank_four_fin_two.1]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      fin_cases i <;> fin_cases j
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩,
        Submodule.subset_span ⟨4, rfl⟩, Submodule.subset_span ⟨5, rfl⟩]
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      exacts [Submodule.subset_span ⟨(0, 0), rfl⟩, Submodule.subset_span ⟨(0, 1), rfl⟩,
        Submodule.subset_span ⟨(1, 0), rfl⟩, Submodule.subset_span ⟨(1, 1), rfl⟩,
        Submodule.subset_span ⟨(2, 0), rfl⟩, Submodule.subset_span ⟨(2, 1), rfl⟩]
  refine ⟨hs, ?_⟩
  rw [hs, finrank_span_eq_card, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro g h
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  have h1 := congrArg (toFreeAlgebra K (Fin 2)) h
  simp only [x, y, map_add, map_smul, toFreeAlgebra_lie, toFreeAlgebra_of, map_zero, sub_mul,
    mul_sub, ← mul_assoc, word_five] at h1
  have h2 := fun w => congrArg (fun t => (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr t w) h1
  classical
  simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, map_zero, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, Finsupp.single_apply] at h2
  have h3 := h2 (FreeMonoid.ofList [0, 0, 0, 0, 1])
  have h4 := h2 (FreeMonoid.ofList [0, 0, 1, 1, 0])
  have h5 := h2 (FreeMonoid.ofList [0, 0, 0, 1, 1])
  have h6 := h2 (FreeMonoid.ofList [1, 0, 0, 1, 1])
  have h7 := h2 (FreeMonoid.ofList [0, 0, 1, 1, 1])
  have h8 := h2 (FreeMonoid.ofList [0, 1, 1, 1, 1])
  simp only [FreeMonoid.ofList.injective.eq_iff] at h3 h4 h5 h6 h7 h8
  simp at h3 h4 h5 h6 h7 h8
  have h9 : g 1 = 0 := by simpa [h4] using h5
  have h10 : g 4 = 0 := by simpa [h6] using h7
  intro i
  fin_cases i <;> assumption

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero the free Lie algebra is the direct sum of its homogeneous
parts. -/
theorem isInternal : DirectSum.IsInternal (gradedPart K X) :=
  isInternal_gradedPart

/-- Over a field of characteristic zero two Lie elements of the same degree with the same
noncommutative polynomial are equal. -/
theorem eq_of_toFreeAlgebra_eq {n : ℕ} {ℓ ℓ' : FreeLieAlgebra K X} (hℓ : ℓ ∈ gradedPart K X n)
    (hℓ' : ℓ' ∈ gradedPart K X n) (h : toFreeAlgebra K X ℓ = toFreeAlgebra K X ℓ') : ℓ = ℓ' :=
  FreeLieAlgebra.eq_of_toFreeAlgebra_eq hℓ hℓ' h

/-- Over a field of characteristic zero the map to the noncommutative polynomials is injective:
it embeds the free Lie algebra in the noncommutative polynomials, with the commutator as
bracket. -/
theorem toFreeAlgebra_injective : Function.Injective (toFreeAlgebra K X) :=
  FreeLieAlgebra.toFreeAlgebra_injective

end CharZero

end FreeLieAlgebra.gradedPart.Sanity
