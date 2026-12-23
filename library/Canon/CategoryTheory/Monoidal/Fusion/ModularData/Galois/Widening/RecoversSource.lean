import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Galois.Sanity

noncomputable section
open Matrix
namespace GaloisSanity

/-- The printed fusion rules hold in the fusion algebra at the Galois field:
`(1 ⊗ X_i)(1 ⊗ X_j) = ∑_k n^k_{i,j} (1 ⊗ X_k)`.
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
theorem galoisFusionAlgebra_printed_relation {L : Type*} [Fintype L] [DecidableEq L]
    {Λ : LabelSet L} (F : ModularFusionRule Λ) (N : L → Matrix L L ℤ)
    (hN : ∀ i j k, (N i j k : ℚ) = F.N i j k) (i j : L) :
    ((1 : F.eigenvalueField) ⊗ₜ[ℤ] (Ideal.Quotient.mk _ (MvPolynomial.X i) : Λ.FusionRing N) :
      F.galoisFusionAlgebra N hN) * (1 ⊗ₜ[ℤ] Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      ∑ k, N i j k • ((1 : F.eigenvalueField) ⊗ₜ[ℤ]
        (Ideal.Quotient.mk _ (MvPolynomial.X k) : Λ.FusionRing N)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul]
  have h : (Ideal.Quotient.mk (Ideal.span (Λ.fusionRelations N))
      (MvPolynomial.X i * MvPolynomial.X j)) = Ideal.Quotient.mk _
        (∑ k, MvPolynomial.C (N i j k) * MvPolynomial.X k) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
  rw [h, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.C_mul', map_zsmul, TensorProduct.tmul_smul]

/-- The `0`th fusion matrix of a modular fusion rule is the identity, `n^k_{0,j} = δ_{jk}`
(printed after (2.1)), read in integral fusion matrices equal to the rule's.

See more: rowell-stong-wang-classification-mtc, Definition 2.1(2).
Catalogue: qt-def-fusion-ring-2. -/
theorem intN_unit_apply {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) (N : L → Matrix L L ℤ) (hN : ∀ i j k, (N i j k : ℚ) = F.N i j k)
    (j k : L) : N Λ.unit j k = if j = k then 1 else 0 := by
  have hunit : (F.N Λ.unit).map ((↑) : ℚ → ℂ) = 1 := by
    set U := ((Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ • F.sTilde)
    have hΛ : (diagonal fun a => F.sTilde Λ.unit a / F.sTilde Λ.unit a) = 1 := by
      ext a b
      have ha : F.sTilde Λ.unit a ≠ 0 := by
        have h := congrFun (congrFun F.isSymm a) Λ.unit
        rw [transpose_apply] at h
        rw [h]; exact F.sTilde_ne_zero a
      by_cases hab : a = b
      · subst hab; simp [div_self ha]
      · simp [hab]
    have hv := F.verlinde Λ.unit
    rw [hΛ, Matrix.mul_one] at hv
    have hU : (F.N Λ.unit).map ((↑) : ℚ → ℂ) * U = U := by
      simp only [U, Matrix.mul_smul, hv]
    have hu := mem_unitaryGroup_iff.mp F.unitary
    calc (F.N Λ.unit).map ((↑) : ℚ → ℂ) = (F.N Λ.unit).map ((↑) : ℚ → ℂ) * (U * star U) := by
          rw [hu, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, hU, hu]
  have h := congrFun (congrFun hunit j) k
  rw [Matrix.map_apply, ← hN, one_apply] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- The clause `X_0 = 1` that the fusion ring adds to the printed relations is forced where the
`X_i` span, as the classes of simple objects span a Grothendieck ring (the print's gloss: `X_i`
is a class of simple objects, `X_i X_j` the tensor product): any family `y` in a commutative
ring that meets the printed relations `y_i y_j = ∑_k n^k_{i,j} y_k` alone and whose `ℤ`-span
holds `1` has `y_0 = 1`, and factors through the fusion algebra at the Galois field. The span is
a hypothesis that we add to the printed relation list as we read it; where the claim differs without it: the literal quotient
by the printed relations keeps the idempotent `1 - X_0`, killed by every `X_i` (an extra factor
`ℤ`, see `trivial_literal_X_ne_one`), which the Lean's ring drops and the print's gloss excludes.
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
theorem galoisFusionAlgebra_unit_forced {L : Type*} [Fintype L] [DecidableEq L]
    {Λ : LabelSet L} (F : ModularFusionRule Λ) (N : L → Matrix L L ℤ)
    (hN : ∀ i j k, (N i j k : ℚ) = F.N i j k) {A : Type*} [CommRing A] (y : L → A)
    (hrel : ∀ i j, y i * y j = ∑ k, (N i j k : A) * y k)
    (hspan : (1 : A) ∈ Submodule.span ℤ (Set.range y)) :
    y Λ.unit = 1 ∧ ∃ φ : F.galoisFusionAlgebra N hN →ₐ[ℤ] TensorProduct ℤ F.eigenvalueField A,
      ∀ i, φ ((1 : F.eigenvalueField) ⊗ₜ[ℤ] Ideal.Quotient.mk _ (MvPolynomial.X i)) =
        (1 : F.eigenvalueField) ⊗ₜ[ℤ] y i := by
  have hid : ∀ j, y Λ.unit * y j = y j := by
    intro j
    rw [hrel, Finset.sum_eq_single j]
    · rw [intN_unit_apply F N hN, if_pos rfl, Int.cast_one, one_mul]
    · intro k _ hk
      rw [intN_unit_apply F N hN, if_neg (Ne.symm hk), Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hall : ∀ a ∈ Submodule.span ℤ (Set.range y), y Λ.unit * a = a := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hid j
    | zero => rw [mul_zero]
    | add x z _ _ hx hz => rw [mul_add, hx, hz]
    | smul c x _ hx => rw [mul_smul_comm, hx]
  have h0 : y Λ.unit = 1 := by simpa using hall 1 hspan
  refine ⟨h0, ?_⟩
  have hker : ∀ a ∈ Ideal.span (Λ.fusionRelations N), MvPolynomial.aeval y a = 0 := by
    intro a ha
    refine (Submodule.span_le (p := RingHom.ker (MvPolynomial.aeval y : _ →ₐ[ℤ] A))).mpr
      ?_ ha
    rintro p (rfl | ⟨⟨i, j⟩, rfl⟩)
    · simp [h0]
    · simp [hrel]
  let ψ : Λ.FusionRing N →ₐ[ℤ] A := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval y) hker
  refine ⟨Algebra.TensorProduct.map (AlgHom.id ℤ F.eigenvalueField) ψ, fun i => ?_⟩
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  congr 1
  exact (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X y i)

/-- The integral fusion matrix `N₀ = (1)` is that of the trivial rule.

See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
theorem trivialN_cast (i j k : Unit) :
    (((fun _ => 1 : Unit → Matrix Unit Unit ℤ) i j k : ℤ) : ℚ) = trivialRule.N i j k := by
  simp [trivialRule]

/-- Rank one, where the two readings part: in the fusion algebra at the Galois field
of the trivial rule `1 ⊗ X₀ = 1`, while in the quotient of `ℤ[X₀]` by the printed relation
`X₀ X₀ = X₀` alone `X₀ ≠ 1` (the evaluation `X₀ ↦ 0` kills that relation).
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
theorem trivial_literal_X_ne_one :
    ((1 : trivialRule.eigenvalueField) ⊗ₜ[ℤ]
        (Ideal.Quotient.mk _ (MvPolynomial.X ()) : unitLabels.FusionRing fun _ => 1) :
      trivialRule.galoisFusionAlgebra (fun _ => 1) trivialN_cast) = 1 ∧
    Ideal.Quotient.mk (Ideal.span (Set.range fun p : Unit × Unit =>
        (MvPolynomial.X p.1 * MvPolynomial.X p.2 -
          ∑ k, MvPolynomial.C ((1 : Matrix Unit Unit ℤ) p.2 k) * MvPolynomial.X k :
          MvPolynomial Unit ℤ))) (MvPolynomial.X ()) ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · have h1 : (Ideal.Quotient.mk (Ideal.span (unitLabels.fusionRelations fun _ => 1))
        (MvPolynomial.X ())) = 1 := by
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    rw [h1, ← Algebra.TensorProduct.one_def]
  · have hker : ∀ a ∈ Ideal.span (Set.range fun p : Unit × Unit =>
        (MvPolynomial.X p.1 * MvPolynomial.X p.2 -
          ∑ k, MvPolynomial.C ((1 : Matrix Unit Unit ℤ) p.2 k) * MvPolynomial.X k :
          MvPolynomial Unit ℤ)), MvPolynomial.eval (fun _ => (0 : ℤ)) a = 0 := by
      intro a ha
      refine (Submodule.span_le (p := RingHom.ker (MvPolynomial.eval fun _ => (0 : ℤ)))).mpr
        ?_ ha
      rintro _ ⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩
      simp
    have := congrArg (Ideal.Quotient.lift _ (MvPolynomial.eval fun _ => (0 : ℤ)) hker) h
    simp at this

/-- The conductor is `0` exactly outside the regime treated in the source, that is, when no
`m ≥ 1` has `K_N ⊆ ℚ(ζ_m)`. Kronecker–Weber excludes this case for modular data, and the source
defines no conductor for it.
See more: rowell-stong-wang-classification-mtc, p.8, prose, following Theorem 2.5.
Catalogue: qt-def-conductor. -/
theorem conductor_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ) :
    M.conductor = 0 ↔
      ¬ ∃ m : ℕ, 0 < m ∧ M.galoisField ≤ IntermediateField.adjoin ℚ {z : ℂ | z ^ m = 1} := by
  rw [ModularSymbol.conductor, Nat.sInf_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h.1 (lt_irrefl 0)
    · rintro ⟨m, hm⟩
      exact (Set.eq_empty_iff_forall_notMem.mp h) m hm
  · intro h
    exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun m hm => h ⟨m, hm⟩)

/-- On the printed regime (some `m ≥ 1` with `K_N ⊆ ℚ(ζ_m)`, which the print takes from
Kronecker–Weber for modular data) the conductor is the printed value: the smallest such `m`.
Agrees with the source where such an `m` exists; where it does not, the Lean gives `0` and the
source defines nothing (`conductor_eq_zero_iff`).
See more: rowell-stong-wang-classification-mtc, p.8, prose, following Theorem 2.5.
Catalogue: qt-def-conductor. -/
theorem conductor_isLeast {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ)
    (h : ∃ m : ℕ, 0 < m ∧ M.galoisField ≤ IntermediateField.adjoin ℚ {z : ℂ | z ^ m = 1}) :
    IsLeast {m : ℕ | 0 < m ∧ M.galoisField ≤ IntermediateField.adjoin ℚ {z : ℂ | z ^ m = 1}}
      M.conductor :=
  ⟨Nat.sInf_mem h, fun _ hm => Nat.sInf_le hm⟩

end GaloisSanity
end
