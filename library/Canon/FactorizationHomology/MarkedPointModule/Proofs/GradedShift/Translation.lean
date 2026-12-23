/-
The group algebra of the integers, its characters, and the sum of the two.
-/
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Translations of the group algebra of the integers

Let `R` be the group algebra of the integers, that is, the Laurent polynomials, and let `K` be the
quotient of `R` that a character `χ` of the integers is.  Up to multiples of the difference between
a translation and its value on `K`, the endomorphisms of `K ⊞ R` have dimension at most three: there
is no map from `K` to `R`.

* `GradedShift.regular`, `GradedShift.character`, `GradedShift.total`: the representations `R`, `K`
  and `K ⊞ R` of the integers.
* `GradedShift.exact_toCharacter`: `K` is `R` modulo the differences.
* `GradedShift.finite_and_finrank_le`: the endomorphisms of `K ⊞ R` up to differences.
-/

open CategoryTheory Limits
open scoped MonoidAlgebra

noncomputable section

namespace FactorizationHomology.GradedShift

/-- The complex representations of the integers, the vector spaces with an automorphism. -/
abbrev Reps : Type 1 :=
  Rep.{0} ℂ (Multiplicative ℤ)

/-- The translation by `n`, as an endomorphism. -/
abbrev translation (X : Reps) (n : ℤ) : X ⟶ X :=
  X.applyAsHom (Multiplicative.ofAdd n)

/-- The group algebra of the integers. -/
abbrev regular : Reps :=
  Rep.leftRegular ℂ (Multiplicative ℤ)

theorem translation_regular (n : ℤ) (w : ℂ[Multiplicative ℤ]) :
    (translation regular n).hom w = MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : ℂ) * w := by
  change Representation.ofMulAction ℂ (Multiplicative ℤ) (Multiplicative ℤ) _ w = _
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | single g a => simp

theorem regular_hom_ext {X : Reps} {f g : regular ⟶ X}
    (h : f.hom (1 : ℂ[Multiplicative ℤ]) = g.hom (1 : ℂ[Multiplicative ℤ])) : f = g :=
  (Rep.leftRegularHomEquiv X).injective h

theorem leftRegularHom_one {X : Reps} (x : X.V) :
    (Rep.leftRegularHom X x).hom (1 : ℂ[Multiplicative ℤ]) = x :=
  (Rep.leftRegularHomEquiv X).apply_symm_apply x

variable (χ : Multiplicative ℤ →* ℂ)

/-- The line on which the translation by `-n` is the value of the character at `n`. -/
abbrev character : Reps :=
  Rep.of (X := ℂ) (ρ :=
    { toFun := fun g => χ g⁻¹ • 1
      map_one' := by simp
      map_mul' := fun g h => by rw [mul_inv, map_mul, smul_mul_smul_comm, mul_one] })

/-- The map from the group algebra to the character that sends `1` to `1`. -/
abbrev toCharacter : regular ⟶ character χ :=
  Rep.leftRegularHom (character χ) (1 : ℂ)

/-- The difference between the translation by `-1` and its value on the character. -/
def difference (X : Reps) : X ⟶ X :=
  translation X (-1) - χ (Multiplicative.ofAdd 1) • 𝟙 X

theorem difference_comp {X Y : Reps} (f : X ⟶ Y) : difference χ X ≫ f = f ≫ difference χ Y := by
  rw [difference, Preadditive.sub_comp, Rep.applyAsHom_comm, Linear.smul_comp, Category.id_comp,
    difference, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id]

theorem difference_character : difference χ (character χ) = 0 := by
  ext
  exact sub_eq_zero.2 rfl

theorem difference_comp_toCharacter : difference χ regular ≫ toCharacter χ = 0 := by
  rw [difference_comp, difference_character, comp_zero]

/-- The difference is injective on the group algebra. -/
theorem eq_zero_of_difference_eq_zero {w : regular.V} (h : (difference χ regular).hom w = 0) :
    w = 0 := by
  have h1 : (MonoidAlgebra.single (Multiplicative.ofAdd (-1)) (1 : ℂ) -
      algebraMap ℂ ℂ[Multiplicative ℤ] (χ (Multiplicative.ofAdd 1))) *
        (w : ℂ[Multiplicative ℤ]) = 0 := by
    rw [sub_mul, ← translation_regular, ← Algebra.smul_def]
    exact h
  refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
  have := congrArg (fun x => x.coeff (Multiplicative.ofAdd (-1))) h2
  simp at this

theorem difference_single (n : ℤ) :
    (difference χ regular).hom (MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : ℂ)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (n - 1)) (1 : ℂ) -
        χ (Multiplicative.ofAdd 1) • MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : ℂ) := by
  change (translation regular (-1)).hom _ - _ = _
  rw [translation_regular, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, neg_add_eq_sub]
  rfl

/-- Every element of the group algebra is a scalar up to a difference. -/
theorem exists_eq_smul_one_add_difference (w : regular.V) :
    ∃ (z : ℂ) (u : regular.V),
      w = z • (1 : ℂ[Multiplicative ℤ]) + (difference χ regular).hom u := by
  suffices h : ∀ n : ℤ, ∃ (z : ℂ) (u : regular.V),
      MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : ℂ) =
        z • (1 : ℂ[Multiplicative ℤ]) + (difference χ regular).hom u by
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨z, u, hu⟩ := hx
      obtain ⟨z', u', hu'⟩ := hy
      refine ⟨z + z', u + u', ?_⟩
      rw [hu, hu', map_add, add_smul]
      abel
    | single g a =>
      obtain ⟨z, u, hu⟩ := h (Multiplicative.toAdd g)
      refine ⟨a * z, a • u, ?_⟩
      rw [map_smul, mul_smul, ← smul_add, ← hu]
      simp
  intro n
  induction n with
  | zero => exact ⟨1, 0, by simp [MonoidAlgebra.one_def]⟩
  | succ n ih =>
    obtain ⟨z, u, hu⟩ := ih
    have h1 : χ (Multiplicative.ofAdd (-1)) * χ (Multiplicative.ofAdd 1) = 1 := by
      rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    have h2 := difference_single χ (n + 1)
    rw [add_sub_cancel_right, hu] at h2
    refine ⟨χ (Multiplicative.ofAdd (-1)) * z, χ (Multiplicative.ofAdd (-1)) •
      (u - MonoidAlgebra.single (Multiplicative.ofAdd ((n : ℤ) + 1)) (1 : ℂ)), ?_⟩
    rw [map_smul, map_sub, h2, mul_smul, ← smul_add, ← add_sub_assoc, sub_sub_cancel, smul_smul, h1,
      one_smul]
  | pred n ih =>
    obtain ⟨z, u, hu⟩ := ih
    have h2 := difference_single χ (-n)
    refine ⟨χ (Multiplicative.ofAdd 1) * z, χ (Multiplicative.ofAdd 1) • u +
      MonoidAlgebra.single (Multiplicative.ofAdd (-n : ℤ)) (1 : ℂ), ?_⟩
    rw [map_add, map_smul, h2, hu, mul_smul, ← add_assoc, ← smul_add, add_sub_cancel]

theorem toCharacter_smul_one (z : ℂ) :
    (toCharacter χ).hom (z • (1 : ℂ[Multiplicative ℤ])) = z :=
  (map_smul _ _ _).trans ((congrArg (fun v : ℂ => z • v)
    (leftRegularHom_one (X := character χ) (1 : ℂ))).trans (mul_one z))

instance : Epi (toCharacter χ) :=
  (Rep.epi_iff_surjective _).2 fun z => ⟨_, toCharacter_smul_one χ z⟩

/-- The character is the group algebra modulo the differences. -/
theorem exact_toCharacter : (ShortComplex.mk (difference χ regular) (toCharacter χ)
    (difference_comp_toCharacter χ)).Exact := by
  refine (ShortComplex.exact_map_iff_of_faithful _ (forget₂ Reps (ModuleCat ℂ))).1 ?_
  refine (ShortComplex.moduleCat_exact_iff _).2 fun w hw => ?_
  obtain ⟨z, u, rfl⟩ := exists_eq_smul_one_add_difference χ w
  have h1 : (toCharacter χ).hom ((difference χ regular).hom u) = 0 :=
    congrArg (fun f => f.hom u) (difference_comp_toCharacter χ)
  have h2 : z = 0 := by
    refine Eq.trans ?_ hw
    refine Eq.symm ((map_add (toCharacter χ).hom _ _).trans ?_)
    rw [h1, toCharacter_smul_one, add_zero]
  exact ⟨u, by rw [h2, zero_smul, zero_add]; rfl⟩

theorem exists_eq_smul_id (f : character χ ⟶ character χ) : ∃ z : ℂ, f = z • 𝟙 _ := by
  refine ⟨f.hom (1 : ℂ), Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))⟩
  exact (mul_one (f.hom (1 : ℂ) : ℂ)).symm

/-- There is no map from the character to the group algebra. -/
theorem eq_zero_of_character_hom (f : character χ ⟶ regular) : f = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))
  refine eq_zero_of_difference_eq_zero χ ?_
  refine (congrArg (fun g => g.hom w) (difference_comp χ f)).symm.trans ?_
  rw [difference_character, zero_comp]
  rfl

theorem exists_eq_smul_toCharacter (f : regular ⟶ character χ) :
    ∃ z : ℂ, f = z • toCharacter χ := by
  refine ⟨f.hom (1 : ℂ[Multiplicative ℤ]), regular_hom_ext ?_⟩
  refine Eq.symm (Eq.trans (congrArg (fun v : ℂ => f.hom (1 : ℂ[Multiplicative ℤ]) • v)
    (leftRegularHom_one (X := character χ) (1 : ℂ))) ?_)
  exact mul_one (f.hom (1 : ℂ[Multiplicative ℤ]) : ℂ)

theorem exists_eq_smul_id_add_difference (f : regular ⟶ regular) :
    ∃ (z : ℂ) (h : regular ⟶ regular), f = z • 𝟙 _ + h ≫ difference χ regular := by
  obtain ⟨z, u, hu⟩ := exists_eq_smul_one_add_difference χ (f.hom (1 : ℂ[Multiplicative ℤ]))
  refine ⟨z, Rep.leftRegularHom regular u, regular_hom_ext (hu.trans ?_)⟩
  exact congrArg (fun v => z • (1 : ℂ[Multiplicative ℤ]) + (difference χ regular).hom v)
    (leftRegularHom_one u).symm

/-- The sum of the character and the group algebra. -/
abbrev total : Reps :=
  character χ ⊞ regular

/-- The endomorphisms of the sum are spanned by three of them up to differences. -/
theorem exists_eq_add_difference (f : total χ ⟶ total χ) :
    ∃ (x y z : ℂ) (h : total χ ⟶ total χ),
      f = x • (biprod.fst ≫ biprod.inl) + y • (biprod.snd ≫ toCharacter χ ≫ biprod.inl) +
        z • (biprod.snd ≫ biprod.inr) + h ≫ difference χ (total χ) := by
  obtain ⟨x, hx⟩ := exists_eq_smul_id χ (biprod.inl ≫ f ≫ biprod.fst)
  obtain ⟨y, hy⟩ := exists_eq_smul_toCharacter χ (biprod.inr ≫ f ≫ biprod.fst)
  obtain ⟨z, h, hz⟩ := exists_eq_smul_id_add_difference χ (biprod.inr ≫ f ≫ biprod.snd)
  have h0 := eq_zero_of_character_hom χ (biprod.inl ≫ f ≫ biprod.snd)
  refine ⟨x, y, z, biprod.snd ≫ h ≫ biprod.inr, ?_⟩
  refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_)
  · simp [hx]
  · simp [h0]
  · simp [hy, difference_comp]
  · simp [hz, difference_comp]

/-- Up to differences, the endomorphisms of the sum have dimension at most `3`. -/
theorem finite_and_finrank_le {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {Φ : (total χ ⟶ total χ) →ₗ[ℂ] Q} (hΦ : Function.Surjective Φ)
    (h : ∀ f, Φ (f ≫ difference χ (total χ)) = 0) :
    Module.Finite ℂ Q ∧ Module.finrank ℂ Q ≤ 3 := by
  let ψ : (Fin 3 → ℂ) →ₗ[ℂ] Q := Fintype.linearCombination ℂ ![Φ (biprod.fst ≫ biprod.inl),
    Φ (biprod.snd ≫ toCharacter χ ≫ biprod.inl), Φ (biprod.snd ≫ biprod.inr)]
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨f, rfl⟩ := hΦ q
    obtain ⟨x, y, z, g, rfl⟩ := exists_eq_add_difference χ f
    refine ⟨![x, y, z], ?_⟩
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, h, add_zero]
    simp [ψ, Fintype.linearCombination_apply, Fin.sum_univ_three]
  refine ⟨Module.Finite.of_surjective ψ hψ, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective hψ

end FactorizationHomology.GradedShift
