/-
Tests for the adjectives of chain complexes of modules.
-/
import Canon.Homology.ChainComplexProperty
import Canon.Lemmas.Homology.SubmoduleComplex
import Mathlib.Data.Int.Interval

/-!
# Tests for bounded, bounded below, free, projective, finite and acyclic chain complexes

* the two-term complex `R → R` in degrees `1` and `0` given by right multiplication by `a` is
  bounded, bounded below, free, projective and finite, and it is acyclic exactly when right
  multiplication by `a` is bijective: for `a = 1` it is, for `a = 2` over the integers it is not;
* the complex with `ℤ` in every degree and zero differentials is free and projective, and is
  neither bounded, nor bounded below, nor finite, nor acyclic;
* the complex with `ℤ` in the degrees `n ≥ 0` is bounded below and not bounded; the complex with
  `ℤ` in the degrees `n ≤ 0` is neither;
* the complex with `ℤ / 2` in degree `0` is bounded and finite, and neither free nor projective
  over `ℤ`; the complex with `ℤ` in degree `1` alone is not acyclic;
* over the ring `ℤ × ℤ`, the complex with the ideal `ℤ × 0` in degree `0` is projective and not
  free;
* bounded complexes are bounded below, free ones are projective, a complex is bounded exactly
  when all but finitely many of its modules vanish, finite exactly when it is bounded and all
  its modules are finitely generated, and acyclic exactly when it is exact in every degree; the
  six properties are invariant under isomorphism of complexes.

The example complexes come from `Canon/Lemmas/Homology/SubmoduleComplex.lean`, which does not use
the definitions tested here.
-/

namespace ChainComplex

namespace PropertySanity

universe v u

open CategoryTheory CategoryTheory.Limits DirectSum

/-! ### The complex `R → R` given by right multiplication -/

/-- The two-term complex given by right multiplication by `a` is bounded. -/
theorem hasProperty_mulRight_bounded {R : Type u} [Ring R] (a : R) :
    HasProperty (mulRight a) 0 :=
  ⟨2, fun n hn => isZero_mulRight_X a (by rintro rfl; simp at hn) (by rintro rfl; simp at hn)⟩

/-- The two-term complex given by right multiplication by `a` is bounded below. -/
theorem hasProperty_mulRight_boundedBelow {R : Type u} [Ring R] (a : R) :
    HasProperty (mulRight a) 1 :=
  ⟨-1, fun n hn => isZero_mulRight_X a (by omega) (by omega)⟩

/-- The two-term complex given by right multiplication by `a` is free. -/
theorem hasProperty_mulRight_free {R : Type u} [Ring R] (a : R) :
    HasProperty (mulRight a) 2 :=
  free_mulRight_X a

/-- The two-term complex given by right multiplication by `a` is projective. -/
theorem hasProperty_mulRight_projective {R : Type u} [Ring R] (a : R) :
    HasProperty (mulRight a) 3 := fun n =>
  have := free_mulRight_X a n
  Module.Projective.of_free

/-- The two-term complex given by right multiplication by `a` is finite. -/
theorem hasProperty_mulRight_finite {R : Type u} [Ring R] (a : R) :
    HasProperty (mulRight a) 4 :=
  finite_directSum_mulRight a

/-- The two-term complex given by right multiplication by `a` is acyclic exactly when right
multiplication by `a` is injective and surjective. -/
theorem hasProperty_mulRight_acyclic_iff {R : Type u} [Ring R] (a : R) :
    HasProperty (mulRight a) 5 ↔
      (∀ r : R, r * a = 0 → r = 0) ∧ ∀ s : R, ∃ r : R, r * a = s :=
  isZero_homology_mulRight_iff a

/-- The complex `R → R` given by the identity is acyclic. -/
theorem hasProperty_mulRight_one_acyclic {R : Type u} [Ring R] :
    HasProperty (mulRight (1 : R)) 5 :=
  (hasProperty_mulRight_acyclic_iff 1).2 ⟨fun r hr => by simpa using hr, fun s => ⟨s, mul_one s⟩⟩

/-- The complex `ℤ → ℤ` given by multiplication by `2` is not acyclic: its homology in degree
`0` is `ℤ / 2`. -/
theorem not_hasProperty_mulRight_two_acyclic : ¬ HasProperty (mulRight (2 : ℤ)) 5 :=
  fun h => by
    obtain ⟨r, hr⟩ := ((hasProperty_mulRight_acyclic_iff (2 : ℤ)).1 h).2 1
    omega

/-- The complex `R → R` given by the zero map is not acyclic when `R` is not the zero ring. -/
theorem not_hasProperty_mulRight_zero_acyclic {R : Type u} [Ring R] [Nontrivial R] :
    ¬ HasProperty (mulRight (0 : R)) 5 := fun h =>
  one_ne_zero (((hasProperty_mulRight_acyclic_iff (0 : R)).1 h).1 1 (mul_zero 1))

/-! ### Complexes with zero differentials -/

/-- The complex with `ℤ` in every degree is free. -/
theorem hasProperty_constant_free : HasProperty (supported ℤ ℤ fun _ => True) 2 :=
  free_supported_X

/-- The complex with `ℤ` in every degree is projective. -/
theorem hasProperty_constant_projective :
    HasProperty (supported ℤ ℤ fun _ => True) 3 :=
  projective_supported_X

/-- The complex with `ℤ` in every degree is not bounded. -/
theorem not_hasProperty_constant_bounded :
    ¬ HasProperty (supported ℤ ℤ fun _ => True) 0 := by
  rintro ⟨N, h⟩
  rcases (isZero_supported_X_iff (R := ℤ) (M := ℤ) (P := fun _ => True) N).1
    (h N (le_abs_self N)) with h | h
  · exact h trivial
  · exact not_subsingleton ℤ h

/-- The complex with `ℤ` in every degree is not bounded below. -/
theorem not_hasProperty_constant_boundedBelow :
    ¬ HasProperty (supported ℤ ℤ fun _ => True) 1 := by
  rintro ⟨N, h⟩
  rcases (isZero_supported_X_iff (R := ℤ) (M := ℤ) (P := fun _ => True) N).1
    (h N le_rfl) with h | h
  · exact h trivial
  · exact not_subsingleton ℤ h

/-- The complex with `ℤ` in every degree is not finite, although each of its modules is
finitely generated. -/
theorem not_hasProperty_constant_finite :
    ¬ HasProperty (supported ℤ ℤ fun _ => True) 4 :=
  not_finite_directSum_supported (by simpa using Set.infinite_univ)

/-- The complex with `ℤ` in every degree and zero differentials is not acyclic. -/
theorem not_hasProperty_constant_acyclic :
    ¬ HasProperty (supported ℤ ℤ fun _ => True) 5 := fun h =>
  ((isZero_homology_supported_iff (R := ℤ) (M := ℤ) (P := fun _ => True) 0).1 (h 0)).elim
    (fun h => h trivial) (not_subsingleton ℤ)

/-- The complex with `ℤ` in the degrees `n ≥ 0` is bounded below. -/
theorem hasProperty_nonneg_boundedBelow :
    HasProperty (supported ℤ ℤ fun n => 0 ≤ n) 1 :=
  ⟨-1, fun n hn => (isZero_supported_X_iff n).2 (Or.inl (by omega))⟩

/-- The complex with `ℤ` in the degrees `n ≥ 0` is not bounded. -/
theorem not_hasProperty_nonneg_bounded :
    ¬ HasProperty (supported ℤ ℤ fun n => 0 ≤ n) 0 := by
  rintro ⟨N, h⟩
  rcases (isZero_supported_X_iff (R := ℤ) (M := ℤ) (P := fun n => 0 ≤ n) |N|).1
    (h |N| (by rw [abs_abs]; exact le_abs_self N)) with h | h
  · exact h (abs_nonneg N)
  · exact not_subsingleton ℤ h

/-- The complex with `ℤ` in the degrees `n ≤ 0` is not bounded below. -/
theorem not_hasProperty_nonpos_boundedBelow :
    ¬ HasProperty (supported ℤ ℤ fun n => n ≤ 0) 1 := by
  rintro ⟨N, h⟩
  rcases (isZero_supported_X_iff (R := ℤ) (M := ℤ) (P := fun n => n ≤ 0) (min N 0)).1
    (h _ (min_le_left N 0)) with h | h
  · exact h (min_le_right N 0)
  · exact not_subsingleton ℤ h

/-- The complex with `ℤ` in the degrees `n ≤ 0` is not bounded. -/
theorem not_hasProperty_nonpos_bounded :
    ¬ HasProperty (supported ℤ ℤ fun n => n ≤ 0) 0 := by
  rintro ⟨N, h⟩
  rcases (isZero_supported_X_iff (R := ℤ) (M := ℤ) (P := fun n => n ≤ 0) (-|N|)).1
    (h (-|N|) (by rw [abs_neg, abs_abs]; exact le_abs_self N)) with h | h
  · exact h (by simp)
  · exact not_subsingleton ℤ h

/-- The complex with `ℤ / 2` in degree `0` is bounded. -/
theorem hasProperty_zmod_two_bounded :
    HasProperty (supported ℤ (ZMod 2) fun n => n = 0) 0 :=
  ⟨1, fun n hn => (isZero_supported_X_iff n).2 (Or.inl (by rintro rfl; simp at hn))⟩

/-- The complex with `ℤ / 2` in degree `0` is finite. -/
theorem hasProperty_zmod_two_finite :
    HasProperty (supported ℤ (ZMod 2) fun n => n = 0) 4 :=
  finite_directSum_supported (by simp)

/-- The complex with `ℤ / 2` in degree `0` is not projective over `ℤ`. -/
theorem not_hasProperty_zmod_two_projective :
    ¬ HasProperty (supported ℤ (ZMod 2) fun n => n = 0) 3 := fun h =>
  have := h 0
  ZMod.not_projective_int_two (projective_of_projective_supported_X (P := fun n => n = 0) rfl)

/-- The complex with `ℤ / 2` in degree `0` is not free over `ℤ`. -/
theorem not_hasProperty_zmod_two_free :
    ¬ HasProperty (supported ℤ (ZMod 2) fun n => n = 0) 2 := fun h =>
  have := h 0
  have := free_of_free_supported_X (R := ℤ) (M := ZMod 2) (P := fun n => n = 0) rfl
  ZMod.not_projective_int_two Module.Projective.of_free

/-- The complex with `ℤ` in degree `1` alone is not acyclic, although its homology in degree `0`
vanishes. -/
theorem not_hasProperty_degree_one_acyclic :
    ¬ HasProperty (supported ℤ ℤ fun n => n = 1) 5 := fun h =>
  ((isZero_homology_supported_iff (R := ℤ) (M := ℤ) (P := fun n => n = 1) 1).1 (h 1)).elim
    (fun h => h rfl) (not_subsingleton ℤ)

/-! ### Projective and not free -/

/-- Over the ring `ℤ × ℤ`, the complex with the ideal `ℤ × 0` in degree `0` is projective. -/
theorem hasProperty_ideal_projective :
    HasProperty (supported (ℤ × ℤ) (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℤ)) fun n => n = 0)
      3 := fun n =>
  have := Ideal.projective_prod_top_bot ℤ ℤ
  projective_supported_X n

/-- Over the ring `ℤ × ℤ`, the complex with the ideal `ℤ × 0` in degree `0` is not free. -/
theorem not_hasProperty_ideal_free :
    ¬ HasProperty (supported (ℤ × ℤ) (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℤ)) fun n => n = 0)
      2 := fun h =>
  have := h 0
  Ideal.not_free_prod_top_bot ℤ ℤ (free_of_free_supported_X (P := fun n => n = 0) rfl)

/-! ### First properties -/

section Properties

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ)

/-- A bounded complex is bounded below. -/
theorem hasProperty_boundedBelow_of_bounded (h : HasProperty C 0) :
    HasProperty C 1 := by
  obtain ⟨N, hN⟩ := h
  exact ⟨-N, fun n hn => hN n (by have := neg_le_abs n; omega)⟩

/-- A free complex is projective. -/
theorem hasProperty_projective_of_free (h : HasProperty C 2) : HasProperty C 3 :=
  fun n =>
    have := h n
    Module.Projective.of_free

/-- A complex is bounded exactly when all but finitely many of its modules are zero. -/
theorem hasProperty_bounded_iff :
    HasProperty C 0 ↔ ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (C.X n) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨Finset.Ioo (-N) N, fun n hn => hN n ?_⟩
    rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hn
    rcases hn with hn | hn
    · have := neg_le_abs n; omega
    · exact hn.trans (le_abs_self n)
  · rintro ⟨s, hs⟩
    refine ⟨1 + ∑ k ∈ s, |k|, fun n hn => hs n fun hns => ?_⟩
    have := Finset.single_le_sum (f := fun k : ℤ => |k|) (fun k _ => abs_nonneg k) hns
    omega

/-- A complex is finite exactly when it is bounded and each of its modules is finitely
generated. -/
theorem hasProperty_finite_iff :
    HasProperty C 4 ↔ HasProperty C 0 ∧ ∀ n : ℤ, Module.Finite R (C.X n) := by
  rw [hasProperty_bounded_iff]
  change Module.Finite R (⨁ n : ℤ, C.X n) ↔ _
  rw [DirectSum.finite_iff]
  simp only [ModuleCat.isZero_iff_subsingleton]

/-- A finite complex is bounded. -/
theorem hasProperty_bounded_of_finite (h : HasProperty C 4) : HasProperty C 0 :=
  ((hasProperty_finite_iff C).1 h).1

/-- A complex is acyclic exactly when it is exact in every degree. -/
theorem hasProperty_acyclic_iff : HasProperty C 5 ↔ C.Acyclic :=
  forall_congr' fun _ => (HomologicalComplex.exactAt_iff_isZero_homology _ _).symm

/-- The six properties are invariant under isomorphism of complexes. -/
theorem hasProperty_iff_of_iso {C D : ChainComplex (ModuleCat.{v} R) ℤ} (e : C ≅ D)
    (i : Fin 6) : HasProperty C i ↔ HasProperty D i := by
  have eX : ∀ n : ℤ, C.X n ≅ D.X n := fun n => (HomologicalComplex.eval _ _ n).mapIso e
  fin_cases i
  · exact exists_congr fun N => forall₂_congr fun n _ => (eX n).isZero_iff
  · exact exists_congr fun N => forall₂_congr fun n _ => (eX n).isZero_iff
  · exact forall_congr' fun n =>
      ⟨fun _ => Module.Free.of_equiv (eX n).toLinearEquiv,
        fun _ => Module.Free.of_equiv (eX n).toLinearEquiv.symm⟩
  · exact forall_congr' fun n =>
      ⟨fun _ => Module.Projective.of_equiv (eX n).toLinearEquiv,
        fun _ => Module.Projective.of_equiv (eX n).toLinearEquiv.symm⟩
  · have eD : (⨁ n : ℤ, C.X n) ≃ₗ[R] ⨁ n : ℤ, D.X n :=
      DFinsupp.mapRange.linearEquiv fun n => (eX n).toLinearEquiv
    exact ⟨fun h => have : Module.Finite R (⨁ n : ℤ, C.X n) := h
        Module.Finite.equiv eD,
      fun h => have : Module.Finite R (⨁ n : ℤ, D.X n) := h
        Module.Finite.equiv eD.symm⟩
  · exact forall_congr' fun n =>
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso e).isZero_iff

end Properties

end PropertySanity

end ChainComplex
