import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.MonoidAlgebra.Grading

open CategoryTheory Limits GradedPreadditive

namespace CategoryTheory.PreadditiveGradedWidening.GradedFunctorPreadditive

/-- The family that is `⊤` in degree `i₀` and `⊥` elsewhere is an internal direct sum.
Catalogue: qt-def-graded-additive-functor. -/
theorem isInternal_single (M : Type) [AddCommGroup M] (i₀ : ℤ) :
    DirectSum.IsInternal (fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥) := by
  set A := fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥
  have key : ∀ x : DirectSum ℤ (fun i => A i), x = DirectSum.of (fun i => A i) i₀ (x i₀) := by
    intro x
    refine DFinsupp.ext fun i => ?_
    by_cases h : i = i₀
    · subst h; rw [DirectSum.of_eq_same]
    · have hx : ((x i : A i) : M) ∈ A i := (x i).2
      simp only [A, h, if_false, AddSubgroup.mem_bot] at hx
      rw [DirectSum.of_eq_of_ne i₀ i _ h]
      exact Subtype.ext hx
  refine ⟨fun x y hxy => ?_, fun m => ⟨DirectSum.of (fun i => A i) i₀ ⟨m, by simp [A]⟩, ?_⟩⟩
  · rw [key x, key y] at hxy ⊢
    simp only [DirectSum.coeAddMonoidHom_of] at hxy
    rw [Subtype.ext hxy]
  · rw [DirectSum.coeAddMonoidHom_of]

/-- `SingleObj ℤ`, the one-object category with endomorphism ring `ℤ`, with every morphism
homogeneous of degree `0`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (the notion
probed; the category is not printed).
Catalogue: qt-def-graded-additive-functor. -/
instance intGradedPreadditive : GradedPreadditive (SingleObj ℤ) where
  homDeg _ _ s := if s = 0 then ⊤ else ⊥
  isInternal _ _ := isInternal_single _ 0
  id_mem _ := by simp
  comp_mem {X Y Z s t f g} hf hg := by
    change f ≫ g ∈ (if s + t = 0 then ⊤ else ⊥ : AddSubgroup (X ⟶ Z))
    change f ∈ (if s = 0 then ⊤ else ⊥ : AddSubgroup (X ⟶ Y)) at hf
    change g ∈ (if t = 0 then ⊤ else ⊥ : AddSubgroup (Y ⟶ Z)) at hg
    by_cases hs : s = 0
    · by_cases ht : t = 0
      · rw [if_pos (by rw [hs, ht, add_zero])]; exact AddSubgroup.mem_top _
      · rw [if_neg ht, AddSubgroup.mem_bot] at hg; rw [hg, Limits.comp_zero]; exact zero_mem _
    · rw [if_neg hs, AddSubgroup.mem_bot] at hf; rw [hf, Limits.zero_comp]; exact zero_mem _

/-- The one-object preadditive category with endomorphism ring the Laurent polynomials
`ℤ[T, T⁻¹] = AddMonoidAlgebra ℤ ℤ`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 
probed; the category is not printed).
Catalogue: qt-def-graded-additive-functor. -/
abbrev Laurent : Type := SingleObj (AddMonoidAlgebra ℤ ℤ)

/-- `Laurent` graded by the degree in `T`: `Hom^s(⋆, ⋆)` is the span of `T ^ s`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (for the notion; the category is not printed).
Catalogue: qt-def-graded-additive-functor. -/
noncomputable instance laurentGradedPreadditive : GradedPreadditive Laurent where
  homDeg _ _ s := (AddMonoidAlgebra.grade ℤ s : Submodule ℤ (AddMonoidAlgebra ℤ ℤ)).toAddSubgroup
  isInternal _ _ := AddMonoidAlgebra.grade.isInternal (R := ℤ) (ι := ℤ)
  id_mem _ := by
    change (1 : AddMonoidAlgebra ℤ ℤ) ∈ AddMonoidAlgebra.grade ℤ (0 : ℤ)
    exact AddMonoidAlgebra.single_mem_grade (0 : ℤ) (1 : ℤ)
  comp_mem {_ _ _ s t f g} hf hg := by
    change (show AddMonoidAlgebra ℤ ℤ from g) * (show AddMonoidAlgebra ℤ ℤ from f) ∈
      AddMonoidAlgebra.grade ℤ (s + t)
    rw [add_comm]
    exact SetLike.GradedMul.mul_mem hg hf

/-- The functor of constants `SingleObj ℤ ⥤ Laurent`, `n ↦ n · T ^ 0`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (the notion
probed; the functor is not printed).
Catalogue: qt-def-graded-additive-functor. -/
noncomputable def constants : SingleObj ℤ ⥤ Laurent :=
  SingleObj.mapHom ℤ (AddMonoidAlgebra ℤ ℤ)
    (AddMonoidAlgebra.singleZeroRingHom : ℤ →+* AddMonoidAlgebra ℤ ℤ).toMonoidHom

/-- The functor of constants is additive.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
instance constants_additive : constants.Additive where
  map_add {_ _ f g} := map_add (AddMonoidAlgebra.singleZeroRingHom : ℤ →+* AddMonoidAlgebra ℤ ℤ) f g

/-- The declaration holds of the instance: the functor of constants is graded additive, sending
`Hom^s` into `Hom^s` (a constant has degree `0`).
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered (equation 5.1), pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
instance constants_gradedAdditive : constants.GradedAdditive where
  map_mem {X Y s f} hf := by
    change f ∈ (if s = 0 then ⊤ else ⊥ : AddSubgroup (X ⟶ Y)) at hf
    by_cases hs : s = 0
    · subst hs
      change AddMonoidAlgebra.single (0 : ℤ) (show ℤ from f) ∈ AddMonoidAlgebra.grade ℤ (0 : ℤ)
      exact AddMonoidAlgebra.single_mem_grade (0 : ℤ) _
    · rw [if_neg hs, AddSubgroup.mem_bot] at hf
      rw [hf, Functor.map_zero]
      exact zero_mem _

/-- `Functor.GradedAdditive.comp` and `Functor.GradedAdditive.id`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered (equation 5.1), pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
theorem constants_comp_id_gradedAdditive : (constants ⋙ 𝟭 Laurent).GradedAdditive :=
  Functor.GradedAdditive.comp constants (𝟭 Laurent)

/-- The functor of constants is not degenerate: it sends no non-zero morphism to `0`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered (equation 5.1), pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
theorem constants_map_eq_zero_iff {X Y : SingleObj ℤ} (f : X ⟶ Y) :
    constants.map f = 0 ↔ f = 0 := by
  change AddMonoidAlgebra.single (0 : ℤ) (show ℤ from f) = 0 ↔ f = 0
  exact AddMonoidAlgebra.single_eq_zero

/-- The source's standing assumption fails of the domain: `SingleObj ℤ` is not graded additive
as printed, having no zero object.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
theorem int_not_hasHomogeneousBiproducts : ¬ HasHomogeneousBiproducts (SingleObj ℤ) := fun h => by
  obtain ⟨Z, hZ⟩ := h.1.zero
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))

/-- The source's standing assumption fails of the target: `Laurent` is not graded additive as
printed, having no zero object.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
theorem laurent_not_hasHomogeneousBiproducts : ¬ HasHomogeneousBiproducts Laurent := fun h => by
  obtain ⟨Z, hZ⟩ := h.1.zero
  exact (zero_ne_one : (0 : AddMonoidAlgebra ℤ ℤ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))

/-- Both facts together: a graded additive functor between categories neither of
which is graded additive as printed.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered (equation 5.1), pdf p. 25.
Catalogue: qt-def-graded-additive-functor. -/
theorem gradedAdditive_functor_without_homogeneousBiproducts :
    constants.GradedAdditive ∧ ¬ HasHomogeneousBiproducts (SingleObj ℤ) ∧
      ¬ HasHomogeneousBiproducts Laurent :=
  ⟨constants_gradedAdditive, int_not_hasHomogeneousBiproducts,
    laurent_not_hasHomogeneousBiproducts⟩

end CategoryTheory.PreadditiveGradedWidening.GradedFunctorPreadditive
