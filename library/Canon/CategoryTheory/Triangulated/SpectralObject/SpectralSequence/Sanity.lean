import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence
import Mathlib.Algebra.Homology.SpectralObject.FirstPage

universe v u u'

open CategoryTheory Limits Pretriangulated ComposableArrows

/-- On page `1` of the recipe `coreE₁Homological` the indices collapse: `i₀ = i₁`, `i₂ = i₃`. -/
instance :
    Abelian.SpectralObject.coreE₁Homological.HasFirstPageComputation where
  hi₀₁ _ := rfl
  hi₂₃ pq := by show pq.1 = pq.1 + 1 - 1; lia

/-- The recipe at `r = 2`, `(p, q) = (3, 5)`: `E_2^{3,5}` sits in cohomological degree `-8`
(Lurie's `π_8`) on `1 ≤ 2 ≤ 3 ≤ 4`, i.e. `im(π_8 X(1, 3) → π_8 X(2, 4))`
(HA Construction 1.2.2.6). -/
theorem coreE₁Homological_two_three_five :
    Abelian.SpectralObject.coreE₁Homological.deg (3, 5) = -8 ∧
      Abelian.SpectralObject.coreE₁Homological.i₀ 2 (3, 5) (by lia) = 1 ∧
      Abelian.SpectralObject.coreE₁Homological.i₁ (3, 5) = 2 ∧
      Abelian.SpectralObject.coreE₁Homological.i₂ (3, 5) = 3 ∧
      Abelian.SpectralObject.coreE₁Homological.i₃ 2 (3, 5) (by lia) = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v} A] [Abelian A]
  (X : Triangulated.SpectralObject C ℤ) (π : C ⥤ A) [π.IsHomological] [π.ShiftSequence ℤ]

/-- `d_1 : E_1^{p,q} → E_1^{p-1,q}` is, under `E_1^{p,q} ≅ π_{p+q} X(p-1, p)`, the connecting map
`π.homologySequenceδ` of the long exact sequence obtained by applying `π` to the triangle
`X(p-2, p-1) → X(p-2, p) → X(p-1, p) →` (Lurie, HA Remark 1.2.2.8). -/
theorem spectralSequence_page_one_d (p q : ℤ) :
    ((X.spectralSequence π).page 1).d (p, q) (p - 1, q) =
      ((X.mapHomologicalFunctor π).spectralSequenceFirstPageXIso
          Abelian.SpectralObject.coreE₁Homological
          (p, q) (p - 1) p rfl rfl (-(p + q)) rfl).hom ≫
        π.homologySequenceδ (X.triangle (homOfLE (show p - 2 ≤ p - 1 by lia))
          (homOfLE (show p - 1 ≤ p by lia))) (-(p + q)) (-(p + q) + 1) rfl ≫
        ((X.mapHomologicalFunctor π).spectralSequenceFirstPageXIso
          Abelian.SpectralObject.coreE₁Homological
          (p - 1, q) (p - 2) (p - 1) (by show p - 2 = p - 1 - 1; lia) rfl (-(p + q) + 1)
          (by show -(p + q) + 1 = -(p - 1 + q); lia)).inv :=
  Abelian.SpectralObject.spectralSequence_first_page_d_eq _ _ _ _
    (by simp only [ComplexShape.up'_Rel, Prod.mk_add_mk]; ext <;> lia) _ _ _
    (by show p - 2 = p - 1 - 1; lia) rfl rfl _ _ rfl rfl

/-- `E_1^{p,q} ≅ π_{p+q} X(p-1, p)` (Lurie, HA Construction 1.2.2.6 at `r = 1`). -/
theorem spectralSequence_page_one (p q : ℤ) :
    Nonempty (((X.spectralSequence π).page 1).X (p, q) ≅
      (π.shift (-(p + q))).obj (X.ω₁.obj (mk₁ (homOfLE (show p - 1 ≤ p by lia))))) :=
  ⟨(X.mapHomologicalFunctor π).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₁Homological
    (p, q) (p - 1) p rfl rfl _ rfl⟩

/-- `E_r^{p,q}` is the term `E^{-(p+q)}(p-r ≤ p-1 ≤ p ≤ p+r-1)` of the spectral object, i.e.
`im(π_{p+q} X(p-r, p) → π_{p+q} X(p-1, p+r-1))`. -/
theorem spectralSequence_page (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    Nonempty (((X.spectralSequence π).page r).X (p, q) ≅
      (X.mapHomologicalFunctor π).E (homOfLE (show p - r ≤ p - 1 by lia))
        (homOfLE (show p - 1 ≤ p by lia)) (homOfLE (show p ≤ p + r - 1 by lia))
        (-(p + q) - 1) (-(p + q)) (-(p + q) + 1)) :=
  ⟨(X.mapHomologicalFunctor π).spectralSequencePageXIso
    Abelian.SpectralObject.coreE₁Homological
    r hr (p, q) _ _ _ _ rfl rfl rfl rfl
    (-(p + q) - 1) (-(p + q)) (-(p + q) + 1) rfl⟩

/-- Degenerate case: `E_r^{p,q}` is a subquotient of `E_1^{p,q} ≅ π_{p+q} X(p-1, p)`, so it vanishes
on every page `r ≥ 1` when `π_{p+q} X(p-1, p)` does (e.g. for the zero gap object). -/
theorem isZero_spectralSequence_page_X (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (h : IsZero ((π.shift (-(p + q))).obj (X.ω₁.obj (mk₁ (homOfLE (show p - 1 ≤ p by lia)))))) :
    IsZero (((X.spectralSequence π).page r).X (p, q)) :=
  (X.mapHomologicalFunctor π).isZero_spectralSequence_page_X_of_isZero_H
    Abelian.SpectralObject.coreE₁Homological r hr (p, q) (-(p + q)) rfl (p - 1) p rfl rfl h

end
