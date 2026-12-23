import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionDevissage

/-!
# Maps into bounded objects vanish above the number of localisations

In the setting of dévissage along finitely many localisations, let `P a`, `a : ℤ`, be bounds on
objects that pass to cones and to `R i (L i X)`, and let `u` be an object such that no non-zero map
goes from `L i u` to `L i X` when `X` has a negative bound.  Then no non-zero map goes from `u` to
an object with a bound at most the negative of the number of localisations.

The case to have in mind: the cohomology of a quasi-coherent sheaf on a separated scheme vanishes in
degrees not below the number of members of an affine open cover.

## Main results

* `CategoryTheory.Triangulated.eq_zero_of_jointly_zero_detecting`
-/

universe v

namespace CategoryTheory.Triangulated

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} {D : ι → Type*} [∀ i, Category.{v} (D i)] [∀ i, HasZeroObject (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} (adj : ∀ i, L i ⊣ R i)
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated]
  [∀ i, (R i).Full] [∀ i, (R i).Faithful]

include adj in
/-- **Maps into bounded objects vanish**: between `u`, free of maps to objects with negative bounds
after every localisation, and an object bounded by the negative of the number of localisations. -/
theorem eq_zero_of_jointly_zero_detecting [Fintype ι]
    (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
    (hzero : ∀ X : C, (∀ i, IsZero ((L i).obj X)) → IsZero X) (P : ℤ → ObjectProperty C)
    (hcone : ∀ a, ∀ T ∈ distTriang C, P a T.obj₁ → P a T.obj₂ → P a T.obj₃)
    (hshift : ∀ a X, P a X → P (a + 1) (X⟦(-1 : ℤ)⟧))
    (hR : ∀ i a X, P a X → P a ((R i).obj ((L i).obj X))) {u : C}
    (hu : ∀ i, ∀ a < 0, ∀ X, P a X → ∀ f : (L i).obj u ⟶ (L i).obj X, f = 0) {a : ℤ}
    (ha : a + Fintype.card ι ≤ 0) {X : C} (hX : P a X) (f : u ⟶ X) : f = 0 := by
  classical
  suffices ∀ (s : Finset ι) (a : ℤ) (X : C), a + s.card ≤ 0 → P a X →
      (∀ i, i ∉ s → IsZero ((L i).obj X)) → ∀ f : u ⟶ X, f = 0 from
    this Finset.univ a X ha hX (by simp) f
  intro s
  induction s using Finset.induction with
  | empty => exact fun a X _ _ hX f ↦ (hzero X fun i ↦ hX i (Finset.notMem_empty i)).eq_of_tgt _ _
  | insert i s hi ih =>
    intro a X ha hP hX f
    rw [Finset.card_insert_of_notMem hi] at ha
    obtain ⟨Z, g, h, hT, hzi, hother⟩ := exists_unit_triangle adj hker i X
    have h₀ : ∀ f : u ⟶ (R i).obj ((L i).obj X), f = 0 := fun f ↦
      ((adj i).homEquiv _ _).symm.injective
        ((hu i a (by omega) X hP _).trans (hu i a (by omega) X hP _).symm)
    obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f (h₀ _)
    have hZ : f' = 0 := ih (a + 1) _ (by push_cast at ha; omega)
      (hshift a Z (hcone a _ hT hP (hR i a X hP))) (fun j hj ↦ IsZero.of_iso
        ((shiftFunctor (D j) (-1 : ℤ)).map_isZero (if hij : j = i then hij ▸ hzi else
          hother j (hX j (by simp [hij, hj])))) (((L j).commShiftIso (-1 : ℤ)).app Z)) f'
    exact hf'.trans ((congrArg (· ≫ _) hZ).trans zero_comp)

end CategoryTheory.Triangulated
