import Canon.Lemmas.CategoryTheory.Triangulated.LineConvolution
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Cohomology of a convolution, one component at a time

When the values of the terms of a Postnikov system under a homological functor are graded and lie
on a diagonal, each component separately sits in one degree. An exact functor, for instance taking
one graded component, is applied after the homological functor before using
`CategoryTheory.Pretriangulated.nonempty_shift_obj_iso_valueComplex_homology`.
-/

universe v u v' u' v'' u''

namespace CategoryTheory.Pretriangulated

open Category Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v'} A] [Abelian A] {A' : Type u''} [Category.{v''} A'] [Abelian A']
  (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
  (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [F.ShiftSequence ℤ] in
/-- A homological functor followed by an exact one is homological. -/
theorem isHomological_comp_exact : (F ⋙ G).IsHomological where
  exact T hT := (F.map_distinguished_exact T hT).map G

variable {X B : ℕ → C} {g : ∀ i, B i ⟶ X (i + 1)} {h : ∀ i, X i ⟶ B i}
  {δ : ∀ i, B (i + 1) ⟶ (B i)⟦(1 : ℤ)⟧}

/-- The complex of the values under `G ∘ F^c` of the sequence underlying a Postnikov system. -/
noncomputable def componentComplex (c : ℤ)
    (hT : ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C) : CochainComplex A' ℕ :=
  CochainComplex.of (fun a => G.obj ((F.shift c).obj (X a)))
    (fun a => G.map ((F.shift c).map (h a ≫ g a))) fun a => by
      have h₀ : g a ≫ h (a + 1) = 0 := comp_distTriang_mor_zero₁₂ _ (hT a)
      rw [← Functor.map_comp, ← Functor.map_comp, assoc, reassoc_of% h₀]
      simp

/-- If the `G`-component of `F^p Xₐ` vanishes for all `p ≠ c`, then that component of
`F^(c + a - i) Bᵢ`, for `a < i`, is the cohomology at `a` of the complex of components. -/
theorem nonempty_component_iso_componentComplex_homology (c : ℤ)
    (hT : ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C)
    (hc : ∀ a, ∀ p ≠ c, IsZero (G.obj ((F.shift p).obj (X a)))) [IsIso (h 0)]
    (a i : ℕ) (hi : a < i) :
    Nonempty (G.obj ((F.shift (c + a - i)).obj (B i)) ≅
      (componentComplex F G c hT).homology a) := by
  let := Functor.ShiftSequence.tautological (F ⋙ G) ℤ
  have := isHomological_comp_exact F G
  let e (p : ℤ) : (F ⋙ G).shift p ≅ F.shift p ⋙ G :=
    Functor.isoWhiskerRight (F.isoShift p) G
  obtain ⟨θ⟩ := nonempty_shift_obj_iso_valueComplex_homology (F ⋙ G) c hT
    (fun a p hp => (hc a p hp).of_iso ((e p).app (X a))) a i hi
  let η : valueComplex (F ⋙ G) c hT ≅ componentComplex F G c hT :=
    HomologicalComplex.Hom.isoOfComponents (fun a => (e c).app (X a)) fun a b hab => by
      obtain rfl : a + 1 = b := hab
      simp only [valueComplex, componentComplex, CochainComplex.of_d]
      exact ((e c).hom.naturality (h a ≫ g a)).symm
  exact ⟨((e _).app (B i)).symm ≪≫ θ ≪≫
    (HomologicalComplex.homologyMapIso η a)⟩

end CategoryTheory.Pretriangulated
