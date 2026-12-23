/-
Balanced morphisms and central elements.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Contraction

/-!
# Balanced morphisms and central elements

A morphism out of `M ⊗ N` is balanced when the two inner actions agree below it.  Central
elements act after the contraction alike from either side.

## Main results

* `DefectTQFT.IsBalancedPairing`, `DefectTQFT.contraction_isBalanced`.
* `DefectTQFT.contraction_natural`: the contraction is natural in maps that respect the actions.
* `DefectTQFT.IsCentralEnd`, `DefectTQFT.contraction_actRightBy`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C}

/-- A morphism out of `M ⊗ N` after which the right action on `M` and the left action on `N`
agree. -/
def IsBalancedPairing {Z : C} (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N) (h : M ⊗ N ⟶ Z) : Prop :=
  r ▷ N ≫ h = (α_ M A N).hom ≫ M ◁ l ≫ h

/-- A balanced morphism stays balanced when composed. -/
theorem IsBalancedPairing.comp {Z Z' : C} {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N} {h : M ⊗ N ⟶ Z}
    (hh : IsBalancedPairing r l h) (g : Z ⟶ Z') : IsBalancedPairing r l (h ≫ g) := by
  unfold IsBalancedPairing at hh ⊢
  rw [reassoc_of% hh]

/-- An element acting on either side of a balanced morphism. -/
theorem IsBalancedPairing.actRightBy_eq [MonObj A] {Z : C} {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}
    {h : M ⊗ N ⟶ Z} (hh : IsBalancedPairing r l h) (f : A ⟶ A) :
    actRightBy r f ▷ N ≫ h = M ◁ actLeftBy l f ≫ h :=
  actRightBy_whiskerRight_comp hh f

section Central

/-- An endomorphism of the algebra that is a map of bimodules. -/
structure IsCentralEnd [MonObj A] (f : A ⟶ A) : Prop where
  mul_left : μ[A] ≫ f = A ◁ f ≫ μ[A]
  mul_right : μ[A] ≫ f = f ▷ A ≫ μ[A]

variable [MonObj A]

/-- Central endomorphisms compose. -/
theorem IsCentralEnd.comp {f g : A ⟶ A} (hf : IsCentralEnd f) (hg : IsCentralEnd g) :
    IsCentralEnd (f ≫ g) :=
  ⟨by rw [reassoc_of% hf.mul_left, hg.mul_left, whiskerLeft_comp_assoc],
    by rw [reassoc_of% hf.mul_right, hg.mul_right, comp_whiskerRight_assoc]⟩

/-- The inverse of a central automorphism is central. -/
theorem IsCentralEnd.inv {f : A ≅ A} (hf : IsCentralEnd f.hom) : IsCentralEnd f.inv := by
  constructor
  · rw [← cancel_mono f.hom]
    simp [hf.mul_left]
  · rw [← cancel_mono f.hom]
    simp [hf.mul_right]

/-- The action of an element from the right is a map of left modules. -/
theorem actRightBy_actLeft {r : M ⊗ A ⟶ M} {B : C} {l : B ⊗ M ⟶ M}
    (comm : l ▷ A ≫ r = (α_ B M A).hom ≫ B ◁ r ≫ l) (f : A ⟶ A) :
    B ◁ actRightBy r f ≫ l = l ≫ actRightBy r f := by
  calc
    _ = 𝟙 (B ⊗ M) ⊗≫ (B ⊗ M) ◁ (η[A] ≫ f) ⊗≫ ((α_ B M A).hom ≫ B ◁ r ≫ l) := by
      simp only [actRightBy]; monoidal
    _ = 𝟙 (B ⊗ M) ⊗≫ ((B ⊗ M) ◁ (η[A] ≫ f) ≫ l ▷ A) ≫ r := by
      rw [← comm]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp only [actRightBy]; monoidal

/-- The action of an element from the left is a map of right modules. -/
theorem actLeftBy_actRight {l : A ⊗ M ⟶ M} {B : C} {r : M ⊗ B ⟶ M}
    (comm : l ▷ B ≫ r = (α_ A M B).hom ≫ A ◁ r ≫ l) (f : A ⟶ A) :
    actLeftBy l f ▷ B ≫ r = r ≫ actLeftBy l f := by
  calc
    _ = 𝟙 (M ⊗ B) ⊗≫ (η[A] ≫ f) ▷ (M ⊗ B) ⊗≫ (l ▷ B ≫ r) := by
      simp only [actLeftBy]; monoidal
    _ = 𝟙 (M ⊗ B) ⊗≫ ((η[A] ≫ f) ▷ (M ⊗ B) ≫ A ◁ r) ≫ l := by
      rw [comm]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [actLeftBy]; monoidal

end Central

section Contraction

variable [FrobeniusObj A] (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N)

/-- The contraction as first coacting on the left factor. -/
theorem contraction_eq :
    contraction r l = ((ρ_ M).inv ≫ M ◁ (η[A] ≫ Δ[A]) ≫ (α_ M A A).inv ≫ r ▷ A) ▷ N ≫
      (α_ M A N).hom ≫ M ◁ l := by
  rw [contraction, MonoidalCategory.tensorHom_def]
  monoidal

variable {r l}

/-- The contraction balances the two actions. -/
theorem contraction_isBalanced (hr : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (hl : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) : IsBalancedPairing r l (contraction r l) :=
  contraction_balanced hr hl

/-- The contraction is natural in maps that respect the inner actions. -/
theorem contraction_natural {M' N' : C} {r' : M' ⊗ A ⟶ M'} {l' : A ⊗ N' ⟶ N'} {f : M ⟶ M'}
    {g : N ⟶ N'} (hf : f ▷ A ≫ r' = r ≫ f) (hg : A ◁ g ≫ l' = l ≫ g) :
    (f ⊗ₘ g) ≫ contraction r' l' = contraction r l ≫ (f ⊗ₘ g) := by
  have hc : f ≫ (ρ_ M').inv ≫ M' ◁ (η[A] ≫ Δ[A]) ≫ (α_ M' A A).inv ≫ r' ▷ A =
      ((ρ_ M).inv ≫ M ◁ (η[A] ≫ Δ[A]) ≫ (α_ M A A).inv ≫ r ▷ A) ≫ f ▷ A := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hf, comp_whiskerRight]
    simp only [Category.assoc]
  rw [contraction_eq, contraction_eq]
  generalize (ρ_ M').inv ≫ M' ◁ (η[A] ≫ Δ[A]) ≫ (α_ M' A A).inv ≫ r' ▷ A = c' at hc ⊢
  generalize (ρ_ M).inv ≫ M ◁ (η[A] ≫ Δ[A]) ≫ (α_ M A A).inv ≫ r ▷ A = c at hc ⊢
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hg,
    associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp,
    ← whisker_exchange_assoc]


/-- After the contraction an element acts alike from the right on the first factor and from the
left on the second. -/
theorem contraction_actRightBy (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) {f : A ⟶ A} (hf : IsCentralEnd f) :
    contraction r l ≫ actRightBy r f ▷ N = contraction r l ≫ M ◁ actLeftBy l f := by
  have h := (contraction_isBalanced mul_r mul_l).actRightBy_eq f
  have h1 := contraction_natural (r := r) (l := l) (r' := r) (l' := l) (f := actRightBy r f)
    (g := 𝟙 N) (whiskerRight_actRightBy mul_r hf.mul_left hf.mul_right) (by simp)
  have h2 := contraction_natural (r := r) (l := l) (r' := r) (l' := l) (f := 𝟙 M)
    (g := actLeftBy l f) (by simp) (whiskerLeft_actLeftBy mul_l hf.mul_left hf.mul_right)
  simp only [tensorHom_id, id_tensorHom] at h1 h2
  rw [← h1, ← h2, h]

end Contraction

end DefectTQFT
