/-
The class of an exact sequence of complexes with four terms.
-/
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The class of an exact sequence of complexes with four terms

An exact sequence `0 → Y → G → F → X → 0` of complexes, given as two spliced short exact
sequences, has a class `X ⟶ Y⟦2⟧` in the derived category, the composite of the two connecting
morphisms.  It is natural in morphisms of such sequences.

## Main definitions and results

* `CochainComplex.FourTerm`, `CochainComplex.FourTerm.ofExact`, `CochainComplex.FourTerm.cls`
* `CochainComplex.FourTerm.cls_naturality`
-/

universe w v u

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An exact sequence `0 → Y → G → F → X → 0` of complexes, with the image `P` in the middle. -/
structure FourTerm (Y X : CochainComplex C ℤ) where
  /-- The second term. -/
  G : CochainComplex C ℤ
  /-- The image in the middle. -/
  P : CochainComplex C ℤ
  /-- The third term. -/
  F : CochainComplex C ℤ
  /-- The first map. -/
  f : Y ⟶ G
  /-- The middle map onto its image. -/
  p : G ⟶ P
  /-- The inclusion of the image. -/
  j : P ⟶ F
  /-- The last map. -/
  g : F ⟶ X
  zero₁ : f ≫ p = 0
  zero₂ : j ≫ g = 0
  shortExact₁ : (ShortComplex.mk f p zero₁).ShortExact
  shortExact₂ : (ShortComplex.mk j g zero₂).ShortExact

namespace FourTerm

variable {Y X Y' X' : CochainComplex C ℤ}

/-- The middle map. -/
abbrev mid (S : FourTerm Y X) : S.G ⟶ S.F := S.p ≫ S.j

/-- An exact sequence with four terms. -/
def ofExact {G F : CochainComplex C ℤ} (f : Y ⟶ G) (m : G ⟶ F) (g : F ⟶ X) (w₁ : f ≫ m = 0)
    (w₂ : m ≫ g = 0) [Mono f] [Epi g] (h₁ : (ShortComplex.mk f m w₁).Exact)
    (h₂ : (ShortComplex.mk m g w₂).Exact) : FourTerm Y X where
  G := G
  P := kernel g
  F := F
  f := f
  p := kernel.lift g m w₂
  j := kernel.ι g
  g := g
  zero₁ := by rw [← cancel_mono (kernel.ι g)]; simp [w₁]
  zero₂ := kernel.condition g
  shortExact₁ := by
    have : Epi (kernel.lift g m w₂) :=
      (ShortComplex.exact_iff_epi_kernel_lift _).1 h₂
    exact
      { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
          (S₁ := ShortComplex.mk f (kernel.lift g m w₂)
            (by rw [← cancel_mono (kernel.ι g)]; simp [w₁]))
          (S₂ := ShortComplex.mk f m w₁)
          { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι g }).2 h₁ }
  shortExact₂ :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g) }

@[simp]
theorem mid_ofExact {G F : CochainComplex C ℤ} (f : Y ⟶ G) (m : G ⟶ F) (g : F ⟶ X)
    (w₁ : f ≫ m = 0) (w₂ : m ≫ g = 0) [Mono f] [Epi g] (h₁ : (ShortComplex.mk f m w₁).Exact)
    (h₂ : (ShortComplex.mk m g w₂).Exact) : (ofExact f m g w₁ w₂ h₁ h₂).mid = m :=
  kernel.lift_ι g m w₂

variable [HasDerivedCategory.{w} C]

/-- **The class of an exact sequence with four terms.** -/
def cls (S : FourTerm Y X) : Q.obj X ⟶ (Q.obj Y)⟦(2 : ℤ)⟧ :=
  triangleOfSESδ S.shortExact₂ ≫ (triangleOfSESδ S.shortExact₁)⟦(1 : ℤ)⟧' ≫
    (CategoryTheory.shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 (by norm_num)).inv.app _

/-- **The class is natural in morphisms of exact sequences with four terms.** -/
theorem cls_naturality (S : FourTerm Y X) (S' : FourTerm Y' X') (y : Y ⟶ Y') (a : S.G ⟶ S'.G)
    (b : S.F ⟶ S'.F) (x : X ⟶ X') (hf : S.f ≫ a = y ≫ S'.f) (hm : S.mid ≫ b = a ≫ S'.mid)
    (hg : S.g ≫ x = b ≫ S'.g) :
    S.cls ≫ (Q.map y)⟦(2 : ℤ)⟧' = Q.map x ≫ S'.cls := by
  have := S.shortExact₁.epi_g
  obtain ⟨π, hπ⟩ : ∃ π : S.P ⟶ S'.P, S.p ≫ π = a ≫ S'.p :=
    ⟨_, (CokernelCofork.IsColimit.desc' S.shortExact₁.gIsCokernel (a ≫ S'.p)
      (by show S.f ≫ a ≫ S'.p = 0; rw [reassoc_of% hf, S'.zero₁, comp_zero])).2⟩
  have hj : π ≫ S'.j = S.j ≫ b := by
    rw [← cancel_epi S.p, reassoc_of% hπ]
    exact hm.symm.trans (assoc _ _ _)
  have h₂ := triangleOfSESδ_naturality S.shortExact₂ S'.shortExact₂
    { τ₁ := π, τ₂ := b, τ₃ := x, comm₁₂ := hj, comm₂₃ := hg.symm }
  have h₁ := triangleOfSESδ_naturality S.shortExact₁ S'.shortExact₁
    { τ₁ := y, τ₂ := a, τ₃ := π, comm₁₂ := hf.symm, comm₂₃ := hπ.symm }
  have h₃ := (CategoryTheory.shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 (by norm_num)).inv.naturality
    (Q.map y)
  simp only [Functor.comp_map] at h₁ h₂ h₃
  simp only [cls, assoc, ← h₃, ← Functor.map_comp_assoc, h₁]
  simp only [Functor.map_comp, assoc, reassoc_of% h₂]

end FourTerm

end CochainComplex

end
