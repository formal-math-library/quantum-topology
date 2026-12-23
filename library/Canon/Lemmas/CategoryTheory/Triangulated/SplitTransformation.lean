import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Natural splittings of a natural triangle

Let `F ⟶ G ⟶ H` be natural transformations completing pointwise to distinguished triangles and
let `E ⟶ G` be one whose composite with `G ⟶ H` is invertible. Then `F ⟶ G` is pointwise a split
monomorphism, with a retraction natural in the object.

## Main results

* `CategoryTheory.NatTrans.splitRetraction`
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.NatTrans

open Category Limits Pretriangulated

variable {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ]
  [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {E F G H : A ⥤ D} (a : F ⟶ G) (b : G ⟶ H) (σ : E ⟶ G)
  (hT : ∀ N, ∃ d, Triangle.mk (a.app N) (b.app N) d ∈ distTriang D)
  [∀ N, IsIso (σ.app N ≫ b.app N)]

include σ hT in
/-- The first map of a split natural triangle is a monomorphism. -/
theorem mono_app_of_section (N : A) : Mono (a.app N) := by
  obtain ⟨d, hd⟩ := hT N
  have h : b.app N ≫ d = 0 := comp_distTriang_mor_zero₂₃ _ hd
  have hd₀ : d = 0 := by
    rw [← cancel_epi (σ.app N ≫ b.app N), assoc, h, comp_zero, comp_zero]
  exact (Triangle.mk (a.app N) (b.app N) d).mono₁ hd hd₀

/-- The projection away from the section. -/
def complementApp (N : A) : G.obj N ⟶ G.obj N :=
  𝟙 _ - b.app N ≫ inv (σ.app N ≫ b.app N) ≫ σ.app N

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
lemma complementApp_comp (N : A) : complementApp b σ N ≫ b.app N = 0 := by
  rw [complementApp, Preadditive.sub_comp, id_comp, assoc, assoc, IsIso.inv_hom_id, comp_id,
    sub_self]

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
lemma map_complementApp {N N' : A} (f : N ⟶ N') :
    G.map f ≫ complementApp b σ N' = complementApp b σ N ≫ G.map f := by
  have h : H.map f ≫ inv (σ.app N' ≫ b.app N') = inv (σ.app N ≫ b.app N) ≫ E.map f := by
    rw [IsIso.eq_inv_comp, ← assoc, IsIso.comp_inv_eq, assoc, ← b.naturality,
      ← reassoc_of% σ.naturality]
  simp only [complementApp, Preadditive.comp_sub, Preadditive.sub_comp, id_comp, comp_id, assoc]
  rw [reassoc_of% b.naturality, reassoc_of% h, σ.naturality]

include hT in
lemma exists_lift_complementApp (N : A) : ∃ ρ, ρ ≫ a.app N = complementApp b σ N := by
  obtain ⟨d, hd⟩ := hT N
  obtain ⟨ρ, hρ⟩ := Triangle.coyoneda_exact₂ _ hd (complementApp b σ N) (complementApp_comp b σ N)
  exact ⟨ρ, hρ.symm⟩

/-- The retraction of the first map of a split natural triangle. -/
def splitRetraction : G ⟶ F where
  app N := (exists_lift_complementApp a b σ hT N).choose
  naturality N N' f := by
    have := mono_app_of_section a b σ hT N'
    rw [← cancel_mono (a.app N'), assoc, (exists_lift_complementApp a b σ hT N').choose_spec,
      assoc, a.naturality, ← assoc, (exists_lift_complementApp a b σ hT N).choose_spec,
      map_complementApp]

lemma splitRetraction_app_comp (N : A) :
    (splitRetraction a b σ hT).app N ≫ a.app N = complementApp b σ N :=
  (exists_lift_complementApp a b σ hT N).choose_spec

/-- A map killed by the retraction and by the second map of the triangle is zero. -/
theorem eq_zero_of_comp_splitRetraction {Z : D} {N : A} (v : Z ⟶ G.obj N)
    (h₁ : v ≫ (splitRetraction a b σ hT).app N = 0) (h₂ : v ≫ b.app N = 0) : v = 0 := by
  have h : v ≫ complementApp b σ N = 0 := by
    rw [← splitRetraction_app_comp a b σ hT N, reassoc_of% h₁, zero_comp]
  rwa [complementApp, Preadditive.comp_sub, comp_id, reassoc_of% h₂, zero_comp, sub_zero] at h

end CategoryTheory.NatTrans
