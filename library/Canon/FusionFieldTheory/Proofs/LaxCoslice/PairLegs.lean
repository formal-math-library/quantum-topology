import Canon.FusionFieldTheory.Proofs.LaxCoslice.CompleteOver

/-!
# Homotopy fibre products over a product with one free leg

The homotopy fibre product of a pair `(f, v)` and a product `𝟙 × u` forgets to that of `v` and
`u` by a weak equivalence: the first coordinate is determined by `f` up to a path.

## Main results

* `FusionFieldTheory.isWeakEquivalence_hoPullback_map_snd_snd`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat

noncomputable section

namespace FusionFieldTheory

variable {K A B : SSet.{u}}

/-- A path in a product from a path in each factor. -/
def pairPath (p : K ⟶ pathSpace A) (q : K ⟶ pathSpace B) : K ⟶ pathSpace (A ⊗ B) :=
  curry (lift (uncurry p) (uncurry q))

/-- The first component of a pair of paths. -/
@[reassoc (attr := simp)]
theorem pairPath_fst (p : K ⟶ pathSpace A) (q : K ⟶ pathSpace B) :
    pairPath p q ≫ (ihom Δ[1]).map (fst A B) = p := by
  rw [pairPath, ← curry_natural_right, lift_fst, curry_uncurry]

/-- The second component of a pair of paths. -/
@[reassoc (attr := simp)]
theorem pairPath_snd (p : K ⟶ pathSpace A) (q : K ⟶ pathSpace B) :
    pairPath p q ≫ (ihom Δ[1]).map (snd A B) = q := by
  rw [pairPath, ← curry_natural_right, lift_snd, curry_uncurry]

/-- Maps into paths in a product are determined by their two components. -/
theorem pathSpace_hom_ext {p q : K ⟶ pathSpace (A ⊗ B)}
    (h₁ : p ≫ (ihom Δ[1]).map (fst A B) = q ≫ (ihom Δ[1]).map (fst A B))
    (h₂ : p ≫ (ihom Δ[1]).map (snd A B) = q ≫ (ihom Δ[1]).map (snd A B)) : p = q := by
  refine uncurry_injective (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [← uncurry_natural_right, ← uncurry_natural_right, h₁]
  · rw [← uncurry_natural_right, ← uncurry_natural_right, h₂]

variable {X Z₁ Z₂ Y : SSet.{u}} (f : X ⟶ Z₁) (v : X ⟶ Z₂) (u : Y ⟶ Z₂)

/-- The first coordinate of a homotopy fibre product over a product is free. -/
theorem isWeakEquivalence_hoPullback_map_snd_snd [SSet.KanComplex X] [SSet.KanComplex Z₁]
    [SSet.KanComplex Z₂] [SSet.KanComplex Y] :
    IsWeakEquivalence (hoPullback.map (f := lift f v) (g := 𝟙 Z₁ ⊗ₘ u) (f' := v) (g' := u)
      (𝟙 X) (snd Z₁ Y) (snd Z₁ Z₂) (by simp) (by simp)) := by
  let R := hoPullback (hoPullback.fst v u ≫ f) (𝟙 Z₁)
  let toR : hoPullback (lift f v) (𝟙 Z₁ ⊗ₘ u) ⟶ R :=
    hoPullback.mk (hoPullback.map (𝟙 X) (snd Z₁ Y) (snd Z₁ Z₂) (by simp) (by simp))
      (hoPullback.snd _ _ ≫ fst Z₁ Y) (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst Z₁ Z₂))
      (by rw [hoPullback.map_fst_assoc, Category.id_comp, Category.assoc, pathSpace.map_ev,
        ← Category.assoc, ← hoPullback.condition₀]; simp)
      (by rw [Category.comp_id, Category.assoc, pathSpace.map_ev, ← Category.assoc,
        ← hoPullback.condition₁]; simp)
  let ofR : R ⟶ hoPullback (lift f v) (𝟙 Z₁ ⊗ₘ u) :=
    hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst v u)
      (lift (hoPullback.snd _ _) (hoPullback.fst _ _ ≫ hoPullback.snd v u))
      (pairPath (hoPullback.path _ _) (hoPullback.fst _ _ ≫ hoPullback.path v u))
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, lift_fst, ← pathSpace.map_ev, pairPath_fst_assoc]
          exact hoPullback.condition₀ _ _
        · simp only [Category.assoc, lift_snd, ← pathSpace.map_ev, pairPath_snd_assoc,
            hoPullback.condition₀])
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, ← pathSpace.map_ev,
            pairPath_fst_assoc]
          exact hoPullback.condition₁ _ _
        · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, ← pathSpace.map_ev,
            pairPath_snd_assoc, hoPullback.condition₁])
  have hofR : IsWeakEquivalence ofR := by
    refine isWeakEquivalence_of_homotopyInverse _ toR (congrArg HomotopyClass.mk ?_)
      (congrArg HomotopyClass.mk ?_)
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [toR, ofR, R]
      · simp [toR, ofR, R]
      · simp [toR, ofR, R]
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [toR, ofR, R]
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [toR, ofR, R]
      · refine pathSpace_hom_ext ?_ ?_ <;> simp [toR, ofR, R]
  have := kanComplex_hoPullback v u
  refine hofR.of_comp_left ?_
  have e : ofR ≫ hoPullback.map (𝟙 X) (snd Z₁ Y) (snd Z₁ Z₂) (by simp) (by simp) =
      hoPullback.fst (hoPullback.fst v u ≫ f) (𝟙 Z₁) := by
    refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [ofR, R]
  rw [e]
  exact isWeakEquivalence_hoPullback_fst_of_right _ (isWeakEquivalence_id _)

end FusionFieldTheory
