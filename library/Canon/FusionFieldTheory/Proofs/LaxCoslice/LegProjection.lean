/-
Homotopy fibre products over a product with an equivalence in one factor of a leg.
-/
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Projection from a product base

Let `t : E ⟶ A`, `h : E ⟶ B`, `γ : U ⟶ B` and `κ : R ⟶ A` a weak homotopy equivalence. A point
of the homotopy fibre product of `(t, h)` and `κ ⊗ γ` is one of that of `h` and `γ` with a path
from its image in `A` to a point of `R`, so forgetting the factor `A` is a weak homotopy
equivalence.

## Main results

* `FusionFieldTheory.isWeakEquivalence_hoPullback_map_snd_leg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace FusionFieldTheory

variable {E A B U R : SSet.{u}} (t : E ⟶ A) (h : E ⟶ B) (γ : U ⟶ B) [SSet.KanComplex E]
  [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex U] [SSet.KanComplex R]

/-- **Forgetting a factor with an equivalence.** -/
theorem isWeakEquivalence_hoPullback_map_snd_leg {κ : R ⟶ A} (hκ : IsWeakEquivalence κ) :
    IsWeakEquivalence (hoPullback.map (f := lift t h) (g := κ ⊗ₘ γ) (f' := h) (g' := γ) (𝟙 E)
      (snd R U) (snd A B) (by simp) (by simp)) := by
  have := kanComplex_tensor A B
  have := kanComplex_tensor A U
  have := kanComplex_tensor R U
  have := kanComplex_hoPullback h γ
  let m := hoPullback.map (f := lift t h) (g := 𝟙 A ⊗ₘ γ) (f' := h) (g' := γ) (𝟙 E)
    (snd A U) (snd A B) (by simp) (by simp)
  let r := hoPullback.map (f := lift t h) (g := κ ⊗ₘ γ) (f' := lift t h) (g' := 𝟙 A ⊗ₘ γ) (𝟙 E)
    (κ ⊗ₘ 𝟙 U) (𝟙 _) (by simp) (by simp [tensorHom_def])
  have hr : IsWeakEquivalence r :=
    isWeakEquivalence_hoPullback_map (isWeakEquivalence_id E)
      (isWeakEquivalence_tensorHom_of_kanComplex hκ (isWeakEquivalence_id U)) _ _
  let v := hoPullback.fst h γ ≫ t
  let W := hoPullback v (𝟙 A)
  let ψ : hoPullback (lift t h) (𝟙 A ⊗ₘ γ) ⟶ W :=
    hoPullback.mk m (hoPullback.snd _ _ ≫ fst A U)
      (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst A B))
      (by
        rw [reassoc_of% (hoPullback.map_fst (f := lift t h) (g := 𝟙 A ⊗ₘ γ) (f' := h) (g' := γ)
          (𝟙 E) (snd A U) (snd A B) _ _), Category.assoc, pathSpace.map_ev,
          ← hoPullback.condition₀_assoc, lift_fst])
      (by
        rw [Category.comp_id, Category.assoc, pathSpace.map_ev, ← hoPullback.condition₁_assoc,
          tensorHom_fst, Category.comp_id])
  let χ : W ⟶ hoPullback (lift t h) (𝟙 A ⊗ₘ γ) :=
    hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst h γ)
      (lift (hoPullback.snd _ _) (hoPullback.fst _ _ ≫ hoPullback.snd h γ))
      (MonoidalClosed.curry (lift (MonoidalClosed.uncurry (hoPullback.path v (𝟙 A)))
        (MonoidalClosed.uncurry (hoPullback.fst v (𝟙 A) ≫ hoPullback.path h γ))))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, comp_lift,
          ← pathSpace.comp_ev, ← pathSpace.comp_ev, ← hoPullback.condition₀, Category.assoc,
          Category.assoc, Category.assoc, ← hoPullback.condition₀])
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, lift_map,
          ← pathSpace.comp_ev, ← pathSpace.comp_ev, ← hoPullback.condition₁, Category.comp_id,
          Category.assoc, Category.assoc, ← hoPullback.condition₁])
  have pair : ∀ {K : SSet.{u}} (c c' : K ⟶ pathSpace (A ⊗ B)),
      c ≫ (ihom Δ[1]).map (fst A B) = c' ≫ (ihom Δ[1]).map (fst A B) →
      c ≫ (ihom Δ[1]).map (snd A B) = c' ≫ (ihom Δ[1]).map (snd A B) → c = c' := fun c c' h₁ h₂ ↦
    MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _
      (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h₁])
      (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h₂]))
  have hfst : ∀ {K : SSet.{u}} (a : K ⟶ pathSpace A) (b : K ⟶ pathSpace B),
      MonoidalClosed.curry (lift (MonoidalClosed.uncurry a) (MonoidalClosed.uncurry b)) ≫
        (ihom Δ[1]).map (fst A B) = a := fun a b ↦ MonoidalClosed.uncurry_injective (by
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, lift_fst])
  have hsnd : ∀ {K : SSet.{u}} (a : K ⟶ pathSpace A) (b : K ⟶ pathSpace B),
      MonoidalClosed.curry (lift (MonoidalClosed.uncurry a) (MonoidalClosed.uncurry b)) ≫
        (ihom Δ[1]).map (snd A B) = b := fun a b ↦ MonoidalClosed.uncurry_injective (by
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, lift_snd])
  have : IsIso ψ := by
    refine ⟨χ, hoPullback.hom_ext ?_ ?_ ?_, hoPullback.hom_ext ?_ ?_ ?_⟩
    · simp [ψ, χ, m]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [ψ, χ, m]
    · rw [Category.assoc, Category.id_comp, hoPullback.mk_path]
      refine pair _ _ ?_ ?_
      · rw [Category.assoc, hfst]
        simp [ψ]
      · rw [Category.assoc, hsnd]
        simp [ψ, m]
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [ψ, χ, m]
      · simp [ψ, χ, m]
      · simp [ψ, χ, m, hsnd]
    · simp [ψ, χ]
    · simp [ψ, χ, hfst]
  have hm : IsWeakEquivalence m := by
    have e : ψ ≫ hoPullback.fst _ _ = m := hoPullback.mk_fst _ _ _ _ _
    rw [← e]
    exact (isWeakEquivalence_of_isIso ψ).comp
      (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence v (isWeakEquivalence_id A))
  refine (congrArg IsWeakEquivalence ?_).mp (hr.comp hm)
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  congr 1

end FusionFieldTheory
