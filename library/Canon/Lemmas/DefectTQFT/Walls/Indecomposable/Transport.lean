/-
Bimodule idempotents of a label, of its algebra of bimodules and of included algebras.
-/
import Canon.DefectTQFT.ComponentInclusion
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.RegularEndo
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bilinear
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# Bimodule idempotents and change of category

* `DefectTQFT.Walls.forall_idempotent_iff_of_underlying`: an algebra over `(A, B)` and the algebra
  of bimodules over the pair that it is both have or both lack bimodule idempotents other than
  zero and the identity.
* `DefectTQFT.Walls.forall_idempotent_iff_of_included`: so do an algebra of a component and the
  included algebra.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj
open TensorCat (FrobeniusAlgebraOver componentSubcategory)

namespace DefectTQFT.Walls

section Underlying

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [Preadditive E] [MonoidalPreadditive E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

/-- A conjugate of an endomorphism that commutes with both actions is a map of bimodules. -/
def conjugateEndo {A B : E} [MonObj A] [MonObj B] {Φ : FrobeniusAlgebraOver A B}
    {P : Bimod (Mon.mk A) (Mon.mk B)} (e : Φ.obj ≅ P.X)
    (hl : Φ.bimodule.actLeft ≫ e.hom = A ◁ e.hom ≫ P.actLeft)
    (hr : Φ.bimodule.actRight ≫ e.hom = e.hom ▷ B ≫ P.actRight) {x : Φ.obj ⟶ Φ.obj}
    (hxl : A ◁ x ≫ Φ.bimodule.actLeft = Φ.bimodule.actLeft ≫ x)
    (hxr : x ▷ B ≫ Φ.bimodule.actRight = Φ.bimodule.actRight ≫ x) : P ⟶ P where
  hom := e.inv ≫ x ≫ e.hom
  left_act_hom := (cancel_epi (A ◁ e.hom)).1 (by
    change _ = A ◁ e.hom ≫ A ◁ (e.inv ≫ x ≫ e.hom) ≫ P.actLeft
    rw [← whiskerLeft_comp_assoc, e.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← hl, reassoc_of% hxl, ← reassoc_of% hl, e.hom_inv_id_assoc])
  right_act_hom := (cancel_epi (e.hom ▷ B)).1 (by
    change _ = e.hom ▷ B ≫ (e.inv ≫ x ≫ e.hom) ▷ B ≫ P.actRight
    rw [← comp_whiskerRight_assoc, e.hom_inv_id_assoc, comp_whiskerRight,
      Category.assoc, ← hr, reassoc_of% hxr, ← reassoc_of% hr, e.hom_inv_id_assoc])

/-- An algebra over `(A, B)` and the algebra of bimodules over the pair that it is both have or
both lack bimodule idempotents other than zero and the identity. -/
theorem forall_idempotent_iff_of_underlying (Φ : FrobeniusAlgebraOver A B)
    (Ψ : BimodulesOverPair hA hB) [MonObj Ψ]
    (e : Φ.obj ≅ (BimodulesOverPair.underlying hA hB).obj Ψ)
    (hl : Φ.bimodule.actLeft ≫ e.hom =
      A ◁ e.hom ≫ ((BimodulesOverPair.bimod hA hB).obj Ψ).actLeft)
    (hr : Φ.bimodule.actRight ≫ e.hom =
      e.hom ▷ B ≫ ((BimodulesOverPair.bimod hA hB).obj Ψ).actRight)
    (hμ : μ[Φ.obj] ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ (BimodulesOverPair.underlying hA hB) Ψ Ψ ≫
        (BimodulesOverPair.underlying hA hB).map μ[Ψ]) :
    (∀ x : Φ.obj ⟶ Φ.obj, IsBimoduleEndo Φ.obj x → x ≫ x = x → x = 0 ∨ x = 𝟙 _) ↔
      ∀ y : Ψ ⟶ Ψ, IsBimoduleEndo Ψ y → y ≫ y = y → y = 0 ∨ y = 𝟙 _ := by
  -- endomorphisms that correspond are bimodule endomorphisms together
  have key : ∀ (x : Φ.obj ⟶ Φ.obj) (y : Ψ ⟶ Ψ), x ≫ e.hom = e.hom ≫
      (BimodulesOverPair.underlying hA hB).map y →
      (IsBimoduleEndo Φ.obj x ↔ IsBimoduleEndo Ψ y) := by
    intro x y h
    have hepi : ∀ f g : Ψ ⊗ Ψ ⟶ Ψ,
        (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ (BimodulesOverPair.underlying hA hB) Ψ Ψ ≫
            (BimodulesOverPair.underlying hA hB).map f =
          (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ (BimodulesOverPair.underlying hA hB) Ψ Ψ ≫
              (BimodulesOverPair.underlying hA hB).map g → f = g := fun f g hfg =>
      Bimod.hom_ext _ _ ((IsSplitEpi.mk' ⟨BimodulesOverPair.incl hA hB Ψ Ψ,
        BimodulesOverPair.incl_proj hA hB Ψ Ψ⟩).epi.left_cancellation _ _
        ((cancel_epi (e.hom ⊗ₘ e.hom)).1 hfg))
    have hL : (Φ.obj ◁ x ≫ μ[Φ.obj]) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ (BimodulesOverPair.underlying hA hB) Ψ Ψ ≫
            (BimodulesOverPair.underlying hA hB).map (Ψ ◁ y ≫ μ[Ψ]) := by
      rw [Category.assoc, hμ, (BimodulesOverPair.underlying hA hB).map_comp,
          ← Functor.LaxMonoidal.μ_natural_right_assoc,
        ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, h]
    have hR : (x ▷ Φ.obj ≫ μ[Φ.obj]) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ (BimodulesOverPair.underlying hA hB) Ψ Ψ ≫
            (BimodulesOverPair.underlying hA hB).map (y ▷ Ψ ≫ μ[Ψ]) := by
      rw [Category.assoc, hμ, (BimodulesOverPair.underlying hA hB).map_comp,
          ← Functor.LaxMonoidal.μ_natural_left_assoc,
        ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, h]
    have hC : (μ[Φ.obj] ≫ x) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ (BimodulesOverPair.underlying hA hB) Ψ Ψ ≫
            (BimodulesOverPair.underlying hA hB).map (μ[Ψ] ≫ y) := by
      rw [Category.assoc, h, reassoc_of% hμ, (BimodulesOverPair.underlying hA hB).map_comp]
    constructor
    · intro hx
      exact ⟨hepi _ _ (by rw [← hL, ← hC, hx.left]), hepi _ _ (by rw [← hR, ← hC, hx.right])⟩
    · intro hy
      exact ⟨(cancel_mono e.hom).1 (by rw [hL, hC, hy.left]),
        (cancel_mono e.hom).1 (by rw [hR, hC, hy.right])⟩
  constructor
  · intro hΦ y hy hyy
    have hx : (e.hom ≫ (BimodulesOverPair.underlying hA hB).map y ≫ e.inv) ≫ e.hom = e.hom ≫
        (BimodulesOverPair.underlying hA hB).map y := by simp
    rcases hΦ _ ((key _ y hx).2 hy) (by simp [← (BimodulesOverPair.underlying hA hB).map_comp_assoc,
        hyy]) with h | h
    · left
      refine Bimod.hom_ext _ _ ((cancel_epi e.hom).1 ?_)
      change e.hom ≫ (BimodulesOverPair.underlying hA hB).map y = e.hom ≫ 0
      rw [← hx, h, zero_comp, comp_zero]
    · right
      refine Bimod.hom_ext _ _ ((cancel_epi e.hom).1 ?_)
      change e.hom ≫ (BimodulesOverPair.underlying hA hB).map y = e.hom ≫ 𝟙 _
      rw [← hx, h, Category.id_comp, Category.comp_id]
  · intro hΨ x hx hxx
    have hxl : A ◁ x ≫ Φ.bimodule.actLeft = Φ.bimodule.actLeft ≫ x := by
      rw [← leftElement_mul Φ, whisker_exchange_assoc, hx.left, Category.assoc]
    have hxr : x ▷ B ≫ Φ.bimodule.actRight = Φ.bimodule.actRight ≫ x := by
      rw [← mul_rightElement Φ, ← whisker_exchange_assoc, hx.right, Category.assoc]
    let y : Ψ ⟶ Ψ := conjugateEndo (P := (BimodulesOverPair.bimod hA hB).obj Ψ) e hl hr hxl hxr
    have h : x ≫ e.hom = e.hom ≫ (BimodulesOverPair.underlying hA hB).map y := by
      change x ≫ e.hom = e.hom ≫ e.inv ≫ x ≫ e.hom
      rw [e.hom_inv_id_assoc]
    rcases hΨ y ((key x y h).1 hx) (Bimod.hom_ext _ _ (by
      change (e.inv ≫ x ≫ e.hom) ≫ e.inv ≫ x ≫ e.hom = e.inv ≫ x ≫ e.hom
      simp [reassoc_of% hxx])) with h' | h'
    · left
      rw [← cancel_mono e.hom, h, h', zero_comp]
      exact comp_zero
    · right
      rw [← cancel_mono e.hom, h, h', (BimodulesOverPair.underlying hA hB).map_id, Category.comp_id,
          Category.id_comp]

end Underlying

section Included

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [Preadditive C] {U : C}
  (R : Retract U (𝟙_ C))

/-- An algebra of a component and the included algebra both have or both lack bimodule
idempotents other than zero and the identity. -/
theorem forall_idempotent_iff_of_included
    (F : Mon (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (∀ x : F.X.obj ⟶ F.X.obj, IsBimoduleEndo ((componentInclusion R).mapMon.obj F).X x →
        x ≫ x = x → x = 0 ∨ x = 𝟙 _) ↔
      ∀ y : F.X ⟶ F.X, IsBimoduleEndo F.X y → y ≫ y = y → y = 0 ∨ y = 𝟙 _ := by
  have hμ : μ[((componentInclusion R).mapMon.obj F).X] = μ[F.X].hom := Category.id_comp _
  constructor
  · intro h y hy hyy
    have h1 := congrArg InducedCategory.Hom.hom hy.left
    have h2 := congrArg InducedCategory.Hom.hom hy.right
    have hy' : IsBimoduleEndo ((componentInclusion R).mapMon.obj F).X y.hom :=
      ⟨by rw [hμ]; exact h1, by rw [hμ]; exact h2⟩
    rcases h y.hom hy' (congrArg InducedCategory.Hom.hom hyy) with h' | h'
    · exact Or.inl (ObjectProperty.hom_ext _ h')
    · exact Or.inr (ObjectProperty.hom_ext _ h')
  · intro h x hx hxx
    have h1 := hx.left
    have h2 := hx.right
    rw [hμ] at h1 h2
    rcases h (ObjectProperty.homMk x) ⟨ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2⟩
      (ObjectProperty.hom_ext _ hxx) with h' | h'
    · exact Or.inl (congrArg InducedCategory.Hom.hom h')
    · exact Or.inr (congrArg InducedCategory.Hom.hom h')

end Included

end DefectTQFT.Walls
