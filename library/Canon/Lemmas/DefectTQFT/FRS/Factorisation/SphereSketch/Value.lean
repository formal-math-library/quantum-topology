/-
The value of the sketch of the sphere with two bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Slabs
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Crossings
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkFields
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelValue

/-!
# The value of the two-point sphere

The eleven windows of the sketch compose to the two fields with units in the middle, joined by
the product and the counit, after the two morphisms which close the columns.

## Main results

* `DefectTQFT.FRS.SphereSketch.field_pair`: a field fed by a pair is a comultiplication.
* `DefectTQFT.FRS.SphereSketch.comul_comul_nested`: two nested edges between two vertices.
* `DefectTQFT.FRS.SphereSketch.readsAs_sketch`: the value.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj RibbonGraphB
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork
open scoped ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- **Two vertices joined by two nested edges multiply.** -/
theorem comul_comul_nested (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) :
    (Δ[A] ⊗ₘ Δ[A]) ⊗≫ A ◁ pairing A ▷ A ⊗≫ pairing A = μ[A] ≫ ε[A] := by
  calc _ = 𝟙 _ ⊗≫ A ◁ Δ[A] ⊗≫
        (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A) ▷ A ⊗≫ pairing A := by
        rw [tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ⊗≫ pairing A := by
        rw [comul_whiskerRight_pairing]
        monoidal
    _ = μ[A] ≫ (Δ[A] ≫ μ[A]) ≫ ε[A] := by
        rw [← FrobeniusObj.mul_comul', pairing]
        monoidal
    _ = _ := by rw [hμΔ, Category.id_comp]

variable [BraidedCategory C] {U V : C}

/-- **A field fed by a pair is the field with the unit in the middle, comultiplied.** -/
theorem field_pair (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    (𝟙 _ : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ copairing A ▷ V ⊗≫ U ◁ A ◁ (β_ A V).hom ⊗≫
      ((α_ U A V).inv ≫ f) ▷ A = bareField A f ≫ Δ[A] := by
  have hnat : copairing A ▷ V ≫ (α_ A A V).hom ≫ A ◁ (β_ A V).hom ≫ (α_ A V A).inv ≫
      (β_ A V).hom ▷ A ≫ (α_ V A A).hom = (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ copairing A := by
    have h := BraidedCategory.braiding_naturality_left (copairing A) V
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simpa using h
  symm
  calc bareField A f ≫ Δ[A]
      = bareField A f ≫ (ρ_ A).inv ≫ A ◁ copairing A ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
        rw [whiskerLeft_copairing_mul, Iso.inv_hom_id_assoc]
    _ = 𝟙 _ ⊗≫ (bareField A f ▷ 𝟙_ C ≫ A ◁ copairing A) ⊗≫ μ[A] ▷ A := by monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ V) ◁ copairing A ⊗≫ (bareField A f ▷ A ≫ μ[A]) ▷ A := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ copairing A) ⊗≫
          U ◁ (β_ A V).inv ▷ A ⊗≫ ((α_ U A V).inv ≫ f) ▷ A := by
        rw [bareField_whiskerRight_mul A f hr]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ copairing A ▷ V ⊗≫ U ◁ A ◁ (β_ A V).hom ⊗≫
          U ◁ ((β_ A V).hom ≫ (β_ A V).inv) ▷ A ⊗≫ ((α_ U A V).inv ≫ f) ▷ A := by
        rw [← hnat]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- **The algebra of the two-point sphere.** -/
theorem sphere_eq (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hr : ∀ b, φ b ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true (l b) (r b)).actRight ≫ φ b)
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false) :
    (𝟙 (𝟙_ C)) ⊗≫ c ⊗≫ a ▷ (r true ⊗ r false) ⊗≫
      l true ◁ (β_ (l false) (r true)).hom ▷ r false ⊗≫
      l true ◁ r true ◁ l false ◁ copairing A ▷ r false ⊗≫
      l true ◁ r true ◁ l false ◁ A ◁ (β_ A (r false)).hom ⊗≫
      l true ◁ r true ◁ ((α_ (l false) A (r false)).inv ≫ φ false) ▷ A ⊗≫
      l true ◁ copairing A ▷ (r true ⊗ A ⊗ A) ⊗≫
      l true ◁ A ◁ (β_ A (r true)).hom ▷ (A ⊗ A) ⊗≫
      ((α_ (l true) A (r true)).inv ≫ φ true) ▷ (A ⊗ A ⊗ A) ⊗≫
      A ◁ pairing A ▷ A ⊗≫ pairing A =
    fieldCopairing a c ≫ (bareField A (φ true) ⊗ₘ bareField A (φ false)) ≫ μ[A] ≫ ε[A] := by
  calc _ = 𝟙 _ ⊗≫ c ⊗≫ a ▷ (r true ⊗ r false) ⊗≫
        l true ◁ (β_ (l false) (r true)).hom ▷ r false ⊗≫
        (l true ⊗ r true) ◁ ((𝟙 _ : l false ⊗ r false ⟶ l false ⊗ r false) ⊗≫
          l false ◁ copairing A ▷ r false ⊗≫ l false ◁ A ◁ (β_ A (r false)).hom ⊗≫
          ((α_ (l false) A (r false)).inv ≫ φ false) ▷ A) ⊗≫
        ((𝟙 _ : l true ⊗ r true ⟶ l true ⊗ r true) ⊗≫
          l true ◁ copairing A ▷ r true ⊗≫ l true ◁ A ◁ (β_ A (r true)).hom ⊗≫
          ((α_ (l true) A (r true)).inv ≫ φ true) ▷ A) ▷ (A ⊗ A) ⊗≫
        A ◁ pairing A ▷ A ⊗≫ pairing A := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ a ▷ (r true ⊗ r false) ⊗≫
        l true ◁ (β_ (l false) (r true)).hom ▷ r false ⊗≫
        (bareField A (φ true) ⊗ₘ bareField A (φ false)) ⊗≫
        ((Δ[A] ⊗ₘ Δ[A]) ⊗≫ A ◁ pairing A ▷ A ⊗≫ pairing A) := by
        rw [field_pair A _ (hr false), field_pair A _ (hr true)]
        have hx : (bareField A (φ true) ≫ Δ[A]) ⊗ₘ (bareField A (φ false) ≫ Δ[A]) =
            (bareField A (φ true) ⊗ₘ bareField A (φ false)) ≫ (Δ[A] ⊗ₘ Δ[A]) :=
          tensorHom_comp_tensorHom _ _ _ _ |>.symm
        calc _ = 𝟙 _ ⊗≫ c ⊗≫ a ▷ (r true ⊗ r false) ⊗≫
              l true ◁ (β_ (l false) (r true)).hom ▷ r false ⊗≫
              ((bareField A (φ true) ≫ Δ[A]) ⊗ₘ (bareField A (φ false) ≫ Δ[A])) ⊗≫
              A ◁ pairing A ▷ A ⊗≫ pairing A := by
              rw [tensorHom_def']
              monoidal
          _ = _ := by
              rw [hx]
              monoidal
    _ = _ := by
        rw [comul_comul_nested A hμΔ, fieldCopairing, tensorμ,
          show a ⊗ₘ c = 𝟙_ C ◁ c ≫ a ▷ (r true ⊗ r false) from tensorHom_def' a c]
        monoidal

end Algebra

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A : C} [FrobeniusObj A]

section slabHom

variable {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (a : 𝟙_ C ⟶ l true ⊗ l false)
  (c : 𝟙_ C ⟶ r true ⊗ r false)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

theorem slabHom_capFalse :
    (sketch A φ a c).slabHom (.cap false) [] [] =
      (c ≫ r true ◁ (ρ_ (r false)).inv : 𝟙_ C ⟶ r true ⊗ (r false ⊗ 𝟙_ C)) := by
  show (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ c ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(r true, true), (r false, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ (r true) (r false ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
      r true ◁ ((α_ (r false) (𝟙_ C) (𝟙_ C)).hom ≫ r false ◁ (λ_ (𝟙_ C)).hom)) = _
  rw [(tensorListIso_small _ _).2.2.1]
  monoidal

theorem slabHom_capTrue :
    (sketch A φ a c).slabHom (.cap true) (Rect.cap true).passing.1 (Rect.cap true).passing.2 =
      ((λ_ _).inv ≫ a ▷ (r true ⊗ (r false ⊗ 𝟙_ C)) ≫ (α_ (l true) (l false) _).hom :
        r true ⊗ (r false ⊗ 𝟙_ C) ⟶ l true ⊗ (l false ⊗ (r true ⊗ (r false ⊗ 𝟙_ C)))) := by
  show (λ_ _).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ a ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(l true, true), (l false, true)]).hom) ▷
        (r true ⊗ (r false ⊗ 𝟙_ C)) ≫
    ((α_ (l true) (l false ⊗ 𝟙_ C) (r true ⊗ (r false ⊗ 𝟙_ C))).hom ≫
      l true ◁ ((α_ (l false) (𝟙_ C) _).hom ≫ l false ◁ (λ_ _).hom)) = _
  rw [(tensorListIso_small _ _).2.2.1]
  monoidal

theorem slabHom_pairSouth :
    (sketch A φ a c).slabHom (.pair false) (Rect.pair false).passing.1
        (Rect.pair false).passing.2 =
      (l true ◁ r true ◁ l false ◁ ((λ_ _).inv ≫ copairing A ▷ (r false ⊗ 𝟙_ C) ≫
          (α_ A A _).hom) :
        l true ⊗ (r true ⊗ (l false ⊗ (r false ⊗ 𝟙_ C))) ⟶
          l true ⊗ (r true ⊗ (l false ⊗ (A ⊗ (A ⊗ (r false ⊗ 𝟙_ C)))))) := by
  show l true ◁ r true ◁ l false ◁ ((λ_ _).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ copairing A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true)]).hom) ▷ (r false ⊗ 𝟙_ C) ≫
    ((α_ A (A ⊗ 𝟙_ C) (r false ⊗ 𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) _).hom ≫ A ◁ (λ_ _).hom))) = _
  rw [(tensorListIso_small A A).2.2.1]
  monoidal

theorem slabHom_fieldSouth :
    (sketch A φ a c).slabHom (.field false) (Rect.field false).passing.1
        (Rect.field false).passing.2 =
      (l true ◁ r true ◁ ((𝟙 _ : l false ⊗ (A ⊗ (r false ⊗ (A ⊗ 𝟙_ C))) ⟶ _) ⊗≫
          ((α_ (l false) A (r false)).inv ≫ φ false) ▷ (A ⊗ 𝟙_ C)) :
        l true ⊗ (r true ⊗ (l false ⊗ (A ⊗ (r false ⊗ (A ⊗ 𝟙_ C))))) ⟶
          l true ⊗ (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) := by
  show l true ◁ r true ◁ (((l false ◁ (A ◁ (r false ◁ (λ_ (A ⊗ 𝟙_ C)).inv ≫
      (α_ (r false) (𝟙_ C) (A ⊗ 𝟙_ C)).inv) ≫ (α_ A _ (A ⊗ 𝟙_ C)).inv)) ≫
      (α_ (l false) _ (A ⊗ 𝟙_ C)).inv) ≫
    ((tensorListIso signedObj [(l false, true), (A, true), (r false, true)]).inv ≫ 𝟙 _ ≫
      ((α_ (l false) A (r false)).inv ≫ φ false) ≫ 𝟙 _ ≫
        (tensorListIso signedObj [(A, true)]).hom) ▷ (A ⊗ 𝟙_ C) ≫
    ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom)) = _
  rw [tensorListIso_three_inv, (tensorListIso_small A A).1]
  monoidal

theorem slabHom_pairNorth :
    (sketch A φ a c).slabHom (.pair true) (Rect.pair true).passing.1 (Rect.pair true).passing.2 =
      (l true ◁ ((λ_ _).inv ≫ copairing A ▷ (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (α_ A A _).hom) :
        l true ⊗ (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ⟶
          l true ⊗ (A ⊗ (A ⊗ (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))) := by
  show l true ◁ ((λ_ _).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ copairing A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true)]).hom) ▷
        (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫
    ((α_ A (A ⊗ 𝟙_ C) _).hom ≫ A ◁ ((α_ A (𝟙_ C) _).hom ≫ A ◁ (λ_ _).hom))) = _
  rw [(tensorListIso_small A A).2.2.1]
  monoidal

theorem slabHom_fieldNorth :
    (sketch A φ a c).slabHom (.field true) (Rect.field true).passing.1
        (Rect.field true).passing.2 =
      ((𝟙 _ : l true ⊗ (A ⊗ (r true ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) ⟶ _) ⊗≫
          ((α_ (l true) A (r true)).inv ≫ φ true) ▷ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) :
        l true ⊗ (A ⊗ (r true ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) ⟶
          A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) := by
  show (((l true ◁ (A ◁ (r true ◁ (λ_ _).inv ≫ (α_ (r true) (𝟙_ C) _).inv) ≫
      (α_ A _ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv)) ≫
      (α_ (l true) _ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv) ≫
    ((tensorListIso signedObj [(l true, true), (A, true), (r true, true)]).inv ≫ 𝟙 _ ≫
      ((α_ (l true) A (r true)).inv ≫ φ true) ≫ 𝟙 _ ≫
        (tensorListIso signedObj [(A, true)]).hom) ▷ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫
    ((α_ A (𝟙_ C) (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).hom ≫ A ◁ (λ_ _).hom)) = _
  rw [tensorListIso_three_inv, (tensorListIso_small A A).1]
  monoidal

theorem slabHom_edgeTrue :
    (sketch A φ a c).slabHom (.edge true) (Rect.edge true).passing.1 (Rect.edge true).passing.2 =
      (A ◁ ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ 𝟙_ C) ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  show A ◁ ((A ◁ (A ◁ (λ_ (A ⊗ 𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ 𝟙_ C) ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

theorem slabHom_edgeFalse :
    (sketch A φ a c).slabHom (.edge false) [] [] =
      ((α_ A A _).inv ≫ pairing A ▷ 𝟙_ C ≫ (λ_ _).hom : A ⊗ (A ⊗ 𝟙_ C) ⟶ 𝟙_ C) := by
  show (A ◁ (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      𝟙_ C ≫ (λ_ _).hom = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

end slabHom

/-- **The value of the sketch of the two-point sphere.** -/
theorem readsAs_sketch (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {l r : Bool → C}
    (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false) (e : ℝ ≃o ℝ)
    (he : ContDiff ℝ ∞ e) {t₀ t₁ : ℝ} (h₀ : e t₀ = -6) (h₁ : e t₁ = 19 / 10) :
    ((sketch A φ a c).precomp e he).ReadsAs hθ t₀ t₁ (w := []) (w' := [])
      (fieldCopairing a c ≫ (bareField A (φ true) ⊗ₘ bareField A (φ false)) ≫ μ[A] ≫ ε[A] :
        𝟙_ C ⟶ 𝟙_ C) := by
  set S := (sketch A φ a c).precomp e he
  have key : ∀ k : Rect, S.ReadsAs hθ (e.symm k.window.1) (e.symm k.window.2)
      (S.slabHom k k.passing.1 k.passing.2) := fun k => by
    have e₁ := e.apply_symm_apply k.window.1
    have e₂ := e.apply_symm_apply k.window.2
    refine GraphSketch.IsCouponSlab.readsAs hθ
      (GraphSketch.IsCouponSlab.precomp (by rw [e₁, e₂]; exact isCouponSlab_sketch A φ a c k))
      ((sketch A φ a c).isWindow_precomp ?_)
    rw [e₁, e₂]
    exact isWindow_sketch A φ a c k.window_mem.1 k.window_mem.2.1 k.window_mem.2.2
  obtain rfl : t₀ = e.symm (-6) := by rw [← h₀, e.symm_apply_apply]
  obtain rfl : t₁ = e.symm (19 / 10) := by rw [← h₁, e.symm_apply_apply]
  have win : ∀ {q : ℝ}, q ∈ levels → -6 < q → S.IsWindow (e.symm (-6)) (e.symm q) :=
    fun hq hlt => (sketch A φ a c).isWindow_precomp (by
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact isWindow_sketch A φ a c (by simp [levels]) hq hlt)
  have w₁ := (key (.cap false)).comp hθ (key (.cap true))
    (win (q := -(16 / 5)) (by simp [levels]) (by norm_num))
  have w₂ := w₁.comp hθ
    (readsAs_sorting hθ A φ a c e he (t' := e.symm (-2)) (e.apply_symm_apply _)
      (e.apply_symm_apply _)) (win (by simp [levels]) (by norm_num))
  have w₃ := w₂.comp hθ (key (.pair false))
    (win (q := -(3 / 2)) (by simp [levels]) (by norm_num))
  have w₄ := w₃.comp hθ
    (readsAs_legSouth hθ A φ a c e he (t' := e.symm (-(13 / 10))) (e.apply_symm_apply _)
      (e.apply_symm_apply _)) (win (by simp [levels]) (by norm_num))
  have w₅ := w₄.comp hθ (key (.field false))
    (win (q := -(7 / 10)) (by simp [levels]) (by norm_num))
  have w₆ := w₅.comp hθ (key (.pair true))
    (win (q := 19 / 40) (by simp [levels]) (by norm_num))
  have w₇ := w₆.comp hθ
    (readsAs_legNorth hθ A φ a c e he (t' := e.symm (7 / 10)) (e.apply_symm_apply _)
      (e.apply_symm_apply _)) (win (by simp [levels]) (by norm_num))
  have w₈ := w₇.comp hθ (key (.field true))
    (win (q := 13 / 10) (by simp [levels]) (by norm_num))
  have w₉ := w₈.comp hθ (key (.edge true))
    (win (q := 8 / 5) (by simp [levels]) (by norm_num))
  have w₀ := w₉.comp hθ (key (.edge false))
    (win (q := 19 / 10) (by simp [levels]) (by norm_num))
  refine cast (congrArg (fun ψ => S.ReadsAs hθ (e.symm (-6)) (e.symm (19 / 10)) ψ) ?_) w₀
  refine Eq.trans ?_ (sphere_eq A hμΔ φ (fun b => (hφ b).2) a c)
  show ((((((((((sketch A φ a c).slabHom (.cap false) [] [] ≫
      (sketch A φ a c).slabHom (.cap true) (Rect.cap true).passing.1
        (Rect.cap true).passing.2) ≫ _) ≫
      (sketch A φ a c).slabHom (.pair false) (Rect.pair false).passing.1
        (Rect.pair false).passing.2) ≫ _) ≫
      (sketch A φ a c).slabHom (.field false) (Rect.field false).passing.1
        (Rect.field false).passing.2) ≫
      (sketch A φ a c).slabHom (.pair true) (Rect.pair true).passing.1
        (Rect.pair true).passing.2) ≫ _) ≫
      (sketch A φ a c).slabHom (.field true) (Rect.field true).passing.1
        (Rect.field true).passing.2) ≫
      (sketch A φ a c).slabHom (.edge true) (Rect.edge true).passing.1
        (Rect.edge true).passing.2) ≫
      (sketch A φ a c).slabHom (.edge false) [] [] = _
  rw [slabHom_capFalse, slabHom_capTrue, slabHom_pairSouth, slabHom_fieldSouth, slabHom_pairNorth,
    slabHom_fieldNorth, slabHom_edgeTrue, slabHom_edgeFalse]
  monoidal

end DefectTQFT.FRS.SphereSketch

end
