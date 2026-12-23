/-
The braiding given by a monoidal functor out of a product whose two sections are equivalences.
-/
import Canon.Lemmas.BraidedDualizability.ThreeCells.Multiplication
import Canon.PrTensor.Central

/-!
# Braidings from monoidal functors of two variables

Let `Φ : E₁ × E₂ ⥤ D` be a monoidal functor such that `x ↦ Φ (x, 𝟙)` and `y ↦ Φ (𝟙, y)` are
equivalences. Composing `Φ` with monoidal inverses of these two equivalences gives a unital
multiplication on `D`, so `D` is braided. For the composition along a 1-morphism of the
endomorphisms of an identity 2-morphism this is the argument of Eckmann and Hilton.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory MonoidalCategory Category

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

universe v₁ v₂ v u₁ u₂ u

variable {E₁ : Type u₁} [Category.{v₁} E₁] [MonoidalCategory E₁] {E₂ : Type u₂} [Category.{v₂} E₂]
  [MonoidalCategory E₂] {D : Type u} [Category.{v} D] [MonoidalCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- A monoidal equivalence has a monoidal inverse with monoidal counit. -/
theorem exists_monoidal_inverse (F : E₁ ⥤ D) [F.Monoidal] [F.IsEquivalence] :
    ∃ (G : D ⥤ E₁) (_ : G.Monoidal) (c : G ⋙ F ≅ 𝟭 D), ∀ X Y,
      μ F (G.obj X) (G.obj Y) ≫ F.map (μ G X Y) ≫ c.hom.app (X ⊗ Y) =
        c.hom.app X ⊗ₘ c.hom.app Y := by
  let e : E₁ ≌ D := F.asEquivalence
  let : e.functor.Monoidal := ‹F.Monoidal›
  let := e.inverseMonoidal
  refine ⟨e.inverse, inferInstance, e.counitIso, fun X Y => ?_⟩
  have : e.IsMonoidal := inferInstance
  have h' : F.map (μ e.inverse X Y) ≫ e.counitIso.hom.app (X ⊗ Y) =
      δ F (e.inverse.obj X) (e.inverse.obj Y) ≫
        (e.counitIso.hom.app X ⊗ₘ e.counitIso.hom.app Y) :=
    e.toAdjunction.map_μ_comp_counit_app_tensor X Y
  rw [h', Functor.Monoidal.μ_δ_assoc]

/-- A monoidal functor of two variables whose sections are equivalences makes the target
braided. -/
theorem nonempty_braidedCategory_of_product (Φ : E₁ × E₂ ⥤ D) [Φ.Monoidal]
    [(Prod.sectL E₁ (𝟙_ E₂) ⋙ Φ).IsEquivalence] [(Prod.sectR (𝟙_ E₁) E₂ ⋙ Φ).IsEquivalence] :
    Nonempty (BraidedCategory D) := by
  obtain ⟨GL, _, cL, hL⟩ := exists_monoidal_inverse (Prod.sectL E₁ (𝟙_ E₂) ⋙ Φ)
  obtain ⟨GR, _, cR, hR⟩ := exists_monoidal_inverse (Prod.sectR (𝟙_ E₁) E₂ ⋙ Φ)
  let a : ∀ A : D, Φ.obj ((GL.obj A, 𝟙_ E₂) : E₁ × E₂) ⟶ A := fun A => cL.hom.app A
  have natL : ∀ {A A' : D} (f : A ⟶ A'),
      Φ.map (Prod.mkHom (GL.map f) (𝟙 (𝟙_ E₂))) ≫ a A' = a A ≫ f :=
    fun f => cL.hom.naturality f
  have hL' : ∀ X Y, μ Φ ((GL.obj X, 𝟙_ E₂) : E₁ × E₂) ((GL.obj Y, 𝟙_ E₂) : E₁ × E₂) ≫
      Φ.map (Prod.mkHom (μ GL X Y) (λ_ (𝟙_ E₂)).hom) ≫ a (X ⊗ Y) = a X ⊗ₘ a Y := by
    intro X Y
    refine Eq.trans ?_ (hL X Y)
    change _ = (μ Φ ((GL.obj X, 𝟙_ E₂) : E₁ × E₂) ((GL.obj Y, 𝟙_ E₂) : E₁ × E₂) ≫
        Φ.map (Prod.mkHom (𝟙 (GL.obj X ⊗ GL.obj Y)) (λ_ (𝟙_ E₂)).hom)) ≫
      Φ.map (Prod.mkHom (μ GL X Y) (𝟙 (𝟙_ E₂))) ≫ a (X ⊗ Y)
    rw [assoc, ← Φ.map_comp_assoc]
    congr 3
    ext <;> simp
  let b : ∀ A : D, Φ.obj ((𝟙_ E₁, GR.obj A) : E₁ × E₂) ⟶ A := fun A => cR.hom.app A
  have natR : ∀ {A A' : D} (f : A ⟶ A'),
      Φ.map (Prod.mkHom (𝟙 (𝟙_ E₁)) (GR.map f)) ≫ b A' = b A ≫ f :=
    fun f => cR.hom.naturality f
  have hR' : ∀ X Y, μ Φ ((𝟙_ E₁, GR.obj X) : E₁ × E₂) ((𝟙_ E₁, GR.obj Y) : E₁ × E₂) ≫
      Φ.map (Prod.mkHom (λ_ (𝟙_ E₁)).hom (μ GR X Y)) ≫ b (X ⊗ Y) = b X ⊗ₘ b Y := by
    intro X Y
    refine Eq.trans ?_ (hR X Y)
    change _ = (μ Φ ((𝟙_ E₁, GR.obj X) : E₁ × E₂) ((𝟙_ E₁, GR.obj Y) : E₁ × E₂) ≫
        Φ.map (Prod.mkHom (λ_ (𝟙_ E₁)).hom (𝟙 (GR.obj X ⊗ GR.obj Y)))) ≫
      Φ.map (Prod.mkHom (𝟙 (𝟙_ E₁)) (μ GR X Y)) ≫ b (X ⊗ Y)
    rw [assoc, ← Φ.map_comp_assoc]
    congr 3
    ext <;> simp
  refine nonempty_braidedCategory_of_multiplication (GL.prod GR ⋙ Φ)
    (fun A => Φ.mapIso (Iso.prod (Iso.refl (GL.obj A))
      (Functor.Monoidal.εIso GR).symm) ≪≫ cL.app A)
    (fun B => Φ.mapIso (Iso.prod (Functor.Monoidal.εIso GL).symm
      (Iso.refl (GR.obj B))) ≪≫ cR.app B)
    ?_ ?_ ?_ ?_
  · intro A A' f
    change Φ.map (Prod.mkHom (GL.map f) (GR.map (𝟙 _))) ≫
        Φ.map (Prod.mkHom (𝟙 _) (η GR)) ≫ a A' =
      (Φ.map (Prod.mkHom (𝟙 _) (η GR)) ≫ a A) ≫ f
    rw [assoc, ← natL f, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
    congr 2
    ext <;> simp
  · intro B B' g
    change Φ.map (Prod.mkHom (GL.map (𝟙 _)) (GR.map g)) ≫
        Φ.map (Prod.mkHom (η GL) (𝟙 _)) ≫ b B' =
      (Φ.map (Prod.mkHom (η GL) (𝟙 _)) ≫ b B) ≫ g
    rw [assoc, ← natR g, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
    congr 2
    ext <;> simp
  · intro A A'
    change (μ Φ _ _ ≫ Φ.map (Prod.mkHom (μ GL A A') (μ GR (𝟙_ D) (𝟙_ D)))) ≫
        Φ.map (Prod.mkHom (GL.map (𝟙 _)) (GR.map (λ_ (𝟙_ D)).hom)) ≫
          Φ.map (Prod.mkHom (𝟙 _) (η GR)) ≫ a (A ⊗ A') =
      (Φ.map (Prod.mkHom (𝟙 _) (η GR)) ≫ a A) ⊗ₘ
        (Φ.map (Prod.mkHom (𝟙 _) (η GR)) ≫ a A')
    rw [← tensorHom_comp_tensorHom, ← hL', μ_natural_assoc, assoc, ← Φ.map_comp_assoc,
      ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
    congr 3
    ext
    · simp
    · simp [tensorHom_def]
  · intro A A'
    change (μ Φ _ _ ≫ Φ.map (Prod.mkHom (μ GL (𝟙_ D) (𝟙_ D)) (μ GR A A'))) ≫
        Φ.map (Prod.mkHom (GL.map (λ_ (𝟙_ D)).hom) (GR.map (𝟙 _))) ≫
          Φ.map (Prod.mkHom (η GL) (𝟙 _)) ≫ b (A ⊗ A') =
      (Φ.map (Prod.mkHom (η GL) (𝟙 _)) ≫ b A) ⊗ₘ
        (Φ.map (Prod.mkHom (η GL) (𝟙 _)) ≫ b A')
    rw [← tensorHom_comp_tensorHom, ← hR', μ_natural_assoc, assoc, ← Φ.map_comp_assoc,
      ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
    congr 3
    ext
    · simp [tensorHom_def]
    · simp

end BraidedDualizability.ThreeCells
