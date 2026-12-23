/-
A 1-morphism that is the sum of two retracts, in split Grothendieck categories.
-/
import Canon.Lemmas.Bicategory.NilHecke

/-!
# Sums of two retracts and classes in split Grothendieck categories

Let `f`, `g` and `u` be 1-morphisms of a graded bicategory, and let 2-morphisms of degree zero
`σ : f ⟶ g`, `ψ : g ⟶ f`, `ε : f ⟶ u` and `η : u ⟶ f` satisfy `σ ≫ ψ + ε ≫ η = 𝟙 f`,
`ψ ≫ σ = 𝟙 g` and `η ≫ ε = 𝟙 u`. Then `σ ≫ ψ` and `ε ≫ η` are orthogonal idempotents of `f` with
images `g` and `u`, so that `[f] = [g] + [u]` in the split Grothendieck category of the shifted
1-morphisms, and `f` is isomorphic to the direct sum of `g` and `u` in the category of shifted
1-morphisms completed by formal finite direct sums and images of idempotents.
-/

namespace CategoryTheory.Bicategory.SplitGrothendieck

/-- If 2-morphisms of degree zero `σ : f ⟶ g`, `ψ : g ⟶ f`, `ε : f ⟶ u` and `η : u ⟶ f` satisfy
`σ ≫ ψ + ε ≫ η = 𝟙 f`, `ψ ≫ σ = 𝟙 g` and `η ≫ ε = 𝟙 u`, then `f` is the sum of `g` and `u`:
`[f] = [g] + [u]` in the split Grothendieck category of the shifted 1-morphisms. -/
theorem classOf_eq_add_of_retracts {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} (f g u : a ⟶ b) (σ : f ⟶ g) (ψ : g ⟶ f) (ε : f ⟶ u) (η : u ⟶ f)
    (hσ : σ ∈ Grading.deg f g 0) (hψ : ψ ∈ Grading.deg g f 0) (hε : ε ∈ Grading.deg f u 0)
    (hη : η ∈ Grading.deg u f 0) (h1 : σ ≫ ψ + ε ≫ η = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : η ≫ ε = 𝟙 u) :
    classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk f 0) =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g 0) +
        classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk u 0) := by
  have he1 : (σ ≫ ψ) ≫ σ ≫ ψ = σ ≫ ψ := by
    rw [Category.assoc, ← Category.assoc ψ, h2, Category.id_comp]
  have hd1 : σ ≫ ψ ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (add_zero 0) (Grading.comp_mem hσ hψ)
  have he2 : (ε ≫ η) ≫ ε ≫ η = ε ≫ η := by
    rw [Category.assoc, ← Category.assoc η, h3, Category.id_comp]
  have hd2 : ε ≫ η ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (add_zero 0) (Grading.comp_mem hε hη)
  have e2 : ε ≫ η = 𝟙 f - σ ≫ ψ := by rw [← h1]; abel
  have h12 : (σ ≫ ψ) ≫ ε ≫ η = 0 := by
    rw [e2, Preadditive.comp_sub, Category.comp_id, he1, sub_self]
  have h21 : (ε ≫ η) ≫ σ ≫ ψ = 0 := by
    rw [e2, Preadditive.sub_comp, Category.id_comp, he1, sub_self]
  have s1 : classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
      (Shifted.Hom.mk f 0) =
      classOfShiftedIdem f 0 (σ ≫ ψ) he1 hd1 + classOfShiftedIdem f 0 (ε ≫ η) he2 hd2 := by
    rw [← classOfShiftedIdem_add f 0 (σ ≫ ψ) (ε ≫ η) he1 hd1 he2 hd2 h12 h21
      (by rw [h1, Category.id_comp]) (by rw [h1]; exact Grading.id_mem f)]
    exact classOfShiftedIdem_congr f rfl h1.symm (Category.id_comp _) (Grading.id_mem f) _ _
  have s2 : classOfShiftedIdem f 0 (σ ≫ ψ) he1 hd1 =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g 0) :=
    classOfIdem_eq_of_factor _ _
      (⟨σ, Grading.mem_of_eq (sub_self 0).symm hσ⟩ :
        (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶ Shifted.Hom.mk g 0)
      (⟨ψ, Grading.mem_of_eq (sub_self 0).symm hψ⟩ :
        (Shifted.Hom.mk g 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶ Shifted.Hom.mk f 0)
      rfl (Subtype.ext h2)
  have s3 : classOfShiftedIdem f 0 (ε ≫ η) he2 hd2 =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk u 0) :=
    classOfIdem_eq_of_factor _ _
      (⟨ε, Grading.mem_of_eq (sub_self 0).symm hε⟩ :
        (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶ Shifted.Hom.mk u 0)
      (⟨η, Grading.mem_of_eq (sub_self 0).symm hη⟩ :
        (Shifted.Hom.mk u 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶ Shifted.Hom.mk f 0)
      rfl (Subtype.ext h3)
  rw [s1, s2, s3]

open Idempotents Limits in
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- If 2-morphisms of degree zero `σ : f ⟶ g`, `ψ : g ⟶ f`, `ε : f ⟶ u` and `η : u ⟶ f` satisfy
`σ ≫ ψ + ε ≫ η = 𝟙 f`, `ψ ≫ σ = 𝟙 g` and `η ≫ ε = 𝟙 u`, then, in the category of shifted
1-morphisms completed by formal finite direct sums and images of idempotents, `f` is isomorphic
to the direct sum of `g` and `u`. -/
theorem nonempty_iso_biprod_of_retracts {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B} (f g u : a ⟶ b) (σ : f ⟶ g)
    (ψ : g ⟶ f) (ε : f ⟶ u) (η : u ⟶ f) (hσ : σ ∈ Grading.deg f g 0)
    (hψ : ψ ∈ Grading.deg g f 0) (hε : ε ∈ Grading.deg f u 0) (hη : η ∈ Grading.deg u f 0)
    (h1 : σ ≫ ψ + ε ≫ η = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g) (h3 : η ≫ ε = 𝟙 u) :
    Nonempty (karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f 0) (𝟙 _) (Category.id_comp _) ≅
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g 0)
          (𝟙 _) (Category.id_comp _) ⊞
        karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk u 0)
          (𝟙 _) (Category.id_comp _)) := by
  have he1 : (σ ≫ ψ) ≫ σ ≫ ψ = σ ≫ ψ := by
    rw [Category.assoc, ← Category.assoc ψ, h2, Category.id_comp]
  have hd1 : σ ≫ ψ ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (add_zero 0) (Grading.comp_mem hσ hψ)
  have he2 : (ε ≫ η) ≫ ε ≫ η = ε ≫ η := by
    rw [Category.assoc, ← Category.assoc η, h3, Category.id_comp]
  have hd2 : ε ≫ η ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (add_zero 0) (Grading.comp_mem hε hη)
  have e2 : ε ≫ η = 𝟙 f - σ ≫ ψ := by rw [← h1]; abel
  have h12 : (σ ≫ ψ) ≫ ε ≫ η = 0 := by
    rw [e2, Preadditive.comp_sub, Category.comp_id, he1, sub_self]
  have h21 : (ε ≫ η) ≫ σ ≫ ψ = 0 := by
    rw [e2, Preadditive.sub_comp, Category.id_comp, he1, sub_self]
  let F : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk f 0
  let G : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk g 0
  let U : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk u 0
  let E₁ : F ⟶ F := ⟨σ ≫ ψ, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hd1⟩
  let E₂ : F ⟶ F := ⟨ε ≫ η, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hd2⟩
  have i₁ : karOfIdem F (𝟙 F) (Category.id_comp _) ≅
      karOfIdem F E₁ (Subtype.ext he1) ⊞ karOfIdem F E₂ (Subtype.ext he2) :=
    karOfIdemAddIso F (Category.id_comp _) (Subtype.ext he1) (Subtype.ext he2)
      (Subtype.ext h12) (Subtype.ext h21) (Subtype.ext h1)
  have i₂ : karOfIdem F E₁ (Subtype.ext he1) ≅ karOfIdem G (𝟙 G) (Category.id_comp _) :=
    karOfIdemIso (Subtype.ext he1) (Category.id_comp _)
      (⟨σ, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hσ⟩ : F ⟶ G)
      (⟨ψ, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hψ⟩ : G ⟶ F) rfl (Subtype.ext h2)
  have i₃ : karOfIdem F E₂ (Subtype.ext he2) ≅ karOfIdem U (𝟙 U) (Category.id_comp _) :=
    karOfIdemIso (Subtype.ext he2) (Category.id_comp _)
      (⟨ε, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hε⟩ : F ⟶ U)
      (⟨η, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hη⟩ : U ⟶ F) rfl (Subtype.ext h3)
  exact ⟨i₁ ≪≫ biprod.mapIso i₂ i₃⟩

end CategoryTheory.Bicategory.SplitGrothendieck
