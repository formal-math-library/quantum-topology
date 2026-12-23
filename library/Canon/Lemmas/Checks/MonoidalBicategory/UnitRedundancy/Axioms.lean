/-
The unit equations of a monoidal bicategory in terms of triangles over an object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalUnit
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Natural

/-!
# The unit equations as triangles over an object

Each of the four unit equations of a monoidal bicategory says that a component of the pentagonator
with one argument `I` respects the triangles that cancel `I`: `unitPrism₂_respects`,
`unitPrism₃_respects`, `unitPrism₁_of_respects` and `unitPrism₄_of_respects`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Checks.MonoidalBicategory

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e s t : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
  {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d} {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {k : s ⟶ t}

/-- The second unit equation over plain cells. -/
theorem core_prism₂ {p₁ : a ⟶ s} {p₂ : b ⟶ s} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ p₅' : e ⟶ t}
    {φ₁ : x₁ ≫ p₂ ≅ p₁} {n₂ : p₂ ≫ k ≅ x₂ ≫ p₃} {φ₃ : x₃ ≫ p₄ ≅ p₃} {n₁ : p₁ ≫ k ≅ y₁ ≫ p₅'}
    {i : p₅' ≅ p₅} {ψ₂ : y₂ ≫ p₄ ≅ p₅}
    (h : (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom =
      𝟙 _ ⊗≫ x₁ ◁ n₂.inv ⊗≫ φ₁.hom ▷ k ⊗≫ n₁.hom ⊗≫ y₁ ◁ i.hom ⊗≫ 𝟙 _) :
    Respects (triComp (triPost φ₁ k) (triComp n₂.symm φ₃))
      (triComp (n₁ ≪≫ whiskerLeftIso y₁ i).symm ψ₂) π.hom := by
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [← cancel_mono (n₁ ≪≫ whiskerLeftIso y₁ i).hom]
  calc
    _ = π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom := by
      simp only [Category.assoc, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (x₁ ≫ x₂) ◁ (φ₃.hom ≫ φ₃.inv) ⊗≫ π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (x₁ ≫ x₂) ◁ φ₃.hom ⊗≫
        ((x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom) := by
      bicategory
    _ = _ := by
      rw [h, Iso.trans_hom, whiskerLeftIso_hom]; bicategory

/-- The third unit equation over plain cells. -/
theorem core_prism₃ {p₁ : a ⟶ s} {p₂ : b ⟶ s} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ p₅' : e ⟶ s}
    {φ₁ : x₁ ≫ p₂ ≅ p₁} {n₂ : p₂ ≫ k ≅ x₂ ≫ p₃} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁}
    {i : p₅ ≅ p₅'} {n : p₅' ≫ k ≅ y₂ ≫ p₄}
    (h : (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ π.hom ▷ p₄ =
      𝟙 _ ⊗≫ x₁ ◁ n₂.inv ⊗≫ φ₁.hom ▷ k ⊗≫ ψ₁.inv ▷ k ⊗≫ y₁ ◁ (i.hom ▷ k ≫ n.hom) ⊗≫ 𝟙 _) :
    Respects (triComp (triPost φ₁ k) (triComp n₂.symm φ₃))
      (triComp (triPost ψ₁ k) (whiskerRightIso i k ≪≫ n).symm) π.hom := by
  unfold Respects
  rw [← Iso.eq_comp_inv]
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (x₁ ≫ x₂) ◁ (φ₃.hom ≫ φ₃.inv) ⊗≫ π.hom ▷ p₄ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (x₁ ≫ x₂) ◁ φ₃.hom ⊗≫ ((x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ π.hom ▷ p₄) := by
      bicategory
    _ = _ := by
      rw [h]; bicategory

/-- The law of an invertible 2-cell, for the inverses. -/
theorem Respects.inv_eq {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p}
    {σ : f ≅ g} (h : Respects φ ψ σ.hom) : φ.inv = ψ.inv ≫ σ.inv ▷ q :=
  congrArg Iso.inv (Iso.ext h.symm : φ = whiskerRightIso σ q ≪≫ ψ)

/-- The first unit equation over plain cells. -/
theorem core_prism₁ {p₁ : a ⟶ s} {p₂ : b ⟶ s} {p₃ : c ⟶ s} {p₄ : d ⟶ t} {p₅ p₅' : e ⟶ t}
    {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃ ≫ k} {n₁ : p₁ ≫ k ≅ y₁ ≫ p₅'}
    {i : p₅' ≅ p₅} {ψ₂ : y₂ ≫ p₄ ≅ p₅}
    (h : Respects (triComp (triPost φ₁ k) (triComp (triPost φ₂ k) φ₃))
      (triComp (n₁ ≪≫ whiskerLeftIso y₁ i).symm ψ₂) π.hom) :
    φ₁.inv ▷ k ⊗≫ x₁ ◁ φ₂.inv ▷ k ⊗≫ (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄) =
      n₁.hom ⊗≫ y₁ ◁ (i.hom ≫ ψ₂.inv) ⊗≫ π.inv ▷ p₄ ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄) := by
  calc
    _ = (triComp (triPost φ₁ k) (triComp (triPost φ₂ k) φ₃)).inv ⊗≫ 𝟙 _ := by
      simp only [triComp, triPost, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [h.inv_eq]
      simp only [triComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerLeftIso_hom]
      bicategory

/-- The fourth unit equation over plain cells. -/
theorem core_prism₄ {p₁ : a ⟶ s} {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ p₅' : e ⟶ s}
    {φ₁ : x₁ ≫ p₂ ≅ p₁ ≫ k} {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁}
    {i : p₅ ≅ p₅'} {n : p₅' ≫ k ≅ y₂ ≫ p₄}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃))
      (triComp (triPost ψ₁ k) (whiskerRightIso i k ≪≫ n).symm) π.hom) :
    φ₁.inv ⊗≫ x₁ ◁ φ₂.inv ⊗≫ (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄) =
      ψ₁.inv ▷ k ⊗≫ y₁ ◁ (i.hom ▷ k ≫ n.hom) ⊗≫ π.inv ▷ p₄ ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄) := by
  calc
    _ = (triComp φ₁ (triComp φ₂ φ₃)).inv ⊗≫ 𝟙 _ := by
      simp only [triComp, Iso.trans_inv, whiskerLeftIso_inv]
      bicategory
    _ = _ := by
      rw [h.inv_eq]
      simp only [triComp, triPost, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv, whiskerRightIso_hom]
      bicategory

end Plain

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {ν : TwoUnitors U} {π : Pentagonator S}

/-- The unit equation for `A, I, C, D`. -/
theorem unitPrism₂_respects (h : ν.UnitPrism₂ π) (A C D : M) :
    Respects
      (triComp (triPost (tensorTri S (ν.middleApp A C) (λ_ (𝟙 D))) (S.assocApp A C D))
        (triComp (S.assocNat (𝟙 A) (U.lApp C) (𝟙 D)).symm
          (tensorTri S (λ_ (𝟙 A)) (ν.leftApp C D))))
      (triComp (firstNat S (U.rApp A) C D).symm (ν.middleApp A (S.tensorObj C D)))
      (π.app A U.unit C D).hom :=
  core_prism₂ (h A C D)

/-- The unit equation for `A, B, I, D`. -/
theorem unitPrism₃_respects (h : ν.UnitPrism₃ π) (A B D : M) :
    Respects
      (triComp (triPost (tensorTri S (ν.rightApp A B) (λ_ (𝟙 D))) (S.assocApp A B D))
        (triComp (S.assocNat (𝟙 A) (U.rApp B) (𝟙 D)).symm
          (tensorTri S (λ_ (𝟙 A)) (ν.middleApp B D))))
      (triComp (triPost (ν.middleApp (S.tensorObj A B) D) (S.assocApp A B D))
        (lastNat S A B (U.lApp D)).symm)
      (π.app A B U.unit D).hom :=
  core_prism₃ (h A B D)

/-- The unit equation for `I, B, C, D`. -/
theorem unitPrism₁_of_respects (h : ∀ B C D : M,
    Respects
      (triComp (triPost (tensorTri S (ν.leftApp B C) (λ_ (𝟙 D))) (S.assocApp B C D))
        (triComp (triPost (ν.leftApp (S.tensorObj B C) D) (S.assocApp B C D))
          (U.lNat (S.assocApp B C D))))
      (triComp (firstNat S (U.lApp B) C D).symm (ν.leftApp B (S.tensorObj C D)))
      (π.app U.unit B C D).hom) : ν.UnitPrism₁ π :=
  fun B C D => core_prism₁ (h B C D)

/-- The unit equation for `A, B, C, I`. -/
theorem unitPrism₄_of_respects (h : ∀ A B C : M,
    Respects
      (triComp (U.rNat (S.assocApp A B C))
        (triComp (ν.rightApp A (S.tensorObj B C)) (tensorTri S (λ_ (𝟙 A)) (ν.rightApp B C))))
      (triComp (triPost (ν.rightApp (S.tensorObj A B) C) (S.assocApp A B C))
        (lastNat S A B (U.rApp C)).symm)
      (π.app A B C U.unit).hom) : ν.UnitPrism₄ π :=
  fun A B C => core_prism₄ (h A B C)

end Checks.MonoidalBicategory
