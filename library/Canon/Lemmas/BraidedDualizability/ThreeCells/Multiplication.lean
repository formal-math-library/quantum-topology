/-
The braiding of a monoidal category with a unital monoidal multiplication.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A unital monoidal multiplication gives a braiding

Let `D` be a monoidal category and `Ψ : D × D ⥤ D` a monoidal functor that is unital on both
sides up to monoidal natural isomorphisms. Then, by the argument of Eckmann and Hilton, `D` is
braided (Joyal and Street, *Braided tensor categories*, Proposition 5.3). The braiding is the
image under `Ψ` of the evident commutation of `(A, 𝟙)` with `(𝟙, B)` in `D × D`.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory MonoidalCategory Category

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v' u'

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {P : Type u'} [Category.{v'} P]
  [MonoidalCategory P] (F : P ⥤ D) [F.Monoidal]

/-- The image under a monoidal functor of a commutation of two objects. -/
def mappedCommutation {p q : P} (s : p ⊗ q ≅ q ⊗ p) : F.obj p ⊗ F.obj q ≅ F.obj q ⊗ F.obj p :=
  Functor.Monoidal.μIso F p q ≪≫ F.mapIso s ≪≫ (Functor.Monoidal.μIso F q p).symm

/-- The images of commutations are natural. -/
theorem mappedCommutation_naturality {p p' q q' : P} {s : p ⊗ q ≅ q ⊗ p}
    {s' : p' ⊗ q' ≅ q' ⊗ p'} (f : p ⟶ p') (g : q ⟶ q')
    (h : (f ⊗ₘ g) ≫ s'.hom = s.hom ≫ (g ⊗ₘ f)) :
    (F.map f ⊗ₘ F.map g) ≫ (mappedCommutation F s').hom =
      (mappedCommutation F s).hom ≫ (F.map g ⊗ₘ F.map f) := by
  simp only [mappedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, assoc]
  rw [μ_natural_assoc, ← F.map_comp_assoc, h, F.map_comp_assoc, δ_natural]

/-- The images of commutations satisfy the hexagon in the second variable. -/
theorem mappedCommutation_tensor_right {p q r t : P} (e : q ⊗ r ⟶ t) {s₁ : p ⊗ q ≅ q ⊗ p}
    {s₂ : p ⊗ r ≅ r ⊗ p} {s : p ⊗ t ≅ t ⊗ p}
    (h : p ◁ e ≫ s.hom =
      (α_ p q r).inv ≫ s₁.hom ▷ r ≫ (α_ q p r).hom ≫ q ◁ s₂.hom ≫ (α_ q r p).inv ≫ e ▷ p) :
    F.obj p ◁ (μ F q r ≫ F.map e) ≫ (mappedCommutation F s).hom =
      (α_ _ _ _).inv ≫ (mappedCommutation F s₁).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (mappedCommutation F s₂).hom ≫ (α_ _ _ _).inv ≫ (μ F q r ≫ F.map e) ▷ _ := by
  have h' := congrArg (fun m => F.obj p ◁ μ F q r ≫ μ F p (q ⊗ r) ≫ F.map m ≫ δ F t p) h
  simp only [F.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv] at h'
  simp only [mappedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, assoc] at h' ⊢
  simpa only [Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    comp_id] using h'

/-- The images of commutations satisfy the hexagon in the first variable. -/
theorem mappedCommutation_tensor_left {p q r t : P} (e : p ⊗ q ⟶ t) {s₁ : p ⊗ r ≅ r ⊗ p}
    {s₂ : q ⊗ r ≅ r ⊗ q} {s : t ⊗ r ≅ r ⊗ t}
    (h : e ▷ r ≫ s.hom =
      (α_ p q r).hom ≫ p ◁ s₂.hom ≫ (α_ p r q).inv ≫ s₁.hom ▷ q ≫ (α_ r p q).hom ≫ r ◁ e) :
    (μ F p q ≫ F.map e) ▷ F.obj r ≫ (mappedCommutation F s).hom =
      (α_ _ _ _).hom ≫ _ ◁ (mappedCommutation F s₂).hom ≫ (α_ _ _ _).inv ≫
        (mappedCommutation F s₁).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (μ F p q ≫ F.map e) := by
  have h' := congrArg (fun m => μ F p q ▷ F.obj r ≫ μ F (p ⊗ q) r ≫ F.map m ≫ δ F r t) h
  simp only [F.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv] at h'
  simp only [mappedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, assoc] at h' ⊢
  simpa only [Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    comp_id] using h'

/-- The commutation of `(A, 𝟙)` with `(𝟙, B)` in `D × D`. -/
def sectionCommutation (A B : D) :
    ((A, 𝟙_ D) : D × D) ⊗ ((𝟙_ D, B) : D × D) ≅ ((𝟙_ D, B) : D × D) ⊗ ((A, 𝟙_ D) : D × D) :=
  Iso.prod (ρ_ A ≪≫ (λ_ A).symm) (λ_ B ≪≫ (ρ_ B).symm)

/-- A monoidal functor `D × D ⥤ D` with monoidal natural unit isomorphisms on both sides makes
`D` braided. -/
theorem nonempty_braidedCategory_of_multiplication (Ψ : D × D ⥤ D) [Ψ.Monoidal]
    (l : ∀ A, Ψ.obj (A, 𝟙_ D) ≅ A) (r : ∀ B, Ψ.obj (𝟙_ D, B) ≅ B)
    (hl : ∀ {A A' : D} (f : A ⟶ A'),
      Ψ.map (Prod.mkHom f (𝟙 (𝟙_ D))) ≫ (l A').hom = (l A).hom ≫ f)
    (hr : ∀ {B B' : D} (g : B ⟶ B'),
      Ψ.map (Prod.mkHom (𝟙 (𝟙_ D)) g) ≫ (r B').hom = (r B).hom ≫ g)
    (hlm : ∀ A A', μ Ψ (A, 𝟙_ D) (A', 𝟙_ D) ≫
      Ψ.map (Prod.mkHom (𝟙 (A ⊗ A')) (λ_ (𝟙_ D)).hom) ≫ (l (A ⊗ A')).hom =
        (l A).hom ⊗ₘ (l A').hom)
    (hrm : ∀ B B', μ Ψ (𝟙_ D, B) (𝟙_ D, B') ≫
      Ψ.map (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (B ⊗ B'))) ≫ (r (B ⊗ B')).hom =
        (r B).hom ⊗ₘ (r B').hom) :
    Nonempty (BraidedCategory D) := by
  let γ : ∀ A B, Ψ.obj (A, 𝟙_ D) ⊗ Ψ.obj (𝟙_ D, B) ≅ Ψ.obj (𝟙_ D, B) ⊗ Ψ.obj (A, 𝟙_ D) :=
    fun A B => mappedCommutation Ψ (sectionCommutation A B)
  let β : ∀ A B : D, A ⊗ B ≅ B ⊗ A := fun A B =>
    (tensorIso (l A) (r B)).symm ≪≫ γ A B ≪≫ tensorIso (r B) (l A)
  have hγ : ∀ A B, ((l A).hom ⊗ₘ (r B).hom) ≫ (β A B).hom =
      (γ A B).hom ≫ ((r B).hom ⊗ₘ (l A).hom) := fun A B => by simp [β]
  have nat : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      (f ⊗ₘ g) ≫ (β A' B').hom = (β A B).hom ≫ (g ⊗ₘ f) := by
    intro A A' B B' f g
    have hn : (Ψ.map (Prod.mkHom f (𝟙 _)) ⊗ₘ Ψ.map (Prod.mkHom (𝟙 _) g)) ≫ (γ A' B').hom =
        (γ A B).hom ≫ (Ψ.map (Prod.mkHom (𝟙 _) g) ⊗ₘ Ψ.map (Prod.mkHom f (𝟙 _))) := by
      refine mappedCommutation_naturality Ψ _ _ ?_
      ext <;> simp [sectionCommutation]
    rw [← cancel_epi ((l A).hom ⊗ₘ (r B).hom), tensorHom_comp_tensorHom_assoc, ← hl f, ← hr g,
      ← tensorHom_comp_tensorHom_assoc, hγ, reassoc_of% hn, reassoc_of% (hγ A B),
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hl f, hr g]
  refine ⟨{
    braiding := β
    braiding_naturality_right := fun A _ _ g => by simpa using nat (𝟙 A) g
    braiding_naturality_left := fun f B => by simpa using nat f (𝟙 B)
    hexagon_forward := fun A B C => ?_
    hexagon_reverse := fun A B C => ?_ }⟩
  · let e : ((𝟙_ D, B) : D × D) ⊗ (𝟙_ D, C) ⟶ (𝟙_ D, B ⊗ C) :=
      Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (B ⊗ C))
    have he : (μ Ψ _ _ ≫ Ψ.map e) ≫ (r (B ⊗ C)).hom = (r B).hom ⊗ₘ (r C).hom := by
      rw [assoc]; exact hrm B C
    have hh := mappedCommutation_tensor_right Ψ e (p := (A, 𝟙_ D))
      (s₁ := sectionCommutation A B) (s₂ := sectionCommutation A C)
      (s := sectionCommutation A (B ⊗ C))
      (by ext <;> (simp [e, sectionCommutation]; try monoidal))
    have hd : (((l A).hom ⊗ₘ (r B).hom) ⊗ₘ (r C).hom) ≫ (α_ A B C).hom ≫
        (β A (B ⊗ C)).hom =
        (γ A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (γ A C).hom ≫ (α_ _ _ _).inv ≫
          ((μ Ψ _ _ ≫ Ψ.map e) ≫ (r (B ⊗ C)).hom) ▷ _ ≫ (B ⊗ C) ◁ (l A).hom := by
      calc _ = (α_ _ _ _).hom ≫ _ ◁ (μ Ψ _ _ ≫ Ψ.map e) ≫
            ((l A).hom ⊗ₘ (r (B ⊗ C)).hom) ≫ (β A (B ⊗ C)).hom := by
            rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
              id_comp, he]
        _ = _ := by
            rw [hγ, reassoc_of% hh, tensorHom_def]; simp [γ]
    rw [← cancel_epi (((l A).hom ⊗ₘ (r B).hom) ⊗ₘ (r C).hom), reassoc_of% hd, hrm,
      ← id_tensorHom B, ← tensorHom_id (β A B).hom, tensorHom_comp_tensorHom_assoc, hγ,
      comp_id, ← tensorHom_def_assoc, associator_naturality, Iso.inv_hom_id_assoc]
    conv_rhs =>
      rw [← id_comp (r C).hom, ← tensorHom_comp_tensorHom, assoc, associator_naturality_assoc,
        tensorHom_comp_tensorHom, hγ, comp_id, ← id_comp (r B).hom,
        ← tensorHom_comp_tensorHom]
    simp only [tensorHom_id, id_tensorHom]
  · let e : ((A, 𝟙_ D) : D × D) ⊗ (B, 𝟙_ D) ⟶ (A ⊗ B, 𝟙_ D) :=
      Prod.mkHom (𝟙 (A ⊗ B)) (λ_ (𝟙_ D)).hom
    have he : (μ Ψ _ _ ≫ Ψ.map e) ≫ (l (A ⊗ B)).hom = (l A).hom ⊗ₘ (l B).hom := by
      rw [assoc]; exact hlm A B
    have hh := mappedCommutation_tensor_left Ψ e (r := (𝟙_ D, C))
      (s₁ := sectionCommutation A C) (s₂ := sectionCommutation B C)
      (s := sectionCommutation (A ⊗ B) C)
      (by ext <;> (simp [e, sectionCommutation]; try monoidal))
    have hd : ((l A).hom ⊗ₘ ((l B).hom ⊗ₘ (r C).hom)) ≫ (α_ A B C).inv ≫
        (β (A ⊗ B) C).hom =
        _ ◁ (γ B C).hom ≫ (α_ _ _ _).inv ≫ (γ A C).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ((μ Ψ _ _ ≫ Ψ.map e) ≫ (l (A ⊗ B)).hom) ≫ (r C).hom ▷ (A ⊗ B) := by
      calc _ = (α_ _ _ _).inv ≫ (μ Ψ _ _ ≫ Ψ.map e) ▷ _ ≫
            ((l (A ⊗ B)).hom ⊗ₘ (r C).hom) ≫ (β (A ⊗ B) C).hom := by
            rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
              id_comp, he]
        _ = _ := by
            rw [hγ, reassoc_of% hh, tensorHom_def']; simp [γ]
    rw [← cancel_epi ((l A).hom ⊗ₘ ((l B).hom ⊗ₘ (r C).hom)), reassoc_of% hd, hlm,
      ← id_tensorHom A, ← tensorHom_id (β A C).hom, tensorHom_comp_tensorHom_assoc, hγ,
      comp_id, ← tensorHom_def'_assoc, associator_inv_naturality, Iso.hom_inv_id_assoc]
    conv_rhs =>
      rw [← id_comp (l A).hom, ← tensorHom_comp_tensorHom, assoc,
        associator_inv_naturality_assoc, tensorHom_comp_tensorHom, hγ, comp_id,
        ← id_comp (l B).hom, ← tensorHom_comp_tensorHom]
    simp only [tensorHom_id, id_tensorHom]

end BraidedDualizability.ThreeCells
