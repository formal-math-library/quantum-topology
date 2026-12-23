/-
The equations of labels of two halves over conjugate squares.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartReflect
import Canon.FusionFieldTheory.Proofs.Extension.ConjugateCounit

/-!
# The equations of labels

Let a pseudofunctor take two edges and a third one to conjugates, carrying two halves at the third
to the conjugates of `K` and `ε`. Where `K` and `ε`, read along `i`, are `v₁` and a cell with
transpose `v₂`, and the counit of the edges is over the conjugate counit, the third edge is a
conjugate with the halves carried to the conjugates of `v₁` and `v₂`.

## Main results

* `FusionFieldTheory.exists_label_equations`: **the equations of labels.**
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FusionFieldTheory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B} {p q : C} (e₀ : Bicategory.Equivalence (F.obj a) p)
  (e₁ : Bicategory.Equivalence (F.obj b) q) {c X X' : p ⟶ q} {d : q ⟶ p}
  {f R : a ⟶ b} {g : b ⟶ a}

/-- **The equations of labels.** Halves over conjugates of `K` and `ε` are, at the edge moved
along `i`, over conjugates of the composite with `i` and of the transpose of `ε`. -/
theorem exists_label_equations (j₁ : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j₂ : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) (adj' : d ⊣ c) (adj : g ⊣ f)
    (hadj : F.map₂ adj.counit = (conjugateMapCompIso F e₀ e₁ j₁ j₂).hom ≫
      e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ (F.mapId a).inv)
    {cf : f ⟶ R} {cg : R ≫ g ⟶ 𝟙 a} {u : R ⟶ f} (hu : u ▷ g ≫ adj.counit = cg)
    {K : c ⟶ X} {ε : X ≫ d ⟶ 𝟙 p} (m₀ : F.map R ≅ (e₀.hom ≫ X) ≫ e₁.inv)
    (hf : F.map₂ cf ≫ m₀.hom = j₁.hom ≫ (e₀.hom ◁ K) ▷ e₁.inv)
    (hg : F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ m₀ j₂).hom ≫ e₀.hom ◁ (ε ▷ e₀.inv))
    (i : X ≅ X') {v₁ : c ⟶ X'} {v₂ : X' ⟶ c} (hv₁ : v₁ = K ≫ i.hom)
    (hv₂ : v₂ ▷ d ≫ adj'.counit = i.inv ▷ d ≫ ε) :
    ∃ m : F.map R ≅ (e₀.hom ≫ X') ≫ e₁.inv,
      F.map₂ cf ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ v₁) ▷ e₁.inv ∧
      F.map₂ u ≫ j₁.hom = m.hom ≫ (e₀.hom ◁ v₂) ▷ e₁.inv := by
  let m := m₀ ≪≫ whiskerRightIso (whiskerLeftIso e₀.hom i) e₁.inv
  refine ⟨m, ?_, ?_⟩
  · simp [m, hv₁, reassoc_of% hf]
  let A := F.mapAdjunction adj
  have hsymm : ∀ γ : F.map R ⟶ F.map f,
      A.homEquiv₂.symm (γ ≫ (λ_ (F.map f)).inv) = γ ▷ F.map g ≫ A.counit := fun γ ↦ by
    simp [Adjunction.homEquiv₂_symm_apply]
  rw [← Iso.eq_comp_inv, Category.assoc, ← cancel_mono (λ_ (F.map f)).inv]
  refine A.homEquiv₂.symm.injective ((hsymm _).trans (Eq.trans ?_ (hsymm _).symm))
  -- both sides are the conjugate of `ε` at `m₀`
  have hm : m₀.hom = m.hom ≫ (e₀.hom ◁ i.inv) ▷ e₁.inv := by
    simp [m]
  have hleft : F.map₂ u ▷ F.map g ≫ A.counit =
      (F.mapComp R g).inv ≫ (conjugateMapCompIso F e₀ e₁ m₀ j₂).hom ≫
        e₀.hom ◁ (ε ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv := by
    have h : F.map₂ cg ≫ (F.mapId a).hom = ((conjugateMapCompIso F e₀ e₁ m₀ j₂).hom ≫
        e₀.hom ◁ (ε ▷ e₀.inv)) ≫ e₀.hom ◁ (λ_ e₀.inv).hom ≫ e₀.unit.inv := by
      rw [← hg]
      simp
    simp [A, ← hu] at h ⊢
    rw [← h]
    simp
  have hright : ∀ x : F.map f ⟶ (e₀.hom ≫ c) ≫ e₁.inv, x = j₁.hom → A.counit =
      x ▷ F.map g ≫ ((e₀.hom ≫ c) ≫ e₁.inv) ◁ j₂.hom ≫ (conjugateCompIso e₀ e₁ c d).hom ≫
        e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv := by
    rintro _ rfl
    simp [A, hadj, conjugateMapCompIso]
  rw [hleft, hright _ rfl]
  simp only [conjugateMapCompIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [hm]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
    inv_hom_whiskerRight_assoc, ← whisker_exchange_assoc]
  rw [reassoc_of% (conjugateCompIso_hom_naturality e₀ e₁ v₂),
    reassoc_of% (conjugateCompIso_hom_naturality e₀ e₁ i.inv),
    ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hv₂]

end FusionFieldTheory
