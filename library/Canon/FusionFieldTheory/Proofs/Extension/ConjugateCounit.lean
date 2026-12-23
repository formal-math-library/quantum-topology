/-
Moved counits over conjugated counits.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.ReflectConjugate
import Canon.FusionFieldTheory.Proofs.Boundary.UnitCounitValue
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Moved counits over conjugates

Let a pseudofunctor take `f` and `g` to conjugates of `c` and `d` by equivalences, and let a
counit of `g ⊣ f` be over the conjugate of that of `d ⊣ c`. Then any other counit of `g ⊣ f`,
moved by an invertible cell of `f ≫ g`, is over the conjugate of that of `d ⊣ c` moved by
invertible cells of `c` and of `c ≫ d`.

* `FusionFieldTheory.exists_iso_whisker_eq`: cells between whiskerings by equivalences.
* `FusionFieldTheory.exists_movedCounit_conjugate`: **moved counits over conjugates.**
* `FusionFieldTheory.comp_eq_of_conjugate`: symmetries of cells over conjugates.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {x y p q : C}

/-- An invertible cell between whiskerings by equivalences on both sides is whiskered from an
invertible cell. -/
theorem exists_iso_whisker_eq (e₀ : Bicategory.Equivalence x p) (e₁ : Bicategory.Equivalence y q)
    {c c' : p ⟶ q} (σ : (e₀.hom ≫ c) ≫ e₁.inv ≅ (e₀.hom ≫ c') ≫ e₁.inv) :
    ∃ σ' : c ≅ c', σ.hom = (e₀.hom ◁ σ'.hom) ▷ e₁.inv := by
  obtain ⟨τ, rfl⟩ := (whiskerRightIsoEquiv e₁.counit.symm e₁.unit.symm _ _).surjective σ
  obtain ⟨σ', rfl⟩ := (whiskerLeftIsoEquiv e₀.unit e₀.counit _ _).surjective τ
  exact ⟨σ', rfl⟩

/-- Conjugates of cells are exchanged through the conjugate of a composite. -/
theorem conjugateCompIso_hom_naturality (e₀ : Bicategory.Equivalence x p)
    (e₁ : Bicategory.Equivalence y q) {c c' : p ⟶ q} {d : q ⟶ p} (σ : c ⟶ c') :
    (e₀.hom ◁ σ) ▷ e₁.inv ▷ (e₁.hom ≫ d ≫ e₀.inv) ≫ (conjugateCompIso e₀ e₁ c' d).hom =
      (conjugateCompIso e₀ e₁ c d).hom ≫ e₀.hom ◁ ((σ ▷ d) ▷ e₀.inv) := by
  simp only [conjugateCompIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ e₀.hom ◁ ((σ ▷ (e₁.inv ≫ e₁.hom) ≫ c' ◁ e₁.counit.hom) ▷ (d ≫ e₀.inv)) ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  (e₀ : Bicategory.Equivalence (F.obj a) p) (e₁ : Bicategory.Equivalence (F.obj b) q)
  {c : p ⟶ q} {d : q ⟶ p} (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
  (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv)

/-- Cells of the first factor are exchanged through the conjugate of a composite. -/
theorem conjugateMapCompIso_hom_naturality {τ : f ⟶ f} {σ : c ⟶ c}
    (h : F.map₂ τ ≫ i.hom = i.hom ≫ (e₀.hom ◁ σ) ▷ e₁.inv) :
    F.map₂ (τ ▷ g) ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
      (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ ((σ ▷ d) ▷ e₀.inv) := by
  simp only [conjugateMapCompIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    conjugateCompIso_hom_naturality e₀ e₁ σ]

/-- **Moved counits over conjugates.** -/
theorem exists_movedCounit_conjugate {adj : d ⊣ c} {adj₁ : g ⊣ f}
    (h₁ : F.map₂ adj₁.counit = (conjugateMapCompIso F e₀ e₁ i j).hom ≫
      e₀.hom ◁ (adj.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ (F.mapId a).inv)
    (adj₂ : g ⊣ f) (θ : f ≫ g ⟶ f ≫ g) [IsIso θ] :
    ∃ (θ' : c ≫ d ≅ c ≫ d) (σ : c ≅ c),
      F.map₂ θ ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
        (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ (θ'.hom ▷ e₀.inv) ∧
      F.map₂ (θ ≫ adj₂.counit) = (conjugateMapCompIso F e₀ e₁ i j).hom ≫
        e₀.hom ◁ ((θ'.hom ≫ σ.hom ▷ d ≫ adj.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫
          e₀.unit.inv ≫ (F.mapId a).inv := by
  let K := conjugateMapCompIso F e₀ e₁ i j
  obtain ⟨τ, hτ⟩ := Boundary.exists_iso_counit_moved adj₂ adj₁
  obtain ⟨σ, hσ⟩ := exists_iso_whisker_eq e₀ e₁ (i.symm ≪≫ F.map₂Iso τ ≪≫ i)
  obtain ⟨θ₁, hθ₁⟩ := (whiskerLeftIsoEquiv e₀.unit e₀.counit _ _).surjective
    (K.symm ≪≫ F.map₂Iso (asIso θ) ≪≫ K)
  obtain ⟨θ', rfl⟩ := (whiskerRightIsoEquiv e₀.counit.symm e₀.unit.symm _ _).surjective θ₁
  replace hσ : F.map₂ τ.hom ≫ i.hom = i.hom ≫ (e₀.hom ◁ σ.hom) ▷ e₁.inv := by
    rw [← hσ]
    simp
  replace hθ₁ : F.map₂ θ ≫ K.hom = K.hom ≫ e₀.hom ◁ (θ'.hom ▷ e₀.inv) := by
    rw [show e₀.hom ◁ (θ'.hom ▷ e₀.inv) = (K.symm ≪≫ F.map₂Iso (asIso θ) ≪≫ K).hom from
      congrArg Iso.hom hθ₁]
    simp
  refine ⟨θ', σ, hθ₁, ?_⟩
  rw [PrelaxFunctor.map₂_comp, hτ, PrelaxFunctor.map₂_comp, h₁,
    reassoc_of% (conjugateMapCompIso_hom_naturality F e₀ e₁ i j hσ), reassoc_of% hθ₁]
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- A symmetry of a cell over a conjugate is over a symmetry of the conjugated cell. -/
theorem comp_eq_of_conjugate {θ : f ≫ g ⟶ f ≫ g} {θ' : c ≫ d ⟶ c ≫ d}
    (hθ : F.map₂ θ ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
      (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ (θ' ▷ e₀.inv))
    {g' : a ⟶ a} {ψ : f ≫ g ⟶ g'} {h : p ⟶ p} {κ : c ≫ d ⟶ h}
    (t : F.map g' ≅ e₀.hom ≫ h ≫ e₀.inv)
    (hψ : F.map₂ ψ ≫ t.hom = (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ (κ ▷ e₀.inv))
    (hfix : θ ≫ ψ = ψ) : θ' ≫ κ = κ := by
  apply (postcompEquivalenceOfIso e₀.counit.symm e₀.unit.symm p).functor.map_injective
  apply (precompEquivalenceOfIso e₀.unit e₀.counit (F.obj a)).functor.map_injective
  change e₀.hom ◁ ((θ' ≫ κ) ▷ e₀.inv) = e₀.hom ◁ (κ ▷ e₀.inv)
  rw [← cancel_epi (conjugateMapCompIso F e₀ e₁ i j).hom, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, ← reassoc_of% hθ, ← hψ, ← PrelaxFunctor.map₂_comp_assoc, hfix]

end FusionFieldTheory
