/-
Actions on a 1-morphism from the translations of the regular boundary it is carried to.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleDegrees
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Actions by translations

A 1-morphism which a locally fully faithful pseudofunctor and invertible 1-morphisms carry to the
regular boundary of `Vec_G^ω` has an action of `G` by invertible cells which become the
translations by the lines of the inverse elements, since translations compose in the opposite
order.

## Main results

* `FusionFieldTheory.Boundary.exists_action_transport`: actions pulled back.
* `FusionFieldTheory.Boundary.exists_regularAction`: **the action by translations.**
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
  CobordismLow.DimensionTwo.DualPart
open TensorCat.FinTensorCat (vect)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- **Actions pulled back.** Along a locally fully faithful pseudofunctor and invertible
1-morphisms an action by invertible cells comes from one with the same kernel. -/
theorem exists_action_transport {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (Φ : Pseudofunctor B B')
    {x y : B} [(Φ.mapFunctor x y).Full] [(Φ.mapFunctor x y).Faithful] {f : x ⟶ y} {p q : B'}
    {U : p ⟶ Φ.obj x} {V : Φ.obj y ⟶ q} (hU : IsInvertible U) (hV : IsInvertible V)
    {u : p ⟶ q} (K : U ≫ Φ.map f ≫ V ≅ u) {G : Type*} [Mul G] (σ : G → (u ⟶ u))
    [∀ g, IsIso (σ g)] (hσ : ∀ g h, σ g ≫ σ h = σ (g * h)) :
    ∃ ρ : G → (f ⟶ f), (∀ g, IsIso (ρ g)) ∧ (∀ g h, ρ g ≫ ρ h = ρ (g * h)) ∧
      (∀ g, U ◁ Φ.map₂ (ρ g) ▷ V ≫ K.hom = K.hom ≫ σ g) ∧
      (Function.Injective σ → Function.Injective ρ) := by
  obtain ⟨U', ⟨ηU⟩, ⟨εU⟩⟩ := hU
  obtain ⟨V', ⟨ηV⟩, ⟨εV⟩⟩ := hV
  let E := Φ.mapFunctor x y ⋙ (Bicategory.postcompEquivalenceOfIso ηV εV (Φ.obj x)).functor ⋙
    (Bicategory.precompEquivalenceOfIso ηU εU q).functor
  have : E.Full := inferInstanceAs (_ ⋙ _ ⋙ _).Full
  have : E.Faithful := inferInstanceAs (_ ⋙ _ ⋙ _).Faithful
  let hE := Functor.FullyFaithful.ofFullyFaithful E
  let ρ : G → (f ⟶ f) := fun g ↦ hE.preimage (K.hom ≫ σ g ≫ K.inv)
  have hconj : ∀ g, U ◁ Φ.map₂ (ρ g) ▷ V = K.hom ≫ σ g ≫ K.inv := fun g ↦ hE.map_preimage _
  have hinj : ∀ {a b : f ⟶ f}, U ◁ Φ.map₂ a ▷ V = U ◁ Φ.map₂ b ▷ V → a = b :=
    fun h ↦ hE.map_injective h
  refine ⟨ρ, fun g ↦ ?_, fun g h ↦ hinj ?_, fun g ↦ ?_, fun hi g h e ↦ hi ?_⟩
  · have hg : IsIso (K.hom ≫ σ g ≫ K.inv) := inferInstance
    have : IsIso (E.map (ρ g)) := (congrArg IsIso (hconj g)).mpr hg
    exact hE.isIso_of_isIso_map _
  · rw [Φ.map₂_comp, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, hconj, hconj,
      hconj, ← hσ]
    simp
  · rw [hconj, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have := (hconj g).symm.trans ((congrArg (fun r ↦ U ◁ Φ.map₂ r ▷ V) e).trans (hconj h))
    rwa [Iso.cancel_iso_hom_left, cancel_mono] at this

/-- **The action by translations.** A 1-morphism carried to the regular boundary of `Vec_G^ω`
has a faithful action of `G` by invertible cells which become the translations by the lines of
the inverse elements. -/
theorem exists_regularAction {k : Type} [Field k] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    (R : Dualizable.TCReading k B') (Φ : Pseudofunctor B B') {x y : B}
    [(Φ.mapFunctor x y).Full] [(Φ.mapFunctor x y).Faithful] {f : x ⟶ y} {G : Type} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) {U : R.pt (vect k) ⟶ Φ.obj x}
    {V : Φ.obj y ⟶ R.pt (VecG.finTensorCat k ω)} (hU : IsInvertible U) (hV : IsInvertible V)
    (iu : U ≫ Φ.map f ≫ V ≅ R.one (vectRegular (VecG.finTensorCat k ω))) :
    ∃ ρ : G → (f ⟶ f), (∀ g, IsIso (ρ g)) ∧ (∀ g h, ρ g ≫ ρ h = ρ (g * h)) ∧
      Function.Injective ρ ∧
      ∀ g (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω)),
        Nonempty (h.toFunctor.obj (𝟙_ (VecG.finTensorCat k ω).carrier) ≅
            (VecG.single k ω g⁻¹ : VecG k ω)) →
          U ◁ Φ.map₂ (ρ g) ▷ V = iu.hom ≫ R.two h ≫ iu.inv := by
  obtain ⟨Ψ, hiff, -, hone, hΨ, hkey⟩ :=
    exists_translationClasses_of_iso R (VecG.finTensorCat k ω) iu
  let σ : G → _ := fun g ↦ Ψ (VecG.single k ω g⁻¹)
  have hσ : ∀ g h, σ g ≫ σ h = σ (g * h) := fun g h ↦ by
    simp only [σ, mul_inv_rev]
    exact (hΨ _ _).trans ((hiff _ _).2 (VecG.nonempty_single_tensor_single_iso h⁻¹ g⁻¹))
  have hσ₁ : σ 1 = 𝟙 _ := by
    simp only [σ, inv_one, ← hone]
    exact (hiff _ _).2 (VecG.nonempty_unit_iso_single.map Iso.symm)
  have : ∀ g, IsIso (σ g) := fun g ↦
    ⟨σ g⁻¹, by rw [hσ, mul_inv_cancel, hσ₁], by rw [hσ, inv_mul_cancel, hσ₁]⟩
  obtain ⟨ρ, hρ, hmul, hconj, hinj⟩ := exists_action_transport Φ hU hV (Iso.refl _) σ hσ
  refine ⟨ρ, hρ, hmul, hinj fun g h e ↦ ?_, fun g h hh ↦ ?_⟩
  · obtain ⟨i⟩ := (hiff _ _).1 e
    exact inv_injective (eq_of_iso_single i)
  · have := hconj g
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp] at this
    exact this.trans (hkey h _ hh)

end FusionFieldTheory.Boundary
