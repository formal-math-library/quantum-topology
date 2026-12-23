/-
Morphisms of elements given by two coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elements

/-!
# Morphisms of elements given by two coordinates

When two morphisms out of an object with invertible fibres have jointly faithful and full functors,
and morphisms into the object are determined by their composites with the two, morphisms of elements
into it are given by their two coordinates.

## Main definitions

* `DiskFunctor.Elements.IsPairing`: the condition on two morphisms out of an element.
* `IsPairing.pair`: the morphism with given coordinates.

## Main results

* `IsPairing.hom_ext`, `IsPairing.isIso_pair`, `Elements.existsUnique_comp_lift`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.Elements

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

/-- Composites of morphisms with invertible fibres have invertible fibres. -/
theorem isIso_fibre_comp' {X Y Z : F.Elements} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (Hom.fibre f)]
    [IsIso (Hom.fibre g)] : IsIso (Hom.fibre (f ≫ g)) := by
  rw [comp_fibre]
  exact IsIso.comp_isIso' ((F.mapComp (Hom.base f) (Hom.base g) _ rfl).app X.fibre).isIso_hom
    inferInstance

instance {X : {D : C // P D}} {u v : F.obj X} (φ : u ⟶ v) [IsIso φ] :
    IsIso (Hom.fibre (lift φ)) :=
  IsIso.comp_isIso' ((F.mapId X).app u).isIso_hom inferInstance

/-- A morphism carried along a path keeps an invertible fibre. -/
theorem isIso_move {Y Z : F.Elements} (m : Y ⟶ Z) [IsIso (Hom.fibre m)] {g : Y.base.1 ⟶ Z.base.1}
    (γ : Path (Hom.base m) g) : IsIso (Hom.fibre (move m γ)) :=
  IsIso.comp_isIso' (((F.map Y.base Z.base).mapIso (asIso (X := FundamentalGroupoid.mk g)
    (Y := ⟨Hom.base m⟩) (Path.Homotopic.Quotient.mk γ.symm))).app Y.fibre).isIso_hom inferInstance

/-- A morphism over the base of one with invertible fibre is that one followed by a unique map. -/
theorem existsUnique_comp_lift {W : F.Elements} {X : {D : C // P D}} {u v : F.obj X}
    (g : W ⟶ ⟨X, u⟩) [IsIso (Hom.fibre (Y := ⟨X, u⟩) g)] (g' : W ⟶ ⟨X, v⟩)
    (h : Hom.base (Y := ⟨X, v⟩) g' = Hom.base (Y := ⟨X, u⟩) g) :
    ∃! φ : u ⟶ v, g ≫ lift φ = g' := by
  obtain ⟨f, a⟩ := g'
  dsimp only at h
  subst h
  refine ⟨inv (Hom.fibre (Y := ⟨X, u⟩) g) ≫ a, ?_, fun φ hφ => ?_⟩
  · show g ≫ lift _ = _
    rw [comp_lift, IsIso.hom_inv_id_assoc]
  · simp only [comp_lift] at hφ
    rw [IsIso.eq_inv_comp]
    exact eq_of_heq (Hom.mk.inj hφ).2

theorem lift_injective_comp {W : F.Elements} {X : {D : C // P D}} {u v : F.obj X}
    (g : W ⟶ ⟨X, u⟩) [IsIso (Hom.fibre (Y := ⟨X, u⟩) g)] {φ ψ : u ⟶ v}
    (h : g ≫ lift φ = g ≫ lift ψ) : φ = ψ := by
  rw [comp_lift, comp_lift] at h
  exact (cancel_epi (Hom.fibre (Y := ⟨X, u⟩) g)).1 (eq_of_heq (Hom.mk.inj h).2)

/-- Two morphisms out of an element give coordinates on morphisms into it. -/
structure IsPairing {Z Z₁ Z₂ : F.Elements} (p₁ : Z ⟶ Z₁) (p₂ : Z ⟶ Z₂) : Prop where
  base_ext : ∀ {X : C} (f g : X ⟶ Z.base.1), f ≫ Hom.base p₁ = g ≫ Hom.base p₁ →
    f ≫ Hom.base p₂ = g ≫ Hom.base p₂ → f = g
  isIso₁ : IsIso (Hom.fibre p₁)
  isIso₂ : IsIso (Hom.fibre p₂)
  exists_map : ∀ {u v : F.obj Z.base}
    (a : (F.app (Hom.base p₁)).obj u ⟶ (F.app (Hom.base p₁)).obj v)
    (b : (F.app (Hom.base p₂)).obj u ⟶ (F.app (Hom.base p₂)).obj v),
    ∃ φ : u ⟶ v, (F.app (Hom.base p₁)).map φ = a ∧ (F.app (Hom.base p₂)).map φ = b
  map_ext : ∀ {u v : F.obj Z.base} (φ ψ : u ⟶ v),
    (F.app (Hom.base p₁)).map φ = (F.app (Hom.base p₁)).map ψ →
    (F.app (Hom.base p₂)).map φ = (F.app (Hom.base p₂)).map ψ → φ = ψ

namespace IsPairing

variable {Z Z₁ Z₂ : F.Elements} {p₁ : Z ⟶ Z₁} {p₂ : Z ⟶ Z₂} (hp : IsPairing p₁ p₂) {W : F.Elements}

include hp in
/-- Morphisms with equal coordinates are equal. -/
theorem hom_ext {g g' : W ⟶ Z} (h₁ : g ≫ p₁ = g' ≫ p₁) (h₂ : g ≫ p₂ = g' ≫ p₂) : g = g' := by
  have h := hp.base_ext (Hom.base g) (Hom.base g') (congrArg Hom.base h₁) (congrArg Hom.base h₂)
  have := hp.isIso₁
  have := hp.isIso₂
  obtain ⟨f, a⟩ := g
  obtain ⟨f', b⟩ := g'
  dsimp only at h
  subst h
  exact congrArg (Hom.mk f)
    (hp.map_ext _ _ (map_fibre_eq_of_comp_eq p₁ h₁) (map_fibre_eq_of_comp_eq p₂ h₂))

variable (f : W.base.1 ⟶ Z.base.1) (c₁ : W ⟶ Z₁) (c₂ : W ⟶ Z₂)

include hp in
/-- There is a morphism with given coordinates. -/
theorem exists_pair (h₁ : f ≫ Hom.base p₁ = Hom.base c₁)
    (h₂ : f ≫ Hom.base p₂ = Hom.base c₂) :
    ∃ g : W ⟶ Z, Hom.base g = f ∧ g ≫ p₁ = c₁ ∧ g ≫ p₂ = c₂ := by
  have := hp.isIso₁
  have := hp.isIso₂
  obtain ⟨a, ha₁, ha₂⟩ := hp.exists_map (u := (F.app f).obj W.fibre) (v := Z.fibre)
    ((F.mapComp f (Hom.base p₁) _ h₁).inv.app W.fibre ≫ Hom.fibre c₁ ≫ inv (Hom.fibre p₁))
    ((F.mapComp f (Hom.base p₂) _ h₂).inv.app W.fibre ≫ Hom.fibre c₂ ≫ inv (Hom.fibre p₂))
  refine ⟨⟨f, a⟩, rfl, ?_, ?_⟩
  · refine (Hom.comp_eq _ _ h₁).trans (congrArg (Hom.mk _) ?_)
    simp [ha₁]
  · refine (Hom.comp_eq _ _ h₂).trans (congrArg (Hom.mk _) ?_)
    simp [ha₂]

variable (h₁ : f ≫ Hom.base p₁ = Hom.base c₁) (h₂ : f ≫ Hom.base p₂ = Hom.base c₂)

/-- The morphism with given coordinates. -/
def pair : W ⟶ Z :=
  (hp.exists_pair f c₁ c₂ h₁ h₂).choose

@[simp]
theorem pair_base : Hom.base (hp.pair f c₁ c₂ h₁ h₂) = f :=
  (hp.exists_pair f c₁ c₂ h₁ h₂).choose_spec.1

@[reassoc (attr := simp)]
theorem pair_fst : hp.pair f c₁ c₂ h₁ h₂ ≫ p₁ = c₁ :=
  (hp.exists_pair f c₁ c₂ h₁ h₂).choose_spec.2.1

@[reassoc (attr := simp)]
theorem pair_snd : hp.pair f c₁ c₂ h₁ h₂ ≫ p₂ = c₂ :=
  (hp.exists_pair f c₁ c₂ h₁ h₂).choose_spec.2.2

include hp in
/-- A morphism whose coordinates have invertible fibres has an invertible fibre. -/
theorem isIso_of_coordinates (g : W ⟶ Z) [IsIso (Hom.fibre (g ≫ p₁))]
    [IsIso (Hom.fibre (g ≫ p₂))] : IsIso (Hom.fibre g) := by
  have := hp.isIso₁
  have := hp.isIso₂
  have hm : ∀ {Y : F.Elements} (p : Z ⟶ Y) [IsIso (Hom.fibre p)] [IsIso (Hom.fibre (g ≫ p))],
      IsIso ((F.app (Hom.base p)).map (Hom.fibre g)) := by
    intro Y p _ _
    have h : IsIso (Hom.fibre (g ≫ p)) := inferInstance
    rw [comp_fibre] at h
    have h' := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
      ((F.mapComp (Hom.base g) (Hom.base p) _ rfl).app W.fibre).isIso_hom h
    exact IsIso.of_isIso_comp_right _ (Hom.fibre p)
  have := hm p₁
  have := hm p₂
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hp.exists_map (inv ((F.app (Hom.base p₁)).map (Hom.fibre g)))
    (inv ((F.app (Hom.base p₂)).map (Hom.fibre g)))
  refine ⟨ψ, hp.map_ext _ _ ?_ ?_, hp.map_ext _ _ ?_ ?_⟩ <;>
    simp [hψ₁, hψ₂]

include hp in
theorem isIso_pair [IsIso (Hom.fibre c₁)] [IsIso (Hom.fibre c₂)] :
    IsIso (Hom.fibre (hp.pair f c₁ c₂ h₁ h₂)) := by
  have : IsIso (Hom.fibre (hp.pair f c₁ c₂ h₁ h₂ ≫ p₁)) := by rw [hp.pair_fst]; infer_instance
  have : IsIso (Hom.fibre (hp.pair f c₁ c₂ h₁ h₂ ≫ p₂)) := by rw [hp.pair_snd]; infer_instance
  exact hp.isIso_of_coordinates _

end IsPairing

end FactorizationHomology.Bridge.DiskFunctor.Elements

end
