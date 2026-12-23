import Canon.AlgebraicTopology.KTheory.Waldhausen.Cylinder
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits

universe v u

open CategoryTheory Limits

namespace HomotopicalAlgebra.CylinderData

variable {C : Type u} [Category.{v} C]

/-- The trivial cylinder data `IX = X`, `i₁ = i₂ = p = 1`. -/
abbrev trivialCylinder (C : Type u) [Category.{v} C] : CylinderData C where
  I := 𝟭 C
  i₁ := 𝟙 _
  i₂ := 𝟙 _
  p := 𝟙 _
  i₁_p _ := by simp
  i₂_p _ := by simp

/-- The discrete cylinder data `IX = X ⨿ X`. -/
noncomputable abbrev coprodCylinder (C : Type u) [Category.{v} C] [HasBinaryCoproducts C] :
    CylinderData C where
  I := { obj := fun X => X ⨿ X
         map := fun f => coprod.map f f }
  i₁ := { app := fun X => coprod.inl }
  i₂ := { app := fun X => coprod.inr }
  p := { app := fun X => coprod.desc (𝟙 X) (𝟙 X) }
  i₁_p X := coprod.inl_desc (𝟙 X) (𝟙 X)
  i₂_p X := coprod.inr_desc (𝟙 X) (𝟙 X)

/-- Reversing a generalized cylinder object gives a generalized cylinder object. -/
theorem IsGeneralizedCylinder.symm (c : CylinderData C) {X : C} {P : Precylinder X}
    (h : c.IsGeneralizedCylinder P) : c.IsGeneralizedCylinder P.symm := by
  induction h with
  | cylinder e h₀ h₁ hπ => exact .cylinderSymm e h₁ h₀ hπ
  | cylinderSymm e h₀ h₁ hπ => exact .cylinder e h₁ h₀ hπ
  | glue _ _ po h₀ h₁ hl hr ih ih' => exact .glue ih' ih po.flip h₁ h₀ hr hl

/-- Homotopy is symmetric (part of EKMM's assertion that it is an equivalence relation). -/
theorem homotopic_symm (c : CylinderData C) {X Y : C} {f g : X ⟶ Y} (h : c.Homotopic f g) :
    c.Homotopic g f := by
  obtain ⟨P, hP, φ, h₀, h₁⟩ := h
  exact ⟨P.symm, hP.symm, φ, h₁, h₀⟩

/-- Homotopy is transitive when pushouts exist (in a Waldhausen category the ends of a
generalized cylinder are cofibrations, so the required pushout exists). -/
theorem homotopic_trans [HasPushouts C] (c : CylinderData C) {X Y : C} {f g h : X ⟶ Y}
    (h₁ : c.Homotopic f g) (h₂ : c.Homotopic g h) : c.Homotopic f h := by
  obtain ⟨P, hP, φ, hφ₀, hφ₁⟩ := h₁
  obtain ⟨P', hP', φ', hφ'₀, hφ'₁⟩ := h₂
  have po := IsPushout.of_hasPushout P.i₁ P'.i₀
  refine ⟨⟨pushout P.i₁ P'.i₀, P.i₀ ≫ pushout.inl _ _, P'.i₁ ≫ pushout.inr _ _,
      po.desc P.π P'.π (by rw [P.i₁_π, P'.i₀_π]), by rw [Category.assoc, po.inl_desc, P.i₀_π],
      by rw [Category.assoc, po.inr_desc, P'.i₁_π]⟩,
    .glue hP hP' po rfl rfl (po.inl_desc _ _ _) (po.inr_desc _ _ _),
    po.desc φ φ' (by rw [hφ₁, hφ'₀]), ?_, ?_⟩
  · rw [Category.assoc, po.inl_desc, hφ₀]
  · rw [Category.assoc, po.inr_desc, hφ'₁]

/-- Every map is homotopic to itself, through the cylinder `IX` and `φ = f ∘ p`. -/
theorem homotopic_refl (c : CylinderData C) {X Y : C} (f : X ⟶ Y) : c.Homotopic f f :=
  ⟨⟨c.I.obj X, c.i₁.app X, c.i₂.app X, c.p.app X, c.i₁_p X, c.i₂_p X⟩,
    .cylinder (Iso.refl _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
    c.p.app X ≫ f, by rw [← Category.assoc, c.i₁_p, Category.id_comp],
    by rw [← Category.assoc, c.i₂_p, Category.id_comp]⟩

/-- For the trivial cylinder the two ends of every generalized cylinder object agree. -/
theorem trivialCylinder_i₀_eq_i₁ {X : C} {P : Precylinder X}
    (h : (trivialCylinder C).IsGeneralizedCylinder P) : P.i₀ = P.i₁ := by
  induction h with
  | cylinder e h₀ h₁ _ => rw [← h₀, ← h₁]
  | cylinderSymm e h₀ h₁ _ => rw [← h₀, ← h₁]
  | glue _ _ po h₀ h₁ _ _ ih ih' => rw [← h₀, ← h₁, ih, po.w, ih']

/-- For the trivial cylinder `IX = X`, homotopy is equality of maps. -/
theorem trivialCylinder_homotopic_iff {X Y : C} (f g : X ⟶ Y) :
    (trivialCylinder C).Homotopic f g ↔ f = g := by
  constructor
  · rintro ⟨P, hP, φ, h₀, h₁⟩
    rw [← h₀, ← h₁, trivialCylinder_i₀_eq_i₁ hP]
  · rintro rfl
    exact homotopic_refl _ f

/-- For the discrete cylinder `IX = X ⨿ X`, every generalized cylinder object realises every pair
of maps out of `X` on its two ends. -/
theorem coprodCylinder_realises [HasBinaryCoproducts C] {X : C} {P : Precylinder X}
    (h : (coprodCylinder C).IsGeneralizedCylinder P) {Y : C} (f₁ f₂ : X ⟶ Y) :
    ∃ φ : P.I ⟶ Y, P.i₀ ≫ φ = f₁ ∧ P.i₁ ≫ φ = f₂ := by
  induction h generalizing f₁ f₂ with
  | cylinder e h₀ h₁ _ =>
    refine ⟨e.inv ≫ coprod.desc f₁ f₂, ?_, ?_⟩
    · rw [← h₀, Category.assoc, e.hom_inv_id_assoc]; exact coprod.inl_desc f₁ f₂
    · rw [← h₁, Category.assoc, e.hom_inv_id_assoc]; exact coprod.inr_desc f₁ f₂
  | cylinderSymm e h₀ h₁ _ =>
    refine ⟨e.inv ≫ coprod.desc f₂ f₁, ?_, ?_⟩
    · rw [← h₀, Category.assoc, e.hom_inv_id_assoc]; exact coprod.inr_desc f₂ f₁
    · rw [← h₁, Category.assoc, e.hom_inv_id_assoc]; exact coprod.inl_desc f₂ f₁
  | glue _ _ po h₀ h₁ _ _ ih ih' =>
    obtain ⟨φ, hφ₀, hφ₁⟩ := ih f₁ f₁
    obtain ⟨φ', hφ'₀, hφ'₁⟩ := ih' f₁ f₂
    refine ⟨po.desc φ φ' (by rw [hφ₁, hφ'₀]), ?_, ?_⟩
    · rw [← h₀, Category.assoc, po.inl_desc, hφ₀]
    · rw [← h₁, Category.assoc, po.inr_desc, hφ'₁]

/-- For the discrete cylinder `IX = X ⨿ X`, any two parallel maps are homotopic. -/
theorem coprodCylinder_homotopic [HasBinaryCoproducts C] {X Y : C} (f g : X ⟶ Y) :
    (coprodCylinder C).Homotopic f g :=
  ⟨⟨X ⨿ X, coprod.inl, coprod.inr, coprod.desc (𝟙 X) (𝟙 X), coprod.inl_desc _ _,
      coprod.inr_desc _ _⟩,
    .cylinder (Iso.refl _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
    coprod.desc f g, coprod.inl_desc f g, coprod.inr_desc f g⟩

/-- Non-instance: the identity precylinder `(X, 1, 1, 1)` (the empty sequence of cylinders) is not
a generalized cylinder object for the discrete cylinder on `Type` (with `X` a point). -/
theorem not_isGeneralizedCylinder_id :
    ¬ (coprodCylinder (Type)).IsGeneralizedCylinder
      (⟨PUnit, 𝟙 _, 𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _⟩ : Precylinder PUnit.{1}) := by
  intro h
  obtain ⟨φ, h₀, h₁⟩ := coprodCylinder_realises h (TypeCat.ofHom fun _ => false)
    (TypeCat.ofHom fun _ => true)
  have h' : false = true := congrArg (fun g : PUnit.{1} ⟶ Bool => g PUnit.unit) (h₀.symm.trans h₁)
  exact Bool.false_ne_true h'

section Functor

variable {D : Type*} [Category D]

/-- A functor preserving cylinder objects and pushouts sends a generalized cylinder for `X`
to a generalized cylinder for `FX`. -/
theorem PreservesCylinders.isGeneralizedCylinder_map {c : CylinderData C} {c' : CylinderData D}
    {F : C ⥤ D} (S : c.PreservesCylinders c' F) [PreservesColimitsOfShape WalkingSpan F] {X : C}
    {P : Precylinder X} (h : c.IsGeneralizedCylinder P) : c'.IsGeneralizedCylinder (P.map F) := by
  induction h with
  | @cylinder Q e h₀ h₁ hπ =>
    refine .cylinder ((S.α.app X).symm ≪≫ F.mapIso e) ?_ ?_ ?_
    · change c'.i₁.app (F.obj X) ≫ S.α.inv.app X ≫ F.map e.hom = F.map Q.i₀
      rw [← S.i₁_α, Category.assoc, Iso.hom_inv_id_app_assoc, ← F.map_comp, h₀]
    · change c'.i₂.app (F.obj X) ≫ S.α.inv.app X ≫ F.map e.hom = F.map Q.i₁
      rw [← S.i₂_α, Category.assoc, Iso.hom_inv_id_app_assoc, ← F.map_comp, h₁]
    · change (S.α.inv.app X ≫ F.map e.hom) ≫ F.map Q.π = c'.p.app (F.obj X)
      rw [Category.assoc, ← F.map_comp, hπ, ← S.α_p, Iso.inv_hom_id_app_assoc]
  | @cylinderSymm Q e h₀ h₁ hπ =>
    refine .cylinderSymm ((S.α.app X).symm ≪≫ F.mapIso e) ?_ ?_ ?_
    · change c'.i₂.app (F.obj X) ≫ S.α.inv.app X ≫ F.map e.hom = F.map Q.i₀
      rw [← S.i₂_α, Category.assoc, Iso.hom_inv_id_app_assoc, ← F.map_comp, h₀]
    · change c'.i₁.app (F.obj X) ≫ S.α.inv.app X ≫ F.map e.hom = F.map Q.i₁
      rw [← S.i₁_α, Category.assoc, Iso.hom_inv_id_app_assoc, ← F.map_comp, h₁]
    · change (S.α.inv.app X ≫ F.map e.hom) ≫ F.map Q.π = c'.p.app (F.obj X)
      rw [Category.assoc, ← F.map_comp, hπ, ← S.α_p, Iso.inv_hom_id_app_assoc]
  | glue _ _ po h₀ h₁ hl hr ih ih' =>
    exact .glue ih ih' (po.map F) ((F.map_comp _ _).symm.trans (congrArg F.map h₀))
      ((F.map_comp _ _).symm.trans (congrArg F.map h₁))
      ((F.map_comp _ _).symm.trans (congrArg F.map hl))
      ((F.map_comp _ _).symm.trans (congrArg F.map hr))

/-- A functor preserving cylinder objects and pushouts preserves the homotopy relation. -/
theorem PreservesCylinders.homotopic_map {c : CylinderData C} {c' : CylinderData D}
    {F : C ⥤ D} (S : c.PreservesCylinders c' F) [PreservesColimitsOfShape WalkingSpan F]
    {X Y : C} {f g : X ⟶ Y} (h : c.Homotopic f g) : c'.Homotopic (F.map f) (F.map g) := by
  obtain ⟨P, hP, φ, h₀, h₁⟩ := h
  exact ⟨P.map F, S.isGeneralizedCylinder_map hP, F.map φ,
    (F.map_comp _ _).symm.trans (congrArg F.map h₀),
    (F.map_comp _ _).symm.trans (congrArg F.map h₁)⟩

end Functor

/-- Non-instance: the identity of `Type` does not preserve cylinder objects from the discrete
cylinder `X ⨿ X` to the trivial cylinder `X`: it would carry the homotopy between the two maps
from a point to `Bool` to an equality. -/
theorem not_preservesCylinders_coprod_trivial :
    IsEmpty ((coprodCylinder (Type)).PreservesCylinders (trivialCylinder (Type)) (𝟭 _)) := by
  refine ⟨fun S => ?_⟩
  have h := (trivialCylinder_homotopic_iff _ _).1 (S.homotopic_map
    (coprodCylinder_homotopic (TypeCat.ofHom fun _ : PUnit.{1} => false)
      (TypeCat.ofHom fun _ => true)))
  have h' : false = true := congrArg (fun g : PUnit.{1} ⟶ Bool => g PUnit.unit) h
  exact Bool.false_ne_true h'

end HomotopicalAlgebra.CylinderData
