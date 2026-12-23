/-
The dictionary between centralizers and conjugation coends.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.Lemmas.CategoryTheory.CentralMonad.CoendForm
import Canon.Lemmas.CategoryTheory.CentralMonad.Modules
import Canon.Lemmas.CategoryTheory.CentralMonad.RMatrix

/-!
# Centralizers as families of conjugation coends

A centralizer `Z` gives a conjugation coend `Centralizer.conjCoend Z V` of every object `V`, and
the structure maps of the central Hopf monad are those of the monad of conjugation coends.

* `CategoryTheory.Centralizer.conjCoend`: the family of conjugation coends.
* `CategoryTheory.Centralizer.centralStructure`, `CategoryTheory.Centralizer.uniqueStructure`:
  the structure maps exist and are unique, in every monoidal category with left duals.
* `CategoryTheory.Centralizer.centerAction_eq`: the action of a half-braiding is that of the
  conjugation coends.
* `CategoryTheory.Centralizer.Structure.μ_app`, `η_app`, `δ_eq`, `ε_eq`: their values.
* `CategoryTheory.Centralizer.Structure.μ_assoc`, `η_μ`, `map_η_μ`, `δ_assoc`, `δ_left_counit`,
  `δ_right_counit`: the laws of a monad and of an opmonoidal functor.
-/

open CategoryTheory MonoidalCategory Limits Opposite CentralMonad

universe v u

namespace CategoryTheory.Centralizer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C] (Z : Centralizer C)

/-- The leg `Yᘁ ⊗ V ⊗ Y ⟶ Z V` of a centralizer. -/
def leg (V Y : C) : (Yᘁ : C) ⊗ V ⊗ Y ⟶ (Z.cowedge V).pt :=
  (α_ (Yᘁ : C) V Y).inv ≫ Z.ι V Y

/-- The legs of a centralizer are dinatural. -/
theorem isDinatural_leg (V : C) : IsDinatural (Z.leg V) := by
  intro A B f
  have h := Cowedge.condition (Z.cowedge V) f
  dsimp at h
  dsimp only [leg]
  rw [associator_inv_naturality_left_assoc, associator_inv_naturality_right_assoc]
  exact congrArg _ h

/-- The legs of a centralizer are universal among dinatural families. -/
theorem existsUnique_desc (V : C) {W : C} (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W)
    (hg : IsDinatural g) : ∃! h : (Z.cowedge V).pt ⟶ W, ∀ Y, Z.leg V Y ≫ h = g Y := by
  refine ⟨Cowedge.IsColimit.desc (Z.isColimit V) (fun Y => (α_ (Yᘁ : C) V Y).hom ≫ g Y)
    fun A B f => ?_, fun Y => ?_, fun k hk => Z.hom_ext fun Y => ?_⟩
  · dsimp
    rw [associator_naturality_left_assoc, associator_naturality_right_assoc, hg f]
  · dsimp only [leg]
    erw [Category.assoc, Cowedge.IsColimit.π_desc, Iso.inv_hom_id_assoc]
  · erw [Cowedge.IsColimit.π_desc]
    rw [← hk Y]
    simp [leg]

/-- The conjugation coend of a centralizer at an object. -/
@[reducible]
noncomputable def conjCoend (V : C) : ConjCoend V where
  T := (Z.cowedge V).pt
  u := bend (Z.leg V)
  u_natural f := bend_natural (Z.isDinatural_leg V) f
  hom_ext g g' h :=
    (conjCoendOfUniversal (Z.leg V) (Z.isDinatural_leg V) (Z.existsUnique_desc V)).hom_ext g g' h
  exists_desc ν hν :=
    (conjCoendOfUniversal (Z.leg V) (Z.isDinatural_leg V)
      (Z.existsUnique_desc V)).exists_desc ν hν

/-- The action on morphisms is that of the conjugation coends. -/
theorem map_eq {V W : C} (f : V ⟶ W) : Z.map f = CentralMonad.map Z.conjCoend f := by
  apply (Z.conjCoend V).hom_ext₀
  intro Y
  rw [u_map]
  refine ((comp_eq_iff_bend (Z.leg V)
    (fun Y => (Yᘁ : C) ◁ (f ▷ Y) ≫ Z.leg W Y) (Z.map f) Y).1 ?_).trans
      (tensorLeftHomEquiv_whiskerLeft_comp _ _)
  dsimp only [leg]
  rw [associator_inv_naturality_middle_assoc, Category.assoc, ι_map]

/-- The action on morphisms on the bent legs. -/
theorem u_map_leg {V W : C} (f : V ⟶ W) (X : C) :
    bend (Z.leg V) X ≫ X ◁ Z.map f = f ▷ X ≫ bend (Z.leg W) X := by
  rw [map_eq]
  exact CentralMonad.u_map Z.conjCoend f X

/-- The coevaluation of the unit object is the comparison `𝟙 ≅ 𝟙ᘁ`. -/
theorem coevaluation_unit :
    η_ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≫ (λ_ _).hom =
      (rightDualUnitIso C).inv := by
  have h : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (rightDualUnitIso C).inv =
      η_ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≫
        𝟙 (𝟙_ C) ▷ (RightRigidCategory.rightDual (𝟙_ C)).rightDual :=
    @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C) (RightRigidCategory.rightDual _)
      hasRightDualUnit (𝟙 _)
  rw [id_whiskerRight, Category.comp_id] at h
  rw [← h, ← unitors_inv_equal, Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The inclusion of the conjugation coend is the leg at the unit object. -/
theorem inclusion_eq (V : C) :
    (ρ_ V).inv ≫ ((λ_ V).inv ≫ (rightDualUnitIso C).inv ▷ V) ▷ 𝟙_ C ≫ Z.ι V (𝟙_ C) =
      (Z.conjCoend V).ι := by
  refine Eq.trans ?_ (inclusion_bend (Z.leg V)).symm
  rw [coevaluation_unit]
  dsimp only [leg]
  monoidal

/-- The equation of the multiplication on the legs and on the bent families. -/
theorem ι_comp_eq_iff (V X Y : C) {W : C}
    (g : (Z.cowedge (Z.cowedge V).pt).pt ⟶ W) (h : (Z.cowedge V).pt ⟶ W) :
    ((Yᘁ : C) ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.cowedge V).pt Y ≫ g =
        𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ Z.ι V (X ⊗ Y) ≫ h ↔
      bend (Z.leg V) X ▷ Y ≫ (α_ X (Z.cowedge V).pt Y).hom ≫
          X ◁ (bend (Z.leg (Z.cowedge V).pt) Y ≫ Y ◁ g) =
        (α_ V X Y).hom ≫ bend (fun W' => Z.leg V W' ≫ h) (X ⊗ Y) ≫ (α_ X Y W).hom := by
  rw [← eq_iff_doubleBend]
  dsimp only [leg]
  constructor <;> intro hh
  · calc
      _ = 𝟙 _ ⊗≫ (((Yᘁ : C) ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.cowedge V).pt Y ≫ g) := by monoidal
      _ = _ := by rw [hh]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ ((α_ (Xᘁ : C) (V ⊗ X) Y).inv ≫
            ((α_ (Xᘁ : C) V X).inv ≫ Z.ι V X) ▷ Y) ≫
              ((α_ (Yᘁ : C) (Z.cowedge V).pt Y).inv ≫ Z.ι (Z.cowedge V).pt Y) ≫ g) := by
        monoidal
      _ = _ := by rw [hh]; monoidal

/-- The multiplication of the conjugation coends has the defining property on the legs. -/
theorem ι_mu (V X Y : C) :
    ((Yᘁ : C) ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.cowedge V).pt Y ≫ mu Z.conjCoend V =
      𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ Z.ι V (X ⊗ Y) := by
  have h := (Z.ι_comp_eq_iff V X Y (mu Z.conjCoend V) (𝟙 _)).2 ?_
  · simpa only [Category.comp_id] using h
  · simp only [Category.comp_id]
    exact u_u_mu Z.conjCoend V X Y

/-- A morphism with the defining property of the multiplication on the legs is the
multiplication. -/
theorem eq_mu (V : C) (g : (Z.cowedge (Z.cowedge V).pt).pt ⟶ (Z.cowedge V).pt)
    (hg : ∀ X Y, ((Yᘁ : C) ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.cowedge V).pt Y ≫ g =
      𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ Z.ι V (X ⊗ Y)) :
    g = mu Z.conjCoend V := by
  apply u_u_hom_ext Z.conjCoend
  intro X Y
  have h := (Z.ι_comp_eq_iff V X Y g (𝟙 _)).1 (by simpa only [Category.comp_id] using hg X Y)
  simp only [Category.comp_id] at h
  exact h.trans (u_u_mu Z.conjCoend V X Y).symm

/-- The defining property of `Z₂` on the legs, in bent form. -/
theorem ι_comp_δ_iff (V W X : C)
    (g : (Z.cowedge (V ⊗ W)).pt ⟶ (Z.cowedge V).pt ⊗ (Z.cowedge W).pt) :
    Z.ι (V ⊗ W) X ≫ g =
        𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ V) ◁ η_ X Xᘁ ▷ (W ⊗ X) ⊗≫ (Z.ι V X ⊗ₘ Z.ι W X) ↔
      bend (Z.leg (V ⊗ W)) X ≫ X ◁ g =
        (α_ V W X).hom ≫ V ◁ bend (Z.leg W) X ≫ (α_ V X (Z.cowedge W).pt).inv ≫
          bend (Z.leg V) X ▷ (Z.cowedge W).pt ≫
            (α_ X (Z.cowedge V).pt (Z.cowedge W).pt).hom := by
  rw [← comulFamily_eq_bend, ← comp_eq_iff_bend]
  dsimp only [leg]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  constructor <;> intro hh
  · rw [Category.assoc, hh]
    monoidal
  · rw [← cancel_epi (α_ (Xᘁ : C) (V ⊗ W) X).inv, ← Category.assoc, hh]
    monoidal

/-- The defining property of `Z₀` on the legs, in bent form. -/
theorem ι_comp_ε_iff (X : C) (g : (Z.cowedge (𝟙_ C)).pt ⟶ 𝟙_ C) :
    Z.ι (𝟙_ C) X ≫ g = (ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X Xᘁ ↔
      bend (Z.leg (𝟙_ C)) X ≫ X ◁ g = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← counitFamily_eq_bend, ← comp_eq_iff_bend]
  dsimp only [leg]
  constructor <;> intro hh
  · rw [Category.assoc, hh]
    monoidal
  · rw [← cancel_epi (α_ (Xᘁ : C) (𝟙_ C) X).inv, ← Category.assoc, hh]
    monoidal

/-- The canonical morphism `R` is that of the conjugation coends. -/
theorem rMatrix_aux (X Y : C) (e : Y ⟶ (Z.cowedge Y).pt) :
    𝟙 _ ⊗≫ η_ Y Yᘁ ▷ (X ⊗ Y) ⊗≫ MonoidalCategoryStruct.tensorHom (X₁ := Y) e (Z.ι X Y) =
      bend (Z.leg X) Y ≫ e ▷ (Z.cowedge X).pt := by
  rw [MonoidalCategory.tensorHom_def']
  dsimp only [bend, leg, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- The legs `(ev_Y ⊗ M)(∨Y ⊗ σ_Y)` of the action of a half-braiding bend to the
half-braiding. -/
theorem bend_centerAction (M : Center C) (Y : C) :
    bend (fun Y => Z.leg M.1 Y ≫ Z.centerAction M) Y = (M.2.β Y).hom := by
  simp only [leg, Category.assoc, ι_centerAction]
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y (Yᘁ : C) ▷ (M.1 ⊗ Y) ≫ (Y ⊗ (Yᘁ : C)) ◁ (M.2.β Y).hom) ⊗≫
          Y ◁ ε_ Y (Yᘁ : C) ▷ M.1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (M.2.β Y).hom ⊗≫ (η_ Y (Yᘁ : C) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C)) ▷ M.1 ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The action of a half-braiding is that of the conjugation coends. -/
theorem centerAction_eq (M : Center C) :
    Z.centerAction M = actionOfBraiding Z.conjCoend M.2 :=
  (actionOfBraiding_eq Z.conjCoend (b := M.2) (r := Z.centerAction M) fun Y =>
    ((comp_eq_iff_bend (Z.leg M.1) (fun Y => Z.leg M.1 Y ≫ Z.centerAction M)
      (Z.centerAction M) Y).1 rfl).trans (Z.bend_centerAction M Y)).symm

namespace Structure

variable {Z} (s : Z.Structure)

/-- The multiplication of every structure is that of the conjugation coends. -/
theorem μ_app (V : C) : s.μ.app V = mu Z.conjCoend V :=
  Z.eq_mu V _ (s.ι_μ V)

/-- The unit of every structure is the inclusion. -/
theorem η_app (V : C) : s.η.app V = (Z.conjCoend V).ι :=
  (s.η_eq V).trans (Z.inclusion_eq V)

/-- The multiplication is associative. -/
theorem μ_assoc (V : C) :
    Z.functor.map (s.μ.app V) ≫ s.μ.app V = s.μ.app (Z.functor.obj V) ≫ s.μ.app V := by
  rw [μ_app, μ_app]
  show Z.map _ ≫ _ = _
  rw [map_eq]
  exact mu_assoc Z.conjCoend V

/-- The left unit law. -/
theorem η_μ (V : C) : s.η.app (Z.functor.obj V) ≫ s.μ.app V = 𝟙 _ := by
  rw [η_app, μ_app]
  exact CentralMonad.ι_mu Z.conjCoend V

/-- The right unit law. -/
theorem map_η_μ (V : C) : Z.functor.map (s.η.app V) ≫ s.μ.app V = 𝟙 _ := by
  rw [η_app, μ_app]
  show Z.map _ ≫ _ = _
  rw [map_eq]
  exact map_ι_mu Z.conjCoend V

/-- The comultiplication on the universal family. -/
theorem u_δ (V W X : C) :
    bend (Z.leg (V ⊗ W)) X ≫ X ◁ s.δ V W =
      (α_ V W X).hom ≫ V ◁ bend (Z.leg W) X ≫ (α_ V X (Z.cowedge W).pt).inv ≫
        bend (Z.leg V) X ▷ (Z.cowedge W).pt ≫
          (α_ X (Z.cowedge V).pt (Z.cowedge W).pt).hom :=
  (Z.ι_comp_δ_iff V W X _).1 (s.ι_δ V W X)

/-- The counit on the universal family. -/
theorem u_ε (X : C) : bend (Z.leg (𝟙_ C)) X ≫ X ◁ s.ε = (λ_ X).hom ≫ (ρ_ X).inv :=
  (Z.ι_comp_ε_iff X _).1 (s.ι_ε X)

/-- The comultiplication is coassociative. -/
theorem δ_assoc (U V W : C) :
    s.δ (U ⊗ V) W ≫ s.δ U V ▷ Z.functor.obj W ≫ (α_ _ _ _).hom =
      Z.functor.map (α_ U V W).hom ≫ s.δ U (V ⊗ W) ≫ Z.functor.obj U ◁ s.δ V W := by
  refine (Z.conjCoend ((U ⊗ V) ⊗ W)).hom_ext₀ _ _ fun X => ?_
  show bend (Z.leg ((U ⊗ V) ⊗ W)) X ≫ X ◁ (s.δ (U ⊗ V) W ≫ s.δ U V ▷ (Z.cowedge W).pt ≫ _) =
    bend (Z.leg ((U ⊗ V) ⊗ W)) X ≫
      X ◁ (Z.map _ ≫ s.δ U (V ⊗ W) ≫ (Z.cowedge U).pt ◁ s.δ V W)
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% (s.u_δ (U ⊗ V) W X), reassoc_of% (Z.u_map_leg (α_ U V W).hom X),
    reassoc_of% (s.u_δ U (V ⊗ W) X)]
  calc
    _ = 𝟙 _ ⊗≫ (U ⊗ V) ◁ bend (Z.leg W) X ⊗≫
          (bend (Z.leg (U ⊗ V)) X ≫ X ◁ s.δ U V) ▷ (Z.cowedge W).pt ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((α_ V W X).hom ≫ V ◁ bend (Z.leg W) X ≫
            (α_ V X (Z.cowedge W).pt).inv ≫ bend (Z.leg V) X ▷ (Z.cowedge W).pt ≫
              (α_ X (Z.cowedge V).pt (Z.cowedge W).pt).hom) ⊗≫
          bend (Z.leg U) X ▷ ((Z.cowedge V).pt ⊗ (Z.cowedge W).pt) ⊗≫ 𝟙 _ := by
      rw [s.u_δ]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ bend (Z.leg (V ⊗ W)) X ⊗≫
          ((U ⊗ X) ◁ s.δ V W ≫
            bend (Z.leg U) X ▷ ((Z.cowedge V).pt ⊗ (Z.cowedge W).pt)) ⊗≫ 𝟙 _ := by
      rw [← s.u_δ]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The left counit law. -/
theorem δ_left_counit (V : C) :
    (λ_ (Z.functor.obj V)).inv =
      Z.functor.map (λ_ V).inv ≫ s.δ (𝟙_ C) V ≫ s.ε ▷ Z.functor.obj V := by
  refine (Z.conjCoend V).hom_ext₀ _ _ fun X => ?_
  show bend (Z.leg V) X ≫ X ◁ (λ_ (Z.cowedge V).pt).inv =
    bend (Z.leg V) X ≫ X ◁ (Z.map _ ≫ s.δ (𝟙_ C) V ≫ s.ε ▷ (Z.cowedge V).pt)
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% (Z.u_map_leg (λ_ V).inv X), reassoc_of% (s.u_δ (𝟙_ C) V X)]
  calc
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ bend (Z.leg V) X ⊗≫
          ((λ_ X).hom ≫ (ρ_ X).inv) ▷ (Z.cowedge V).pt ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← s.u_ε]; monoidal

/-- The right counit law. -/
theorem δ_right_counit (V : C) :
    (ρ_ (Z.functor.obj V)).inv =
      Z.functor.map (ρ_ V).inv ≫ s.δ V (𝟙_ C) ≫ Z.functor.obj V ◁ s.ε := by
  refine (Z.conjCoend V).hom_ext₀ _ _ fun X => ?_
  show bend (Z.leg V) X ≫ X ◁ (ρ_ (Z.cowedge V).pt).inv =
    bend (Z.leg V) X ≫ X ◁ (Z.map _ ≫ s.δ V (𝟙_ C) ≫ (Z.cowedge V).pt ◁ s.ε)
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% (Z.u_map_leg (ρ_ V).inv X), reassoc_of% (s.u_δ V (𝟙_ C) X)]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ bend (Z.leg V) X ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ bend (Z.leg (𝟙_ C)) X ⊗≫
          ((V ⊗ X) ◁ s.ε ≫ bend (Z.leg V) X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← s.u_ε]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Structure

/-- The two universal families, one after the other. -/
def comulLegs (V W X : C) : (V ⊗ W) ⊗ X ⟶ X ⊗ (Z.cowedge V).pt ⊗ (Z.cowedge W).pt :=
  (α_ V W X).hom ≫ V ◁ bend (Z.leg W) X ≫ (α_ V X (Z.cowedge W).pt).inv ≫
    bend (Z.leg V) X ▷ (Z.cowedge W).pt ≫ (α_ X (Z.cowedge V).pt (Z.cowedge W).pt).hom

/-- The two universal families, one after the other, form a natural family. -/
theorem comulLegs_natural (V W : C) {X Y : C} (g : X ⟶ Y) :
    (V ⊗ W) ◁ g ≫ Z.comulLegs V W Y =
      Z.comulLegs V W X ≫ g ▷ ((Z.cowedge V).pt ⊗ (Z.cowedge W).pt) := by
  dsimp only [comulLegs]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (W ◁ g ≫ bend (Z.leg W) Y) ⊗≫
          bend (Z.leg V) Y ▷ (Z.cowedge W).pt ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ V ◁ bend (Z.leg W) X ⊗≫
          (V ◁ g ≫ bend (Z.leg V) Y) ▷ (Z.cowedge W).pt ⊗≫ 𝟙 _ := by
      rw [bend_natural (Z.isDinatural_leg W) g]; monoidal
    _ = _ := by rw [bend_natural (Z.isDinatural_leg V) g]; monoidal

omit [RightRigidCategory C] in
/-- The family of `Z₀` is natural. -/
theorem counitLegs_natural {X Y : C} (g : X ⟶ Y) :
    𝟙_ C ◁ g ≫ (λ_ Y).hom ≫ (ρ_ Y).inv =
      ((λ_ X).hom ≫ (ρ_ X).inv) ≫ g ▷ 𝟙_ C := by
  simp

/-- The structure maps on a centralizer that are induced by the defining equations. -/
noncomputable def centralStructure : Z.Structure where
  μ :=
    { app := fun V => mu Z.conjCoend V
      naturality := fun V W f => by
        show Z.map (Z.map f) ≫ _ = _ ≫ Z.map f
        rw [map_eq, map_eq]
        exact mu_naturality Z.conjCoend f }
  η :=
    { app := fun V => (Z.conjCoend V).ι
      naturality := fun V W f => by
        show f ≫ _ = _ ≫ Z.map f
        rw [map_eq]
        exact ι_naturality Z.conjCoend f }
  δ V W := (Z.conjCoend (V ⊗ W)).desc₀ (Z.comulLegs V W) (Z.comulLegs_natural V W)
  ε := (Z.conjCoend (𝟙_ C)).desc₀ (fun X => (λ_ X).hom ≫ (ρ_ X).inv) counitLegs_natural
  δ_natural {V V' W W'} f g := by
    show Z.map (f ⊗ₘ g) ≫ _ = _ ≫ (Z.map f ⊗ₘ Z.map g)
    refine (Z.conjCoend (V ⊗ W)).hom_ext₀ _ _ fun X => ?_
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% ((Z.conjCoend (V ⊗ W)).u_desc₀ _ (Z.comulLegs_natural V W) X)]
    erw [reassoc_of% (Z.u_map_leg (f ⊗ₘ g) X),
      (Z.conjCoend (V' ⊗ W')).u_desc₀ _ (Z.comulLegs_natural V' W') X]
    dsimp only [comulLegs]
    rw [MonoidalCategory.tensorHom_def f g,
      MonoidalCategory.tensorHom_def' (Z.map f) (Z.map g)]
    calc
      _ = 𝟙 _ ⊗≫ (f ▷ (W ⊗ X) ≫ V' ◁ (g ▷ X ≫ bend (Z.leg W') X)) ⊗≫
            bend (Z.leg V') X ▷ (Z.cowedge W').pt ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ V ◁ (bend (Z.leg W) X ≫ X ◁ Z.map g) ⊗≫
            (f ▷ X ≫ bend (Z.leg V') X) ▷ (Z.cowedge W').pt ⊗≫ 𝟙 _ := by
        rw [Z.u_map_leg g X, ← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ V ◁ bend (Z.leg W) X ⊗≫ ((V ⊗ X) ◁ Z.map g ≫
            bend (Z.leg V) X ▷ (Z.cowedge W').pt) ⊗≫
              X ◁ Z.map f ▷ (Z.cowedge W').pt ⊗≫ 𝟙 _ := by
        rw [← Z.u_map_leg f X]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  ι_μ := Z.ι_mu
  η_eq V := (Z.inclusion_eq V).symm
  ι_δ V W X := (Z.ι_comp_δ_iff V W X _).2
    ((Z.conjCoend (V ⊗ W)).u_desc₀ _ (Z.comulLegs_natural V W) X)
  ι_ε X := (Z.ι_comp_ε_iff X _).2
    ((Z.conjCoend (𝟙_ C)).u_desc₀ _ counitLegs_natural X)

/-- The structure maps on a centralizer exist and are unique, in every monoidal category with
left duals. -/
@[instance_reducible]
noncomputable def uniqueStructure : Unique Z.Structure where
  default := Z.centralStructure
  uniq s := by
    obtain ⟨μ, η, δ, ε, h₁, h₂, h₃, h₄, h₅⟩ := s
    let s' : Z.Structure := ⟨μ, η, δ, ε, h₁, h₂, h₃, h₄, h₅⟩
    have e₁ : μ = Z.centralStructure.μ := by
      ext V; exact s'.μ_app V
    have e₂ : η = Z.centralStructure.η := by
      ext V; exact s'.η_app V
    have e₃ : δ = Z.centralStructure.δ := by
      funext V W
      exact (Z.conjCoend (V ⊗ W)).hom_ext₀ _ _ fun X =>
        (s'.u_δ V W X).trans (Z.centralStructure.u_δ V W X).symm
    have e₄ : ε = Z.centralStructure.ε :=
      (Z.conjCoend (𝟙_ C)).hom_ext₀ _ _ fun X =>
        (s'.u_ε X).trans (Z.centralStructure.u_ε X).symm
    subst e₁ e₂ e₃ e₄
    rfl

end RightRigid

section Rigid

variable [RigidCategory C] (Z : Centralizer C)

namespace Structure

variable {Z} (s : Z.Structure)

/-- The comultiplication of every structure is that of the conjugation coends. -/
theorem δ_eq (V W : C) : s.δ V W = comul Z.conjCoend V W :=
  (Z.conjCoend (V ⊗ W)).hom_ext₀ _ _ fun X =>
    ((Z.ι_comp_δ_iff V W X _).1 (s.ι_δ V W X)).trans (u_comul Z.conjCoend V W X).symm

/-- The counit of every structure is that of the conjugation coends. -/
theorem ε_eq : s.ε = comulUnit Z.conjCoend :=
  (Z.conjCoend (𝟙_ C)).hom_ext₀ _ _ fun X =>
    ((Z.ι_comp_ε_iff X _).1 (s.ι_ε X)).trans (u_comulUnit Z.conjCoend X).symm

end Structure

end Rigid

end CategoryTheory.Centralizer
