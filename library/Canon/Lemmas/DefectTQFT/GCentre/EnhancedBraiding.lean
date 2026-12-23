import Canon.Lemmas.DefectTQFT.GCentre.CrossingUnique
import Canon.Lemmas.TensorCat.GCentre.InductionColour
import Canon.Lemmas.TensorCat.GCentre.Regular
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.FurtherTheorems.GraphHQFT.EnhancedBraiding

/-!
# Properties of the enhanced braiding

The enhanced braiding `A ⊗ X ≅ X ⊗ φ_g A` is natural and induces the braiding of the `G`-centre. For
a spherical fusion graded category its inverse, read as `X ⊗ A ≅ T_g A ⊗ X`, satisfies both hexagon
identities.
-/

universe w w' v u

noncomputable section

section

open CategoryTheory

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- Acting by an element sends the isomorphism `compInvIso` to `invCompIso`. -/
theorem map_compInvIso (g : G) (X : C) :
    (T.F g).map ((T.compInvIso g).hom.app X) = (T.invCompIso g).hom.app ((T.F g).obj X) := by
  have h := T.assoc g g⁻¹ g X
  have h₁ := T.unitIso_hom_app_F g X
  have h₂ := T.γ_app_one g X
  rw [T.γ_congr (mul_inv_cancel g) rfl X, T.γ_congr rfl (inv_mul_cancel g) X] at h
  rw [← cancel_mono (eqToHom (congrArg (fun m => (T.F m).obj X) (mul_one g).symm))]
  simp only [compInvIso, invCompIso, Iso.trans_hom, NatTrans.comp_app, congrIso_hom_app,
    Functor.map_comp, eqToHom_map, Category.assoc, Functor.comp_obj, Functor.id_obj]
  rw [← h₂, h₁]
  simp only [Category.assoc, eqToHom_trans] at h ⊢
  rw [← cancel_mono (eqToHom (congrArg (fun m => (T.F m).obj X) (by simp : g * 1 = g * g⁻¹ * g)))]
  simp only [Category.assoc, eqToHom_trans]
  exact h.symm

/-- Acting by the inverse of an element sends the isomorphism `invCompIso` to `compInvIso`. -/
theorem map_invCompIso (g : G) (X : C) :
    (T.F g⁻¹).map ((T.invCompIso g).hom.app X) = (T.compInvIso g).hom.app ((T.F g⁻¹).obj X) := by
  apply (T.F g).map_injective
  have h := (T.invCompIso g).hom.naturality ((T.invCompIso g).hom.app X)
  rw [map_compInvIso]
  exact (cancel_mono ((T.invCompIso g).hom.app X)).1 h

/-- Acting by a product and its inverse is acting by both factors and their inverses. -/
theorem invCompIso_mul (g h : G) (X : C) :
    (T.F g).map ((T.invCompIso h).hom.app ((T.F g⁻¹).obj X)) ≫ (T.invCompIso g).hom.app X =
      (T.γ g h).hom.app _ ≫ (T.F (g * h)).map
        ((T.γ h⁻¹ g⁻¹ ≪≫ T.congrIso (mul_inv_rev g h).symm).hom.app X) ≫
          (T.invCompIso (g * h)).hom.app X := by
  have h₁ := T.assoc h h⁻¹ g⁻¹ X
  have h₂ := T.assoc g h (h⁻¹ * g⁻¹) X
  have h₃ := (T.γ g h).hom.naturality ((T.γ h⁻¹ g⁻¹).hom.app X)
  have h₄ := T.unitIso_hom_app_F g⁻¹ X
  rw [T.γ_congr (mul_inv_cancel h) rfl X] at h₁
  have h₅ := congrArg (T.F g).map h₁
  simp only [Functor.map_comp, eqToHom_map] at h₅
  simp only [Functor.comp_map, Functor.comp_obj] at h₃
  have h₆ := T.γ_congr rfl (show g⁻¹ = h * (h⁻¹ * g⁻¹) by simp) X (g := g)
  have h₇ := T.γ_congr rfl (mul_inv_rev g h) X (g := g * h)
  simp only [invCompIso, Iso.trans_hom, NatTrans.comp_app, congrIso_hom_app, Functor.map_comp,
    Category.assoc, Functor.comp_obj, Functor.id_obj, eqToHom_map, h₄]
  rw [← reassoc_of% h₃, h₆, h₇]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h₂]
  have h₈ := congrArg (· ≫ eqToHom (congrArg (fun m => (T.F g).obj ((T.F m).obj X))
    (mul_assoc h h⁻¹ g⁻¹)) ≫ (T.γ g (h * (h⁻¹ * g⁻¹))).hom.app X ≫
      eqToHom (congrArg (fun m => (T.F m).obj X) (by simp : g * (h * (h⁻¹ * g⁻¹)) = 1)) ≫
        T.unitIso.hom.app X) h₅
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h₈ ⊢
  exact h₈

end TensorCat.GroupAction

end

namespace DefectTQFT

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] {γ : Grading G C} {g : G}

namespace GCentre

/-- The morphisms `Γ` are natural in the object of the category. -/
theorem preBraiding_naturality_right {U X Y : C} (hU : γ.component g U)
    (hX : γ.component g X) (hY : γ.component g Y) (f : X ⟶ Y) (A : γ.GCentre) :
    A.1 ◁ f ≫ preBraiding hU hY A = preBraiding hU hX A ≫ f ▷ _ := by
  have h := A.2.naturality (tensor_dual_mem hU hX) (tensor_dual_mem hU hY) (f ▷ (Uᘁ : C))
  calc
    _ = A.1 ◁ ((ρ_ X).inv ≫ (f ▷ 𝟙_ C ≫ Y ◁ rcoev U)) ⊗≫
        (A.2.β _ (tensor_dual_mem hU hY)).hom ▷ U ⊗≫ 𝟙 _ := by
      simp only [preBraiding]
      monoidal
    _ = A.1 ◁ ((ρ_ X).inv ≫ X ◁ rcoev U) ⊗≫
        (A.1 ◁ f ▷ (Uᘁ : C) ≫ (A.2.β _ (tensor_dual_mem hU hY)).hom) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [h]
      simp only [preBraiding]
      monoidal

namespace CrossingFunctor

variable {V : DimensionedObject γ g} (Φ : CrossingFunctor γ V) {X : C} (hX : γ.component g X)

theorem braiding_naturality_right {Y : C} (hY : γ.component g Y) (f : X ⟶ Y) (A : γ.GCentre) :
    A.1 ◁ f ≫ (Φ.braiding hY A).hom = (Φ.braiding hX A).hom ≫ f ▷ (Φ.functor.obj A).1 := by
  change A.1 ◁ f ≫ preBraiding V.2.1 hY A ≫ Y ◁ Φ.proj A =
    (preBraiding V.2.1 hX A ≫ X ◁ Φ.proj A) ≫ f ▷ (Φ.functor.obj A).1
  rw [← Category.assoc, preBraiding_naturality_right V.2.1 hX hY f A, Category.assoc,
    Category.assoc, whisker_exchange]

/-- The projection to the image absorbs the idempotent. -/
theorem transition_proj (A : γ.GCentre) :
    transition V.2.1 V.2.1 V.2.2 A ≫ Φ.proj A = Φ.proj A := by
  rw [← Φ.proj_incl, Category.assoc, Φ.incl_proj, Category.comp_id]

theorem braiding_naturality_left {A B : γ.GCentre} (f : A ⟶ B) :
    f.f ▷ X ≫ (Φ.braiding hX B).hom = (Φ.braiding hX A).hom ≫ X ◁ (Φ.functor.map f).f := by
  change f.f ▷ X ≫ preBraiding V.2.1 hX B ≫ X ◁ Φ.proj B =
    (preBraiding V.2.1 hX A ≫ X ◁ Φ.proj A) ≫ X ◁ (Φ.functor.map f).f
  rw [← Category.assoc, preBraiding_naturality, Category.assoc, Category.assoc, Φ.map_eq,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc (Φ.proj A), Φ.proj_incl, ← Category.assoc,
    ← transition_naturality V.2.1 V.2.1 V.2.2 f, Category.assoc, Φ.transition_proj]

/-- The isomorphisms `Γ` at two objects differ by the transition. -/
theorem braiding_connecting {U : DimensionedObject γ g} (Ψ : CrossingFunctor γ U)
    (A : γ.GCentre) :
    (Φ.braiding hX A).hom ≫ X ◁ Ψ.connecting Φ A = (Ψ.braiding hX A).hom := by
  change (preBraiding V.2.1 hX A ≫ X ◁ Φ.proj A) ≫
    X ◁ (Φ.incl A ≫ transition U.2.1 V.2.1 V.2.2 A ≫ Ψ.proj A) =
      preBraiding U.2.1 hX A ≫ X ◁ Ψ.proj A
  have h : preBraiding V.2.1 hX A ≫ X ◁ transition V.2.1 V.2.1 V.2.2 A =
      preBraiding V.2.1 hX A := by
    rw [← unbraid_preBraiding V.2.1 V.2.1 hX V.2.2 A, ← Category.assoc, preBraiding_unbraid,
      Category.id_comp]
  have h' : preBraiding V.2.1 hX A ≫ X ◁ transition U.2.1 V.2.1 V.2.2 A =
      preBraiding U.2.1 hX A := by
    rw [← unbraid_preBraiding U.2.1 V.2.1 hX V.2.2 A, ← Category.assoc, preBraiding_unbraid,
      Category.id_comp]
  calc
    _ = (preBraiding V.2.1 hX A ≫ X ◁ (Φ.proj A ≫ Φ.incl A)) ≫
        X ◁ transition U.2.1 V.2.1 V.2.2 A ≫ X ◁ Ψ.proj A := by simp
    _ = _ := by rw [Φ.proj_incl, h, ← Category.assoc, h']

end CrossingFunctor
end GCentre

open Grading.GCentre Pivotal in
/-- Every object of a fusion graded category is a retract of one that underlies an object of the
centre. -/
theorem _root_.TensorCat.Grading.IsGFusion.exists_retract [Linear k C] [MonoidalLinear k C]
    (hγ : γ.IsGFusion k) {V : C} (hV : γ.component g V) :
    ∃ (B : γ.GCentre) (ι : V ⟶ B.1) (π : B.1 ⟶ V), γ.component g B.1 ∧ ι ≫ π = 𝟙 V := by
  have := hγ.hasFiniteBiproducts
  have h := hγ.isRepresentativeSimples 1
  obtain ⟨u, ⟨e⟩⟩ := hγ.exists_simples_iso_unit
  let S := hγ.simples 1
  let e' : ((S u)ᘁ : C) ≅ 𝟙_ C :=
    rightDualIso (X := S u) inferInstance (exactPairingCongrLeft e)
  let a : ((S u)ᘁ : C) ⊗ V ⊗ S u ≅ V :=
    whiskerRightIso e' _ ≪≫ λ_ _ ≪≫ whiskerLeftIso V e ≪≫ ρ_ V
  open CenterInduction in
  exact ⟨induced h V, a.inv ≫ inj S (duals S) V u, prj S (duals S) V u ≫ a.hom,
    component_induced h hV, by simp⟩

namespace IsGCentreConstruction

variable [Linear k C] [MonoidalLinear k C] {S : BraidedGCrossed k G γ.GCentre}
  (hS : IsGCentreConstruction γ S) {X : C} (hX : γ.component g X)

theorem enhancedBraiding_naturality_right {Y : C} (hY : γ.component g Y) (f : X ⟶ Y)
    (A : γ.GCentre) : A.1 ◁ f ≫ (hS.enhancedBraiding hY A).hom =
      (hS.enhancedBraiding hX A).hom ≫ f ▷ ((S.action.F g⁻¹).obj A).1 := by
  let L := hS.2.2.choose g
  let V := (hS.1 g).some
  change A.1 ◁ f ≫ ((L.system V).braiding hY A).hom ≫ Y ◁ ((L.cone V).inv.app A).f =
    (((L.system V).braiding hX A).hom ≫ X ◁ ((L.cone V).inv.app A).f) ≫ f ▷ _
  rw [← Category.assoc, (L.system V).braiding_naturality_right hX hY f A, Category.assoc,
    Category.assoc, whisker_exchange]

theorem enhancedBraiding_naturality_left {A B : γ.GCentre} (f : A ⟶ B) :
    f.f ▷ X ≫ (hS.enhancedBraiding hX B).hom =
      (hS.enhancedBraiding hX A).hom ≫ X ◁ ((S.action.F g⁻¹).map f).f := by
  let L := hS.2.2.choose g
  let V := (hS.1 g).some
  change f.f ▷ X ≫ ((L.system V).braiding hX B).hom ≫ X ◁ ((L.cone V).inv.app B).f =
    (((L.system V).braiding hX A).hom ≫ X ◁ ((L.cone V).inv.app A).f) ≫ _
  have h : ((L.system V).functor.map f).f ≫ ((L.cone V).inv.app B).f =
      ((L.cone V).inv.app A).f ≫ ((S.action.F g⁻¹).map f).f :=
    congrArg (fun m => m.f) ((L.cone V).inv.naturality f)
  rw [← Category.assoc, (L.system V).braiding_naturality_left hX f, Category.assoc,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h]

/-- On objects of the centre the enhanced braiding is inverse to the braiding of `S`. -/
theorem enhancedBraiding_comp_braiding (B : γ.GCentre) (hB : S.grading.component g B)
    (hB' : γ.component g B.1) (A : γ.GCentre) :
    (hS.enhancedBraiding hB' A).hom ≫ (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
      ((S.action.invCompIso g).hom.app A).f ▷ B.1 = 𝟙 (A.1 ⊗ B.1) := by
  refine Eq.trans ?_ (hS.2.2.choose_spec.2.2 g B hB hB' (hS.1 g).some A)
  change ((_ ≫ _) ≫ _) ≫ _ = _
  simp only [Category.assoc]
  rfl

/-- The inverse of the enhanced braiding, moving the objects of the centre to the left. -/
def inverseBraiding (A : γ.GCentre) : X ⊗ A.1 ≅ ((S.action.F g).obj A).1 ⊗ X :=
  whiskerLeftIso X ((Grading.GCentre.forget γ).mapIso ((S.action.compInvIso g).symm.app A)) ≪≫
    (hS.enhancedBraiding hX ((S.action.F g).obj A)).symm

theorem inverseBraiding_hom (A : γ.GCentre) : (hS.inverseBraiding hX A).hom =
    X ◁ ((S.action.compInvIso g).inv.app A).f ≫
      (hS.enhancedBraiding hX ((S.action.F g).obj A)).inv :=
  rfl

theorem inverseBraiding_naturality_left {Y : C} (hY : γ.component g Y) (f : X ⟶ Y)
    (A : γ.GCentre) : f ▷ A.1 ≫ (hS.inverseBraiding hY A).hom =
      (hS.inverseBraiding hX A).hom ≫ ((S.action.F g).obj A).1 ◁ f := by
  have h := hS.enhancedBraiding_naturality_right hX hY f ((S.action.F g).obj A)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [inverseBraiding_hom, inverseBraiding_hom, Category.assoc, h]
  exact (whisker_exchange_assoc f ((S.action.compInvIso g).inv.app A).f _).symm

theorem inverseBraiding_naturality_right {A B : γ.GCentre} (f : A ⟶ B) :
    X ◁ f.f ≫ (hS.inverseBraiding hX B).hom =
      (hS.inverseBraiding hX A).hom ≫ ((S.action.F g).map f).f ▷ X := by
  have h := hS.enhancedBraiding_naturality_left hX ((S.action.F g).map f)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  have n : f.f ≫ ((S.action.compInvIso g).inv.app B).f =
      ((S.action.compInvIso g).inv.app A).f ≫ ((S.action.F g⁻¹).map ((S.action.F g).map f)).f :=
    congrArg (fun m => m.f) ((S.action.compInvIso g).inv.naturality f)
  have n' := congrArg (X ◁ ·) n
  simp only [MonoidalCategory.whiskerLeft_comp] at n'
  rw [inverseBraiding_hom, inverseBraiding_hom, Category.assoc, h, reassoc_of% n']

/-- On objects of the centre the inverse of the enhanced braiding is the braiding of `S`. -/
theorem inverseBraiding_eq_braiding (B : γ.GCentre) (hB : S.grading.component g B)
    (hB' : γ.component g B.1) (A : γ.GCentre) :
    (hS.inverseBraiding hB' A).hom = (S.braiding g B hB A).hom.f := by
  have h := hS.enhancedBraiding_comp_braiding B hB hB' ((S.action.F g).obj A)
  rw [← Iso.eq_inv_comp, Category.comp_id] at h
  have t : (S.action.F g).map ((S.action.compInvIso g).inv.app A) ≫
      (S.action.invCompIso g).hom.app ((S.action.F g).obj A) = 𝟙 _ := by
    rw [← S.action.map_compInvIso, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact (S.action.F g).map_id _
  have n {A' : γ.GCentre} (i : A ⟶ A') (j : (S.action.F g).obj A' ⟶ (S.action.F g).obj A)
      (h : (S.action.F g).map i ≫ j = 𝟙 _) :
      B ◁ i ≫ (S.braiding g B hB A').hom ≫ j ▷ B = (S.braiding g B hB A).hom := by
    rw [reassoc_of% S.braiding_naturality_right g B hB i, ← comp_whiskerRight, h, id_whiskerRight,
      Category.comp_id]
  exact (congrArg (_ ≫ ·) h.symm).trans (congrArg (fun m => m.f) (n _ _ t))

/-- The inverse of the enhanced braiding of the canonical structure is given by the crossings. -/
theorem inverseBraiding_hom_eq [IsIdempotentComplete C] (hγ : γ.IsGFusion k)
    {cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A}
    (hS : IsGCentreConstruction γ (Grading.Crossing.structure' (k := k) hγ.anchor cr)) {X : C}
    (hX : γ.component g X) (A : γ.GCentre) :
    (hS.inverseBraiding hX A).hom = ((cr g A).e X hX).hom := by
  obtain ⟨B, ι, π, hB, h⟩ := hγ.exists_retract hX
  have key {Y : C} (f : X ⊗ A.1 ⟶ Y) : ι ▷ A.1 ≫ π ▷ A.1 ≫ f = f := by
    rw [← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]
  exact (key _).symm.trans <| (congrArg (ι ▷ A.1 ≫ ·) <|
    (hS.inverseBraiding_naturality_left hB hX π A).trans <|
      (congrArg (· ≫ _ ◁ π) (hS.inverseBraiding_eq_braiding B hB hB A)).trans
        ((cr g A).natural hB hX π).symm).trans (key _)

/-- The enhanced braiding in terms of its inverse. -/
theorem inverseBraiding_comp (A : γ.GCentre) :
    (hS.inverseBraiding hX ((S.action.F g⁻¹).obj A)).hom ≫
      ((S.action.invCompIso g).hom.app A).f ▷ X = (hS.enhancedBraiding hX A).inv := by
  have n {B : γ.GCentre} (i : (S.action.F g⁻¹).obj A ⟶ (S.action.F g⁻¹).obj B) (j : B ⟶ A)
      (hij : i ≫ (S.action.F g⁻¹).map j = 𝟙 _) :
      (X ◁ i.f ≫ (hS.enhancedBraiding hX B).inv) ≫ j.f ▷ X = (hS.enhancedBraiding hX A).inv := by
    have h := hS.enhancedBraiding_naturality_left hX j
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
    have hij' : i.f ≫ ((S.action.F g⁻¹).map j).f = 𝟙 _ := congrArg (fun m => m.f) hij
    rw [Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc, hij',
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine n _ _ ?_
  rw [S.action.map_invCompIso]
  exact (S.action.compInvIso g).inv_hom_id_app _

open Functor.OplaxMonoidal

theorem inverseBraiding_properties [IsSpherical C] (hγ : γ.IsGFusion k) :
    (∀ (V : C) (hV : γ.component 1 V) (A : γ.GCentre),
      (hS.inverseBraiding hV A).hom ≫ (S.action.unitIso.hom.app A).f ▷ V = (A.2.β V hV).inv) ∧
    (∀ g (V : C) (hV : γ.component g V) (A B : γ.GCentre),
      (α_ V A.1 B.1).hom ≫ (hS.inverseBraiding hV (A ⊗ B)).hom ≫ (δ (S.action.F g) A B).f ▷ V ≫
          (α_ ((S.action.F g).obj A).1 ((S.action.F g).obj B).1 V).hom =
        (hS.inverseBraiding hV A).hom ▷ B.1 ≫ (α_ ((S.action.F g).obj A).1 V B.1).hom ≫
          ((S.action.F g).obj A).1 ◁ (hS.inverseBraiding hV B).hom) ∧
    ∀ g h (V W : C) (hV : γ.component g V) (hW : γ.component h W) (A : γ.GCentre),
      (α_ V W A.1).inv ≫ (hS.inverseBraiding (γ.tensor_mem hV hW) A).hom ≫
          ((S.action.γ g h).inv.app A).f ▷ (V ⊗ W) ≫
            (α_ ((S.action.F g).obj ((S.action.F h).obj A)).1 V W).inv =
        V ◁ (hS.inverseBraiding hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
          (hS.inverseBraiding hV ((S.action.F h).obj A)).hom ▷ W := by
  have := hγ.isIdempotentComplete
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  obtain ⟨L₀⟩ := GCentre.nonempty_crossingData hγ.anchor cr hγ.unit_end
  obtain ⟨L⟩ := GCentre.nonempty_crossingData_of_isGCentreConstruction hS
  choose Z hZ hZd using GCentre.exists_isIso_dim hγ
  obtain ⟨hg, e, h1, -, h3, h4, h5, h6⟩ := L₀.isGCentreStructure_of_isGCentreStructure L Z hZ hZd
    hS.2.1 (Grading.Crossing.isGCentreStructure hγ.anchor cr)
  have he g (V : C) (hV : γ.component g V) (A : γ.GCentre) :
      (e g V hV A).hom = (hS.inverseBraiding hV A).hom := by
    obtain ⟨B, ι, π, hB, h⟩ := hγ.exists_retract hV
    have hB' := (hg g B).2 hB
    calc
      _ = ι ▷ A.1 ≫ π ▷ A.1 ≫ (e g V hV A).hom := by rw [← comp_whiskerRight_assoc, h]; simp
      _ = ι ▷ A.1 ≫ π ▷ A.1 ≫ (hS.inverseBraiding hV A).hom := by
        rw [h1 g _ _ hB hV π A, hS.inverseBraiding_naturality_left hB hV π A, ← h3 g B hB' hB A,
          hS.inverseBraiding_eq_braiding B hB' hB A]
      _ = _ := by rw [← comp_whiskerRight_assoc, h]; simp
  simp only [he] at h4 h5 h6
  exact ⟨h4, h5, h6⟩

end IsGCentreConstruction

end DefectTQFT
end
