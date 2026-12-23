/-
Transformations out of homomorphism data composed with the identity.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Composite
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation

/-!
# Transformations out of data composed with the identity

Homomorphism data followed by the identity have the comparisons of the data preceded by identity
1-morphisms, and the cells of the data conjugated by unitors, so a transformation out of the data
gives one out of the composite with the same components.

## Main definitions

* `Canon.SymmetricMonoidalTransformation.compIdData`: that transformation.

## Main results

* `Canon.SymmetricMonoidalTransformation.compIdData_axioms`: it satisfies the four equations.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

section

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategoryData C]

/-- The left unitor of the tensor product in the right factor. -/
theorem compTensorLeft_id (x : C) {a b : C} (f : a ⟶ b) :
    (compTensorLeft x (𝟙 a) f).hom =
      (tensorId x a).hom ▷ tensorHom (𝟙 x) f ≫ (λ_ _).hom ≫
        (tensorIso (Iso.refl (𝟙 x)) (λ_ f).symm).hom := by
  have h : tensor.map₂ (λ_ (𝟙 x ×ₘ f : (x, a) ⟶ (x, b))).hom =
      (tensor.mapComp (𝟙 (x, a)) (𝟙 x ×ₘ f)).hom ≫
        (tensor.mapId (x, a)).hom ▷ tensor.map (𝟙 x ×ₘ f) ≫ (λ_ _).hom :=
    tensor.map₂_left_unitor _
  change (tensor.mapComp (𝟙 (x, a)) (𝟙 x ×ₘ f)).inv ≫
      tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ 𝟙 (𝟙 a ≫ f)) =
    (tensor.mapId (x, a)).hom ▷ tensor.map (𝟙 x ×ₘ f) ≫ (λ_ _).hom ≫
      tensor.map₂ (𝟙 (𝟙 x) ×ₘ (λ_ f).inv)
  rw [Iso.inv_comp_eq, ← reassoc_of% h, ← tensor.map₂_comp]
  congr 1
  apply Prod.ext <;> simp

/-- The left unitor of the tensor product in the left factor. -/
theorem compTensorRight_id {a b : C} (f : a ⟶ b) (x : C) :
    (compTensorRight (𝟙 a) f x).hom =
      (tensorId a x).hom ▷ tensorHom f (𝟙 x) ≫ (λ_ _).hom ≫
        (tensorIso (λ_ f).symm (Iso.refl (𝟙 x))).hom := by
  have h : tensor.map₂ (λ_ (f ×ₘ 𝟙 x : (a, x) ⟶ (b, x))).hom =
      (tensor.mapComp (𝟙 (a, x)) (f ×ₘ 𝟙 x)).hom ≫
        (tensor.mapId (a, x)).hom ▷ tensor.map (f ×ₘ 𝟙 x) ≫ (λ_ _).hom :=
    tensor.map₂_left_unitor _
  change (tensor.mapComp (𝟙 (a, x)) (f ×ₘ 𝟙 x)).inv ≫
      tensor.map₂ (𝟙 (𝟙 a ≫ f) ×ₘ (λ_ (𝟙 x)).hom) =
    (tensor.mapId (a, x)).hom ▷ tensor.map (f ×ₘ 𝟙 x) ≫ (λ_ _).hom ≫
      tensor.map₂ ((λ_ f).inv ×ₘ 𝟙 (𝟙 x))
  rw [Iso.inv_comp_eq, ← reassoc_of% h, ← tensor.map₂_comp]
  congr 1
  apply Prod.ext <;> simp

omit [SymmetricMonoidalBicategoryData C] in
/-- Compatibility along cells equal to the given ones. -/
theorem BicatSquare.IsCompatible.congr_cells {a a' b b' : C} {u u' : a ⟶ b} {v v' : a' ⟶ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u' v' f g}
    {p p₁ : u ≅ u'} {q q₁ : v ≅ v'} (h : IsCompatible s t p q) (hp : p.hom = p₁.hom)
    (hq : q.hom = q₁.hom) : IsCompatible s t p₁ q₁ := by
  cases Iso.ext hp; cases Iso.ext hq; exact h

omit [SymmetricMonoidalBicategoryData C] in
/-- A compatibility carried along changes of both squares. -/
theorem BicatSquare.IsCompatible.transfer {a a' b b' : C} {u₀ u u₁ u' : a ⟶ b}
    {v₀ v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} {s : BicatSquare u₀ v₀ f g}
    {s' : BicatSquare u v₀ f g} {t : BicatSquare u₁ v f g} {t' : BicatSquare u' v f g}
    {p : u₀ ≅ u} {q : v₀ ≅ v₀} {ω : u₀ ≅ u₁} {ωK : v₀ ≅ v} {p' : u₁ ≅ u'} {q' : v ≅ v}
    {ω' : u ≅ u'} (hL : IsCompatible s s' p q) (h : IsCompatible s t ω ωK)
    (hR : IsCompatible t t' p' q') (hω : ω'.hom = (p.symm ≪≫ ω ≪≫ p').hom)
    (hq : q.symm.hom ≫ ωK.hom ≫ q'.hom = ωK.hom) : IsCompatible s' t' ω' ωK :=
  (hL.symm.trans (h.trans hR)).congr_cells hω.symm hq

omit [SymmetricMonoidalBicategoryData C] in
/-- The associativity cell composed with identity cells is conjugated by unitors. -/
theorem assocConj_eq {P₀ P₁ P₃ S₂ R' R : C} {a : P₀ ⟶ P₁} {x₀ : P₁ ⟶ P₁} {x x₁ : P₁ ⟶ P₃}
    {c : P₃ ⟶ R} {u₀ : P₀ ⟶ P₀} {u u₁ : P₀ ⟶ S₂} {d : S₂ ⟶ R'} {h : R' ⟶ R}
    {tl : x₀ ≅ 𝟙 P₁} {tr : u₀ ≅ 𝟙 P₀} {lx : x ≅ x₁} {lu : u ≅ u₁} {T₂ : x₀ ≫ x ≅ x₁}
    {T₁ : u₀ ≫ u ≅ u₁} (h₂ : T₂.hom = tl.hom ▷ x ≫ (λ_ x).hom ≫ lx.hom)
    (h₁ : T₁.hom = tr.hom ▷ u ≫ (λ_ u).hom ≫ lu.hom)
    (Jx : x ≅ x) (hx : Jx.hom = 𝟙 x) (Ju : u ≅ u) (hu : Ju.hom = 𝟙 u)
    (ω : a ≫ x ≫ c ≅ u ≫ d ≫ h) :
    (whiskerLeftIso a (whiskerRightIso T₂.symm (𝟙 P₃ ≫ c) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso x₀ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso Jx (𝟙 P₃) ≪≫ (ρ_ x ≪≫ (λ_ x).symm)) c ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerLeftIso a (whiskerRightIso tl _ ≪≫ λ_ _) ≪≫ ρ_ a ≪≫ (λ_ a).symm ≪≫
        (λ_ _).symm ≪≫ whiskerRightIso tr.symm _) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u₀ (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 P₀)
          ((Iso.refl _ ≪≫ whiskerLeftIso a (Iso.refl (x ≫ c))).symm ≪≫ ω ≪≫
            (Iso.refl _ ≪≫ whiskerLeftIso u (Iso.refl (d ≫ h)))) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso Ju (𝟙 S₂) ≪≫ (ρ_ u ≪≫ (λ_ u).symm)).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso u (α_ (𝟙 S₂) d h).symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso T₁ _).hom =
    ((whiskerRightIso (Iso.refl a) _ ≪≫ whiskerLeftIso a (whiskerRightIso lx _ ≪≫
          whiskerLeftIso x₁ (λ_ c).symm)).symm ≪≫ ω ≪≫
      (whiskerRightIso lu _ ≪≫ whiskerLeftIso u₁ (whiskerRightIso (λ_ d).symm _ ≪≫
        whiskerLeftIso (𝟙 S₂ ≫ d) (Iso.refl h)))).hom := by
  have ht : T₂.inv = lx.inv ≫ (λ_ x).inv ≫ tl.inv ▷ x := by
    rw [← cancel_epi T₂.hom, T₂.hom_inv_id, h₂]
    simp
  have hJ : Ju.inv = 𝟙 u := by rw [← cancel_epi Ju.hom, Ju.hom_inv_id, hu]; simp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    ht, h₁, hx, hJ, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  refine Eq.trans (b := 𝟙 (a ≫ x₁ ≫ 𝟙 P₃ ≫ c) ⊗≫ a ◁ lx.inv ▷ (𝟙 P₃ ≫ c) ⊗≫
      a ◁ (tl.inv ≫ tl.hom) ▷ (x ≫ c) ⊗≫
      (tr.inv ▷ (a ≫ x ≫ c) ≫ u₀ ◁ ω.hom ≫ tr.hom ▷ (u ≫ d ≫ h)) ⊗≫
      lu.hom ▷ ((𝟙 S₂ ≫ d) ≫ h) ⊗≫ 𝟙 (u₁ ≫ (𝟙 S₂ ≫ d) ≫ h)) ?_ ?_
  · bicategory
  rw [Iso.inv_hom_id, whisker_exchange, inv_hom_whiskerRight_assoc]
  bicategory

omit [SymmetricMonoidalBicategoryData C] in
/-- The left unit cell composed with identity cells is conjugated by unitors. -/
theorem leftUnitConj_eq {P₀ S R' R : C} {u₀ : P₀ ⟶ P₀} {u u₁ : P₀ ⟶ S} {d : S ⟶ R'} {h : R' ⟶ R}
    {l : P₀ ⟶ R} {tr : u₀ ≅ 𝟙 P₀} {lu : u ≅ u₁} {T₁ : u₀ ≫ u ≅ u₁}
    (h₁ : T₁.hom = tr.hom ▷ u ≫ (λ_ u).hom ≫ lu.hom) (Ju : u ≅ u) (hu : Ju.hom = 𝟙 u)
    (γ : u ≫ d ≫ h ≅ l) :
    (whiskerRightIso T₁.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u₀ (whiskerLeftIso u (α_ (𝟙 S) d h) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso Ju (𝟙 S) ≪≫ (ρ_ u ≪≫ (λ_ u).symm)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 P₀) ((Iso.refl _ ≪≫ whiskerLeftIso u (Iso.refl (d ≫ h))).symm ≪≫ γ)) ≪≫
      (whiskerRightIso tr _ ≪≫ λ_ _ ≪≫ λ_ _)).hom =
    ((whiskerRightIso lu _ ≪≫ whiskerLeftIso u₁ (whiskerRightIso (λ_ d).symm h ≪≫
      whiskerLeftIso (𝟙 S ≫ d) (Iso.refl h))).symm ≪≫ γ ≪≫ Iso.refl l).hom := by
  have ht : T₁.inv = lu.inv ≫ (λ_ u).inv ≫ tr.inv ▷ u := by
    rw [← cancel_epi T₁.hom, T₁.hom_inv_id, h₁]
    simp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    ht, hu, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  refine Eq.trans (b := 𝟙 (u₁ ≫ (𝟙 S ≫ d) ≫ h) ⊗≫ lu.inv ▷ ((𝟙 S ≫ d) ≫ h) ⊗≫
      (tr.inv ▷ (u ≫ d ≫ h) ≫ u₀ ◁ γ.hom ≫ tr.hom ▷ l) ⊗≫ 𝟙 l) ?_ ?_
  · bicategory
  rw [whisker_exchange, inv_hom_whiskerRight_assoc]
  bicategory

omit [SymmetricMonoidalBicategoryData C] in
/-- The right unit cell composed with identity cells is conjugated by unitors. -/
theorem rightUnitConj_eq {Q P₁ P₃ R : C} {r : Q ⟶ P₁} {x₀ : P₁ ⟶ P₁} {x x₁ : P₁ ⟶ P₃}
    {c : P₃ ⟶ R} {k : Q ⟶ R} {tl : x₀ ≅ 𝟙 P₁} {lx : x ≅ x₁} {T₂ : x₀ ≫ x ≅ x₁}
    (h₂ : T₂.hom = tl.hom ▷ x ≫ (λ_ x).hom ≫ lx.hom) (Jx : x ≅ x) (hx : Jx.hom = 𝟙 x)
    (δ : k ≅ r ≫ x ≫ c) :
    (δ ≪≫ (Iso.refl _ ≪≫ whiskerLeftIso r (Iso.refl (x ≫ c))) ≪≫
      whiskerRightIso ((ρ_ r).symm ≪≫ whiskerLeftIso r ((ρ_ (𝟙 P₁)).symm ≪≫
        whiskerRightIso tl.symm _)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso r (α_ _ _ _ ≪≫
        whiskerLeftIso x₀ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso Jx (𝟙 P₃) ≪≫ (ρ_ x ≪≫ (λ_ x).symm)).symm c ≪≫
          α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso T₂ (𝟙 P₃ ≫ c))).hom =
    ((Iso.refl k).symm ≪≫ δ ≪≫ (whiskerRightIso (Iso.refl r) _ ≪≫ whiskerLeftIso r (whiskerRightIso lx _ ≪≫
      whiskerLeftIso x₁ (λ_ c).symm))).hom := by
  have hJ : Jx.inv = 𝟙 x := by rw [← cancel_epi Jx.hom, Jx.hom_inv_id, hx]; simp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    h₂, hJ, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  refine Eq.trans (b := 𝟙 k ⊗≫ δ.hom ⊗≫ r ◁ (tl.inv ≫ tl.hom) ▷ (x ≫ c) ⊗≫
      r ◁ lx.hom ▷ c ⊗≫ 𝟙 (r ≫ x₁ ≫ 𝟙 P₃ ≫ c)) ?_ ?_
  · bicategory
  rw [Iso.inv_hom_id]
  bicategory

omit [SymmetricMonoidalBicategoryData C] in
/-- The modification law of cells changed by unitors at their sources. -/
theorem tensorCell_natural_transfer {X X' Y Y' Y₁ Y₁' Z Z' : C} {χ : X ⟶ Y} {χ' : X' ⟶ Y'}
    {κ : Z ⟶ Y₁} {κ' : Z' ⟶ Y₁'} {F : X ⟶ X'} {G : Y ⟶ Y'} {P : X ⟶ Z} {P' : X' ⟶ Z'}
    {Q : Z ⟶ Z'} {A : Y ⟶ Y₁} {A' : Y' ⟶ Y₁'} {G₁ : Y₁ ⟶ Y₁'} {s : BicatSquare P P' F Q}
    {κn : BicatSquare κ κ' Q G₁} {n : BicatSquare χ χ' F G} {nθ : BicatSquare A A' G G₁}
    {m : BicatSquare χ κ P A} {m' : BicatSquare χ' κ' P' A'}
    {n' : BicatSquare (𝟙 X ≫ χ) (𝟙 X' ≫ χ') F G}
    (h : BicatSquare.IsCompatible (BicatSquare.paste s κn) (BicatSquare.paste n nθ) m m')
    (hn : n'.hom = (whiskerLeftIso _ (λ_ χ') ≪≫ n ≪≫ whiskerRightIso (λ_ χ).symm _).hom) :
    BicatSquare.IsCompatible (BicatSquare.paste s κn) (BicatSquare.paste n' nθ)
      (BicatSquare.changeEnds (λ_ χ).symm (Iso.refl κ) m)
      (BicatSquare.changeEnds (λ_ χ').symm (Iso.refl κ') m') := by
  simp only [BicatSquare.IsCompatible] at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_symm, Iso.refl_hom, whiskerLeft_id, Category.id_comp, hn] at h ⊢
  refine Eq.trans (b := 𝟙 _ ⊗≫ (F ◁ m'.hom ≫ (α_ F χ' A').inv ≫ n.hom ▷ A' ≫ (α_ χ G A').hom ≫
      χ ◁ nθ.hom ≫ (α_ χ A G₁).inv) ⊗≫ 𝟙 (((𝟙 X ≫ χ) ≫ A) ≫ G₁)) ?_ ?_
  · bicategory
  rw [h]
  bicategory

end

namespace SymmetricMonoidalTransformation

open SymmetricMonoidalHomomorphismData BicatSquare

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C}

variable (H) in
/-- Homomorphism data followed by the identity. -/
noncomputable abbrev compId : SymmetricMonoidalHomomorphismData B C :=
  H.toSymmetricMonoidalHomomorphismData.comp (SymmetricMonoidalHomomorphism.idData C)

/-- `ω` of data followed by the identity is `ω` conjugated by unitors. -/
theorem compId_associativityCell (a b c : B) :
    ((compId H).associativityCell a b c).hom =
      ((whiskerRightIso (Iso.refl _) _ ≪≫ whiskerLeftIso _ (whiskerRightIso (tensorIso (Iso.refl
          (𝟙 (H.obj a))) (λ_ (H.tensorComparison b c).hom).symm) _ ≪≫
          whiskerLeftIso _ (λ_ (H.tensorComparison a (tensorObj b c)).hom).symm)).symm ≪≫
        H.associativityCell a b c ≪≫
        (whiskerRightIso (tensorIso (λ_ (H.tensorComparison a b).hom).symm
          (Iso.refl (𝟙 (H.obj c)))) _ ≪≫ whiskerLeftIso _
          (whiskerRightIso (λ_ (H.tensorComparison (tensorObj a b) c).hom).symm _ ≪≫
            whiskerLeftIso _ (Iso.refl _)))).hom := by
  exact assocConj_eq (compTensorLeft_id (H.obj a) (H.tensorComparison b c).hom)
    (compTensorRight_id (H.tensorComparison a b).hom (H.obj c))
    (tensorIso (Iso.refl _).symm (Iso.refl _)) (tensor.map₂_id _)
    (tensorIso (Iso.refl _) (Iso.refl _).symm) (tensor.map₂_id _) (H.associativityCell a b c)

/-- `γ` of data followed by the identity is `γ` conjugated by unitors. -/
theorem compId_leftUnitCell (a : B) :
    ((compId H).leftUnitCell a).hom =
      ((whiskerRightIso (tensorIso (λ_ H.unitComparison.hom).symm (Iso.refl (𝟙 (H.obj a)))) _ ≪≫
          whiskerLeftIso _ (whiskerRightIso (λ_ (H.tensorComparison unit a).hom).symm _ ≪≫
            whiskerLeftIso _ (Iso.refl _))).symm ≪≫
        H.leftUnitCell a ≪≫ Iso.refl _).hom := by
  exact leftUnitConj_eq (compTensorRight_id H.unitComparison.hom (H.obj a))
    (tensorIso (Iso.refl _) (Iso.refl _).symm) (tensor.map₂_id _) (H.leftUnitCell a)

/-- `δ` of data followed by the identity is `δ` conjugated by unitors. -/
theorem compId_rightUnitCell (a : B) :
    ((compId H).rightUnitCell a).hom =
      ((Iso.refl _).symm ≪≫ H.rightUnitCell a ≪≫ (whiskerRightIso (Iso.refl _) _ ≪≫ whiskerLeftIso _ (whiskerRightIso
          (tensorIso (Iso.refl (𝟙 (H.obj a))) (λ_ H.unitComparison.hom).symm) _ ≪≫
          whiskerLeftIso _ (λ_ (H.tensorComparison a unit).hom).symm))).hom := by
  exact rightUnitConj_eq (compTensorLeft_id (H.obj a) H.unitComparison.hom)
    (tensorIso (Iso.refl _).symm (Iso.refl _)) (tensor.map₂_id _) (H.rightUnitCell a)

/-- `u` of data followed by the identity is `u` conjugated by unitors. -/
theorem compId_braidingCell (a b : B) :
    ((compId H).braidingCell a b).hom =
      ((whiskerRightIso (λ_ (H.tensorComparison a b).hom).symm _ ≪≫
          whiskerLeftIso _ (Iso.refl _)).symm ≪≫ H.braidingCell a b ≪≫
        (whiskerRightIso (Iso.refl _) _ ≪≫
          whiskerLeftIso _ (λ_ (H.tensorComparison b a).hom).symm)).hom := by
  change (α_ _ _ _).hom ≫ 𝟙 _ ◁ (𝟙 _ ≫ (H.braidingCell a b).hom ≫ 𝟙 _) ≫ (α_ _ _ _).inv ≫
    ((λ_ _).hom ≫ (ρ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom = _
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv]
  bicategory

/-- The squares of `χ` of data followed by the identity are conjugated by unitors. -/
theorem compId_tensorComparisonNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    ((compId H).tensorComparisonNat f g).hom =
      ((whiskerLeftIso _ (λ_ (H.tensorComparison a' b').hom)) ≪≫ H.tensorComparisonNat f g ≪≫
        whiskerRightIso (λ_ (H.tensorComparison a b).hom).symm _).hom := by
  change (α_ _ _ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom ≫
    𝟙 _ ◁ (𝟙 _ ≫ (H.tensorComparisonNat f g).hom ≫ 𝟙 _) ≫ (α_ _ _ _).inv = _
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

variable (θ : SymmetricMonoidalTransformation H K)

/-- A transformation, read out of the data followed by the identity. -/
noncomputable def compIdData :
    SymmetricMonoidalTransformationData (compId H) K.toSymmetricMonoidalHomomorphismData where
  app a := θ.app a
  naturality f := θ.naturality f
  naturality_naturality η := θ.naturality_naturality η
  naturality_id a := by
    have e := θ.naturality_id a
    change _ = ((H.mapId a).hom ≫ 𝟙 _) ▷ _ ≫ _
    rw [Category.comp_id]
    exact e
  naturality_comp f g := by
    have e := θ.naturality_comp f g
    change _ = ((H.mapComp f g).hom ≫ 𝟙 _) ▷ _ ≫ _
    rw [Category.comp_id]
    exact e
  tensorCell a b :=
    BicatSquare.changeEnds (λ_ (H.tensorComparison a b).hom).symm (Iso.refl _) (θ.tensorCell a b)
  unitCell := whiskerRightIso (λ_ H.unitComparison.hom) _ ≪≫ θ.unitCell
  tensorCell_natural {a a' b b'} f g :=
    tensorCell_natural_transfer (θ.tensorCell_natural f g) (compId_tensorComparisonNat f g)

/-- The transferred cell is compatible with the given one. -/
theorem isCompatible_tensorCell_compIdData (a b : B) :
    IsCompatible (θ.tensorCell a b) ((compIdData θ).tensorCell a b)
      (λ_ (H.tensorComparison a b).hom).symm (Iso.refl _) :=
  isCompatible_changeEnds _ _ _

/-- The transferred unit square is compatible with the given one. -/
theorem isCompatible_unitSquare_compIdData :
    IsCompatible θ.unitSquare (compIdData θ).unitSquare (λ_ H.unitComparison.hom).symm
      (Iso.refl _) := by
  simp [IsCompatible, compIdData]
  exact Category.id_comp _

/-- The transferred transformation satisfies the four equations. -/
theorem compIdData_axioms :
    (∀ a b c, (compIdData θ).MBTA1 a b c) ∧ (∀ a, (compIdData θ).MBTA2 a) ∧
      (∀ a, (compIdData θ).MBTA3 a) ∧ ∀ a b, (compIdData θ).BTA1 a b := by
  have cT := isCompatible_tensorCell_compIdData θ
  have cU := isCompatible_unitSquare_compIdData θ
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · have hL := (isCompatible_refl (associatorNat (θ.app a) (θ.app b) (θ.app c))).paste
      (((isCompatible_refl (BicatSquare.id (θ.app a))).tensor (cT b c)).paste
        (cT a (tensorObj b c)))
    have hR := ((cT a b).tensor (isCompatible_refl (BicatSquare.id (θ.app c)))).paste
      ((cT (tensorObj a b) c).paste
        (isCompatible_refl (θ.naturality (associator a b c).hom).symm))
    exact IsCompatible.transfer hL (θ.mbta1 a b c) hR
      (compId_associativityCell (H := H) a b c) (by simp [tensorIso_refl])
  · have hL := (cU.tensor (isCompatible_refl (BicatSquare.id (θ.app a)))).paste
      ((cT unit a).paste (isCompatible_refl (θ.naturality (leftUnitor a).hom).symm))
    exact IsCompatible.transfer hL (θ.mbta2 a) (isCompatible_refl _)
      (compId_leftUnitCell (H := H) a) (by simp [tensorIso_refl])
  · have hR := (isCompatible_refl (rightUnitorNat (θ.app a))).paste
      (((isCompatible_refl (BicatSquare.id (θ.app a))).tensor cU).paste (cT a unit))
    exact IsCompatible.transfer (isCompatible_refl _) (θ.mbta3 a) hR
      (compId_rightUnitCell (H := H) a) (by simp [tensorIso_refl])
  · have hL := (cT a b).paste (isCompatible_refl (θ.naturality (braiding a b)).symm)
    have hR := (isCompatible_refl (braidingNat (θ.app a) (θ.app b))).paste (cT b a)
    exact IsCompatible.transfer hL (θ.bta1 a b) hR (compId_braidingCell (H := H) a b) (by simp)

end SymmetricMonoidalTransformation

end Canon
