/-
The braiding cell of a symmetric monoidal homomorphism at an exchanged pair, and the splittings
of the comparison of a pseudofunctor at a composite of three 1-cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# Exchanged braiding cells

* `SymmetricMonoidalHomomorphism.u_eq_exchanged`: by (SHA1) and the symmetry condition of the
  source, the braiding cell `u` at `(X, Y)` is determined by the one at `(Y, X)` and the two
  syllepses.
* `Pseudofunctor.mapComp₃_inv_split`, `Pseudofunctor.mapComp₃_hom_split`: `F(p ≫ q ≫ r)` may be
  split through `(p ≫ q) ≫ r` as well.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace Pseudofunctor

/-- A pseudofunctor preserves a zigzag identity of two invertible 2-cells. -/
theorem leftZigzag_mapIso (F : B ⥤ᵖ C) {p q : B} {c1 : p ⟶ q} {c2 : q ⟶ p}
    (E : c1 ≫ c2 ≅ 𝟙 p) (E' : c2 ≫ c1 ≅ 𝟙 q)
    (hE : leftZigzag E.inv E'.hom = (λ_ _).hom ≫ (ρ_ _).inv) :
    leftZigzag ((F.mapComp c1 c2).symm ≪≫ F.map₂Iso E ≪≫ F.mapId p).inv
      ((F.mapComp c2 c1).symm ≪≫ F.map₂Iso E' ≪≫ F.mapId q).hom = (λ_ _).hom ≫ (ρ_ _).inv := by
  have := congrArg F.map₂ hE
  simp [leftZigzag, bicategoricalComp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_left_unitor] at this ⊢
  rw [← cancel_epi ((F.mapId p).hom ▷ F.map c1), hom_inv_whiskerRight_assoc]
  have h₂ := congrArg (· ≫ (F.mapComp c1 (𝟙 q)).hom ≫ F.map c1 ◁ (F.mapId q).hom) this
  have hρ : F.map₂ (ρ_ c1).inv ≫ (F.mapComp c1 (𝟙 q)).hom ≫ F.map c1 ◁ (F.mapId q).hom =
      (ρ_ (F.map c1)).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ c1).hom), PrelaxFunctor.map₂_hom_inv_assoc]
    simp [Pseudofunctor.map₂_right_unitor]
  simpa [hρ] using h₂

variable {F : B ⥤ᵖ C}

/-- Splitting `F(p ≫ q ≫ r)` backwards through `(p ≫ q) ≫ r`. -/
theorem mapComp₃_inv_split {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {y : a ⟶ d}
    (e : f ≫ g ≫ h ≅ y) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp f g).symm (F.map h) ≪≫ (F.mapComp _ _).symm ≪≫
      F.map₂Iso (α_ _ _ _ ≪≫ e) = (F.mapComp₃ f g h).symm ≪≫ F.map₂Iso e := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator, Pseudofunctor.mapComp₃, Iso.trans_inv,
    whiskerLeftIso_inv, Category.assoc]
  simp

/-- `mapComp₃_inv_split`, followed by a further isomorphism. -/
theorem mapComp₃_inv_split_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {y : a ⟶ d}
    (e : f ≫ g ≫ h ≅ y) {z : F.obj a ⟶ F.obj d} (t : F.map y ≅ z) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp f g).symm (F.map h) ≪≫ (F.mapComp _ _).symm ≪≫
      F.map₂Iso (α_ _ _ _ ≪≫ e) ≪≫ t = (F.mapComp₃ f g h).symm ≪≫ F.map₂Iso e ≪≫ t := by
  have := congrArg (· ≪≫ t) (mapComp₃_inv_split f g h e)
  simpa only [Iso.trans_assoc] using this

/-- Splitting `F(p ≫ q ≫ r)` forwards through `(p ≫ q) ≫ r`. -/
theorem mapComp₃_hom_split {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {y : a ⟶ d}
    (e : y ≅ f ≫ g ≫ h) :
    F.map₂Iso (e ≪≫ (α_ _ _ _).symm) ≪≫ F.mapComp _ _ ≪≫
      whiskerRightIso (F.mapComp f g) (F.map h) ≪≫
      α_ _ _ _ = F.map₂Iso e ≪≫ F.mapComp₃ f g h := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.mapComp₃, whiskerLeftIso_hom, Category.assoc]
  congr 1
  rw [← cancel_epi (F.map₂ (α_ f g h).hom), PrelaxFunctor.map₂_hom_inv_assoc,
    Pseudofunctor.map₂_associator]
  simp

end Pseudofunctor

namespace Bicategory

/-- A square satisfying the shape of (SHA1) with its exchange is recovered from that exchange. -/
theorem exchangedSquare_eq {s t p q : C} {b1 : s ⟶ t} {b2 : t ⟶ s} {κ1 : s ⟶ p} {κ2 : t ⟶ q}
    {c1 : p ⟶ q} {c2 : q ⟶ p} (ε'' : b1 ≫ b2 ≅ 𝟙 s) (E : c1 ≫ c2 ≅ 𝟙 p) (E' : c2 ≫ c1 ≅ 𝟙 q)
    (v1 : b1 ≫ κ2 ≅ κ1 ≫ c1) (v2 : b2 ≫ κ1 ≅ κ2 ≫ c2)
    (hK : ε''.hom ▷ κ1 ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ b1 ◁ v2.hom ≫ (α_ _ _ _).inv ≫
      v1.hom ▷ c2 ≫ (α_ _ _ _).hom ≫ κ1 ◁ E.hom ≫ (ρ_ _).hom)
    (hE : leftZigzag E.inv E'.hom = (λ_ _).hom ≫ (ρ_ _).inv) :
    (whiskerLeftIso b1 ((ρ_ κ2).symm ≪≫ whiskerLeftIso κ2 E'.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso v2.symm c1) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso ε'' κ1 ≪≫ λ_ κ1) c1) = v1 := by
  have hz : c1 ◁ E'.inv ≫ (α_ _ _ _).inv ≫ E.hom ▷ c1 = (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi ((λ_ c1).hom ≫ (ρ_ c1).inv), Category.assoc]
    conv_lhs => rw [← Category.assoc, ← hE]
    simp [leftZigzag, bicategoricalComp]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [hK]
  refine Eq.trans (b := 𝟙 _ ⊗≫ b1 ◁ κ2 ◁ E'.inv ⊗≫ b1 ◁ (v2.inv ≫ v2.hom) ▷ c1 ⊗≫
      v1.hom ▷ (c2 ≫ c1) ⊗≫ κ1 ◁ E.hom ▷ c1 ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [Iso.inv_hom_id]
  refine Eq.trans (b := 𝟙 _ ⊗≫ ((b1 ≫ κ2) ◁ E'.inv ≫ v1.hom ▷ (c2 ≫ c1)) ⊗≫
      κ1 ◁ E.hom ▷ c1 ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ v1.hom ⊗≫
      κ1 ◁ (c1 ◁ E'.inv ≫ (α_ _ _ _).inv ≫ E.hom ▷ c1) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hz]
  bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The braiding cell at `(X, Y)` is the inverse of the one at `(Y, X)`, carried back along the
syllepses of the source and of the target. -/
theorem SymmetricMonoidalHomomorphism.u_eq_exchanged (K : SymmetricMonoidalHomomorphism M M')
    (X Y : M.carrier) :
    whiskerLeftIso (M'.symmetric.braiding.bApp (K.obj X) (K.obj Y))
      ((ρ_ (K.χ.hom.app (Y, X))).symm ≪≫ whiskerLeftIso _
        ((K.mapComp _ _).symm ≪≫ K.map₂Iso (M.symmetric.syllepsis.fullTwistIso Y X) ≪≫
          K.mapId _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (K.u Y X).symm _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫
      whiskerRightIso (M'.symmetric.syllepsis.fullTwistIso _ _) _ ≪≫ λ_ _) _ = K.u X Y :=
  exchangedSquare_eq _ ((K.mapComp _ _).symm ≪≫
      K.map₂Iso (M.symmetric.syllepsis.fullTwistIso X Y) ≪≫ K.mapId _) _ _ _ (K.sha1 X Y)
    (Pseudofunctor.leftZigzag_mapIso _ _ _ (M.symmetric.symmetric X Y))

end Bicategory

end CategoryTheory
