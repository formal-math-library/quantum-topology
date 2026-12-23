/-
The cells of the image of a pseudomonoid as pastings of squares.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.Lemmas.Bicategory.CompositeUnitSquares
import Canon.Lemmas.Bicategory.PseudomonoidSquares

/-!
# The image of a pseudomonoid as a pasting of squares

The ends `(Z₁ ⊗ Z₂) ≫ m′` of the multiplication `m′ = χ ≫ K m` of the image of a pseudomonoid
are compared with an end of `χ` followed by the image of an end of `m` by `imageEnd`.  Through
these comparisons, and with the identity of the image as right leg (`unitLeg`), the squares of
the associator and of the unitors of the image are the pastings of the squares of `ω`, `γ`, `δ`
with the images of the squares of `α`, `λ`, `ρ`.
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section UnitLeg

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D] (F : B ⥤ᵖ D)
  {b : B}

/-- A square whose right leg is the image of an identity, with the identity as right leg. -/
def unitLeg {a a' : D} {u : a ⟶ a'} {x : a ⟶ F.obj b} {x' : a' ⟶ F.obj b}
    (n : u ≫ x' ≅ x ≫ F.map (𝟙 b)) : u ≫ x' ≅ x ≫ 𝟙 (F.obj b) :=
  n ≪≫ whiskerLeftIso x (F.mapId b)

/-- A square commutes with itself after the change of its right leg. -/
theorem legsComm_unitLeg {a a' : D} {u : a ⟶ a'} {x : a ⟶ F.obj b} {x' : a' ⟶ F.obj b}
    (n : u ≫ x' ≅ x ≫ F.map (𝟙 b)) : LegsComm n (unitLeg F n) (𝟙 u) (F.mapId b).hom := by
  simp [LegsComm, unitLeg]

/-- 2-cells between ends commute with the squares after the change of their right legs. -/
theorem SquareComm.unitLeg {a a' : D} {u : a ⟶ a'} {x y : a ⟶ F.obj b} {x' y' : a' ⟶ F.obj b}
    {n : u ≫ x' ≅ x ≫ F.map (𝟙 b)} {m : u ≫ y' ≅ y ≫ F.map (𝟙 b)} {e : x ⟶ y} {e' : x' ⟶ y'}
    (h : SquareComm n m e e') :
    SquareComm (Bicategory.unitLeg F n) (Bicategory.unitLeg F m) e e' := by
  unfold SquareComm at *
  simp only [Bicategory.unitLeg, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← whisker_exchange]

/-- A square with the identity as right leg, with the image of an identity as right leg. -/
def imageLeg {a a' : D} {u : a ⟶ a'} {x : a ⟶ F.obj b} {x' : a' ⟶ F.obj b}
    (n : u ≫ x' ≅ x ≫ 𝟙 (F.obj b)) : u ≫ x' ≅ x ≫ F.map (𝟙 b) :=
  n ≪≫ whiskerLeftIso x (F.mapId b).symm

/-- The two changes of the right leg are inverse. -/
theorem unitLeg_imageLeg {a a' : D} {u : a ⟶ a'} {x : a ⟶ F.obj b} {x' : a' ⟶ F.obj b}
    (n : u ≫ x' ≅ x ≫ 𝟙 (F.obj b)) : unitLeg F (imageLeg F n) = n := by
  ext; simp [unitLeg, imageLeg]

/-- The change of the right leg of a pasting is that of its last square. -/
theorem unitLeg_pasteNat {a a' c c' : D} {u : a ⟶ a'} {v : c ⟶ c'} {x : a ⟶ c} {x' : a' ⟶ c'}
    {y : c ⟶ F.obj b} {y' : c' ⟶ F.obj b} (n : u ≫ x' ≅ x ≫ v)
    (m : v ≫ y' ≅ y ≫ F.map (𝟙 b)) : unitLeg F (pasteNat n m) = pasteNat n (unitLeg F m) := by
  ext; simp [unitLeg, pasteNat]

/-- The change of the right leg of a conjugate. -/
theorem unitLeg_conjSquare {a a' : D} {u : a ⟶ a'} {x y : a ⟶ F.obj b} {x' y' : a' ⟶ F.obj b}
    (n : u ≫ x' ≅ x ≫ F.map (𝟙 b)) (e : x ≅ y) (e' : x' ≅ y') :
    unitLeg F (conjSquare n e e') = conjSquare (unitLeg F n) e e' := by
  ext
  simp only [unitLeg, conjSquare, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← whisker_exchange]

/-- A relation between legs of squares with images of identities as right legs, after the
change of these legs. -/
theorem LegsComm.unitLegs {a a' c : D} {p : a ⟶ c} {q : c ⟶ a'} {r : a ⟶ a'}
    {x : a ⟶ F.obj b} {y : c ⟶ F.obj b} {z : a' ⟶ F.obj b}
    {A : p ≫ y ≅ x ≫ F.map (𝟙 b)} {L : q ≫ z ≅ y ≫ F.map (𝟙 b)}
    {R : r ≫ z ≅ x ≫ F.map (𝟙 b)} {s : p ≫ q ⟶ r}
    {t : F.map (𝟙 b) ≫ F.map (𝟙 b) ⟶ F.map (𝟙 b)}
    (ht : t = (F.mapComp (𝟙 b) (𝟙 b)).inv ≫ F.map₂ (λ_ (𝟙 b)).hom)
    (h : LegsComm (Bicategory.sqVPaste A L) R s t) :
    LegsComm (Bicategory.sqVPaste (Bicategory.unitLeg F A) (Bicategory.unitLeg F L))
      (Bicategory.unitLeg F R) s (λ_ (𝟙 (F.obj b))).hom := by
  subst ht
  unfold LegsComm at *
  simp only [Bicategory.unitLeg, Iso.trans_hom, whiskerLeftIso_hom]
  rw [reassoc_of% h]
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Pseudofunctor.map₂_left_unitor, Iso.inv_hom_id_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ p ◁ L.hom ⊗≫ (p ◁ y ◁ (F.mapId b).hom) ⊗≫ A.hom ▷ 𝟙 _ ⊗≫
          x ◁ (F.mapId b).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p ◁ L.hom ⊗≫ ((p ≫ y) ◁ (F.mapId b).hom ≫ A.hom ▷ 𝟙 _) ⊗≫
          x ◁ (F.mapId b).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p ◁ L.hom ⊗≫ A.hom ▷ F.map (𝟙 b) ⊗≫
          x ◁ (F.map (𝟙 b) ◁ (F.mapId b).hom ≫ (F.mapId b).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A pasting is unchanged by commuting 2-cells between the middle legs. -/
theorem pasteNat_congr_legs {a a' c c' e e' : D} {u : a ⟶ a'} {v v₂ : c ⟶ c'} {w : e ⟶ e'}
    {x : a ⟶ c} {x' : a' ⟶ c'} {y : c ⟶ e} {y' : c' ⟶ e'} {n : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ x' ≅ x ≫ v₂} {m : v ≫ y' ≅ y ≫ w} {m₂ : v₂ ≫ y' ≅ y ≫ w} {q : v ⟶ v₂}
    (hn : LegsComm n n₂ (𝟙 u) q) (hm : LegsComm m m₂ q (𝟙 w)) :
    pasteNat n m = pasteNat n₂ m₂ := by
  ext
  simpa using (SymBicatComp.core_pasteNat_natural _ _ _ hn hm).symm

/-- A naturality square at an identity, pasted with the image of the unit square of a 1-cell
after it, is a unit square, over plain cells. -/
theorem core_mulNat_image {Q : D} {X : B} {W W' : Q ⟶ Q} {κ : Q ⟶ F.obj X} {g : X ⟶ X}
    (m : X ⟶ b) (tI : W ≅ 𝟙 Q) (q : W' ⟶ W) (N : W' ≫ κ ≅ κ ≫ F.map g) (gi : g ≅ 𝟙 X)
    (hN : N.hom ≫ κ ◁ (F.map₂ gi.hom ≫ (F.mapId X).hom) =
      (q ≫ tI.hom) ▷ κ ≫ (λ_ κ).hom ≫ (ρ_ κ).inv) :
    LegsComm
      (unitLeg F (pasteNat N
        (F.mapSquare ((whiskerRightIso gi m ≪≫ λ_ m) ≪≫ (ρ_ m).symm))))
      ((whiskerRightIso tI (κ ≫ F.map m) ≪≫ λ_ _) ≪≫ (ρ_ _).symm) q (𝟙 (𝟙 (F.obj b))) := by
  have hρ : F.map₂ (ρ_ m).inv ≫ (F.mapComp m (𝟙 b)).hom ≫ F.map m ◁ (F.mapId b).hom =
      (ρ_ (F.map m)).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ m).hom), F.map₂_hom_inv_assoc,
      Pseudofunctor.map₂_right_unitor]
    simp
  unfold LegsComm
  simp only [unitLeg, pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor, whiskerLeft_id,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (N.hom ≫ κ ◁ (F.map₂ gi.hom ≫ (F.mapId X).hom)) ▷ F.map m ⊗≫
          κ ◁ (F.map₂ (ρ_ m).inv ≫ (F.mapComp m (𝟙 b)).hom ≫
            F.map m ◁ (F.mapId b).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hN, hρ]; bicategory

end UnitLeg

namespace PseudomonoidImage

open PseudomonoidSquares MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit) (P : Pseudomonoid C)

/-- The multiplication of the image. -/
abbrev mul : C'.tensorObj (K.obj P.carrier) (K.obj P.carrier) ⟶ K.obj P.carrier :=
  TensorComparison.mapMul K.χ.hom P

/-- The unit of the image. -/
abbrev one : C'.tensorUnit.unit ⟶ K.obj P.carrier :=
  TensorComparison.mapOne P K.ι.hom

/-- The comparison of an identity followed by the image of one. -/
abbrev idEnd : 𝟙 (K.obj P.carrier) ≫ K.map (𝟙 P.carrier) ≅ 𝟙 (K.obj P.carrier) :=
  λ_ _ ≪≫ K.mapId P.carrier

variable {K P} in
/-- An end of `χ` followed by the image of an end of `m`, compared with an end of `m′`. -/
def imageEnd {Q₁ Q₂ : M'} {A' B' : M} {X₁ : Q₁ ⟶ K.obj A'} {X₂ : Q₂ ⟶ K.obj B'}
    {Y₁ : A' ⟶ P.carrier} {Y₂ : B' ⟶ P.carrier} {Z₁ : Q₁ ⟶ K.obj P.carrier}
    {Z₂ : Q₂ ⟶ K.obj P.carrier} (e₁ : X₁ ≫ K.map Y₁ ≅ Z₁) (e₂ : X₂ ≫ K.map Y₂ ≅ Z₂) :
    K.tensorEnd X₁ X₂ ≫ K.map (mulEnd P.mul Y₁ Y₂) ≅ mulEnd (mul K P) Z₁ Z₂ :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (K.χ.hom.endPost (C'.tensorHom X₁ X₂) (Y₁ ×ₘ Y₂)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (tensorator C'.tensor X₁ (K.map Y₁) X₂ (K.map Y₂) ≪≫
      C'.tensorHomIso e₁ e₂) _

/-- The image of the end `(m ⊗ 1) ≫ m` compared with that of the image. -/
def leftEnd :
    K.χLeft P.carrier P.carrier P.carrier ≫
        K.map (C.tensorHom P.mul (𝟙 P.carrier) ≫ P.mul) ≅
      C'.tensorHom (mul K P) (𝟙 (K.obj P.carrier)) ≫ mul K P :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom P.mul (𝟙 P.carrier)).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (Iso.refl _) (idEnd K P)) _

/-- The image of the end `(1 ⊗ m) ≫ m` compared with that of the image. -/
def rightEnd :
    K.χRight P.carrier P.carrier P.carrier ≫
        K.map (C.tensorHom (𝟙 P.carrier) P.mul ≫ P.mul) ≅
      C'.tensorHom (𝟙 (K.obj P.carrier)) (mul K P) ≫ mul K P :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom (𝟙 P.carrier) P.mul).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (idEnd K P) (Iso.refl _)) _

/-- The associator of an image, over plain cells. -/
theorem core_assoc {D : Type u} [Bicategory.{w, v} D] (F : M ⥤ᵖ D) {Q Q₂ Q' Q₂' R R' : D}
    {a₀ a₁ a₁' a₂ a₃ : M} {t₁ : Q ⟶ Q₂} {κ : Q₂ ⟶ F.obj a₀} {g g' : Q₂ ⟶ R} {κ₂ : R ⟶ F.obj a₁}
    {κ₂' : R' ⟶ F.obj a₁'} {f : a₀ ⟶ a₁} {h : a₁ ⟶ a₂} {h' : a₁' ⟶ a₂} {a : a₀ ⟶ a₃}
    {f' : a₃ ⟶ a₁'} {xL : Q ⟶ R} {aM : Q ⟶ Q'} {t₁' : Q' ⟶ Q₂'} {κ' : Q₂' ⟶ F.obj a₃}
    {k k' : Q₂' ⟶ R'} {xR : Q' ⟶ R'}
    (al : f ≫ h ≅ a ≫ f' ≫ h') (G : xL ≅ t₁ ≫ g) (c : g ≅ g') (n : g' ≫ κ₂ ≅ κ ≫ F.map f)
    (G' : xR ≅ t₁' ≫ k) (c' : k ≅ k') (n' : k' ≫ κ₂' ≅ κ' ≫ F.map f')
    (W : t₁ ≫ κ ≫ F.map a ≅ aM ≫ t₁' ≫ κ')
    (τ : aM ≫ xR ≫ κ₂' ≫ F.map h' ≅ (xL ≫ κ₂ ≫ F.map h) ≫ 𝟙 (F.obj a₂))
    (hτ : τ.inv = (ρ_ _).hom ≫
      ((whiskerRightIso G (κ₂ ≫ F.map h) ≪⊗≫
          whiskerLeftIso t₁ (whiskerRightIso (whiskerRightIso c κ₂ ≪≫ n) (F.map h)) ≪⊗≫
          Iso.refl (t₁ ≫ κ ≫ F.map f ≫ F.map h)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _
          ((F.mapComp f h).symm ≪≫ F.map₂Iso al ≪≫ F.mapComp₃ a f' h')) ≪⊗≫
        whiskerRightIso W (F.map f' ≫ F.map h') ≪⊗≫
        whiskerLeftIso aM (whiskerRightIso G' (κ₂' ≫ F.map h') ≪⊗≫
          whiskerLeftIso t₁' (whiskerRightIso (whiskerRightIso c' κ₂' ≪≫ n') (F.map h')) ≪⊗≫
          Iso.refl (t₁' ≫ κ' ≫ F.map f' ≫ F.map h')).symm).hom)
    (mg : t₁ ≫ g' ≅ xL) (mk : t₁' ≫ k' ≅ xR)
    (hmg : mg.inv = G.hom ≫ t₁ ◁ c.hom) (hmk : mk.hom = t₁' ◁ c'.inv ≫ G'.inv) :
    SquareComm
      (pasteNat (W.symm ≪≫ (α_ _ _ _).symm) (F.mapSquare (al.symm ≪≫ (ρ_ _).symm)))
      (imageLeg F τ)
      (whiskerLeftIso _ (F.mapComp f h) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso mg _).hom
      (whiskerLeftIso _ (F.mapComp f' h') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso n'.symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso mk _).hom := by
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [imageLeg, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_inv, Iso.symm_hom, hτ, hmg, hmk, pasteNat,
    Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_right_unitor, Category.assoc]
  simp [bicategoricalIsoComp]
  symm
  let Φ : xL ≫ κ₂ ≫ F.map h ⟶ t₁ ≫ κ ≫ F.map (f ≫ h) :=
    𝟙 _ ⊗≫ G.hom ▷ (κ₂ ≫ F.map h) ⊗≫ t₁ ◁ (c.hom ▷ κ₂ ≫ n.hom) ▷ F.map h ⊗≫
      t₁ ◁ κ ◁ (F.mapComp f h).inv
  calc
    _ = 𝟙 _ ⊗≫ (Φ ▷ F.map (𝟙 a₂) ≫ (t₁ ≫ κ ≫ F.map (f ≫ h)) ◁ (F.mapId a₂).hom) ⊗≫
          t₁ ◁ κ ◁ (F.map₂ al.hom ≫ (F.mapComp a (f' ≫ h')).hom) ⊗≫
          (W.hom ▷ F.map (f' ≫ h') ≫ (aM ≫ t₁' ≫ κ') ◁ (F.mapComp f' h').hom) ⊗≫
          aM ◁ t₁' ◁ (n'.inv ≫ c'.inv ▷ κ₂') ▷ F.map h' ⊗≫
          aM ◁ G'.inv ▷ (κ₂' ≫ F.map h') ⊗≫ 𝟙 _ := by
      simp only [Φ]
      bicategory
    _ = _ := by
      rw [← whisker_exchange, ← whisker_exchange]
      simp only [Φ]
      bicategory

/-- The square of the associator of the image is the pasting of the square of `ω` and the image
of that of `α`. -/
theorem assocSquare_image :
    SquareComm
      (pasteNat (K.ωSquare P.carrier P.carrier P.carrier)
        (K.mapSquare (assocSquare P.mul P.assoc)))
      (imageLeg K.toPseudofunctor
        (assocSquare (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω)))
      (leftEnd K P).hom (rightEnd K P).hom := by
  exact core_assoc K.toPseudofunctor P.assoc
    (C'.tensorCompRight (K.χApp P.carrier P.carrier) (K.map P.mul) (K.obj P.carrier))
    (C'.tensorHomIso (Iso.refl (K.map P.mul)) (K.mapId P.carrier).symm)
    (tensorComparisonNat K.χ.hom P.mul (𝟙 P.carrier))
    (C'.tensorCompLeft (K.obj P.carrier) (K.χApp P.carrier P.carrier) (K.map P.mul))
    (C'.tensorHomIso (K.mapId P.carrier).symm (Iso.refl (K.map P.mul)))
    (tensorComparisonNat K.χ.hom (𝟙 P.carrier) P.mul) (K.ω _ _ _) _ rfl _ _
    (tensorator_unit_right _ _ _) (tensorator_unit_left _ _ _)

section

variable {Q₁ Q₂ Q₃ : M'} {A₁ A₂ A₃ : M} {X₁ : Q₁ ⟶ K.obj A₁} {X₂ : Q₂ ⟶ K.obj A₂}
  {X₃ : Q₃ ⟶ K.obj A₃} {Y₁ : A₁ ⟶ P.carrier} {Y₂ : A₂ ⟶ P.carrier} {Y₃ : A₃ ⟶ P.carrier}
  {Z₁ : Q₁ ⟶ K.obj P.carrier} {Z₂ : Q₂ ⟶ K.obj P.carrier} {Z₃ : Q₃ ⟶ K.obj P.carrier}
  (e₁ : X₁ ≫ K.map Y₁ ≅ Z₁) (e₂ : X₂ ≫ K.map Y₂ ≅ Z₂) (e₃ : X₃ ≫ K.map Y₃ ≅ Z₃)

/-- The comparison of the nested end at the left, step by step. -/
def stepLeft :
    (C'.tensorHom (C'.tensorHom X₁ X₂) X₃ ≫ K.χLeft A₁ A₂ A₃) ≫
        K.map (C.tensorHom (C.tensorHom Y₁ Y₂) Y₃ ≫
          (C.tensorHom P.mul (𝟙 P.carrier) ≫ P.mul)) ≅
      C'.tensorHom (C'.tensorHom Z₁ Z₂) Z₃ ≫
        (C'.tensorHom (mul K P) (𝟙 (K.obj P.carrier)) ≫ mul K P) :=
  endStep K.toPseudofunctor
    (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
      (tensorComparisonNat K.χ.hom (C.tensorHom Y₁ Y₂) Y₃))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂) e₃)
    (leftEnd K P)

/-- The comparison of the nested end at the right, step by step. -/
def stepRight :
    (C'.tensorHom X₁ (C'.tensorHom X₂ X₃) ≫ K.χRight A₁ A₂ A₃) ≫
        K.map (C.tensorHom Y₁ (C.tensorHom Y₂ Y₃) ≫
          (C.tensorHom (𝟙 P.carrier) P.mul ≫ P.mul)) ≅
      C'.tensorHom Z₁ (C'.tensorHom Z₂ Z₃) ≫
        (C'.tensorHom (𝟙 (K.obj P.carrier)) (mul K P) ≫ mul K P) :=
  endStep K.toPseudofunctor
    (pasteNat (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
      (tensorComparisonNat K.χ.hom Y₁ (C.tensorHom Y₂ Y₃)))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso e₁ (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃))
    (rightEnd K P)

/-- The comparison of the nested end at the left is made step by step. -/
theorem splitLeft_imageEnd :
    (whiskerRightIso (K.splitLeft X₁ X₂ X₃) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulSplitLeft P.mul Y₁ Y₂ Y₃))).hom ≫
      (imageEnd (imageEnd e₁ e₂) e₃).hom =
    (stepLeft K P e₁ e₂ e₃).hom ≫ (mulSplitLeft (mul K P) Z₁ Z₂ Z₃).hom := by
  have hn := core_pasteNat_inv K.χ.hom (b := C'.tensorHom (K.χApp A₁ A₂) (𝟙 (K.obj A₃)))
    (f := ((C.tensorHom Y₁ Y₂) ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _))
    (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
  have he : (leftEnd K P).hom = _ := congrArg Iso.hom (core_move_merge K.χ.hom
    (b := C'.tensorHom (K.χApp P.carrier P.carrier) (𝟙 (K.obj P.carrier)))
    (g := (P.mul ×ₘ 𝟙 P.carrier : (C.tensorObj P.carrier P.carrier, P.carrier) ⟶ _))
    (K.mapComp (C.tensorHom P.mul (𝟙 P.carrier)) P.mul)
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (Iso.refl _) (idEnd K P)))
  refine Eq.trans ?_ (core_split_step K.χ.hom _ _ _ _ _ _
    (core_map₂_split C.tensor K.toPseudofunctor
      (f := ((C.tensorHom Y₁ Y₂) ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _))
      (g := (P.mul ×ₘ 𝟙 P.carrier : (C.tensorObj P.carrier P.carrier, P.carrier) ⟶ _))
      (fg := (mulEnd P.mul Y₁ Y₂ ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _))
      (Iso.prod (Iso.refl _) (ρ_ Y₃)).hom P.mul)
    _ _ _ _ _
    (core_split_image C'.tensor
      (P := (C'.tensorObj Q₁ Q₂, Q₃)) (Q := (C'.tensorObj (K.obj A₁) (K.obj A₂), K.obj A₃))
      (Q' := (C'.tensorObj (K.obj P.carrier) (K.obj P.carrier), K.obj P.carrier))
      (R'' := (K.obj P.carrier, K.obj P.carrier))
      (a := (C'.tensorHom X₁ X₂ ×ₘ X₃)) (b := (K.χApp A₁ A₂ ×ₘ 𝟙 (K.obj A₃)))
      (ga := (C'.tensorHom (K.map Y₁) (K.map Y₂) ×ₘ K.map Y₃))
      (b' := (K.χApp P.carrier P.carrier ×ₘ 𝟙 (K.obj P.carrier)))
      (ac := (C'.tensorHom Z₁ Z₂ ×ₘ Z₃))
      (d := (mul K P ×ₘ 𝟙 (K.obj P.carrier)))
      (Iso.prod (Iso.refl _) (ρ_ X₃)).hom
      (((K.toPseudofunctor.prod K.toPseudofunctor).mapComp
          (C.tensorHom Y₁ Y₂ ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _)
          (P.mul ×ₘ 𝟙 P.carrier : (C.tensorObj P.carrier P.carrier, P.carrier) ⟶ _)).inv ≫
        (K.toPseudofunctor.prod K.toPseudofunctor).map₂ (Iso.prod (Iso.refl _) (ρ_ Y₃)).hom) _
      (core_comp_map₂ _ _ _ _ _)
      (Iso.prod (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃))).inv
      (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃))).inv
      (Category.assoc _ _ _)
      (Iso.prod (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂) e₃).hom
      (Iso.prod (Iso.refl _) (idEnd K P)).hom
      (Iso.prod (imageEnd e₁ e₂) e₃).hom (Iso.prod (Iso.refl _) (ρ_ Z₃)).hom ?_)) |>.trans ?_
  rotate_left
  · exact Prod.ext (core_split_fst K.toPseudofunctor (tensorComparisonNat K.χ.hom Y₁ Y₂)
      (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂))
      (core_split_snd K.toPseudofunctor e₃)
  rotate_left
  · rfl
  exact (eq_whisker (core_endStep_hom K.toPseudofunctor
    (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
      (tensorComparisonNat K.χ.hom (C.tensorHom Y₁ Y₂) Y₃))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂) e₃)
    _ hn he) _).symm

/-- The comparison of the nested end at the right is made step by step. -/
theorem splitRight_imageEnd :
    (whiskerRightIso (K.splitRight X₁ X₂ X₃) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulSplitRight P.mul Y₁ Y₂ Y₃))).hom ≫
      (imageEnd e₁ (imageEnd e₂ e₃)).hom =
    (stepRight K P e₁ e₂ e₃).hom ≫ (mulSplitRight (mul K P) Z₁ Z₂ Z₃).hom := by
  have hn := core_pasteNat_inv K.χ.hom (b := C'.tensorHom (𝟙 (K.obj A₁)) (K.χApp A₂ A₃))
    (f := (Y₁ ×ₘ (C.tensorHom Y₂ Y₃) : (A₁, C.tensorObj A₂ A₃) ⟶ _))
    (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
  have he : (rightEnd K P).hom = _ := congrArg Iso.hom (core_move_merge K.χ.hom
    (b := C'.tensorHom (𝟙 (K.obj P.carrier)) (K.χApp P.carrier P.carrier))
    (g := (𝟙 P.carrier ×ₘ P.mul : (P.carrier, C.tensorObj P.carrier P.carrier) ⟶ _))
    (K.mapComp (C.tensorHom (𝟙 P.carrier) P.mul) P.mul)
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (idEnd K P) (Iso.refl _)))
  refine Eq.trans ?_ (core_split_step K.χ.hom _ _ _ _ _ _
    (core_map₂_split C.tensor K.toPseudofunctor
      (f := (Y₁ ×ₘ (C.tensorHom Y₂ Y₃) : (A₁, C.tensorObj A₂ A₃) ⟶ _))
      (g := (𝟙 P.carrier ×ₘ P.mul : (P.carrier, C.tensorObj P.carrier P.carrier) ⟶ _))
      (fg := (Y₁ ×ₘ mulEnd P.mul Y₂ Y₃ : (A₁, C.tensorObj A₂ A₃) ⟶ _))
      (Iso.prod (ρ_ Y₁) (Iso.refl _)).hom P.mul)
    _ _ _ _ _
    (core_split_image C'.tensor
      (P := (Q₁, C'.tensorObj Q₂ Q₃)) (Q := (K.obj A₁, C'.tensorObj (K.obj A₂) (K.obj A₃)))
      (Q' := (K.obj P.carrier, C'.tensorObj (K.obj P.carrier) (K.obj P.carrier)))
      (R'' := (K.obj P.carrier, K.obj P.carrier))
      (a := (X₁ ×ₘ C'.tensorHom X₂ X₃)) (b := (𝟙 (K.obj A₁) ×ₘ K.χApp A₂ A₃))
      (ga := (K.map Y₁ ×ₘ C'.tensorHom (K.map Y₂) (K.map Y₃)))
      (b' := (𝟙 (K.obj P.carrier) ×ₘ K.χApp P.carrier P.carrier))
      (ac := (Z₁ ×ₘ C'.tensorHom Z₂ Z₃))
      (d := (𝟙 (K.obj P.carrier) ×ₘ mul K P))
      (Iso.prod (ρ_ X₁) (Iso.refl _)).hom
      (((K.toPseudofunctor.prod K.toPseudofunctor).mapComp
          (Y₁ ×ₘ C.tensorHom Y₂ Y₃ : (A₁, C.tensorObj A₂ A₃) ⟶ _)
          (𝟙 P.carrier ×ₘ P.mul : (P.carrier, C.tensorObj P.carrier P.carrier) ⟶ _)).inv ≫
        (K.toPseudofunctor.prod K.toPseudofunctor).map₂ (Iso.prod (ρ_ Y₁) (Iso.refl _)).hom) _
      (core_comp_map₂ _ _ _ _ _)
      (Iso.prod (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃)).inv
      (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃)).inv
      (Category.assoc _ _ _)
      (Iso.prod e₁ (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃)).hom
      (Iso.prod (idEnd K P) (Iso.refl _)).hom
      (Iso.prod e₁ (imageEnd e₂ e₃)).hom (Iso.prod (ρ_ Z₁) (Iso.refl _)).hom ?_)) |>.trans ?_
  rotate_left
  · exact Prod.ext (core_split_snd K.toPseudofunctor e₁)
      (core_split_fst K.toPseudofunctor (tensorComparisonNat K.χ.hom Y₂ Y₃)
        (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃))
  rotate_left
  · rfl
  exact (eq_whisker (core_endStep_hom K.toPseudofunctor
    (pasteNat (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
      (tensorComparisonNat K.χ.hom Y₁ (C.tensorHom Y₂ Y₃)))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso e₁ (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃)) _ hn he)
    _).symm

/-- The transported square of the associator of the image is the pasting of that of `ω` and the
image of that of `α`. -/
theorem assocSquareAt_image :
    SquareComm
      (unitLeg K.toPseudofunctor (pasteNat (K.ωSquareAt X₁ X₂ X₃)
        (K.mapSquare (assocSquareAt P.mul P.assoc Y₁ Y₂ Y₃))))
      (assocSquareAt (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω) Z₁ Z₂ Z₃)
      (imageEnd (imageEnd e₁ e₂) e₃).hom (imageEnd e₁ (imageEnd e₂ e₃)).hom := by
  have hω : SquareComm
      (pasteNat (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
        (tensorComparisonNat K.χ.hom (C.tensorHom Y₁ Y₂) Y₃))
        (K.mapSquare (C.assocNat Y₁ Y₂ Y₃)))
      (pasteNat (C'.assocNat (K.map Y₁) (K.map Y₂) (K.map Y₃))
        (pasteNat (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
          (tensorComparisonNat K.χ.hom Y₁ (C.tensorHom Y₂ Y₃))))
      (K.ωSquare A₁ A₂ A₃).symm.hom
      (K.ωSquare P.carrier P.carrier P.carrier).symm.hom :=
    (SquareComm.associator_hom _ _ _).comp (K.ω_naturality Y₁ Y₂ Y₃)
  have hn := SquareComm.transpose _ _ _ _ (K.ωSquare A₁ A₂ A₃)
    (K.ωSquare P.carrier P.carrier P.carrier) (SquareComm.inv _ _ hω)
  erw [← K.toPseudofunctor.mapSquare_symm] at hn
  have core := SquareComm.endStep K.toPseudofunctor _ _ _ _ _ _ hn
    (assocNat_symm_squareComm C'.toTensorAssociator X₁ X₂ X₃ e₁ e₂ e₃) (assocSquare_image K P)
  have hpair := SquareComm.inv _ _ (SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (pasteNat (C'.assocNat X₁ X₂ X₃).symm (K.ωSquare A₁ A₂ A₃))
    (pasteNat (C.assocNat Y₁ Y₂ Y₃).symm (assocSquare P.mul P.assoc))
    (K.splitLeft X₁ X₂ X₃) (K.splitRight X₁ X₂ X₃) (mulSplitLeft P.mul Y₁ Y₂ Y₃)
    (mulSplitRight P.mul Y₁ Y₂ Y₃))
  have h := (hpair.comp (core.comp (conjSquare_squareComm _
    (mulSplitLeft (mul K P) Z₁ Z₂ Z₃) (mulSplitRight (mul K P) Z₁ Z₂ Z₃)))).unitLeg
      K.toPseudofunctor
  rw [unitLeg_conjSquare, unitLeg_pasteNat K.toPseudofunctor (C'.assocNat Z₁ Z₂ Z₃).symm,
    unitLeg_imageLeg] at h
  have hl := (Iso.inv_comp_eq _).2 (splitLeft_imageEnd K P e₁ e₂ e₃).symm
  have hr := (Iso.inv_comp_eq _).2 (splitRight_imageEnd K P e₁ e₂ e₃).symm
  exact (congrArg₂ (SquareComm _ _) hl hr).mp h

end

/-- Tensored squares on the identity of the image are the pastings of tensored squares of `χ`
with images of tensored squares on the identity of `A`. -/
theorem mulSquare_image {Q Q₂ R R₂ : M'} {A₁ A₁' A₂ A₂' : M} {p : Q ⟶ Q₂} {q : R ⟶ R₂}
    {p' : A₁ ⟶ A₁'} {q' : A₂ ⟶ A₂'} {X₁ : Q ⟶ K.obj A₁} {X₁' : Q₂ ⟶ K.obj A₁'}
    {X₂ : R ⟶ K.obj A₂} {X₂' : R₂ ⟶ K.obj A₂'} {Y₁ : A₁ ⟶ P.carrier} {Y₁' : A₁' ⟶ P.carrier}
    {Y₂ : A₂ ⟶ P.carrier} {Y₂' : A₂' ⟶ P.carrier} {Z₁ : Q ⟶ K.obj P.carrier}
    {Z₁' : Q₂ ⟶ K.obj P.carrier} {Z₂ : R ⟶ K.obj P.carrier} {Z₂' : R₂ ⟶ K.obj P.carrier}
    {e₁ : X₁ ≫ K.map Y₁ ≅ Z₁} {e₁' : X₁' ≫ K.map Y₁' ≅ Z₁'}
    {e₂ : X₂ ≫ K.map Y₂ ≅ Z₂} {e₂' : X₂' ≫ K.map Y₂' ≅ Z₂'}
    {σK : p ≫ X₁' ≅ X₁ ≫ K.map p'} {τK : q ≫ X₂' ≅ X₂ ≫ K.map q'}
    {σH : p' ≫ Y₁' ≅ Y₁ ≫ 𝟙 P.carrier} {τH : q' ≫ Y₂' ≅ Y₂ ≫ 𝟙 P.carrier}
    {σc : p ≫ Z₁' ≅ Z₁ ≫ K.map (𝟙 P.carrier)} {τc : q ≫ Z₂' ≅ Z₂ ≫ K.map (𝟙 P.carrier)}
    (hσ : SquareComm (pasteNat σK (K.mapSquare σH)) σc e₁.hom e₁'.hom)
    (hτ : SquareComm (pasteNat τK (K.mapSquare τH)) τc e₂.hom e₂'.hom) :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.tensorSquare σK τK) (K.mapSquare (mulSquare P.mul σH τH))))
      (mulSquare (mul K P) (unitLeg K.toPseudofunctor σc) (unitLeg K.toPseudofunctor τc))
      (imageEnd e₁ e₂).hom (imageEnd e₁' e₂').hom := by
  have h : SquareComm (pasteNat (K.tensorSquare σK τK) (K.mapSquare (mulSquare P.mul σH τH)))
      (pasteNat (C'.tensorNat σc τc)
        (pasteNat (tensorComparisonNat K.χ.hom (𝟙 P.carrier) (𝟙 P.carrier))
          (K.mapSquare (mulNat P.mul))))
      (imageEnd e₁ e₂).hom (imageEnd e₁' e₂').hom :=
    (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (SquareComm.inv _ _ (SymBicatComp.aux2_chiMove K σH τH))).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
      (C'.tensorNat_squareComm hσ hτ)) _
  have h' := h.unitLeg K.toPseudofunctor
  rw [unitLeg_pasteNat K.toPseudofunctor (C'.tensorNat σc τc)] at h'
  have hl : LegsComm (C'.tensorNat σc τc)
      (C'.tensorNat (unitLeg K.toPseudofunctor σc) (unitLeg K.toPseudofunctor τc))
      (𝟙 (C'.tensorHom p q))
      (C'.tensor.map₂ ((K.mapId P.carrier).hom ×ₘ (K.mapId P.carrier).hom)) := by
    have := C'.tensorNat_legs (legsComm_unitLeg K.toPseudofunctor σc)
      (legsComm_unitLeg K.toPseudofunctor τc)
    erw [C'.tensor.map₂_id] at this
    exact this
  have hm : LegsComm
      (unitLeg K.toPseudofunctor
        (pasteNat (tensorComparisonNat K.χ.hom (𝟙 P.carrier) (𝟙 P.carrier))
          (K.mapSquare (mulNat P.mul))))
      (mulNat (mul K P))
      (C'.tensor.map₂ ((K.mapId P.carrier).hom ×ₘ (K.mapId P.carrier).hom)) (𝟙 _) :=
    core_mulNat_image K.toPseudofunctor P.mul (C'.tensorIdIso _ _) _
      (tensorComparisonNat K.χ.hom (𝟙 P.carrier) (𝟙 P.carrier))
      (C.tensorIdIso P.carrier P.carrier) (K.χ.hom.naturality_id (P.carrier, P.carrier))
  rw [pasteNat_congr_legs hl hm] at h'
  exact h'

/-- The comparison of the ends of two identities. -/
theorem imageEnd_unitEnd :
    (whiskerRightIso (K.unitEnd P.carrier P.carrier) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulUnitEnd P.mul))).hom =
      (imageEnd (idEnd K P) (idEnd K P)).hom ≫ (mulUnitEnd (mul K P)).hom := by
  exact core_move_unit K.χ.hom (a₀ := (P.carrier, P.carrier)) (C'.tensorIdIso _ _).hom
    (K.map₂ (mulUnitEnd P.mul).hom) (K.mapComp _ _).hom (core_map₂_unit _ _ _) _
    (core_merge_unit C'.tensor (a := (K.obj P.carrier, K.obj P.carrier))
      (f := (K.map (𝟙 P.carrier) ×ₘ K.map (𝟙 P.carrier) :
        (K.obj P.carrier, K.obj P.carrier) ⟶ _))
      (Iso.prod (K.mapId P.carrier) (K.mapId P.carrier)).hom)

/-- Identity squares of the image. -/
theorem idSquare_image :
    SquareComm
      (pasteNat (K.idSquare P.carrier) (K.mapSquare (Iso.refl (𝟙 P.carrier ≫ 𝟙 P.carrier))))
      (imageLeg K.toPseudofunctor (Iso.refl (𝟙 (K.obj P.carrier) ≫ 𝟙 (K.obj P.carrier))))
      (idEnd K P).hom (idEnd K P).hom := by
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [pasteNat, idSquare, imageLeg, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.refl_inv, PrelaxFunctor.map₂_id]
  simp

/-- A unit cell pasted with the image of a unitor, over plain cells. -/
theorem core_unit {D : Type u} [Bicategory.{w, v} D] (F : M ⥤ᵖ D) {Q Q' R : D} {a₀ a₁ a₂ : M}
    {W : Q ⟶ R} {κ : R ⟶ F.obj a₀} {lA : a₀ ⟶ a₂} {lA' : Q ⟶ F.obj a₂} {j : a₀ ⟶ a₁}
    {h : a₁ ⟶ a₂} {g g' : R ⟶ Q'} {κ₁ : Q' ⟶ F.obj a₁} {xc : Q ⟶ Q'}
    (l : j ≫ h ≅ lA) (γ : W ≫ κ ≫ F.map lA ≅ lA') (G : xc ≅ W ≫ g) (c : g ≅ g')
    (n : g' ≫ κ₁ ≅ κ ≫ F.map j) (τ : lA' ≫ 𝟙 _ ≅ (xc ≫ κ₁ ≫ F.map h) ≫ 𝟙 (F.obj a₂))
    (hτ : τ.inv =
      ((whiskerRightIso G (κ₁ ≫ F.map h) ≪⊗≫
          whiskerLeftIso W (whiskerRightIso (whiskerRightIso c κ₁ ≪≫ n) (F.map h)) ≪⊗≫
          Iso.refl (W ≫ κ ≫ F.map j ≫ F.map h)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp j h).symm ≪≫ F.map₂Iso l)) ≪≫ γ).hom ▷
          𝟙 (F.obj a₂))
    (mg : W ≫ g' ≅ xc) (hmg : mg.inv = G.hom ≫ W ◁ c.hom) :
    SquareComm
      (pasteNat (ρ_ lA' ≪≫ γ.symm ≪≫ (α_ W κ _).symm)
        (F.mapSquare (whiskerRightIso l.symm (𝟙 a₂))))
      (imageLeg F τ)
      (whiskerLeftIso (W ≫ κ) (F.mapComp j h) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso W n.symm ≪≫ (α_ _ _ _).symm) _ ≪≫
        α_ _ _ _ ≪≫ whiskerRightIso mg (κ₁ ≫ F.map h)).hom
      (λ_ (F.map (𝟙 a₂)) ≪≫ F.mapId a₂).hom := by
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [imageLeg, pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, hτ, hmg, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Pseudofunctor.map₂_whisker_right, Category.assoc]
  simp [bicategoricalIsoComp]
  let Φ : xc ≫ κ₁ ≫ F.map h ⟶ lA' :=
    𝟙 _ ⊗≫ G.hom ▷ (κ₁ ≫ F.map h) ⊗≫ W ◁ (c.hom ▷ κ₁ ≫ n.hom) ▷ F.map h ⊗≫
      W ◁ κ ◁ ((F.mapComp j h).inv ≫ F.map₂ l.hom) ⊗≫ γ.hom
  calc
    _ = 𝟙 _ ⊗≫ ((xc ≫ κ₁ ≫ F.map h) ◁ (F.mapId a₂).hom ≫ Φ ▷ 𝟙 (F.obj a₂)) ⊗≫ 𝟙 _ := by
      simp only [Φ]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      simp only [Φ]
      bicategory

/-- The square of the left unitor of the image is the pasting of the square of `γ` and the image
of that of `λ`. -/
theorem leftUnitSquare_image :
    SquareComm (pasteNat (K.γSquare P.carrier) (K.mapSquare (leftUnitSquare P.mul P.leftUnit)))
      (imageLeg K.toPseudofunctor
        (leftUnitSquare (mul K P) (TensorComparison.mapLeftUnit K.χ.hom P K.γ)))
      (imageEnd (X₁ := K.ι.hom) (Y₁ := P.one) (Iso.refl _) (idEnd K P)).hom (idEnd K P).hom :=
  core_unit K.toPseudofunctor P.leftUnit (K.γFig P.carrier)
    (C'.tensorCompRight K.ι.hom (K.map P.one) (K.obj P.carrier))
    (C'.tensorHomIso (Iso.refl (K.map P.one)) (K.mapId P.carrier).symm)
    (tensorComparisonNat K.χ.hom P.one (𝟙 P.carrier)) _ rfl _ (tensorator_unit_right _ _ _)

/-- The square of the right unitor of the image is the pasting of the square of `δ` and the image
of that of `ρ`. -/
theorem rightUnitSquare_image :
    SquareComm (pasteNat (K.δEndSquare P.carrier) (K.mapSquare (rightUnitSquare P.mul P.rightUnit)))
      (imageLeg K.toPseudofunctor
        (rightUnitSquare (mul K P) (TensorComparison.mapRightUnit K.χ.hom P K.δ)))
      (imageEnd (X₂ := K.ι.hom) (Y₂ := P.one) (idEnd K P) (Iso.refl _)).hom (idEnd K P).hom := by
  have hmg := tensorator_unit_left (S'' := C'.toTensorAssociator) K.ι.hom (K.map P.one)
    (K.mapId P.carrier)
  exact core_unit K.toPseudofunctor P.rightUnit (K.δ P.carrier)
    (C'.tensorCompLeft (K.obj P.carrier) K.ι.hom (K.map P.one))
    (C'.tensorHomIso (K.mapId P.carrier).symm (Iso.refl (K.map P.one)))
    (tensorComparisonNat K.χ.hom (𝟙 P.carrier) P.one) _ rfl _
    (congrArg Iso.inv (Iso.ext (α := whiskerLeftIso _
      (C'.tensorHomIso (K.mapId P.carrier) (Iso.refl (K.map P.one))) ≪≫
        tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso (λ_ (𝟙 _)) (Iso.refl _)) hmg.symm)).symm

end PseudomonoidImage

end CategoryTheory.Bicategory
