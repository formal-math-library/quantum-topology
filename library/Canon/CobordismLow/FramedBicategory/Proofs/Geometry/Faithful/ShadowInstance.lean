import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.CircleShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedValues
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Separation
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The oriented shadow of closed framed bordisms at the circle

Between the empty signed points the oriented class is a monoidal functor from the closed framed
bordisms, with gluing as tensor product, to the oriented endomorphisms of the unit. If a monoidal
functor into closed framed bordisms has, up to isomorphisms of the circles, over it the oriented
circle with its operations and the symmetry, the composite with the oriented class is a shadow at
the oriented circle, whose closed states are told apart by genus. So equal images of two forests
have the same component at the first leg.

## Main definitions

* `CobordismLow.closedShadow`: the oriented class as a monoidal functor.
* `CobordismLow.FramedFrobenius.OverCircle`: the operations lie over those of the oriented circle.
* `CobordismLow.FramedFrobenius.OverCircle.circleShadow`: the shadow at the oriented circle.
* `CobordismLow.FramedFrobenius.OverCircle.closingStates`: its states with handles.

## Main results

* `CobordismLow.FramedFrobenius.OverCircle.mask_eq`: equal images have equal first components.
-/

universe v u

open CategoryTheory MonoidalCategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

/-- The oriented endomorphisms of the unit. -/
private abbrev End₁ := ((unit : BordismPoints ℤˣ) ⟶ unit)

/-- The oriented class of closed framed bordisms, from their monoidal category. -/
def closedShadow : Closed ⥤ End₁ :=
  closedOriented

/-- Under a closed bordism lies its image. -/
theorem underlies_closedShadow_obj (M : Closed) :
    FramedBordism.Underlies M (closedShadow.obj M) :=
  underlies_orientedEnds_obj _ M

/-- Under a class lies its image. -/
theorem underlies_closedShadow_map {M N : Closed} (x : M ⟶ N) :
    FramedTwoCell.Underlies x (closedShadow.map x) :=
  underlies_orientedEnds_map _ x

/-- A bordism under a closed one is its image. -/
theorem closedShadow_obj_eq {M : Closed} {A : End₁} (h : FramedBordism.Underlies M A) :
    closedShadow.obj M = A :=
  h.orientedEnds_obj _

/-- A class under a class is its image. -/
theorem closedShadow_map_eq {M N : Closed} {x : M ⟶ N} {A B : End₁} {θ : A ⟶ B}
    (h : FramedTwoCell.Underlies x θ) :
    closedShadow.map x = eqToHom (closedShadow_obj_eq h.source) ≫ θ ≫
      eqToHom (closedShadow_obj_eq h.target).symm :=
  h.orientedEnds_map _

/-- The image of a composite is the tensor product. -/
theorem closedShadow_obj_tensor (M N : Closed) :
    closedShadow.obj (M ⊗ N) = closedShadow.obj M ⊗ closedShadow.obj N :=
  closedOriented_obj_comp M N

/-- The image of the identity is the unit. -/
theorem closedShadow_obj_one : closedShadow.obj (𝟙_ Closed) = 𝟙_ End₁ :=
  orientedEnds_obj_id _

/-- The oriented class sends gluing to the tensor product. -/
instance closedShadowMonoidal : closedShadow.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso closedShadow_obj_one.symm
      μIso := fun M N => eqToIso (closedShadow_obj_tensor M N).symm
      μIso_hom_natural_left := fun {M N} f M' => by
        rw [closedShadow_map_eq (x := f ▷ M') ((underlies_closedShadow_map f).whiskerRight
          (underlies_closedShadow_obj M'))]
        simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
      μIso_hom_natural_right := fun {M N} M' f => by
        rw [closedShadow_map_eq (x := M' ◁ f) ((underlies_closedShadow_map f).whiskerLeft
          (underlies_closedShadow_obj M'))]
        simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
      associativity := fun L M N => by
        rw [closedShadow_map_eq (x := (α_ L M N).hom) (FramedTwoCell.Underlies.associator
          (underlies_closedShadow_obj L) (underlies_closedShadow_obj M)
          (underlies_closedShadow_obj N))]
        simp [eqToHom_whiskerRight, whiskerLeft_eqToHom]
      left_unitality := fun M => by
        rw [closedShadow_map_eq (x := (λ_ M).hom) (FramedTwoCell.Underlies.leftUnitor
          (underlies_closedShadow_obj M))]
        simp [eqToHom_whiskerRight]
      right_unitality := fun M => by
        rw [closedShadow_map_eq (x := (ρ_ M).hom) (FramedTwoCell.Underlies.rightUnitor
          (underlies_closedShadow_obj M))]
        simp [whiskerLeft_eqToHom] }

/-- The tensorator of the oriented class is an equality. -/
theorem closedShadow_μ (M N : Closed) :
    Functor.LaxMonoidal.μ closedShadow M N = eqToHom (closedShadow_obj_tensor M N).symm :=
  rfl

/-- The unit comparison of the oriented class is an equality. -/
theorem closedShadow_ε :
    Functor.LaxMonoidal.ε closedShadow = eqToHom closedShadow_obj_one.symm :=
  rfl

/-- Equalities side by side are an equality. -/
theorem tensorHom_eqToHom {E : Type*} [Category E] [MonoidalCategory E] {A A' B B' : E}
    (h : A = A') (h' : B = B') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (congrArg₂ (· ⊗ ·) h h') := by
  subst h h'
  simp

namespace FramedFrobenius

open FramedModel
open Functor.OplaxMonoidal (δ)

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) (Φ : C ⥤ Closed) [Φ.Monoidal]

/-- Read along isomorphisms of the images of the circles with given closed bordisms over the
oriented circle, the operations and the symmetry lie over the operations of the oriented circle and
the symmetry of the oriented endomorphisms of the unit. -/
structure OverCircle {c : ℤ → Closed} (e : ∀ q, Φ.obj (F.X q) ≅ c q) : Prop where
  /-- Every given bordism lies over the oriented circle. -/
  obj : ∀ q : ℤ, FramedBordism.Underlies (c q) orientedCircle
  /-- A rotation lies over the identity. -/
  rot : ∀ q : ℤ,
    FramedTwoCell.Underlies ((e q).inv ≫ Φ.map (F.rot q).hom ≫ (e q).hom) (𝟙 orientedCircle)
  /-- The product lies over the product. -/
  mul : ∀ {p q s : ℤ} (h : p + q = s),
    FramedTwoCell.Underlies (((e p).inv ⊗ₘ (e q).inv) ≫
        Functor.LaxMonoidal.μ Φ (F.X p) (F.X q) ≫
        Φ.map (F.mul h) ≫ (e s).hom : c p ⊗ c q ⟶ c s)
      μ[orientedCircle]
  /-- The disc lies over the unit. -/
  one : FramedTwoCell.Underlies (Functor.LaxMonoidal.ε Φ ≫ Φ.map F.one ≫ (e 0).hom)
    η[orientedCircle]
  /-- The disc on the other side lies over the counit. -/
  counit : FramedTwoCell.Underlies ((e 2).inv ≫ Φ.map F.counit ≫ Functor.OplaxMonoidal.η Φ)
    ε[orientedCircle]
  /-- A pair lies over the coproduct of the unit. -/
  pair : ∀ {p q : ℤ} (h : p + q = 2),
    FramedTwoCell.Underlies (Functor.LaxMonoidal.ε Φ ≫ Φ.map (F.pair h) ≫
      δ Φ (F.X p) (F.X q) ≫ ((e p).hom ⊗ₘ (e q).hom) : 𝟙_ Closed ⟶ c p ⊗ c q)
      (η[orientedCircle] ≫ Δ[orientedCircle])
  /-- The symmetry lies over the symmetry. -/
  braiding : ∀ P Q : C,
    FramedTwoCell.Underlies (Functor.LaxMonoidal.μ Φ P Q ≫ Φ.map (β_ P Q).hom ≫ δ Φ Q P)
      (β_ (closedShadow.obj (Φ.obj P)) (closedShadow.obj (Φ.obj Q))).hom

namespace OverCircle

variable {F Φ} {c : ℤ → Closed} {e : ∀ q, Φ.obj (F.X q) ≅ c q} (H : F.OverCircle Φ e)
include H

/-- The composite with the oriented class keeps the symmetry. -/
theorem braided (P Q : C) :
    Functor.LaxMonoidal.μ (Φ ⋙ closedShadow) P Q ≫ (Φ ⋙ closedShadow).map (β_ P Q).hom =
      (β_ ((Φ ⋙ closedShadow).obj P) ((Φ ⋙ closedShadow).obj Q)).hom ≫
        Functor.LaxMonoidal.μ (Φ ⋙ closedShadow) Q P := by
  have h := closedShadow_map_eq (H.braiding P Q)
  rw [Functor.map_comp, Functor.map_comp] at h
  have he : closedShadow.map (δ Φ Q P) ≫ closedShadow.map (Functor.LaxMonoidal.μ Φ Q P) =
      𝟙 _ := by
    rw [← Functor.map_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]
  have h' := congrArg (fun f => Functor.LaxMonoidal.μ closedShadow (Φ.obj P) (Φ.obj Q) ≫ f ≫
    closedShadow.map (Functor.LaxMonoidal.μ Φ Q P)) h
  simp only [Category.assoc, he, Category.comp_id] at h'
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
  refine h'.trans ?_
  simp only [closedShadow_μ, Functor.comp_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The braided structure of the composite with the oriented class. -/
abbrev braidedShadow : (Φ ⋙ closedShadow).Braided :=
  { toMonoidal := inferInstance
    braided := H.braided }

/-- The image of a product is conjugate to the product. -/
theorem map_mul_eq {p q s : ℤ} (h : p + q = s) :
    closedShadow.map (Functor.LaxMonoidal.μ Φ (F.X p) (F.X q) ≫ Φ.map (F.mul h)) =
      closedShadow.map ((e p).hom ⊗ₘ (e q).hom) ≫
        eqToHom ((closedShadow_obj_tensor _ _).trans
          (congrArg₂ (· ⊗ ·) (closedShadow_obj_eq (H.obj p))
            (closedShadow_obj_eq (H.obj q)))) ≫
        μ[orientedCircle] ≫ eqToHom (closedShadow_obj_eq (H.obj s)).symm ≫
        closedShadow.map (e s).inv := by
  have h' := congrArg (fun f => closedShadow.map ((e p).hom ⊗ₘ (e q).hom) ≫ f ≫
    closedShadow.map (e s).inv) (closedShadow_map_eq (H.mul h))
  simp only [← Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp] at h'
  exact h'

/-- The image of a pair is conjugate to the coproduct of the unit. -/
theorem map_pair_eq {p q : ℤ} (h : p + q = 2) :
    closedShadow.map (Functor.LaxMonoidal.ε Φ ≫ Φ.map (F.pair h)) =
      eqToHom closedShadow_obj_one ≫ η[orientedCircle] ≫ Δ[orientedCircle] ≫
        eqToHom ((closedShadow_obj_tensor _ _).trans
          (congrArg₂ (· ⊗ ·) (closedShadow_obj_eq (H.obj p))
            (closedShadow_obj_eq (H.obj q)))).symm ≫
        closedShadow.map ((e p).inv ⊗ₘ (e q).inv) ≫
        closedShadow.map (Functor.LaxMonoidal.μ Φ (F.X p) (F.X q)) := by
  have h' := congrArg (fun f => f ≫ closedShadow.map ((e p).inv ⊗ₘ (e q).inv) ≫
    closedShadow.map (Functor.LaxMonoidal.μ Φ (F.X p) (F.X q))) (closedShadow_map_eq (H.pair h))
  simp only [← Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp,
    Functor.Monoidal.δ_μ] at h'
  rw [← Functor.map_comp]
  exact h'

/-- The composite with the oriented class is a shadow at the oriented circle. -/
def circleShadow :
    @CircleShadow C _ _ _ End₁ _ _ _ F (Φ ⋙ closedShadow) H.braidedShadow orientedCircle _ _ :=
  letI := H.braidedShadow
  { iso := fun q => closedShadow.mapIso (e q) ≪≫ eqToIso (closedShadow_obj_eq (H.obj q))
    map_rot := fun q => by
      have h' := congrArg (fun f => closedShadow.map (e q).hom ≫ f ≫ closedShadow.map (e q).inv)
        (closedShadow_map_eq (H.rot q))
      simp only [← Functor.map_comp, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
        Category.comp_id] at h'
      rw [Functor.comp_map, h']
      simp [← Functor.map_comp]
    map_mul := fun {p q s} h => by
      have h' := H.map_mul_eq h
      rw [Functor.map_comp] at h'
      simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, Iso.trans_hom,
        Functor.mapIso_hom, eqToIso.hom]
      rw [reassoc_of% h', ← Functor.map_comp_assoc, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.LaxMonoidal.μ_natural_assoc,
        closedShadow_μ, ← tensorHom_comp_tensorHom, tensorHom_eqToHom]
      simp
    map_one := by
      have h' := closedShadow_map_eq H.one
      rw [Functor.map_comp, Functor.map_comp] at h'
      simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Category.assoc, Iso.trans_hom,
        Functor.mapIso_hom, eqToIso.hom]
      rw [reassoc_of% h']
      simp [closedShadow_ε]
    map_counit := by
      have h' := congrArg (fun f => f ≫ closedShadow.map (Functor.LaxMonoidal.ε Φ))
        (closedShadow_map_eq H.counit)
      simp only [Functor.map_comp, Category.assoc] at h'
      rw [← closedShadow.map_comp (Functor.OplaxMonoidal.η Φ), Functor.Monoidal.η_ε,
        CategoryTheory.Functor.map_id, Category.comp_id] at h'
      simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Iso.trans_inv,
        Functor.mapIso_inv, eqToIso.inv, Category.assoc]
      rw [h']
      simp [closedShadow_ε]
    map_pair := fun {p q} h => by
      have h' := H.map_pair_eq h
      rw [Functor.map_comp] at h'
      simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_ε, Functor.comp_map,
        Category.assoc, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv]
      rw [h', ← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
        closedShadow_μ, tensorHom_eqToHom]
      simp [closedShadow_ε] }

/-- The states with handles of the composite with the oriented class. -/
def closingStates :
    @ClosingStates C _ _ _ End₁ _ _ _ F (Φ ⋙ closedShadow) H.braidedShadow.toLaxBraided :=
  letI := H.braidedShadow
  haveI := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  haveI := (Oriented.pointCellData (1 : ℤˣ)).isFrobeniusObj_circle
    (Oriented.isCoherent_pointCellData 1)
  haveI := (Oriented.pointCellData (1 : ℤˣ)).isCommMonObj_circle
    (Oriented.isCoherent_pointCellData 1)
  H.circleShadow.closingStates fun U U' e =>
    TQFT.closed_eq_of_map_state_eq MooreBordism.endComparison MooreBordism.idEmptyIso
      MooreBordism.exists_connected_map_closedAct U U' (congrArg _ e)

/-- Equal images of two forests have the same component at the first leg. -/
theorem mask_eq {p : ℤ} {ps : List ℤ} (m m' : Fin ps.length → Bool) x hx x' hx'
    (rest : Forest (selected ps (not ∘ m))) (rest' : Forest (selected ps (not ∘ m')))
    (h : Φ.map ((Forest.node (p := p) m x hx rest).value F) =
      Φ.map ((Forest.node (p := p) m' x' hx' rest').value F)) : m = m' :=
  let := H.braidedShadow
  H.closingStates.mask_eq m m' rest rest' (congrArg closedShadow.map h)

end OverCircle

end FramedFrobenius

end CobordismLow
