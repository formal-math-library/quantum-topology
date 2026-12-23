/-
Duals of the objects of a presented space that maps to BrTens.
-/
import Canon.Lemmas.PrTensor.BrTensLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartObjects
import Canon.PrTensor.Presentation.Proofs.DualLabels.PointProduct
import Canon.PrTensor.Presentation.Proofs.DualLabels.PointedPairs
import Canon.PrTensor.Presentation.Proofs.Duals.LabelledInverse
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ProductFamilies

/-!
# Duals of objects of a space over BrTens

Let a presented space map to one presented as `BrTens`, labels to labels. Its labels go to labels
of the category on points of `BrTens` with the same objects and morphisms as the usual ones, but
perhaps other comparisons of products. After a change by a scalar the two comparisons differ by
automorphisms that fix the labelled point, so are labelled themselves. Hence the zigzags that are
invertible in `BrTens` give duals above.

* `BraidedDualizability.DualLabels.Labels.twist`, `transfer`: labels with other comparisons.
* `BraidedDualizability.DualLabels.Labels.exists_exactPairing_of_functor`: duals above.
* `BraidedDualizability.RigidSpace.exists_exactPairing_of_carriesLabels`: duals of objects.
-/

noncomputable section

universe w' w v' u' v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability

namespace DualLabels.Labels

variable {k : Type u} [Field k] {R : SubBrTens k} {C : Type w} [Category.{w'} C]
  [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R)

section Twist

variable (ζ : ∀ X : R.Obj, L.obj X ≅ L.obj X)
  (hζ : ∀ {X Y : R.Obj} (D : R.One X Y), L.arr D ≫ (ζ Y).hom = (ζ X).hom ≫ L.arr D)
  (ν : 𝟙_ C ≅ L.obj ⟨BrTensCat.vect k, R.obj_vect⟩)

/-- The labels with another unit and products followed by a natural automorphism. -/
abbrev twist : Labels R C :=
  { L with
    vectIso := ν
    productIso := fun {_ _ Z} π => L.productIso π ≪≫ ζ Z
    productIso_naturality := fun p => by
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, L.productIso_naturality p,
        Category.assoc, Category.assoc, hζ] }

variable {X W W' : R.Obj} (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1)
  (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1)

/-- Twisted labels have invertible zigzags where the labels have. -/
theorem isIso_zigzags_twist (hr : IsIso (rightSnake (L.unit hR ρ) (L.counit hR π)))
    (hl : IsIso (leftSnake (L.unit hR ρ) (L.counit hR π))) :
    IsIso (rightSnake ((L.twist ζ hζ ν).unit hR ρ) ((L.twist ζ hζ ν).counit hR π)) ∧
      IsIso (leftSnake ((L.twist ζ hζ ν).unit hR ρ) ((L.twist ζ hζ ν).counit hR π)) := by
  have hu : (L.twist ζ hζ ν).unit hR ρ =
      (ν ≪≫ (ζ _).symm ≪≫ L.vectIso.symm).hom ≫ L.unit hR ρ := by
    have h := hζ (⟨coevaluation ρ, hR.one_of_toTensCat_eq X.2 R.obj_vect W'.2 rfl⟩ : R.One
      ⟨BrTensCat.vect k, R.obj_vect⟩ W')
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
    simp [twist, unit, ← reassoc_of% h]
  have hc : (L.twist ζ hζ ν).counit hR π =
      L.counit hR π ≫ (L.vectIso ≪≫ ζ _ ≪≫ ν.symm).hom := by
    have h := hζ (⟨evaluation π, hR.one_of_toTensCat_eq X.2 W.2 R.obj_vect rfl⟩ : R.One W
      ⟨BrTensCat.vect k, R.obj_vect⟩)
    simp [twist, counit, reassoc_of% h]
  rw [hu, hc]
  exact isIso_snakes_scalar _ _ hr hl

end Twist

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (L' : Labels R D) (G : D ⥤ C)
  [G.Monoidal] (e : ∀ X : R.Obj, G.obj (L'.obj X) ≅ L.obj X)
  (he : ∀ {X Y : R.Obj} (E : R.One X Y), G.map (L'.arr E) ≫ (e Y).hom = (e X).hom ≫ L.arr E)

/-- The labels with the unit and the comparisons of products carried over a monoidal functor. -/
abbrev transfer : Labels R C :=
  { L with
    vectIso := Functor.Monoidal.εIso G ≪≫ G.mapIso L'.vectIso ≪≫ e _
    productIso := fun {X Y Z} π => ((e X).symm ⊗ᵢ (e Y).symm) ≪≫
      Functor.Monoidal.μIso G (L'.obj X) (L'.obj Y) ≪≫ G.mapIso (L'.productIso π) ≪≫ e Z
    productIso_naturality := fun {X₁ X₂ X Y₁ Y₂ Y PX PY D E F} p => by
      have h₁ : L.arr D ≫ (e Y₁).inv = (e X₁).inv ≫ G.map (L'.arr D) := by
        rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
      have h₂ : L.arr E ≫ (e Y₂).inv = (e X₂).inv ≫ G.map (L'.arr E) := by
        rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
      simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
        Functor.mapIso_hom, tensorHom_comp_tensorHom_assoc, Category.assoc, h₁, h₂, ← he]
      rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc,
        ← G.map_comp_assoc, L'.productIso_naturality p, G.map_comp_assoc] }

variable [BraidedCategory D]

include he in
/-- Let a monoidal functor carry labels to labels up to comparisons of products, and let the
endomorphisms fixing a labelled point be labelled. When every object is labelled and the zigzags
below are invertible, every object above has a dual. -/
theorem exists_exactPairing_of_functor
    (hid : ∀ {x : D} (a : x ⟶ x), G.map a = 𝟙 (G.obj x) → IsIso a)
    (hess : ∀ x, ∃ X, Nonempty (L'.obj X ≅ x))
    (hfix : ∀ {X : R.Obj} (f : L.obj X ⟶ L.obj X), L.point hR X ≫ f = L.point hR X →
      ∃ E, L.arr E = f)
    (hz : ∀ X : R.Obj, ∃ (W W' : R.Obj) (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1)
      (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1),
      IsIso (rightSnake (L.unit hR ρ) (L.counit hR π)) ∧
        IsIso (leftSnake (L.unit hR ρ) (L.counit hR π)))
    (x : D) : ∃ y, Nonempty (ExactPairing x y) := by
  let V : R.Obj := ⟨BrTensCat.vect k, R.obj_vect⟩
  obtain ⟨U, -⟩ := exists_brRightUnitProduct (BrTensCat.vect k)
  let L₂ := L.transfer L' G e he
  let κ : L.obj V ≅ L.obj V := (L.productIso (X := V) (Y := V) (Z := V) U).symm ≪≫
    L₂.productIso (X := V) (Y := V) (Z := V) U
  let s : 𝟙_ C ≅ 𝟙_ C := L.vectIso ≪≫ κ ≪≫ L.vectIso.symm
  let ζ : ∀ X, L.obj X ≅ L.obj X := fun X => (λ_ _).symm ≪≫ whiskerRightIso s _ ≪≫ λ_ _
  have hζ : ∀ {X Y : R.Obj} (D : R.One X Y), L.arr D ≫ (ζ Y).hom = (ζ X).hom ≫ L.arr D := by
    intro X Y D
    simp only [ζ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have hV : (ζ V).hom = κ.hom := by
    rw [← cancel_epi L.vectIso.hom]
    exact (TensBridge.point_scalar s.hom L.vectIso.hom).trans (by simp [s])
  let L₁ := L.twist ζ hζ L₂.vectIso
  have hκ : ∀ {X Y Z : R.Obj} (π : BrTensCat.Product X.1 Y.1 Z.1),
      L.point hR Z ≫ (L₁.productIso π).inv ≫ (L₂.productIso π).hom = L.point hR Z := by
    intro X Y Z π
    have hU : (L₁.productIso (X := V) (Y := V) (Z := V) U).hom =
        (L₂.productIso (X := V) (Y := V) (Z := V) U).hom :=
      (congrArg (_ ≫ ·) hV).trans ((L.productIso (X := V) (Y := V) (Z := V) U).hom_inv_id_assoc _)
    have h₁ : (L.point hR X ⊗ₘ L.point hR Y) ≫ (L₁.productIso π).hom =
        (L₁.productIso (X := V) (Y := V) (Z := V) U).hom ≫ L.point hR Z :=
      L₁.point_productIso hR π U
    have h₂ : (L.point hR X ⊗ₘ L.point hR Y) ≫ (L₂.productIso π).hom =
        (L₂.productIso (X := V) (Y := V) (Z := V) U).hom ≫ L.point hR Z :=
      L₂.point_productIso hR π U
    rw [← cancel_epi (L₂.productIso (X := V) (Y := V) (Z := V) U).hom, ← h₂, ← hU,
      ← Category.assoc, ← h₁, Category.assoc, Iso.hom_inv_id_assoc]
  let Fr : ∀ (x : D) (X : R.Obj), (L₁.obj X ≅ G.obj x) → Prop := fun x X i =>
    ∃ i' : L'.obj X ≅ x, i.hom = (e X).inv ≫ G.map i'.hom
  refine L₁.exists_exactPairing_of_frames hR G Fr hid (fun x => ?_) (fun X => ?_) ?_ ?_ ?_
    (fun X => ?_) x
  · obtain ⟨X, ⟨i⟩⟩ := hess x
    exact ⟨X, (e X).symm ≪≫ G.mapIso i, i, rfl⟩
  · exact ⟨L'.obj X, (e X).symm ≪≫ G.mapIso (Iso.refl _), Iso.refl _, rfl⟩
  · exact ⟨L'.vectIso.symm, by simp [L₁, L₂]⟩
  · rintro x y X Y Z i j ⟨i', hi⟩ ⟨j', hj⟩ π
    obtain ⟨E, hE⟩ := hfix ((L₁.productIso π).inv ≫ (L₂.productIso π).hom) (hκ π)
    obtain ⟨E', hE'⟩ := hfix ((L₂.productIso π).inv ≫ (L₁.productIso π).hom) (by
      rw [← hκ π, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
        Category.comp_id, hκ π])
    have hG : ∀ E : R.One Z Z, G.map (L'.arr E) = (e Z).hom ≫ L.arr E ≫ (e Z).inv :=
      fun E => by rw [← reassoc_of% (he E), Iso.hom_inv_id, Category.comp_id]
    have := isIso_of_map_inverse G hid (L'.arr E) (L'.arr E')
      (by simp [hG, hE, hE']) (by simp [hG, hE, hE'])
    refine ⟨asIso (L'.arr E) ≪≫ (L'.productIso π).symm ≪≫ (i' ⊗ᵢ j'), ?_⟩
    simp [hG, hE, hi, hj, ← tensorHom_comp_tensorHom, L₂]
  · rintro x y X Y i j ⟨i', hi⟩ ⟨j', hj⟩ E
    refine ⟨i'.inv ≫ L'.arr E ≫ j'.hom, ?_⟩
    rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, hi, hj, Category.assoc, ← G.map_comp,
      Iso.hom_inv_id_assoc, G.map_comp, Iso.inv_comp_eq, ← reassoc_of% (he E),
      Iso.hom_inv_id_assoc]
  · obtain ⟨W, W', π, ρ, hr, hl⟩ := hz X
    obtain ⟨hr', hl'⟩ : IsIso (rightSnake (L₁.unit hR ρ) (L₁.counit hR π)) ∧
        IsIso (leftSnake (L₁.unit hR ρ) (L₁.counit hR π)) :=
      L.isIso_zigzags_twist hR ζ hζ L₂.vectIso π ρ hr hl
    obtain ⟨⟨r₁, -⟩, l₁, -⟩ := L₁.zigzags_fix hR π ρ
    obtain ⟨E, hE⟩ := hfix (X := X) (inv (rightSnake (L₁.unit hR ρ) (L₁.counit hR π)))
      ((IsIso.comp_inv_eq _).2 r₁.symm)
    obtain ⟨E', hE'⟩ := hfix (X := bopObj hR X)
      (inv (leftSnake (L₁.unit hR ρ) (L₁.counit hR π))) ((IsIso.comp_inv_eq _).2 l₁.symm)
    refine ⟨W, W', π, ρ, E, E', ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (congrArg (_ ≫ ·) hE).trans (IsIso.hom_inv_id _)
    · exact (congrArg (· ≫ _) hE).trans (IsIso.inv_hom_id _)
    · exact (congrArg (_ ≫ ·) hE').trans (IsIso.hom_inv_id _)
    · exact (congrArg (· ≫ _) hE').trans (IsIso.inv_hom_id _)

end DualLabels.Labels

namespace RigidSpace

open FramedPart FramedPointing

/-- Homotopy categories and categories on points of a natural map agree. -/
theorem map_comp_hoPointsFunctor {n : ℕ} {T' T : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}
    (hT' : IsSymmetricMonoidalComplete T') (hT : IsSymmetricMonoidalComplete T) (F : T' ⟶ T)
    (m : ℕ) :
    hoCat.map (F.app m) ⋙ hoPointsFunctor hT m =
      hoPointsFunctor hT' m ⋙ gammaFunctor (hoPointsMap hT'.1 hT.1 F) m := by
  have key : ∀ {K K' : SimplexCategoryᵒᵖ ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ} (e : K' = K)
      (hP : K ⋙ T'.obj m = K' ⋙ T'.obj m) (hQ : K ⋙ T.obj m = K' ⋙ T.obj m),
      Functor.whiskerLeft K (F.app m) ≫ eqToHom hQ =
        eqToHom hP ≫ Functor.whiskerLeft K' (F.app m) := by
    intro K K' e hP hQ
    subst e
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (Functor.assoc _ _ _).symm.trans ((congrArg (· ⋙ _)
    (toPoints_naturality (hT'.2 m) (hT.2 m) (F.app m))).trans ((Functor.assoc _ _ _).trans
      (Eq.trans (congrArg (toPoints (hT'.2 m) ⋙ ·) ?_) (Functor.assoc _ _ _).symm)))
  exact ((HoPoint.map_comp (zeroSliceMap' (F.app m))
      (eqToHom (slice_zero_zeroIndex (T.obj m)).symm)).symm.trans (congrArg HoPoint.map
        (key (congrArg Functor.op (sliceFunctor_zero_zeroIndex (n := n))) _ _))).trans
    (HoPoint.map_comp (hZ' := isSegalSpace_firstSlice hT'.1 m) _ _)

section Functors

variable {I J K L : Type*} [Category I] [Category J] [Category K] [Category L] {H : I ⥤ J}
  {Q : J ⥤ L} {Q' : I ⥤ K} {G : K ⥤ L} (hF : H ⋙ Q = Q' ⋙ G) {x y : I} {x' y' : J}
  (hx : H.obj x = x') (hy : H.obj y = y')

include hF hx in
/-- Objects along two equal composites. -/
theorem obj_eq_of_comp_eq : G.obj (Q'.obj x) = Q.obj x' := by
  subst hx
  exact (Functor.congr_obj hF x).symm

include hF in
/-- Morphisms along two equal composites. -/
theorem map_eq_of_comp_eq {c : x ⟶ y} {c' : x' ⟶ y'}
    (hc : H.map c ≫ eqToHom hy = eqToHom hx ≫ c') :
    G.map (Q'.map c) ≫ eqToHom (obj_eq_of_comp_eq hF hy) =
      eqToHom (obj_eq_of_comp_eq hF hx) ≫ Q.map c' := by
  subst hx hy
  have h := Functor.congr_hom hF c
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hc
  rw [Functor.comp_map, hc] at h
  simp [h]

end Functors

variable {k : Type u} [Field k] {S : SubBrTens k} {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P' : BrTensPresentation S A'} {P : BrTensPresentation (⊤ : SubBrTens k) A} {F : A' ⟶ A}
  (h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F)

/-- The image of a labelled object is labelled. -/
def labelIso (X : S.Obj) :
    (gammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F) 1).obj (Objects.objLabel P' X) ≅
      Objects.objLabel P ⟨X.1, trivial⟩ :=
  eqToIso (obj_eq_of_comp_eq (map_comp_hoPointsFunctor P'.monoidal P.monoidal F 1)
    (congrArg hoCat.mk (h.obj X)))

/-- The image of a labelled morphism is labelled. -/
theorem map_arrLabel {X Y : S.Obj} (C : S.One X Y) :
    (gammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F) 1).map (Objects.arrLabel P' C) ≫
        (labelIso h Y).hom =
      (labelIso h X).hom ≫
        Objects.arrLabel P (X := ⟨X.1, trivial⟩) (Y := ⟨Y.1, trivial⟩) ⟨C.1, trivial⟩ := by
  have hc := BrTensModel.hoCat_map_homMk_comp_eqToHom _ (h.obj X) (h.obj Y) (P'.one C)
  rw [h.one] at hc
  rw [labelIso, labelIso, eqToIso.hom, eqToIso.hom]
  exact map_eq_of_comp_eq (map_comp_hoPointsFunctor P'.monoidal P.monoidal F 1)
    (congrArg hoCat.mk (h.obj X)) (congrArg hoCat.mk (h.obj Y)) hc

section Fixing

open BrTensModel.Duals Canon.Bridge.PrTensorCells

attribute [local instance] brBraided

/-- An endomorphism fixing the point of an object is the label of a 1-morphism of every
sub-4-category with the algebras on that object. -/
theorem exists_arrLabel_eq_of_fixing {R : SubBrTens k} (hR : DualLabels.HasBopCells R)
    {X : R.Obj} (f : obj P X.1 ⟶ obj P X.1)
    (hf : pointHom P X.1 ≫ f = pointHom P X.1) :
    ∃ D : R.One X X,
      Objects.arrLabel P (X := ⟨X.1, trivial⟩) (Y := ⟨X.1, trivial⟩) ⟨D.1, trivial⟩ = f := by
  obtain ⟨Z, rfl⟩ := hom_surjective P f
  obtain ⟨φ, _, hφ, h⟩ := exists_hom_eq_restrictSource P Z ((hom_eq_iff P _ _).1
    ((hom_restrictSource_comp P (Objects.scalars X.1) (Objects.isCocontinuousLinear_scalars X.1)
      Z).symm.trans hf))
  exact ⟨⟨_, hR.one_of_toTensCat_eq X.2 X.2 X.2 rfl⟩, h.symm⟩

end Fixing

/-- **Duals of objects.** In a space presented as `RigidBrTens` with a map to one presented as
`BrTens`, labels to labels, every object has a dual as soon as the map detects invertible
endomorphisms. -/
theorem exists_exactPairing_of_carriesLabels (hS : S.IsRigidBrTens)
    (h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F)
    (hiso : ∀ {x : gammaLevel (hoPointsDiagram P'.monoidal.1) 1} (a : x ⟶ x),
      IsIso ((gammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F) 1).map a) → IsIso a) :
    letI := (segalDiagram_hoPointsDiagram P'.monoidal.1).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram P'.monoidal.1) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram P'.monoidal.1).monoidalCategory
  let := (segalDiagram_hoPointsDiagram P'.monoidal.1).symmetricCategory
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let := monoidalGammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F)
    (segalDiagram_hoPointsDiagram P'.monoidal.1) (segalDiagram_hoPointsDiagram P.monoidal.1)
  have hR := DualLabels.hasBopCells_of_isRigidBrTens hS
  let L := DualLabels.Labels.ofPresentation P (R := S) fun _ => trivial
  exact L.exists_exactPairing_of_functor hR (DualLabels.Labels.ofPresentation P' fun hD => hD)
    (gammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F) 1) (labelIso h) (map_arrLabel h)
    (fun a ha => hiso a (ha ▸ inferInstance)) (Objects.exists_objLabel_iso P')
    (fun f hf => exists_arrLabel_eq_of_fixing hR f hf) (fun X => by
      obtain ⟨W, W', π, ρ, D, E, ⟨h₁, h₂⟩, h₃, h₄⟩ :=
        BrTensModel.Duals.exists_inverse_zigzags P hR X
      exact ⟨W, W', π, ρ, ⟨_, h₁, h₂⟩, ⟨_, h₃, h₄⟩⟩)

end RigidSpace

end BraidedDualizability

end
