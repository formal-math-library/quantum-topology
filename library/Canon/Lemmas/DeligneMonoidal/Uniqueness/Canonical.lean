/-
Cells of a Deligne product that respect the identifications of pure tensors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.Lemmas.DelignePseudomonoid.Extension

/-!
# Canonical cells of a Deligne symmetric monoidal structure

A Deligne symmetric monoidal structure identifies the values of its 1-cells at pure tensors, for
example the value of the associator at `(x ⊠ y) ⊠ z` with `x ⊠ (y ⊠ z)`, and each of its 2-cells
respects these identifications.  Hence so does every pasting of such cells.  The classes below let
instance search verify this for a given pasting.

## Main definitions

* `Uniqueness.Carries F x y`: the value of the 1-cell `F` at `x` is identified with `y`.
* `Uniqueness.IsCanonical x η`: the component at `x` of the 2-cell `η` respects the identifications
  of the values of its two sides.

There are instances for composites, inverses and whiskerings, for the constraints of the bicategory,
and for the products and the constraint cells of a structure `V : DeligneSymMonBicat k`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat.Uniqueness

variable {k : Type w} [Field k] {C D E A : FinSemisimpleLinCat.{w, v, u} k}

/-- An identification of the value of the 1-cell `F` at the object `x` with `y`. -/
class Carries (F : C ⟶ D) (x : C) (y : outParam D.carrier) where
  /-- The identification. -/
  iso : F.functor.obj x ≅ y

/-- The component at `x` of the 2-cell `η` respects the identifications of the two values. -/
class Canonical (x : C) {F G : C ⟶ D} (η : F ⟶ G) {y : D} (hF : Carries F x y)
    (hG : Carries G x y) : Prop where
  out : NatTrans.app η x ≫ hG.iso.hom = hF.iso.hom

/-- The 2-cell `η` respects the identifications that instance search finds. -/
abbrev IsCanonical (x : C) {F G : C ⟶ D} (η : F ⟶ G) {y : D} [hF : Carries F x y]
    [hG : Carries G x y] : Prop :=
  Canonical x η hF hG

/-- Where nothing else is known the value of `F` at `x` is identified with itself. -/
instance (priority := 10) carriesSelf (F : C ⟶ D) (x : C) :
    Carries F x (F.functor.obj x) :=
  ⟨Iso.refl _⟩

instance carriesId (x : C) : Carries (𝟙 C) x x :=
  ⟨Iso.refl x⟩

instance carriesComp (F : C ⟶ D) (G : D ⟶ E) (x : C) (y : D) (z : E)
    [hF : Carries F x y] [hG : Carries G y z] : Carries (F ≫ G) x z :=
  ⟨G.functor.mapIso hF.iso ≪≫ hG.iso⟩

section Canonical

variable {F G H : C ⟶ D} {x : C} {y : D}

/-- Two 2-cells that respect the same identifications have the same component. -/
theorem Canonical.ext [hF : Carries F x y] [hG : Carries G x y] {η θ : F ⟶ G}
    (hη : Canonical x η hF hG) (hθ : Canonical x θ hF hG) : NatTrans.app η x = NatTrans.app θ x :=
  (cancel_mono hG.iso.hom).1 (hη.out.trans hθ.out.symm)

instance canonical_id (hF : Carries F x y) : Canonical x (𝟙 F) hF hF :=
  ⟨Category.id_comp _⟩

instance canonical_comp {η : F ⟶ G} {θ : G ⟶ H} {hF : Carries F x y} {hH : Carries H x y}
    [hG : Carries G x y] [hη : Canonical x η hF hG] [hθ : Canonical x θ hG hH] :
    Canonical x (η ≫ θ) hF hH :=
  ⟨(Category.assoc _ _ _).trans ((congrArg (NatTrans.app η x ≫ ·) hθ.out).trans hη.out)⟩

/-- The components of an invertible 2-cell and its inverse cancel. -/
theorem app_hom_inv (e : F ≅ G) (x : C) :
    NatTrans.app e.hom x ≫ NatTrans.app e.inv x = 𝟙 _ :=
  congrArg (fun t : F ⟶ F => NatTrans.app t x) e.hom_inv_id

/-- The components of the inverse of an invertible 2-cell and the cell cancel. -/
theorem app_inv_hom (e : F ≅ G) (x : C) :
    NatTrans.app e.inv x ≫ NatTrans.app e.hom x = 𝟙 _ :=
  congrArg (fun t : G ⟶ G => NatTrans.app t x) e.inv_hom_id

instance canonical_inv {e : F ≅ G} {hF : Carries F x y} {hG : Carries G x y}
    [h : Canonical x e.hom hF hG] : Canonical x e.inv hG hF :=
  ⟨by rw [← h.out, ← Category.assoc]
      exact (congrArg (· ≫ _) (app_inv_hom e x)).trans (Category.id_comp _)⟩

instance canonical_symm {e : F ≅ G} {hF : Carries F x y} {hG : Carries G x y}
    [h : Canonical x e.hom hF hG] : Canonical x e.symm.hom hG hF :=
  canonical_inv

instance canonical_trans {e : F ≅ G} {e' : G ≅ H} {hF : Carries F x y} {hH : Carries H x y}
    [hG : Carries G x y] [Canonical x e.hom hF hG] [Canonical x e'.hom hG hH] :
    Canonical x (e ≪≫ e').hom hF hH :=
  canonical_comp (θ := e'.hom)

/-- The composite of two invertible 2-cells that respect the identifications does so. -/
theorem Canonical.trans {e : F ≅ G} {e' : G ≅ H} {hF : Carries F x y} {hH : Carries H x y}
    [hG : Carries G x y] (h : Canonical x e.hom hF hG) (h' : Canonical x e'.hom hG hH) :
    Canonical x (e ≪≫ e').hom hF hH :=
  canonical_comp (θ := e'.hom)

instance canonical_refl (hF : Carries F x y) : Canonical x (Iso.refl F).hom hF hF :=
  canonical_id hF

end Canonical

section Whisker

variable {x : C} {y : D} {z : E}

instance canonical_whiskerLeft {K : C ⟶ D} {F G : D ⟶ E} {η : F ⟶ G} {hK : Carries K x y}
    {hF : Carries F y z} {hG : Carries G y z} [h : Canonical y η hF hG] :
    Canonical x (K ◁ η) (carriesComp K F x y z) (carriesComp K G x y z) :=
  ⟨by
    have nat : F.functor.map hK.iso.hom ≫ NatTrans.app η y =
        NatTrans.app η (K.functor.obj x) ≫ G.functor.map hK.iso.hom :=
      NatTrans.naturality η hK.iso.hom
    change NatTrans.app η (K.functor.obj x) ≫ G.functor.map hK.iso.hom ≫ hG.iso.hom =
      F.functor.map hK.iso.hom ≫ hF.iso.hom
    rw [← Category.assoc, ← nat, Category.assoc, h.out]⟩

instance canonical_whiskerRight {F G : C ⟶ D} {η : F ⟶ G} {K : D ⟶ E} {hF : Carries F x y}
    {hG : Carries G x y} {hK : Carries K y z} [h : Canonical x η hF hG] :
    Canonical x (η ▷ K) (carriesComp F K x y z) (carriesComp G K x y z) :=
  ⟨by
    change K.functor.map (NatTrans.app η x) ≫ K.functor.map hG.iso.hom ≫ hK.iso.hom =
      K.functor.map hF.iso.hom ≫ hK.iso.hom
    rw [← Category.assoc, ← Functor.map_comp, h.out]⟩

instance canonical_whiskerLeftIso {K : C ⟶ D} {F G : D ⟶ E} {e : F ≅ G} {hK : Carries K x y}
    {hF : Carries F y z} {hG : Carries G y z} [h : Canonical y e.hom hF hG] :
    Canonical x (whiskerLeftIso K e).hom (carriesComp K F x y z) (carriesComp K G x y z) :=
  canonical_whiskerLeft

instance canonical_whiskerRightIso {F G : C ⟶ D} {e : F ≅ G} {K : D ⟶ E} {hF : Carries F x y}
    {hG : Carries G x y} {hK : Carries K y z} [h : Canonical x e.hom hF hG] :
    Canonical x (whiskerRightIso e K).hom (carriesComp F K x y z) (carriesComp G K x y z) :=
  canonical_whiskerRight

instance canonical_associator {F : C ⟶ D} {G : D ⟶ E} {H : E ⟶ A} {w : A} {hF : Carries F x y}
    {hG : Carries G y z} {hH : Carries H z w} :
    Canonical x (α_ F G H).hom (carriesComp (F ≫ G) H x z w) (carriesComp F (G ≫ H) x y w) :=
  ⟨by
    change 𝟙 _ ≫ H.functor.map (G.functor.map hF.iso.hom) ≫
        H.functor.map hG.iso.hom ≫ hH.iso.hom =
      H.functor.map (G.functor.map hF.iso.hom ≫ hG.iso.hom) ≫ hH.iso.hom
    rw [Functor.map_comp, Category.assoc]
    exact Category.id_comp _⟩

instance canonical_leftUnitor {F : C ⟶ D} {hF : Carries F x y} :
    Canonical x (λ_ F).hom (carriesComp (𝟙 C) F x x y) hF :=
  ⟨by
    change 𝟙 _ ≫ hF.iso.hom = F.functor.map (𝟙 x) ≫ hF.iso.hom
    rw [CategoryTheory.Functor.map_id]⟩

instance canonical_rightUnitor {F : C ⟶ D} {hF : Carries F x y} :
    Canonical x (ρ_ F).hom (carriesComp F (𝟙 D) x y y) hF :=
  ⟨by
    change 𝟙 _ ≫ hF.iso.hom = hF.iso.hom ≫ 𝟙 y
    rw [Category.comp_id]
    exact Category.id_comp _⟩

end Whisker

section Inverse

variable {F : C ⟶ D} {G : D ⟶ C} {x : C} {y : D}

/-- An inverse 1-cell takes `y` back to `x`. -/
abbrev carriesInverse (u : 𝟙 C ≅ F ≫ G) (hF : Carries F x y) : Carries G y x :=
  ⟨G.functor.mapIso hF.iso.symm ≪≫ (appIso u x).symm⟩

/-- The unit of an equivalence respects the identifications. -/
theorem canonical_unit (u : 𝟙 C ≅ F ≫ G) (hF : Carries F x y) :
    letI := carriesInverse u hF
    Canonical x u.hom (carriesId x) (carriesComp F G x y x) :=
  letI := carriesInverse u hF
  ⟨by
    change NatTrans.app u.hom x ≫ G.functor.map hF.iso.hom ≫ G.functor.map hF.iso.inv ≫
      NatTrans.app u.inv x = 𝟙 x
    rw [← Category.assoc (G.functor.map hF.iso.hom), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (congrArg (NatTrans.app u.hom x ≫ ·) (Category.id_comp _)).trans (app_hom_inv u x)⟩

/-- The counit of an adjoint equivalence respects the identifications. -/
theorem canonical_counit {u : 𝟙 C ≅ F ≫ G} {c : G ≫ F ≅ 𝟙 D} (hF : Carries F x y)
    (h : leftZigzag u.hom c.hom = (λ_ F).hom ≫ (ρ_ F).inv) :
    letI := carriesInverse u hF
    Canonical y c.hom (carriesComp G F y x y) (carriesId y) :=
  letI := carriesInverse u hF
  ⟨by
    have h3 : NatTrans.app (α_ F G F ≪≫ whiskerRightIso (Iso.refl F) (G ≫ F)).hom x = 𝟙 _ := by
      change 𝟙 _ ≫ F.functor.map (G.functor.map (𝟙 (F.functor.obj x))) = 𝟙 _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    have h4 : F.functor.map (NatTrans.app u.hom x) ≫
        NatTrans.app (α_ F G F ≪≫ whiskerRightIso (Iso.refl F) (G ≫ F)).hom x ≫
          NatTrans.app c.hom (F.functor.obj x) = 𝟙 _ :=
      (congrArg (fun t => NatTrans.app t x) h).trans (Category.id_comp _)
    rw [h3] at h4
    have h1 : F.functor.map (NatTrans.app u.hom x) ≫ NatTrans.app c.hom (F.functor.obj x) = 𝟙 _ :=
      (congrArg (F.functor.map (NatTrans.app u.hom x) ≫ ·) (Category.id_comp _)).symm.trans h4
    have h7 : F.functor.map (NatTrans.app u.inv x) ≫ F.functor.map (NatTrans.app u.hom x) =
        𝟙 _ := by
      rw [← Functor.map_comp, app_inv_hom, CategoryTheory.Functor.map_id]
    have h6 : NatTrans.app c.hom (F.functor.obj x) = F.functor.map (NatTrans.app u.inv x) := by
      calc NatTrans.app c.hom (F.functor.obj x)
          = (F.functor.map (NatTrans.app u.inv x) ≫ F.functor.map (NatTrans.app u.hom x)) ≫
              NatTrans.app c.hom (F.functor.obj x) := by rw [h7]; exact (Category.id_comp _).symm
        _ = F.functor.map (NatTrans.app u.inv x) := by
          rw [Category.assoc, h1]; exact Category.comp_id _
    have nat : F.functor.map (G.functor.map hF.iso.inv) ≫
        NatTrans.app c.hom (F.functor.obj x) = NatTrans.app c.hom y ≫ hF.iso.inv :=
      NatTrans.naturality c.hom hF.iso.inv
    change NatTrans.app c.hom y ≫ 𝟙 y = F.functor.map (G.functor.map hF.iso.inv ≫
      NatTrans.app u.inv x) ≫ hF.iso.hom
    rw [Functor.map_comp, ← h6, nat, Category.assoc, Iso.inv_hom_id]
    rfl⟩

end Inverse

section Tensor

open DeligneBox (pureHom_comp pureHom_id)

variable {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)} (B : DeligneBox S)
  {C' C'' D' D'' : FinSemisimpleLinCat.{w, v, u} k} {x : C} {y : D} {x' : C'} {y' : D'}

/-- A pure tensor of morphisms with a composite in the second factor. -/
theorem pureHom_comp_right {x x' : C} {y y' y'' : D} (f : x ⟶ x') (g : y ⟶ y')
    (g' : y' ⟶ y'') : B.pureHom f (g ≫ g') = B.pureHom (𝟙 x) g ≫ B.pureHom f g' := by
  rw [← pureHom_comp, Category.id_comp]

/-- A pure tensor of morphisms with a composite in the first factor. -/
theorem pureHom_comp_left {x x' x'' : C} {y y' : D} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g : y ⟶ y') : B.pureHom (f ≫ f') g = B.pureHom f (𝟙 y) ≫ B.pureHom f' g := by
  rw [← pureHom_comp, Category.id_comp]

instance carriesTensor (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D) (x' : C') (y' : D')
    [hF : Carries F x x'] [hG : Carries G y y'] :
    Carries (S.tensorHom F G) (B.pure x y) (B.pure x' y') :=
  ⟨B.mapPure F G x y ≪≫ (B.box C' D').mapIso (Iso.prod hF.iso hG.iso)⟩

instance canonical_tensor₂ {F F' : C ⟶ C'} {G G' : D ⟶ D'} {η : F ⟶ F'} {θ : G ⟶ G'}
    {hF : Carries F x x'} {hF' : Carries F' x x'} {hG : Carries G y y'} {hG' : Carries G' y y'}
    [h : Canonical x η hF hF'] [h' : Canonical y θ hG hG'] :
    Canonical (B.pure x y) (S.tensor.map₂ (η ×ₘ θ)) (carriesTensor B F G x y x' y')
      (carriesTensor B F' G' x y x' y') :=
  ⟨by
    change NatTrans.app (S.tensor.map₂ (η ×ₘ θ)) (B.pure x y) ≫ (B.mapPure F' G' x y).hom ≫
      B.pureHom hF'.iso.hom hG'.iso.hom =
        (B.mapPure F G x y).hom ≫ B.pureHom hF.iso.hom hG.iso.hom
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (B.boxMap_map₂ η θ x y)).trans ?_
    rw [Category.assoc, ← h.out, ← h'.out, pureHom_comp]
    rfl⟩

instance canonical_tensorHomIso {F F' : C ⟶ C'} {G G' : D ⟶ D'} {e : F ≅ F'} {i : G ≅ G'}
    {hF : Carries F x x'} {hF' : Carries F' x x'} {hG : Carries G y y'} {hG' : Carries G' y y'}
    [h : Canonical x e.hom hF hF'] [h' : Canonical y i.hom hG hG'] :
    Canonical (B.pure x y) (S.tensorHomIso e i).hom (carriesTensor B F G x y x' y')
      (carriesTensor B F' G' x y x' y') :=
  canonical_tensor₂ B

instance canonical_tensorId (x : C) (y : D) :
    Canonical (B.pure x y) (S.tensorIdIso C D).hom (carriesTensor B (𝟙 C) (𝟙 D) x y x y)
      (carriesId (B.pure x y)) :=
  ⟨by
    have h : NatTrans.app (S.tensorIdIso C D).hom (B.pure x y) ≫ 𝟙 (B.pure x y) =
      (B.mapPure (𝟙 C) (𝟙 D) x y).hom ≫ B.pureHom (𝟙 x) (𝟙 y) := by
        rw [B.boxMap_id, pureHom_id]
        rfl
    exact h⟩

instance canonical_tensorator {F : C ⟶ C'} {F' : C' ⟶ C''} {G : D ⟶ D'} {G' : D' ⟶ D''}
    {x'' : C''} {y'' : D''} {hF : Carries F x x'} {hF' : Carries F' x' x''}
    {hG : Carries G y y'} {hG' : Carries G' y' y''} :
    Canonical (B.pure x y) (tensorator S.tensor F F' G G').hom
      (carriesComp (S.tensorHom F G) (S.tensorHom F' G') (B.pure x y) (B.pure x' y')
        (B.pure x'' y''))
      (carriesTensor B (F ≫ F') (G ≫ G') x y x'' y'') :=
  ⟨by
    have nat : (S.tensorHom F' G').functor.map (B.pureHom hF.iso.hom hG.iso.hom) ≫
        (B.mapPure F' G' x' y').hom = (B.mapPure F' G' _ _).hom ≫
          B.pureHom (F'.functor.map hF.iso.hom) (G'.functor.map hG.iso.hom) :=
      (B.boxMap F' G').hom.naturality (hF.iso.hom ×ₘ hG.iso.hom)
    change NatTrans.app (tensorator S.tensor F F' G G').hom (B.pure x y) ≫
        (B.mapPure (F ≫ F') (G ≫ G') x y).hom ≫
          B.pureHom (F'.functor.map hF.iso.hom ≫ hF'.iso.hom)
            (G'.functor.map hG.iso.hom ≫ hG'.iso.hom) =
      (S.tensorHom F' G').functor.map
          ((B.mapPure F G x y).hom ≫ B.pureHom hF.iso.hom hG.iso.hom) ≫
        (B.mapPure F' G' x' y').hom ≫ B.pureHom hF'.iso.hom hG'.iso.hom
    rw [pureHom_comp, Functor.map_comp, Category.assoc,
      reassoc_of% nat]
    have h := B.boxMap_comp F F' G G' x y
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) h).trans (Category.assoc _ _ _)⟩

end Tensor

section Structure

variable (V : DeligneSymMonBicat.{w, v, u} k) {C' D' E' : FinSemisimpleLinCat.{w, v, u} k}
  {x : C} {y : D} {z : E} {x' : C'} {y' : D'} {z' : E'}

open DeligneBox (pureHom_comp pureHom_id)

instance carriesAssoc (x : C) (y : D) (z : E) :
    Carries (V.monoidal.assocApp C D E) (V.box.pure (V.box.pure x y) z)
      (V.box.pure x (V.box.pure y z)) :=
  ⟨V.assocPure x y z⟩

instance canonical_assocNat {F : C ⟶ C'} {G : D ⟶ D'} {K : E ⟶ E'} {hF : Carries F x x'}
    {hG : Carries G y y'} {hK : Carries K z z'} :
    Canonical (V.box.pure (V.box.pure x y) z) (V.monoidal.assocNat F G K).hom
      (carriesComp (V.monoidal.tensorHom (V.monoidal.tensorHom F G) K)
        (V.monoidal.assocApp C' D' E') _ (V.box.pure (V.box.pure x' y') z') _)
      (carriesComp (V.monoidal.assocApp C D E)
        (V.monoidal.tensorHom F (V.monoidal.tensorHom G K)) _ (V.box.pure x (V.box.pure y z)) _) :=
  ⟨by
    have h1 := V.assocPure_map F G K x y z
    have h2 := V.assocPure_natural hF.iso.hom hG.iso.hom hK.iso.hom
    change NatTrans.app (V.monoidal.assocNat F G K).hom (V.box.pure (V.box.pure x y) z) ≫
        (V.monoidal.tensorHom F (V.monoidal.tensorHom G K)).functor.map
          (V.assocPure x y z).hom ≫
        (V.box.mapPure F (V.monoidal.tensorHom G K) x (V.box.pure y z)).hom ≫
          V.box.pureHom hF.iso.hom ((V.box.mapPure G K y z).hom ≫
            V.box.pureHom hG.iso.hom hK.iso.hom) =
      (V.monoidal.assocApp C' D' E').functor.map
          ((V.box.mapPure (V.monoidal.tensorHom F G) K (V.box.pure x y) z).hom ≫
            V.box.pureHom ((V.box.mapPure F G x y).hom ≫ V.box.pureHom hF.iso.hom hG.iso.hom)
              hK.iso.hom) ≫ (V.assocPure x' y' z').hom
    rw [pureHom_comp_right, pureHom_comp_left]
    refine Eq.trans ?_ (((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) h2.symm).trans ?_))
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact ((V.monoidal.assocApp C' D' E').functor.map_comp _ _).symm.trans
        (congrArg (V.monoidal.assocApp C' D' E').functor.map (Category.assoc _ _ _))⟩

instance carriesAssocInv (x : C) (y : D) (z : E) :
    Carries (V.monoidal.assocInvApp C D E) (V.box.pure x (V.box.pure y z))
      (V.box.pure (V.box.pure x y) z) :=
  carriesInverse (V.monoidal.assocUnitIso C D E) (carriesAssoc V x y z)

instance canonical_assocUnit : Canonical (V.box.pure (V.box.pure x y) z)
    (V.monoidal.assocUnitIso C D E).hom (carriesId _)
    (carriesComp (V.monoidal.assocApp C D E) (V.monoidal.assocInvApp C D E) _
      (V.box.pure x (V.box.pure y z)) _) :=
  canonical_unit _ _

instance canonical_assocCounit : Canonical (V.box.pure x (V.box.pure y z))
    (V.monoidal.assocCounitIso C D E).hom
    (carriesComp (V.monoidal.assocInvApp C D E) (V.monoidal.assocApp C D E) _
      (V.box.pure (V.box.pure x y) z) _) (carriesId _) :=
  canonical_counit (carriesAssoc V x y z) (V.monoidal.assocAdjunction C D E).left_triangle

instance carriesLeft (x : C) :
    Carries (V.monoidal.tensorUnit.lApp C) (V.box.pure V.unitObj x) x :=
  ⟨V.leftPure x⟩

instance canonical_leftNat {F : C ⟶ C'} {hF : Carries F x x'} :
    Canonical (V.box.pure V.unitObj x) (V.monoidal.tensorUnit.lNat F).hom
      (carriesComp (V.monoidal.tensorHom (𝟙 V.monoidal.tensorUnit.unit) F)
        (V.monoidal.tensorUnit.lApp C') _ (V.box.pure V.unitObj x') _)
      (carriesComp (V.monoidal.tensorUnit.lApp C) F _ x _) :=
  ⟨by
    have h1 := V.leftPure_map F x
    have h2 := V.leftPure_natural hF.iso.hom
    change NatTrans.app (V.monoidal.tensorUnit.lNat F).hom (V.box.pure V.unitObj x) ≫
        F.functor.map (V.leftPure x).hom ≫ hF.iso.hom =
      (V.monoidal.tensorUnit.lApp C').functor.map
          ((V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) F V.unitObj x).hom ≫
            V.box.pureHom (𝟙 V.unitObj) hF.iso.hom) ≫ (V.leftPure x').hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2.symm).trans ?_)))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((V.monoidal.tensorUnit.lApp C').functor.map_comp _ _).symm⟩

instance carriesRight (x : C) :
    Carries (V.monoidal.tensorUnit.rApp C) (V.box.pure x V.unitObj) x :=
  ⟨V.rightPure x⟩

instance canonical_rightNat {F : C ⟶ C'} {hF : Carries F x x'} :
    Canonical (V.box.pure x V.unitObj) (V.monoidal.tensorUnit.rNat F).hom
      (carriesComp (V.monoidal.tensorHom F (𝟙 V.monoidal.tensorUnit.unit))
        (V.monoidal.tensorUnit.rApp C') _ (V.box.pure x' V.unitObj) _)
      (carriesComp (V.monoidal.tensorUnit.rApp C) F _ x _) :=
  ⟨by
    have h1 := V.rightPure_map F x
    have h2 := V.rightPure_natural hF.iso.hom
    change NatTrans.app (V.monoidal.tensorUnit.rNat F).hom (V.box.pure x V.unitObj) ≫
        F.functor.map (V.rightPure x).hom ≫ hF.iso.hom =
      (V.monoidal.tensorUnit.rApp C').functor.map
          ((V.box.mapPure F (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj).hom ≫
            V.box.pureHom hF.iso.hom (𝟙 V.unitObj)) ≫ (V.rightPure x').hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2.symm).trans ?_)))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((V.monoidal.tensorUnit.rApp C').functor.map_comp _ _).symm⟩

instance carriesRightInv (x : C) :
    Carries (V.monoidal.tensorUnit.rInvApp C) x (V.box.pure x V.unitObj) :=
  carriesInverse (V.monoidal.tensorUnit.rUnitIso C).symm (carriesRight V x)

instance canonical_rightUnit : Canonical (V.box.pure x V.unitObj)
    (V.monoidal.tensorUnit.rUnitIso C).hom
    (carriesComp (V.monoidal.tensorUnit.rApp C) (V.monoidal.tensorUnit.rInvApp C) _ x _)
    (carriesId _) :=
  have := canonical_unit (V.monoidal.tensorUnit.rUnitIso C).symm (carriesRight V x)
  canonical_inv (e := (V.monoidal.tensorUnit.rUnitIso C).symm)

instance canonical_rightCounit : Canonical x (V.monoidal.tensorUnit.rCounitIso C).hom
    (carriesComp (V.monoidal.tensorUnit.rInvApp C) (V.monoidal.tensorUnit.rApp C) _
      (V.box.pure x V.unitObj) _) (carriesId _) :=
  canonical_counit (carriesRight V x)
    (V.monoidal.tensorUnit.rightUnitor.appAdjunction C).left_triangle

instance carriesBraid (x : C) (y : D) :
    Carries (V.symmetric.braiding.bApp C D) (V.box.pure x y) (V.box.pure y x) :=
  ⟨V.braidPure x y⟩

instance canonical_braidNat {F : C ⟶ C'} {G : D ⟶ D'} {hF : Carries F x x'} {hG : Carries G y y'} :
    Canonical (V.box.pure x y) (V.symmetric.braiding.bNat F G).hom
      (carriesComp (V.monoidal.tensorHom F G) (V.symmetric.braiding.bApp C' D') _
        (V.box.pure x' y') _)
      (carriesComp (V.symmetric.braiding.bApp C D) (V.monoidal.tensorHom G F) _
        (V.box.pure y x) _) :=
  ⟨by
    have h1 := V.braidPure_map F G x y
    have h2 := V.braidPure_natural hF.iso.hom hG.iso.hom
    change NatTrans.app (V.symmetric.braiding.bNat F G).hom (V.box.pure x y) ≫
        (V.monoidal.tensorHom G F).functor.map (V.braidPure x y).hom ≫
          (V.box.mapPure G F y x).hom ≫ V.box.pureHom hG.iso.hom hF.iso.hom =
      (V.symmetric.braiding.bApp C' D').functor.map
          ((V.box.mapPure F G x y).hom ≫ V.box.pureHom hF.iso.hom hG.iso.hom) ≫
        (V.braidPure x' y').hom
    refine Eq.trans ?_ (((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) h2.symm).trans ?_))
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact ((V.symmetric.braiding.bApp C' D').functor.map_comp _ _).symm⟩

instance carriesBraidInv (x : C) (y : D) :
    Carries (V.symmetric.braiding.bInvApp C D) (V.box.pure y x) (V.box.pure x y) :=
  carriesInverse (braidUnitIso V.symmetric.braiding C D) (carriesBraid V x y)

instance canonical_braidCounit : Canonical (V.box.pure y x)
    (V.symmetric.braiding.bCounitIso C D).hom
    (carriesComp (V.symmetric.braiding.bInvApp C D) (V.symmetric.braiding.bApp C D) _
      (V.box.pure x y) _) (carriesId _) :=
  canonical_counit (u := braidUnitIso V.symmetric.braiding C D) (carriesBraid V x y)
    (V.symmetric.braiding.bAdjunction C D).left_triangle

instance canonical_syllepsis : Canonical (V.box.pure x y) (V.symmetric.syllepsis.app C D).hom
    (carriesBraid V x y) (carriesBraidInv V y x) :=
  ⟨V.syllepsis_pure x y⟩

instance canonical_fullTwist : Canonical (V.box.pure x y)
    (V.symmetric.syllepsis.fullTwistIso C D).hom
    (carriesComp (V.symmetric.braiding.bApp C D) (V.symmetric.braiding.bApp D C) _
      (V.box.pure y x) _) (carriesId _) := by
  delta Syllepsis.fullTwistIso
  infer_instance

variable {t : A}

/-- A functor preserves composites, before a further morphism. -/
theorem map_comp₂ (F : C ⟶ D) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) {d : D}
    (h : F.functor.obj c ⟶ d) :
    F.functor.map (f ≫ g) ≫ h = F.functor.map f ≫ F.functor.map g ≫ h := by
  rw [Functor.map_comp, Category.assoc]

instance canonical_pentagonator : IsCanonical (V.box.pure (V.box.pure (V.box.pure x y) z) t)
    (V.monoidal.pentagonator.app C D E A).hom :=
  ⟨(V.pentagonator_pure x y z t).trans (map_comp₂ _ _ _ _)⟩

instance canonical_middle : IsCanonical (V.box.pure (V.box.pure x V.unitObj) y)
    (V.monoidal.twoUnitors.middleApp C D).hom :=
  ⟨V.middleUnitor_pure x y⟩

instance canonical_hexR : IsCanonical (V.box.pure (V.box.pure x y) z)
    (V.symmetric.hexagonators.hexR C D E).hom :=
  ⟨Eq.trans (congrArg (NatTrans.app (V.symmetric.hexagonators.hexR C D E).hom _ ≫ ·)
    (map_comp₂ _ _ _ _).symm) ((V.hexR_pure x y z).trans (map_comp₂ _ _ _ _))⟩

instance canonical_hexS : IsCanonical (V.box.pure x (V.box.pure y z))
    (V.symmetric.hexagonators.hexS C D E).hom :=
  ⟨Eq.trans (congrArg (NatTrans.app (V.symmetric.hexagonators.hexS C D E).hom _ ≫ ·)
    (map_comp₂ _ _ _ _).symm) ((V.hexS_pure x y z).trans (map_comp₂ _ _ _ _))⟩

end Structure

end CategoryTheory.FinSemisimpleLinCat.Uniqueness
