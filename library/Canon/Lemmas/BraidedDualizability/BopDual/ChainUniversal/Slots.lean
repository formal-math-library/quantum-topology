/-
The slots of a zigzag frame.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.Lemmas.BraidedDualizability.BopDual.Universal.Slots
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The slots of a zigzag frame

On a zigzag frame the functor `(y, z) ↦ middle (y, (𝟙, z))` (`outerTriples`) extends to a
section `ι` of the
action of the middle category on the unit of the second algebra (`exists_frameSection`). With
`j d = middle (𝟙, (d, 𝟙))` these are slots of a chain (`frameSlots`), so that the middle slot
slides into the first one.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor TensDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}

attribute [local instance] sectLMonoidal sectRMonoidal endofunctorMonoidalCategory
  PrTensorLemmas.constUnitMonoidalB TensorCat.prodFstMonoidal TensorCat.prodSndMonoidal
  CentralAlg.leftAction CentralAlg.rightAction regularPairMonoidal

variable (fr : ZigzagFrame A X I J)

/-- The central functor of the first algebra for the middle category, without half-braidings. -/
def middleRight (I : CentralAlg A X) : X.carrier ⥤ I.carrier :=
  (I.right : X.carrier ⥤ Center I.carrier) ⋙ Center.forget I.carrier

/-- The central functor of the second algebra for the middle category, without half-braidings. -/
def middleLeft (J : CentralAlg X A) : X.carrier ⥤ J.carrier :=
  J.left ⋙ Center.forget J.carrier

/-- The generators with neutral middle slot. -/
@[reducible, simps]
noncomputable def outerTriples : A.carrier × A.carrier ⥤ X.carrier where
  obj y := fr.middle.obj (y.1, (𝟙_ A.carrier, y.2))
  map f := fr.middle.map (Prod.mkHom f.1 (Prod.mkHom (𝟙 _) f.2))
  map_id y := fr.middle.map_id _
  map_comp f g := by
    rw [← fr.middle.map_comp]
    congr 1
    ext <;> simp

/-- The middle slot as a functor to the middle category. -/
@[reducible, simps]
noncomputable def middleSlot : A.carrier ⥤ X.carrier where
  obj d := fr.middle.obj (𝟙_ A.carrier, (d, 𝟙_ A.carrier))
  map g := fr.middle.map (Prod.mkHom (𝟙 _) (Prod.mkHom g (𝟙 _)))
  map_id d := fr.middle.map_id _
  map_comp f g := by
    rw [← fr.middle.map_comp]
    congr 1
    ext <;> simp

/-- The first algebra at a generator of the middle category. -/
noncomputable def firstAt (v : A.carrier × (A.carrier × A.carrier)) :
    fr.first.obj (v.1, v.2.1 ⊗ v.2.2) ≅ (middleRight I).obj (fr.middle.obj v) :=
  fr.firstMiddle.iso.app v

/-- The isomorphism at a generator is natural. -/
theorem firstAt_naturality {v v' : A.carrier × (A.carrier × A.carrier)} (f : v ⟶ v') :
    fr.first.map (Prod.mkHom f.1 (f.2.1 ⊗ₘ f.2.2)) ≫ (firstAt fr v').hom =
      (firstAt fr v).hom ≫ (middleRight I).map (fr.middle.map f) :=
  fr.firstMiddle.iso.hom.naturality f

/-- The second algebra at a generator of the middle category. -/
noncomputable def secondAt (v : A.carrier × (A.carrier × A.carrier)) :
    fr.second.obj (v.1 ⊗ v.2.1, v.2.2) ≅ (middleLeft J).obj (fr.middle.obj v) :=
  fr.secondMiddle.iso.app v

/-- The isomorphism at a generator is natural. -/
theorem secondAt_naturality {v v' : A.carrier × (A.carrier × A.carrier)} (f : v ⟶ v') :
    fr.second.map (Prod.mkHom (f.1 ⊗ₘ f.2.1) f.2.2) ≫ (secondAt fr v').hom =
      (secondAt fr v).hom ≫ (middleLeft J).map (fr.middle.map f) :=
  fr.secondMiddle.iso.hom.naturality f

/-- Acting on the unit of the second algebra, a triple with neutral middle slot gives back its
outer slots. -/
noncomputable def outerSectionIso :
    (outerTriples fr) ⋙ middleLeft J ⋙ tensorRight (𝟙_ J.carrier) ≅ fr.second :=
  NatIso.ofComponents
    (fun y => ρ_ _ ≪≫ (secondAt fr (y.1, (𝟙_ _, y.2))).symm ≪≫
      fr.second.mapIso (Iso.prod (ρ_ y.1) (Iso.refl y.2)))
    (fun {y y'} f => by
      have h := secondAt_naturality fr (Prod.mkHom f.1 (Prod.mkHom (𝟙 (𝟙_ A.carrier)) f.2) :
        (y.1, (𝟙_ A.carrier, y.2)) ⟶ (y'.1, (𝟙_ A.carrier, y'.2)))
      simp only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app,
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
        rightUnitor_naturality_assoc]
      congr 1
      rw [← cancel_epi (secondAt fr (y.1, (𝟙_ A.carrier, y.2))).hom, ← reassoc_of% h,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext <;> simp)

/-- The frame has a section of the action of the middle category on the unit of the second
algebra that extends the triples with neutral middle slot. -/
theorem exists_frameSection
    (hmid : IsCocontinuousBilinear k (Functor.curry.obj (outerTriples fr))) :
    ∃ (ι : J.carrier ⥤ X.carrier), IsCocontinuousLinear k ι ∧
      Nonempty (fr.second ⋙ ι ≅ outerTriples fr) ∧
      Nonempty (ι ⋙ middleLeft J ⋙ tensorRight (𝟙_ J.carrier) ≅ 𝟭 J.carrier) := by
  have : IsLocallyPresentable.{u} X.carrier := X.isPrTensor.locallyPresentable
  have : IsLocallyPresentable.{u} J.carrier := J.toTensCat.isPrTensor.locallyPresentable
  have := fr.second_universal.isEquivalence X.carrier
  let P := postcompBilinear k X.carrier (Functor.curry.obj fr.second)
    fr.second_universal.isCocontinuousBilinear
  let K : (cocontinuousBilinear k A.carrier A.carrier X.carrier).FullSubcategory := ⟨_, hmid⟩
  let G := P.objPreimage K
  let i := (ObjectProperty.ι _).mapIso (P.objObjPreimageIso K)
  let e : fr.second ⋙ G.obj ≅ outerTriples fr :=
    Functor.fullyFaithfulCurry.preimageIso (NatIso.ofComponents
      (fun a => NatIso.ofComponents (fun b => (i.app a).app b)
        (fun g => (i.app a).hom.naturality g))
      (fun f => NatTrans.ext (funext fun b => congrArg (fun t => t.app b) (i.hom.naturality f))))
  have hl : IsCocontinuousLinear k (middleLeft J ⋙ tensorRight (𝟙_ J.carrier)) :=
    (PrTensorLemmas.isCocontinuousLinear_left_forget J).comp k
      (J.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (𝟙_ J.carrier))
  let E : fr.second ⋙ (G.obj ⋙ middleLeft J ⋙ tensorRight (𝟙_ J.carrier)) ≅
      fr.second ⋙ 𝟭 J.carrier :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫ outerSectionIso fr ≪≫
      fr.second.rightUnitor.symm
  obtain ⟨γ, -⟩ := ((isCocontDense_product fr.second_universal).of_iso
    (Functor.currying.counitIso.app fr.second)).exists_natIso (L := J.carrier)
      (G.property.comp k hl) (isCocontinuousLinear_id k) (fun y => E.app y)
      (fun f => E.hom.naturality f)
  exact ⟨G.obj, G.property, ⟨e⟩, ⟨γ⟩⟩

/-- The section as a section of the action. -/
@[reducible]
noncomputable def frameActionSection (ι : J.carrier ⥤ X.carrier)
    (γ : ι ⋙ middleLeft J ⋙ tensorRight (𝟙_ J.carrier) ≅ 𝟭 J.carrier) :
    ActionSection X.carrier J.carrier where
  e := 𝟙_ J.carrier
  ι := ι
  iso n := γ.app n
  iso_naturality f := γ.hom.naturality f

variable {ι : J.carrier ⥤ X.carrier} (e : fr.second ⋙ ι ≅ outerTriples fr)

/-- The second slot of the first algebra comes from the middle slot. -/
noncomputable def frameSplit (a d : A.carrier) :
    fr.first.obj (a, d) ≅
      fr.first.obj (a, 𝟙_ A.carrier) ⊗ (middleRight I).obj ((middleSlot fr).obj d) :=
  fr.first.mapIso (Iso.prod (ρ_ a).symm ((ρ_ d).symm ≪≫ (λ_ _).symm)) ≪≫
    (Functor.Monoidal.μIso fr.first (a, 𝟙_ A.carrier) (𝟙_ A.carrier, d ⊗ 𝟙_ A.carrier)).symm ≪≫
      whiskerLeftIso _ (firstAt fr (𝟙_ A.carrier, (d, 𝟙_ A.carrier)))

/-- The splitting is natural. -/
theorem frameSplit_naturality {a a' d d' : A.carrier} (f : a ⟶ a') (g : d ⟶ d') :
    fr.first.map (Prod.mkHom f g) ≫ (frameSplit fr a' d').hom =
      (frameSplit fr a d).hom ≫ (fr.first.map (Prod.mkHom f (𝟙 (𝟙_ A.carrier))) ⊗ₘ
        (middleRight I).map ((middleSlot fr).map g)) := by
  have h : fr.first.map (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (g ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
      (firstAt fr (𝟙_ A.carrier, (d', 𝟙_ A.carrier))).hom =
        (firstAt fr (𝟙_ A.carrier, (d, 𝟙_ A.carrier))).hom ≫
          (middleRight I).map ((middleSlot fr).map g) :=
    firstAt_naturality fr (Prod.mkHom (𝟙 _) (Prod.mkHom g (𝟙 _)))
  simp only [frameSplit, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← h,
    ← Category.comp_id (fr.first.map (Prod.mkHom f (𝟙 (𝟙_ A.carrier)))),
    ← tensorHom_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  ext
  · simp
  · simp only [prod_comp_snd, Iso.prod_hom, Iso.trans_hom, Iso.symm_hom, prodMonoidal_tensorHom,
      tensorHom_id, id_tensorHom, whiskerRight_id, Category.assoc]
    monoidal

/-- The middle slot, pushed to the second algebra. -/
noncomputable def secondSlot (d : A.carrier) :
    (middleLeft J).obj ((middleSlot fr).obj d) ⊗ 𝟙_ J.carrier ≅
      fr.second.obj (d, 𝟙_ A.carrier) :=
  ρ_ _ ≪≫ (secondAt fr (𝟙_ A.carrier, (d, 𝟙_ A.carrier))).symm ≪≫
    fr.second.mapIso (Iso.prod (λ_ d) (Iso.refl _))

/-- The pushed slot is natural. -/
theorem secondSlot_naturality {d d' : A.carrier} (g : d ⟶ d') :
    (middleLeft J).map ((middleSlot fr).map g) ▷ 𝟙_ J.carrier ≫ (secondSlot fr d').hom =
      (secondSlot fr d).hom ≫ fr.second.map (Prod.mkHom g (𝟙 (𝟙_ A.carrier))) := by
  have h : fr.second.map (Prod.mkHom (𝟙 (𝟙_ A.carrier) ⊗ₘ g) (𝟙 (𝟙_ A.carrier))) ≫
      (secondAt fr (𝟙_ A.carrier, (d', 𝟙_ A.carrier))).hom =
        (secondAt fr (𝟙_ A.carrier, (d, 𝟙_ A.carrier))).hom ≫
          (middleLeft J).map ((middleSlot fr).map g) :=
    secondAt_naturality fr (Prod.mkHom (𝟙 _) (Prod.mkHom g (𝟙 _)))
  simp only [secondSlot, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    rightUnitor_naturality_assoc]
  congr 1
  rw [← cancel_epi (secondAt fr (𝟙_ A.carrier, (d, 𝟙_ A.carrier))).hom, ← reassoc_of% h,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext <;> simp

/-- An outer slot of the middle category in the first algebra. -/
noncomputable def firstOuter (d : A.carrier) :
    (middleRight I).obj ((outerTriples fr).obj (d, 𝟙_ A.carrier)) ≅
      fr.first.obj (d, 𝟙_ A.carrier) :=
  (firstAt fr (d, (𝟙_ A.carrier, 𝟙_ A.carrier))).symm ≪≫
    fr.first.mapIso (Iso.prod (Iso.refl d) (λ_ (𝟙_ A.carrier)))

/-- The outer slot is natural. -/
theorem firstOuter_naturality {d d' : A.carrier} (g : d ⟶ d') :
    (middleRight I).map ((outerTriples fr).map (Prod.mkHom g (𝟙 (𝟙_ A.carrier)))) ≫
        (firstOuter fr d').hom =
      (firstOuter fr d).hom ≫ fr.first.map (Prod.mkHom g (𝟙 (𝟙_ A.carrier))) := by
  have h : fr.first.map (Prod.mkHom g (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
      (firstAt fr (d', (𝟙_ A.carrier, 𝟙_ A.carrier))).hom =
        (firstAt fr (d, (𝟙_ A.carrier, 𝟙_ A.carrier))).hom ≫
          (middleRight I).map ((outerTriples fr).map (Prod.mkHom g (𝟙 (𝟙_ A.carrier)))) :=
    firstAt_naturality fr (Prod.mkHom g (Prod.mkHom (𝟙 _) (𝟙 _)))
  simp only [firstOuter, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← cancel_epi (firstAt fr (d, (𝟙_ A.carrier, 𝟙_ A.carrier))).hom, ← reassoc_of% h,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext <;> simp

/-- The middle slot, pushed to the second algebra and back, is a first slot. -/
noncomputable def slideAt (d : A.carrier) :
    (middleRight I).obj (ι.obj ((middleLeft J).obj ((middleSlot fr).obj d) ⊗ 𝟙_ J.carrier)) ≅
      fr.first.obj (d, 𝟙_ A.carrier) :=
  (middleRight I).mapIso (ι.mapIso (secondSlot fr d) ≪≫ e.app (d, 𝟙_ A.carrier)) ≪≫
    firstOuter fr d

/-- The slid slot is natural. -/
theorem slideAt_naturality {d d' : A.carrier} (g : d ⟶ d') :
    (middleRight I).map (ι.map ((middleLeft J).map ((middleSlot fr).map g) ▷ 𝟙_ J.carrier)) ≫
        (slideAt fr e d').hom =
      (slideAt fr e d).hom ≫ fr.first.map (Prod.mkHom g (𝟙 (𝟙_ A.carrier))) := by
  have h : ι.map (fr.second.map (Prod.mkHom g (𝟙 (𝟙_ A.carrier)))) ≫
      e.hom.app (d', 𝟙_ A.carrier) = e.hom.app (d, 𝟙_ A.carrier) ≫
        (outerTriples fr).map (Prod.mkHom g (𝟙 (𝟙_ A.carrier))) := e.hom.naturality _
  have h' : ι.map ((middleLeft J).map ((middleSlot fr).map g) ▷ 𝟙_ J.carrier) ≫
      (ι.mapIso (secondSlot fr d') ≪≫ e.app (d', 𝟙_ A.carrier)).hom =
        (ι.mapIso (secondSlot fr d) ≪≫ e.app (d, 𝟙_ A.carrier)).hom ≫
          (outerTriples fr).map (Prod.mkHom g (𝟙 (𝟙_ A.carrier))) := by
    change _ ≫ ι.map _ ≫ e.hom.app _ = (ι.map _ ≫ e.hom.app _) ≫ _
    rw [← Functor.map_comp_assoc, secondSlot_naturality, Functor.map_comp_assoc, h,
      Category.assoc]
  simp only [slideAt, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h'
  rw [← Functor.map_comp_assoc, h', Functor.map_comp_assoc, firstOuter_naturality]

/-- The middle slot slides into the first one. -/
noncomputable def frameSlide (a d : A.carrier) :
    fr.first.obj (a, 𝟙_ A.carrier) ⊗
        (middleRight I).obj (ι.obj ((middleLeft J).obj ((middleSlot fr).obj d) ⊗ 𝟙_ J.carrier)) ≅
      fr.first.obj (a ⊗ d, 𝟙_ A.carrier) :=
  whiskerLeftIso _ (slideAt fr e d) ≪≫
    Functor.Monoidal.μIso fr.first (a, 𝟙_ A.carrier) (d, 𝟙_ A.carrier) ≪≫
      fr.first.mapIso (Iso.prod (Iso.refl (a ⊗ d)) (λ_ (𝟙_ A.carrier)))

/-- The slide is natural. -/
theorem frameSlide_naturality {a a' d d' : A.carrier} (f : a ⟶ a') (g : d ⟶ d') :
    (fr.first.map (Prod.mkHom f (𝟙 (𝟙_ A.carrier))) ⊗ₘ (middleRight I).map (ι.map
        ((middleLeft J).map ((middleSlot fr).map g) ▷ 𝟙_ J.carrier))) ≫
          (frameSlide fr e a' d').hom =
      (frameSlide fr e a d).hom ≫ fr.first.map (Prod.mkHom (f ⊗ₘ g) (𝟙 (𝟙_ A.carrier))) := by
  simp only [frameSlide, Iso.trans_hom, whiskerLeftIso_hom, Functor.Monoidal.μIso_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    slideAt_naturality, ← Category.id_comp (fr.first.map (Prod.mkHom f _)),
    ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 3
  ext <;> simp

include e in
/-- Values of the section are closed under tensor products. -/
theorem exists_tensor_section (hι : IsCocontinuousLinear k ι) (n n' : J.carrier) :
    Nonempty (ι.obj n ⊗ ι.obj n' ≅ ι.obj (n ⊗ n')) := by
  have : IsLocallyPresentable.{u} X.carrier := X.isPrTensor.locallyPresentable
  have hS := (isCocontDense_product fr.second_universal).of_iso
    (Functor.currying.counitIso.app fr.second)
  let F : J.carrier ⥤ J.carrier ⥤ X.carrier :=
    ι ⋙ curriedTensor X.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj ι
  let G : J.carrier ⥤ J.carrier ⥤ X.carrier :=
    curriedTensor J.carrier ⋙ (Functor.whiskeringRight _ _ _).obj ι
  have hX := X.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hF : IsCocontinuousBilinear k F :=
    ⟨fun a => hι.comp k (hX.1 (ι.obj a)), fun b => hι.comp k (hX.2 (ι.obj b))⟩
  have hG : IsCocontinuousBilinear k G := isCocontinuousBilinear_comp
    J.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor hι
  let μS (x y : A.carrier × A.carrier) := Functor.Monoidal.μIso fr.second x y
  let ν (x y : A.carrier × A.carrier) :
      (outerTriples fr).obj x ⊗ (outerTriples fr).obj y ≅ (outerTriples fr).obj (x ⊗ y) :=
    Functor.Monoidal.μIso fr.middle (x.1, (𝟙_ A.carrier, x.2)) (y.1, (𝟙_ A.carrier, y.2)) ≪≫
      fr.middle.mapIso (Iso.prod (Iso.refl (x.1 ⊗ y.1))
        (Iso.prod (λ_ (𝟙_ A.carrier)) (Iso.refl (x.2 ⊗ y.2))))
  have hν : ∀ {x x' y y' : A.carrier × A.carrier} (f : x ⟶ x') (g : y ⟶ y'),
      ((outerTriples fr).map f ⊗ₘ (outerTriples fr).map g) ≫ (ν x' y').hom =
        (ν x y).hom ≫ (outerTriples fr).map (f ⊗ₘ g) := by
    intro x x' y y' f g
    simp only [ν, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc,
      Functor.LaxMonoidal.μ_natural_assoc, ← Functor.map_comp]
    congr 2
    ext <;> simp
  let θ (x y : A.carrier × A.carrier) :
      (F.obj (fr.second.obj x)).obj (fr.second.obj y) ≅
        (G.obj (fr.second.obj x)).obj (fr.second.obj y) :=
    tensorIso (e.app x) (e.app y) ≪≫ ν x y ≪≫ (e.app (x ⊗ y)).symm ≪≫ ι.mapIso (μS x y).symm
  have hθ : ∀ {x x' y y' : A.carrier × A.carrier} (f : x ⟶ x') (g : y ⟶ y'),
      (ι.map (fr.second.map f) ⊗ₘ ι.map (fr.second.map g)) ≫ (θ x' y').hom =
        (θ x y).hom ≫ ι.map (fr.second.map f ⊗ₘ fr.second.map g) := by
    intro x x' y y' f g
    have hx : ι.map (fr.second.map f) ≫ e.hom.app x' = e.hom.app x ≫ (outerTriples fr).map f :=
      e.hom.naturality f
    have hy : ι.map (fr.second.map g) ≫ e.hom.app y' = e.hom.app y ≫ (outerTriples fr).map g :=
      e.hom.naturality g
    have hxy : (outerTriples fr).map (f ⊗ₘ g) ≫ e.inv.app (x' ⊗ y') =
        e.inv.app (x ⊗ y) ≫ ι.map (fr.second.map (f ⊗ₘ g)) :=
      e.inv.naturality (f ⊗ₘ g)
    change _ ≫ ((e.hom.app x' ⊗ₘ e.hom.app y') ≫ (ν x' y').hom ≫ e.inv.app (x' ⊗ y') ≫
        ι.map (δ fr.second x' y')) =
      ((e.hom.app x ⊗ₘ e.hom.app y) ≫ (ν x y).hom ≫ e.inv.app (x ⊗ y) ≫
        ι.map (δ fr.second x y)) ≫ _
    simp only [tensorHom_comp_tensorHom_assoc, hx, hy, Category.assoc]
    rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% (hν f g), reassoc_of% hxy,
      ← Functor.map_comp, ← Functor.OplaxMonoidal.δ_natural, Functor.map_comp]
  obtain ⟨γ, -⟩ := hS.exists_natIso₂ hS hF hG θ
    (fun {x x'} f y => by
      have := hθ f (𝟙 y)
      simpa [F, G] using this)
    (fun x {y y'} g => by
      have := hθ (𝟙 x) g
      simpa [F, G] using this)
  exact ⟨(γ.app n).app n'⟩

/-- The slots of a zigzag frame. -/
noncomputable def frameSlots (γ : ι ⋙ middleLeft J ⋙ tensorRight (𝟙_ J.carrier) ≅ 𝟭 J.carrier)
    (hι : IsCocontinuousLinear k ι) :
    ChainSlots (frameActionSection ι γ) fr.middle fr.first where
  j := middleSlot fr
  d₀ := 𝟙_ A.carrier
  split := frameSplit fr
  split_naturality f g := by
    refine (frameSplit_naturality fr f g).trans (congrArg (_ ≫ ·) ?_)
    exact (MonoidalCategory.tensorHom_def _ _)
  mult := tensor A.carrier
  slide := frameSlide fr e
  slide_naturality {a a' d d'} f g := by
    refine Eq.trans (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ _).symm) ?_
    exact frameSlide_naturality fr e f g
  multUnit a := ρ_ a
  multUnit_naturality f := by simp
  n₀ := fr.second.obj (𝟙_ A.carrier, 𝟙_ A.carrier)
  unitIso := (e.app (𝟙_ A.carrier, 𝟙_ A.carrier)).symm
  tensor_ι n n' := ⟨n ⊗ n', exists_tensor_section fr e hι n n'⟩
  tensor_j d d' := ⟨d ⊗ d', ⟨Functor.Monoidal.μIso fr.middle (𝟙_ _, (d, 𝟙_ _)) (𝟙_ _, (d', 𝟙_ _)) ≪≫
    fr.middle.mapIso (Iso.prod (λ_ (𝟙_ A.carrier))
      (Iso.prod (Iso.refl (d ⊗ d')) (λ_ (𝟙_ A.carrier))))⟩⟩
  swap d d' := ⟨(middleLeft J).obj ((middleSlot fr).obj d') ⊗ 𝟙_ J.carrier, d, ⟨β_ _ _⟩,
    fun a => ⟨a ⊗ d', ⟨frameSlide fr e a d'⟩⟩⟩
  decompose v n := ⟨fr.second.obj (v.1, v.2.2) ⊗ n, v.2.1, by
    obtain ⟨i⟩ := exists_tensor_section fr e hι (fr.second.obj (v.1, v.2.2)) n
    exact ⟨whiskerRightIso (fr.middle.mapIso
        (Iso.prod (ρ_ v.1).symm (Iso.prod (λ_ v.2.1).symm (ρ_ v.2.2).symm)) ≪≫
      (Functor.Monoidal.μIso fr.middle (v.1, (𝟙_ _, v.2.2)) (𝟙_ _, (v.2.1, 𝟙_ _))).symm ≪≫
        whiskerRightIso (e.app (v.1, v.2.2)).symm _) (ι.obj n) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i _⟩⟩

end BraidedDualizability.BrDual
