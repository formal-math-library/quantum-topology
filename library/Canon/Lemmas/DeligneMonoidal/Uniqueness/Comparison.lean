/-
The comparison of two Deligne products.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.DeligneMonoidal.Uniqueness.Canonical

/-!
# The comparison of two Deligne products

For two Deligne symmetric monoidal structures `V` and `V'` on the finite semisimple linear
categories there are 1-cells from the products and the unit of `V` to those of `V'` that take
`x ⊠ y` to `x ⊠ y` and `1` to `1`, since a bilinear functor extends from the pure tensors.

## Main definitions

* `Uniqueness.compare V V' C D`, `Uniqueness.compareUnit V V'`: the comparisons of the products and
  of the units.
* `Uniqueness.compareNat V V' F G`: the naturality of the comparison of the products.

## Main results

* `Uniqueness.exists_canonical`: two 1-cells out of a product with the same values at the pure
  tensors are isomorphic.
* `Uniqueness.cell_ext`: two 2-cells that respect the identifications at a generating family are
  equal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat.Uniqueness

open DeligneBox DeligneSymMonBicat

variable {k : Type w} [Field k] {C D E A : FinSemisimpleLinCat.{w, v, u} k}

/-- Under the identifications the 1-cell `F` carries the morphism `φ` to `ψ`. -/
class Natural (F : C ⟶ D) {x x' : C} (φ : x ⟶ x') {y y' : D} (hx : Carries F x y)
    (hx' : Carries F x' y') (ψ : outParam (y ⟶ y')) : Prop where
  out : F.functor.map φ ≫ hx'.iso.hom = hx.iso.hom ≫ ψ

instance (priority := 10) natural_self (F : C ⟶ D) {x x' : C} (φ : x ⟶ x') :
    Natural F φ (carriesSelf F x) (carriesSelf F x') (F.functor.map φ) :=
  ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩

instance natural_id {x x' : C} (φ : x ⟶ x') :
    Natural (𝟙 C) φ (carriesId x) (carriesId x') φ :=
  ⟨(Category.comp_id φ).trans (Category.id_comp φ).symm⟩

instance natural_comp {F : C ⟶ D} {G : D ⟶ E} {x x' : C} {φ : x ⟶ x'} {y y' : D}
    {ψ : y ⟶ y'} {z z' : E} {χ : z ⟶ z'} {hF : Carries F x y} {hF' : Carries F x' y'}
    {hG : Carries G y z} {hG' : Carries G y' z'} [h : Natural F φ hF hF' ψ]
    [h' : Natural G ψ hG hG' χ] :
    Natural (F ≫ G) φ (carriesComp F G x y z) (carriesComp F G x' y' z') χ :=
  ⟨by
    change G.functor.map (F.functor.map φ) ≫ G.functor.map hF'.iso.hom ≫
      hG'.iso.hom = (G.functor.map hF.iso.hom ≫ hG.iso.hom) ≫ χ
    rw [← Category.assoc, ← Functor.map_comp, h.out, Functor.map_comp, Category.assoc, h'.out,
      Category.assoc]⟩

section Tensor

variable {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)} (B : DeligneBox S)
  {C' D' : FinSemisimpleLinCat.{w, v, u} k}

instance natural_tensor {F : C ⟶ C'} {G : D ⟶ D'} {x₁ x₂ : C} {f : x₁ ⟶ x₂} {y₁ y₂ : D}
    {g : y₁ ⟶ y₂} {x₁' x₂' : C'} {f' : x₁' ⟶ x₂'} {y₁' y₂' : D'} {g' : y₁' ⟶ y₂'}
    {h₁ : Carries F x₁ x₁'} {h₂ : Carries F x₂ x₂'} {i₁ : Carries G y₁ y₁'}
    {i₂ : Carries G y₂ y₂'} [h : Natural F f h₁ h₂ f'] [i : Natural G g i₁ i₂ g'] :
    Natural (S.tensorHom F G) (B.pureHom f g) (carriesTensor B F G x₁ y₁ x₁' y₁')
      (carriesTensor B F G x₂ y₂ x₂' y₂') (B.pureHom f' g') :=
  ⟨by
    have nat : (S.tensorHom F G).functor.map (B.pureHom f g) ≫ (B.mapPure F G x₂ y₂).hom =
        (B.mapPure F G x₁ y₁).hom ≫ B.pureHom (F.functor.map f) (G.functor.map g) :=
      (B.boxMap F G).hom.naturality (f ×ₘ g)
    change (S.tensorHom F G).functor.map (B.pureHom f g) ≫ (B.mapPure F G x₂ y₂).hom ≫
        B.pureHom h₂.iso.hom i₂.iso.hom =
      ((B.mapPure F G x₁ y₁).hom ≫ B.pureHom h₁.iso.hom i₁.iso.hom) ≫ B.pureHom f' g'
    rw [reassoc_of% nat, ← pureHom_comp, h.out, i.out, pureHom_comp, Category.assoc]⟩

end Tensor

section Structure

variable (V : DeligneSymMonBicat.{w, v, u} k) {x x' : C} {f : x ⟶ x'} {y y' : D} {g : y ⟶ y'}
  {z z' : E} {h : z ⟶ z'}

instance natural_assoc : Natural (V.monoidal.assocApp C D E)
    (V.box.pureHom (V.box.pureHom f g) h) (carriesAssoc V x y z) (carriesAssoc V x' y' z')
    (V.box.pureHom f (V.box.pureHom g h)) :=
  ⟨V.assocPure_natural f g h⟩

instance natural_left : Natural (V.monoidal.tensorUnit.lApp C) (V.box.pureHom (𝟙 V.unitObj) f)
    (carriesLeft V x) (carriesLeft V x') f :=
  ⟨V.leftPure_natural f⟩

instance natural_right : Natural (V.monoidal.tensorUnit.rApp C) (V.box.pureHom f (𝟙 V.unitObj))
    (carriesRight V x) (carriesRight V x') f :=
  ⟨V.rightPure_natural f⟩

instance natural_braid : Natural (V.symmetric.braiding.bApp C D) (V.box.pureHom f g)
    (carriesBraid V x y) (carriesBraid V x' y') (V.box.pureHom g f) :=
  ⟨V.braidPure_natural f g⟩

end Structure

section Extend

variable {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)} (B : DeligneBox S)

/-- Two 1-cells that carry `φ` to the same morphism are naturally identified there. -/
theorem natural_conj {F G : C ⟶ D} {x x' : C} {φ : x ⟶ x'} {y y' : D} {ψ : y ⟶ y'}
    {hF : Carries F x y} {hF' : Carries F x' y'} {hG : Carries G x y} {hG' : Carries G x' y'}
    (nF : Natural F φ hF hF' ψ) (nG : Natural G φ hG hG' ψ) :
    F.functor.map φ ≫ (hF'.iso ≪≫ hG'.iso.symm).hom =
      (hF.iso ≪≫ hG.iso.symm).hom ≫ G.functor.map φ := by
  have h : hG.iso.inv ≫ G.functor.map φ = ψ ≫ hG'.iso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, nG.out]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, h,
    ← Category.assoc, nF.out, Category.assoc]

/-- An isomorphism with the component that the identifications give respects them. -/
theorem canonical_of_app {F G : C ⟶ D} {x : C} {y : D} {hF : Carries F x y}
    {hG : Carries G x y} {e : F ≅ G} (h : appIso e x = hF.iso ≪≫ hG.iso.symm) :
    Canonical x e.hom hF hG :=
  ⟨by
    have h1 : NatTrans.app e.hom x = hF.iso.hom ≫ hG.iso.inv := congrArg Iso.hom h
    rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- Two 1-cells out of a product with the same values at pure tensors are isomorphic. -/
theorem exists_canonical {F G : S.tensorObj C D ⟶ A} {z : C → D → A}
    {ζ : ∀ {x x' : C} {y y' : D}, (x ⟶ x') → (y ⟶ y') → (z x y ⟶ z x' y')}
    [hF : ∀ x y, Carries F (B.pure x y) (z x y)] [hG : ∀ x y, Carries G (B.pure x y) (z x y)]
    [nF : ∀ {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y'),
      Natural F (B.pureHom f g) (hF x y) (hF x' y') (ζ f g)]
    [nG : ∀ {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y'),
      Natural G (B.pureHom f g) (hG x y) (hG x' y') (ζ f g)] :
    ∃ e : F ≅ G, ∀ x y, Canonical (B.pure x y) e.hom (hF x y) (hG x y) := by
  obtain ⟨e, he⟩ := exists_iso_of_pure B
    (fun x y => (hF x y).iso ≪≫ (hG x y).iso.symm) fun f g => natural_conj (nF f g) (nG f g)
  exact ⟨e, fun x y => canonical_of_app (he x y)⟩

/-- Two 2-cells that respect the identifications at a generating family are equal. -/
theorem cell_ext {J : Type*} {P : J → C} (hP : GeneratesSummands P) {F G : C ⟶ D}
    {η θ : F ⟶ G} {z : J → D} [hF : ∀ j, Carries F (P j) (z j)]
    [hG : ∀ j, Carries G (P j) (z j)] (hη : ∀ j, Canonical (P j) η (hF j) (hG j))
    (hθ : ∀ j, Canonical (P j) θ (hF j) (hG j)) : η = θ :=
  hP.natTrans_ext (F := F.functor) (F' := G.functor) fun j => (hη j).ext (hθ j)

end Extend

section Compare

variable (V V' : DeligneSymMonBicat.{w, v, u} k)

/-- The product of `V` maps to that of `V'` by `x ⊠ y ↦ x ⊠ y`. -/
theorem exists_compare (C D : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ F : V.monoidal.tensorObj C D ⟶ V'.monoidal.tensorObj C D,
      Nonempty (V.box.box C D ⋙ F.functor ≅ V'.box.box C D) :=
  exists_hom_of_bilinear V.box (V'.box.box C D) fun X X' Y Y' => by
    obtain ⟨e, he⟩ := (V'.box.isDeligneProduct C D).exists_homEquiv X X' Y Y'
    exact ⟨e.toLinearMap, he⟩

/-- The comparison of two products, `x ⊠ y ↦ x ⊠ y`. -/
noncomputable def compare (C D : FinSemisimpleLinCat.{w, v, u} k) :
    V.monoidal.tensorObj C D ⟶ V'.monoidal.tensorObj C D :=
  (exists_compare V V' C D).choose

/-- The comparison of two products at pure tensors. -/
noncomputable def compareBox (C D : FinSemisimpleLinCat.{w, v, u} k) :
    V.box.box C D ⋙ (compare V V' C D).functor ≅ V'.box.box C D :=
  (exists_compare V V' C D).choose_spec.some

noncomputable instance carriesCompare (x : C) (y : D) :
    Carries (compare V V' C D) (V.box.pure x y) (V'.box.pure x y) :=
  ⟨(compareBox V V' C D).app (x, y)⟩

instance natural_compare {x x' : C} {f : x ⟶ x'} {y y' : D} {g : y ⟶ y'} :
    Natural (compare V V' C D) (V.box.pureHom f g) (carriesCompare V V' x y)
      (carriesCompare V V' x' y') (V'.box.pureHom f g) :=
  ⟨(compareBox V V' C D).hom.naturality (f ×ₘ g)⟩

/-- The comparison of two units, `1 ↦ 1`. -/
noncomputable def compareUnit :
    V.monoidal.tensorUnit.unit ⟶ V'.monoidal.tensorUnit.unit :=
  (exists_hom_of_obj V V'.unitObj).choose

noncomputable instance carriesCompareUnit :
    Carries (compareUnit V V') V.unitObj V'.unitObj :=
  ⟨(exists_hom_of_obj V V'.unitObj).choose_spec.some⟩

instance natural_compareUnit : Natural (compareUnit V V') (𝟙 V.unitObj) (carriesCompareUnit V V')
    (carriesCompareUnit V V') (𝟙 V'.unitObj) :=
  ⟨by
    rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The comparison is natural in the two categories. -/
theorem exists_compareNat {C' D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (G : D ⟶ D') :
    ∃ e : V.monoidal.tensorHom F G ≫ compare V V' C' D' ≅
        compare V V' C D ≫ V'.monoidal.tensorHom F G,
      ∀ x y, IsCanonical (V.box.pure x y) e.hom :=
  exists_canonical V.box

/-- The naturality of the comparison. -/
noncomputable def compareNat {C' D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (G : D ⟶ D') :
    V.monoidal.tensorHom F G ≫ compare V V' C' D' ≅
      compare V V' C D ≫ V'.monoidal.tensorHom F G :=
  (exists_compareNat V V' F G).choose

/-- The naturality of the comparison at pure tensors. -/
theorem compareNat_pure {C' D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (G : D ⟶ D') (x : C)
    (y : D) : NatTrans.app (compareNat V V' F G).hom (V.box.pure x y) ≫
        (V'.monoidal.tensorHom F G).functor.map (carriesCompare V V' x y).iso.hom ≫
          (V'.box.mapPure F G x y).hom =
      (compare V V' C' D').functor.map (V.box.mapPure F G x y).hom ≫
        (carriesCompare V V' (F.functor.obj x) (G.functor.obj y)).iso.hom := by
  have h := ((exists_compareNat V V' F G).choose_spec x y).out
  change NatTrans.app (compareNat V V' F G).hom (V.box.pure x y) ≫
      (V'.monoidal.tensorHom F G).functor.map (carriesCompare V V' x y).iso.hom ≫
        (V'.box.mapPure F G x y).hom ≫ V'.box.pureHom (𝟙 _) (𝟙 _) =
    (compare V V' C' D').functor.map
        ((V.box.mapPure F G x y).hom ≫ V.box.pureHom (𝟙 _) (𝟙 _)) ≫
      (carriesCompare V V' _ _).iso.hom at h
  rwa [pureHom_id, pureHom_id, Category.comp_id, Category.comp_id] at h

instance canonical_compareNat {C' D' : FinSemisimpleLinCat.{w, v, u} k} {F : C ⟶ C'} {G : D ⟶ D'}
    {x : C} {y : D} {x' : C'} {y' : D'} {hF : Carries F x x'} {hG : Carries G y y'} :
    Canonical (V.box.pure x y) (compareNat V V' F G).hom
      (carriesComp (V.monoidal.tensorHom F G) (compare V V' C' D') _ (V.box.pure x' y') _)
      (carriesComp (compare V V' C D) (V'.monoidal.tensorHom F G) _ (V'.box.pure x y) _) :=
  ⟨by
    have h := compareNat_pure V V' F G x y
    have h2 := (natural_compare V V' (f := hF.iso.hom) (g := hG.iso.hom)).out
    change NatTrans.app (compareNat V V' F G).hom (V.box.pure x y) ≫
        (V'.monoidal.tensorHom F G).functor.map (carriesCompare V V' x y).iso.hom ≫
          (V'.box.mapPure F G x y).hom ≫ V'.box.pureHom hF.iso.hom hG.iso.hom =
      (compare V V' C' D').functor.map
          ((V.box.mapPure F G x y).hom ≫ V.box.pureHom hF.iso.hom hG.iso.hom) ≫
        (carriesCompare V V' x' y').iso.hom
    rw [Functor.map_comp, Category.assoc, h2]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))⟩

/-- The comparison is natural also for 2-cells. -/
theorem compareNat_natural {C' D' : FinSemisimpleLinCat.{w, v, u} k} {F F' : C ⟶ C'} {G G' : D ⟶ D'}
    (η : F ⟶ F') (θ : G ⟶ G') :
    V.monoidal.tensor.map₂ (η ×ₘ θ) ▷ compare V V' C' D' ≫ (compareNat V V' F' G').hom =
      (compareNat V V' F G).hom ≫ compare V V' C D ◁ V'.monoidal.tensor.map₂ (η ×ₘ θ) := by
  refine ((generates_pure V.box).natTrans_ext
    (F := (V.monoidal.tensorHom F G ≫ compare V V' C' D').functor)
    (F' := (compare V V' C D ≫ V'.monoidal.tensorHom F' G').functor) fun p => ?_)
  obtain ⟨x, y⟩ := p
  let i := (V'.monoidal.tensorHom F' G').functor.mapIso (carriesCompare V V' x y).iso ≪≫
    V'.box.mapPure F' G' x y
  refine (cancel_mono i.hom).1 ?_
  change ((compare V V' C' D').functor.map
      (NatTrans.app (V.monoidal.tensor.map₂ (η ×ₘ θ)) (V.box.pure x y)) ≫
        NatTrans.app (compareNat V V' F' G').hom (V.box.pure x y)) ≫
      (V'.monoidal.tensorHom F' G').functor.map (carriesCompare V V' x y).iso.hom ≫
        (V'.box.mapPure F' G' x y).hom =
    (NatTrans.app (compareNat V V' F G).hom (V.box.pure x y) ≫
      NatTrans.app (V'.monoidal.tensor.map₂ (η ×ₘ θ))
        ((compare V V' C D).functor.obj (V.box.pure x y))) ≫
      (V'.monoidal.tensorHom F' G').functor.map (carriesCompare V V' x y).iso.hom ≫
        (V'.box.mapPure F' G' x y).hom
  have h1 := V.box.boxMap_map₂ η θ x y
  have h2 := V'.box.boxMap_map₂ η θ x y
  have h3 := (natural_compare V V' (f := NatTrans.app η x) (g := NatTrans.app θ y)).out
  have nat : NatTrans.app (V'.monoidal.tensor.map₂ (η ×ₘ θ))
      ((compare V V' C D).functor.obj (V.box.pure x y)) ≫
        (V'.monoidal.tensorHom F' G').functor.map (carriesCompare V V' x y).iso.hom =
      (V'.monoidal.tensorHom F G).functor.map (carriesCompare V V' x y).iso.hom ≫
        NatTrans.app (V'.monoidal.tensor.map₂ (η ×ₘ θ)) (V'.box.pure x y) :=
    let T : V'.monoidal.tensorHom F G ⟶ V'.monoidal.tensorHom F' G' :=
      V'.monoidal.tensor.map₂ (η ×ₘ θ)
    (NatTrans.naturality T (carriesCompare V V' x y).iso.hom).symm
  calc _ = (compare V V' C' D').functor.map
        (NatTrans.app (V.monoidal.tensor.map₂ (η ×ₘ θ)) (V.box.pure x y) ≫
          (V.box.mapPure F' G' x y).hom) ≫ (carriesCompare V V' _ _).iso.hom := by
        rw [Functor.map_comp, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (compareNat_pure V V' F' G' x y)
    _ = (compare V V' C' D').functor.map (V.box.mapPure F G x y).hom ≫
        (carriesCompare V V' _ _).iso.hom ≫
          V'.box.pureHom (NatTrans.app η x) (NatTrans.app θ y) := by
        rw [← h3, ← Category.assoc, ← Functor.map_comp]
        exact congrArg (fun t => (compare V V' C' D').functor.map t ≫ _) h1
    _ = _ := by
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))))).symm
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (compareNat_pure V V' F G x y).symm).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end Compare

end CategoryTheory.FinSemisimpleLinCat.Uniqueness
