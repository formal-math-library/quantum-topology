import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Strong transformations on endomorphisms of an object

Let `θ` be a strong transformation of pseudofunctors `F` and `G`, and let `e : I ≌ F a` and
`e' : I ≌ G a` be equivalences with `e ≫ θ a ≅ e'`. The functors `End a ⥤ End I` that `F` with `e`
and `G` with `e'` define are isomorphic as monoidal functors.

## Main definitions and results

* `CategoryTheory.Bicategory.Equivalence.conjIso`: a `2`-isomorphism `φ ≫ t ≅ t ≫ ψ` gives an
  isomorphism between the conjugates of `φ` and `ψ`.
* `CategoryTheory.Pseudofunctor.StrongTrans.endFunctorIso`: the isomorphism of functors.
* `CategoryTheory.Pseudofunctor.StrongTrans.isMonoidal_endFunctorIso`: it is monoidal.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory.Equivalence

variable {C : Type u} [Bicategory.{w, v} C] {I A A' : C} (e : Bicategory.Equivalence I A)
  (e' : Bicategory.Equivalence I A') {t : A ⟶ A'} (m : e.hom ≫ t ≅ e'.hom)

/-- The inverse of `e` is `t` followed by the inverse of `e'`, when `e` followed by `t` is `e'`. -/
def invMate : e.inv ≅ t ≫ e'.inv :=
  (ρ_ e.inv).symm ≪≫ whiskerLeftIso e.inv (e'.unit ≪≫ whiskerRightIso m.symm e'.inv ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit (t ≫ e'.inv) ≪≫ λ_ _

/-- `invMate` carries the unit of `e` to the unit of `e'`. -/
theorem unit_invMate :
    e.unit.hom ≫ e.hom ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫ m.hom ▷ e'.inv = e'.unit.hom := by
  calc _ = 𝟙 _ ⊗≫ (e.unit.hom ▷ 𝟙 I ≫ (e.hom ≫ e.inv) ◁ e'.unit.hom) ⊗≫
        e.hom ◁ e.inv ◁ m.inv ▷ e'.inv ⊗≫ e.hom ◁ e.counit.hom ▷ t ▷ e'.inv ⊗≫
          m.hom ▷ e'.inv := by
        simp only [invMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e'.unit.hom ⊗≫ (e.unit.hom ▷ e'.hom ≫ (e.hom ≫ e.inv) ◁ m.inv) ▷ e'.inv ⊗≫
        e.hom ◁ e.counit.hom ▷ t ▷ e'.inv ⊗≫ m.hom ▷ e'.inv := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e'.unit.hom ⊗≫ m.inv ▷ e'.inv ⊗≫
        leftZigzag e.unit.hom e.counit.hom ▷ t ▷ e'.inv ⊗≫ m.hom ▷ e'.inv := by
        rw [← whisker_exchange, leftZigzag]
        bicategory
    _ = 𝟙 _ ⊗≫ e'.unit.hom ⊗≫ (m.inv ≫ m.hom) ▷ e'.inv := by
        rw [e.left_triangle_hom]
        bicategory
    _ = _ := by
        rw [m.inv_hom_id]
        bicategory

/-- `invMate` carries the counit of `e` to the counit of `e'`. -/
theorem invMate_counit :
    (e.invMate e' m).hom ▷ e.hom ▷ t ⊗≫ t ◁ e'.inv ◁ m.hom ⊗≫ t ◁ e'.counit.hom =
      𝟙 _ ⊗≫ e.counit.hom ▷ t ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ e.inv ◁ e'.unit.hom ▷ e.hom ▷ t ⊗≫ e.inv ◁ m.inv ▷ e'.inv ▷ e.hom ▷ t ⊗≫
        (e.counit.hom ▷ (t ≫ e'.inv ≫ e.hom ≫ t) ≫ 𝟙 A ◁ t ◁ e'.inv ◁ m.hom) ⊗≫
          t ◁ e'.counit.hom := by
        simp only [invMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ e'.unit.hom ▷ e.hom ▷ t ⊗≫
        e.inv ◁ (m.inv ▷ (e'.inv ≫ e.hom ≫ t) ≫ (e.hom ≫ t) ◁ e'.inv ◁ m.hom) ⊗≫
        (e.counit.hom ▷ (t ≫ e'.inv ≫ e'.hom) ≫ 𝟙 A ◁ t ◁ e'.counit.hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (e'.unit.hom ▷ (e.hom ≫ t) ≫ (e'.hom ≫ e'.inv) ◁ m.hom) ⊗≫
        e.inv ◁ (m.inv ▷ (e'.inv ≫ e'.hom) ≫ (e.hom ≫ t) ◁ e'.counit.hom) ⊗≫
        e.counit.hom ▷ t ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ m.hom ⊗≫ e.inv ◁ leftZigzag e'.unit.hom e'.counit.hom ⊗≫
        e.inv ◁ m.inv ⊗≫ e.counit.hom ▷ t ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange, leftZigzag]
        bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (m.hom ≫ m.inv) ⊗≫ e.counit.hom ▷ t ⊗≫ 𝟙 _ := by
        rw [e'.left_triangle_hom]
        bicategory
    _ = _ := by
        rw [m.hom_inv_id]
        bicategory

/-- Endomorphisms `φ` and `ψ` with `φ ≫ t ≅ t ≫ ψ` have isomorphic conjugates by `e` and `e'`. -/
def conjIso {φ : A ⟶ A} {ψ : A' ⟶ A'} (ν : φ ≫ t ≅ t ≫ ψ) :
    e.hom ≫ φ ≫ e.inv ≅ e'.hom ≫ ψ ≫ e'.inv :=
  whiskerLeftIso e.hom (whiskerLeftIso φ (e.invMate e' m) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ν e'.inv ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso m (ψ ≫ e'.inv)

/-- `conjIso` is natural in the two endomorphisms. -/
theorem conjIso_naturality {φ φ' : A ⟶ A} {ψ ψ' : A' ⟶ A'} (ν : φ ≫ t ≅ t ≫ ψ)
    (ν' : φ' ≫ t ≅ t ≫ ψ') (η : φ ⟶ φ') (ζ : ψ ⟶ ψ') (h : η ▷ t ≫ ν'.hom = ν.hom ≫ t ◁ ζ) :
    e.hom ◁ η ▷ e.inv ≫ (e.conjIso e' m ν').hom =
      (e.conjIso e' m ν).hom ≫ e'.hom ◁ ζ ▷ e'.inv := by
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ e.inv ≫ φ' ◁ (e.invMate e' m).hom) ⊗≫
        e.hom ◁ ν'.hom ▷ e'.inv ⊗≫ m.hom ▷ (ψ' ≫ e'.inv) := by
        simp only [conjIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ ◁ (e.invMate e' m).hom ⊗≫
        e.hom ◁ (η ▷ t ≫ ν'.hom) ▷ e'.inv ⊗≫ m.hom ▷ (ψ' ≫ e'.inv) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ ◁ (e.invMate e' m).hom ⊗≫ e.hom ◁ ν.hom ▷ e'.inv ⊗≫
        ((e.hom ≫ t) ◁ ζ ▷ e'.inv ≫ m.hom ▷ (ψ' ≫ e'.inv)) := by
        rw [h]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        simp only [conjIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- `conjIso` for the identities respects the unit constraints of conjugation. -/
theorem conjIso_id (ν : 𝟙 A ≫ t ≅ t ≫ 𝟙 A') (h : ν.hom = (λ_ t).hom ≫ (ρ_ t).inv) :
    (e.unit.hom ≫ e.hom ◁ (λ_ e.inv).inv) ≫ (e.conjIso e' m ν).hom =
      e'.unit.hom ≫ e'.hom ◁ (λ_ e'.inv).inv := by
  calc _ = (e.unit.hom ≫ e.hom ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫ m.hom ▷ e'.inv) ≫
        e'.hom ◁ (λ_ e'.inv).inv := by
        simp only [conjIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, h]
        bicategory
    _ = _ := by
        rw [unit_invMate]

/-- `conjIso` for composites respects the composition constraints of conjugation. -/
theorem conjIso_comp {φ₁ φ₂ : A ⟶ A} {ψ₁ ψ₂ : A' ⟶ A'} (ν₁ : φ₁ ≫ t ≅ t ≫ ψ₁)
    (ν₂ : φ₂ ≫ t ≅ t ≫ ψ₂) (ν : (φ₁ ≫ φ₂) ≫ t ≅ t ≫ ψ₁ ≫ ψ₂)
    (h : ν.hom = (α_ _ _ _).hom ≫ φ₁ ◁ ν₂.hom ≫ (α_ _ _ _).inv ≫ ν₁.hom ▷ ψ₂ ≫ (α_ _ _ _).hom) :
    (e.endFunctorCompIso φ₁ φ₂).hom ≫ (e.conjIso e' m ν).hom =
      ((e.conjIso e' m ν₁).hom ▷ (e.hom ≫ φ₂ ≫ e.inv) ≫
        (e'.hom ≫ ψ₁ ≫ e'.inv) ◁ (e.conjIso e' m ν₂).hom) ≫ (e'.endFunctorCompIso ψ₁ ψ₂).hom := by
  symm
  calc _ = ((e.hom ≫ φ₁ ≫ e.inv) ◁ (e.hom ◁ (φ₂ ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫
          ν₂.hom ▷ e'.inv ≫ (α_ _ _ _).hom)) ≫
          (e.conjIso e' m ν₁).hom ▷ (e.hom ≫ t ≫ ψ₂ ≫ e'.inv)) ⊗≫
        e'.hom ◁ ψ₁ ◁ e'.inv ◁ m.hom ▷ (ψ₂ ≫ e'.inv) ⊗≫
        e'.hom ◁ ψ₁ ◁ e'.counit.hom ▷ (ψ₂ ≫ e'.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [conjIso, endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ₁ ◁ e.inv ◁ e.hom ◁ (φ₂ ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫
          ν₂.hom ▷ e'.inv ≫ (α_ _ _ _).hom) ⊗≫
        e.hom ◁ φ₁ ◁ (e.invMate e' m).hom ▷ (e.hom ≫ t ≫ ψ₂ ≫ e'.inv) ⊗≫
        e.hom ◁ ν₁.hom ▷ (e'.inv ≫ e.hom ≫ t ≫ ψ₂ ≫ e'.inv) ⊗≫
        (m.hom ▷ (ψ₁ ≫ e'.inv ≫ e.hom ≫ t) ≫
          e'.hom ◁ (ψ₁ ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom))) ▷ (ψ₂ ≫ e'.inv) ⊗≫ 𝟙 _ := by
        simp only [conjIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ₁ ◁ e.inv ◁ e.hom ◁ (φ₂ ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫
          ν₂.hom ▷ e'.inv ≫ (α_ _ _ _).hom) ⊗≫
        e.hom ◁ φ₁ ◁ (e.invMate e' m).hom ▷ (e.hom ≫ t ≫ ψ₂ ≫ e'.inv) ⊗≫
        e.hom ◁ (ν₁.hom ▷ (e'.inv ≫ e.hom ≫ t) ≫
          (t ≫ ψ₁) ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom)) ▷ (ψ₂ ≫ e'.inv) ⊗≫
        m.hom ▷ (ψ₁ ≫ ψ₂ ≫ e'.inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ₁ ◁ e.inv ◁ e.hom ◁ (φ₂ ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫
          ν₂.hom ▷ e'.inv ≫ (α_ _ _ _).hom) ⊗≫
        e.hom ◁ φ₁ ◁ ((e.invMate e' m).hom ▷ e.hom ▷ t ⊗≫ t ◁ e'.inv ◁ m.hom ⊗≫
          t ◁ e'.counit.hom) ▷ (ψ₂ ≫ e'.inv) ⊗≫
        e.hom ◁ ν₁.hom ▷ (ψ₂ ≫ e'.inv) ⊗≫ m.hom ▷ (ψ₁ ≫ ψ₂ ≫ e'.inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ₁ ◁ ((e.inv ≫ e.hom) ◁ (φ₂ ◁ (e.invMate e' m).hom ≫ (α_ _ _ _).inv ≫
          ν₂.hom ▷ e'.inv ≫ (α_ _ _ _).hom) ≫ e.counit.hom ▷ (t ≫ ψ₂ ≫ e'.inv)) ⊗≫
        e.hom ◁ ν₁.hom ▷ (ψ₂ ≫ e'.inv) ⊗≫ m.hom ▷ (ψ₁ ≫ ψ₂ ≫ e'.inv) ⊗≫ 𝟙 _ := by
        rw [invMate_counit]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        simp only [conjIso, endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, h]
        bicategory

end CategoryTheory.Bicategory.Equivalence

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Bicategory.{w, v} C]
  {F G : B ⥤ᵖ C} (θ : Pseudofunctor.StrongTrans F G) (a : B) {I : C}
  (e : Bicategory.Equivalence I (F.obj a)) (e' : Bicategory.Equivalence I (G.obj a))
  (m : e.hom ≫ θ.app a ≅ e'.hom)

/-- A strong transformation `θ : F ⟶ G` makes the functors `End a ⥤ End I` of `F` and `G`
isomorphic, when the equivalences of `I` with `F a` and `G a` differ by the component of `θ`. -/
def endFunctorIso : F.endFunctor a ⋙ e.endFunctor ≅ G.endFunctor a ⋙ e'.endFunctor :=
  NatIso.ofComponents (fun f => e.conjIso e' m (θ.naturality f)) fun {_ _} η =>
    e.conjIso_naturality e' m _ _ _ _ (θ.naturality_naturality η)

/-- The isomorphism `endFunctorIso` is monoidal. -/
theorem isMonoidal_endFunctorIso : NatTrans.IsMonoidal (θ.endFunctorIso a e e' m).hom := by
  refine ⟨?_, fun f g => ?_⟩
  · change ((e.unit.hom ≫ e.hom ◁ (λ_ e.inv).inv) ≫ e.hom ◁ (F.mapId a).inv ▷ e.inv) ≫
        (e.conjIso e' m (θ.naturality (𝟙 a))).hom =
      (e'.unit.hom ≫ e'.hom ◁ (λ_ e'.inv).inv) ≫ e'.hom ◁ (G.mapId a).inv ▷ e'.inv
    have h : (F.mapId a).inv ▷ θ.app a ≫ (θ.naturality (𝟙 a)).hom =
        ((λ_ (θ.app a)) ≪≫ (ρ_ (θ.app a)).symm).hom ≫ θ.app a ◁ (G.mapId a).inv := by
      rw [← cancel_mono (θ.app a ◁ (G.mapId a).hom)]
      simp [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight_assoc]
    rw [Category.assoc, e.conjIso_naturality e' m _ _ _ _ h, ← Category.assoc,
      e.conjIso_id e' m _ rfl]
  · change ((e.endFunctorCompIso (F.map f) (F.map g)).hom ≫ e.hom ◁ (F.mapComp f g).inv ▷ e.inv) ≫
        (e.conjIso e' m (θ.naturality (f ≫ g))).hom =
      ((e.conjIso e' m (θ.naturality f)).hom ▷ (e.hom ≫ F.map g ≫ e.inv) ≫
        (e'.hom ≫ G.map f ≫ e'.inv) ◁ (e.conjIso e' m (θ.naturality g)).hom) ≫
        (e'.endFunctorCompIso (G.map f) (G.map g)).hom ≫ e'.hom ◁ (G.mapComp f g).inv ▷ e'.inv
    let ν : (F.map f ≫ F.map g) ≫ θ.app a ≅ θ.app a ≫ G.map f ≫ G.map g :=
      α_ _ _ _ ≪≫ whiskerLeftIso (F.map f) (θ.naturality g) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (θ.naturality f) (G.map g) ≪≫ α_ _ _ _
    have h : (F.mapComp f g).inv ▷ θ.app a ≫ (θ.naturality (f ≫ g)).hom =
        ν.hom ≫ θ.app a ◁ (G.mapComp f g).inv := by
      rw [← cancel_mono (θ.app a ◁ (G.mapComp f g).hom)]
      simp [ν, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight_assoc]
    rw [Category.assoc, e.conjIso_naturality e' m _ _ _ _ h, ← Category.assoc,
      e.conjIso_comp e' m _ _ ν rfl, Category.assoc]

end CategoryTheory.Pseudofunctor.StrongTrans
