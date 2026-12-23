import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.ChaoticMonoid
import Canon.Lemmas.Bicategory.CountedDeloop
import Canon.Lemmas.Bicategory.CountedDeloopEquivalence
import Canon.Lemmas.Bicategory.DoubleDeloop
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.Bicategory.LocallyDiscreteCells
import Canon.Lemmas.Bicategory.Whitehead
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for whiskering, horizontal composition and equivalences of bicategories

* Whiskering of a transformation `σ : G ⟶ G'` by homomorphisms `F` (before) and `H` (after): the
  components and naturality 2-cells of the entry, strict functoriality of `σ ↦ σF`, functoriality
  of `σ ↦ Hσ` up to the constraints of `H`, whiskering by identity homomorphisms.
* Whiskering of modifications: components, identities and vertical composites.
* The whiskering of Lemma 2.24 of Schommer-Pries: the coherence cell of a homomorphism `F` between
  monoidal bicategories, inverted and whiskered by `F⁻¹` after and `F⁻¹ × F⁻¹` before, with the
  components it is given there, and an instance in which it is not the cell that was whiskered.
* Whiskering in a bicategory whose units are not strict, `CountedDeloop`: the 1-cells of `σF` and
  `Hσ` and the 2-cells of `ΓF` and `HΓ`, with their sources and targets, are those of the entry
  and carry no identity 1-cell.
* The horizontal composite `hcomp σ τ`: its components `G(σ_a) ≫ τ_{F' a}`, the invertible
  modification to the composite in the other order, and a one-object bicategory in which the two
  orders have different components. Composition respects composites of transformations up to an
  invertible modification and, on modifications, identities and vertical composites.
* Equivalences of bicategories: the identity; the homomorphisms that are essentially surjective on
  objects and equivalences of categories on 1-cells are exactly the equivalences; the inclusion of
  a point into two isomorphic points is an equivalence although it is not surjective on objects;
  neither the projection of the arrow `false ≤ true` onto a point nor the inclusion of an end point
  of that arrow is one. Between the counted deloopings `CountedDeloop`, whose 2-cells are the
  elements of a group, a homomorphism is an equivalence exactly when it is bijective on 2-cells,
  whatever it does on 1-cells.
-/

namespace CategoryTheory.Pseudofunctor.Sanity

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-! ### Whiskering of transformations -/

/-- The pre-whiskering `σF` has the 1-cell `σ_{F a}` at `a`. -/
theorem preWhisker_app (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (a : A) :
    (StrongTrans.preWhisker F σ).app a = σ.app (F.obj a) :=
  rfl

/-- The pre-whiskering `σF` has the 2-cell `σ_{F f}` at `f`. -/
theorem preWhisker_naturality (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') {a b : A}
    (f : a ⟶ b) : (StrongTrans.preWhisker F σ).naturality f = σ.naturality (F.map f) :=
  rfl

/-- Pre-whiskering by `F` preserves composites of transformations strictly. -/
theorem preWhisker_comp (F : A ⥤ᵖ B) {G G' G'' : B ⥤ᵖ C} (σ : G ⟶ G') (τ : G' ⟶ G'') :
    (StrongTrans.preWhisker F σ ≫ StrongTrans.preWhisker F τ : F.comp G ⟶ F.comp G'') =
      StrongTrans.preWhisker F (σ ≫ τ) :=
  rfl

/-- Pre-whiskering by `F` preserves identity transformations strictly. -/
theorem preWhisker_id (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (𝟙 (F.comp G) : F.comp G ⟶ F.comp G) = StrongTrans.preWhisker F (𝟙 G) :=
  rfl

/-- Pre-whiskering by the identity homomorphism does not change the components. -/
theorem preWhisker_id_left {G G' : B ⥤ᵖ C} (σ : G ⟶ G') {a b : B} (f : a ⟶ b) :
    (StrongTrans.preWhisker (Pseudofunctor.id B) σ).app a = σ.app a ∧
      ((StrongTrans.preWhisker (Pseudofunctor.id B) σ).naturality f).hom =
        (σ.naturality f).hom :=
  ⟨rfl, rfl⟩

/-- Pre-whiskering by a composite is pre-whiskering twice. -/
theorem preWhisker_preWhisker (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) {G G' : C ⥤ᵖ D} (σ : G ⟶ G')
    {a b : A} (f : a ⟶ b) :
    (StrongTrans.preWhisker (E.comp F) σ).app a =
        (StrongTrans.preWhisker E (StrongTrans.preWhisker F σ)).app a ∧
      ((StrongTrans.preWhisker (E.comp F) σ).naturality f).hom =
        ((StrongTrans.preWhisker E (StrongTrans.preWhisker F σ)).naturality f).hom :=
  ⟨rfl, rfl⟩

/-- The post-whiskering `Hσ` has the 1-cell `H(σ_b)` at `b`. -/
theorem postWhisker_app {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) (b : B) :
    (StrongTrans.postWhisker σ H).app b = H.map (σ.app b) :=
  rfl

/-- The 2-cell of the post-whiskering `Hσ` at `f` is `H(σ_f)` conjugated by the composition
constraints of `H`. -/
theorem postWhisker_naturality_hom {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) {a b : B}
    (f : a ⟶ b) :
    ((StrongTrans.postWhisker σ H).naturality f).hom =
      (H.mapComp (G.map f) (σ.app b)).inv ≫ H.map₂ (σ.naturality f).hom ≫
        (H.mapComp (σ.app a) (G'.map f)).hom :=
  rfl

/-- Post-whiskering by the identity homomorphism does not change the components. -/
theorem postWhisker_id_right {G G' : B ⥤ᵖ C} (σ : G ⟶ G') {a b : B} (f : a ⟶ b) :
    (StrongTrans.postWhisker σ (Pseudofunctor.id C)).app a = σ.app a ∧
      ((StrongTrans.postWhisker σ (Pseudofunctor.id C)).naturality f).hom =
        (σ.naturality f).hom :=
  ⟨rfl, (Category.id_comp _).trans (Category.comp_id _)⟩

/-- Post-whiskering by `H` sends the identity transformation to a transformation isomorphic to
the identity, through the unit constraints of `H`. -/
theorem postWhisker_id (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) :
    Nonempty ((𝟙 (G.comp H) : G.comp H ⟶ G.comp H) ≅ StrongTrans.postWhisker (𝟙 G) H) :=
  ⟨StrongTrans.isoMk (fun b => (H.mapId (G.obj b)).symm) (by
    intro a b f
    dsimp +instances only [StrongTrans.postWhisker, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp, Prefunctor.comp, StrongTrans.categoryStruct, StrongTrans.id]
    simp only [Iso.symm_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc]
    rw [mapComp_id_left_hom, mapComp_id_right_inv]
    simp [← PrelaxFunctor.map₂_comp_assoc, -map₂_left_unitor, -map₂_right_unitor])⟩

/-- A homomorphism sends the inverse of an associator to the inverse associator conjugated by
its composition constraints. -/
theorem map₂_associator_inv (H : C ⥤ᵖ D) {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    H.map₂ (α_ f g h).inv =
      (H.mapComp f (g ≫ h)).hom ≫ H.map f ◁ (H.mapComp g h).hom ≫ (α_ _ _ _).inv ≫
        (H.mapComp f g).inv ▷ H.map h ≫ (H.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (H.map₂ (α_ f g h).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
    PrelaxFunctor.map₂_id]
  simp only [map₂_associator, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id]

/-- A homomorphism preserves the pasting of two squares, up to its composition constraints. -/
theorem map₂_paste (H : C ⥤ᵖ D) {x₀ x₁ x₂ y₀ y₁ y₂ : C} {p : x₀ ⟶ y₀} {q : x₁ ⟶ y₁}
    {r : x₂ ⟶ y₂} {sa : x₀ ⟶ x₁} {sb : y₀ ⟶ y₁} {ta : x₁ ⟶ x₂} {tb : y₁ ⟶ y₂}
    (φ : p ≫ sb ⟶ sa ≫ q) (ψ : q ≫ tb ⟶ ta ≫ r) :
    H.map p ◁ (H.mapComp sb tb).inv ≫ (H.mapComp p (sb ≫ tb)).inv ≫
        H.map₂ ((α_ p sb tb).inv ≫ φ ▷ tb ≫ (α_ sa q tb).hom ≫ sa ◁ ψ ≫ (α_ sa ta r).inv) ≫
          (H.mapComp (sa ≫ ta) r).hom =
      ((α_ (H.map p) (H.map sb) (H.map tb)).inv ≫
          ((H.mapComp p sb).inv ≫ H.map₂ φ ≫ (H.mapComp sa q).hom) ▷ H.map tb ≫
            (α_ (H.map sa) (H.map q) (H.map tb)).hom ≫
              H.map sa ◁ ((H.mapComp q tb).inv ≫ H.map₂ ψ ≫ (H.mapComp ta r).hom) ≫
                (α_ (H.map sa) (H.map ta) (H.map r)).inv) ≫
        (H.mapComp sa ta).inv ▷ H.map r := by
  simp only [PrelaxFunctor.map₂_comp, map₂_associator_inv, map₂_associator, map₂_whisker_left,
    map₂_whisker_right, Category.assoc, comp_whiskerRight, whiskerLeft_comp,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Post-whiskering by `H` preserves composites of transformations up to the invertible
modification given by the composition constraints of `H`. -/
theorem postWhisker_comp {G G' G'' : B ⥤ᵖ C} (σ : G ⟶ G') (τ : G' ⟶ G'') (H : C ⥤ᵖ D) :
    Nonempty ((StrongTrans.postWhisker σ H ≫ StrongTrans.postWhisker τ H :
      G.comp H ⟶ G''.comp H) ≅ StrongTrans.postWhisker (σ ≫ τ) H) :=
  ⟨StrongTrans.isoMk (fun b => (H.mapComp (σ.app b) (τ.app b)).symm) (by
    intro a b f
    simp only [StrongTrans.categoryStruct_comp_naturality_hom]
    exact map₂_paste H (σ.naturality f).hom (τ.naturality f).hom)⟩

/-! ### Whiskering of modifications -/

/-- The pre-whiskering `ΓF` has the 2-cell `Γ_{F a}` at `a`. -/
theorem modification_preWhisker_app (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} {σ θ : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (a : A) :
    (StrongTrans.Modification.preWhisker F Γ).app a = Γ.app (F.obj a) :=
  rfl

/-- Pre-whiskering by `F` preserves identity modifications. -/
theorem modification_preWhisker_id (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') :
    StrongTrans.Modification.preWhisker F (StrongTrans.Modification.id σ) =
      StrongTrans.Modification.id (StrongTrans.preWhisker F σ) :=
  rfl

/-- Pre-whiskering by `F` preserves vertical composites of modifications. -/
theorem modification_preWhisker_vcomp (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} {σ θ ι : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (Δ : StrongTrans.Modification θ ι) :
    StrongTrans.Modification.preWhisker F (Γ.vcomp Δ) =
      (StrongTrans.Modification.preWhisker F Γ).vcomp
        (StrongTrans.Modification.preWhisker F Δ) :=
  rfl

/-- The post-whiskering `HΓ` has the 2-cell `H(Γ_b)` at `b`. -/
theorem modification_postWhisker_app {G G' : B ⥤ᵖ C} {σ θ : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (H : C ⥤ᵖ D) (b : B) :
    (StrongTrans.Modification.postWhisker Γ H).app b = H.map₂ (Γ.app b) :=
  rfl

/-- Post-whiskering by `H` preserves identity modifications. -/
theorem modification_postWhisker_id {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) :
    StrongTrans.Modification.postWhisker (StrongTrans.Modification.id σ) H =
      StrongTrans.Modification.id (StrongTrans.postWhisker σ H) := by
  ext b
  exact H.map₂_id (σ.app b)

/-- Post-whiskering by `H` preserves vertical composites of modifications. -/
theorem modification_postWhisker_vcomp {G G' : B ⥤ᵖ C} {σ θ ι : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (Δ : StrongTrans.Modification θ ι) (H : C ⥤ᵖ D) :
    StrongTrans.Modification.postWhisker (Γ.vcomp Δ) H =
      (StrongTrans.Modification.postWhisker Γ H).vcomp
        (StrongTrans.Modification.postWhisker Δ H) := by
  ext b
  exact H.map₂_comp (Γ.app b) (Δ.app b)

/-- Whiskering a modification by identity homomorphisms does not change its components. -/
theorem modification_whisker_id {G G' : B ⥤ᵖ C} {σ θ : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (b : B) :
    (StrongTrans.Modification.preWhisker (Pseudofunctor.id B) Γ).app b = Γ.app b ∧
      (StrongTrans.Modification.postWhisker Γ (Pseudofunctor.id C)).app b = Γ.app b :=
  ⟨rfl, rfl⟩

/-! ### Horizontal composition -/

/-- The horizontal composite of `σ : F ⟶ F'` and `τ : G ⟶ G'` has the 1-cell
`G(σ_a) ≫ τ_{F' a}` at `a`: first `Gσ`, then `τF'`. -/
theorem hcomp_app {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C} (σ : F ⟶ F') (τ : G ⟶ G') (a : A) :
    (StrongTrans.hcomp σ τ).app a = G.map (σ.app a) ≫ τ.app (F'.obj a) :=
  rfl

/-- The naturality 2-cells of a transformation `τ` are compatible with the pasting of a square
`φ` through the composition constraints of its two homomorphisms. -/
theorem naturality_paste {G G' : B ⥤ᵖ C} (τ : G ⟶ G') {x₀ x₁ y₀ y₁ : B} {p : x₀ ⟶ y₀}
    {q : x₁ ⟶ y₁} {sa : x₀ ⟶ x₁} {sb : y₀ ⟶ y₁} (φ : p ≫ sb ⟶ sa ≫ q) :
    G.map p ◁ (τ.naturality sb).hom ≫ (α_ _ _ _).inv ≫ (τ.naturality p).hom ▷ G'.map sb ≫
        (α_ _ _ _).hom ≫ τ.app x₀ ◁ ((G'.mapComp p sb).inv ≫ G'.map₂ φ ≫
          (G'.mapComp sa q).hom) ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ ((G.mapComp p sb).inv ≫ G.map₂ φ ≫ (G.mapComp sa q).hom) ▷ τ.app y₁ ≫
        (α_ _ _ _).hom ≫ G.map sa ◁ (τ.naturality q).hom ≫ (α_ _ _ _).inv) ≫
          (τ.naturality sa).hom ▷ G'.map q := by
  have e1 : G.map p ◁ (τ.naturality sb).hom ≫ (α_ _ _ _).inv ≫
      (τ.naturality p).hom ▷ G'.map sb ≫ (α_ _ _ _).hom =
        (α_ _ _ _).inv ≫ (G.mapComp p sb).inv ▷ τ.app y₁ ≫ (τ.naturality (p ≫ sb)).hom ≫
          τ.app x₀ ◁ (G'.mapComp p sb).hom := by
    rw [τ.naturality_comp p sb]
    simp
  have e2 := τ.naturality_naturality φ
  have e3 := τ.naturality_comp sa q
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e1, whiskerLeft_hom_inv_assoc, ← reassoc_of% e2, reassoc_of% e3]
  simp

/-- The horizontal composite is isomorphic to the composite in the other order, `τF` followed by
`G'σ`; the invertible modification has the naturality 2-cells of `τ` as components. -/
theorem hcomp_iso_other_order {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C} (σ : F ⟶ F') (τ : G ⟶ G') :
    ∃ e : StrongTrans.hcomp σ τ ≅ StrongTrans.preWhisker F τ ≫ StrongTrans.postWhisker σ G',
      ∀ a, e.hom.as.app a = (τ.naturality (σ.app a)).hom :=
  ⟨StrongTrans.isoMk (fun a => τ.naturality (σ.app a)) (by
    intro a b f
    simp only [StrongTrans.hcomp, StrongTrans.categoryStruct_comp_naturality_hom]
    exact naturality_paste τ (σ.naturality f).hom), fun _ => rfl⟩

/-- A homomorphism sends the square of unitors of a 1-cell to the square of unitors of its image,
up to its unit and composition constraints. -/
theorem map₂_unitors_paste (G : B ⥤ᵖ C) {x y : B} (p : x ⟶ y) :
    G.map p ◁ ((ρ_ (G.map (𝟙 y))).hom ≫ (G.mapId y).hom) ≫ (ρ_ (G.map p)).hom ≫
        (λ_ (G.map p)).inv =
      ((α_ (G.map p) (G.map (𝟙 y)) (𝟙 (G.obj y))).inv ≫
        ((G.mapComp p (𝟙 y)).inv ≫ G.map₂ ((ρ_ p).hom ≫ (λ_ p).inv) ≫
          (G.mapComp (𝟙 x) p).hom) ▷ 𝟙 (G.obj y) ≫
            (α_ (G.map (𝟙 x)) (G.map p) (𝟙 (G.obj y))).hom ≫
              G.map (𝟙 x) ◁ ((ρ_ (G.map p)).hom ≫ (λ_ (G.map p)).inv) ≫
                (α_ (G.map (𝟙 x)) (𝟙 (G.obj x)) (G.map p)).inv) ≫
        ((ρ_ (G.map (𝟙 x))).hom ≫ (G.mapId x).hom) ▷ G.map p := by
  rw [mapComp_id_left_hom, mapComp_id_right_inv, PrelaxFunctor.map₂_comp]
  simp [-map₂_left_unitor, -map₂_right_unitor, ← PrelaxFunctor.map₂_comp_assoc]

/-- The horizontal composite of identity transformations is isomorphic to the identity
transformation of the composite homomorphism. -/
theorem hcomp_id (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    Nonempty (StrongTrans.hcomp (𝟙 F) (𝟙 G) ≅ 𝟙 (F.comp G)) :=
  ⟨StrongTrans.isoMk (fun a => ρ_ _ ≪≫ G.mapId (F.obj a)) (by
    intro a b f
    simp only [StrongTrans.hcomp, StrongTrans.categoryStruct_comp_naturality_hom]
    exact map₂_unitors_paste G (F.map f))⟩

/-- In the one-object bicategory of the free monoid on two letters with all 1-cells isomorphic,
the horizontal composite of the transformations with components `x` and `y` has component
`x * y`, and this differs from the component `y * x` of the composite in the other order. -/
theorem hcomp_app_chaoticMonoid (a : MonoidalSingleObj (ChaoticMonoid (FreeMonoid Bool))) :
    ((StrongTrans.hcomp (ChaoticMonoid.trans (FreeMonoid.of true))
        (ChaoticMonoid.trans (FreeMonoid.of false))).app a : ChaoticMonoid (FreeMonoid Bool)) =
        ⟨FreeMonoid.of true * FreeMonoid.of false⟩ ∧
      (StrongTrans.hcomp (ChaoticMonoid.trans (FreeMonoid.of true))
        (ChaoticMonoid.trans (FreeMonoid.of false))).app a ≠
        (ChaoticMonoid.trans (FreeMonoid.of false)).app a ≫
          (ChaoticMonoid.trans (FreeMonoid.of true)).app a :=
  ⟨rfl, fun h => ChaoticMonoid.of_mul_of_ne (congrArg ChaoticMonoid.as h)⟩

/-! ### Composition as a homomorphism on each pair of hom bicategories

The composite of modifications `Γ : σ ⟶ σ'` and `Δ : τ ⟶ τ'` is the horizontal composite of `GΓ`
and `ΔF'`; it respects identities and vertical composites.  The composite of transformations
respects composition of transformations up to an invertible modification. -/

section

variable {F F' F'' : A ⥤ᵖ B} {G G' G'' : B ⥤ᵖ C}

/-- The composite of the modifications `Γ` and `Δ`, a modification between horizontal composites:
the horizontal composite of `GΓ` and `ΔF'`. -/
def hcompMod {σ σ' : F ⟶ F'} {τ τ' : G ⟶ G'} (Γ : StrongTrans.Modification σ σ')
    (Δ : StrongTrans.Modification τ τ') :
    StrongTrans.Modification (StrongTrans.hcomp σ τ) (StrongTrans.hcomp σ' τ') :=
  StrongTrans.Modification.hcomp (StrongTrans.Modification.postWhisker Γ G)
    (StrongTrans.Modification.preWhisker F' Δ)

/-- The component of the composite of modifications at `a` is `G(Γ_a)` whiskered by `τ_{F' a}`
followed by `G(σ'_a)` whiskering `Δ_{F' a}`. -/
theorem hcompMod_app {σ σ' : F ⟶ F'} {τ τ' : G ⟶ G'} (Γ : StrongTrans.Modification σ σ')
    (Δ : StrongTrans.Modification τ τ') (a : A) :
    (hcompMod Γ Δ).app a =
      G.map₂ (Γ.app a) ▷ τ.app (F'.obj a) ≫ G.map (σ'.app a) ◁ Δ.app (F'.obj a) :=
  rfl

/-- The composite of identity modifications is the identity of the composite transformation. -/
theorem hcompMod_id (σ : F ⟶ F') (τ : G ⟶ G') :
    hcompMod (StrongTrans.Modification.id σ) (StrongTrans.Modification.id τ) =
      StrongTrans.Modification.id (StrongTrans.hcomp σ τ) := by
  ext a
  change G.map₂ (𝟙 (σ.app a)) ▷ τ.app (F'.obj a) ≫ G.map (σ.app a) ◁ 𝟙 (τ.app (F'.obj a)) =
    𝟙 (G.map (σ.app a) ≫ τ.app (F'.obj a))
  simp

/-- The composite of modifications respects vertical composites. -/
theorem hcompMod_vcomp {σ σ' σ'' : F ⟶ F'} {τ τ' τ'' : G ⟶ G'}
    (Γ : StrongTrans.Modification σ σ') (Γ' : StrongTrans.Modification σ' σ'')
    (Δ : StrongTrans.Modification τ τ') (Δ' : StrongTrans.Modification τ' τ'') :
    hcompMod (Γ.vcomp Γ') (Δ.vcomp Δ') = (hcompMod Γ Δ).vcomp (hcompMod Γ' Δ') := by
  ext a
  change G.map₂ (Γ.app a ≫ Γ'.app a) ▷ τ.app (F'.obj a) ≫
      G.map (σ''.app a) ◁ (Δ.app (F'.obj a) ≫ Δ'.app (F'.obj a)) =
    (G.map₂ (Γ.app a) ▷ τ.app (F'.obj a) ≫ G.map (σ'.app a) ◁ Δ.app (F'.obj a)) ≫
      G.map₂ (Γ'.app a) ▷ τ'.app (F'.obj a) ≫ G.map (σ''.app a) ◁ Δ'.app (F'.obj a)
  rw [PrelaxFunctor.map₂_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Category.assoc, whisker_exchange_assoc]

/-- The composite of composites of transformations is isomorphic to the composite of the two
horizontal composites: horizontal composition is a homomorphism on 1-cells. -/
theorem hcomp_comp (σ : F ⟶ F') (σ' : F' ⟶ F'') (τ : G ⟶ G') (τ' : G' ⟶ G'') :
    Nonempty ((StrongTrans.hcomp σ τ ≫ StrongTrans.hcomp σ' τ' : F.comp G ⟶ F''.comp G'') ≅
      StrongTrans.hcomp (σ ≫ σ') (τ ≫ τ')) := by
  obtain ⟨u⟩ := postWhisker_comp σ σ' G
  obtain ⟨e, -⟩ := hcomp_iso_other_order σ' τ
  let f₁ : F.comp G ⟶ F'.comp G := StrongTrans.postWhisker σ G
  let f₂ : F'.comp G ⟶ F''.comp G := StrongTrans.postWhisker σ' G
  let g₁ : F'.comp G ⟶ F'.comp G' := StrongTrans.preWhisker F' τ
  let g₂ : F'.comp G' ⟶ F''.comp G' := StrongTrans.postWhisker σ' G'
  let h₁ : F''.comp G ⟶ F''.comp G' := StrongTrans.preWhisker F'' τ
  let h₂ : F''.comp G' ⟶ F''.comp G'' := StrongTrans.preWhisker F'' τ'
  have e' : g₁ ≫ g₂ ≅ f₂ ≫ h₁ := e.symm
  have key : (f₁ ≫ g₁) ≫ g₂ ≫ h₂ ≅ (f₁ ≫ f₂) ≫ h₁ ≫ h₂ :=
    (α_ f₁ g₁ (g₂ ≫ h₂)) ≪≫ whiskerLeftIso f₁ ((α_ g₁ g₂ h₂).symm ≪≫
      whiskerRightIso e' h₂ ≪≫ α_ f₂ h₁ h₂) ≪≫ (α_ f₁ f₂ (h₁ ≫ h₂)).symm
  exact ⟨key ≪≫ whiskerRightIso u (h₁ ≫ h₂)⟩

/-- The composite of three transformations in either bracketing has isomorphic components,
through the composition constraint of the last homomorphism. -/
theorem hcomp_assoc_app {H H' : C ⥤ᵖ D} (σ : F ⟶ F') (τ : G ⟶ G') (υ : H ⟶ H') (a : A) :
    Nonempty ((StrongTrans.hcomp (StrongTrans.hcomp σ τ) υ).app a ≅
      H.map (G.map (σ.app a)) ≫ (StrongTrans.hcomp τ υ).app (F'.obj a)) :=
  ⟨whiskerRightIso (H.mapComp (G.map (σ.app a)) (τ.app (F'.obj a))) _ ≪≫ α_ _ _ _⟩

end

/-- Where composing with an identity changes a 1-cell, the horizontal composite of the
transformations with components `m` and `n` has the component `γ m` composed once with `n`: it
carries no identity 1-cell. -/
theorem hcomp_countedDeloop {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]
    (φ φ' : ℕ → ℕ) (ψ : K →+ L) (m : ℕ) (γ γ' : ℕ → ℕ) (δ : L →+ M) (n : ℕ)
    (a : CountedDeloop K) :
    CountedDeloop.Cell.count ((StrongTrans.hcomp (CountedDeloop.trans φ φ' ψ m)
      (CountedDeloop.trans γ γ' δ n)).app a) = γ m + n + 1 :=
  rfl

/-! ### Examples of whiskering -/

/-- The homomorphism of one-object bicategories induced by a homomorphism of monoids: it is the
monoid homomorphism on 1-cells. -/
def chaoticMap {M N : Type} [Monoid M] [Monoid N] (φ : M →* N) :
    MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ MonoidalSingleObj (ChaoticMonoid N) where
  obj _ := MonoidalSingleObj.star _
  map x := (⟨φ (x : ChaoticMonoid M).as⟩ : ChaoticMonoid N)
  map₂ _ := (⟨⟩ : PUnit)
  mapId _ := ChaoticMonoid.iso _ _
  mapComp _ _ := ChaoticMonoid.iso _ _
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- Whiskering the transformation with component `x` by the homomorphism induced by `φ` on the
left gives the component `φ x`; whiskering the transformation with component `y` by it on the
right gives the component `y`. -/
theorem whisker_chaoticMap {M N : Type} [Monoid M] [Monoid N] (φ : M →* N) (x : M) (y : N)
    (a : MonoidalSingleObj (ChaoticMonoid M)) :
    ((StrongTrans.postWhisker (ChaoticMonoid.trans x) (chaoticMap φ)).app a :
        ChaoticMonoid N) = ⟨φ x⟩ ∧
      ((StrongTrans.preWhisker (chaoticMap φ) (ChaoticMonoid.trans y)).app a :
        ChaoticMonoid N) = ⟨y⟩ :=
  ⟨rfl, rfl⟩

/-- The homomorphism `B²K ⥤ᵖ B²L` induced by a homomorphism of abelian groups: it is the group
homomorphism on 2-cells. -/
def deloopMap {K L : Type} [AddCommGroup K] [AddCommGroup L] (φ : K →+ L) :
    DoubleDeloop K ⥤ᵖ DoubleDeloop L where
  obj _ := ⟨⟩
  map _ := ⟨⟩
  map₂ η := DoubleDeloop.cell _ _ (φ (DoubleDeloop.val K η))
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := φ.map_zero
  map₂_comp η θ := φ.map_add η θ
  map₂_whisker_left _ _ _ η := ((zero_add _).trans (add_zero _)).symm
  map₂_whisker_right η _ := ((zero_add _).trans (add_zero _)).symm
  map₂_associator _ _ _ := by
    apply DoubleDeloop.val_injective
    simp
  map₂_left_unitor _ := by
    apply DoubleDeloop.val_injective
    simp
  map₂_right_unitor _ := by
    apply DoubleDeloop.val_injective
    simp

/-- The modification of the identity transformation of the identity homomorphism of `B²K` with
component `k`. -/
def deloopMod {K : Type} [AddCommGroup K] (k : K) :
    StrongTrans.Modification (𝟙 (Pseudofunctor.id (DoubleDeloop K)))
      (𝟙 (Pseudofunctor.id (DoubleDeloop K))) where
  app _ := DoubleDeloop.cell _ _ k
  naturality _ := by
    change (k : K) + (0 + 0) = (0 + 0) + k
    rw [add_zero, add_zero, zero_add]

/-- Whiskering the modification with component `k` by the homomorphism induced by `φ` on the
left gives the component `φ k`; whiskering the modification with component `l` by it on the
right gives the component `l`. -/
theorem modification_whisker_deloopMap {K L : Type} [AddCommGroup K] [AddCommGroup L]
    (φ : K →+ L) (k : K) (l : L) (a : DoubleDeloop K) :
    DoubleDeloop.val L ((StrongTrans.Modification.postWhisker (deloopMod k) (deloopMap φ)).app a) =
        φ k ∧
      DoubleDeloop.val L ((StrongTrans.Modification.preWhisker (deloopMap φ) (deloopMod l)).app a) =
        l :=
  ⟨rfl, rfl⟩

/-! ### The inverse coherence cell of Lemma 2.24 of Schommer-Pries

For an equivalence `F` of skeletal monoidal bicategories with inverse `F⁻¹`, the cell `χ` of `F⁻¹`
is the inverse of that of `F`, pre-whiskered by `F⁻¹ × F⁻¹` and post-whiskered by `F⁻¹`. -/

/-- Whiskering on both sides gives the component `H(σ_{E a})` and the 2-cell `H(σ_{E f})`
conjugated by the composition constraints of `H`, whichever side is whiskered first. -/
theorem whisker_both (E : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) {a b : A}
    (f : a ⟶ b) :
    (StrongTrans.preWhisker E (StrongTrans.postWhisker σ H)).app a = H.map (σ.app (E.obj a)) ∧
      ((StrongTrans.preWhisker E (StrongTrans.postWhisker σ H)).naturality f).hom =
        (H.mapComp (G.map (E.map f)) (σ.app (E.obj b))).inv ≫
          H.map₂ (σ.naturality (E.map f)).hom ≫
            (H.mapComp (σ.app (E.obj a)) (G'.map (E.map f))).hom ∧
      (StrongTrans.postWhisker (StrongTrans.preWhisker E σ) H).app a =
        (StrongTrans.preWhisker E (StrongTrans.postWhisker σ H)).app a :=
  ⟨rfl, rfl, rfl⟩

/-- Whiskering a modification on both sides gives the component `H(Γ_{E a})`. -/
theorem modification_whisker_both (E : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} {σ θ : G ⟶ G'}
    (Γ : StrongTrans.Modification σ θ) (H : C ⥤ᵖ D) (a : A) :
    (StrongTrans.Modification.preWhisker E (StrongTrans.Modification.postWhisker Γ H)).app a =
      H.map₂ (Γ.app (E.obj a)) :=
  rfl

/-- The tensor product of the one-object bicategory of a commutative monoid: the product on
1-cells. -/
def chaoticTensor (M : Type) [CommMonoid M] :
    MonoidalSingleObj (ChaoticMonoid M) × MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ
      MonoidalSingleObj (ChaoticMonoid M) where
  obj _ := MonoidalSingleObj.star _
  map f := (⟨(f.1 : ChaoticMonoid M).as * (f.2 : ChaoticMonoid M).as⟩ : ChaoticMonoid M)
  map₂ _ := (⟨⟩ : PUnit)
  mapId _ := ChaoticMonoid.iso _ _
  mapComp _ _ := ChaoticMonoid.iso _ _
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The product of the homomorphism induced by `φ` with itself. -/
def chaoticPair {M : Type} [CommMonoid M] (φ : M →* M) :
    MonoidalSingleObj (ChaoticMonoid M) × MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ
      MonoidalSingleObj (ChaoticMonoid M) × MonoidalSingleObj (ChaoticMonoid M) where
  obj a := a
  map f := ((chaoticMap φ).map f.1, (chaoticMap φ).map f.2)
  map₂ η := ((chaoticMap φ).map₂ η.1, (chaoticMap φ).map₂ η.2)
  mapId a := Iso.prod ((chaoticMap φ).mapId a.1) ((chaoticMap φ).mapId a.2)
  mapComp f g := Iso.prod ((chaoticMap φ).mapComp f.1 g.1) ((chaoticMap φ).mapComp f.2 g.2)
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The coherence cell with component `u` of the homomorphism induced by `φ`, inverted: from
tensor followed by `φ` to `φ × φ` followed by tensor. -/
def chaoticCoherence {M : Type} [CommMonoid M] (φ : M →* M) (u : M) :
    (chaoticTensor M).comp (chaoticMap φ) ⟶ (chaoticPair φ).comp (chaoticTensor M) where
  app _ := (⟨u⟩ : ChaoticMonoid M)
  naturality _ := ChaoticMonoid.iso _ _
  naturality_naturality _ := Subsingleton.elim (α := PUnit) _ _
  naturality_id _ := Subsingleton.elim (α := PUnit) _ _
  naturality_comp _ _ := Subsingleton.elim (α := PUnit) _ _

/-- For mutually inverse `φ` and `ψ`, the cell whiskered by the map of `ψ` after and its square
before has component `ψ u`, which `φ` carries back to `u`. -/
theorem whisker_inverse_coherence {M : Type} [CommMonoid M] (φ ψ : M →* M)
    (hφψ : ∀ x, φ (ψ x) = x) (u : M)
    (a : MonoidalSingleObj (ChaoticMonoid M) × MonoidalSingleObj (ChaoticMonoid M)) :
    ((StrongTrans.preWhisker (chaoticPair ψ)
        (StrongTrans.postWhisker (chaoticCoherence φ u) (chaoticMap ψ))).app a :
          ChaoticMonoid M) = ⟨ψ u⟩ ∧
      φ ((StrongTrans.preWhisker (chaoticPair ψ)
        (StrongTrans.postWhisker (chaoticCoherence φ u) (chaoticMap ψ))).app a :
          ChaoticMonoid M).as = u :=
  ⟨rfl, hφψ u⟩

/-- For the negation of the integers, which is its own inverse, the whiskered cell of the cell
`1` is `-1`: it is not the cell that was whiskered. -/
theorem whisker_inverse_coherence_int
    (a : MonoidalSingleObj (ChaoticMonoid (Multiplicative ℤ)) ×
      MonoidalSingleObj (ChaoticMonoid (Multiplicative ℤ))) :
    ((StrongTrans.preWhisker (chaoticPair invMonoidHom)
        (StrongTrans.postWhisker (chaoticCoherence invMonoidHom (Multiplicative.ofAdd (1 : ℤ)))
          (chaoticMap invMonoidHom))).app a : ChaoticMonoid (Multiplicative ℤ)) =
        ⟨Multiplicative.ofAdd (-1)⟩ ∧
      Multiplicative.ofAdd (-1 : ℤ) ≠ Multiplicative.ofAdd 1 :=
  ⟨rfl, by decide⟩

/-! ### Whiskering where the units are not strict

In `CountedDeloop K` the 1-cells are natural numbers, the identity is `0` and the composite of
`m` and `n` is `m + n + 1`, so that a composite with an identity 1-cell is never the 1-cell
itself. -/

/-- Pre-whiskering the transformation with component `n` by the homomorphism that is `α` on
1-cells: the component is the 1-cell `n` itself. -/
theorem preWhisker_countedDeloop {K L M : Type} [AddCommGroup K] [AddCommGroup L]
    [AddCommGroup M] (α : ℕ → ℕ) (β : K →+ L) (φ φ' : ℕ → ℕ) (ψ : L →+ M) (n : ℕ)
    (a : CountedDeloop K) :
    CountedDeloop.Cell.count ((StrongTrans.preWhisker (CountedDeloop.map α β)
      (CountedDeloop.trans φ φ' ψ n)).app a) = n :=
  rfl

/-- Post-whiskering the transformation with component `n` by the homomorphism that is `γ` on
1-cells: the component is the 1-cell `γ n`. -/
theorem postWhisker_countedDeloop {K L M : Type} [AddCommGroup K] [AddCommGroup L]
    [AddCommGroup M] (φ φ' : ℕ → ℕ) (ψ : K →+ L) (n : ℕ) (γ : ℕ → ℕ) (δ : L →+ M)
    (a : CountedDeloop K) :
    CountedDeloop.Cell.count ((StrongTrans.postWhisker (CountedDeloop.trans φ φ' ψ n)
      (CountedDeloop.map γ δ)).app a) = γ n :=
  rfl

/-- Pre-whiskering the modification with component `k` between the transformations with
components `m` and `n`: the component is the 2-cell `k` from the 1-cell `m` to the 1-cell `n`. -/
theorem modification_preWhisker_countedDeloop {K L M : Type} [AddCommGroup K] [AddCommGroup L]
    [AddCommGroup M] (α : ℕ → ℕ) (β : K →+ L) (φ φ' : ℕ → ℕ) (ψ : L →+ M) (m n : ℕ) (k : M)
    (a : CountedDeloop K) :
    CountedDeloop.data ((StrongTrans.Modification.preWhisker (CountedDeloop.map α β)
      (CountedDeloop.modification φ φ' ψ m n k)).app a) = (m, n, k) :=
  rfl

/-- Post-whiskering the modification with component `k` between the transformations with
components `m` and `n` by the homomorphism that is `γ` on 1-cells and `δ` on 2-cells: the
component is the 2-cell `δ k` from the 1-cell `γ m` to the 1-cell `γ n`. -/
theorem modification_postWhisker_countedDeloop {K L M : Type} [AddCommGroup K] [AddCommGroup L]
    [AddCommGroup M] (φ φ' : ℕ → ℕ) (ψ : K →+ L) (m n : ℕ) (k : L) (γ : ℕ → ℕ) (δ : L →+ M)
    (a : CountedDeloop K) :
    CountedDeloop.data ((StrongTrans.Modification.postWhisker
      (CountedDeloop.modification φ φ' ψ m n k) (CountedDeloop.map γ δ)).app a) =
      (γ m, γ n, δ k) :=
  rfl

/-- Post-whiskering by a composite is post-whiskering twice: the 1-cells agree. -/
theorem postWhisker_postWhisker {G G' : A ⥤ᵖ B} (σ : G ⟶ G') (H : B ⥤ᵖ C) (K : C ⥤ᵖ D)
    (a : A) :
    (StrongTrans.postWhisker σ (H.comp K)).app a =
      (StrongTrans.postWhisker (StrongTrans.postWhisker σ H) K).app a :=
  rfl

/-! ### Equivalences of bicategories -/

/-- The components of an invertible modification are invertible 2-cells. -/
def appIso {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) (a : B) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m : η ⟶ η => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m : θ ⟶ θ => m.as.app a) e.inv_hom_id

/-- The components of an equivalence in a bicategory of homomorphisms are equivalences. -/
theorem isEquivalence_app {F G : B ⥤ᵖ C} {σ : F ⟶ G} (h : Bicategory.IsEquivalence σ) (a : B) :
    Bicategory.IsEquivalence (σ.app a) := by
  obtain ⟨τ, ⟨u⟩, ⟨c⟩⟩ := h
  exact ⟨τ.app a, ⟨appIso u a⟩, ⟨appIso c a⟩⟩

/-- Whiskering on the right by an equivalence is injective on 2-cells. -/
theorem whiskerRight_injective {a b c : B} {f g : a ⟶ b} {k : b ⟶ c}
    (hk : Bicategory.IsEquivalence k) {η θ : f ⟶ g} (h : η ▷ k = θ ▷ k) : η = θ := by
  obtain ⟨t, ⟨u⟩, -⟩ := hk
  have h1 : η ▷ (k ≫ t) = θ ▷ (k ≫ t) := by
    rw [whiskerRight_comp, whiskerRight_comp, h]
  have h2 : ∀ ζ : f ⟶ g, ζ ▷ 𝟙 b = f ◁ u.hom ≫ ζ ▷ (k ≫ t) ≫ g ◁ u.inv := fun ζ => by
    rw [whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have h3 : η ▷ 𝟙 b = θ ▷ 𝟙 b := by rw [h2 η, h2 θ, h1]
  simpa only [whiskerRight_id, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] using h3

/-- The composite of the identity homomorphism with itself is the identity homomorphism. -/
theorem id_comp_id (B : Type u₂) [Bicategory.{w₂, v₂} B] :
    (Pseudofunctor.id B).comp (Pseudofunctor.id B) = Pseudofunctor.id B := by
  apply Bicat.pseudofunctor_ext <;> first
    | rfl
    | (apply heq_of_eq; ext; exact Category.comp_id _)

/-- The identity homomorphism is an equivalence of bicategories. -/
theorem isEquivalence_id (B : Type u₂) [Bicategory.{w₂, v₂} B] :
    (Pseudofunctor.id B).IsEquivalence := by
  have h : Bicategory.Equivalent (B ⥤ᵖ B) (Pseudofunctor.id B)
      ((Pseudofunctor.id B).comp (Pseudofunctor.id B)) := by
    rw [id_comp_id]
    exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨Pseudofunctor.id B, h, h⟩

/-- An equivalence of bicategories is essentially surjective on objects. -/
theorem exists_equivalent_obj_of_isEquivalence {F : A ⥤ᵖ B} (h : F.IsEquivalence) (b : B) :
    ∃ a : A, Bicategory.Equivalent B b (F.obj a) := by
  obtain ⟨G, ⟨σ, hσ⟩, -⟩ := h
  exact ⟨G.obj b, σ.app b, isEquivalence_app hσ b⟩

/-- An equivalence of bicategories is injective on 2-cells. -/
theorem map₂_injective_of_isEquivalence {F : A ⥤ᵖ B} (h : F.IsEquivalence) {a a' : A}
    {f g : a ⟶ a'} {η θ : f ⟶ g} (hηθ : F.map₂ η = F.map₂ θ) : η = θ := by
  obtain ⟨G, -, ⟨σ, hσ⟩⟩ := h
  have h1 := σ.naturality_naturality η
  have h2 := σ.naturality_naturality θ
  have h3 : (F.comp G).map₂ η = (F.comp G).map₂ θ := congrArg G.map₂ hηθ
  rw [h3, ← h2] at h1
  exact whiskerRight_injective (isEquivalence_app hσ a')
    ((Iso.cancel_iso_hom_right _ _ (σ.naturality g)).mp h1)

/-- Equivalence of objects of a bicategory is symmetric. -/
theorem equivalent_symm {a b : B} (h : Bicategory.Equivalent B a b) :
    Bicategory.Equivalent B b a := by
  obtain ⟨f, g, ⟨u⟩, ⟨c⟩⟩ := h
  exact ⟨g, f, ⟨c.symm⟩, ⟨u.symm⟩⟩

/-- The two equivalences in the definition may be taken in either direction. -/
theorem isEquivalence_iff_symm (F : A ⥤ᵖ B) :
    F.IsEquivalence ↔ ∃ G : B ⥤ᵖ A,
      Bicategory.Equivalent (B ⥤ᵖ B) (G.comp F) (Pseudofunctor.id B) ∧
        Bicategory.Equivalent (A ⥤ᵖ A) (F.comp G) (Pseudofunctor.id A) :=
  ⟨fun ⟨G, h₁, h₂⟩ => ⟨G, equivalent_symm h₁, equivalent_symm h₂⟩,
    fun ⟨G, h₁, h₂⟩ => ⟨G, equivalent_symm h₁, equivalent_symm h₂⟩⟩

/-- **The criterion**: a homomorphism is an equivalence of bicategories exactly when it is a
biequivalence, every object of the target being equivalent to one of its values and the functors on
the categories of 1-cells being equivalences. -/
theorem isEquivalence_iff_isBiequivalence (F : A ⥤ᵖ B) : F.IsEquivalence ↔ F.IsBiequivalence :=
  ⟨IsEquivalence.isBiequivalence, IsBiequivalence.isEquivalence F⟩

/-! ### Examples of equivalences -/

/-- Two objects with an adjoint equivalence between them are equivalent. -/
theorem equivalent_of_equivalence {a b : B} (e : a ≌ b) : Bicategory.Equivalent B a b :=
  ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- The inclusion of a point into the bicategory of two isomorphic points. -/
def pointOfTwo : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ LocallyDiscrete (Codiscrete Bool) :=
  ((Functor.const (Discrete PUnit.{1})).obj (Codiscrete.mk false)).toPseudofunctor

/-- The projection of the bicategory of two isomorphic points onto a point. -/
def twoToPoint : LocallyDiscrete (Codiscrete Bool) ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1}) :=
  ((Functor.const (Codiscrete Bool)).obj (Discrete.mk PUnit.unit)).toPseudofunctor

/-- The projection of the arrow `false ≤ true` onto a point. -/
def arrowToPoint : LocallyDiscrete Bool ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1}) :=
  ((Functor.const Bool).obj (Discrete.mk PUnit.unit)).toPseudofunctor

/-- The inclusion of the end point `false` of the arrow `false ≤ true`. -/
def pointOfArrow : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ LocallyDiscrete Bool :=
  ((Functor.const (Discrete PUnit.{1})).obj false).toPseudofunctor

/-- The inclusion of a point into two isomorphic points is an equivalence of bicategories,
although it is not surjective on objects. -/
theorem isEquivalence_pointOfTwo :
    pointOfTwo.IsEquivalence ∧ ∀ a, pointOfTwo.obj a ≠ ⟨⟨true⟩⟩ :=
  ⟨⟨twoToPoint,
    equivalent_of_equivalence (LocallyDiscrete.equivOfNatIso
      (F := Pseudofunctor.id _) (G := twoToPoint.comp pointOfTwo)
      (fun _ => Codiscrete.iso _ _) (fun _ => rfl)),
    equivalent_of_equivalence (LocallyDiscrete.equivOfNatIso
      (F := Pseudofunctor.id _) (G := pointOfTwo.comp twoToPoint)
      (fun _ => eqToIso (Subsingleton.elim _ _)) (fun _ => Subsingleton.elim _ _))⟩,
    fun _ h => Bool.false_ne_true (congrArg (fun x => x.as.as) h)⟩

/-- The projection of the arrow `false ≤ true` onto a point is not an equivalence of
bicategories: the two end points are not equivalent. -/
theorem not_isEquivalence_arrowToPoint : ¬ arrowToPoint.IsEquivalence := by
  rintro ⟨G, -, ⟨σ, τ, -, -⟩⟩
  have f₁ : true ⟶ (G.obj ⟨⟨PUnit.unit⟩⟩).as := (σ.app ⟨true⟩).as
  have f₂ : (G.obj ⟨⟨PUnit.unit⟩⟩).as ⟶ false := (τ.app ⟨false⟩).as
  exact absurd (leOfHom (f₁ ≫ f₂)) (by decide)

/-- The inclusion of an end point of the arrow `false ≤ true` is not an equivalence of
bicategories: the other end point is not equivalent to it. -/
theorem not_isEquivalence_pointOfArrow : ¬ pointOfArrow.IsEquivalence := by
  intro h
  obtain ⟨a, f, -⟩ := exists_equivalent_obj_of_isEquivalence h ⟨true⟩
  have hle : true ≤ false := leOfHom f.as
  exact absurd hle (by decide)

/-! ### Equivalences between bicategories with many 2-cells -/

/-- A homomorphism between counted deloopings, the map `φ` on 1-cells and the group homomorphism
`ψ` on 2-cells, is an equivalence of bicategories exactly when `ψ` is bijective, whatever `φ`
is: an equivalence is bijective on 2-cells and need not be injective or surjective on
1-cells. -/
theorem isEquivalence_countedDeloop_map_iff {K L : Type u₁} [AddCommGroup K] [AddCommGroup L]
    (φ : ℕ → ℕ) (ψ : K →+ L) :
    (CountedDeloop.map φ ψ).IsEquivalence ↔ Function.Bijective ψ := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun l => ?_⟩
    · exact map₂_injective_of_isEquivalence h
        (f := (𝟙 (⟨⟩ : CountedDeloop K))) (g := 𝟙 _) (η := a) (θ := b) hab
    · obtain ⟨G, ⟨σ, -⟩, -⟩ := h
      have hl : (l : L) + CountedDeloop.val (σ.naturality (𝟙 (⟨⟩ : CountedDeloop L))).hom =
          CountedDeloop.val (σ.naturality (𝟙 (⟨⟩ : CountedDeloop L))).hom +
            ψ (CountedDeloop.val (G.map₂ (show (𝟙 (⟨⟩ : CountedDeloop L)) ⟶ 𝟙 _ from l))) :=
        congrArg CountedDeloop.val (σ.naturality_naturality
          (show (𝟙 (⟨⟩ : CountedDeloop L)) ⟶ 𝟙 _ from l))
      rw [add_comm] at hl
      exact ⟨_, (add_left_cancel hl).symm⟩
  · intro h
    let e : K ≃+ L := AddEquiv.ofBijective ψ h
    refine ⟨CountedDeloop.map (fun n => n) e.symm.toAddMonoidHom, ?_, ?_⟩
    · exact CountedDeloop.equivalent_of_map₂_eq _ _
        (fun η => (e.apply_symm_apply (CountedDeloop.val η)).symm) (fun _ => rfl)
        (fun _ => show ψ (0 : K) + (0 : L) = 0 by rw [map_zero, add_zero]) (fun _ _ => rfl)
        (fun _ _ => show ψ (0 : K) + (0 : L) = 0 by rw [map_zero, add_zero])
    · exact CountedDeloop.equivalent_of_map₂_eq _ _
        (fun η => (e.symm_apply_apply (CountedDeloop.val η)).symm) (fun _ => rfl)
        (fun _ => show e.symm (0 : L) + (0 : K) = 0 by rw [map_zero, add_zero])
        (fun _ _ => rfl)
        (fun _ _ => show e.symm (0 : L) + (0 : K) = 0 by rw [map_zero, add_zero])

/-- Sending every 1-cell of the counted delooping of the integers to the identity 1-cell and
keeping the 2-cells is an equivalence of bicategories that is not injective on 1-cells. -/
theorem isEquivalence_countedDeloop_collapse :
    (CountedDeloop.map (fun _ => 0) (AddMonoidHom.id ℤ)).IsEquivalence :=
  (isEquivalence_countedDeloop_map_iff _ _).2 Function.bijective_id

/-- Keeping the 1-cells of the counted delooping of the integers and sending every 2-cell to
`0` is not an equivalence of bicategories: it identifies the 2-cells `0` and `1`. -/
theorem not_isEquivalence_countedDeloop_zero :
    ¬ (CountedDeloop.map (fun n => n) (0 : ℤ →+ ℤ)).IsEquivalence := fun h =>
  absurd (((isEquivalence_countedDeloop_map_iff _ _).1 h).1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Keeping the 1-cells of the counted delooping of the integers and doubling the 2-cells is
not an equivalence of bicategories, although it is injective on 2-cells: the 2-cell `1` is not
in its image. -/
theorem not_isEquivalence_countedDeloop_double :
    ¬ (CountedDeloop.map (fun n => n) (AddMonoidHom.mulLeft (2 : ℤ))).IsEquivalence := fun h => by
  obtain ⟨k, hk⟩ := ((isEquivalence_countedDeloop_map_iff _ _).1 h).2 1
  have hk' : 2 * k = 1 := hk
  omega

/-! ### The whiskering of Lemma 2.24 by an inverse equivalence -/

/-- The transformation with component the unit element from a homomorphism to another one
between one-object bicategories in which all parallel 1-cells are isomorphic. -/
def chaoticOne {M : Type} [CommMonoid M]
    (P Q : MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ MonoidalSingleObj (ChaoticMonoid M)) :
    P ⟶ Q where
  app _ := (⟨1⟩ : ChaoticMonoid M)
  naturality _ := ChaoticMonoid.iso _ _
  naturality_naturality _ := Subsingleton.elim (α := PUnit) _ _
  naturality_id _ := Subsingleton.elim (α := PUnit) _ _
  naturality_comp _ _ := Subsingleton.elim (α := PUnit) _ _

/-- Any two homomorphisms between chaotic one-object bicategories of a monoid are equivalent. -/
theorem equivalent_chaotic {M : Type} [CommMonoid M]
    (P Q : MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ MonoidalSingleObj (ChaoticMonoid M)) :
    Bicategory.Equivalent (MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ
      MonoidalSingleObj (ChaoticMonoid M)) P Q :=
  ⟨chaoticOne P Q, chaoticOne Q P,
    ⟨StrongTrans.isoMk (fun _ => ChaoticMonoid.iso _ _)
      (fun _ => Subsingleton.elim (α := PUnit) _ _)⟩,
    ⟨StrongTrans.isoMk (fun _ => ChaoticMonoid.iso _ _)
      (fun _ => Subsingleton.elim (α := PUnit) _ _)⟩⟩

/-- The negation of the integers induces an equivalence of bicategories, with itself as inverse.
Its coherence cell with component `1`, whiskered by this inverse on both sides, has component
`-1`, so that the whiskered cell is neither the cell itself nor trivial. -/
theorem lemma_2_24_equivalence_instance
    (a : MonoidalSingleObj (ChaoticMonoid (Multiplicative ℤ)) ×
      MonoidalSingleObj (ChaoticMonoid (Multiplicative ℤ))) :
    (chaoticMap (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ)).IsEquivalence ∧
      ((StrongTrans.preWhisker (chaoticPair invMonoidHom)
        (StrongTrans.postWhisker (chaoticCoherence invMonoidHom (Multiplicative.ofAdd (1 : ℤ)))
          (chaoticMap invMonoidHom))).app a : ChaoticMonoid (Multiplicative ℤ)) =
        ⟨Multiplicative.ofAdd (-1)⟩ :=
  ⟨⟨chaoticMap invMonoidHom, equivalent_chaotic _ _, equivalent_chaotic _ _⟩, rfl⟩

end CategoryTheory.Pseudofunctor.Sanity
