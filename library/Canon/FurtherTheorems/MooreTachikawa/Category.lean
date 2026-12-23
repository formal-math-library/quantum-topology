/-
The category of Moore and Tachikawa.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Identity
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Naturality
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReductiveProduct
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of Moore and Tachikawa

The objects are the reductive complex groups, and the morphisms are the correspondences up to
isomorphism.  Morphisms compose by symplectic reduction, and the identity is the cotangent bundle.

## Main definitions

* `FurtherTheorems.MooreTachikawa.HS`: the objects.
* `FurtherTheorems.MooreTachikawa.HS.category`: the category.

## Main results

* `FurtherTheorems.MooreTachikawa.HS.homMk_comp_eq`: composition is symplectic reduction.
-/

noncomputable section

open CategoryTheory HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa

/-- An object of the category `HS` of Moore and Tachikawa: a reductive complex algebraic group.

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: the groups are reductive, the page's semisimple ones being a special case. -/
structure HS where
  /-- The group. -/
  group : ComplexAlgebraicGroup
  /-- The group is reductive. -/
  isReductive : IsReductive ℂ group.functions

namespace Correspondence

variable {G H : ComplexAlgebraicGroup}

theorem Isomorphic.refl (X : Correspondence G H) : X.Isomorphic X :=
  ⟨AlgEquiv.refl, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ ↦ rfl⟩⟩

theorem Isomorphic.trans {X Y Z : Correspondence G H} (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) :
    X.Isomorphic Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, ⟨fun a b ↦ by simp [he.bracket, hf.bracket],
    fun g a ↦ by simp [he.source_act, hf.source_act],
    fun g a ↦ by simp [he.target_act, hf.target_act],
    fun ξ ↦ by simp [he.source_comoment, hf.source_comoment],
    fun ξ ↦ by simp [he.target_comoment, hf.target_comoment],
    fun t a ↦ by simp [he.scaling_act, hf.scaling_act]⟩⟩

theorem Isomorphic.symm {X Y : Correspondence G H} (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, ⟨fun a b ↦ e.symm_apply_eq.mpr (by simp [he.bracket]),
    fun g a ↦ e.symm_apply_eq.mpr (by simp [he.source_act]),
    fun g a ↦ e.symm_apply_eq.mpr (by simp [he.target_act]),
    fun ξ ↦ e.symm_apply_eq.mpr (by simp [he.source_comoment]),
    fun ξ ↦ e.symm_apply_eq.mpr (by simp [he.target_comoment]),
    fun t a ↦ e.symm_apply_eq.mpr (by simp [he.scaling_act])⟩⟩

instance setoid (G H : ComplexAlgebraicGroup) : Setoid (Correspondence G H) where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

end Correspondence

open Correspondence

/-- The cotangent bundle of a group, as a correspondence. -/
def cotangent (G : ComplexAlgebraicGroup) : Correspondence G G :=
  (exists_isCotangent G).choose

theorem isCotangent_cotangent (G : ComplexAlgebraicGroup) : (cotangent G).IsCotangent :=
  (exists_isCotangent G).choose_spec

namespace HS

/-- A composite of two correspondences. -/
def comp {G H K : HS} (X : Correspondence G.group H.group) (Y : Correspondence H.group K.group) :
    Correspondence G.group K.group :=
  (exists_isComposite X Y H.isReductive).choose

theorem isComposite_comp {G H K : HS} (X : Correspondence G.group H.group)
    (Y : Correspondence H.group K.group) : X.IsComposite Y (comp X Y) :=
  (exists_isComposite X Y H.isReductive).choose_spec

/-- The category `HS` of Moore and Tachikawa.  A morphism from `G` to `H` is an isomorphism class of
symplectic correspondences, the composite is the symplectic quotient of the product by the middle
group, and the identity of `G` is the cotangent bundle `T*G`.

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: composites and the cotangent bundle are chosen among isomorphic ones. -/
instance category : Category HS where
  Hom G H := Quotient (Correspondence.setoid G.group H.group)
  id G := ⟦cotangent G.group⟧
  comp := Quotient.map₂ comp fun _ _ hX _ _ hY ↦
    (isComposite_comp _ _).isomorphic hX hY (isComposite_comp _ _)
  id_comp := fun {G _} f ↦ Quotient.inductionOn f fun X ↦ Quotient.sound
    ((isComposite_comp _ _).isomorphic (.refl _) (.refl _)
      ((isCotangent_cotangent G.group).isComposite_left X))
  comp_id := fun {_ H} f ↦ Quotient.inductionOn f fun X ↦ Quotient.sound
    ((isComposite_comp _ _).isomorphic (.refl _) (.refl _)
      ((isCotangent_cotangent H.group).isComposite_right X))
  assoc := fun {_ H K _} f g h ↦ Quotient.inductionOn₃ f g h fun X Y Z ↦ Quotient.sound
    (((isComposite_comp X Y).assoc H.isReductive K.isReductive (isComposite_comp Y Z)
      (isComposite_comp _ Z)).isomorphic (.refl _) (.refl _) (isComposite_comp _ _))

/-- The morphism given by a correspondence. -/
def homMk {G H : HS} (X : Correspondence G.group H.group) : G ⟶ H :=
  Quotient.mk _ X

theorem homMk_eq {G H : HS} {X Y : Correspondence G.group H.group} :
    homMk X = homMk Y ↔ X.Isomorphic Y :=
  Quotient.eq

/-- Morphisms compose by symplectic reduction. -/
theorem homMk_comp_eq {G H K : HS} {X : Correspondence G.group H.group}
    {Y : Correspondence H.group K.group} {Z : Correspondence G.group K.group} :
    homMk X ≫ homMk Y = homMk Z ↔ X.IsComposite Y Z :=
  homMk_eq.trans ⟨fun h ↦ (isComposite_comp X Y).of_isomorphic h,
    fun h ↦ (isComposite_comp X Y).isomorphic (.refl _) (.refl _) h⟩

/-- A homomorphism `H → G` of groups, given on functions by `φ`, as a morphism from `G` to `H`: the
cotangent bundle of `G` with the second copy of `G` read through it. -/
def ofHom {G H : HS} (φ : G.group.functions →ₐc[ℂ] H.group.functions) : G ⟶ H :=
  homMk ((cotangent G.group).pullTarget φ)

theorem homMk_ofHom {G H K : HS} (X : Correspondence G.group H.group)
    (φ : H.group.functions →ₐc[ℂ] K.group.functions) :
    homMk X ≫ ofHom φ = homMk (X.pullTarget φ) :=
  homMk_comp_eq.mpr (((isCotangent_cotangent H.group).isComposite_right X).pullTarget φ)

theorem ofHom_comp {G H K : HS} (φ : G.group.functions →ₐc[ℂ] H.group.functions)
    (ψ : H.group.functions →ₐc[ℂ] K.group.functions) : ofHom φ ≫ ofHom ψ = ofHom (ψ.comp φ) := by
  rw [ofHom, homMk_ofHom]
  refine homMk_eq.mpr ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k a ↦ ?_, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact DFunLike.congr_fun (((pullAction_act ψ _ k).trans (pullAction_act φ _ _)).trans
    (pullAction_act (ψ.comp φ) _ k).symm) a

theorem ofHom_id (G : HS) : ofHom (BialgHom.id ℂ G.group.functions) = 𝟙 G := by
  refine homMk_eq.mpr ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k a ↦ ?_, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact DFunLike.congr_fun (pullAction_act (BialgHom.id ℂ _) (cotangent G.group).target k) a

/-- An isomorphism of groups followed by a correspondence. -/
theorem ofHom_homMk {G H K : HS} (e : G.group.functions ≃ₐc[ℂ] H.group.functions)
    (X : Correspondence H.group K.group) :
    ofHom e.toBialgHom ≫ homMk X = homMk (X.pullSource e.symm.toBialgHom) :=
  homMk_comp_eq.mpr ((((isCotangent_cotangent G.group).isComposite_left _).pullMiddle e).congr
    (.refl _) (isomorphic_iff.2 (((pullSource_toMoment _ X).trans (pullSource_toMoment _ _)).congr
      (fun s ↦ Prod.ext (congrArg toConv (AlgHom.ext fun f ↦
        congrArg s.1.ofConv (e.apply_symm_apply f))) rfl) fun r ↦ Prod.ext
          (PointDerivation.ext fun f ↦
            congrArg (PointDerivation.toForm ℂ _ r.1) (e.apply_symm_apply f)) rfl)))

/-- An isomorphism of groups as an isomorphism of the category. -/
def ofIso {G H : HS} (e : G.group.functions ≃ₐc[ℂ] H.group.functions) : G ≅ H where
  hom := ofHom e.toBialgHom
  inv := ofHom e.symm.toBialgHom
  hom_inv_id := by
    rw [ofHom_comp, ← ofHom_id]
    exact congrArg ofHom (BialgHom.ext e.symm_apply_apply)
  inv_hom_id := by
    rw [ofHom_comp, ← ofHom_id]
    exact congrArg ofHom (BialgHom.ext e.apply_symm_apply)

end HS

end FurtherTheorems.MooreTachikawa
