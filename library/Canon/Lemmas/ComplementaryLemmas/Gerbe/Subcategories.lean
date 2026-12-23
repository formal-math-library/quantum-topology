/-
Stacks of subcategories of a fixed category.
-/
import Canon.CategoryTheory.Bicategory.CoherentPullback
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Stacks of subcategories

Let `P U ⊆ A` be full subcategories of a fixed category, one for each element `U` of a preorder
with a least element, and smaller for larger `U`.  The inverse images along `U ≤ V` are the
inclusions `P V ⊆ P U`.  If every covering of a topology contains the least element, then the maps
between two objects form a sheaf, and if moreover `P U` is the intersection of the `P V` for `V` in
a covering of `U`, then the categories `P U` form a stack.

## Main results

* `ComplementaryLemmas.subcategories P hP`: the pseudofunctor.
* `ComplementaryLemmas.isStack_subcategories`: the stack condition.
-/

universe v₁ u₁ u

open CategoryTheory Opposite Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat ObjectProperty

namespace ComplementaryLemmas

variable {S : Type u} [Preorder S] {A : Type u₁} [Category.{v₁} A] (P : S → ObjectProperty A)
  (hP : ∀ ⦃U V⦄, U ≤ V → P V ≤ P U)

/-- The inclusions of a decreasing family of subcategories are coherent inverse images. -/
theorem coherentPullback_ιOfLE :
    CoherentPullback (D := fun U ↦ (P U).FullSubcategory) (fun f ↦ ιOfLE (hP (leOfHom f)))
      (fun _ ↦ Iso.refl _) (fun _ _ ↦ Iso.refl _) where
  pullComp_assoc _ _ _ _ := (Category.id_comp _).symm
  pullComp_id_left _ _ := Category.id_comp _
  pullComp_id_right _ _ := Category.id_comp _

/-- The pseudofunctor of a decreasing family of subcategories and their inclusions. -/
abbrev subcategories : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{v₁, u₁} :=
  (coherentPullback_ιOfLE P hP).pseudofunctor

variable {P hP}

/-- The comparison maps of the inverse images are identities. -/
theorem subcategories_mapComp'_hom_app {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : g.op.toLoc ≫ f.op.toLoc = h.op.toLoc) (M : (P Z).FullSubcategory) :
    (((subcategories P hP).mapComp' g.op.toLoc f.op.toLoc h.op.toLoc w).hom.toNatTrans.app M).hom =
      𝟙 M.obj := by
  obtain rfl : h = f ≫ g := Subsingleton.elim _ _
  exact congrArg (fun a ↦ (a.hom.toNatTrans.app M).hom)
    ((subcategories P hP).mapComp'_eq_mapComp g.op.toLoc f.op.toLoc)

/-- The inverses of the comparison maps of the inverse images are identities. -/
theorem subcategories_mapComp'_inv_app {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : g.op.toLoc ≫ f.op.toLoc = h.op.toLoc) (M : (P Z).FullSubcategory) :
    (((subcategories P hP).mapComp' g.op.toLoc f.op.toLoc h.op.toLoc w).inv.toNatTrans.app M).hom =
      𝟙 M.obj := by
  obtain rfl : h = f ≫ g := Subsingleton.elim _ _
  exact congrArg (fun a ↦ (a.inv.toNatTrans.app M).hom)
    ((subcategories P hP).mapComp'_eq_mapComp g.op.toLoc f.op.toLoc)

/-- The inverse image of a map is the same map. -/
theorem subcategories_pullHom_hom {X₁ X₂ Y Y' : S} {M₁ : (P X₁).FullSubcategory}
    {M₂ : (P X₂).FullSubcategory} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (ιOfLE (hP (leOfHom f₁))).obj M₁ ⟶ (ιOfLE (hP (leOfHom f₂))).obj M₂) (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    (pullHom (F := subcategories P hP) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ g gf₁ gf₂
      h₁ h₂).hom = φ.hom := by
  refine (congrArg₂ (· ≫ ·) (subcategories_mapComp'_hom_app g f₁ gf₁ _ M₁) (congrArg₂ (· ≫ ·)
    (rfl : _ = φ.hom) (subcategories_mapComp'_inv_app g f₂ gf₂ _ M₂))).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The restriction of a map is the same map. -/
theorem subcategories_presheafHom_map_hom {U : S} (M N : (P U).FullSubcategory) {T T' : Over U}
    (p : T' ⟶ T) (φ : ((subcategories P hP).presheafHom M N).obj (op T)) :
    (((subcategories P hP).presheafHom M N).map p.op φ).hom = φ.hom :=
  subcategories_pullHom_hom φ p.left T'.hom T'.hom (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The restriction of a map of a descent datum is the same map. -/
theorem subcategories_descentData_hom {U : S} {ι : Type*} {X : ι → S} {f : ∀ i, X i ⟶ U}
    (D : (subcategories P hP).DescentData f) {Y Y' : S} (g : Y' ⟶ Y) (q : Y ⟶ U) (q' : Y' ⟶ U)
    {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (f₁' : Y' ⟶ X i₁) (f₂' : Y' ⟶ X i₂) :
    (D.hom q' f₁' f₂' (Subsingleton.elim _ _) (Subsingleton.elim _ _)).hom =
      (D.hom q f₁ f₂ (Subsingleton.elim _ _) (Subsingleton.elim _ _)).hom := by
  have e := D.pullHom_hom g q q' (Subsingleton.elim _ _) f₁ f₂ (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) f₁' f₂' (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact (congrArg (fun a ↦ a.hom) e).symm.trans (subcategories_pullHom_hom _ g _ _ _ _)

variable [OrderBot S] {J : GrothendieckTopology S}

/-- Maps between objects of the subcategories form a sheaf, if every covering contains the least
element. -/
theorem isPrestack_subcategories (h₀ : ∀ ⦃U⦄, ∀ R ∈ J U, R (homOfLE (bot_le : ⊥ ≤ U))) :
    (subcategories P hP).IsPrestack J where
  isSheaf {U} M N := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R hR x hx
    let T₀ : Over U := Over.mk (homOfLE bot_le : ⊥ ⟶ U)
    let f₀ : T₀ ⟶ T := Over.homMk (homOfLE bot_le)
    have hf₀ : R f₀ := (Sieve.overEquiv_iff R _).1 (h₀ _ hR)
    have key (T' : Over U) (f : T' ⟶ T) (hf : R f) : (x f₀ hf₀).hom = (x f hf).hom := by
      have e := hx (𝟙 T₀) (Over.homMk (homOfLE bot_le) : T₀ ⟶ T') hf₀ hf
        (by ext; exact Subsingleton.elim _ _)
      exact (subcategories_presheafHom_map_hom M N _ _).symm.trans
        ((congrArg (fun a ↦ a.hom) e).trans (subcategories_presheafHom_map_hom M N _ _))
    let y₀ : ((subcategories P hP).presheafHom M N).obj (op T) := homMk (x f₀ hf₀).hom
    have h₁ (T' : Over U) (f : T' ⟶ T) (hf : R f) :=
      (subcategories_presheafHom_map_hom M N f y₀).trans (key T' f hf)
    refine ⟨y₀, fun T' f hf ↦ hom_ext _ (h₁ T' f hf), fun y hy ↦ ?_⟩
    have h₂ := (subcategories_presheafHom_map_hom M N f₀ y).symm.trans
      (congrArg (fun a ↦ a.hom) (hy f₀ hf₀))
    exact hom_ext _ h₂

/-- The objects of a descent datum are isomorphic, as they agree over the least element. -/
def descentDataIso {U : S} {ι : Type*} {X : ι → S} {f : ∀ i, X i ⟶ U}
    (D : (subcategories P hP).DescentData f) (i₁ i₂ : ι) :
    (show (P (X i₁)).FullSubcategory from D.obj i₁).obj ≅
      (show (P (X i₂)).FullSubcategory from D.obj i₂).obj :=
  (P ⊥).ι.mapIso (D.iso (homOfLE bot_le) (homOfLE bot_le) (homOfLE bot_le)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- If every covering contains the least element and `P U` is the property to be in `P V` for all
`V` of a covering of `U`, then the subcategories form a stack. -/
theorem isStack_subcategories [∀ U, (P U).IsClosedUnderIsomorphisms]
    (h₀ : ∀ ⦃U⦄, ∀ R ∈ J U, R (homOfLE (bot_le : ⊥ ≤ U)))
    (h₁ : ∀ ⦃U⦄, ∀ R ∈ J U, ∀ M : A, (∀ ⦃V⦄ (f : V ⟶ U), R f → P V M) → P U M) :
    (subcategories P hP).IsStack J where
  toIsPrestack := isPrestack_subcategories h₀
  essSurj_of_sieve {U} R hR := ⟨fun D ↦ by
    let i₀ : R.arrows.category := ⟨Over.mk (homOfLE bot_le : ⊥ ⟶ U), h₀ R hR⟩
    let M : (P U).FullSubcategory := ⟨(show (P ⊥).FullSubcategory from D.obj i₀).obj,
      h₁ R hR _ fun V f hf ↦ (P V).prop_of_iso (descentDataIso D ⟨Over.mk f, hf⟩ i₀)
        (show (P V).FullSubcategory from D.obj ⟨Over.mk f, hf⟩).property⟩
    refine ⟨M, ⟨DescentData.isoMk (fun i ↦ (P i.obj.left).isoMk (descentDataIso D i₀ i))
      fun V q i₁ i₂ f₁ f₂ h₁ h₂ ↦ hom_ext _ ?_⟩⟩
    have e₁ : (descentDataIso D i₀ i₁).hom ≫ (D.hom q f₁ f₂ h₁ h₂).hom =
        (descentDataIso D i₀ i₂).hom := by
      let g : ⊥ ⟶ V := homOfLE bot_le
      refine (congrArg₂ (· ≫ ·) rfl (subcategories_descentData_hom D g q (homOfLE bot_le) f₁ f₂
        (homOfLE bot_le) (homOfLE bot_le)).symm).trans ?_
      have e := D.hom_comp (homOfLE bot_le : ⊥ ⟶ U) (i₁ := i₀) (i₂ := i₁) (i₃ := i₂)
        (homOfLE bot_le) (homOfLE bot_le) (homOfLE bot_le) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      exact congrArg (fun a ↦ a.hom) e
    have e₂ : ((((subcategories P hP).toDescentData (fun f : R.arrows.category ↦ f.obj.hom)).obj
        M).hom q f₁ f₂ h₁ h₂).hom = 𝟙 M.obj :=
      (congrArg₂ (· ≫ ·) (subcategories_mapComp'_inv_app f₁ _ q _ M)
        (subcategories_mapComp'_hom_app f₂ _ q _ M)).trans (Category.id_comp _)
    exact e₁.trans ((congrArg₂ (· ≫ ·) e₂ rfl).trans (Category.id_comp _)).symm⟩

end ComplementaryLemmas
