import Canon.Lemmas.PrTensor.IndObjects
import Canon.PrTensor.IndCompletion
import Canon.Published2.LinearPresheaf.RestrictedYoneda
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Ind-completions and free completions with all colimits

If an ind-completion of a category has all colimits, then so has Mathlib's category of ind-objects.
The functor `I : C ⥤ B` of a free completion, for which `Y ↦ Hom(I -, Y)` is an equivalence of `B`
with the linear presheaves on `C`, is faithful, and an endomorphism of the identity functor of `B`
is determined by its values on the objects `I X`.

The vector spaces isomorphic to the ground field form a linear symmetric monoidal category with
duals, which up to equivalence has one object, with the scalars as its endomorphisms. Its category
of ind-objects has not all colimits, and its free completion is the category of all vector spaces.

## Main definitions

* `ComplementaryLemmas.Lines k`: the category of the vector spaces isomorphic to `k`.

## Main results

* `ComplementaryLemmas.hasColimits_ind_of_isIndCompletion`: colimits in an ind-completion give colimits of
  ind-objects.
* `ComplementaryLemmas.Lines.not_hasColimits_ind`: the ind-objects of the category of lines have not all
  colimits.
* `ComplementaryLemmas.Lines.isEquivalence_restrictedYoneda`: the vector spaces are the linear presheaves
  on the lines.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace ComplementaryLemmas

/-- If the target of an ind-completion has all colimits, so has the category of ind-objects. -/
theorem hasColimits_ind_of_isIndCompletion {C : Type (w + 1)} [Category.{w} C] {B : Type (w + 1)}
    [Category.{w} B] [HasColimitsOfSize.{w, w} B] {I : C ⥤ B} (hI : PrTensor.IsIndCompletion I) :
    HasColimitsOfSize.{w, w} (Ind C) := by
  have := hI.full
  have := hI.faithful
  have := hI.hasFilteredColimits
  obtain ⟨E, -⟩ := PrTensorLemmas.exists_equivalence_ind hI.isFinitelyPresentable_obj
    hI.exists_isColimit
  exact Adjunction.has_colimits_of_equivalence E.inverse

section FreeCompletion

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C]
    [Preadditive C] [Linear k C] {B : Type (w + 1)} [Category.{w} B] [Preadditive B] [Linear k B]
    {I : C ⥤ B} [I.Additive] [I.Linear k]
    (hI : (Published2.LinearPresheaf.restrictedYoneda k I).IsEquivalence)

include hI

/-- The functor of a free completion is faithful. -/
theorem faithful_of_isEquivalence_restrictedYoneda : I.Faithful where
  map_injective {X X' f g} h := by
    let e := (Published2.LinearPresheaf.restrictedYoneda k I).objObjPreimageIso
      ((Linear.yonedaModule k C).obj X')
    have key : ∀ f : X ⟶ X', (e.inv.hom.app (op X)).hom f =
        I.map f ≫ (e.inv.hom.app (op X')).hom (𝟙 X') := fun f => by
      have := congrArg (fun t => t.hom (𝟙 X')) (e.inv.hom.naturality f.op)
      change (e.inv.hom.app (op X)).hom (f ≫ 𝟙 X') = _ at this
      rw [Category.comp_id] at this
      exact this
    have inv : ∀ f : X ⟶ X', (e.hom.hom.app (op X)).hom ((e.inv.hom.app (op X)).hom f) = f :=
      fun f => congrArg (fun t => (t.hom.app (op X)).hom f) e.inv_hom_id
    rw [← inv f, ← inv g, key, key, h]

/-- Two endomorphisms of the identity functor of a free completion agree if they agree on the values
of the completion functor. -/
theorem hom_ext_of_isEquivalence_restrictedYoneda {α β : 𝟭 B ⟶ 𝟭 B}
    (h : ∀ X, α.app (I.obj X) = β.app (I.obj X)) : α = β := by
  refine NatTrans.ext (funext fun Y => ?_)
  refine (Published2.LinearPresheaf.restrictedYoneda k I).map_injective
    (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ModuleCat.hom_ext
      (LinearMap.ext fun (a : I.obj X.unop ⟶ Y) => ?_))))
  change a ≫ α.app Y = a ≫ β.app Y
  exact (α.naturality a).trans ((congrArg (· ≫ a) (h X.unop)).trans (β.naturality a).symm)

end FreeCompletion

section Lines

variable (k : Type w) [Field k]

/-- A line is a vector space isomorphic to the ground field. -/
def isLine : ObjectProperty (ModuleCat.{w} k) := fun V => Nonempty (V ≅ 𝟙_ (ModuleCat.{w} k))

instance : (isLine k).IsMonoidal where
  prop_unit := ⟨Iso.refl _⟩
  prop_tensor _ _ := fun ⟨e⟩ ⟨e'⟩ => ⟨(e ⊗ᵢ e') ≪≫ λ_ _⟩

instance : ObjectProperty.EssentiallySmall.{w} (isLine k) where
  exists_small_le' := ⟨ObjectProperty.singleton (𝟙_ (ModuleCat.{w} k)), inferInstance,
    fun _ ⟨e⟩ => ⟨_, by simp, ⟨e⟩⟩⟩

/-- The category of lines: up to isomorphism it has one object, with the scalars as morphisms. -/
abbrev Lines := (isLine k).FullSubcategory

variable {k}

/-- Every line is isomorphic to the unit of the category of lines. -/
noncomputable def Lines.isoUnit (L : Lines k) : L ≅ 𝟙_ (Lines k) :=
  (isLine k).isoMk L.property.some

noncomputable instance : RightRigidCategory (Lines k) where
  rightDual L :=
    { rightDual := 𝟙_ (Lines k)
      exact := exactPairingCongrLeft L.isoUnit }

/-- Every endomorphism of the unit of the category of lines is a scalar. -/
theorem Lines.exists_eq_smul (c : 𝟙_ (Lines k) ⟶ 𝟙_ (Lines k)) : ∃ r : k, c = r • 𝟙 _ := by
  refine ⟨c.hom.hom (1 : k), ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext_ring ?_))⟩
  change c.hom.hom (1 : k) = c.hom.hom (1 : k) * (1 : k)
  rw [mul_one]

/-- Endomorphisms of the unit of the category of lines commute. -/
theorem Lines.comp_comm (f g : 𝟙_ (Lines k) ⟶ 𝟙_ (Lines k)) : f ≫ g = g ≫ f := by
  obtain ⟨r, rfl⟩ := Lines.exists_eq_smul f
  obtain ⟨t, rfl⟩ := Lines.exists_eq_smul g
  simp [smul_smul, mul_comm]

/-- The identity of the unit of the category of lines is not zero. -/
theorem Lines.id_ne_zero : 𝟙 (𝟙_ (Lines k)) ≠ 0 := fun h => by
  have h' := congrArg (fun f : 𝟙_ (Lines k) ⟶ 𝟙_ (Lines k) => f.hom.hom (1 : k)) h
  exact one_ne_zero (α := k) h'

/-- The category of ind-objects of the category of lines has no coproduct of the unit with
itself, so it has not all colimits. -/
theorem Lines.not_hasColimits_ind : ¬ HasColimitsOfSize.{w, w} (Ind (Lines k)) := by
  intro h
  let Y : Lines k ⥤ Ind (Lines k) := Ind.yoneda
  let u := Y.obj (𝟙_ (Lines k))
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := PrTensorLemmas.exists_isColimit_indYoneda (u ⨿ u)
  have hu : IsFinitelyPresentable.{w} u :=
    PrTensorLemmas.isFinitelyPresentable_indYoneda_obj (𝟙_ (Lines k))
  obtain ⟨j₁, p₁, h₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (coprod.inl ≫ e.inv)
  obtain ⟨j₂, p₂, h₂⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (coprod.inr ≫ e.inv)
  let j := IsFiltered.max j₁ j₂
  obtain ⟨s, hs⟩ := Y.map_surjective
    (p₁ ≫ (F ⋙ Ind.yoneda).map (IsFiltered.leftToMax j₁ j₂))
  obtain ⟨t, ht⟩ := Y.map_surjective
    (p₂ ≫ (F ⋙ Ind.yoneda).map (IsFiltered.rightToMax j₁ j₂))
  have hs' : Y.map s ≫ c.ι.app j ≫ e.hom = coprod.inl := by
    rw [hs, Category.assoc, c.w_assoc, reassoc_of% h₁, e.inv_hom_id, Category.comp_id]
  have ht' : Y.map t ≫ c.ι.app j ≫ e.hom = coprod.inr := by
    rw [ht, Category.assoc, c.w_assoc, reassoc_of% h₂, e.inv_hom_id, Category.comp_id]
  obtain ⟨a, ha⟩ := Y.map_surjective
    (c.ι.app j ≫ e.hom ≫ coprod.desc (𝟙 u) (Y.map (0 : 𝟙_ (Lines k) ⟶ 𝟙_ (Lines k))))
  obtain ⟨b, hb⟩ := Y.map_surjective (c.ι.app j ≫ e.hom ≫ coprod.desc (Y.map 0) (𝟙 u))
  have hsa : s ≫ a = 𝟙 _ := Y.map_injective (by
    rw [Y.map_comp, ha, reassoc_of% hs', coprod.inl_desc, Y.map_id])
  have hta : t ≫ a = 0 := Y.map_injective (by
    rw [Y.map_comp, ha, reassoc_of% ht', coprod.inr_desc])
  have htb : t ≫ b = 𝟙 _ := Y.map_injective (by
    rw [Y.map_comp, hb, reassoc_of% ht', coprod.inr_desc, Y.map_id])
  let i := (F.obj j).isoUnit
  have has : (i.inv ≫ a) ≫ s ≫ i.hom = 𝟙 _ := by
    rw [Lines.comp_comm]
    simp [hsa]
  have ht0 : t ≫ i.hom = 0 := by
    rw [← Category.comp_id (t ≫ i.hom), ← has]
    simp [reassoc_of% hta]
  refine Lines.id_ne_zero (k := k) ?_
  rw [← htb, ← Category.comp_id t, ← i.hom_inv_id, reassoc_of% ht0]
  simp

/-- A linear presheaf on the lines sends a scalar to the multiplication by this scalar. -/
theorem Lines.map_smul_id (P : Linear.LeftModule k (Lines k)) (r : k) :
    P.obj.map (r • 𝟙 (𝟙_ (Lines k))).op = r • 𝟙 _ := by
  have h₀ := P.property (1 : k) (0 : 𝟙_ (Lines k) ⟶ 𝟙_ (Lines k)) 0
  have h := P.property r (𝟙 (𝟙_ (Lines k))) 0
  rw [one_smul, one_smul, add_zero] at h₀
  rw [add_zero, left_eq_add.1 h₀, add_zero, op_id, P.obj.map_id] at h
  exact h

/-- A linear map between the values of two linear presheaves on the lines at the unit extends to the
presheaves. -/
theorem Lines.exists_hom {P Q : Linear.LeftModule k (Lines k)}
    (f : P.obj.obj (op (𝟙_ (Lines k))) ⟶ Q.obj.obj (op (𝟙_ (Lines k)))) :
    ∃ t : P ⟶ Q, t.hom.app (op (𝟙_ (Lines k))) = f := by
  have key : ∀ c : 𝟙_ (Lines k) ⟶ 𝟙_ (Lines k),
      P.obj.map c.op ≫ f = f ≫ Q.obj.map c.op := fun c => by
    obtain ⟨r, rfl⟩ := Lines.exists_eq_smul c
    rw [Lines.map_smul_id, Lines.map_smul_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  refine ⟨ObjectProperty.homMk
    { app := fun L => P.obj.map L.unop.isoUnit.inv.op ≫ f ≫ Q.obj.map L.unop.isoUnit.hom.op
      naturality := fun L L' g => ?_ }, ?_⟩
  · have h₁ : g ≫ L'.unop.isoUnit.inv.op = L.unop.isoUnit.inv.op ≫
        (L'.unop.isoUnit.inv ≫ g.unop ≫ L.unop.isoUnit.hom).op :=
      Quiver.Hom.unop_inj (by simp)
    have h₂ : L.unop.isoUnit.hom.op ≫ g =
        (L'.unop.isoUnit.inv ≫ g.unop ≫ L.unop.isoUnit.hom).op ≫ L'.unop.isoUnit.hom.op :=
      Quiver.Hom.unop_inj (by simp)
    rw [← Category.assoc, ← P.obj.map_comp, h₁, P.obj.map_comp, Category.assoc,
      ← Category.assoc _ f, key, Category.assoc, Category.assoc, Category.assoc,
      ← Q.obj.map_comp, ← Q.obj.map_comp, h₂]
  · change P.obj.map (𝟙_ (Lines k)).isoUnit.inv.op ≫ f ≫
      Q.obj.map (𝟙_ (Lines k)).isoUnit.hom.op = f
    rw [← Category.assoc, key, Category.assoc, ← Q.obj.map_comp, ← op_comp, Iso.hom_inv_id,
      op_id, Q.obj.map_id, Category.comp_id]

/-- The value of a linear presheaf on the lines at the unit. -/
def Lines.ev : Linear.LeftModule k (Lines k) ⥤ ModuleCat.{w} k where
  obj P := P.obj.obj (op (𝟙_ (Lines k)))
  map f := f.hom.app (op (𝟙_ (Lines k)))

instance : (Lines.ev (k := k)).Full := ⟨Lines.exists_hom⟩

instance : (Lines.ev (k := k)).Faithful where
  map_injective {P Q s t} h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun L => ?_))
    rw [← cancel_mono (Q.obj.map L.unop.isoUnit.inv.op)]
    exact (s.hom.naturality _).symm.trans ((congrArg _ h).trans (t.hom.naturality _))

/-- The value at the unit of the presheaf `L ↦ Hom(L, V)` is `V`. -/
noncomputable def Lines.restrictedYonedaCompEv :
    Published2.LinearPresheaf.restrictedYoneda k (isLine k).ι ⋙ Lines.ev ≅ 𝟭 _ :=
  NatIso.ofComponents (fun V => (ModuleCat.homLinearEquiv.trans
      (LinearMap.ringLmapEquivSelf k k V)).toModuleIso)
    fun _ => rfl

variable (k) in
/-- The vector spaces are the linear presheaves on the lines: the inclusion of the lines is their
free completion. -/
theorem Lines.isEquivalence_restrictedYoneda :
    (Published2.LinearPresheaf.restrictedYoneda k (isLine k).ι).IsEquivalence := by
  have : (Lines.ev (k := k)).EssSurj :=
    ⟨fun V => ⟨(Published2.LinearPresheaf.restrictedYoneda k (isLine k).ι).obj V,
      ⟨Lines.restrictedYonedaCompEv.app V⟩⟩⟩
  have : (Lines.ev (k := k)).IsEquivalence := { }
  have := Functor.isEquivalence_of_iso (Lines.restrictedYonedaCompEv (k := k)).symm
  exact Functor.isEquivalence_of_comp_right _ Lines.ev

end Lines

end ComplementaryLemmas
