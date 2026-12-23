/-
Two central structures with the same functor and unit and different multiplications.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer

/-!
# The multiplication is not determined by the functor and the unit

For the representations of the group of order two over `ℚ` the summand of `Z V` complementary to
the image of the unit can be scaled by two. The scaled legs are again a coend, with the same
endofunctor and the same unit, but the multiplication that they define is another one: otherwise
half the sum of the trivial and the sign action would be an action of the first monad, and so the
projection to the invariant vectors of the regular representation would be invertible.

* `CategoryTheory.Centralizer.transport`: a centralizer with legs composed with automorphisms.
* `CategoryTheory.GroupAlgebraExample.exists_structures_same_unit`: the two structures.
-/

noncomputable section

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z : Centralizer C) (a : ∀ V, (Z.cowedge V).pt ≅ (Z.cowedge V).pt)

/-- The centralizer whose legs are those of `Z` followed by automorphisms of the coends. -/
def transport : Centralizer C where
  cowedge V := Cowedge.mk (F := conjBifunctor V) (Z.cowedge V).pt
    (fun X => Z.ι V X ≫ (a V).hom) fun X Y f => by
      have h := (Cowedge.condition (Z.cowedge V) f) =≫ (a V).hom
      exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))
  isColimit V := IsColimit.ofIsoColimit (Z.isColimit V) (Cowedge.ext (a V) fun _ => rfl)

/-- A natural family of automorphisms leaves the action on morphisms unchanged. -/
theorem map_transport (ha : ∀ {V W : C} (f : V ⟶ W), Z.map f ≫ (a W).hom = (a V).hom ≫ Z.map f)
    {V W : C} (f : V ⟶ W) : (Z.transport a).map f = Z.map f :=
  (Z.transport a).hom_ext fun X => by
    rw [ι_map]
    change _ ≫ Z.ι W X ≫ (a W).hom = (Z.ι V X ≫ (a V).hom) ≫ Z.map f
    rw [Category.assoc, ← ha, ← Category.assoc, ← Category.assoc, ι_map]

/-- The action of a half-braiding on transported legs is the action preceded by the inverse. -/
theorem centerAction_transport (M : Center C) :
    (Z.transport a).centerAction M = (a M.1).inv ≫ Z.centerAction M :=
  (Z.transport a).hom_ext fun X => by
    rw [ι_centerAction]
    change _ = (Z.ι M.1 X ≫ (a M.1).hom) ≫ (a M.1).inv ≫ Z.centerAction M
    rw [Category.assoc, Iso.hom_inv_id_assoc, ι_centerAction]

end CategoryTheory.Centralizer

namespace CategoryTheory.GroupAlgebraExample

open MonoidalCategory Limits CentralMonad Hopf

open scoped TensorProduct

attribute [local instance] rigid

/-- A representation with the flip as half-braiding. -/
def flipCenter (M : R) : Center R :=
  ⟨M,
    { β := fun X => flip M X
      monoidal := fun _ _ =>
        Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      naturality := fun _ =>
        Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }⟩

variable (Z : Centralizer R)

/-- The retraction of `Z V` onto `V` by the flip. -/
def retraction (V : R) : (Z.cowedge V).pt ⟶ V :=
  Z.centerAction (flipCenter V)

/-- The retraction is left inverse to the unit. -/
theorem unit_retraction (V : R) : (Z.conjCoend V).ι ≫ retraction Z V = 𝟙 V := by
  rw [retraction, Z.centerAction_eq]
  exact ι_actionOfBraiding Z.conjCoend (flipCenter V).2

/-- The retraction is natural. -/
theorem map_retraction {V W : R} (f : V ⟶ W) :
    Z.map f ≫ retraction Z W = retraction Z V ≫ f := by
  rw [retraction, retraction, Z.centerAction_eq, Z.centerAction_eq, Centralizer.map_eq]
  exact (map_comp_actionOfBraiding_iff _ (flipCenter V).2 (flipCenter W).2 f).2 fun X =>
    Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- The projection of `Z V` onto the image of the unit. -/
def projection (V : R) : (Z.cowedge V).pt ⟶ (Z.cowedge V).pt :=
  retraction Z V ≫ (Z.conjCoend V).ι

/-- The projection is idempotent. -/
theorem projection_projection (V : R) :
    (projection Z V).unmop ≫ (projection Z V).unmop = (projection Z V).unmop := by
  rw [← unmop_comp]
  simp only [projection, Category.assoc, reassoc_of% (unit_retraction Z V)]

/-- The automorphism of `Z V` that fixes the image of the unit and scales its complement by two. -/
def scale (V : R) : (Z.cowedge V).pt ≅ (Z.cowedge V).pt :=
  Iso.mop
    { hom := (2 : ℚ) • 𝟙 _ - (projection Z V).unmop
      inv := (2⁻¹ : ℚ) • (𝟙 _ + (projection Z V).unmop)
      hom_inv_id := by
        simp only [Preadditive.sub_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id, projection_projection]
        module
      inv_hom_id := by
        simp only [Preadditive.comp_sub, Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id, projection_projection]
        module }

/-- The scaling as a map of representations. -/
theorem scale_hom_unmop (V : R) :
    (scale Z V).hom.unmop = (2 : ℚ) • 𝟙 _ - (projection Z V).unmop :=
  rfl

/-- The inverse scaling as a map of representations. -/
theorem scale_inv_unmop (V : R) :
    (scale Z V).inv.unmop = (2⁻¹ : ℚ) • (𝟙 _ + (projection Z V).unmop) :=
  rfl

/-- The scaling is natural. -/
theorem scale_natural {V W : R} (f : V ⟶ W) :
    Z.map f ≫ (scale Z W).hom = (scale Z V).hom ≫ Z.map f := by
  have h : Z.map f ≫ projection Z W = projection Z V ≫ Z.map f := by
    rw [projection, projection, reassoc_of% (map_retraction Z f), Category.assoc,
      Centralizer.map_eq, ← ι_naturality]
  have h' := congrArg Quiver.Hom.unmop h
  simp only [unmop_comp] at h'
  refine Quiver.Hom.unmop_inj ?_
  simp only [unmop_comp, scale_hom_unmop, Preadditive.sub_comp,
    Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    h']

/-- The scaling fixes the unit. -/
theorem unit_scale (V : R) : (Z.conjCoend V).ι ≫ (scale Z V).hom = (Z.conjCoend V).ι := by
  have h : (Z.conjCoend V).ι ≫ projection Z V = (Z.conjCoend V).ι := by
    rw [projection, reassoc_of% (unit_retraction Z V)]
  have h' := congrArg Quiver.Hom.unmop h
  simp only [unmop_comp] at h'
  refine Quiver.Hom.unmop_inj ?_
  change (Z.conjCoend V).ι.unmop ≫ (scale Z V).hom.unmop = _
  rw [scale_hom_unmop, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, h']
  module

/-- The action of the generator on the unit object. -/
def signAction : (Z.cowedge (𝟙_ R)).pt ⟶ 𝟙_ R :=
  Z.centerAction signUnit

/-- The sign action is unital. -/
theorem unit_signAction : (Z.conjCoend (𝟙_ R)).ι ≫ signAction Z = 𝟙 (𝟙_ R) :=
  (congrArg ((Z.conjCoend (𝟙_ R)).ι ≫ ·) (Z.centerAction_eq signUnit)).trans
    (ι_actionOfBraiding Z.conjCoend signUnit.2)

/-- The sign action seen through the scaling is half the sum of the sign action and the trivial
action. -/
theorem scale_inv_signAction :
    ((scale Z (𝟙_ R)).inv ≫ signAction Z).unmop =
      (2⁻¹ : ℚ) • ((signAction Z).unmop + (retraction Z (𝟙_ R)).unmop) := by
  have h : projection Z (𝟙_ R) ≫ signAction Z = retraction Z (𝟙_ R) := by
    rw [projection, Category.assoc, unit_signAction]
    exact Category.comp_id _
  have h' : (projection Z (𝟙_ R)).unmop ≫ (signAction Z).unmop =
      (retraction Z (𝟙_ R)).unmop := congrArg Quiver.Hom.unmop h
  change (scale Z (𝟙_ R)).inv.unmop ≫ (signAction Z).unmop = _
  rw [scale_inv_unmop, Linear.smul_comp, Preadditive.add_comp, Category.id_comp, h']

/-- The sign action seen through the scaling is not associative for the multiplication of `Z`:
its half-braiding would be the projection of the regular representation to its invariants. -/
theorem not_assoc_scale_inv_signAction (s : Z.Structure) :
    ¬ s.μ.app (𝟙_ R) ≫ (scale Z (𝟙_ R)).inv ≫ signAction Z =
      Z.map ((scale Z (𝟙_ R)).inv ≫ signAction Z) ≫
        (scale Z (𝟙_ R)).inv ≫ signAction Z := by
  intro h₂
  obtain ⟨r, hr⟩ : ∃ r : (Z.cowedge (𝟙_ R)).pt ⟶ 𝟙_ R,
      r = (scale Z (𝟙_ R)).inv ≫ signAction Z := ⟨_, rfl⟩
  have h₁ : (Z.conjCoend (𝟙_ R)).ι ≫ r = 𝟙 _ := by
    rw [hr, reassoc_of% ((Iso.eq_comp_inv _).2 (unit_scale Z (𝟙_ R))).symm]
    exact unit_signAction Z
  rw [← hr, s.μ_app, Centralizer.map_eq] at h₂
  let b : HalfBraiding (𝟙_ R) := halfBraidingOfAction Z.conjCoend r h₁ h₂.symm
  let x : regular.unmop.V :=
    FDRep.regCoordEquiv ℚ H 1 - FDRep.regCoordEquiv ℚ H gen
  let bSign : regular.unmop ⊗ 𝟙_ (FDRep ℚ H) ⟶ 𝟙_ (FDRep ℚ H) ⊗ regular.unmop :=
    (signUnit.2.β regular).hom.unmop
  let bFlip : regular.unmop ⊗ 𝟙_ (FDRep ℚ H) ⟶ 𝟙_ (FDRep ℚ H) ⊗ regular.unmop :=
    ((flipCenter (𝟙_ R)).2.β regular).hom.unmop
  have e₁ : ((Z.conjCoend (𝟙_ R)).u regular).unmop ≫
      (signAction Z).unmop ▷ regular.unmop = bSign := by
    have e := u_actionOfBraiding Z.conjCoend signUnit.2 regular
    rw [← Z.centerAction_eq signUnit] at e
    exact congrArg Quiver.Hom.unmop e
  have e₂ : ((Z.conjCoend (𝟙_ R)).u regular).unmop ≫
      (retraction Z (𝟙_ R)).unmop ▷ regular.unmop = bFlip := by
    have e := u_actionOfBraiding Z.conjCoend (flipCenter (𝟙_ R)).2 regular
    rw [← Z.centerAction_eq (flipCenter (𝟙_ R))] at e
    exact congrArg Quiver.Hom.unmop e
  have e₃ : r.unmop = (2⁻¹ : ℚ) • ((signAction Z).unmop + (retraction Z (𝟙_ R)).unmop) := by
    rw [hr, scale_inv_signAction]
  have hb : (b.β regular).hom.unmop = (2⁻¹ : ℚ) • (bSign + bFlip) := by
    change ((Z.conjCoend (𝟙_ R)).u regular).unmop ≫ r.unmop ▷ regular.unmop = _
    rw [e₃, MonoidalLinear.smul_whiskerRight, MonoidalPreadditive.add_whiskerRight,
      Linear.comp_smul, Preadditive.comp_add, ← e₁, ← e₂]
  have hgen : (FDRep.regCoord ℚ H).ρ gen x = -x := by
    rw [show x = FDRep.regCoordEquiv ℚ H 1 - FDRep.regCoordEquiv ℚ H gen from rfl, map_sub,
      FDRep.regCoord_apply, FDRep.regCoord_apply, mul_one, gen_mul_gen, neg_sub]
  have hx : (b.β regular).hom.unmop (x ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
    rw [hb]
    change (2⁻¹ : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (FDRep.regCoord ℚ H).ρ gen ((1 : ℚ) • x) +
      (1 : ℚ) ⊗ₜ[ℚ] x) = 0
    rw [one_smul, hgen, TensorProduct.tmul_neg, neg_add_cancel, smul_zero]
  have hid : (b.β regular).inv.unmop ((b.β regular).hom.unmop (x ⊗ₜ[ℚ] (1 : ℚ))) =
      x ⊗ₜ[ℚ] (1 : ℚ) :=
    LinearMap.congr_fun (congrArg Subtype.val (congrArg Quiver.Hom.unmop (b.β regular).hom_inv_id))
      (x ⊗ₜ[ℚ] (1 : ℚ))
  rw [hx, map_zero] at hid
  have h1 := congrArg (TensorProduct.rid ℚ _) hid
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h1
  have h2 := congrArg (fun y : H => y.coeff 1)
    ((FDRep.regCoordEquiv ℚ H).injective (sub_eq_zero.mp h1.symm))
  simp [gen, MonoidAlgebra.one_def] at h2

/-- Two structures with the same functor and the same unit and with different
multiplications. -/
theorem exists_structures_same_unit :
    ∃ (Z Z' : Centralizer R) (s : Z.Structure) (s' : Z'.Structure),
      Z.functor = Z'.functor ∧ HEq s.η s'.η ∧ ¬ HEq s.μ s'.μ := by
  let Z' := sample.transport (scale sample)
  have hmap : ∀ {V W : R} (f : V ⟶ W), Z'.map f = sample.map f := fun f =>
    sample.map_transport (scale sample) (scale_natural sample) f
  have hF : sample.functor = Z'.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun V W f => by
      change sample.map f = 𝟙 _ ≫ Z'.map f ≫ 𝟙 _
      exact (hmap f).symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  have cast_app : ∀ {G F F' : R ⥤ R} (e : F = F') (α : G ⟶ F) (β : G ⟶ F'),
      (∀ V, HEq (α.app V) (β.app V)) → HEq α β := by
    intro G F F' e α β h
    subst e
    exact heq_of_eq (NatTrans.ext (funext fun V => eq_of_heq (h V)))
  have app_cast : ∀ {F F' : R ⥤ R} (_ : F = F') (α : F ⋙ F ⟶ F) (β : F' ⋙ F' ⟶ F'),
      HEq α β → ∀ V, HEq (α.app V) (β.app V) := by
    intro F F' e α β h V
    subst e
    rw [eq_of_heq h]
  refine ⟨sample, Z', sample.centralStructure, Z'.centralStructure, hF,
    cast_app hF _ _ fun V => heq_of_eq ?_, fun h => ?_⟩
  · rw [sample.centralStructure.η_eq, Z'.centralStructure.η_eq]
    have hι : Z'.ι V (𝟙_ R) = sample.ι V (𝟙_ R) ≫ (scale sample V).hom := rfl
    rw [hι]
    have h := unit_scale sample V
    rw [← sample.inclusion_eq V] at h
    simp only [Category.assoc] at h
    exact h.symm
  · have hμ : sample.centralStructure.μ.app (𝟙_ R) = Z'.centralStructure.μ.app (𝟙_ R) :=
      eq_of_heq (app_cast hF _ _ h (𝟙_ R))
    refine not_assoc_scale_inv_signAction sample sample.centralStructure ?_
    let r' : (Z'.cowedge (𝟙_ R)).pt ⟶ 𝟙_ R := Z'.centerAction signUnit
    have hm : Z'.centralStructure.μ.app (𝟙_ R) ≫ r' = Z'.map r' ≫ r' := by
      obtain ⟨b, e⟩ : ∃ b : HalfBraiding (𝟙_ R), r' = actionOfBraiding Z'.conjCoend b :=
        ⟨signUnit.2, Z'.centerAction_eq signUnit⟩
      rw [e, Z'.centralStructure.μ_app, Centralizer.map_eq]
      exact actionOfBraiding_assoc Z'.conjCoend b
    rw [← hμ, hmap, show r' = (scale sample (𝟙_ R)).inv ≫ signAction sample from
      sample.centerAction_transport (scale sample) signUnit] at hm
    exact hm

end CategoryTheory.GroupAlgebraExample

end
