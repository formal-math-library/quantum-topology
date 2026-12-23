import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChaoticEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscScaled
import Canon.Models.ThinMonoidBicat

/-!
# Tests of identity and composite module 2-functors

Between actions of a monoid on sets a composite of module 2-functors composes equivariant maps. In
the chaotic bicategory of the skew sum the components of `χ` show their factors, and on the
regular module of `DiscDeloop G A` the cocycles `ω` and `γ` add in a composite, and the constraints
of the second functor enter with the squares of its `χ`. In general composition is associative and
unital up to equivalences with identity components.
-/

namespace HigherFusion.ModuleCompositeSanity

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

section Laws

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- Composition is associative up to an equivalence with identity components. -/
theorem comp_assoc_equivalence (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    (G : ModuleTwoFunctor D R) :
    ∃ (θ : (E.comp F).comp G ⟶ E.comp (F.comp G)) (θ' : E.comp (F.comp G) ⟶ (E.comp F).comp G),
      Nonempty (𝟙 ((E.comp F).comp G) ≅ θ ≫ θ') ∧ Nonempty (𝟙 (E.comp (F.comp G)) ≅ θ' ≫ θ) ∧
      ∀ m, θ.trans.app m = 𝟙 (G.obj (F.obj (E.obj m))) :=
  ⟨assocTransformation E F G, assocTransformationInv E F G,
    ⟨ModuleTwoFunctor.isoMk (assocTransUnit E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor)
      fun c m => by
      rw [comp_comparison_hom, id_comparison]
      exact ChangeComparison.core_cancel (assocχIso E F G c m) (R.actIdIso c _) _
        (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
        (R.toActionData.mergeRight_id_left c _)
        (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id⟩,
    ⟨ModuleTwoFunctor.isoMk (assocTransCounit E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor)
      fun c m => by
      rw [comp_comparison_hom, id_comparison]
      exact ChangeComparison.core_cancel (assocχIso E F G c m).symm (R.actIdIso c _) _
        (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
        (R.toActionData.mergeRight_id_left c _)
        (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id⟩,
    fun _ => rfl⟩

/-- The identity is a left unit up to an equivalence with identity components. -/
theorem id_comp_equivalence (F : ModuleTwoFunctor A B) :
    ∃ (θ : (ModuleTwoFunctor.id A).comp F ⟶ F) (θ' : F ⟶ (ModuleTwoFunctor.id A).comp F),
      Nonempty (𝟙 _ ≅ θ ≫ θ') ∧ Nonempty (𝟙 F ≅ θ' ≫ θ) ∧
      ∀ m, θ.trans.app m = 𝟙 (F.obj m) :=
  ⟨leftUnitTransformation F, leftUnitTransformationInv F, ⟨leftUnitUnitIso F⟩,
    ⟨leftUnitCounitIso F⟩, fun _ => rfl⟩

/-- The identity is a right unit up to an equivalence with identity components. -/
theorem comp_id_equivalence (F : ModuleTwoFunctor A B) :
    ∃ (θ : F.comp (ModuleTwoFunctor.id B) ⟶ F) (θ' : F ⟶ F.comp (ModuleTwoFunctor.id B)),
      Nonempty (𝟙 _ ≅ θ ≫ θ') ∧ Nonempty (𝟙 F ≅ θ' ≫ θ) ∧
      ∀ m, θ.trans.app m = 𝟙 (F.obj m) :=
  ⟨rightUnitTransformation F, rightUnitTransformationInv F, ⟨rightUnitUnitIso F⟩,
    ⟨rightUnitCounitIso F⟩, fun _ => rfl⟩

/-- Composed with the identity on either side a module 2-functor keeps its cell `γ`, read through
the unit isomorphisms of `χ`. -/
theorem comp_id_γ (F : ModuleTwoFunctor A B) (m : M) :
    (((ModuleTwoFunctor.id A).comp F).γ m).hom ≫
        (leftUnitχIso F MC.tensorUnit.unit m).hom ▷ F.map (A.unitApp m) = (F.γ m).hom ∧
      ((F.comp (ModuleTwoFunctor.id B)).γ m).hom ≫
        (rightUnitχIso F MC.tensorUnit.unit m).hom ▷ F.map (A.unitApp m) = (F.γ m).hom :=
  ⟨compγ_id_left F m, compγ_id_right F m⟩

/-- Composed with the identity on the right a module 2-functor keeps its cells `ω`, read through
the unit isomorphisms of `χ`. -/
theorem comp_id_ω_general (F : ModuleTwoFunctor A B) (a b : C) (m : M) :
    ((F.comp (ModuleTwoFunctor.id B)).ω a b m).hom ≫
        B.assocApp a b (F.obj m) ◁
          (B.act.map₂ (𝟙 (𝟙 a) ×ₘ (rightUnitχIso F b m).hom) ▷
              compχApp F (ModuleTwoFunctor.id B) a (A.actObj b m) ≫
            B.actHom (𝟙 a) (F.χApp b m) ◁ (rightUnitχIso F a (A.actObj b m)).hom) =
      (rightUnitχIso F (MC.tensorObj a b) m).hom ▷ F.map (A.assocApp a b m) ≫
        (F.ω a b m).hom :=
  compω_id_right F a b m

/-- Composed with the identity on the left a module 2-functor keeps its cells `ω`, read through the
unit isomorphisms of `χ`. -/
theorem id_comp_ω_general (F : ModuleTwoFunctor A B) (a b : C) (m : M) :
    (((ModuleTwoFunctor.id A).comp F).ω a b m).hom ≫
        B.assocApp a b (F.obj m) ◁
          (B.act.map₂ (𝟙 (𝟙 a) ×ₘ (leftUnitχIso F b m).hom) ▷
              compχApp (ModuleTwoFunctor.id A) F a (A.actObj b m) ≫
            B.actHom (𝟙 a) (F.χApp b m) ◁ (leftUnitχIso F a (A.actObj b m)).hom) =
      (leftUnitχIso F (MC.tensorObj a b) m).hom ▷ F.map (A.assocApp a b m) ≫
        (F.ω a b m).hom :=
  compω_id_left F a b m

end Laws

section Discrete

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
  {q q' q'' : G → G → G → A} {r r' r'' : G → A}
  {hq : ∀ a b c m, q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m}
  {hr : ∀ a m, q a 0 m = r m}
  {hq' : ∀ a b c m, q' b c m + q' a (b + c) m = q' a b (c + m) + q' (a + b) c m}
  {hr' : ∀ a m, q' a 0 m = r' m}

set_option backward.isDefEq.respectTransparency false in
/-- The cells of the identity are zero. -/
theorem id_cells (a b m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.id (ModuleTwoCategory.regular (base f hf h₂ h₃))).ω a b m).hom = 0 ∧
      val A ((ModuleTwoFunctor.id (ModuleTwoCategory.regular (base f hf h₂ h₃))).γ m).hom = 0 := by
  constructor <;> simp [ModuleTwoFunctor.id, idω, idγ]

set_option backward.isDefEq.respectTransparency false in
/-- The cocycles of two module 2-functors add in their composite. -/
theorem comp_ω (a b m : DiscDeloop G A) :
    val A (((DiscEndo.endo f hf h₂ h₃ q r hq hr).comp
      (DiscEndo.endo f hf h₂ h₃ q' r' hq' hr')).ω a b m).hom =
        q a.pt b.pt m.pt + q' a.pt b.pt m.pt := by
  simp [ModuleTwoFunctor.comp, ModuleTwoFunctor.compω, DiscEndo.endo_obj]

set_option backward.isDefEq.respectTransparency false in
/-- The unit cells of two module 2-functors add in their composite. -/
theorem comp_γ (m : DiscDeloop G A) :
    val A (((DiscEndo.endo f hf h₂ h₃ q r hq hr).comp
      (DiscEndo.endo f hf h₂ h₃ q' r' hq' hr')).γ m).hom = r m.pt + r' m.pt := by
  simp [ModuleTwoFunctor.comp, ModuleTwoFunctor.compγ, DiscEndo.endo_obj, add_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Composed with the identity on either side a module 2-functor keeps its cocycle. -/
theorem comp_id_ω (a b m : DiscDeloop G A) :
    val A ((((DiscEndo.endo f hf h₂ h₃ q r hq hr)).comp (ModuleTwoFunctor.id _)).ω a b m).hom =
        q a.pt b.pt m.pt ∧
      val A (((ModuleTwoFunctor.id _).comp (DiscEndo.endo f hf h₂ h₃ q r hq hr)).ω a b m).hom =
        q a.pt b.pt m.pt := by
  constructor <;> simp [ModuleTwoFunctor.comp, ModuleTwoFunctor.compω, ModuleTwoFunctor.id, idω,
    idModuleData, idχ, ModuleTwoFunctorData.χNat, Pseudofunctor.mapComp₃,
    DiscEndo.endo_obj]
  exact DiscEndo.val_endo_χNat _ _

set_option backward.isDefEq.respectTransparency false in
/-- With constraints `d` and then `e` the cell `ω` gains `e (a + b + m) - e (b + m)`, by the squares
of the second `χ`. -/
theorem comp_scaled_ω (d e : G → A) (a b m : DiscDeloop G A) :
    val A (((DiscScaled.endo f hf h₂ h₃ d).comp (DiscScaled.endo f hf h₂ h₃ e)).ω a b m).hom =
      d (a.pt + b.pt + m.pt) + (e (a.pt + b.pt + m.pt) - e (b.pt + m.pt)) := by
  simp [ModuleTwoFunctor.comp, ModuleTwoFunctor.compω]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj, base_tensorObj, add_assoc]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- With constraints `d` and then `e` the cell `γ` is `-d - 2 e`: that of the second functor, the
image of that of the first and a composition constraint of the second. -/
theorem comp_scaled_γ (d e : G → A) (m : DiscDeloop G A) :
    val A (((DiscScaled.endo f hf h₂ h₃ d).comp (DiscScaled.endo f hf h₂ h₃ e)).γ m).hom =
      -d m.pt - 2 • e m.pt := by
  simp [ModuleTwoFunctor.comp, ModuleTwoFunctor.compγ]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj, base_unit, zero_add]
  abel

end Discrete

/-- On `ℤ/2` the square of the cocycle `ab` is zero, and the cocycle is not. -/
theorem comp_zmod_two (a b m : DiscDeloop (ZMod 2) (ZMod 2)) :
    let E := DiscEndo.endo (fun _ _ _ _ : ZMod 2 => (0 : ZMod 2)) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun a b _ => a * b) (fun _ => 0) (by decide)
      (by decide)
    val (ZMod 2) ((E.comp E).ω a b m).hom = 0 ∧ val (ZMod 2) (E.ω ⟨1⟩ ⟨1⟩ m).hom = 1 := by
  intro E
  exact ⟨(comp_ω a b m).trans ((by decide : ∀ x y : ZMod 2, x * y + x * y = 0) _ _), rfl⟩

section Chaotic

open ChaoticEndo

/-- The identity keeps 1-cells and has identity 1-cells as `χ`. -/
theorem id_χ (c m : Skew) : num ((ModuleTwoFunctor.id module).χApp c m) = 0 := rfl

/-- The identity keeps 1-cells. -/
theorem id_map {X Y : Skew} (g : X ⟶ Y) :
    num ((ModuleTwoFunctor.id module).map g) = num g := rfl

/-- A composite applies the first pseudofunctor first. -/
theorem comp_map (φ φ' : ℕ → ℕ) (x x' : ℕ) {X Y : Skew} (g : X ⟶ Y) :
    num (((endo φ x).comp (endo φ' x')).map g) = φ' (φ (num g)) := rfl

/-- The `χ` of a composite is that of the second followed by the image of that of the first. -/
theorem comp_χ (φ φ' : ℕ → ℕ) (x x' : ℕ) (c m : Skew) :
    num (((endo φ x).comp (endo φ' x')).χApp c m) = 2 * x' + φ' x + 1 := rfl

end Chaotic

section MonoidActions

open ThinMonoidBicat

variable {G : Type} [AddMonoid G] {X Y Z : Type} {A : ModuleTwoCategory (tM G) (ThinPt X)}
  {B : ModuleTwoCategory (tM G) (ThinPt Y)} {D : ModuleTwoCategory (tM G) (ThinPt Z)}

/-- The composite of two equivariant maps is their composite. -/
theorem comp_equivariant (F : ModuleTwoFunctor A B) (F' : ModuleTwoFunctor B D) (x : ThinPt X) :
    (F.comp F').obj x = F'.obj (F.obj x) := rfl

/-- The identity is the identity map. -/
theorem id_equivariant (x : ThinPt X) : (ModuleTwoFunctor.id A).obj x = x := rfl

end MonoidActions

end HigherFusion.ModuleCompositeSanity
