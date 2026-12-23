import Canon.CategoryTheory.Monoidal.Center.Modularization
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RepresentationTheory.FDRep

noncomputable section

universe w v u

namespace CategoryTheory.Modularization.Sanity

open MonoidalCategory Limits

section Subcategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  [LeftRigidCategory C]

/-- `⊥` (the subset `Γ' = ∅` of Müger's bijection) is a semisimple tensor subcategory: no unit
clause. -/
theorem isSemisimpleTensorSubcategory_bot :
    (⊥ : ObjectProperty C).IsSemisimpleTensorSubcategory where
  isStableUnderRetracts := inferInstance
  prop_biprod h _ := False.elim h
  prop_tensor h _ := False.elim h
  prop_leftDual h := False.elim h

/-- A semisimple tensor subcategory is replete ("stable under subobjects, hence replete"). -/
theorem isClosedUnderIsomorphisms_of_isSemisimpleTensorSubcategory {P : ObjectProperty C}
    (h : P.IsSemisimpleTensorSubcategory) : P.IsClosedUnderIsomorphisms := by
  have := h.isStableUnderRetracts
  infer_instance

/-- A semisimple tensor subcategory contains the double dual `ᘁᘁX` of each of its objects. -/
theorem prop_leftDual_leftDual {P : ObjectProperty C} (h : P.IsSemisimpleTensorSubcategory)
    {X : C} (hX : P X) : P (ᘁ(ᘁX)) :=
  h.prop_leftDual (h.prop_leftDual hX)

/-- A semisimple tensor subcategory contains the triple products `X ⊗ (Y ⊗ Z)` of its objects. -/
theorem prop_tensor_tensor {P : ObjectProperty C} (h : P.IsSemisimpleTensorSubcategory)
    {X Y Z : C} (hX : P X) (hY : P Y) (hZ : P Z) : P (X ⊗ (Y ⊗ Z)) :=
  h.prop_tensor hX (h.prop_tensor hY hZ)

end Subcategory

/-- Test for the monodromy `c_M(X, Y) = c(Y, X) ∘ c(X, Y)` (upstream
`c_{Y,X} ∘ c_{X,Y}`): it is the identity for a symmetric braiding. -/
theorem monodromy_eq_id_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y : C) : ((β_ X Y).hom ≫ (β_ Y X).hom) = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

section Join

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K₁ K₂ : ObjectProperty C)

/-- `K₁ ⊂ K₁ ∨ K₂`. -/
theorem le_join_left : K₁ ≤ K₁.join K₂ := le_sInf fun _ hP => hP.1

/-- `K₂ ⊂ K₁ ∨ K₂`. -/
theorem le_join_right : K₂ ≤ K₁.join K₂ := le_sInf fun _ hP => hP.2.1

/-- `X ⊗ Y ∈ K₁ ∨ K₂` for `X ∈ K₁`, `Y ∈ K₂`: the join is stable under tensor products. -/
theorem join_tensor {X Y : C} (hX : K₁ X) (hY : K₂ Y) : K₁.join K₂ (X ⊗ Y) := by
  have : (fun W => W = X ⊗ Y : ObjectProperty C) ≤ K₁.join K₂ := le_sInf fun P hP => by
    rintro W rfl
    have := hP.2.2.2.1
    exact ObjectProperty.prop_tensor (hP.1 _ hX) (hP.2.1 _ hY)
  exact this _ rfl

/-- A retract of an object of `K₁` lies in `K₁ ∨ K₂`: the join is stable under retractions. -/
theorem join_of_retract {X Y : C} (r : Retract X Y) (hY : K₁ Y) : K₁.join K₂ X := by
  have : (fun W => W = X : ObjectProperty C) ≤ K₁.join K₂ := le_sInf fun P hP => by
    rintro W rfl
    have := hP.2.2.1
    exact ObjectProperty.prop_of_retract P r (hP.1 _ hY)
  exact this _ rfl

/-- Degenerate case: `⊥ ∨ ⊥ = ⊥` (no empty direct sum is adjoined). -/
theorem join_bot_bot : (⊥ : ObjectProperty C).join ⊥ = ⊥ :=
  le_antisymm (sInf_le ⟨le_rfl, le_rfl, inferInstance, ⟨fun _ _ h _ => False.elim h⟩,
    ⟨fun _ ⟨h⟩ => False.elim (h.prop_diag_obj ⟨WalkingPair.left⟩)⟩⟩) bot_le

end Join

section Closure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The modular closure is closed under subobjects: idempotents split in `C ⋊ Z₂(C)`. -/
theorem isIdempotentComplete_modularClosure (A : C) [MonObj A]
    (hA : RibbonCategory.IsModularizationAlgebra A) :
    IsIdempotentComplete (RibbonCategory.ModularClosure A hA) :=
  inferInstance

/-- Test (`Z₂(C)` trivial, so `A = 𝟙`): the embedding `C → C ⋊ Z₂(C) = C̄` is fully faithful,
`Hom_{C̄}(X, Y) = Hom_C(X, Y ⊗ 𝟙) ≅ Hom_C(X, Y)`. -/
theorem fullyFaithful_modularClosure_tensorUnit
    (hA : RibbonCategory.IsModularizationAlgebra (𝟙_ C)) :
    Nonempty (Kleisli.Adjunction.toKleisli (MonObj.tensorRightMonad (𝟙_ C)) ⋙
      Idempotents.toKaroubi (Kleisli (MonObj.tensorRightMonad (𝟙_ C))) :
        C ⥤ RibbonCategory.ModularClosure (𝟙_ C) hA).FullyFaithful := by
  refine ⟨Functor.FullyFaithful.comp ?_ (Idempotents.fullyFaithfulToKaroubi _)⟩
  exact
    { preimage := fun {X Y} f => f.of ≫ (ρ_ Y).hom
      map_preimage := fun f => by
        ext
        simp only [Kleisli.Adjunction.toKleisli_map_of, MonObj.tensorRightMonad_η_app,
          Functor.id_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, MonObj.one_def,
          whiskerLeft_id, Category.comp_id]
        exact (Category.assoc _ _ _).trans
          ((congrArg (f.of ≫ ·) (Iso.hom_inv_id (ρ_ _))).trans (Category.comp_id _))
      preimage_map := fun f => by
        simp only [Kleisli.Adjunction.toKleisli_map_of, MonObj.tensorRightMonad_η_app,
          Functor.id_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, MonObj.one_def,
          whiskerLeft_id, Category.comp_id]
        exact (Category.assoc _ _ _).trans
          ((congrArg (f ≫ ·) (Iso.inv_hom_id (ρ_ _))).trans (Category.comp_id _)) }

/-- Test (`Z₂(C)` trivial, so `A = 𝟙`): `C̄ = C ⋊ Z₂(C) ≃ C` when idempotents split in `C`,
as they do in a premodular category (`IsPremodular.isIdempotentComplete`). The embedding is
fully faithful and the identity on objects, and the Karoubi envelope then adds nothing. -/
theorem nonempty_equivalence_modularClosure_tensorUnit [IsIdempotentComplete C]
    (hA : RibbonCategory.IsModularizationAlgebra (𝟙_ C)) :
    Nonempty (C ≌ RibbonCategory.ModularClosure (𝟙_ C) hA) := by
  obtain ⟨h⟩ := fullyFaithful_modularClosure_tensorUnit hA
  let K := Kleisli.Adjunction.toKleisli (MonObj.tensorRightMonad (𝟙_ C))
  have hK : K.FullyFaithful := Functor.FullyFaithful.ofCompFaithful h
  have : K.Full := hK.full
  have : K.Faithful := hK.faithful
  have : K.EssSurj := ⟨fun Y => ⟨Y.of, ⟨Iso.refl _⟩⟩⟩
  have : K.IsEquivalence := { }
  let e : C ≌ Kleisli (MonObj.tensorRightMonad (𝟙_ C)) := K.asEquivalence
  have : IsIdempotentComplete (Kleisli (MonObj.tensorRightMonad (𝟙_ C))) :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence e).mp inferInstance
  exact ⟨e.trans (Idempotents.toKaroubiEquivalence _)⟩

end Closure

section E

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `I(X) = (X, c(X, ·)) ∈ E`. -/
theorem braidedReverseJoin_ofBraided (X : C) :
    Center.braidedReverseJoin C ((Center.ofBraided C).obj X) :=
  le_join_left _ _ _ (Functor.obj_mem_essImage _ X)

/-- `Ĩ(X) = (X, c̃(X, ·)) ∈ E`, `c̃(X, Y) = c(Y, X)⁻¹`. -/
theorem braidedReverseJoin_ofReverseBraided (X : C) :
    Center.braidedReverseJoin C ((Center.ofReverseBraided C).obj X) :=
  le_join_right _ _ _ (Functor.obj_mem_essImage _ X)

/-- `I(X) ⊗ Ĩ(Y) ∈ E`, the image of `X ⊠ Y` under `C ⊠ C̃ → Z₁(C)`. -/
theorem braidedReverseJoin_tensor (X Y : C) :
    Center.braidedReverseJoin C ((Center.ofBraided C).obj X ⊗ (Center.ofReverseBraided C).obj Y) :=
  join_tensor _ _ (Functor.obj_mem_essImage _ X) (Functor.obj_mem_essImage _ Y)

end E

namespace RepZModTwo

open Multiplicative

/-- Left duals of `Rep_ℚ(ℤ/2)` through the symmetric braiding: `ᘁX = Xᘁ`. -/
local instance leftRigidRepZModTwo_prep : LeftRigidCategory (FDRep ℚ (Multiplicative (ZMod 2))) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- The *trivial-isotypic* objects of `Rep_ℚ(ℤ/2)`: every group element acts as the identity —
the full subcategory `Vec_ℚ ⊂ Rep_ℚ(ℤ/2)`, Müger's `Γ' = {𝟙} ⊂ Γ = {𝟙, ℚ_-}`. -/
def trivialIsotypic : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2))) :=
  fun X => ∀ g : Multiplicative (ZMod 2), Action.ρ X g = 𝟙 X.V

/-- A retract of a trivial representation is trivial, `ρ_X(g) = r ∘ ρ_Y(g) ∘ i`. -/
theorem trivialIsotypic_of_retract {X Y : FDRep ℚ (Multiplicative (ZMod 2))} (r : Retract X Y)
    (hY : trivialIsotypic Y) : trivialIsotypic X := fun g =>
  calc Action.ρ X g = Action.ρ X g ≫ (r.i ≫ r.r).hom := by
        rw [r.retract, Action.id_hom, Category.comp_id]
    _ = (Action.ρ X g ≫ r.i.hom) ≫ r.r.hom := by rw [Action.comp_hom, Category.assoc]
    _ = (r.i.hom ≫ Action.ρ Y g) ≫ r.r.hom := by rw [r.i.comm]
    _ = r.i.hom ≫ r.r.hom := by rw [hY g, Category.comp_id]
    _ = 𝟙 X.V := by rw [← Action.comp_hom, r.retract, Action.id_hom]

/-- The direct sum of two trivial representations is trivial (`biprod.total`). -/
theorem trivialIsotypic_biprod {X Y : FDRep ℚ (Multiplicative (ZMod 2))}
    [HasBinaryBiproduct X Y] (hX : trivialIsotypic X) (hY : trivialIsotypic Y) :
    trivialIsotypic (X ⊞ Y) := fun g =>
  calc Action.ρ (X ⊞ Y) g
      = Action.ρ (X ⊞ Y) g ≫ ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
          (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr).hom := by
        rw [biprod.total, Action.id_hom, Category.comp_id]
    _ = (Action.ρ (X ⊞ Y) g ≫ (biprod.fst : X ⊞ Y ⟶ X).hom) ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
          (Action.ρ (X ⊞ Y) g ≫ (biprod.snd : X ⊞ Y ⟶ Y).hom) ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
        simp only [Action.add_hom, Action.comp_hom, Preadditive.comp_add, Category.assoc]
    _ = ((biprod.fst : X ⊞ Y ⟶ X).hom ≫ Action.ρ X g) ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
          ((biprod.snd : X ⊞ Y ⟶ Y).hom ≫ Action.ρ Y g) ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
        rw [(biprod.fst : X ⊞ Y ⟶ X).comm, (biprod.snd : X ⊞ Y ⟶ Y).comm]
    _ = (biprod.fst : X ⊞ Y ⟶ X).hom ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
          (biprod.snd : X ⊞ Y ⟶ Y).hom ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
        rw [hX g, hY g, Category.comp_id, Category.comp_id]
    _ = (𝟙 (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y).hom := by
        rw [← biprod.total, Action.add_hom, Action.comp_hom, Action.comp_hom]
    _ = 𝟙 (X ⊞ Y).V := Action.id_hom _

/-- The tensor product of two trivial representations is trivial, `id ⊗ id = id`. -/
theorem trivialIsotypic_tensor {X Y : FDRep ℚ (Multiplicative (ZMod 2))}
    (hX : trivialIsotypic X) (hY : trivialIsotypic Y) : trivialIsotypic (X ⊗ Y) := fun g => by
  show Action.ρ X g ⊗ₘ Action.ρ Y g = 𝟙 (X.V ⊗ Y.V)
  rw [hX g, hY g, MonoidalCategory.id_tensorHom_id]

/-- The dual of a trivial representation is trivial, `ρ_{Xᘁ}(g) = ρ_X(g⁻¹)ᘁ = idᘁ = id`. -/
theorem trivialIsotypic_leftDual {X : FDRep ℚ (Multiplicative (ZMod 2))}
    (hX : trivialIsotypic X) : trivialIsotypic (ᘁX : FDRep ℚ (Multiplicative (ZMod 2))) :=
  fun g => by
    show Action.ρ (Xᘁ : FDRep ℚ (Multiplicative (ZMod 2))) g = 𝟙 _
    exact (Action.rightDual_ρ X g).trans (by rw [hX]; exact rightAdjointMate_id)

/-- The trivial line `𝟙` is trivial-isotypic. -/
theorem trivialIsotypic_tensorUnit :
    trivialIsotypic (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) :=
  fun _ => rfl

/-- The sign representation of `ℤ/2` on `ℚ`: the generator acts by `-1`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun a := if a = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    have hc : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = ofAdd 1 := fun a => by
      obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, ofAdd b = a := ⟨toAdd a, rfl⟩
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hg : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := rfl
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;> ext <;> simp [hg]

/-- The sign line `ℚ_-`, the non-trivial simple object of `Rep_ℚ(ℤ/2)`. -/
abbrev signRepZModTwo : FDRep ℚ (Multiplicative (ZMod 2)) := FDRep.of signRep

/-- The sign line is not trivial-isotypic: its generator acts by `-1 ≠ 1`. -/
theorem not_trivialIsotypic_signRepZModTwo : ¬ trivialIsotypic signRepZModTwo := fun h => by
  have hne : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hg : signRep (ofAdd 1) = -LinearMap.id := by
    simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hne]
  have hρ : Action.ρ signRepZModTwo (ofAdd 1) = -𝟙 signRepZModTwo.V := FGModuleCat.hom_ext hg
  have h0 : Action.ρ signRepZModTwo (ofAdd 1) = 𝟙 signRepZModTwo.V := h (ofAdd 1)
  have h1 : -𝟙 signRepZModTwo.V = 𝟙 signRepZModTwo.V := hρ.symm.trans h0
  have h2 : (2 : ℚ) • 𝟙 signRepZModTwo.V = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  have h3 : 𝟙 signRepZModTwo.V = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom (1 : ℚ)) h3)

end RepZModTwo

section SignSubcategory

attribute [local instance] RepZModTwo.leftRigidRepZModTwo_prep

/-- The trivial-isotypic objects of the rank-two category `Rep_ℚ(ℤ/2)` form a semisimple tensor
subcategory (Müger's `Γ' = {𝟙} ⊂ Γ = {𝟙, ℚ_-}`, closed under duals and fusion): closed under
retracts, direct sums, tensor products and left duals. It is neither `⊥` nor everything
(`semisimpleTensorTriv_nondegenerate`).
Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem semisimpleTensorTriv_prepWitness :
    RepZModTwo.trivialIsotypic.IsSemisimpleTensorSubcategory where
  isStableUnderRetracts := ⟨fun r hY => RepZModTwo.trivialIsotypic_of_retract r hY⟩
  prop_biprod hX hY := RepZModTwo.trivialIsotypic_biprod hX hY
  prop_tensor hX hY := RepZModTwo.trivialIsotypic_tensor hX hY
  prop_leftDual hX := RepZModTwo.trivialIsotypic_leftDual hX

/-- The witness `semisimpleTensorTriv_prepWitness` is non-degenerate: a semisimple tensor
subcategory that contains `𝟙` (so it is not `⊥`) and omits the sign line `ℚ_-` (so it is proper).
Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem semisimpleTensorTriv_nondegenerate :
    RepZModTwo.trivialIsotypic.IsSemisimpleTensorSubcategory ∧
      RepZModTwo.trivialIsotypic (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) ∧
      ¬ RepZModTwo.trivialIsotypic RepZModTwo.signRepZModTwo :=
  ⟨semisimpleTensorTriv_prepWitness, RepZModTwo.trivialIsotypic_tensorUnit,
    RepZModTwo.not_trivialIsotypic_signRepZModTwo⟩

end SignSubcategory

section Agreement

variable {C : Type u} [Category.{v} C]

/-- A ∗-category (Müger): a `ℂ`-linear category with a ∗ that is involutive, contravariant and
the identity on objects (the dagger), antilinear, and positive, `s* ∘ s = 0 ⇒ s = 0` (Müger's
`s* ∘ s` is `s ≫ s†`). Upstream `IsPositiveStar` is exactly antilinearity plus positivity.
Catalogue: qt-def-c-tensor-category-2. -/
theorem isPositiveStar_iff [Preadditive C] [Linear ℂ C] [DaggerCategory C] :
    IsPositiveStar C ↔
      (∀ {X Y : C} (f g : X ⟶ Y), (f + g)† = f† + g†) ∧
      (∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), (c • f)† = star c • f†) ∧
      ∀ {X Y : C} (s : X ⟶ Y), s ≫ s† = 0 → s = 0 :=
  ⟨fun h => ⟨h.toIsStarCategory.dagger_add, h.toIsStarCategory.dagger_smul,
      h.eq_zero_of_comp_dagger_eq_zero⟩,
    fun ⟨h₁, h₂, h₃⟩ =>
      { dagger_add := h₁, dagger_smul := h₂, eq_zero_of_comp_dagger_eq_zero := h₃ }⟩

/-- A full subcategory: `Hom_S(X, Y) = Hom_C(X, Y)` (the inclusion is bijective on every hom
set), and the subcategory is determined by its objects, `{X : C // P X}`.
Catalogue: qt-def-full-subcategory. -/
theorem fullSubcategory_agreement (P : ObjectProperty C) :
    (∀ X Y : P.FullSubcategory,
      Function.Bijective (fun f : X ⟶ Y => (P.ι.map f : X.obj ⟶ Y.obj))) ∧
      Nonempty (P.FullSubcategory ≃ {X : C // P X}) :=
  ⟨fun _ _ => ⟨P.ι.map_injective, P.ι.map_surjective⟩,
    ⟨⟨fun X => ⟨X.obj, X.property⟩, fun X => ⟨X.1, X.2⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- A replete subcategory: `X ∈ S` and `Y ≅ X` imply `Y ∈ S`.
Catalogue: qt-def-replete-subcategory. -/
theorem isClosedUnderIsomorphisms_iff_replete (P : ObjectProperty C) :
    P.IsClosedUnderIsomorphisms ↔ ∀ ⦃X Y : C⦄, P X → Nonempty (Y ≅ X) → P Y :=
  ⟨fun h _ _ hX ⟨e⟩ => h.of_iso e.symm hX, fun h => ⟨fun e hX => h hX ⟨e.symm⟩⟩⟩

/-- The monodromy `c_M(X, Y) = c(Y, X) ∘ c(X, Y)`, in diagrammatic order `c(X, Y) ≫ c(Y, X)`.
Catalogue: qt-def-monodromy. -/
theorem monodromy_eq_braiding_comp_braiding [MonoidalCategory C] [BraidedCategory C]
    (X Y : C) : ((β_ X Y).hom ≫ (β_ Y X).hom) = (β_ X Y).hom ≫ (β_ Y X).hom :=
  rfl

/-- The twist `{θ_X, X ∈ C}` is a natural automorphism of the identity functor, with component
`θ_X ∈ Aut(X)` at each object `X`.
Catalogue: qt-not-twist-of-a-ribbon-category. -/
theorem exists_natIso_app_eq_twist [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] : ∃ θ : 𝟭 C ≅ 𝟭 C, ∀ X : C, θ.app X = BalancedCategory.twist X :=
  ⟨NatIso.ofComponents BalancedCategory.twist fun f => BalancedCategory.twist_naturality f,
    fun _ => rfl⟩

end Agreement

/-- The category `E = I(C) ∨ Ĩ(C̃)` of `C = Rep_ℚ(ℤ/2)` has two distinct explicit objects: `I(𝟙)`
and `Ĩ(ℚ_-)`, whose underlying representations differ (the sign line is not trivial-isotypic).
This pins the value of `BraidedReverseJoin` away from the empty and the one-point category.
Catalogue: qt-con-the-subcategory-e-of-z1-c-generated-by-c-and-its-reverse. -/
theorem braidedReverseJoin_unit_ne_sign :
    (⟨(Center.ofBraided _).obj (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))),
        braidedReverseJoin_ofBraided _ _⟩ :
        Center.BraidedReverseJoin (FDRep ℚ (Multiplicative (ZMod 2)))) ≠
      ⟨(Center.ofReverseBraided _).obj RepZModTwo.signRepZModTwo,
        braidedReverseJoin_ofReverseBraided _ _⟩ := fun h => by
  have h1 : 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) = RepZModTwo.signRepZModTwo :=
    congrArg (fun x : Center.BraidedReverseJoin (FDRep ℚ (Multiplicative (ZMod 2))) => x.obj.1) h
  exact RepZModTwo.not_trivialIsotypic_signRepZModTwo (h1 ▸ RepZModTwo.trivialIsotypic_tensorUnit)

end CategoryTheory.Modularization.Sanity
