import Canon.CategoryTheory.Bicategory.Linear.Additive.Sanity
import Canon.HigherFusion.FusionTwo.Equivalence.Sanity
import Canon.HigherFusion.FusionTwo.IsSuspension
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.SignModule
import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.HigherFusion.Suspension.ZeroModule
import Canon.TensorCat.Suspension.Sanity

/-!
# Tests of suspensions of braided fusion categories

* **Examples.** Every braided fusion category over an algebraically closed field of characteristic
  zero has a suspension, which is a fusion 2-category; so has the semion.
* **Redundancy.** In that setting a monoidal structure on the module categories that extends the
  delooping with product the relative Deligne product is a suspension: the completion and the rule
  for products of algebras follow.
* **Uniqueness.** Any two suspensions of `B` are monoidally equivalent.
* **Properties.** The endomorphisms of the unit of `ΣB` are equivalent to `B` as a braided
  monoidal category. For the semion some simple endomorphism of the unit braids with itself by `i`,
  as the generator does, and not by `-i`, as in the mirror image.
* **Fusion rules.** Every suspension of super vector spaces has an object other than the unit whose
  square is the unit. Without the Koszul sign the same module categories have an object whose square
  is two copies of itself, and no monoidal 2-category is the suspension for both braidings.
* **Non-example.** The zero 2-category is a suspension of no braided fusion category.
-/

namespace HigherFusion.IsSuspensionSanity

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

universe w v u w' v' u' w₂ v₂ u₂

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

section Setting

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type (max u v)) [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]

/-- In the setting of the source it is enough that the structure extends that of the delooping
and has the relative Deligne product: then algebras are multiplied through the braiding. -/
theorem isSuspension_of_deloopingExtension
    {M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
    (d : DeloopingExtension M) (r : TensorCat.RelativeDeligneTensor M)
    {D : Type u'} [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
    (h : AreMonoidallyEquivalent k MD M) : IsSuspension k B MD := by
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  have : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
    inferInstanceAs (IsIdempotentComplete B)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  have : ∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b) := fun a b =>
    inferInstanceAs (IsIdempotentComplete
      ((show Bicategory.MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b))
  have := TensorCat.IsMultitensor.hasCoequalizers k Bᴹᵒᵖ
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := TensorCat.RelativeDeligneTensorSanity.equivalent_trans
    d.extensionIso (Suspension.completionEquiv.{w, v, u} k B)
  refine ⟨M, Suspension.completion.{w, v, u} k B, d, ⟨r⟩, h,
    Suspension.completion_isEquivalence.{w, v, u} k B,
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩, fun P Q => ?_⟩
  obtain ⟨e, he₁, he₂⟩ := @exists_iso_tensorMonad B _ _ (reverseBraiding B) P Q
  exact ⟨TensorCat.RelativeDeligneTensorSanity.algebraProduct P Q, e, he₁, he₂,
    TensorCat.RelativeDeligneTensorSanity.extension_tensorObj_algebras.{w, v, u} d P Q⟩

/-- Every braided fusion category has a suspension, and it is a fusion 2-category. -/
theorem exists_isSuspension :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
      IsSuspension k B M ∧ IsFusionTwoCategory k M :=
  have ⟨M, ⟨d⟩, ⟨r⟩⟩ :=
    TensorCat.RelativeDeligneTensorSanity.exists_deloopingExtension_of_isFusion.{w, v, u} k B
  ⟨M, isSuspension_of_deloopingExtension.{w, v, u} k B d r
      (EquivalenceSanity.areMonoidallyEquivalent_self _),
    TensorCat.RelativeDeligneTensorSanity.extension_isFusionTwoCategory.{w, v, u} d⟩

/-- **Uniqueness**: any two suspensions of a braided fusion category are monoidally equivalent. -/
theorem areMonoidallyEquivalent_of_isSuspension
    {D : Type u'} [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
    {D' : Type u₂} [Bicategory.{w₂, v₂} D'] [∀ a b : D', Preadditive (a ⟶ b)]
    [∀ a b : D', Linear k (a ⟶ b)] {MD' : MonoidalBicategory D'}
    (h : IsSuspension k B MD) (h' : IsSuspension k B MD') : AreMonoidallyEquivalent k MD MD' := by
  obtain ⟨M, -, d, -, hM, -⟩ := h
  obtain ⟨M', -, d', -, hM', -⟩ := h'
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  obtain ⟨L, hL⟩ := d.exists_toPseudofunctor_eq_id d'.extension d'.extensionIso
  have hMM' : AreMonoidallyEquivalent k M M' :=
    ⟨L, hL ▸ EquivalenceSanity.isLinearBiequivalence_id⟩
  exact EquivalenceSanity.areMonoidallyEquivalent_trans hM
    (EquivalenceSanity.areMonoidallyEquivalent_trans hMM'
      (EquivalenceSanity.areMonoidallyEquivalent_symm hM'))

end Setting

section General

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type u) [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]

variable {k B} in
/-- The endomorphisms of the unit of `ΣB` are `B` as a braided category. -/
theorem unitEndIsBraided {D : Type u'} [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D} (h : IsSuspension k B MD) :
    TensorCat.RelativeDeligneTensorSanity.UnitEndIsBraided B MD := by
  obtain ⟨M, -, d, -, ⟨H, hH⟩, -⟩ := h
  exact TensorCat.RelativeDeligneTensorSanity.unitEndIsBraided_of_homomorphism d H
    ((EquivalenceSanity.isBiequivalence_of_isLinearBiequivalence hH).2 _ _)

variable {k B} in
/-- The simple endomorphisms of the unit of `ΣB` braid with themselves by the scalars by which the
simple objects of `B` do. -/
theorem simple_braiding_iff {D : Type u'} [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {MD : MonoidalBicategory D}
    (h : IsSuspension k B MD) (c : kˣ) :
    (∃ f : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple f ∧
        ((Supplements.endUnitBraided MD).braiding f f).hom = (c : k) • 𝟙 (f ≫ f)) ↔
      ∃ b : B, Simple b ∧ (β_ b b).hom = (c : k) • 𝟙 (b ⊗ b) := by
  obtain ⟨M, -, d, -, h, -⟩ := h
  have := SemisimpleModuleCat.locallyLinear.{v, u} (k := k) (A := Bᴹᵒᵖ)
  obtain ⟨H, hH⟩ := EquivalenceSanity.areMonoidallyEquivalent_symm h
  have := (EquivalenceSanity.isBiequivalence_of_isLinearBiequivalence hH).2
  have := hH.isLinear.linear
  exact d.exists_simple_braiding_iff H c

/-- The zero 2-category is a suspension of no braided fusion category. -/
theorem not_isSuspension_punit [∀ a b : LocallyDiscrete (Discrete PUnit.{1}), Preadditive (a ⟶ b)]
    [∀ a b : LocallyDiscrete (Discrete PUnit.{1}), Linear k (a ⟶ b)]
    (Z : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (hZ : IsZero (𝟙 Z)) :
    ¬ IsSuspension k B (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) := by
  rintro ⟨M, -, -, -, ⟨H, hH⟩, -⟩
  have := SemisimpleModuleCat.locallyLinear.{v, u} (k := k) (A := Bᴹᵒᵖ)
  have : Subsingleton (LocallyDiscrete (Discrete PUnit.{1})) :=
    ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩
  obtain ⟨f, g, ⟨η⟩, -⟩ := EquivalenceSanity.exists_equivalence_of_subsingleton
    (EquivalenceSanity.areLinearlyBiequivalent_symm ⟨H.toPseudofunctor, hH⟩)
    (TensorCat.Suspension.regular k Bᴹᵒᵖ) Z
  exact (TensorCat.Suspension.simple_id_regular_mop k B).not_isZero _
    (Suspension.isZero_id_of_equivalence k f g η hZ)

end General

section Examples

open TensorCat

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit

/-- The semion is a braided fusion category. -/
local instance : IsFusion ℂ (AbelianCocycleCategory ℂ VecG.semion) :=
  inferInstanceAs (IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))

/-- Example: the semion, whose braiding is not symmetric, has a suspension. -/
theorem exists_isSuspension_semion :
    ∃ M : MonoidalBicategory
        (SemisimpleModuleCat.{0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ),
      IsSuspension ℂ (AbelianCocycleCategory ℂ VecG.semion) M ∧ IsFusionTwoCategory ℂ M :=
  exists_isSuspension.{0, 0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)

/-- In the suspension of the semion some simple endomorphism of the unit braids with itself by `i`, as
the generator of the semion does. In the suspension of the mirror image none does. -/
theorem exists_braiding_semion :
    ∃ M : MonoidalBicategory
        (SemisimpleModuleCat.{0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ),
      IsSuspension ℂ (AbelianCocycleCategory ℂ VecG.semion) M ∧
        ∃ f : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple f ∧
          ((Supplements.endUnitBraided M).braiding f f).hom = Complex.I • 𝟙 (f ≫ f) :=
  have ⟨M, h, _⟩ := exists_isSuspension_semion
  have := SemisimpleModuleCat.locallyLinear.{0, 1}
    (k := ℂ) (A := (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ)
  ⟨M, h, (simple_braiding_iff h (Units.mk0 Complex.I Complex.I_ne_zero)).2
    ⟨AbelianCocycleCategory.delta VecG.semion VecG.genTwo, VecG.single_simple _,
      HigherFusion.BraidedDeloopingSanity.braiding_gen⟩⟩

/-- Non-example: the zero 2-category is not the suspension of the semion. -/
theorem not_isSuspension_semion_punit :
    ¬ IsSuspension ℂ (AbelianCocycleCategory ℂ VecG.semion)
      (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) := by
  have hl := SemisimpleModuleCat.locallyLinear.{0, 1}
    (k := ℂ) (A := (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ)
  obtain ⟨Z, hZ⟩ := (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{0, 0, 1}
    (k := ℂ) (A := (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ)).hasFiniteDirectSums.exists_isZero
  exact not_isSuspension_punit ℂ _ Z hZ

end Examples

section FusionRules

open TensorCat TensorCat.RelativeDeligneTensorSanity TensorCat.Suspension

/-- A suspension is reached by a monoidal equivalence from the module categories, with a structure
that extends the delooping. -/
theorem exists_areMonoidallyEquivalent {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [IsFusion k B]
    {D : Type u'} [Bicategory.{w', v'} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
    (h : IsSuspension k B MD) :
    ∃ (M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)) (_ : DeloopingExtension M),
      AreMonoidallyEquivalent k M MD := by
  obtain ⟨M, -, d, -, h, -⟩ := h
  have := SemisimpleModuleCat.locallyLinear.{v, u} (k := k) (A := Bᴹᵒᵖ)
  exact ⟨M, d, EquivalenceSanity.areMonoidallyEquivalent_symm h⟩

/-- A monoidal homomorphism carries products to products. -/
theorem equivalent_tensorObj_map {A B : Type*} [Bicategory A] [Bicategory B]
    {MA : MonoidalBicategory A} {MB : MonoidalBicategory B} (H : MonoidalHomomorphism MA MB)
    {X Y Z : A} (h : Bicategory.Equivalent A (MA.tensorObj X Y) Z) :
    Bicategory.Equivalent B (MB.tensorObj (H.obj X) (H.obj Y)) (H.obj Z) :=
  have ⟨_, hf⟩ := h
  ⟨_, (isEquivalence_app H.χ (X, Y)).1.comp (isEquivalence_map H.toPseudofunctor hf)⟩

/-- An equivalence of 2-categories reflects equivalent objects. -/
theorem equivalent_of_obj {A B : Type*} [Bicategory A] [Bicategory B] {F : A ⥤ᵖ B}
    (hF : F.IsEquivalence) {a b : A} (h : Bicategory.Equivalent B (F.obj a) (F.obj b)) :
    Bicategory.Equivalent A a b := by
  obtain ⟨G, -, σ, τ, ⟨η⟩, ⟨ε⟩⟩ := hF
  obtain ⟨f, hf⟩ := h
  let e : Bicategory.Equivalence (Pseudofunctor.id A) (F.comp G) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  exact ⟨_, (isEquivalence_app e a).1.comp ((isEquivalence_map G hf).comp (isEquivalence_app e b).2)⟩

local instance : IsSemisimple (SVec.1)ᴹᵒᵖ :=
  (mopIsMultifusion : IsMultifusion ℂ (SVec.1)ᴹᵒᵖ).toIsSemisimple

/-- The module category of `𝟙 ⊕ f` over super vector spaces is not the regular one. -/
theorem not_equivalent_cliffordMonad_regular :
    ¬ Bicategory.Equivalent _ (algebraModules ℂ cliffordMonad) (regular ℂ (SVec.1)ᴹᵒᵖ) := by
  obtain ⟨_, _, _, _, _, _⟩ := fusion_hypotheses ℂ SVec.1
  intro h
  let S := MonoidalSingleObj.star SVec.1
  obtain ⟨u, v, ⟨η⟩, ⟨ε⟩⟩ := equivalent_of_obj
    (HigherFusion.Suspension.completion_isEquivalence.{0, 0, 1} ℂ SVec.1)
    (b := SeparableMonad.trivial S) (show Bicategory.Equivalent _ _ _ from
    let ⟨_, hf⟩ := h
    ⟨_, hf.comp (isEquivalence_app (HigherFusion.Suspension.completionEquiv.{0, 0, 1} ℂ SVec.1) S).1⟩)
  obtain ⟨l, r, S, -⟩ := exists_monadSplitting_of_equivalence_trivial cliffordMonad
    (Bicategory.Equivalence.mkOfAdjointifyCounit η ε)
  let adj : Bicategory.Adjunction (B := MonoidalSingleObj SVec.1)
      (a := MonoidalSingleObj.star SVec.1) (b := MonoidalSingleObj.star SVec.1) l r := S.adj
  let P := exactPairingEnd adj
  let l' : SVec.Rep := l
  let r' : SVec.Rep := r
  let : ExactPairing l' r' :=
    { coevaluation' := adj.unit
      evaluation' := adj.counit
      coevaluation_evaluation' := P.coevaluation_evaluation'
      evaluation_coevaluation' := P.evaluation_coevaluation' }
  exact FurtherTheory.DeloopingInclusion.dim_mul_dim_ne_two l' r'
    ⟨(show l' ⊗ r' ≅ CyclicAlgebra.obj SignAlgebra.sign 1 from S.ψ)⟩

/-- Under an extension the unit is the regular module category. -/
theorem unit_equivalent_regular {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
    [MonoidalLinear k B] [IsFusion k B]
    {M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)} (d : DeloopingExtension M) :
    Bicategory.Equivalent _ M.tensorUnit.unit (regular k Bᴹᵒᵖ) :=
  have ⟨_, hf⟩ := point_equivalent_regular d
  ⟨_, IsEquivalence.comp ⟨d.extension.ι.inv, ⟨d.extension.ι.unit⟩, ⟨d.extension.ι.counit⟩⟩ hf⟩

variable {D : Type u'} [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Fusion rule with the Koszul sign.** A suspension of super vector spaces has an object whose
square is the unit, and which is not the unit itself. -/
theorem exists_square_equivalent_unit (h : IsSuspension ℂ SVec.1 MD) :
    ∃ X : D, Bicategory.Equivalent D (MD.tensorObj X X) MD.tensorUnit.unit ∧
      ¬ Bicategory.Equivalent D X MD.tensorUnit.unit := by
  obtain ⟨M, d, H, hH⟩ := exists_areMonoidallyEquivalent h
  obtain ⟨u, v, ⟨η⟩, ⟨ε⟩⟩ := unit_equivalent_regular d
  have hu : IsEquivalence (H.ι.hom ≫ H.map u) :=
    IsEquivalence.comp ⟨_, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ (isEquivalence_map _ ⟨v, ⟨η⟩, ⟨ε⟩⟩)
  obtain ⟨u', ⟨η'⟩, ⟨ε'⟩⟩ := hu
  obtain ⟨f, hf⟩ := equivalent_tensorObj_map H (extension_square_fermion_regular d)
  refine ⟨_, ⟨_, hf.comp ⟨_, ⟨ε'.symm⟩, ⟨η'.symm⟩⟩⟩, fun ⟨g, hg⟩ => ?_⟩
  exact not_equivalent_cliffordMonad_regular
    (equivalent_of_obj hH.isEquivalence ⟨_, hg.comp ⟨u', ⟨η'⟩, ⟨ε'⟩⟩⟩)

local instance : IsFusion ℂ SVec.Rep := fdRep_isFusion ℂ (Multiplicative (ZMod 2))

/-- **Fusion rule without sign.** A suspension of the representations of the group with two
elements, the lines being exchanged without sign, has an object whose square is two copies of
itself and is not the unit. -/
theorem exists_square_equivalent_double (h : IsSuspension ℂ SVec.Rep MD) :
    ∃ (X : D) (S : BinaryDirectSum X X), Bicategory.Equivalent D (MD.tensorObj X X) S.pt ∧
      ¬ Bicategory.Equivalent D (MD.tensorObj X X) MD.tensorUnit.unit := by
  obtain ⟨M, d, H, hH⟩ := exists_areMonoidallyEquivalent h
  obtain ⟨S, hS⟩ := extension_square_sign d
  have := hH.isLinear.additive
  have := hH.isLinear.linear
  have : H.toPseudofunctor.LocallyLinear ℂ :=
    { map₂_add := fun η θ => (H.mapFunctor _ _).map_add
      map₂_smul := fun c η => (H.mapFunctor _ _).map_smul c η }
  refine ⟨_, S.map ℂ H.toPseudofunctor, equivalent_tensorObj_map H hS, fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨u, hu⟩ := equivalent_of_obj hH.isEquivalence
    ⟨_, (isEquivalence_app H.χ (_, _)).2.comp (hf.comp ⟨_, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩)⟩
  obtain ⟨v, hv⟩ := unit_equivalent_regular d
  exact not_extension_square_sign_regular d ⟨_, hu.comp hv⟩

/-- An object isomorphic to one that is exchanged with itself trivially is so too. -/
theorem braiding_self_of_iso {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {V W : C} (e : V ≅ W) (h : (β_ W W).hom = 𝟙 _) : (β_ V V).hom = 𝟙 (V ⊗ V) := by
  rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality, h, Category.comp_id,
    Category.id_comp]

/-- The braiding matters: no monoidal 2-category is the suspension both with the Koszul sign and
without it, though the module categories are the same. -/
theorem not_isSuspension_rep (h : IsSuspension ℂ SVec.1 MD) : ¬ IsSuspension ℂ SVec.Rep MD := by
  intro h'
  obtain ⟨Φ, _, _⟩ := unitEndIsBraided h
  obtain ⟨Ψ, _, _⟩ := unitEndIsBraided h'
  let _ := Supplements.endUnitBraided MD
  let f := Φ.objPreimage SVec.fermion
  let e : Φ.obj f ≅ SVec.fermion := Φ.objObjPreimageIso SVec.fermion
  let : HasZeroMorphisms (EndMonoidal MD.tensorUnit.unit) :=
    inferInstanceAs (HasZeroMorphisms (MD.tensorUnit.unit ⟶ MD.tensorUnit.unit))
  have : Simple f := (simple_obj_iff Φ f).1 (Simple.of_iso e)
  have hf : (β_ (Ψ.obj f) (Ψ.obj f)).hom = 𝟙 _ := by
    have : Simple (C := SVec.1) (Ψ.obj f) := simple_obj Ψ f
    obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := SVec.nonempty_iso_unit_or_fermion_of_simple (Ψ.obj f)
    · exact braiding_self_of_iso (C := SVec.Rep) (W := 𝟙_ SVec.Rep) e
        (by rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id])
    · exact braiding_self_of_iso (C := SVec.Rep) e SignAlgebra.braiding_sign
  have hs : (β_ f f).hom = 𝟙 _ := Ψ.map_injective
    (((cancel_epi (Functor.LaxMonoidal.μ Ψ f f)).1 ((Functor.LaxBraided.braided f f).trans
      ((congrArg (· ≫ _) hf).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))).trans
        (Ψ.map_id _).symm)
  have hb : (β_ (Φ.obj f) (Φ.obj f)).hom = 𝟙 _ := (cancel_mono (Functor.LaxMonoidal.μ Φ f f)).1
    ((Functor.LaxBraided.braided f f).symm.trans
      ((congrArg (fun t => Functor.LaxMonoidal.μ Φ f f ≫ Φ.map t) hs).trans
        ((congrArg (_ ≫ ·) (Φ.map_id _)).trans ((Category.comp_id _).trans
          (Category.id_comp _).symm))))
  have h₀ := braiding_self_of_iso e.symm hb
  rw [SVec.braiding_fermion_fermion] at h₀
  obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  have := Simple.of_iso t
  have := IsAddTorsionFree.of_isTorsionFree ℂ
    (SVec.fermion ⊗ SVec.fermion ⟶ SVec.fermion ⊗ SVec.fermion)
  exact id_nonzero (SVec.fermion ⊗ SVec.fermion) (self_eq_neg.1 h₀.symm)

/-- The module categories over super vector spaces have a monoidal structure that is their
suspension and no suspension for the braiding without sign. -/
theorem exists_isSuspension_sVec_not_rep :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ),
      IsSuspension ℂ SVec.1 M ∧ ¬ IsSuspension ℂ SVec.Rep M :=
  have ⟨M, h, _⟩ := exists_isSuspension.{0, 0, 1} ℂ SVec.1
  ⟨M, h, not_isSuspension_rep h⟩

end FusionRules

end HigherFusion.IsSuspensionSanity
