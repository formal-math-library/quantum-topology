/-
A unitarizable fusion category carries its unitary structure itself, and only one up to unitary
equivalence.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Unitarise.MonoidalEquivalence
import Canon.Lemmas.TensorCat.UnitaryTransport
import Canon.TensorCat.Unitarizable
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The unitary structures of a fusion category

A fusion category is unitarizable when it admits a compatible positive `*`-structure. The library
asks for a unitary fusion category that is tensor equivalent to the given one, and so allows other
objects. They are not needed: the category has a positive `*`-structure of its own, which is
compatible with a tensor product isomorphic to the given one, with the same products of objects.
The tensor product itself cannot always be kept, since its constraints may be scaled at will.

## Main results

* `Checks.UnitaryStructures.isUnitarizable_iff`: the `*`-structure on the category itself;
* `Checks.UnitaryStructures.isUnitarizable_of_isTensorEquivalent`: the universes of the unitary
  category do not matter;
* `Checks.UnitaryStructures.exists_not_hasUnitaryStructure`: every unitary fusion category has an
  isomorphic tensor product with which no `*`-structure is compatible;
* `Checks.UnitaryStructures.exists_isUnitaryMonoidalEquivalence`: the unitary structure is unique up
  to unitary monoidal equivalence.
-/

namespace Checks.UnitaryStructures

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

universe v₁ u₁ v₂ u₂ v₃ u₃

section Transfer

variable {X : Type u₁} [Category.{v₁} X] {U : Type u₂} [Category.{v₂} U] [MonoidalCategory U]
  (F : X ⥤ U) [F.Full] [F.Faithful] (T : X → X → X) (I : X)
  (μ : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (T x y)) (ε : 𝟙_ U ≅ F.obj I)

/-- A product `T` of objects and an object `I`, with isomorphisms from `F x ⊗ F y` to `F (T x y)`
and from the unit object to `F I` for a full and faithful functor `F` to a monoidal category: the
products of morphisms and the constraints of the monoidal category are carried back along `F`. -/
@[instance_reducible]
noncomputable def transferStruct : MonoidalCategoryStruct X where
  tensorObj := T
  whiskerLeft x _ _ f := F.preimage ((μ x _).inv ≫ F.obj x ◁ F.map f ≫ (μ x _).hom)
  whiskerRight f y := F.preimage ((μ _ y).inv ≫ F.map f ▷ F.obj y ≫ (μ _ y).hom)
  tensorHom f g := F.preimage ((μ _ _).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (μ _ _).hom)
  tensorUnit := I
  associator x y z := F.preimageIso (((μ _ _).symm ≪≫ ((μ _ _).symm ⊗ᵢ .refl _)) ≪≫
    α_ (F.obj x) (F.obj y) (F.obj z) ≪≫ ((.refl _ ⊗ᵢ μ _ _) ≪≫ μ _ _))
  leftUnitor x := F.preimageIso (((μ _ _).symm ≪≫ (ε.symm ⊗ᵢ .refl _)) ≪≫ λ_ (F.obj x))
  rightUnitor x := F.preimageIso (((μ _ _).symm ≪≫ (.refl _ ⊗ᵢ ε.symm)) ≪≫ ρ_ (F.obj x))

/-- The functor `F` carries the products and constraints of `transferStruct` to those of the
monoidal category. -/
noncomputable def transferData :
    let _ := transferStruct F T I μ ε
    Monoidal.InducingFunctorData F :=
  let _ := transferStruct F T I μ ε
  { μIso := μ
    εIso := ε
    whiskerLeft_eq := fun _ _ _ _ => F.map_preimage _
    whiskerRight_eq := fun _ _ => F.map_preimage _
    tensorHom_eq := fun _ _ => F.map_preimage _
    associator_eq := fun _ _ _ => F.map_preimage _
    leftUnitor_eq := fun _ => F.map_preimage _
    rightUnitor_eq := fun _ => F.map_preimage _ }

/-- The monoidal structure with the product `T` of objects and the unit object `I`. -/
@[instance_reducible]
noncomputable def transfer : MonoidalCategory X :=
  let _ := transferStruct F T I μ ε
  Monoidal.induced F (transferData F T I μ ε)

/-- The functor `F` is monoidal with the given isomorphisms. -/
@[instance_reducible]
noncomputable def transferMonoidal :
    let _ := transfer F T I μ ε
    F.Monoidal :=
  let _ := transferStruct F T I μ ε
  Monoidal.fromInducedMonoidal F (transferData F T I μ ε)

/-- If one equivalence is monoidal for two monoidal structures of its source, then they are
isomorphic: the identity functor is monoidal from the first to the second. -/
theorem nonempty_monoidal_id (m m' : MonoidalCategory X) (F : X ⥤ U) [F.IsEquivalence]
    (h : @Functor.Monoidal X _ m U _ _ F) (h' : @Functor.Monoidal X _ m' U _ _ F) :
    Nonempty (@Functor.Monoidal X _ m X _ m' (𝟭 X)) := by
  let e : X ≌ U := F.asEquivalence
  let _ : @Functor.Monoidal U _ _ X _ m' e.inverse :=
    @Equivalence.inverseMonoidal X _ m' U _ _ e h'
  let _ : @Functor.Monoidal X _ m X _ m' (F ⋙ e.inverse) :=
    @Functor.Monoidal.instComp X _ m U _ _ X _ m' F e.inverse h _
  exact ⟨@Functor.Monoidal.transport X _ m X _ m' (F ⋙ e.inverse) (𝟭 X) _ e.unitIso.symm⟩

end Transfer

variable (X : Type u₁) [Category.{v₁} X] [Preadditive X] [Linear ℂ X]

/-- The source's definition read literally: with the monoidal structure `m` the linear category `X`
is a fusion category that admits a compatible positive `*`-structure. -/
def HasUnitaryStructure (m : MonoidalCategory X) : Prop :=
  ∃ (_ : IsFusion ℂ X) (_ : DaggerCategory X), IsCStarFusion X

variable {X} {U : Type u₂} [Category.{v₂} U] [Preadditive U] [Linear ℂ U] [m₀ : MonoidalCategory U]
  [IsFusion ℂ U] [DaggerCategory U] [IsCStarFusion U]

/-- A monoidal equivalence to a unitary fusion category with unitary structure maps carries the
`*`-structure back. -/
theorem hasUnitaryStructure_of_equivalence [m : MonoidalCategory X] (F : X ⥤ U) [F.Monoidal]
    [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (hε : dagger (Functor.LaxMonoidal.ε F) = Functor.OplaxMonoidal.η F)
    (hμ : ∀ x y, dagger (Functor.LaxMonoidal.μ F x y) = Functor.OplaxMonoidal.δ F x y) :
    HasUnitaryStructure X m := by
  have : IsFusion ℂ X := IsTensorEquivalent.isFusion <| IsTensorEquivalent.symm
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  refine ⟨this, DaggerCategory.transport F, ?_⟩
  let _ : DaggerCategory X := DaggerCategory.transport F
  exact { IsUnitaryFusion.transport F hε hμ with
    cstarPositive := fun x y f => by
      obtain ⟨g, hg⟩ := IsCStarFusion.cstarPositive (F.map f)
      refine ⟨F.preimage g, F.map_injective ?_⟩
      rw [F.map_comp, F.map_comp, map_dagger_transport, map_dagger_transport, F.map_preimage, hg] }

/-- A monoidal category with a linear monoidal equivalence to a unitary fusion category has an
isomorphic monoidal structure, with the same products of objects, that admits a compatible positive
`*`-structure. -/
theorem exists_hasUnitaryStructure [m : MonoidalCategory X] (F : X ⥤ U) [h : F.Monoidal]
    [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    ∃ m' : MonoidalCategory X, HasUnitaryStructure X m' ∧
      (∀ x y : X, m'.tensorObj x y = m.tensorObj x y) ∧ m'.tensorUnit = m.tensorUnit ∧
        Nonempty (@Functor.Monoidal X _ m X _ m' (𝟭 X)) := by
  have hU : IsCStarPositive U := IsCStarFusion.cstarPositive
  choose μ hμ using fun x y : X =>
    exists_unitary_iso_of_isCStarPositive hU (Functor.Monoidal.μIso F x y)
  obtain ⟨ε, hε⟩ := exists_unitary_iso_of_isCStarPositive hU (Functor.Monoidal.εIso F)
  let m' : MonoidalCategory X := transfer F m.tensorObj m.tensorUnit μ ε
  let h' : @Functor.Monoidal X _ m' U _ _ F := transferMonoidal F m.tensorObj m.tensorUnit μ ε
  exact ⟨m', @hasUnitaryStructure_of_equivalence X _ _ _ U _ _ _ _ _ _ _ m' F h' _ _ _ hε hμ,
    fun _ _ => rfl, rfl, nonempty_monoidal_id m m' F h h'⟩

/-- **The source's definition.** A linear monoidal category is unitarizable exactly when the
category itself admits a positive `*`-structure compatible with a monoidal structure that is
isomorphic to the given one and has the same products of objects. -/
theorem isUnitarizable_iff [m : MonoidalCategory X] :
    IsUnitarizable X ↔ ∃ m' : MonoidalCategory X, HasUnitaryStructure X m' ∧
      (∀ x y : X, m'.tensorObj x y = m.tensorObj x y) ∧ m'.tensorUnit = m.tensorUnit ∧
        Nonempty (@Functor.Monoidal X _ m X _ m' (𝟭 X)) := by
  constructor
  · rintro ⟨V, _, _, _, _, _, _, _, h⟩
    obtain ⟨F, _, hF, _⟩ := h.symm
    have := hF.additive
    have := hF.linear
    exact exists_hasUnitaryStructure F
  · rintro ⟨m', ⟨hF, D, hD⟩, -, -, ⟨h⟩⟩
    refine ⟨X, _, _, _, m', hF, D, hD, ?_⟩
    have : @IsTensorEquivalent ℂ _ X _ _ _ m X _ _ _ m' :=
      ⟨𝟭 X, h, @IsTensorFunctor.of_isEquivalence ℂ _ X _ _ _ m X _ _ _ m' (𝟭 X) h _ _ _,
        inferInstance⟩
    exact @IsTensorEquivalent.symm ℂ _ X _ _ _ m X _ _ _ m' this

/-- A monoidal category that is tensor equivalent to a unitary fusion category in any universes is
unitarizable. -/
theorem isUnitarizable_of_isTensorEquivalent [MonoidalCategory X]
    (h : IsTensorEquivalent ℂ U X) : IsUnitarizable X := by
  obtain ⟨F, _, hF, _⟩ := h.symm
  have := hF.additive
  have := hF.linear
  exact isUnitarizable_iff.2 (exists_hasUnitaryStructure F)

/-- **Uniqueness of the unitary structure.** Two unitary fusion categories that are tensor
equivalent to the same monoidal category are related by a unitary monoidal equivalence. -/
theorem exists_isUnitaryMonoidalEquivalence [MonoidalCategory X] {V : Type u₃} [Category.{v₃} V]
    [Preadditive V] [Linear ℂ V] [MonoidalCategory V] [IsFusion ℂ V] [DaggerCategory V]
    [IsCStarFusion V] (hU : IsTensorEquivalent ℂ U X) (hV : IsTensorEquivalent ℂ V X) :
    ∃ (F : U ⥤ V) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F := by
  obtain ⟨F, _, hF, _⟩ := hU.trans hV.symm
  have := hF.additive
  have := hF.linear
  obtain ⟨G, hG, _, _, _, -, -, h⟩ := exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence F
  exact ⟨G, hG, isUnitaryMonoidalEquivalence_of_isEquivalence G h⟩

/-- Daggers are the identity on objects: they invert the identifications of equal objects. -/
theorem dagger_eqToHom [DaggerCategory X] {x y : X} (h : x = y) :
    dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dagger_id _

/-- No positive `*`-structure is compatible with a monoidal structure in which the unit object is
its own square and the unit constraint there is half the identity. -/
theorem not_hasUnitaryStructure_of_leftUnitor [m : MonoidalCategory X]
    (h : 𝟙_ X ⊗ 𝟙_ X = 𝟙_ X) (hl : (λ_ (𝟙_ X)).hom = (2⁻¹ : ℂ) • eqToHom h) :
    ¬ HasUnitaryStructure X m := by
  rintro ⟨_, _, _⟩
  have h1 : dagger (λ_ (𝟙_ X)).hom ≫ (λ_ (𝟙_ X)).hom = 𝟙 _ := by
    rw [IsUnitaryFusion.dagger_leftUnitor, Iso.inv_hom_id]
  rw [hl, dagger_smul, dagger_eqToHom, Linear.smul_comp, Linear.comp_smul, eqToHom_trans,
    smul_smul, eqToHom_refl] at h1
  have h2 : algebraMap ℂ (End (𝟙_ X)) ((starRingEnd ℂ) 2⁻¹ * 2⁻¹) = algebraMap ℂ _ 1 := by
    rw [map_one, Algebra.algebraMap_eq_smul_one]
    exact h1
  have h3 := (IsTensor.unit_end (k := ℂ) (C := X)).1 h2
  rw [map_inv₀, Complex.conj_ofNat] at h3
  norm_num at h3

omit [Preadditive X] [Linear ℂ X] in
/-- The second component of a pair that is equal to `⟨y, e⟩`. -/
theorem sigma_inv {x y : X} {p : Σ z : X, x ≅ z} {e : x ≅ y} (h : p = ⟨y, e⟩) :
    p.2.inv = eqToHom (congrArg Sigma.fst h) ≫ e.inv := by
  subst h
  simp

variable (U) in
/-- **The tensor product cannot always be kept.** On every unitary fusion category there is an
isomorphic monoidal structure with which no positive `*`-structure is compatible: the product of two
unit objects is the unit object and the unit constraint there is half the identity. With it the
category is still unitarizable. -/
theorem exists_not_hasUnitaryStructure : ∃ m' : MonoidalCategory U,
    Nonempty (@Functor.Monoidal U _ m' U _ m₀ (𝟭 U)) ∧ ¬ HasUnitaryStructure U m' ∧
      @IsUnitarizable U _ _ _ m' := by
  classical
  let t : 𝟙_ U ≅ 𝟙_ U :=
    ⟨(2 : ℂ) • 𝟙 _, (2⁻¹ : ℂ) • 𝟙 _, by simp [smul_smul], by simp [smul_smul]⟩
  let σ (x y : U) : Σ z : U, x ⊗ y ≅ z :=
    if h : x = 𝟙_ U ∧ y = 𝟙_ U then
      ⟨𝟙_ U, eqToIso (congrArg₂ _ h.1 h.2) ≪≫ λ_ (𝟙_ U) ≪≫ t⟩
    else ⟨x ⊗ y, Iso.refl _⟩
  have hσ : σ (𝟙_ U) (𝟙_ U) = ⟨𝟙_ U, λ_ (𝟙_ U) ≪≫ t⟩ := by
    simp only [σ, dif_pos (And.intro (Eq.refl (𝟙_ U)) (Eq.refl (𝟙_ U)))]
    simp
  refine ⟨transfer (𝟭 U) (fun x y => (σ x y).1) (𝟙_ U) (fun x y => (σ x y).2) (Iso.refl _),
    ⟨transferMonoidal _ _ _ _ _⟩, ?_, ?_⟩
  · refine @not_hasUnitaryStructure_of_leftUnitor U _ _ _ (transfer (𝟭 U) (fun x y => (σ x y).1)
      (𝟙_ U) (fun x y => (σ x y).2) (Iso.refl _)) (congrArg Sigma.fst hσ) ?_
    refine ((𝟭 U).map_preimage _).trans ?_
    change ((σ (𝟙_ U) (𝟙_ U)).2.inv ≫ (𝟙 (𝟙_ U) ⊗ₘ 𝟙 (𝟙_ U))) ≫ (λ_ (𝟙_ U)).hom =
      (2⁻¹ : ℂ) • eqToHom (congrArg Sigma.fst hσ)
    rw [sigma_inv hσ]
    simp [t]
  · exact @isUnitarizable_of_isTensorEquivalent U _ _ _ U _ _ _ _ _ _ _ (transfer _ _ _ _ _)
      (@IsTensorEquivalent.symm ℂ _ U _ _ _ (transfer _ _ _ _ _) U _ _ _ _
        ⟨𝟭 U, transferMonoidal _ _ _ _ _, @IsTensorFunctor.of_isEquivalence ℂ _ U _ _ _
          (transfer _ _ _ _ _) U _ _ _ _ (𝟭 U) (transferMonoidal _ _ _ _ _) _ _ _, inferInstance⟩)

end Checks.UnitaryStructures
