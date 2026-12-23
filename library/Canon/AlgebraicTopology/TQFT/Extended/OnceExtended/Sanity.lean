import Canon.AlgebraicTopology.TQFT.Extended.OnceExtended
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.Morita.EndUnit

/-!
# Tests of once-extended topological field theories

The target of the examples is the Morita bicategory of algebras over a field `k`, whose category
of endomorphisms of the unit is that of `k`-vector spaces, and the extended theory is the
constant one.
-/

namespace OnceExtendedSanity

open CategoryTheory Bicategory Functor.LaxMonoidal Morita Morita.Alg2
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

universe u

variable {k : Type u} [Field k] (m : ℕ)

/-- The category of closed manifolds and bordisms, as the endomorphisms of the empty manifold. -/
abbrev Closed (m : ℕ) :=
  EndMonoidal (BordismB.BordismBicat m).monoidal.tensorUnit.unit

variable (k) in
/-- The restriction of the constant homomorphism to closed manifolds, in vector spaces. -/
abbrev constValues : Closed m ⥤ ModuleCat.{u} k :=
  OnceExtendedTFT.restriction (constHom k (BordismB.BordismBicat m)) ⋙ unitValues k

/-- The constant value is the unit. -/
def constRestrictionIso (f : Closed m) :
    (OnceExtendedTFT.restriction (constHom k (BordismB.BordismBicat m))).obj f ≅ 𝟙 (ground k) :=
  show 𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k) ≅ 𝟙 (ground k) from λ_ _ ≪≫ λ_ _

variable (k) in
/-- The trivial theory: every closed manifold has value `k` and every bordism the identity. -/
abbrev trivialTheory : Closed m ⥤ ModuleCat.{u} k :=
  (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit _)

instance : (trivialTheory k m).Monoidal :=
  Functor.constUnitMonoidalB _

/-- The constant homomorphism restricts to the trivial theory. -/
def constValuesIso : constValues k m ≅ trivialTheory k m :=
  NatIso.ofComponents
    (fun f => (endValues k).mapIso (constRestrictionIso m f) ≪≫ Iso.refl _)
    (fun {f g} η => by
      have : (OnceExtendedTFT.restriction (constHom k (BordismB.BordismBicat m))).map η ≫
          (constRestrictionIso m g).hom = (constRestrictionIso m f).hom := by
        change 𝟙 (ground k) ◁ 𝟙 (𝟙 (ground k)) ▷ 𝟙 (ground k) ≫
          ((λ_ _).hom ≫ (λ_ _).hom) = (λ_ _).hom ≫ (λ_ _).hom
        simp
      change (endValues k).map _ ≫ ((endValues k).map _ ≫ 𝟙 _) =
        ((endValues k).map _ ≫ 𝟙 _) ≫ 𝟙 _
      exact ((congrArg ((endValues k).map _ ≫ ·) (Category.comp_id _)).trans
        ((((endValues k).map_comp _ _).symm.trans (congrArg (endValues k).map this)).trans
          ((Category.comp_id _).symm.trans (Category.comp_id _).symm))))

variable {m}

/-- The marked element of a value of the constant homomorphism. -/
def constBase (f : Closed m) : (constValues k m).obj f :=
  Based.base (f := 𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k))

theorem constRestrictionIso_base (f : Closed m) :
    (constValuesIso m).hom.app f (constBase f) = (1 : k) :=
  Preserves.map_base (η := (λ_ (𝟙 (ground k) ≫ 𝟙 (ground k)) ≪≫ λ_ (𝟙 (ground k))).hom)

theorem exists_smul_constBase (f : Closed m) (x : (constValues k m).obj f) :
    ∃ a : k, a • (constBase f : (constValues k m).obj f) = x := by
  obtain ⟨a, ha⟩ := Cyclic.exists_lsmul (f := 𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k)) x
  exact ⟨a, (lsmul_eq (𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k)) a _).symm.trans ha⟩

theorem constValues_ε :
    ε (constValues k m) (1 : k) = constBase (MonoidalCategoryStruct.tensorUnit _) :=
  Preserves.map_base (η := (Iso.refl (𝟙 (ground k)) ≪≫ (λ_ (𝟙 (ground k))).symm ≪≫
    whiskerLeftIso (𝟙 (ground k)) (λ_ (𝟙 (ground k))).symm).hom)

theorem constValues_μ (f g : Closed m) :
    μ (constValues k m) f g (constBase f ⊗ₜ[k] constBase g) =
      constBase (MonoidalCategoryStruct.tensorObj f g) := by
  exact Preserves.map_base
    (η := (α_ (𝟙 (ground k)) (𝟙 (ground k) ≫ 𝟙 (ground k)) _ ≪≫
      whiskerLeftIso (𝟙 (ground k))
        (α_ (𝟙 (ground k)) (𝟙 (ground k)) (𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k)) ≪≫
          whiskerLeftIso (𝟙 (ground k)) ((α_ _ _ _).symm ≪≫
            whiskerRightIso (ρ_ (𝟙 (ground k))) (𝟙 (ground k) ≫ 𝟙 (ground k)) ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm)).hom ≫
      𝟙 (ground k) ◁ (λ_ (𝟙 (ground k))).hom ▷ 𝟙 (ground k))

/-- The identification with the trivial theory is monoidal. -/
theorem constValuesIso_isMonoidal :
    NatTrans.IsMonoidal (constValuesIso (k := k) m).hom where
  unit := ModuleCat.hom_ext (LinearMap.ext_ring
    ((congrArg ((constValuesIso m).hom.app _) constValues_ε).trans (constRestrictionIso_base _)))
  tensor f g := ModuleCat.hom_ext (TensorProduct.ext' fun x y => by
    obtain ⟨a, rfl⟩ := exists_smul_constBase f x
    obtain ⟨b, rfl⟩ := exists_smul_constBase g y
    have e : (a • constBase (k := k) f) ⊗ₜ[k] (b • constBase (k := k) g) =
        (a * b) • (constBase (k := k) f ⊗ₜ[k] constBase (k := k) g) :=
      TensorProduct.smul_tmul_smul a b _ _
    have key : (constValuesIso (k := k) m).hom.app (MonoidalCategoryStruct.tensorObj f g)
          (μ (constValues k m) f g (constBase f ⊗ₜ[k] constBase g)) =
        (id ((constValuesIso (k := k) m).hom.app f (constBase f)) : k) *
          (id ((constValuesIso (k := k) m).hom.app g (constBase g)) : k) :=
      ((congrArg ((constValuesIso (k := k) m).hom.app _) (constValues_μ f g)).trans
        (constRestrictionIso_base _)).trans
        (((one_mul (1 : k)).symm).trans (congrArg₂ (· * ·)
          (constRestrictionIso_base (k := k) f).symm (constRestrictionIso_base (k := k) g).symm))
    exact (congrArg _ e).trans (((LinearMap.map_smul _ _ _).trans
      (congrArg ((a * b) • ·) key)).trans
        (((MonoidalCategoryStruct.tensorHom ((constValuesIso (k := k) m).hom.app f)
          ((constValuesIso (k := k) m).hom.app g) ≫ μ (trivialTheory k m) f g).hom.map_smul
            (a * b) (constBase f ⊗ₜ[k] constBase g)).symm.trans (congrArg _ e).symm)))

variable (k m) in
/-- The trivial theory extends to the constant homomorphism. -/
def trivialExtension :
    OnceExtendedTFT (C := symMonBicat.{u} k) (unitValues k) (trivialTheory k m) where
  toHomomorphism := constHom k (BordismB.BordismBicat m)
  restrictionIso := constValuesIso m
  restrictionIso_isMonoidal := constValuesIso_isMonoidal
  isEquivalence := endValues_isEquivalence k
  map_endSwap := ⟨unitorsIso k, endValues_map_endSwap k⟩
  map_twist {_ _} _ _ :=
    ModuleCat.hom_ext (TensorProduct.ext' fun (a : k) (b : k) => mul_comm a b)

/-- A closed manifold `f` is sent to `ι ≫ E f ≫ ι⁻¹`. -/
theorem restriction_obj {C : SymMonBicat} (E : SymmetricMonoidalHomomorphism
    (BordismB.BordismBicat m) C) (f : Closed m) :
    (OnceExtendedTFT.restriction E).obj f = E.ι.hom ≫ E.map f ≫ E.ι.inv :=
  rfl

/-- A bordism `η` is sent to `ι ◁ E η ▷ ι⁻¹`. -/
theorem restriction_map {C : SymMonBicat} (E : SymmetricMonoidalHomomorphism
    (BordismB.BordismBicat m) C) {f g : Closed m} (η : f ⟶ g) :
    (OnceExtendedTFT.restriction E).map η = E.ι.hom ◁ E.map₂ η ▷ E.ι.inv :=
  rfl

/-- In the Morita bicategory the interchange of two endomorphisms of the unit carries `x ⊗ y` to
`y ⊗ x`. -/
theorem endSwap_tmul (f g : ground k ⟶ ground k) (x : f.carrier) (y : g.carrier) :
    ((tensorUnit k).endSwap (unitorsIso k) f g).hom (Bimodule.tmul f.str g.str x y) =
      Bimodule.tmul g.str f.str y x :=
  let : Based f := ⟨x⟩
  let : Based g := ⟨y⟩
  (preserves_endSwap k f g).map_base

/-- The identification carries the vacuum of the restriction to the vacuum of `Z`. -/
theorem restrictionIso_unit {k : Type u} [Field k] {m : ℕ} {C : SymMonBicat}
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k) [Φ.Monoidal]
    (Z : Closed m ⥤ ModuleCat.{u} k)
    [Z.Monoidal] (T : OnceExtendedTFT Φ Z) :
    ε (OnceExtendedTFT.restriction T.toHomomorphism ⋙ Φ) ≫ T.restrictionIso.hom.app _ = ε Z :=
  T.restrictionIso_isMonoidal.unit

/-- No theory has an extension with respect to a functor to vector spaces that is not faithful. -/
theorem isEmpty_of_not_faithful {k : Type u} [Field k] {m : ℕ} {C : SymMonBicat}
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k) [Φ.Monoidal]
    (Z : Closed m ⥤ ModuleCat.{u} k)
    [Z.Monoidal] (hΦ : ¬ Φ.Faithful) : IsEmpty (OnceExtendedTFT Φ Z) :=
  ⟨fun T => hΦ (have := T.isEquivalence; inferInstance)⟩

/-- The constant functor at `k` is not faithful on the endomorphisms of the unit. -/
theorem not_faithful_const :
    ¬ ((Functor.const (EndMonoidal (symMonBicat.{u} k).monoidal.tensorUnit.unit)).obj
        (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} k))).Faithful := fun _ => by
  have h : BimoduleCat.Hom.mk' (M := 𝟙 (ground k)) (N := 𝟙 (ground k)) LinearMap.id
      (Bimodule.IsHom.id _) =
      BimoduleCat.Hom.mk' 0 ⟨fun _ _ => by simp, fun _ _ => by simp⟩ :=
    ((Functor.const (EndMonoidal (symMonBicat.{u} k).monoidal.tensorUnit.unit)).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} k))).map_injective rfl
  exact one_ne_zero (α := k) (LinearMap.congr_fun (congrArg Subtype.val h) (1 : k))

/-- With the constant functor in place of an equivalence the trivial theory has no extension. -/
theorem isEmpty_constant :
    letI := Functor.constUnitMonoidalB (D := ModuleCat.{u} k)
      (EndMonoidal (symMonBicat.{u} k).monoidal.tensorUnit.unit)
    IsEmpty (OnceExtendedTFT (C := symMonBicat.{u} k)
      ((Functor.const (EndMonoidal (symMonBicat.{u} k).monoidal.tensorUnit.unit)).obj
        (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} k))) (trivialTheory k m)) :=
  letI := Functor.constUnitMonoidalB (D := ModuleCat.{u} k)
    (EndMonoidal (symMonBicat.{u} k).monoidal.tensorUnit.unit)
  isEmpty_of_not_faithful _ _ not_faithful_const

/-- Only theories with one-dimensional values extend to the constant homomorphism. -/
theorem nonempty_iso_unit_of_constHom
    (Z : Closed m ⥤ ModuleCat.{u} k) [Z.Monoidal]
    (T : OnceExtendedTFT (C := symMonBicat.{u} k) (unitValues k) Z)
    (h : T.toHomomorphism = constHom k (BordismB.BordismBicat m)) (f : Closed m) :
    Nonempty (Z.obj f ≅ MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} k)) := by
  obtain ⟨E, e, _, _, _, _⟩ := T
  cases h
  exact ⟨(e.app f).symm ≪≫ (constValuesIso m).app f⟩

/-- Two unextended theories with extensions by the same homomorphism are isomorphic as monoidal
functors. -/
theorem exists_monoidal_iso {C : SymMonBicat}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k} [Φ.Monoidal]
    {Z Z' : Closed m ⥤ ModuleCat.{u} k} [Z.Monoidal] [Z'.Monoidal]
    (T : OnceExtendedTFT Φ Z) (T' : OnceExtendedTFT Φ Z')
    (h : T.toHomomorphism = T'.toHomomorphism) :
    ∃ e : Z ≅ Z', NatTrans.IsMonoidal e.hom := by
  obtain ⟨E, e, he, _, _, _⟩ := T
  obtain ⟨E', e', he', _, _, _⟩ := T'
  cases h
  refine ⟨e.symm ≪≫ e', ?_⟩
  have : NatTrans.IsMonoidal e.inv := inferInstance
  exact inferInstanceAs (NatTrans.IsMonoidal (e.inv ≫ e'.hom))

/-- Exchanging two closed manifolds twice has the identity as value. -/
theorem map_twist_comp_map_twist {C : SymMonBicat}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k} [Φ.Monoidal]
    {Z : Closed m ⥤ ModuleCat.{u} k} [Z.Monoidal] (T : OnceExtendedTFT Φ Z)
    {f g : Closed m}
    (η : MonoidalCategoryStruct.tensorObj f g ⟶ MonoidalCategoryStruct.tensorObj g f)
    (θ : MonoidalCategoryStruct.tensorObj g f ⟶ MonoidalCategoryStruct.tensorObj f g)
    (hη : Oriented.CobBicat.IsTwist η) (hθ : Oriented.CobBicat.IsTwist θ) :
    Z.map η ≫ Z.map θ = 𝟙 _ := by
  rw [← cancel_epi (μ Z f g), ← Category.assoc, T.map_twist η hη, Category.assoc, T.map_twist θ hθ,
    ← Category.assoc]
  simp

end

end OnceExtendedSanity
