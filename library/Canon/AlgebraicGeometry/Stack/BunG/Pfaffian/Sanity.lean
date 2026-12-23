import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace CategoryTheory.MonoidalCategory.Sanity

/-- `(c • 𝟙) ⊗ (d • 𝟙) = (c d) • 𝟙` for modules. -/
theorem smul_id_tensor_smul_id {R : Type} [CommRing R] (X Y : ModuleCat.{0} R) (c d : R) :
    (c • 𝟙 X) ⊗ₘ (d • 𝟙 Y) = (c * d) • 𝟙 (X ⊗ Y) := by
  rw [tensorHom_def]; simp [smul_smul, mul_comm]

/-- `(c • 𝟙)^{⊗ n} = cⁿ • 𝟙`. -/
theorem tensorPowMap_smul_id {R : Type} [CommRing R] (X : ModuleCat.{0} R) (c : R) (n : ℕ) :
    leftTensorPowMap (c • 𝟙 X) n = c ^ n • 𝟙 _ := by
  induction n with
  | zero => simp [leftTensorPowMap]
  | succ n ih =>
    show leftTensorPowMap _ n ⊗ₘ _ = _
    rw [ih, smul_id_tensor_smul_id, ← pow_succ]
    all_goals rfl

/-- The scalar automorphism `c • 𝟙` with inverse `d • 𝟙`. -/
def smulIso {R : Type} [CommRing R] (X : ModuleCat.{0} R) (c d : R) (h : c * d = 1) : X ≅ X where
  hom := c • 𝟙 X
  inv := d • 𝟙 X
  hom_inv_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, h, one_smul]
  inv_hom_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm, h, one_smul]

/-- The forward map of `smulIso` is `c • 𝟙`. -/
theorem smulIso_hom {R : Type} [CommRing R] (X : ModuleCat.{0} R) (c d : R) (h : c * d = 1) :
    (smulIso X c d h).hom = c • 𝟙 X := rfl

/-- `𝟙^{⊗ n} ≅ 𝟙`. -/
def powUnitIso :
    (n : ℕ) → (leftTensorPow (𝟙_ (ModuleCat.{0} ℚ)) n ≅ 𝟙_ (ModuleCat.{0} ℚ))
  | 0 => Iso.refl (𝟙_ (ModuleCat.{0} ℚ))
  | n + 1 => whiskerRightIso (powUnitIso n) _ ≪≫ λ_ _

/-- On a module isomorphic to `ℚ`, `c • 𝟙 = 𝟙` forces `c = 1`. -/
theorem eq_one_of_smul_id {Y : ModuleCat.{0} ℚ} (e : Y ≅ 𝟙_ (ModuleCat.{0} ℚ)) {c : ℚ}
    (h : c • 𝟙 Y = 𝟙 Y) : c = 1 := by
  have h' := congrArg (fun g => (e.inv ≫ g ≫ e.hom).hom (1 : ℚ)) h
  simpa using h'

/-- `-1` is an automorphism of the square root `(O, λ)` of `O`: `(-1)² = 1`.
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
theorem exists_squareRoot_hom_neg_one :
    ∃ f : (SquareRoot.unit : SquareRoot (𝟙_ (ModuleCat.{0} ℚ))) ⟶ SquareRoot.unit,
      (SquareRoot.Hom.iso f).hom = (-1 : ℚ) • 𝟙 _ :=
  ⟨SquareRoot.Hom.mk (smulIso _ (-1) (-1) (by norm_num)) (by
    rw [smulIso_hom, smul_id_tensor_smul_id, Linear.smul_comp, Category.id_comp]
    norm_num), rfl⟩

/-- `2` is not an automorphism of the square root `(O, λ)` of `O`: `2² ≠ 1`.
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
theorem not_exists_squareRoot_hom_two :
    ¬ ∃ f : (SquareRoot.unit : SquareRoot (𝟙_ (ModuleCat.{0} ℚ))) ⟶ SquareRoot.unit,
      (SquareRoot.Hom.iso f).hom = (2 : ℚ) • 𝟙 _ := by
  rintro ⟨f, hf⟩
  have h := SquareRoot.Hom.comm f
  rw [hf, smul_id_tensor_smul_id, Linear.smul_comp, Category.id_comp] at h
  have h2 : ((2 : ℚ) * 2) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 𝟙 _ := by
    have := congrArg ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ ·) h
    simp only [SquareRoot.unit] at this
    erw [Linear.comp_smul, Iso.inv_hom_id] at this
    exact this
  have := eq_one_of_smul_id (Iso.refl _) h2
  norm_num at this

/-- The automorphism `−𝟙` of an `O_X`-module. -/
noncomputable def negIso {X : Scheme.{u}} (M : X.Modules) : M ≅ M where
  hom := -𝟙 M
  inv := -𝟙 M
  hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
  inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]

/-- `(−𝟙) ⊗ (−𝟙) = 𝟙` for modules. -/
theorem neg_id_tensor_neg_id {S : Type u} [CommRing S] (A B : ModuleCat.{u} S) :
    (-𝟙 A) ⊗ₘ (-𝟙 B) = 𝟙 (A ⊗ B) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_neg, ModuleCat.hom_id,
    LinearMap.neg_apply, LinearMap.id_coe, id_eq, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
    neg_neg]

/-- `−𝟙` is an automorphism of every theta characteristic `(L, ι)` of every `X → Spec R`:
`(−1) ⊗ (−1) = 1` after sheafifying.
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
theorem exists_thetaCharacteristic_hom_neg_one {X : Scheme.{u}} {R : CommRingCat.{u}}
    {p : X ⟶ Spec R} (θ : Scheme.ThetaCharacteristic p) :
    ∃ f : θ ⟶ θ, (Scheme.ThetaCharacteristic.Hom.iso f).hom = -𝟙 θ.root := by
  refine ⟨⟨negIso θ.root, ?_⟩, rfl⟩
  have h : MonoidalCategory.tensorHom (C := PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      (SheafOfModules.Hom.val (negIso θ.root).hom) (SheafOfModules.Hom.val (negIso θ.root).hom) =
        𝟙 _ := by
    ext1 U
    have hv : (-𝟙 θ.root).val = -𝟙 θ.root.val := rfl
    erw [PresheafOfModules.tensorHom_app, hv, PresheafOfModules.neg_app, PresheafOfModules.id_app]
    exact neg_id_tensor_neg_id _ _
  rw [h]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The distinguished object `(O, 1, ρ)` of `μ∞tors^θ` for trivialised `K = O`.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
def trivialRoot (R : Type) [CommRing R] : TorsionSquareRoot (𝟙_ (ModuleCat.{0} R)) :=
  ⟨𝟙_ _, 1, Nat.one_pos, ρ_ (leftTensorPow (𝟙_ (ModuleCat.{0} R)) 1)⟩

/-- Over `𝔽₅`, `2` (of order `4`, `2² ≠ 1`) is an automorphism of `(O, 1, ρ)`: automorphisms are
`μ∞`, compatible only at even levels, not at level `1`.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
theorem exists_torsionSquareRoot_aut_two :
    ∃ f : trivialRoot (ZMod 5) ⟶ trivialRoot (ZMod 5),
      (TorsionSquareRoot.Hom.iso f).hom = (2 : ZMod 5) • 𝟙 _ :=
  ⟨TorsionSquareRoot.Hom.mk (smulIso _ 2 3 (by decide)) ⟨2, by norm_num, fun N hx hy hN => by
    obtain ⟨j, rfl⟩ := hN
    have h4 : (2 : ZMod 5) ^ (2 * (2 * j)) = 1 := by
      rw [← mul_assoc, pow_mul, show (2 : ZMod 5) ^ (2 * 2) = 1 by decide, one_pow]
    rw [smulIso_hom, tensorPowMap_smul_id, h4, one_smul, Category.id_comp]⟩, rfl⟩

/-- Over `ℚ`, `2` (not a root of unity) is not an automorphism of `(O, 1, ρ)`.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
theorem not_exists_torsionSquareRoot_aut_two :
    ¬ ∃ f : trivialRoot ℚ ⟶ trivialRoot ℚ,
      (TorsionSquareRoot.Hom.iso f).hom = (2 : ℚ) • 𝟙 _ := by
  rintro ⟨f, hf⟩
  obtain ⟨m, hm, hc⟩ := TorsionSquareRoot.Hom.compat f
  have h := hc m (one_dvd m) (one_dvd m) dvd_rfl
  rw [hf, tensorPowMap_smul_id, Linear.smul_comp, Category.id_comp] at h
  have h' : (2 : ℚ) ^ (2 * m) • 𝟙 (leftTensorPow (𝟙_ (ModuleCat.{0} ℚ)) m) = 𝟙 _ := by
    have := congrArg (((trivialRoot ℚ).levelIso m (one_dvd m)).inv ≫ ·) h
    simpa using this
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega : 2 * m ≠ 0)).ne'
    (eq_one_of_smul_id (powUnitIso m) h')

end CategoryTheory.MonoidalCategory.Sanity

namespace CategoryTheory.TorsorTwist.Sanity

/-- The classes of `Z`-torsors, `Z = ℤ/3`. -/
abbrev G := Multiplicative (ZMod 3)

/-- The generator. -/
def g : G := Multiplicative.ofAdd 1

/-- Classes of two theta characteristics, `c(L₂)/c(L₁) = α(L₂/L₁)`. -/
def c : Bool → G
  | true => 1
  | false => g

/-- Translation `E ↦ E a`. -/
def transl (a : G) : Discrete G ⥤ Discrete G := Discrete.functor fun b => Discrete.mk (b * a)

/-- The twist `E ↦ E · c(L₂) c(L₁)⁻¹` on `Discrete G`. -/
def twist : TorsorTwist (Discrete G) Bool where
  tw L₁ L₂ := transl (c L₂ * (c L₁)⁻¹)
  mul L₁ L₂ L₃ := Discrete.natIso fun b => eqToIso (by simp [transl]; group)
  one L := Discrete.natIso fun b => eqToIso (by simp [transl])
  mul_assoc _ _ _ _ _ := Subsingleton.elim _ _
  one_mul _ _ _ := Subsingleton.elim _ _
  mul_one _ _ _ := Subsingleton.elim _ _

/-- `Mor(g.L₁, 1.L₂) ≠ ∅` when `α(L₂/L₁) = g`: `g = 1 · g`.
Catalogue: rt-def-groupoid-z-tors-theta-theta-twisted-z-torsors. -/
theorem nonempty_hom : Nonempty ((⟨⟨g⟩, true⟩ : twist.Obj) ⟶ ⟨⟨1⟩, false⟩) :=
  ⟨(eqToHom (show (⟨g⟩ : Discrete G) = ⟨1 * (g * 1⁻¹)⟩ by simp) :
    (⟨g⟩ : Discrete G) ⟶ _)⟩

/-- `Mor(1.L₁, g.L₂) = ∅` when `α(L₂/L₁) = g`: `1 ≠ g · g`.
Catalogue: rt-def-groupoid-z-tors-theta-theta-twisted-z-torsors. -/
theorem isEmpty_hom : IsEmpty ((⟨⟨1⟩, true⟩ : twist.Obj) ⟶ ⟨⟨g⟩, false⟩) := by
  refine ⟨fun f => ?_⟩
  have h : (1 : G) = g * (g * 1⁻¹) :=
    Discrete.eq_of_hom (X := ⟨1⟩) (Y := ⟨g * (g * 1⁻¹)⟩) f
  revert h; decide

section CoGrothendieck

open Bicategory Pseudofunctor.CoGrothendieck

variable {B : Type*} [Category B] {Θ : Type*} (T : TorsorTwist B Θ)

/-- The twist data as a pseudofunctor `LocallyDiscrete (Codiscrete Θ)ᵒᵖ ⥤ᵖ Cat` with
constant value `B`, sending `L₁ ⟶ L₂` to `tw L₁ L₂`, with `mapComp` and `mapId` from `mul` and
`one`. -/
def pseudofunctor : LocallyDiscrete (Codiscrete Θ)ᵒᵖ ⥤ᵖ Cat :=
  LocallyDiscrete.mkPseudofunctor (fun _ => Cat.of B)
    (fun {a b} _ => (T.tw b.unop.as a.unop.as).toCatHom)
    (fun a => Cat.Hom.isoMk (T.one a.unop.as).symm)
    (fun {a b c} _ _ => Cat.Hom.isoMk (T.mul c.unop.as b.unop.as a.unop.as).symm)
    (fun {a b c d} _ _ _ => by
      ext (E : B)
      change (T.mul _ _ _).inv.app E ≫ (T.tw _ _).map ((T.mul _ _ _).inv.app E) ≫ 𝟙 _ ≫
        (T.mul _ _ _).hom.app ((T.tw _ _).obj E) ≫ (T.mul _ _ _).hom.app E = 𝟙 _
      rw [Category.id_comp, ← T.mul_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
        Functor.map_id, Category.id_comp, Iso.inv_hom_id_app])
    (fun {a b} _ => by
      ext (E : B)
      change (T.mul _ _ _).inv.app E ≫ (T.tw _ _).map ((T.one _).inv.app E) ≫ 𝟙 _ = 𝟙 _
      have h : (T.tw b.unop.as a.unop.as).map ((T.one a.unop.as).inv.app E) =
          (T.mul _ _ _).hom.app E :=
        Iso.inv_ext (f := (T.tw _ _).mapIso ((T.one _).app E)) (T.mul_one _ _ E)
      rw [Category.comp_id, h, Iso.inv_hom_id_app])
    (fun {a b} _ => by
      ext (E : B)
      change (T.mul _ _ _).inv.app E ≫ (T.one _).inv.app ((T.tw _ _).obj E) ≫ 𝟙 _ = 𝟙 _
      have h : (T.one b.unop.as).inv.app ((T.tw b.unop.as a.unop.as).obj E) =
          (T.mul _ _ _).hom.app E :=
        Iso.inv_ext (f := (T.one _).app _) (T.one_mul _ _ E)
      rw [Category.comp_id, h, Iso.inv_hom_id_app])

/-- `E.L ↦ (L, E)`, a morphism `f : E₁ ⟶ E₂ · α(L₂/L₁)` going to `((), f)`. -/
def toCoGrothendieck : T.Obj ⥤ ∫ᶜ pseudofunctor T where
  obj x := ⟨⟨x.theta⟩, x.tors⟩
  map f := ⟨(), f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `toCoGrothendieck` is full, faithful and essentially surjective. -/
instance isEquivalence_toCoGrothendieck : (toCoGrothendieck T).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2⟩
  full := ⟨fun g => ⟨g.fiber, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.fiber, X.base.as⟩, ⟨Iso.refl _⟩⟩⟩

/-- `Z tors^θ` is Mathlib's CoGrothendieck construction: for every twist datum `T`,
`T.Obj ≌ ∫ᶜ F` for the pseudofunctor `F : LocallyDiscrete (Codiscrete Θ)ᵒᵖ ⥤ᵖ Cat` of `T`.
Catalogue: rt-def-groupoid-z-tors-theta-theta-twisted-z-torsors. -/
theorem nonempty_equiv_coGrothendieck : Nonempty (T.Obj ≌ ∫ᶜ pseudofunctor T) :=
  ⟨(toCoGrothendieck T).asEquivalence⟩

end CoGrothendieck

end CategoryTheory.TorsorTwist.Sanity
