import Canon.Algebra.Homology.DerivedCategory.Ext
import Canon.RepresentationTheory.GeometricLanglands.HalfForm
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u

open CategoryTheory

namespace CategoryTheory

/-- Deligne's Picard category `P(K•)` of `d : K⁻¹ → K⁰`: objects `K⁰`, morphisms `k → k'` the
`κ ∈ K⁻¹` with `d(κ) k = k'` (`π₀ = coker d`, `Aut = ker d`), tensor product by multiplication.
It is Canon's `PicardCategory (MonoidHom.toAdditive d)` written multiplicatively
(`PicardFunctorSanity.delignePicardCategoryEquiv`). In BD, `P(K_S•) ≃ Π∨tors(X)` for the
coboundary `(Π∨)^S → H¹_c(X∖S, Π∨)` and `P(L_S•) ≃ Π(1)gerbes(X)` for
`Res_S : H¹(X∖S, Π(1)) → Π^S`; these identifications are not formalised.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
@[ext]
structure DelignePicardCategory {K₁ K₀ : Type*} [CommGroup K₁] [CommGroup K₀]
    (d : K₁ →* K₀) where
  /-- The object `k ∈ K⁰`. -/
  as : K₀

namespace DelignePicardCategory

variable {K₁ K₀ : Type*} [CommGroup K₁] [CommGroup K₀] (d : K₁ →* K₀)

/-- `Hom(k, k') = {κ ∈ K⁻¹ | d(κ) k = k'}`, composed by multiplication in `K⁻¹`.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
instance instGroupoid : Groupoid (DelignePicardCategory d) where
  Hom a b := {κ : K₁ // d κ * a.as = b.as}
  id a := ⟨1, by rw [map_one, one_mul]⟩
  comp f g := ⟨g.1 * f.1, by rw [map_mul, mul_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv f := ⟨f.1⁻¹, by rw [map_inv, inv_mul_eq_iff_eq_mul]; exact f.2.symm⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

variable {d}

/-- Morphisms of `P(K•)` are equal when their elements `κ ∈ K⁻¹` are.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
@[ext]
lemma hom_ext {a b : DelignePicardCategory d} {f g : a ⟶ b}
    (h : (f : {κ : K₁ // d κ * a.as = b.as}).1 = (g : {κ : K₁ // d κ * a.as = b.as}).1) :
    f = g :=
  Subtype.ext h

/-- The identity of `k` in `P(K•)` is `κ = 1`.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
@[simp]
lemma id_val (a : DelignePicardCategory d) : (𝟙 a : {κ : K₁ // d κ * a.as = a.as}).1 = 1 := rfl

/-- Composition in `P(K•)` is multiplication in `K⁻¹`.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
@[simp]
lemma comp_val {a b c : DelignePicardCategory d} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : {κ : K₁ // d κ * a.as = c.as}).1 =
      (g : {κ : K₁ // d κ * b.as = c.as}).1 * (f : {κ : K₁ // d κ * a.as = b.as}).1 := rfl

variable (d)

/-- The Picard structure of `P(K•)`: `k ⊗ k' = k k'` and `κ ⊗ κ' = κ κ'`, with identity
(`κ = 1`) associativity and unit constraints.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
instance instMonoidalCategory : MonoidalCategory (DelignePicardCategory d) where
  tensorObj a b := ⟨a.as * b.as⟩
  whiskerLeft a {b b'} f := ⟨f.1, show d f.1 * (a.as * b.as) = a.as * b'.as by
    rw [mul_left_comm, f.2]⟩
  whiskerRight {a a'} f b := ⟨f.1, show d f.1 * (a.as * b.as) = a'.as * b.as by
    rw [← mul_assoc, f.2]⟩
  tensorHom {a a' b b'} f g := ⟨f.1 * g.1, show d (f.1 * g.1) * (a.as * b.as) = a'.as * b'.as by
    rw [map_mul, mul_mul_mul_comm, f.2, g.2]⟩
  tensorUnit := ⟨1⟩
  associator a b c :=
    { hom := ⟨1, show d 1 * (a.as * b.as * c.as) = a.as * (b.as * c.as) by
        rw [map_one, one_mul, mul_assoc]⟩
      inv := ⟨1, show d 1 * (a.as * (b.as * c.as)) = a.as * b.as * c.as by
        rw [map_one, one_mul, mul_assoc]⟩
      hom_inv_id := Subtype.ext (mul_one 1)
      inv_hom_id := Subtype.ext (mul_one 1) }
  leftUnitor a :=
    { hom := ⟨1, show d 1 * (1 * a.as) = a.as by rw [map_one, one_mul, one_mul]⟩
      inv := ⟨1, show d 1 * a.as = 1 * a.as by rw [map_one]⟩
      hom_inv_id := Subtype.ext (mul_one 1)
      inv_hom_id := Subtype.ext (mul_one 1) }
  rightUnitor a :=
    { hom := ⟨1, show d 1 * (a.as * 1) = a.as by rw [map_one, one_mul, mul_one]⟩
      inv := ⟨1, show d 1 * a.as = a.as * 1 by rw [map_one, one_mul, mul_one]⟩
      hom_inv_id := Subtype.ext (mul_one 1)
      inv_hom_id := Subtype.ext (mul_one 1) }
  tensorHom_def f g := Subtype.ext (mul_comm _ _)
  id_tensorHom_id _ _ := Subtype.ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (mul_mul_mul_comm _ _ _ _).symm
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := Subtype.ext (by simp only [comp_val, one_mul, mul_one, mul_assoc])
  leftUnitor_naturality _ := Subtype.ext (by simp only [comp_val, one_mul, mul_one])
  rightUnitor_naturality _ := Subtype.ext (by simp only [comp_val, one_mul, mul_one])
  pentagon _ _ _ _ := Subtype.ext (by simp only [comp_val, mul_one])
  triangle _ _ := Subtype.ext (by simp only [comp_val, mul_one])

/-- `P(K•)` is symmetric: the commutativity constraint `k k' = k' k` is the identity `κ = 1`.
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
instance instSymmetricCategory : SymmetricCategory (DelignePicardCategory d) where
  braiding a b :=
    { hom := ⟨1, show d 1 * (a.as * b.as) = b.as * a.as by rw [map_one, one_mul, mul_comm]⟩
      inv := ⟨1, show d 1 * (b.as * a.as) = a.as * b.as by rw [map_one, one_mul, mul_comm]⟩
      hom_inv_id := Subtype.ext (mul_one 1)
      inv_hom_id := Subtype.ext (mul_one 1) }
  braiding_naturality_right _ _ _ _ := Subtype.ext (by simp only [comp_val, one_mul, mul_one]; rfl)
  braiding_naturality_left _ _ := Subtype.ext (by simp only [comp_val, one_mul, mul_one]; rfl)
  hexagon_forward _ _ _ := Subtype.ext rfl
  hexagon_reverse _ _ _ := Subtype.ext rfl
  symmetry _ _ := Subtype.ext (mul_one 1)

end DelignePicardCategory

open MonoidalCategory

/-- An `A`-torsor `C` over a monoidal category `A`, presented on its objects `Θ`: an action
`a · c`, the differences `c₂/c₁ ∈ A` with `(a · c)/c ≅ a`, and the cocycle isomorphisms
`(c₃/c₂) ⊗ (c₂/c₁) ≅ c₃/c₁`, `𝟙 ≅ c/c`, associative and unital. `C` is non-empty (BD: for some
`c`, `a ↦ a · c` is an equivalence), so `Θ = ∅` is not a torsor.
See more: beilinson-drinfeld-hitchin, §3.4.6, unnumbered.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
structure PicardTorsor (A : Type*) [Category A] [MonoidalCategory A] (Θ : Type*) where
  /-- `C` is non-empty. -/
  nonempty : Nonempty Θ
  /-- The action `a · c`. -/
  act : A → Θ → Θ
  /-- The difference `c₂/c₁ ∈ A`. -/
  diff : Θ → Θ → A
  /-- `(a · c)/c ≅ a`. -/
  diffAct (a : A) (c : Θ) : diff c (act a c) ≅ a
  /-- `(c₃/c₂) ⊗ (c₂/c₁) ≅ c₃/c₁`. -/
  cocycle (c₁ c₂ c₃ : Θ) : diff c₂ c₃ ⊗ diff c₁ c₂ ≅ diff c₁ c₃
  /-- `𝟙 ≅ c/c`. -/
  unit (c : Θ) : 𝟙_ A ≅ diff c c
  cocycle_assoc (c₁ c₂ c₃ c₄ : Θ) :
    (cocycle c₂ c₃ c₄).hom ▷ diff c₁ c₂ ≫ (cocycle c₁ c₂ c₄).hom =
      (α_ _ _ _).hom ≫ diff c₃ c₄ ◁ (cocycle c₁ c₂ c₃).hom ≫ (cocycle c₁ c₃ c₄).hom
  unit_left (c₁ c₂ : Θ) : (unit c₂).hom ▷ diff c₁ c₂ ≫ (cocycle c₁ c₂ c₂).hom = (λ_ _).hom
  unit_right (c₁ c₂ : Θ) : diff c₁ c₂ ◁ (unit c₁).hom ≫ (cocycle c₁ c₁ c₂).hom = (ρ_ _).hom

/-- The torsor `B ·_A C` induced from an `A`-torsor `C` along a Picard functor `F : A ⥤ B`:
`Mor(b₁.c₁, b₂.c₂) = Mor(b₁, b₂ ⊗ F(c₂/c₁))`, `B ·_A C = (TorsorTwist.induced F ε hl hr C).Obj`;
the twists compose through `F`'s `μIso` and `C`'s cocycle. The unit `ε : 𝟙 ≅ F(𝟙)` of `F`
(automatic between Picard categories) is an input with its unit laws. BD's model case
`A = μ₂tors(X)`, `B = Ztors(X)`, `C = ω^{1/2}(X)`, `B ·_A C = Z tors^θ(X)` is not formalised.
See more: beilinson-drinfeld-hitchin, §3.4.6, unnumbered.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
def TorsorTwist.induced {A B : Type*} [Category A] [MonoidalCategory A] [SymmetricCategory A]
    [Category B] [MonoidalCategory B] [SymmetricCategory B] (F : PicardFunctor A B)
    (ε : 𝟙_ B ≅ F.obj (𝟙_ A))
    (hl : ∀ a, ε.hom ▷ F.obj a ≫ (F.μIso _ a).hom ≫ F.map (λ_ a).hom = (λ_ (F.obj a)).hom)
    (hr : ∀ a, F.obj a ◁ ε.hom ≫ (F.μIso a _).hom ≫ F.map (ρ_ a).hom = (ρ_ (F.obj a)).hom)
    {Θ : Type*} (C : PicardTorsor A Θ) : TorsorTwist B Θ where
  tw c₁ c₂ := tensorRight (F.obj (C.diff c₁ c₂))
  mul c₁ c₂ c₃ := NatIso.ofComponents (fun E => α_ E _ _ ≪≫
      whiskerLeftIso E (F.μIso _ _ ≪≫ F.mapIso (C.cocycle c₁ c₂ c₃))) fun f => by
    simp only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, Iso.trans_hom,
      whiskerLeftIso_hom, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
  one c := NatIso.ofComponents
    (fun E => (ρ_ E).symm ≪≫ whiskerLeftIso E (ε ≪≫ F.mapIso (C.unit c))) fun f => by
      simp only [Functor.id_obj, Functor.id_map, Functor.flip_obj_map, curriedTensor_map_app,
        Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
      erw [rightUnitor_inv_naturality_assoc]
      rw [← whisker_exchange]
  mul_assoc c₁ c₂ c₃ c₄ E := by
    have key : ((F.μIso _ _).hom ≫ F.map (C.cocycle c₂ c₃ c₄).hom) ▷ F.obj (C.diff c₁ c₂) ≫
        (F.μIso _ _).hom ≫ F.map (C.cocycle c₁ c₂ c₄).hom =
        (α_ _ _ _).hom ≫ F.obj (C.diff c₃ c₄) ◁ ((F.μIso _ _).hom ≫
          F.map (C.cocycle c₁ c₂ c₃).hom) ≫ (F.μIso _ _).hom ≫
            F.map (C.cocycle c₁ c₃ c₄).hom := by
      rw [comp_whiskerRight, Category.assoc, ← Category.assoc (F.map _ ▷ _),
        F.μIso_hom_natural_left, Category.assoc, ← F.map_comp, C.cocycle_assoc,
        F.map_comp, F.map_comp, ← Category.assoc (F.μIso _ _).hom, ← Category.assoc,
        F.associativity, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
        Category.assoc, ← Category.assoc (F.μIso _ _).hom (F.map _),
        ← F.μIso_hom_natural_right, Category.assoc]
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, curriedTensor_obj_obj,
      curriedTensor_map_app, NatIso.ofComponents_hom_app, Iso.trans_hom,
      whiskerLeftIso_hom, Functor.mapIso_hom]
    refine (?_ : _ = (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫ E ◁ (((F.μIso _ _).hom ≫
      F.map (C.cocycle c₂ c₃ c₄).hom) ▷ F.obj (C.diff c₁ c₂) ≫ (F.μIso _ _).hom ≫
        F.map (C.cocycle c₁ c₂ c₄).hom)).trans ?_
    · monoidal
    · rw [key]; monoidal
  one_mul c₁ c₂ E := by
    have key : F.obj (C.diff c₁ c₂) ◁ (ε.hom ≫ F.map (C.unit c₁).hom) ≫ (F.μIso _ _).hom ≫
        F.map (C.cocycle c₁ c₁ c₂).hom = (ρ_ _).hom := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (_ ◁ F.map _),
        F.μIso_hom_natural_right, Category.assoc, ← F.map_comp, C.unit_right, hr]
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Functor.mapIso_hom]
    refine (?_ : _ = (ρ_ _).inv ≫ (α_ _ _ _).hom ≫ E ◁ (F.obj (C.diff c₁ c₂) ◁
      (ε.hom ≫ F.map (C.unit c₁).hom) ≫ (F.μIso _ _).hom ≫
        F.map (C.cocycle c₁ c₁ c₂).hom)).trans ?_
    · monoidal
    · rw [key]; monoidal
  mul_one c₁ c₂ E := by
    have key : (ε.hom ≫ F.map (C.unit c₂).hom) ▷ F.obj (C.diff c₁ c₂) ≫ (F.μIso _ _).hom ≫
        F.map (C.cocycle c₁ c₂ c₂).hom = (λ_ _).hom := by
      rw [comp_whiskerRight, Category.assoc, ← Category.assoc (F.map _ ▷ _),
        F.μIso_hom_natural_left, Category.assoc, ← F.map_comp, C.unit_left, hl]
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, curriedTensor_obj_obj,
      curriedTensor_map_app, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, Functor.mapIso_hom]
    refine (?_ : _ = (ρ_ E).inv ▷ _ ≫ (α_ _ _ _).hom ≫ E ◁ ((ε.hom ≫ F.map (C.unit c₂).hom) ▷
      F.obj (C.diff c₁ c₂) ≫ (F.μIso _ _).hom ≫ F.map (C.cocycle c₁ c₂ c₂).hom)).trans ?_
    · monoidal
    · rw [key]; monoidal

/-- The gerbe `F̃` of `Ẽ`-liftings of a `G`-torsor `F` along `π : Ẽ → G` (band `ker π = Π(1)`), on
an object where `F` is a `G`-set: `Ẽ`-torsors `F̃` with a `π`-equivariant map `F̃ → F`, and maps
over `F`; its class `c(F)` is `GroupoidTorsor.Residue.liftingClass`.
See more: beilinson-drinfeld-hitchin, §4.1.2, unnumbered.
Catalogue: rt-con-gerbe-f-g-liftings-g-bundle-f-class-c. -/
abbrev Action.LiftingGerbe {E G : Type u} [Group E] [Group G] (π : E →* G)
    (F : Action (Type u) G) : Type _ :=
  ObjectProperty.FullSubcategory fun L : Over ((Action.res (Type u) π).obj F) => L.left.IsTorsor

/-- An `H`-torsor over a category `B` (in BD the groupoid `Bun_G`; no groupoid structure is
needed): `b ↦ φ_b` with `H` simply transitive on each fibre; BD's `φ_S : F ↦ |F̃(X∖S)|`,
`H = H¹(X∖S, Π(1))`. `H¹` exists in Mathlib (`Sheaf.H` on `Scheme.smallEtaleTopology`),
but the gerbe `F̃` of liftings on `X`, `H¹_c`, `H²_S` and Poincaré duality, from which `φ_S`
is built, do not.
See more: beilinson-drinfeld-hitchin, §4.1.2, unnumbered.
Catalogue: rt-con-h-1-torsor-s-f-torsor-s-bung. -/
structure GroupoidTorsor (B : Type*) [Category B] (H : Type u) [Group H] where
  /-- The fibres `φ_b` with their `H`-actions. -/ toFunctor : B ⥤ Action (Type u) H
  isTorsor (b : B) : (toFunctor.obj b).IsTorsor

/-- The residue map `Res_{S,F} : φ_{S,F} → Π^S`, affine over `Res_S : H → Π^S` and invariant
under `Bun_G`. The local values `|F̃(Spec K_s)|` are not in Mathlib.
See more: beilinson-drinfeld-hitchin, §4.1.3, unnumbered.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
structure GroupoidTorsor.Residue {B : Type*} [Category B] {H : Type u} [Group H] {S P : Type*}
    [CommGroup P] (φ : GroupoidTorsor B H) (res : H →* (S → P)) where
  /-- `Res_{S,F}`. -/ toFun (b : B) : (φ.toFunctor.obj b).V → S → P
  map_smul (b : B) (h : H) (x) : toFun b ((φ.toFunctor.obj b).ρ h x) = res h * toFun b x
  map_hom {b b' : B} (f : b ⟶ b') (x) : toFun b' ((φ.toFunctor.map f).hom x) = toFun b x

/-- Under `_hres` the product does
not depend on `φ` (BD, `Res_{S,F}(φ_{S,F}) = Π^S_{c(F)}`); without it, it would.
See more: beilinson-drinfeld-hitchin, §4.1.2, unnumbered.
See more: beilinson-drinfeld-hitchin, §4.1.3, unnumbered.
Catalogue: rt-con-gerbe-f-g-liftings-g-bundle-f-class-c. -/
noncomputable def GroupoidTorsor.Residue.liftingClass {B : Type*} [Category B] {H : Type u}
    [Group H] {S P : Type*} [Fintype S] [Nonempty S] [CommGroup P] {φ : GroupoidTorsor B H}
    {res : H →* (S → P)} (r : φ.Residue res) (_hres : ∀ h, ∏ s, res h s = 1) (b : B) : P :=
  ∏ s, r.toFun b (φ.isTorsor b).1.some s

/-- An `M`-set on which `M` acts simply transitively is an `Additive M`-torsor: `m +ᵥ x = m x`,
`y -ᵥ x` the unique `m` with `m x = y`.
See more: beilinson-drinfeld-hitchin, §4.1.1, unnumbered.
Catalogue: rt-con-picard-functor-tors-∞tors-attached-central-extension-g. -/
noncomputable abbrev Action.IsTorsor.addTorsor {M : Type u} [CommGroup M]
    {X : Action (Type u) M} (hX : X.IsTorsor) : AddTorsor (Additive M) X.V where
  vadd m x := X.ρ m.toMul x
  zero_vadd x := congrArg (fun f : X.V ⟶ X.V => f x) (map_one X.ρ)
  add_vadd m m' x := congrArg (fun f : X.V ⟶ X.V => f x) (map_mul X.ρ m.toMul m'.toMul)
  vsub y x := Additive.ofMul (hX.2 x y).choose
  nonempty := hX.1
  vsub_vadd' y x := (hX.2 x y).choose_spec.1
  vadd_vsub' m x := congrArg Additive.ofMul ((hX.2 x _).choose_spec.2 m.toMul rfl).symm

end CategoryTheory

/-- The pushforward `T ×^{G,c} M` of a `G`-set `T` along `c : G → T → M`: classes `[t, m]` with
`[t, c(g, t) m] = [g t, m]`. For `c(g, t) = λ(g)` it is the `λ`-pushforward of a `G`-torsor.
See more: beilinson-drinfeld-hitchin, §4.1.6, unnumbered.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
def MulAction.Pushforward {G T M : Type*} [Mul M] (act : G → T → T) (c : G → T → M) : Type _ :=
  Quot fun a b : T × M => ∃ g, b.1 = act g a.1 ∧ a.2 = c g a.1 * b.2

/-- `M` acts on `T ×^{G,c} M` by `m' [t, m] = [t, m' m]`.
See more: beilinson-drinfeld-hitchin, §4.1.6, unnumbered.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
instance MulAction.Pushforward.instMulAction {G T M : Type*} [CommMonoid M] (act : G → T → T)
    (c : G → T → M) : MulAction M (MulAction.Pushforward act c) where
  smul m := Quot.map (fun p => (p.1, m * p.2)) fun a b ⟨g, h₁, h₂⟩ =>
    ⟨g, h₁, show m * a.2 = c g a.1 * (m * b.2) by rw [h₂, mul_left_comm]⟩
  one_smul q := Quot.inductionOn q fun _ => congrArg (Quot.mk _) (Prod.ext rfl (one_mul _))
  mul_smul _ _ q :=
    Quot.inductionOn q fun _ => congrArg (Quot.mk _) (Prod.ext rfl (mul_assoc _ _ _))

namespace AlgebraicGeometry

/-- `Π^S_c = {(π_s) ∈ Π^S : ∏_s π_s = c}`, the image of `Res_{S,F}` for `c = c(F)`.
See more: beilinson-drinfeld-hitchin, §4.1.3, unnumbered.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
def residueFibre (S : Type*) [Fintype S] {P : Type*} [CommMonoid P] (c : P) : Set (S → P) :=
  {π | ∏ s, π s = c}

/-- The data of §4.1 for finite non-empty `S ⊂ X`, `Π`, `μ∞`, `Π∨ = Hom(Π, μ∞)`:
`H = H¹(X∖S, Π(1))`, `H_c = H¹_c(X∖S, Π∨)`, `Res_S : H → Π^S`, the coboundary
`δ : (Π∨)^S → H_c`, the Poincaré pairing, with `(h, δχ)_P = (Res_S h, χ)⁻¹`, `∏_s Res_s h = 1`,
`H → Π^S → Π` exact (and onto `Π`, as `S ≠ ∅`) and `H⁰(X, Π∨) → H⁰(S, Π∨) → H_c` a complex
(`δ` kills the constant characters `ψ ∈ Π∨`). With the pairing law and the exactness at `Π^S` this
makes `ker δ` exactly the constants `Π∨`, the automorphisms of each object of `P(K_S•)`. Neither
the non-degeneracy of `Π × Π∨ → μ∞` nor the perfectness of `(,)_P` is imposed. This is the
cohomological datum attached to a central extension `Π(1) → G̃ → G`, which is not itself part of
it.
See more: beilinson-drinfeld-hitchin, (150)-(151), §4.1.4.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
structure PoincareResidueDatum (S : Type u) [Fintype S] [Nonempty S] (P M H Hc : Type u)
    [CommGroup P] [CommGroup M] [CommGroup H] [CommGroup Hc] where
  /-- `Res_S : H → H²_S(X, Π(1)) = Π^S`. -/ res : H →* (S → P)
  /-- `δ : H⁰(S, Π∨) → H_c`. -/ coboundary : (S → (P →* M)) →* Hc
  /-- `(,)_P : H × H_c → μ∞`. -/ poincare : H →* Hc →* M
  poincare_coboundary (h : H) (χ : S → (P →* M)) :
    poincare h (coboundary χ) = (∏ s, χ s (res h s))⁻¹
  prod_res (h : H) : ∏ s, res h s = 1
  exists_res (π : S → P) : ∏ s, π s = 1 → ∃ h, res h = π
  coboundary_const (ψ : P →* M) : coboundary (fun _ => ψ) = 1

namespace PoincareResidueDatum

variable {S P M H Hc : Type u} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M] [CommGroup H]
  [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc)

/-- `ℓ_{S,E,F}` of (150): generated by `(φ, e)_ℓ`, `φ ∈ φ_{S,F}`, `e ∈ E_S` (the `(Π∨)^S`-torsor
of trivialisations of `E` along `S`, `cl : E_S → H_c`), with `(hφ, e)_ℓ = (h, cl e)_P (φ, e)_ℓ`
and `(φ, χe)_ℓ = (Res_{S,F} φ, χ) (φ, e)_ℓ`, `r = Res_{S,F}`. It is a `μ∞`-torsor when `X` is an
`H`-torsor and `E` a `(Π∨)^S`-torsor (as `φ_{S,F}` and `E_S` are), `r` is affine over `Res_S`,
`r (h • x) = Res_S h * r x` (as for a `GroupoidTorsor.Residue`), and `cl` is equivariant with
`cl (χ • e) = (δ χ)⁻¹ * cl e`. Off the last two conditions the quotient may collapse; with `X` or
`E` not transitive it has more than one `μ∞`-orbit.
See more: beilinson-drinfeld-hitchin, (150)-(151), §4.1.4.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
abbrev PairingTorsor (X E : Type u) [MulAction H X] [MulAction (S → (P →* M)) E] (r : X → S → P)
    (cl : E → Hc) : Type u :=
  MulAction.Pushforward (G := H × (S → (P →* M))) (fun g p => (g.1 • p.1, g.2 • p.2))
    fun g p => 𝔇.poincare g.1 (cl p.2) * ∏ s, g.2 s (r (g.1 • p.1) s)

/-- The pairing `(,)_ℓ : φ_{S,F} × E_S → ℓ_{S,E,F}` of (150).
See more: beilinson-drinfeld-hitchin, (150)-(151), §4.1.4.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
def pairingMap {X E : Type u} [MulAction H X] [MulAction (S → (P →* M)) E] (r : X → S → P)
    (cl : E → Hc) (x : X) (e : E) : 𝔇.PairingTorsor X E r cl :=
  Quot.mk _ ((x, e), 1)

/-- `ℓ_{E,e}`: the `λ_e`-pushforward of `φ_{S,F}` (an `H`-set `T`), `λ_e(h) = (h, c)_P` for
`c = cl(E, e)`.
See more: beilinson-drinfeld-hitchin, §4.1.6, unnumbered.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
abbrev LambdaPushforward (c : Hc) {T : Type u} (act : H → T → T) : Type u :=
  MulAction.Pushforward act fun h _ => 𝔇.poincare h c

variable {B : Type*} [Category B] (φ : GroupoidTorsor B H) (r : φ.Residue 𝔇.res)

/-- `ℓ_{E,e}` over `Bun_G`: `F ↦` the `λ_c`-pushforward of `φ_{S,F}`, `c = cl(E, e)`.
See more: beilinson-drinfeld-hitchin, §4.1.6, unnumbered.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
def ellFibre (c : Hc) : B ⥤ Action (Type u) M where
  obj b := Action.ofMulAction M (𝔇.LambdaPushforward c fun h x => (φ.toFunctor.obj b).ρ h x)
  map {b b'} f := ⟨↾(Quot.map (fun p => ((φ.toFunctor.map f).hom p.1, p.2)) fun a a' ⟨h, h₁, h₂⟩ =>
      ⟨h, by dsimp only; rw [h₁]; exact ConcreteCategory.congr_hom ((φ.toFunctor.map f).comm h) a.1,
        h₂⟩), fun _ => ConcreteCategory.hom_ext _ _ fun q => by
          obtain ⟨p, rfl⟩ := Quot.exists_rep q; rfl⟩
  map_id b := Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep q
    exact congrArg (Quot.mk _) (Prod.ext (congrArg (fun g => g.hom p.1) (φ.toFunctor.map_id b)) rfl)
  map_comp f g := Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep q
    exact congrArg (Quot.mk _)
      (Prod.ext (congrArg (fun k => k.hom p.1) (φ.toFunctor.map_comp f g)) rfl)

/-- The Picard functor `ℓ = ℓ_{G̃} : Π∨tors(X) ⥤ μ∞tors(Bun_G)` on `P(K_S•) ≃ Π∨tors(X)`: `c`
(`E` with `cl(E, e) = c`) goes to `ℓ_E = ℓ_{E,e}`, and `χ : c → δ(χ) c` to
`ℓ_{E,e} ≅ ℓ_{E,χ⁻¹e}`, `[φ, m] ↦ [φ, (Res_{S,F} φ, χ) m]` (§4.1.6; `cl(χ⁻¹ e) = δ(χ) c` as
`cl(χ e) = δ(χ)⁻¹ cl e`); a constant `χ ∈ Π∨` acts by `(c(F), χ)`. This is the bare functor
to `μ∞`-sets over `B`, without its Picard structure `ℓ(c) ×^{μ∞} ℓ(c') ≅ ℓ(c c')`.
`S` is fixed (independence of `S` not expressed).
See more: beilinson-drinfeld-hitchin, §4.1.1, unnumbered.
See more: beilinson-drinfeld-hitchin, (152), §4.1.4.
Catalogue: rt-con-picard-functor-tors-∞tors-attached-central-extension-g. -/
def picardFunctor : DelignePicardCategory 𝔇.coboundary ⥤ (B ⥤ Action (Type u) M) where
  obj x := 𝔇.ellFibre φ x.as
  map {x y} χ :=
    { app b := ⟨↾(Quot.lift (fun p => Quot.mk _ (p.1, (∏ s, χ.1 s (r.toFun b p.1 s)) * p.2))
          fun a a' ⟨h, h₁, h₂⟩ => Quot.sound ⟨h, h₁, by
            have key : ∀ A Q R m : M, R * (Q * m) = A⁻¹ * Q * (A * R * m) := fun A Q R m => by
              rw [mul_comm A⁻¹ Q, mul_assoc Q A⁻¹, mul_assoc A R m, inv_mul_cancel_left,
                mul_left_comm]
            have hP' : ∀ (k : S → (P →* M)) (c : Hc), 𝔇.poincare h (𝔇.coboundary k * c) =
                (∏ s, k s (𝔇.res h s))⁻¹ * 𝔇.poincare h c := fun k c => by
              rw [map_mul, 𝔇.poincare_coboundary]
            have hP : ∀ k : S → (P →* M), y.as = 𝔇.coboundary k * x.as →
                𝔇.poincare h y.as = (∏ s, k s (𝔇.res h s))⁻¹ * 𝔇.poincare h x.as := fun k hk => by
              rw [hk]; exact hP' k _
            dsimp only at h₁ h₂ ⊢
            rw [h₂, h₁, r.map_smul, hP χ.1 χ.2.symm]
            simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
            exact key _ _ _ _⟩),
        fun _ => ConcreteCategory.hom_ext _ _ fun q => by
          obtain ⟨p, rfl⟩ := Quot.exists_rep q
          exact congrArg (Quot.mk _) (Prod.ext rfl (mul_left_comm _ _ _))⟩
      naturality b b' f := by
        refine Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun q => ?_
        induction q using Quot.ind with | mk p => ?_
        exact congrArg (Quot.mk _) (Prod.ext rfl (by simp only [r.map_hom])) }
  map_id X := by
    refine NatTrans.ext <| funext fun b =>
      Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun q => ?_
    induction q using Quot.ind with | mk p => ?_
    refine congrArg (Quot.mk _) (Prod.ext rfl ?_)
    show (∏ s, (1 : S → (P →* M)) s (r.toFun b p.1 s)) * p.2 = p.2
    simp only [Pi.one_apply, MonoidHom.one_apply, Finset.prod_const_one, one_mul]
  map_comp χ χ' := by
    refine NatTrans.ext <| funext fun b =>
      Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun q => ?_
    induction q using Quot.ind with | mk p => ?_
    refine congrArg (Quot.mk _) (Prod.ext rfl ?_)
    show (∏ s, (@HMul.hMul (S → (P →* M)) (S → (P →* M)) (S → (P →* M)) _ χ'.1 χ.1) s
      (r.toFun b p.1 s)) * p.2 =
      (∏ s, χ'.1 s (r.toFun b p.1 s)) * ((∏ s, χ.1 s (r.toFun b p.1 s)) * p.2)
    simp only [Pi.mul_apply, MonoidHom.mul_apply, Finset.prod_mul_distrib, mul_assoc]

open MonoidalCategory

end PoincareResidueDatum

end AlgebraicGeometry
