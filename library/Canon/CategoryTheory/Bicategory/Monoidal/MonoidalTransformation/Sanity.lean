/-
Tests for monoidal transformations between monoidal homomorphisms: the double delooping of
`ℤ/4` and monoidal natural transformations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism.Sanity
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalTransformation
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism.Sanity
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.PrintedUnitAxiom
import Canon.Lemmas.Bicategory.ProductModelCocycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tests for monoidal transformations

* In the double delooping of `ℤ/4`, between the monoidal homomorphisms on multiplication by `k`
  with `γ = g` and `γ̄ = g'`, the transformation data on the identity with `Π = q`, `M = e` are
  a monoidal transformation exactly when `e - q = g' - g`: (MBTA1) holds since `ω` is forced by
  (HTA1), and (MBTA3) says the same as (MBTA2) since `δ` is forced by (HTA2).
* A monoidal natural transformation between braided monoidal functors of symmetric monoidal
  categories is a monoidal transformation of the locally discrete monoidal bicategories; its
  cells `Π` and `M` are the two equations of a monoidal natural transformation.
* In the model of integers with multiplied values, transformation data with tensor constraint a
  sign-valued function and trivial unit constraint are a monoidal transformation exactly when the
  function is a normalised 2-cocycle; the function that is `-1` at `(1, 1)` only meets (MBTA2),
  (MBTA3) and the cocycle identity at equal arguments, and is none.
* On the delooping of `ℤ × ℤ` with 2-cells in `ℤ`, where the objects differ, (BTA1) with zero
  braiding cells says that the cells `Π` are symmetric in the two objects.
* In the model of integers with multiplied values the identity with trivial cells is monoidal,
  and is not braided from the trivial braiding cells to the sign at two odd integers.
* In the delooping of a commutative monoid with 2-cells in an abelian group, (MBTA1) is the
  equation `Π_{a,b} + Π_{a+b,c} + ω = ω̄ + Π_{b,c} + Π_{a,b+c}` and (BTA1) the equation
  `ū_{a,b} + Π_{a,b} = Π_{b,a} + u_{a,b}`; so the identity with `Π = a₁ b₂` on the delooping
  of `ℤ × ℤ` is braided to the commutator of that pairing, and not to zero braiding cells.
* Braided monoidal transformations have identities and composites, and every monoidal natural
  transformation of braided monoidal functors is one.
* In the connected model of integers, where 1-cells join different objects, the cells `Π` of
  a transformation with naturality cells of value zero have one value at all pairs of objects:
  `Π` is a modification.
* The pattern of Proposition 2.77: a homomorphism with non-trivial coherence cells is joined to
  the strict one by a transformation whose cells are read from them.
* The transformation from a homomorphism to the strict extension of its restriction to the
  generators (proof of Proposition 2.77): on free monoidal categories its components are built
  from `μ` and `ε`, on the free monoid `ℕ` its cells `Π` from `δ` and `ω`.
* Over arbitrary monoidal bicategories: identities, composites (Definition 2.10), and the axiom
  (MBTA3) as Figs. 2.12 and 2.13 print it, for the right unitor `a → a ⊗ 1`.
-/

namespace CategoryTheory.Bicategory.MonoidalTransformationSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Deloop

open DeloopFour MonoidalHomomorphismSanity

/-- The identity of the double delooping of `ℤ/4` with zero cells, given by its components. -/
def zeroHom : MonoidalHomomorphism (monoidal 0 0) (monoidal 0 0) where
  toPseudofunctor := scale 1
  χ := scaleComparison 1
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 0
  γ _ := isoOf 0
  δ _ := isoOf 0
  ω_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    decide +kernel
  γ_naturality {A A'} f := by
    cases A; cases A'; cases f
    decide +kernel
  δ_naturality {A A'} f := by
    cases A; cases A'; cases f
    decide +kernel
  hta1 A B C D := by
    cases A; cases B; cases C; cases D
    decide +kernel
  hta2 A B := by
    cases A; cases B
    decide +kernel

/-- The monoidal transformation on the identity transformation of multiplication by `k`, from
the monoidal homomorphism with `γ = g` to the one with `γ̄ = g'`, with `Π = q`: its `M` is
forced. -/
def deloopTrans (p m p' m' k g g' q : ZMod 4) :
    MonoidalTransformation (deloopHom p m p' m' k g) (deloopHom p m p' m' k g') :=
  .ofData (transData k _ g _ _ g' _ q (q + g' - g))
    ⟨(mbta1_iff k _ g _ _ g' _ q _).2 rfl, (mbta2_iff k _ g _ _ g' _ q _).2 (by ring),
      (mbta3_iff k _ g _ _ g' _ q _).2 (by ring)⟩

/-- The cells of `deloopTrans`. -/
theorem deloopTrans_cells (p m p' m' k g g' q : ZMod 4) :
    val ((deloopTrans p m p' m' k g g' q).tensorMod pt pt).hom = q ∧
      val (deloopTrans p m p' m' k g g' q).unitMod.hom = q + g' - g :=
  ⟨rfl, rfl⟩

/-- (MBTA2) in the double delooping: the two pastings agree for every monoidal
transformation. -/
theorem deloop_mbta2 (p m p' m' : ZMod 4)
    (H₁ H₂ : MonoidalHomomorphism (monoidal p m) (monoidal p' m'))
    (θ : MonoidalTransformation H₁ H₂) :
    (TensorComparison.mbta2a θ.toStrongTrans θ.tensorMod H₁.γ pt).hom =
      (TensorComparison.mbta2b θ.toStrongTrans θ.unitMod H₂.γ pt).hom :=
  θ.mbta2 pt

/-- The axiom (MBTA1), read from the components alone, on the identity transformation of
multiplication by `k`: the two cells `ω` are equal, whatever `Π` is. -/
theorem component_mbta1_iff (k w w' q : ZMod 4) :
    TensorComparison.MBTA1 (χ₁ := (scaleComparison k).hom) (χ₂ := (scaleComparison k).hom)
      (Pseudofunctor.StrongTrans.id (scale k)) (fun _ _ => isoOf q) (fun _ _ _ => isoOf w)
      (fun _ _ _ => isoOf w') ↔ w = w' :=
  DeloopFour.mbta1_iff k w 0 0 w' 0 0 q 0

/-- The axiom (MBTA2), read from the components alone, on the identity transformation of
multiplication by `k`: `M - Π = γ̄ - γ`, each cell in the direction of its type. -/
theorem component_mbta2_iff (k g g' q e : ZMod 4) :
    TensorComparison.MBTA2 (χ₁ := (scaleComparison k).hom) (χ₂ := (scaleComparison k).hom)
      (U := tensorUnit) (U' := tensorUnit) (ι₁ := 𝟙 pt) (ι₂ := 𝟙 pt)
      (Pseudofunctor.StrongTrans.id (scale k)) (fun _ _ => isoOf q) (isoOf e) (fun _ => isoOf g)
      (fun _ => isoOf g') ↔ e - q = g' - g :=
  DeloopFour.mbta2_iff k 0 g 0 0 g' 0 q e

/-- The axiom (MBTA3), read from the components alone, on the identity transformation of
multiplication by `k`: `M - Π = δ - δ̄` for the cells `δ` of the fields, which run into `r′`. -/
theorem component_mbta3_iff (k d d' q e : ZMod 4) :
    TensorComparison.MBTA3 (χ₁ := (scaleComparison k).hom) (χ₂ := (scaleComparison k).hom)
      (U := tensorUnit) (U' := tensorUnit) (ι₁ := 𝟙 pt) (ι₂ := 𝟙 pt)
      (Pseudofunctor.StrongTrans.id (scale k)) (fun _ _ => isoOf q) (isoOf e) (fun _ => isoOf d)
      (fun _ => isoOf d') ↔ e - q = d - d' :=
  DeloopFour.mbta3_iff k 0 0 d 0 0 d' q e

/-- The cells `Π = 1`, `M = 0` on the identity with zero unit cells fail (MBTA2) and (MBTA3). -/
theorem component_not_mbta2_mbta3 :
    ¬ TensorComparison.MBTA2 (χ₁ := (scaleComparison 1).hom) (χ₂ := (scaleComparison 1).hom)
      (U := tensorUnit) (U' := tensorUnit) (ι₁ := 𝟙 pt) (ι₂ := 𝟙 pt)
      (Pseudofunctor.StrongTrans.id (scale 1)) (fun _ _ => isoOf 1) (isoOf 0) (fun _ => isoOf 0)
      (fun _ => isoOf 0) ∧
    ¬ TensorComparison.MBTA3 (χ₁ := (scaleComparison 1).hom) (χ₂ := (scaleComparison 1).hom)
      (U := tensorUnit) (U' := tensorUnit) (ι₁ := 𝟙 pt) (ι₂ := 𝟙 pt)
      (Pseudofunctor.StrongTrans.id (scale 1)) (fun _ _ => isoOf 1) (isoOf 0) (fun _ => isoOf 0)
      (fun _ => isoOf 0) :=
  ⟨fun h => absurd ((component_mbta2_iff 1 0 0 1 0).1 h) (by decide),
    fun h => absurd ((component_mbta3_iff 1 0 0 1 0).1 h) (by decide)⟩

/-- For a monoidal transformation of the identity with zero cells whose underlying transformation
is the identity, the cell `M`, read from `ι₁, θ` to `ι₂`, has the value of the cell `Π`, read
from `θ ⊗ θ, χ₂` to `χ₁, θ`. -/
theorem val_unitMod_zeroHom (θ : MonoidalTransformation zeroHom zeroHom)
    (h : θ.toStrongTrans = Pseudofunctor.StrongTrans.id (scale 1)) :
    val θ.unitMod.hom = val (θ.tensorMod pt pt).hom := by
  obtain ⟨t, q, qn, e, h₁, h₂, h₃⟩ := θ
  subst h
  obtain ⟨x, rfl⟩ : ∃ x : ZMod 4, q = fun _ _ => isoOf x :=
    ⟨val (q pt pt).hom, funext fun A => funext fun B => by cases A; cases B; exact Iso.ext rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : ZMod 4, e = isoOf y := ⟨val e.hom, Iso.ext rfl⟩
  show y = x
  have key := (component_mbta2_iff 1 0 0 x y).1 h₂
  exact sub_eq_zero.1 (key.trans (sub_zero 0))

/-- The condition (BTA1), read from the components alone, on the identity transformation of
multiplication by `k`: the two braiding cells are equal, whatever `Π` is. -/
theorem component_bta1_iff (k q v v' : ZMod 4) :
    TensorComparison.BraidingCompatible
      (Br := (symmetric 0 0 0 0 0).toBraidedMonoidalBicategory)
      (Br' := (symmetric 0 0 0 0 0).toBraidedMonoidalBicategory)
      (χ₁ := (scaleComparison k).hom) (χ₂ := (scaleComparison k).hom)
      (Pseudofunctor.StrongTrans.id (scale k)) (fun _ _ => isoOf q) (fun _ _ => isoOf v)
      (fun _ _ => isoOf v') ↔ v = v' := by
  constructor
  · intro h
    have h₀ := h pt pt
    revert h₀
    clear h
    revert k q v v'
    decide +kernel
  · rintro rfl A B
    cases A; cases B
    revert k q v
    decide +kernel

/-- The braided monoidal homomorphism on multiplication by `k` of the double delooping of
`ℤ/4`, from the structure with zero cells to itself, with zero constraint cells. -/
def deloopBraidedHom (k : ZMod 4) :
    BraidedMonoidalHomomorphism
      (MB := monoidal 0 0) (MB' := monoidal 0 0)
      (symmetricOver 0 0 0).toBraidedMonoidalBicategory
      (symmetricOver 0 0 0).toBraidedMonoidalBicategory :=
  .ofData (braidedData 0 0 0 0 0 0 k 0 0 0 0)
    ((DeloopFour.hta1_iff 0 0 0 0 k 0 0 0).2 (by simp))
    ((DeloopFour.hta2_iff 0 0 0 0 k 0 0 0).2 (by simp))
    ((bha1_iff 0 0 0 0 0 0 k 0 0 0 0).2 (by simp)) ((bha2_iff 0 0 0 0 0 0 k 0 0 0 0).2 (by simp))

/-- The identity transformation of `deloopBraidedHom k` with `Π = M = q` is a braided monoidal
transformation for every `q`: the two units and tensor products cancel. -/
theorem exists_braidedMonoidalTransformation_deloop (k q : ZMod 4) :
    ∃ θ : BraidedMonoidalTransformation (deloopBraidedHom k) (deloopBraidedHom k),
      val (θ.tensorMod pt pt).hom = q ∧ val θ.unitMod.hom = q :=
  ⟨.ofData (braidedTransData 0 0 0 0 0 0 k 0 0 0 0 0 0 0 q q)
    ⟨(mbta1_iff k 0 0 0 0 0 0 q q).2 rfl, (mbta2_iff k 0 0 0 0 0 0 q q).2 (by simp),
      (mbta3_iff k 0 0 0 0 0 0 q q).2 (by simp)⟩, rfl, rfl⟩

/-- Which transformation data on the identity of multiplication by `k`, between the monoidal
homomorphisms with `γ = g` and `γ̄ = g'`, underlie a monoidal transformation. -/
theorem exists_monoidalTransformation_iff (p m p' m' k g g' q e : ZMod 4) :
    (∃ θ : MonoidalTransformation (deloopHom p m p' m' k g) (deloopHom p m p' m' k g'),
        θ.toMonoidalTransformationData = transData k _ g _ _ g' _ q e) ↔ e - q = g' - g := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact (mbta2_iff k _ g _ _ g' _ q e).1 (hθ ▸ θ.isMonoidalTransformation.mbta2)
  · intro h
    exact ⟨.ofData (transData k _ g _ _ g' _ q e) ⟨(mbta1_iff k _ g _ _ g' _ q e).2 rfl,
      (mbta2_iff k _ g _ _ g' _ q e).2 h, (mbta3_iff k _ g _ _ g' _ q e).2 (by rw [h]; ring)⟩, rfl⟩

/-- A monoidal transformation between two different monoidal homomorphisms on the identity
(`γ = 0` and `γ̄ = 1`) with `Π = 1`: its `M` is `2`. -/
theorem deloopTrans_example :
    val (deloopTrans 0 0 0 0 1 0 1 1).unitMod.hom = 2 :=
  rfl

/-- The transformation data with `Π = 1` and `M = 0` on the identity transformation of the
identity homomorphism with zero cells underlie no monoidal transformation: (MBTA2) fails. -/
theorem not_monoidalTransformation_of_not_mbta2 :
    ¬ ∃ θ : MonoidalTransformation zeroHom zeroHom,
      θ.toMonoidalTransformationData = transData 1 0 0 0 0 0 0 1 0 := by
  rintro ⟨θ, hθ⟩
  exact absurd ((mbta2_iff 1 0 0 0 0 0 0 1 0).1 (hθ ▸ θ.isMonoidalTransformation.mbta2))
    (by decide)

/-- The transformation data with zero cells on the identity transformation of the identity
homomorphism with zero cells underlie a monoidal transformation. -/
theorem exists_monoidalTransformation_zero :
    ∃ θ : MonoidalTransformation zeroHom zeroHom,
      θ.toMonoidalTransformationData = transData 1 0 0 0 0 0 0 0 0 :=
  ⟨.ofData (transData 1 0 0 0 0 0 0 0 0) ⟨(mbta1_iff 1 0 0 0 0 0 0 0 0).2 rfl,
    (mbta2_iff 1 0 0 0 0 0 0 0 0).2 (by decide), (mbta3_iff 1 0 0 0 0 0 0 0 0).2 (by decide)⟩, rfl⟩

end Deloop

section Cocycle

open ProductModel

/-- A sign-valued function as tensor constraint, with trivial unit constraint, gives a monoidal
transformation exactly when it is a normalised 2-cocycle on the integers. -/
theorem exists_monoidalTransformation_cochain_iff (f : ℤ → ℤ → ℤ)
    (hf : ∀ a b, f a b * f a b = 1) :
    (∃ θ : MonoidalTransformation modelHom modelHom,
        θ.toMonoidalTransformationData = cochainData f hf) ↔
      (∀ a b c, f a b * f (a + b) c = f b c * f a (b + c)) ∧
        (∀ a, f 0 a = 1) ∧ ∀ a, f a 0 = 1 := by
  rw [← isMonoidalTransformation_cochainData_iff f hf]
  exact ⟨fun ⟨θ, hθ⟩ => hθ ▸ θ.isMonoidalTransformation, fun h => ⟨.ofData (cochainData f hf) h, rfl⟩⟩

/-- The data of the spike, which satisfy (MBTA2) and (MBTA3), underlie no monoidal
transformation: (MBTA1) fails at three objects that are not all equal. -/
theorem not_monoidalTransformation_of_not_mbta1 :
    ¬ ∃ θ : MonoidalTransformation modelHom modelHom,
      θ.toMonoidalTransformationData = cochainData spike spike_mul_self := fun h =>
  not_spike_cocycle ((exists_monoidalTransformation_cochain_iff spike spike_mul_self).1 h).1

end Cocycle

section MonoidalNatTrans

open MonoidalCategory LocallyDiscrete Functor.LaxMonoidal MonoidalHomomorphismSanity

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- A monoidal natural transformation `τ : F ⟶ G` between braided monoidal functors of
symmetric monoidal categories, as a monoidal transformation between the monoidal homomorphisms
of `F` and `G`. -/
def ofMonoidalNatTrans : MonoidalTransformation (ofMonoidalFunctor F) (ofMonoidalFunctor G) :=
  .ofData (braidedMonoidalTransformationData τ).toMonoidalTransformationData
    ⟨mbta1 τ, mbta2 τ, mbta3 τ⟩

/-- The components of `ofMonoidalNatTrans τ` are those of `τ`. -/
theorem ofMonoidalNatTrans_app (X : C) : ((ofMonoidalNatTrans τ).app ⟨X⟩).as = τ.app X :=
  rfl

/-- The cell `Π` of `ofMonoidalNatTrans τ` runs between the two sides of the compatibility of
`τ` with the tensorators. -/
theorem ofMonoidalNatTrans_tensorMod (A B : C) :
    (τ.app A ⊗ₘ τ.app B) ≫ μ G A B = μ F A B ≫ τ.app (A ⊗ B) :=
  Discrete.eq_of_hom ((ofMonoidalNatTrans τ).tensorMod ⟨A⟩ ⟨B⟩).hom

/-- The cell `M` of `ofMonoidalNatTrans τ` runs between the two sides of the compatibility of
`τ` with the units. -/
theorem ofMonoidalNatTrans_unitMod : ε F ≫ τ.app (𝟙_ C) = ε G :=
  Discrete.eq_of_hom (ofMonoidalNatTrans τ).unitMod.hom

end MonoidalNatTrans

section Restriction

open MonoidalCategory LocallyDiscrete Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
  MonoidalHomomorphismSanity

universe u v₂ u₂

variable {X : Type u} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : FreeMonoidalCategory X ⥤ D) [F.Monoidal]

/-- The strict extension of the restriction of `F` to the generating objects: the evaluation of
bracketed words in `D`. -/
def restrictExtend : FreeMonoidalCategory X ⥤ D :=
  FreeMonoidalCategory.project fun x => F.obj (.of x)

/-- The strict extension is a monoidal functor with identity structure maps. -/
instance : (restrictExtend F).Monoidal :=
  inferInstanceAs (FreeMonoidalCategory.project fun x => F.obj (.of x)).Monoidal

/-- The component at a bracketed word of the comparison of `F` with the strict extension of its
restriction: the identity on generators, the inverse of `ε` on the empty word, and the inverse
of `μ` followed by the components of the two halves on a product. -/
def toRestriction : (w : FreeMonoidalCategory X) → (F.obj w ≅ (restrictExtend F).obj w)
  | .of _ => Iso.refl _
  | .unit => (εIso F).symm
  | .tensor a b => (μIso F a b).symm ≪≫ (toRestriction a ⊗ᵢ toRestriction b)

/-- The component at a product, followed from `μ`. -/
theorem μ_toRestriction (a b : FreeMonoidalCategory X) :
    μ F a b ≫ (toRestriction F (a ⊗ b)).hom =
      (toRestriction F a).hom ⊗ₘ (toRestriction F b).hom := by
  show μ F a b ≫ δ F a b ≫ ((toRestriction F a).hom ⊗ₘ (toRestriction F b).hom) = _
  simp

/-- The component at the empty word, followed from `ε`. -/
theorem ε_toRestriction :
    ε F ≫ (toRestriction F (𝟙_ (FreeMonoidalCategory X))).hom = 𝟙 (𝟙_ D) :=
  (εIso F).hom_inv_id

/-- The strict extension sends a whiskering to the whiskering. -/
private theorem restrictExtend_map_whiskerLeft (a : FreeMonoidalCategory X)
    {v w : FreeMonoidalCategory X} (f : v ⟶ w) :
    (restrictExtend F).map (a ◁ f) = (restrictExtend F).obj a ◁ (restrictExtend F).map f := by
  induction f using Quotient.inductionOn
  rfl

/-- The strict extension sends a right whiskering to the right whiskering. -/
private theorem restrictExtend_map_whiskerRight {v w : FreeMonoidalCategory X} (f : v ⟶ w)
    (a : FreeMonoidalCategory X) :
    (restrictExtend F).map (f ▷ a) = (restrictExtend F).map f ▷ (restrictExtend F).obj a := by
  induction f using Quotient.inductionOn
  rfl

/-- The components are natural at an associator. -/
private theorem toRestriction_associator (a b c : FreeMonoidalCategory X) :
    F.map (MonoidalCategory.associator a b c).hom ≫ (toRestriction F (a ⊗ b ⊗ c)).hom =
      (toRestriction F ((a ⊗ b) ⊗ c)).hom ≫ (restrictExtend F).map (MonoidalCategory.associator a b c).hom := by
  show F.map (MonoidalCategory.associator a b c).hom ≫ (δ F a (b ⊗ c) ≫ ((toRestriction F a).hom ⊗ₘ
      (δ F b c ≫ ((toRestriction F b).hom ⊗ₘ (toRestriction F c).hom)))) =
    (δ F (a ⊗ b) c ≫ ((δ F a b ≫ ((toRestriction F a).hom ⊗ₘ (toRestriction F b).hom)) ⊗ₘ
      (toRestriction F c).hom)) ≫ (MonoidalCategory.associator _ _ _).hom
  have hl : ∀ {P P' Q Q' Q'' : D} (p : P ⟶ P') (q : Q ⟶ Q') (q' : Q' ⟶ Q''),
      (p ⊗ₘ (q ≫ q')) = P ◁ q ≫ (p ⊗ₘ q') := fun p q q' => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hr : ∀ {P P' P'' Q Q' : D} (p : P ⟶ P') (p' : P' ⟶ P'') (q : Q ⟶ Q'),
      ((p ≫ p') ⊗ₘ q) = p ▷ Q ≫ (p' ⊗ₘ q) := fun p p' q => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hl, hr, Category.assoc, Category.assoc]
  erw [MonoidalCategory.associator_naturality]
  exact (Functor.OplaxMonoidal.associativity_assoc F a b c _).symm

/-- The components are natural at a left unitor. -/
private theorem toRestriction_leftUnitor (a : FreeMonoidalCategory X) :
    F.map (MonoidalCategory.leftUnitor a).hom ≫ (toRestriction F a).hom =
      (toRestriction F (𝟙_ _ ⊗ a)).hom ≫ (restrictExtend F).map (MonoidalCategory.leftUnitor a).hom := by
  show _ = (δ F (𝟙_ _) a ≫ (η F ⊗ₘ (toRestriction F a).hom)) ≫ (MonoidalCategory.leftUnitor _).hom
  rw [← Functor.OplaxMonoidal.left_unitality_hom, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  have hu : ∀ {P Q Q' : D} (p : P ⟶ 𝟙_ D) (q : Q ⟶ Q'),
      (p ⊗ₘ q) ≫ (MonoidalCategory.leftUnitor Q').hom = p ▷ Q ≫ (MonoidalCategory.leftUnitor Q).hom ≫ q := fun p q => by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality]
  exact (hu (η F) (toRestriction F a).hom).symm

/-- The components are natural at a right unitor. -/
private theorem toRestriction_rightUnitor (a : FreeMonoidalCategory X) :
    F.map (MonoidalCategory.rightUnitor a).hom ≫ (toRestriction F a).hom =
      (toRestriction F (a ⊗ 𝟙_ _)).hom ≫ (restrictExtend F).map (MonoidalCategory.rightUnitor a).hom := by
  show _ = (δ F a (𝟙_ _) ≫ ((toRestriction F a).hom ⊗ₘ η F)) ≫ (MonoidalCategory.rightUnitor _).hom
  rw [← Functor.OplaxMonoidal.right_unitality_hom, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  have hu : ∀ {P Q Q' : D} (p : P ⟶ 𝟙_ D) (q : Q ⟶ Q'),
      (q ⊗ₘ p) ≫ (MonoidalCategory.rightUnitor Q').hom = Q ◁ p ≫ (MonoidalCategory.rightUnitor Q).hom ≫ q := fun p q => by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, MonoidalCategory.rightUnitor_naturality]
  exact (hu (η F) (toRestriction F a).hom).symm

/-- The components are natural in every structural morphism of bracketed words. -/
theorem toRestriction_naturality {v w : FreeMonoidalCategory X} (f : v ⟶ w) :
    F.map f ≫ (toRestriction F w).hom = (toRestriction F v).hom ≫ (restrictExtend F).map f := by
  have hinv : ∀ {v w : FreeMonoidalCategory X} (e : v ≅ w),
      F.map e.hom ≫ (toRestriction F w).hom =
        (toRestriction F v).hom ≫ (restrictExtend F).map e.hom →
      F.map e.inv ≫ (toRestriction F v).hom =
        (toRestriction F w).hom ≫ (restrictExtend F).map e.inv := fun e h => by
    rw [← cancel_epi (F.map e.hom), ← Category.assoc, ← Category.assoc, h, ← Functor.map_comp,
      Iso.hom_inv_id, F.map_id, Category.id_comp, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, Functor.map_id, Category.comp_id]
  induction f using FreeMonoidalCategory.Hom.inductionOn with
  | id => rw [F.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
  | α_hom a b c => exact toRestriction_associator F a b c
  | α_inv a b c => exact hinv (MonoidalCategory.associator a b c) (toRestriction_associator F a b c)
  | l_hom a => exact toRestriction_leftUnitor F a
  | l_inv a => exact hinv (MonoidalCategory.leftUnitor a) (toRestriction_leftUnitor F a)
  | ρ_hom a => exact toRestriction_rightUnitor F a
  | ρ_inv a => exact hinv (MonoidalCategory.rightUnitor a) (toRestriction_rightUnitor F a)
  | comp f g hf hg =>
    rw [F.map_comp, Category.assoc, hg, reassoc_of% hf, Functor.map_comp]
  | whiskerLeft a f hf =>
    rw [restrictExtend_map_whiskerLeft]
    show _ ≫ (δ F a _ ≫ (_ ⊗ₘ _)) =
      (δ F a _ ≫ (_ ⊗ₘ _)) ≫ _
    rw [← δ_natural_right_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    erw [hf, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rfl
  | whiskerRight f a hf =>
    rw [restrictExtend_map_whiskerRight]
    show _ ≫ (δ F _ a ≫ (_ ⊗ₘ _)) =
      (δ F _ a ≫ (_ ⊗ₘ _)) ≫ _
    rw [← δ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    erw [hf, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rfl

/-- The example of the proof of Proposition 2.77, in locally discrete monoidal bicategories: a
homomorphism on a free source is joined to the strict extension of its restriction to the
generators by the monoidal transformation whose components are built from `χ` and `ι` by
induction on bracketed words. -/
theorem exists_monoidalTransformation_to_restriction :
    ∃ θ : MonoidalTransformation (ofMonoidalFunctor F) (ofMonoidalFunctor (restrictExtend F)),
      ∀ w : FreeMonoidalCategory X, (θ.app ⟨w⟩).as = (toRestriction F w).hom :=
  ⟨{ toStrongTrans := LocallyDiscrete.transOfNat (F := F.toPseudofunctor)
        (G := (restrictExtend F).toPseudofunctor)
        (fun a => (toRestriction F a.as).hom) (fun f => toRestriction_naturality F f.as)
     tensorMod := fun A B => LocallyDiscrete.isoOfEq (by
       show ((toRestriction F A.as).hom ⊗ₘ (toRestriction F B.as).hom) ≫ 𝟙 _ =
         μ F A.as B.as ≫ (toRestriction F (A.as ⊗ B.as)).hom
       rw [μ_toRestriction, Category.comp_id])
     tensorMod_naturality := fun _ _ => Subsingleton.elim _ _
     unitMod := LocallyDiscrete.isoOfEq (by
       show ε F ≫ (toRestriction F (𝟙_ _)).hom = 𝟙 _
       exact ε_toRestriction F)
     mbta1 := fun _ _ _ => Subsingleton.elim _ _
     mbta2 := fun _ => Subsingleton.elim _ _
     mbta3 := fun _ => Subsingleton.elim _ _ }, fun _ => rfl⟩

end Restriction

section Identity

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

/-- Every monoidal homomorphism between arbitrary monoidal bicategories has an identity monoidal
transformation, with identity 1-cells as components. -/
theorem exists_monoidalTransformation_id (H : MonoidalHomomorphism MB MB') :
    ∃ θ : MonoidalTransformation H H, ∀ A : M, θ.app A = 𝟙 (H.obj A) :=
  ⟨.ofData (SymBicatGeneral.idMTD H.toMonoidalHomomorphismData)
    (SymBicatGeneral.isMonoidalTransformation_idMTD _), fun _ => rfl⟩

/-- The identity is a braided monoidal homomorphism of the braided monoidal bicategory under
every symmetric monoidal bicategory. -/
theorem exists_braidedMonoidalHomomorphism_braidedId
    (Sm : SymmetricMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) :
    ∃ H : BraidedMonoidalHomomorphism Sm.toBraidedMonoidalBicategory
        Sm.toBraidedMonoidalBicategory,
      H.toBraidedMonoidalHomomorphismData = SymBicatId.braidedId Sm :=
  ⟨.ofData (SymBicatId.braidedId Sm) (SymBicatId.monoidalId_hta1 MB) (SymBicatId.monoidalId_hta2 MB)
    SymBicatId.braidedId_bha1 (SymBicatId.braidedId_bha2 Sm), rfl⟩

end Identity

section Composite

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H₁ H₂ H₃ : MonoidalHomomorphism MB MB'}

/-- Monoidal transformations between monoidal homomorphisms of arbitrary monoidal bicategories
compose (Definition 2.10): there is a monoidal transformation with the components `θ_A ≫ θ̃_A`,
namely the one with the pasted cells `Π` and `M` of Figs. 2.16 and 2.17. -/
theorem exists_monoidalTransformation_comp (θ : MonoidalTransformation H₁ H₂)
    (θ' : MonoidalTransformation H₂ H₃) :
    ∃ τ : MonoidalTransformation H₁ H₃, ∀ A : M, τ.app A = θ.app A ≫ θ'.app A :=
  ⟨.ofData (SymBicatGeneral.compMTD θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (SymBicatGeneral.isMonoidalTransformation_compMTD _ _ θ.isMonoidalTransformation
      θ'.isMonoidalTransformation), fun _ => rfl⟩

/-- The axioms (MBTA2) and (MBTA3) of the components are those of the record of cells. -/
theorem mbta2_mbta3_iff_data
    {H₁ H₂ : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
    (θ : MonoidalTransformationData H₁ H₂) :
    (TensorComparison.MBTA2 θ.toStrongTrans θ.tensorMod θ.unitMod H₁.γ H₂.γ ↔ θ.MBTA2) ∧
      (TensorComparison.MBTA3 θ.toStrongTrans θ.tensorMod θ.unitMod H₁.δ H₂.δ ↔ θ.MBTA3) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- A monoidal transformation satisfies (MBTA3) as Figs. 2.12 and 2.13 print it, for a right
unitor `a → a ⊗ 1` (the adjoint inverse `r•` of `r : A ⊗ I → A`): the two printed pastings
agree at every object. -/
theorem mbta3aPrinted_eq_mbta3bPrinted (θ : MonoidalTransformation H₁ H₂) (A : M) :
    θ.toMonoidalTransformationData.mbta3aPrinted A =
      θ.toMonoidalTransformationData.mbta3bPrinted A :=
  (θ.toMonoidalTransformationData.mbta3_iff_printed A).1 (θ.isMonoidalTransformation.mbta3 A)

/-- Conversely, transformation data between monoidal homomorphisms that satisfy (MBTA1),
(MBTA2) and the printed form of (MBTA3) are a monoidal transformation. -/
theorem exists_monoidalTransformation_of_printed
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData)
    (h₁ : θ.MBTA1) (h₂ : θ.MBTA2) (h₃ : ∀ A : M, θ.mbta3aPrinted A = θ.mbta3bPrinted A) :
    ∃ τ : MonoidalTransformation H₁ H₂, τ.toMonoidalTransformationData = θ :=
  ⟨.ofData θ ⟨h₁, h₂, fun A => (θ.mbta3_iff_printed A).2 (h₃ A)⟩, rfl⟩

end Composite

section Pairing

open DiscDeloop in
/-- On the identity of the delooping of `ℤ × ℤ`, with zero braiding cells, (BTA1) compares `Π`
at `(a, b)` with `Π` at `(b, a)`: it holds exactly when `c` is symmetric. -/
theorem component_bta1_pairing_iff (c : ℤ × ℤ → ℤ × ℤ → ℤ) :
    TensorComparison.BraidingCompatible (Br := DiscDeloop.braided (ℤ × ℤ) ℤ)
      (Br' := DiscDeloop.braided (ℤ × ℤ) ℤ) (χ₁ := (idComparison (ℤ × ℤ) ℤ).hom)
      (χ₂ := (idComparison (ℤ × ℤ) ℤ).hom) (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
      (fun A B => DiscDeloop.isoOf (c A.pt B.pt)) (fun _ _ => DiscDeloop.isoOf 0)
      (fun _ _ => DiscDeloop.isoOf 0) ↔ ∀ a b, c a b = c b a := by
  have hn : ∀ {X Y : DiscDeloop (ℤ × ℤ) ℤ} (f : X ⟶ Y), DiscDeloop.val ℤ
      ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id (DiscDeloop (ℤ × ℤ) ℤ))).naturality f).inv
        = 0 := fun f => (DiscDeloop.val_inv _).trans (neg_eq_zero.2
          ((DiscDeloop.val_id_naturality_hom (F := Pseudofunctor.id (DiscDeloop (ℤ × ℤ) ℤ)) f)))
  have key : ∀ x y n : ℤ, n = 0 →
      (0 + (0 + (x + (0 + n))) = 0 + (0 + (0 + (y + (0 + (0 + 0))))) ↔ x = y) := by
    intro x y n hn
    omega
  constructor
  · intro h a b
    exact (key _ _ _ (hn _)).1 (congrArg (DiscDeloop.val ℤ) (h ⟨a⟩ ⟨b⟩))
  · intro h A B
    exact DiscDeloop.val_injective ((key _ _ _ (hn _)).2 (h A.pt B.pt))

open DiscDeloop in
/-- On the identity of the delooping of `(ℤ/2)²`, with zero cells `ω`, (MBTA1) fails at
`(1, 0)`, `(0, 1)`, `(1, 0)` for `Π` the indicator of `((1, 0), (0, 1))`. -/
theorem not_mbta1_pairing :
    ¬ TensorComparison.MBTA1 (χ₁ := (idComparison (ZMod 2 × ZMod 2) ℤ).hom)
      (χ₂ := (idComparison (ZMod 2 × ZMod 2) ℤ).hom)
      (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
      (fun A B => DiscDeloop.isoOf (if A.pt = (1, 0) ∧ B.pt = (0, 1) then (1 : ℤ) else 0))
      (fun _ _ _ => DiscDeloop.isoOf 0) (fun _ _ _ => DiscDeloop.isoOf 0) := fun h =>
  absurd (congrArg (DiscDeloop.val ℤ) (h ⟨(1, 0)⟩ ⟨(0, 1)⟩ ⟨(1, 0)⟩)) (by decide +kernel)

end Pairing

section Braided

open ProductModel BraidedHomomorphismSanity

/-- The identity of the model with trivial braiding cells. -/
def oneBraidedHom :
    BraidedMonoidalHomomorphism (MB := prodSym.monoidal) (MB' := prodSym.monoidal)
      modelBraided modelBraided where
  toMonoidalHomomorphism := oneHom
  u _ _ := signIso rfl 1 rfl
  u_naturality {A B A' B'} f g := by
    obtain ⟨a⟩ := A; obtain ⟨b⟩ := B; obtain ⟨a'⟩ := A'; obtain ⟨b'⟩ := B'
    obtain rfl : a = a' := PCell₁.eq f
    obtain rfl : b = b' := PCell₁.eq g
    exact hom₂_ext rfl
  bha1 _ _ _ := hom₂_ext rfl
  bha2 _ _ _ := hom₂_ext rfl

/-- The identity of the model with the sign `bothOdd` as braiding cells. -/
def signBraidedHom :
    BraidedMonoidalHomomorphism (MB := prodSym.monoidal) (MB' := prodSym.monoidal)
      modelBraided modelBraided where
  toMonoidalHomomorphism := oneHom
  u := bothOdd
  u_naturality := bothOdd_natural
  bha1 := bothOdd_bha1
  bha2 := bothOdd_bha2

/-- The identity transformation of `oneHom` with trivial cells. -/
def oneTrans : MonoidalTransformation oneHom oneHom where
  toStrongTrans := Pseudofunctor.StrongTrans.id _
  tensorMod _ _ := signIso rfl 1 rfl
  tensorMod_naturality {A B A' B'} f g := by
    obtain ⟨a⟩ := A; obtain ⟨b⟩ := B; obtain ⟨a'⟩ := A'; obtain ⟨b'⟩ := B'
    obtain rfl : a = a' := PCell₁.eq f
    obtain rfl : b = b' := PCell₁.eq g
    exact hom₂_ext rfl
  unitMod := signIso rfl 1 rfl
  mbta1 _ _ _ := hom₂_ext rfl
  mbta2 _ := hom₂_ext rfl
  mbta3 _ := hom₂_ext rfl

/-- A monoidal transformation need not be braided: the identity with trivial cells, from the
trivial braiding cells to the sign at two odd integers, violates (BTA1) at `(1, 1)`. -/
theorem not_braided_oneTrans :
    ¬ ∃ η : BraidedMonoidalTransformation oneBraidedHom signBraidedHom,
      η.toMonoidalTransformation = oneTrans := by
  rintro ⟨⟨θ, hb⟩, h⟩
  subst h
  exact absurd (congrArg ProductModel.val (hb ⟨1⟩ ⟨1⟩)) (by decide +kernel)

end Braided

section DiscDelooping

open DiscDeloop

universe u w

variable {G : Type u} {A : Type w} [AddCommMonoid G] [AddCommGroup A]

/-- The naturality cells of the identity transformation of the delooping are zero. -/
private theorem id_naturality_discDeloop_val {a b : DiscDeloop G A} (f : a ⟶ b) :
    DiscDeloop.val A
      ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id (DiscDeloop G A))).naturality f).hom =
      0 := by
  simp [Pseudofunctor.StrongTrans.id]

/-- The naturality cells of the identity comparison are zero. -/
private theorem idComparison_discDeloop_val {X Y : DiscDeloop G A × DiscDeloop G A} (f : X ⟶ Y) :
    DiscDeloop.val A ((idComparison G A).hom.naturality f).hom = 0 :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the identity transformation of the delooping, (MBTA1) for `Π = c`, `ω = w₁`, `ω̄ = w₂`
says that `c_{a,b} + c_{a+b,c} + w₁` is `w₂ + c_{b,c} + c_{a,b+c}`, at all three arguments. -/
theorem component_mbta1_discDeloop_iff (c : G → G → A) (w₁ w₂ : G → G → G → A) :
    TensorComparison.MBTA1 (χ₁ := (idComparison G A).hom) (χ₂ := (idComparison G A).hom)
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
        (fun x y => DiscDeloop.isoOf (c x.pt y.pt))
        (fun x y z => DiscDeloop.isoOf (w₁ x.pt y.pt z.pt))
        (fun x y z => DiscDeloop.isoOf (w₂ x.pt y.pt z.pt)) ↔
      ∀ x y z, c x y + c (x + y) z + w₁ x y z = w₂ x y z + c y z + c x (y + z) := by
  have key : ∀ x y z : G,
      ((TensorComparison.mbta1a (χ₁ := (idComparison G A).hom) (χ₂ := (idComparison G A).hom)
          (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
          (fun x y => DiscDeloop.isoOf (c x.pt y.pt))
          (fun x y z => DiscDeloop.isoOf (w₁ x.pt y.pt z.pt)) ⟨x⟩ ⟨y⟩ ⟨z⟩).hom =
        (TensorComparison.mbta1b (χ₁ := (idComparison G A).hom) (χ₂ := (idComparison G A).hom)
          (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
          (fun x y => DiscDeloop.isoOf (c x.pt y.pt))
          (fun x y z => DiscDeloop.isoOf (w₂ x.pt y.pt z.pt)) ⟨x⟩ ⟨y⟩ ⟨z⟩).hom) ↔
      c x y + c (x + y) z + w₁ x y z = w₂ x y z + c y z + c x (y + z) := fun x y z => by
    refine Iff.trans ⟨congrArg (DiscDeloop.val A), DiscDeloop.val_injective⟩ ?_
    simp [TensorComparison.mbta1a, TensorComparison.mbta1b, TensorComparison.splitTensorMod,
      id_naturality_discDeloop_val, add_assoc]
  exact ⟨fun h x y z => (key x y z).1 (h _ _ _), fun h X Y Z => (key _ _ _).2 (h _ _ _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the identity transformation of the delooping, (BTA1) for `Π = c` between braiding cells
`u₁`, `u₂` says that `u₂ + c` at `(a, b)` is `c` at `(b, a)` plus `u₁` at `(a, b)`. -/
theorem component_bta1_discDeloop_iff (c u₁ u₂ : G → G → A) :
    TensorComparison.BraidingCompatible (Br := DiscDeloop.braided G A)
        (Br' := DiscDeloop.braided G A) (χ₁ := (idComparison G A).hom)
        (χ₂ := (idComparison G A).hom) (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
        (fun x y => DiscDeloop.isoOf (c x.pt y.pt)) (fun x y => DiscDeloop.isoOf (u₁ x.pt y.pt))
        (fun x y => DiscDeloop.isoOf (u₂ x.pt y.pt)) ↔
      ∀ a b, u₂ a b + c a b = c b a + u₁ a b := by
  constructor
  · intro h a b
    have := congrArg (DiscDeloop.val A) (h ⟨a⟩ ⟨b⟩)
    simpa [braided, id_naturality_discDeloop_val] using this
  · intro h X Y
    apply DiscDeloop.val_injective
    simpa [braided, id_naturality_discDeloop_val] using h X.pt Y.pt

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity of the delooping of `ℤ × ℤ` with braiding cell a pairing `v`. -/
def pairingBraidedHom (v : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) :
    BraidedMonoidalHomomorphism (DiscDeloop.braided (ℤ × ℤ) ℤ) (DiscDeloop.braided (ℤ × ℤ) ℤ)
      (MB := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
      (MB' := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) where
  toMonoidalHomomorphism := BraidedHomomorphismSanity.pairingHom
  u X Y := DiscDeloop.isoOf (v X.pt Y.pt)
  u_naturality {X Y X' Y'} f g := by
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g
    apply DiscDeloop.val_injective
    simp [BraidedHomomorphismSanity.pairingHom, tensorComparisonNat, Pseudofunctor.mapSquare,
      idComparison_discDeloop_val, braided]
  bha1 X Y Z := by
    apply DiscDeloop.val_injective
    simp [TensorComparison.bha1a, TensorComparison.bha1b, BraidedHomomorphismSanity.pairingHom,
      tensorComparisonNat, Pseudofunctor.mapComp₃, idComparison_discDeloop_val, braided,
      strictMonoidal]
    abel
  bha2 X Y Z := by
    apply DiscDeloop.val_injective
    simp [TensorComparison.bha2a, TensorComparison.bha2b, TensorComparison.ωStar,
      BraidedHomomorphismSanity.pairingHom, tensorComparisonNat, Pseudofunctor.mapComp₃,
      idComparison_discDeloop_val, braided, strictMonoidal]

/-- The commutator `(a, b) ↦ b₁ a₂ - a₁ b₂` of the pairing `a₁ b₂`. -/
def commutatorPairing : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  DiscDeloop.upperPairing.flip - DiscDeloop.upperPairing

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity transformation with `Π = a₁ b₂` and `M = 0` is a braided monoidal
transformation from zero braiding cells to the commutator of that pairing, although `Π` is
not symmetric, and is none to zero braiding cells. -/
theorem exists_braidedMonoidalTransformation_pairing :
    (∃ θ : BraidedMonoidalTransformation (pairingBraidedHom 0)
        (pairingBraidedHom commutatorPairing),
      ∀ X Y, DiscDeloop.val ℤ (θ.tensorMod X Y).hom = X.pt.1 * Y.pt.2) ∧
    ¬ TensorComparison.BraidingCompatible
      (χ₁ := (pairingBraidedHom 0).χ.hom) (χ₂ := (pairingBraidedHom 0).χ.hom)
      (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
      (fun X Y => DiscDeloop.isoOf (X.pt.1 * Y.pt.2)) (pairingBraidedHom 0).u
      (pairingBraidedHom 0).u := by
  refine ⟨⟨{ toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id _)
             tensorMod := fun X Y => DiscDeloop.isoOf (X.pt.1 * Y.pt.2)
             tensorMod_naturality := ?_
             unitMod := DiscDeloop.isoOf 0
             mbta1 := ?_
             mbta2 := ?_
             mbta3 := ?_
             bta1 := ?_ }, fun _ _ => rfl⟩, fun h => ?_⟩
  · intro X Y X' Y' f g
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g
    apply DiscDeloop.val_injective
    simp [pairingBraidedHom, BraidedHomomorphismSanity.pairingHom, tensorComparisonNat,
      id_naturality_discDeloop_val, idComparison_discDeloop_val, strictMonoidal]
  · exact (component_mbta1_discDeloop_iff (fun x y : ℤ × ℤ => x.1 * y.2) (fun _ _ _ => (0 : ℤ))
      fun _ _ _ => 0).2 fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring
  · intro X
    apply DiscDeloop.val_injective
    simp [TensorComparison.mbta2a, TensorComparison.mbta2b, TensorComparison.splitTensorMod,
      pairingBraidedHom, BraidedHomomorphismSanity.pairingHom, id_naturality_discDeloop_val,
      strictMonoidal]
  · intro X
    apply DiscDeloop.val_injective
    simp [TensorComparison.mbta3a, TensorComparison.mbta3b, TensorComparison.splitTensorMod,
      pairingBraidedHom, BraidedHomomorphismSanity.pairingHom, id_naturality_discDeloop_val,
      strictMonoidal]
  · refine (component_bta1_discDeloop_iff (fun x y : ℤ × ℤ => x.1 * y.2) (fun _ _ => (0 : ℤ))
      fun a b => commutatorPairing a b).2 fun a b => ?_
    show b.1 * a.2 - a.1 * b.2 + a.1 * b.2 = b.1 * a.2 + 0
    ring
  · exact absurd ((component_bta1_discDeloop_iff (fun x y : ℤ × ℤ => x.1 * y.2)
      (fun _ _ => (0 : ℤ)) fun _ _ => 0).1 h (1, 0) (0, 1)) (by decide)

set_option backward.isDefEq.respectTransparency false in
/-- (MBTA2) on a discrete delooping: an equation at every object. -/
theorem component_mbta2_discDeloop_iff (c : G → G → A) (e : A) (g₁ g₂ : G → A) :
    TensorComparison.MBTA2 (χ₁ := (DiscDeloop.idComparison G A).hom) (χ₂ := (DiscDeloop.idComparison G A).hom)
        (U := DiscDeloop.tensorUnit G A) (U' := DiscDeloop.tensorUnit G A)
        (ι₁ := 𝟙 (DiscDeloop.tensorUnit G A).unit) (ι₂ := 𝟙 (DiscDeloop.tensorUnit G A).unit)
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
        (fun x y => DiscDeloop.isoOf (c x.pt y.pt)) (DiscDeloop.isoOf e)
        (fun x => DiscDeloop.isoOf (g₁ x.pt)) (fun x => DiscDeloop.isoOf (g₂ x.pt)) ↔
      ∀ x, c 0 x - g₁ x = e - g₂ x := by
  constructor
  · intro h x
    have := congrArg (DiscDeloop.val A) (h ⟨x⟩)
    simpa [TensorComparison.mbta2a, TensorComparison.mbta2b, TensorComparison.splitTensorMod,
      id_naturality_discDeloop_val, sub_eq_add_neg] using this
  · intro h X
    apply DiscDeloop.val_injective
    simpa [TensorComparison.mbta2a, TensorComparison.mbta2b, TensorComparison.splitTensorMod,
      id_naturality_discDeloop_val, sub_eq_add_neg] using h X.pt

set_option backward.isDefEq.respectTransparency false in
/-- (MBTA3) on a discrete delooping: an equation at every object. -/
theorem component_mbta3_discDeloop_iff (c : G → G → A) (e : A) (d₁ d₂ : G → A) :
    TensorComparison.MBTA3 (χ₁ := (DiscDeloop.idComparison G A).hom) (χ₂ := (DiscDeloop.idComparison G A).hom)
        (U := DiscDeloop.tensorUnit G A) (U' := DiscDeloop.tensorUnit G A)
        (ι₁ := 𝟙 (DiscDeloop.tensorUnit G A).unit) (ι₂ := 𝟙 (DiscDeloop.tensorUnit G A).unit)
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
        (fun x y => DiscDeloop.isoOf (c x.pt y.pt)) (DiscDeloop.isoOf e)
        (fun x => DiscDeloop.isoOf (d₁ x.pt)) (fun x => DiscDeloop.isoOf (d₂ x.pt)) ↔
      ∀ x, c x 0 + d₁ x = e + d₂ x := by
  constructor
  · intro h x
    have := congrArg (DiscDeloop.val A) (h ⟨x⟩)
    simpa [TensorComparison.mbta3a, TensorComparison.mbta3b, TensorComparison.splitTensorMod,
      id_naturality_discDeloop_val] using this
  · intro h X
    apply DiscDeloop.val_injective
    simpa [TensorComparison.mbta3a, TensorComparison.mbta3b, TensorComparison.splitTensorMod,
      id_naturality_discDeloop_val] using h X.pt

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity homomorphism of the delooping with constraint cells the coboundary of a
function `c` on pairs and a value `e`: associativity cells
`c_{b,c} + c_{a,b+c} - c_{a,b} - c_{a+b,c}` and unit cells `c_{0,a} - e` and `e - c_{a,0}`. -/
def coboundaryHom (c : G → G → A) (e : A) :
    MonoidalHomomorphism (DiscDeloop.strictMonoidal G A) (DiscDeloop.strictMonoidal G A) where
  toPseudofunctor := Pseudofunctor.id _
  χ := DiscDeloop.idComparison G A
  ι := Bicategory.Equivalence.id (⟨0⟩ : DiscDeloop G A)
  ω X Y Z := DiscDeloop.isoOf
    (c Y.pt Z.pt + c X.pt (Y.pt + Z.pt) - c X.pt Y.pt - c (X.pt + Y.pt) Z.pt)
  ω_naturality {X Y Z X' Y' Z'} f g h := by
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g; obtain ⟨rfl⟩ := h
    apply DiscDeloop.val_injective
    simp [tensorComparisonNat, Pseudofunctor.mapSquare, idComparison_discDeloop_val,
      strictMonoidal]
  γ X := DiscDeloop.isoOf (c 0 X.pt - e)
  γ_naturality {X X'} f := by
    obtain ⟨rfl⟩ := f
    apply DiscDeloop.val_injective
    simp [tensorComparisonNat, Pseudofunctor.mapSquare, idComparison_discDeloop_val,
      strictMonoidal]
  δ X := DiscDeloop.isoOf (e - c X.pt 0)
  δ_naturality {X X'} f := by
    obtain ⟨rfl⟩ := f
    apply DiscDeloop.val_injective
    simp [tensorComparisonNat, Pseudofunctor.mapSquare, idComparison_discDeloop_val,
      strictMonoidal]
  hta1 := (MonoidalHomomorphismSanity.component_hta1_discDeloop_iff
    (fun _ _ _ _ => (0 : A)) (fun _ _ _ _ => (0 : A))
    fun x y z => c y z + c x (y + z) - c x y - c (x + y) z).2 fun a b d f => by
      simp only [add_assoc]
      abel
  hta2 := (MonoidalHomomorphismSanity.component_hta2_discDeloop_iff
    (fun _ _ => (0 : A)) (fun _ _ => (0 : A))
    (fun _ _ => (0 : A)) (fun _ _ => (0 : A)) (fun _ _ => (0 : A)) (fun _ _ => (0 : A))
    (fun x y z => c y z + c x (y + z) - c x y - c (x + y) z) (fun x => c 0 x - e)
    fun x => e - c x 0).2 fun a b => by
      simp only [zero_add, add_zero]
      abel

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pattern of Proposition 2.77: a homomorphism with coherence cells other than identities is
joined to the strict one on the same assignment by a monoidal transformation whose `Π` and `M`
are read from those cells. -/
theorem exists_monoidalTransformation_to_strict (c : G → G → A) (e : A) :
    ∃ θ : MonoidalTransformation (coboundaryHom c e) (coboundaryHom (fun _ _ => (0 : A)) 0),
      (∀ X Y, DiscDeloop.val A (θ.tensorMod X Y).hom = c X.pt Y.pt) ∧
        DiscDeloop.val A θ.unitMod.hom = e := by
  refine ⟨{ toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id _)
            tensorMod := fun X Y => DiscDeloop.isoOf (c X.pt Y.pt)
            tensorMod_naturality := ?_
            unitMod := DiscDeloop.isoOf e
            mbta1 := ?_
            mbta2 := ?_
            mbta3 := ?_ }, fun _ _ => rfl, rfl⟩
  · intro X Y X' Y' f g
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g
    apply DiscDeloop.val_injective
    simp [coboundaryHom, tensorComparisonNat, id_naturality_discDeloop_val,
      idComparison_discDeloop_val, strictMonoidal]
  · exact (component_mbta1_discDeloop_iff c
      (fun x y z => c y z + c x (y + z) - c x y - c (x + y) z) fun _ _ _ => 0 + 0 - 0 - 0).2
      fun x y z => by abel
  · exact (component_mbta2_discDeloop_iff c e (fun x => c 0 x - e) fun _ => 0 - 0).2
      fun x => by abel
  · exact (component_mbta3_discDeloop_iff c e (fun x => e - c x 0) fun _ => 0 - 0).2
      fun x => by abel

/-- On `ℤ` with `c = a² b` the coherence cells so trivialised are not identities:
`ω_{1,1,1} = -2`. -/
theorem coboundaryHom_example :
    DiscDeloop.val ℤ ((coboundaryHom (fun a b : ℤ => a * a * b) 0).ω ⟨1⟩ ⟨1⟩ ⟨1⟩).hom = -2 := rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homomorphism of the delooping on the identity assignment with cells `ω = w`, `γ = g`,
`δ = d`, which satisfy the equations of (HTA1) and (HTA2). -/
def cellsHom (w : G → G → G → A) (g d : G → A)
    (hw : ∀ x y z t, w x y z + w x (y + z) t + w y z t = w (x + y) z t + w x y (z + t))
    (hu : ∀ x y, w x 0 y = g y + d x) :
    MonoidalHomomorphism (DiscDeloop.strictMonoidal G A) (DiscDeloop.strictMonoidal G A) where
  toPseudofunctor := Pseudofunctor.id _
  χ := DiscDeloop.idComparison G A
  ι := Bicategory.Equivalence.id (⟨0⟩ : DiscDeloop G A)
  ω X Y Z := DiscDeloop.isoOf (w X.pt Y.pt Z.pt)
  ω_naturality {X Y Z X' Y' Z'} f g h := by
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g; obtain ⟨rfl⟩ := h
    apply DiscDeloop.val_injective
    simp [tensorComparisonNat, Pseudofunctor.mapSquare, idComparison_discDeloop_val,
      strictMonoidal]
  γ X := DiscDeloop.isoOf (g X.pt)
  γ_naturality {X X'} f := by
    obtain ⟨rfl⟩ := f
    apply DiscDeloop.val_injective
    simp [tensorComparisonNat, Pseudofunctor.mapSquare, idComparison_discDeloop_val,
      strictMonoidal]
  δ X := DiscDeloop.isoOf (d X.pt)
  δ_naturality {X X'} f := by
    obtain ⟨rfl⟩ := f
    apply DiscDeloop.val_injective
    simp [tensorComparisonNat, Pseudofunctor.mapSquare, idComparison_discDeloop_val,
      strictMonoidal]
  hta1 := (MonoidalHomomorphismSanity.component_hta1_discDeloop_iff
    (fun _ _ _ _ => (0 : A)) (fun _ _ _ _ => (0 : A)) w).2 fun a b c e => by
      simpa using hw a b c e
  hta2 := (MonoidalHomomorphismSanity.component_hta2_discDeloop_iff
    (fun _ _ => (0 : A)) (fun _ _ => (0 : A))
    (fun _ _ => (0 : A)) (fun _ _ => (0 : A)) (fun _ _ => (0 : A)) (fun _ _ => (0 : A))
    w g d).2 fun a b => by simpa using hu a b

/-- The cells `Π` of the comparison with the restriction to the generator `1` of `ℕ`: at `(a, b)`
the inverse of `δ_a` and the associativity cells `ω_{a,j,1}` for `j < b`. -/
def restrictionCells (w : ℕ → ℕ → ℕ → A) (d : ℕ → A) (a b : ℕ) : A :=
  -d a + ∑ j ∈ Finset.range b, w a j 1

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The example of the proof of Proposition 2.77 with cells other than identities: on the free
monoid `ℕ` on one generator every homomorphism on the identity assignment is joined to the strict
one by a monoidal transformation with identity components, whose `Π` is built from `δ` and `ω`
by induction on the second word and whose `M` is zero. -/
theorem exists_monoidalTransformation_restriction (w : ℕ → ℕ → ℕ → A) (g d : ℕ → A)
    (hw : ∀ x y z t, w x y z + w x (y + z) t + w y z t = w (x + y) z t + w x y (z + t))
    (hu : ∀ x y, w x 0 y = g y + d x) :
    ∃ θ : MonoidalTransformation (cellsHom w g d hw hu)
        (coboundaryHom (fun _ _ : ℕ => (0 : A)) 0),
      (∀ X Y, DiscDeloop.val A (θ.tensorMod X Y).hom = restrictionCells w d X.pt Y.pt) ∧
        DiscDeloop.val A θ.unitMod.hom = 0 := by
  have h0 : w 0 0 0 = 0 := by simpa using hw 0 0 0 0
  have hgd : g 0 + d 0 = 0 := (hu 0 0).symm.trans h0
  have hright : ∀ x y, w x y 0 = d (x + y) - d y := fun x y => by
    have := hw x y 0 0
    rw [add_zero, add_zero, hu, hu] at this
    rw [← sub_eq_zero] at this ⊢
    exact (by abel : w x y 0 - (d (x + y) - d y) =
      w x y 0 + w x y 0 + (g 0 + d y) - (g 0 + d (x + y) + w x y 0)).trans this
  have hsum : ∀ z, ∑ j ∈ Finset.range z, w 0 j 1 = g z - g 0 := fun z => by
    induction z with
    | zero => simp
    | succ z ih =>
      rw [Finset.sum_range_succ, ih]
      have := hw 0 0 z 1
      simp only [zero_add, hu] at this
      rw [← sub_eq_zero] at this ⊢
      exact (by abel : g z - g 0 + w 0 z 1 - (g (z + 1) - g 0) =
        g z + d 0 + w 0 z 1 + w 0 z 1 - (w 0 z 1 + (g (z + 1) + d 0))).trans this
  refine ⟨{ toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id _)
            tensorMod := fun X Y => DiscDeloop.isoOf (restrictionCells w d X.pt Y.pt)
            tensorMod_naturality := ?_
            unitMod := DiscDeloop.isoOf 0
            mbta1 := ?_
            mbta2 := ?_
            mbta3 := ?_ }, fun _ _ => rfl, rfl⟩
  · intro X Y X' Y' f g
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g
    apply DiscDeloop.val_injective
    simp [cellsHom, coboundaryHom, tensorComparisonNat, id_naturality_discDeloop_val,
      idComparison_discDeloop_val, strictMonoidal]
  · refine (component_mbta1_discDeloop_iff (restrictionCells w d) w
      fun _ _ _ => 0 + 0 - 0 - 0).2 fun x y z => ?_
    induction z with
    | zero =>
      simp only [restrictionCells, Finset.sum_range_zero, add_zero, hright]
      abel
    | succ z ih =>
      simp only [restrictionCells, ← add_assoc, Finset.sum_range_succ] at ih ⊢
      have hh := hw x y z 1
      rw [← sub_eq_zero] at ih hh ⊢
      refine Eq.trans ?_ ((congrArg₂ (fun a b : A => a - b) ih hh).trans (sub_zero 0))
      abel
  · exact (component_mbta2_discDeloop_iff (restrictionCells w d) 0 g fun _ => 0 - 0).2 fun x => by
      simp only [restrictionCells, hsum]
      rw [← sub_eq_zero]
      exact (by abel : -d 0 + (g x - g 0) - g x - (0 - (0 - 0)) = -(g 0 + d 0)).trans
        (by rw [hgd, neg_zero])
  · exact (component_mbta3_discDeloop_iff (restrictionCells w d) 0 d fun _ => 0 - 0).2 fun x => by
      simp [restrictionCells]

/-- The unit axioms are asked at every object, not at the unit alone. -/
theorem not_mbta2_mbta3_away_from_unit :
    ¬ TensorComparison.MBTA2 (χ₁ := (DiscDeloop.idComparison ℤ ℤ).hom) (χ₂ := (DiscDeloop.idComparison ℤ ℤ).hom)
        (U := DiscDeloop.tensorUnit ℤ ℤ) (U' := DiscDeloop.tensorUnit ℤ ℤ)
        (ι₁ := 𝟙 (DiscDeloop.tensorUnit ℤ ℤ).unit) (ι₂ := 𝟙 (DiscDeloop.tensorUnit ℤ ℤ).unit)
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
        (fun x y => DiscDeloop.isoOf (x.pt + y.pt)) (DiscDeloop.isoOf (0 : ℤ))
        (fun _ => DiscDeloop.isoOf (0 : ℤ)) (fun _ => DiscDeloop.isoOf (0 : ℤ)) ∧
    ¬ TensorComparison.MBTA3 (χ₁ := (DiscDeloop.idComparison ℤ ℤ).hom) (χ₂ := (DiscDeloop.idComparison ℤ ℤ).hom)
        (U := DiscDeloop.tensorUnit ℤ ℤ) (U' := DiscDeloop.tensorUnit ℤ ℤ)
        (ι₁ := 𝟙 (DiscDeloop.tensorUnit ℤ ℤ).unit) (ι₂ := 𝟙 (DiscDeloop.tensorUnit ℤ ℤ).unit)
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.id _))
        (fun x y => DiscDeloop.isoOf (x.pt + y.pt)) (DiscDeloop.isoOf (0 : ℤ))
        (fun _ => DiscDeloop.isoOf (0 : ℤ)) (fun _ => DiscDeloop.isoOf (0 : ℤ)) :=
  ⟨fun h => absurd ((component_mbta2_discDeloop_iff (fun x y : ℤ => x + y) 0 (fun _ => 0)
      fun _ => 0).1 h 1) (by decide),
    fun h => absurd ((component_mbta3_discDeloop_iff (fun x y : ℤ => x + y) 0 (fun _ => 0)
      fun _ => 0).1 h 1) (by decide)⟩

end DiscDelooping

section BraidedIdentityComposite

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- Every braided monoidal homomorphism between arbitrary braided monoidal bicategories has an
identity braided monoidal transformation: the identity 1-cells satisfy (BTA1). -/
theorem exists_braidedMonoidalTransformation_id (H : BraidedMonoidalHomomorphism Br Br') :
    ∃ θ : BraidedMonoidalTransformation H H, ∀ A : M, θ.app A = 𝟙 (H.obj A) := by
  refine ⟨{ MonoidalTransformation.ofData
      (SymBicatGeneral.idMTD H.toMonoidalHomomorphism.toMonoidalHomomorphismData)
      (SymBicatGeneral.isMonoidalTransformation_idMTD _) with bta1 := ?_ }, fun _ => rfl⟩
  intro A B
  refine SymBicatGeneral.aux1_core_id_bta1 (MB'.tensorIdIso (H.obj A) (H.obj B))
    (MB'.tensorIdIso (H.obj B) (H.obj A)) (H.u A B)
    (Br'.braiding.bNat (𝟙 (H.obj A)) (𝟙 (H.obj B))) ?_
  have hG : (((Bicategory.Prod.swap M' M').toPseudofunctor.comp MB'.tensor).mapId
      (H.obj A, H.obj B)).inv ≫ (MB'.tensorIdIso (H.obj B) (H.obj A)).hom = 𝟙 _ := by
    simp only [Pseudofunctor.comp_mapId]
    have h₀ : (MB'.tensor.map₂Iso ((Bicategory.Prod.swap M' M').mapId
        (H.obj A, H.obj B))).inv = 𝟙 _ := MB'.tensor.map₂_id _
    erw [Iso.trans_inv, Category.assoc, h₀, Category.id_comp, Iso.inv_hom_id]
  show (Br'.braiding.hom.naturality (𝟙 (H.obj A, H.obj B))).hom ≫ _ = _
  rw [Pseudofunctor.StrongTrans.naturality_id_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp, hG, whiskerLeft_id,
    Category.comp_id]
  rfl

/-- Braided monoidal transformations between arbitrary braided monoidal bicategories compose
(Definition 2.10): the pasted cells again satisfy (BTA1). -/
theorem exists_braidedMonoidalTransformation_comp {H₁ H₂ H₃ : BraidedMonoidalHomomorphism Br Br'}
    (θ : BraidedMonoidalTransformation H₁ H₂) (θ' : BraidedMonoidalTransformation H₂ H₃) :
    ∃ τ : BraidedMonoidalTransformation H₁ H₃, ∀ A : M, τ.app A = θ.app A ≫ θ'.app A := by
  refine ⟨{ MonoidalTransformation.ofData (SymBicatGeneral.compMTD
      θ.toMonoidalTransformation.toMonoidalTransformationData
      θ'.toMonoidalTransformation.toMonoidalTransformationData)
      (SymBicatGeneral.isMonoidalTransformation_compMTD _ _
        θ.toMonoidalTransformation.isMonoidalTransformation
        θ'.toMonoidalTransformation.isMonoidalTransformation) with bta1 := ?_ }, fun _ => rfl⟩
  intro A B
  have key := SymBicatGeneral.aux3_core_comp_bta1 (tensorator MB'.tensor _ _ _ _)
    (tensorator MB'.tensor _ _ _ _) (H₁.u A B) (H₂.u A B) (H₃.u A B) (θ.tensorMod A B)
    (θ'.tensorMod A B) (θ.tensorMod B A) (θ'.tensorMod B A)
    (θ.naturality (Br.braiding.bApp A B)) (θ'.naturality (Br.braiding.bApp A B))
    (Br'.braiding.bNat (θ.app A) (θ.app B)) (Br'.braiding.bNat (θ'.app A) (θ'.app B))
    ((SymBicatGeneral.compMTD θ.toMonoidalTransformation.toMonoidalTransformationData
      θ'.toMonoidalTransformation.toMonoidalTransformationData).naturality (Br.braiding.bApp A B))
    (by simp [SymBicatGeneral.compMTD, Pseudofunctor.StrongTrans.vcomp]; rfl)
    (θ.bta1 A B) (θ'.bta1 A B)
  have hb : (Br'.braiding.bNat (θ.app A ≫ θ'.app A) (θ.app B ≫ θ'.app B)).hom =
      (tensorator MB'.tensor (θ.app A) (θ'.app A) (θ.app B) (θ'.app B)).inv ▷
          Br'.braiding.bApp (H₃.obj A) (H₃.obj B) ≫ (α_ _ _ _).hom ≫
        MB'.tensorHom (θ.app A) (θ.app B) ◁ (Br'.braiding.bNat (θ'.app A) (θ'.app B)).hom ≫
        (α_ _ _ _).inv ≫
        (Br'.braiding.bNat (θ.app A) (θ.app B)).hom ▷ MB'.tensorHom (θ'.app B) (θ'.app A) ≫
        (α_ _ _ _).hom ≫ Br'.braiding.bApp (H₁.obj A) (H₁.obj B) ◁
          (tensorator MB'.tensor (θ.app B) (θ'.app B) (θ.app A) (θ'.app A)).hom := by
    refine (Pseudofunctor.StrongTrans.naturality_comp_hom Br'.braiding.hom
      (θ.app A ×ₘ θ.app B) (θ'.app A ×ₘ θ'.app B)).trans ?_
    simp [tensorator, Braiding.bNat, Braiding.bApp, Bicategory.Prod.swap, StrictPseudofunctor.mk']
    erw [Iso.trans_inv, Iso.refl_inv, Category.comp_id]
    rfl
  rw [← hb] at key
  exact key

end BraidedIdentityComposite

section BraidedNatTrans

open MonoidalCategory LocallyDiscrete Functor.LaxMonoidal BraidedHomomorphismSanity

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- A monoidal natural transformation between braided monoidal functors, of braided and not
necessarily symmetric categories, is a braided monoidal transformation. -/
theorem exists_braidedMonoidalTransformation_natTrans :
    ∃ θ : BraidedMonoidalTransformation (ofBraidedFunctor F) (ofBraidedFunctor G),
      ∀ X : C, (θ.app ⟨X⟩).as = τ.app X :=
  ⟨{ toStrongTrans := LocallyDiscrete.transOfNat (F := F.toPseudofunctor) (G := G.toPseudofunctor)
        (fun a => τ.app a.as) (fun f => τ.naturality f.as)
     tensorMod := fun A B => LocallyDiscrete.isoOfEq (by
       show (τ.app A.as ⊗ₘ τ.app B.as) ≫ μ G A.as B.as = μ F A.as B.as ≫ τ.app (A.as ⊗ B.as)
       rw [NatTrans.IsMonoidal.tensor])
     tensorMod_naturality := fun _ _ => Subsingleton.elim _ _
     unitMod := LocallyDiscrete.isoOfEq (by
       show ε F ≫ τ.app (𝟙_ C) = ε G
       rw [NatTrans.IsMonoidal.unit])
     mbta1 := fun _ _ _ => Subsingleton.elim _ _
     mbta2 := fun _ => Subsingleton.elim _ _
     mbta3 := fun _ => Subsingleton.elim _ _
     bta1 := fun _ _ => Subsingleton.elim _ _ }, fun _ => rfl⟩

end BraidedNatTrans

section Connected

open ConnectedIntegerModel BraidedHomomorphismSanity

/-- The cells `Π` form a modification: on the connected model of integers, where every two
objects are joined by a 1-cell, a monoidal transformation of the identity whose naturality cells
have value zero has tensor cells of one value at all pairs of objects. -/
theorem val_tensorMod_eq_of_connected
    (θ : MonoidalTransformation (MB := kM) (MB' := kM) connectedHom connectedHom)
    (hθ : ∀ {X Y : KObj} (f : X ⟶ Y), val (θ.naturality f).hom = 0) (A B A' B' : KObj) :
    val (θ.tensorMod A B).hom = val (θ.tensorMod A' B').hom := by
  have e := congrArg val (θ.tensorMod_naturality (oneCell A A' 0) (oneCell B B' 0))
  exact (((val_comp_left_eq (val_whiskerLeft_eq _ rfl)
    (val_pasteNat_zero (val_kχ_naturality _) (hθ _))).symm.trans e).trans
      (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (hθ _) (hθ _))
        (val_kχ_naturality _)) (val_whiskerRight_eq rfl _))).symm

end Connected

end CategoryTheory.Bicategory.MonoidalTransformationSanity
