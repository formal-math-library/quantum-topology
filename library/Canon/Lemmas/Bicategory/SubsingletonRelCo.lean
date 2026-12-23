/-
The symmetric monoidal bicategory of relations between sets with at most one element, with the
inclusions of relations reversed.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Relations between sets with at most one element, with reversed inclusions

The bicategory `SubsingletonRelCo.relCo` has two objects, the empty set `0` and the point `1`;
its 1-cells are the relations, and there is one 2-cell `f ⟶ g` when the relation of `f`
contains that of `g`: it is the bicategory of relations between sets with at most one element
with its 2-cells reversed.  The product of sets makes it symmetric monoidal.  Reversing the
2-cells exchanges left and right adjoints, so a relation has a left adjoint here exactly when
it is a map.  It is a model in which an object has a dual whose evaluation has no right
adjoint:

* `SubsingletonRelCo.relCoM`, `SubsingletonRelCo.relCoSm`, `SubsingletonRelCo.relCoSym`: the
  monoidal and the symmetric monoidal structure, and the bundle.
* `SubsingletonRelCo.emptyPair`: the empty set is its own dual.
* `SubsingletonRelCo.isEmpty_rightAdjoint_ev_of_left`: the evaluation of a dual pair whose left
  object is the empty set has no right adjoint.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SubsingletonRelCo

open MonoidalBicategory TensorAssociator TensorUnit

/-- In `ZMod 2` a product is `1` exactly when both factors are. -/
theorem mul_eq_one_iff (x y : ZMod 2) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  revert x y; decide

/-- The hom-category of relations `a → b` between sets with at most one element: a label
`f : ZMod 2` stands for the relation that is full when `f = 1` and `a`, `b` are points and
empty otherwise, and there is one 2-cell `f ⟶ g` when that relation contains the one of
`g`. -/
abbrev homCat (a b : ZMod 2) : Category.{0} (ZMod 2) where
  Hom f g := PLift (a = 1 → b = 1 → g = 1 → f = 1)
  id _ := ⟨fun _ _ h => h⟩
  comp p q := ⟨fun ha hb h => p.down ha hb (q.down ha hb h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The invertible 2-cell between relations `a → b` with the same graph. -/
def isoOf {a b : ZMod 2} {f g : ZMod 2} (h : a = 1 → b = 1 → (f = 1 ↔ g = 1)) :
    @Iso (ZMod 2) (homCat a b) f g :=
  letI := homCat a b
  ⟨⟨fun ha hb hg => (h ha hb).2 hg⟩, ⟨fun ha hb hf => (h ha hb).1 hf⟩, rfl, rfl⟩

/-- The invertible 2-cell between equal labels. -/
def isoOfEq {a b : ZMod 2} {f g : ZMod 2} (h : f = g) : @Iso (ZMod 2) (homCat a b) f g :=
  isoOf fun _ _ => h ▸ Iff.rfl

/-- Whiskering on the left preserves inclusions of relations. -/
theorem gate_whiskerLeft (a b c f g h : ZMod 2) (η : b = 1 → c = 1 → h = 1 → g = 1) :
    a = 1 → c = 1 → f * b * h = 1 → f * b * g = 1 := by
  intro _ hc hfh
  rw [mul_eq_one_iff, mul_eq_one_iff] at hfh ⊢
  exact ⟨hfh.1, η hfh.1.2 hc hfh.2⟩

/-- Whiskering on the right preserves inclusions of relations. -/
theorem gate_whiskerRight (a b c f g h : ZMod 2) (η : a = 1 → b = 1 → g = 1 → f = 1) :
    a = 1 → c = 1 → g * b * h = 1 → f * b * h = 1 := by
  intro ha _ hgh
  rw [mul_eq_one_iff, mul_eq_one_iff] at hgh ⊢
  exact ⟨⟨η ha hgh.1.2 hgh.1.1, hgh.1.2⟩, hgh.2⟩

/-- The product of sets preserves inclusions of relations. -/
theorem gate_tensor (a a' b b' f f' g g' : ZMod 2) (η : a = 1 → b = 1 → g = 1 → f = 1)
    (η' : a' = 1 → b' = 1 → g' = 1 → f' = 1) :
    a * a' = 1 → b * b' = 1 → g * g' = 1 → f * f' = 1 := by
  intro ha hb hg
  rw [mul_eq_one_iff] at ha hb hg ⊢
  exact ⟨η ha.1 hb.1 hg.1, η' ha.2 hb.2 hg.2⟩

/-- The bicategory of relations between sets with at most one element (`0` the empty set, `1`
a point) with reversed inclusions: 1-cells are labels, composition is relational composition
through the middle object, and a 2-cell `f ⟶ g` says that `f` contains `g`. -/
abbrev relCo : Bicategory.{0, 0} (ZMod 2) where
  Hom _ _ := ZMod 2
  id _ := 1
  comp := fun {_ b _} f g => f * b * g
  homCategory a b := homCat a b
  whiskerLeft := fun {a b c} f {g h} η => ⟨gate_whiskerLeft a b c f g h η.down⟩
  whiskerRight := fun {a b c} {f g} η h => ⟨gate_whiskerRight a b c f g h η.down⟩
  associator := fun {_ b c _} f g h =>
    isoOfEq (show f * b * g * c * h = f * b * (g * c * h) by ring)
  leftUnitor := fun {a _} f => isoOf (by intro ha _; rw [ha, one_mul, one_mul])
  rightUnitor := fun {_ b} f => isoOf (by intro _ hb; rw [hb, mul_one, mul_one])
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := rfl
  comp_whiskerLeft _ _ _ _ _ := rfl
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := rfl
  whiskerRight_comp _ _ _ := rfl
  whisker_assoc _ _ _ _ _ := rfl
  whisker_exchange _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

attribute [local instance] relCo

/-- The label of a relation `a → b`, as an element of `ZMod 2`. -/
abbrev lab {a b : ZMod 2} (f : a ⟶ b) : ZMod 2 := f

/-- The product of sets, on objects and relations. -/
def tensor : ZMod 2 × ZMod 2 ⥤ᵖ ZMod 2 where
  obj a := a.1 * a.2
  map f := lab f.1 * lab f.2
  map₂ η := ⟨gate_tensor _ _ _ _ _ _ _ _ η.1.down η.2.down⟩
  mapId _ := isoOfEq (mul_one 1)
  mapComp := fun {_ b _} f g => isoOfEq
    (show (lab f.1 * b.1 * lab g.1) * (lab f.2 * b.2 * lab g.2) =
      (lab f.1 * lab f.2) * (b.1 * b.2) * (lab g.1 * lab g.2) by ring)
  map₂_id _ := rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The naturality square of a transformation with identity components. -/
theorem gate_nat (x y m : ZMod 2) : x = 1 → y = 1 → (m * y * 1 = 1 ↔ 1 * x * m = 1) := by
  revert x y m; decide

/-- Strong transformations into the model with identity components, between pseudofunctors
that agree on objects and on labels. -/
def trans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ ZMod 2} (hc : ∀ a, F.obj a = G.obj a)
    (hFG : ∀ {a b : B} (f : a ⟶ b), lab (F.map f) = lab (G.map f)) : F ⟶ G where
  app _ := (1 : ZMod 2)
  naturality := fun {a b} f =>
    isoOf (f := lab (F.map f) * F.obj b * 1) (g := 1 * G.obj a * lab (G.map f)) (by
      rw [hc a, hc b, hFG f]
      exact gate_nat _ _ _)
  naturality_naturality _ := rfl
  naturality_id _ := rfl
  naturality_comp _ _ := rfl

/-- Isomorphic strong transformations into the model. -/
def modIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ ZMod 2} {η θ : F ⟶ G}
    (h : ∀ a, F.obj a = 1 → G.obj a = 1 → (lab (η.app a) = 1 ↔ lab (θ.app a) = 1)) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => isoOf (h a)) (fun _ => rfl)

/-- Equivalences of pseudofunctors into the model, with identity components both ways. -/
def equiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ ZMod 2) (hc : ∀ a, F.obj a = G.obj a)
    (hFG : ∀ {a b : B} (f : a ⟶ b), lab (F.map f) = lab (G.map f)) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := trans hc hFG)
    (g := trans (fun a => (hc a).symm) (fun f => (hFG f).symm))
    (modIso fun a ha _ => by
      change (1 : ZMod 2) = 1 ↔ 1 * G.obj a * 1 = 1
      rw [← hc a, ha]; decide)
    (modIso fun a _ ha => by
      change 1 * F.obj a * 1 = 1 ↔ (1 : ZMod 2) = 1
      rw [hc a, ha]; decide)

/-- Tensor and associator of the model. -/
def relCoS : TensorAssociator (ZMod 2) :=
  ⟨tensor, equiv _ _ (fun a => mul_assoc a.1.1 a.1.2 a.2)
    (fun f => mul_assoc (lab f.1.1) (lab f.1.2) (lab f.2))⟩

/-- Pentagonator of the model. -/
def relCoπ : Pentagonator relCoS :=
  ⟨fun A B C D => isoOf (by revert A B C D; decide), fun _ _ _ _ => rfl⟩

/-- The associahedron axiom holds in the model. -/
theorem relCoπ_associahedron : relCoπ.Associahedron := fun _ _ _ _ _ => rfl

/-- Unit (the point) and unitors of the model. -/
def relCoU : TensorUnit relCoS :=
  ⟨1, equiv _ _ (fun a => one_mul a) (fun f => one_mul (lab f)),
    equiv _ _ (fun a => mul_one a) (fun f => mul_one (lab f))⟩

/-- 2-unitors of the model. -/
def relCoν : TwoUnitors relCoU :=
  ⟨fun A B => isoOf (by revert A B; decide), fun _ _ => rfl,
    fun A B => isoOf (by revert A B; decide), fun _ _ => rfl,
    fun A B => isoOf (by revert A B; decide), fun _ _ => rfl⟩

/-- The braiding of the model, the swap of the factors of a product of sets. -/
def relCoβ : Braiding relCoS :=
  equiv _ _ (fun a => mul_comm a.1 a.2) (fun f => mul_comm (lab f.1) (lab f.2))

/-- The monoidal bicategory of relations between sets with at most one element, with reversed
inclusions. -/
def relCoM : MonoidalBicategory (ZMod 2) where
  toTensorAssociator := relCoS
  pentagonator := relCoπ
  associahedron := relCoπ_associahedron
  tensorUnit := relCoU
  twoUnitors := relCoν
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The symmetric monoidal structure of the model (the swap of factors). -/
def relCoSm : SymmetricMonoidalBicategory relCoM.toTensorAssociator relCoM.pentagonator
    relCoM.associahedron relCoM.tensorUnit relCoM.twoUnitors :=
  ⟨⟨⟨relCoβ, ⟨fun A B C => isoOf (by revert A B C; decide), fun _ _ _ => rfl,
        fun A B C => isoOf (by revert A B C; decide), fun _ _ _ => rfl⟩,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun A B => isoOf (by revert A B; decide), fun _ _ => rfl⟩, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- The empty set `X = 0` with its dual pair: `X^∨ = 0`, `ev : ∅ → 1` and `coev : 1 → ∅` the
empty relations (their labels are immaterial); both cusp composites are endomorphisms of `∅`,
where every two relations agree. -/
def emptyPair : relCoM.DualPair where
  left := 0
  right := 0
  ev := (1 : ZMod 2)
  coev := (1 : ZMod 2)
  cuspLeft := isoOf (by decide)
  cuspRight := isoOf (by decide)

/-- The symmetric monoidal bicategory of relations between sets with at most one element, with
reversed inclusions, bundled. -/
def relCoSym : SymMonBicat.{0, 0, 0} :=
  @SymMonBicat.mk (ZMod 2) relCo relCoM relCoSm.toSyllepticMonoidalBicategory
    relCoSm.symmetric

/-- For every dual pair whose left object is the empty set, the evaluation has no right
adjoint: the counit of the adjunction would put a relation through the empty set above the
identity of the point. -/
theorem isEmpty_rightAdjoint_ev_of_left (P : relCoM.DualPair) (hP : P.left = 0)
    (R : relCoM.tensorUnit.unit ⟶ relCoM.tensorObj P.left P.right) : IsEmpty (P.ev ⊣ R) := by
  refine ⟨fun adj => ?_⟩
  have h : lab R * (P.left * P.right) * lab P.ev = 1 := adj.counit.down rfl rfl rfl
  rw [hP] at h
  revert h
  generalize lab R = x
  generalize lab P.ev = y
  generalize P.right = z
  revert x y z
  decide

end SubsingletonRelCo
