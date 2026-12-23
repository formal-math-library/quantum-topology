import Canon.CategoryTheory.Monoidal.Picard
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
/-!
# Two-vector spaces and higher vector spaces

The bicategory of the two-vector spaces of Kapranov and Voevodsky, with functors as morphisms, and
their higher vector spaces as towers of cells, in which the morphisms are matrices.
-/

open CategoryTheory MonoidalCategory

universe u v w t

/-- An object of the bicategory `Vect₂` of Kapranov–Voevodsky 2-vector spaces over the field `k`:
a natural number `n`, which stands for the category `Vectⁿ`, realised as the category of the
finitely generated modules over the algebra `kⁿ`. -/
structure KV2Vect (k : Type u) [Field k] : Type where
  /-- The number `n` of the coordinates. -/
  rank : ℕ

namespace KV2Vect

variable {k : Type u} [Field k]

/-- The category `Vectⁿ` for which an object stands: the finitely generated modules over `kⁿ`. -/
abbrev Carrier (X : KV2Vect k) : Type (u + 1) := FGModuleCat.{u} (Fin X.rank → k)

/-- The algebra `kⁿ` as a module over itself. -/
abbrev regular (X : KV2Vect k) : X.Carrier := FGModuleCat.of (Fin X.rank → k) (Fin X.rank → k)

/-- A 1-morphism `m ⟶ n` of `Vect₂`: an additive `k`-linear functor `Vectᵐ ⥤ Vectⁿ`. As `kᵐ` is
semisimple, such functors are, up to isomorphism, the `m × n` matrices of finite-dimensional
vector spaces, composed by matrix multiplication with `⊕` and `⊗`. -/
structure Hom (X Y : KV2Vect k) where
  /-- The functor. -/
  functor : X.Carrier ⥤ Y.Carrier
  [additive : functor.Additive]
  [linear : functor.Linear k]

attribute [instance] Hom.additive Hom.linear

instance homCategory (X Y : KV2Vect k) : Category (Hom X Y) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp α β := α ≫ β

/-- The isomorphism of 1-morphisms that a natural isomorphism of their functors gives. -/
def isoMk {X Y : KV2Vect k} {F G : Hom X Y} (e : F.functor ≅ G.functor) : F ≅ G :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

instance bicategory : Bicategory (KV2Vect k) where
  Hom := Hom
  id X := ⟨𝟭 X.Carrier⟩
  comp F G := ⟨F.functor ⋙ G.functor⟩
  homCategory := homCategory
  whiskerLeft F _ _ η := Functor.whiskerLeft F.functor η
  whiskerRight η H := Functor.whiskerRight η H.functor
  associator F G H := isoMk (Functor.associator F.functor G.functor H.functor)
  leftUnitor F := isoMk (Functor.leftUnitor F.functor)
  rightUnitor F := isoMk (Functor.rightUnitor F.functor)
  id_whiskerRight f g := NatTrans.ext (funext fun X => g.functor.map_id (f.functor.obj X))
  comp_whiskerRight _ _ i := NatTrans.ext (funext fun _ => i.functor.map_comp _ _)
  whisker_exchange {_ _ _ f g h i} η θ := NatTrans.ext (funext fun X =>
    (NatTrans.naturality (F := h.functor) (G := i.functor) θ
      (NatTrans.app (F := f.functor) (G := g.functor) η X)).symm)
  pentagon _ _ _ i := NatTrans.ext (funext fun _ => by
    show i.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.comp_id])
  triangle _ g := NatTrans.ext (funext fun _ => by
    show 𝟙 _ ≫ 𝟙 _ = g.functor.map (𝟙 _)
    simp only [Functor.comp_obj, Functor.id_obj, Category.comp_id, CategoryTheory.Functor.map_id])

/-- The functor that takes an endofunctor of `Vectⁿ` to its value at the module `kⁿ`. -/
def endEval (X : KV2Vect k) : (X ⟶ X) ⥤ X.Carrier where
  obj F := F.functor.obj X.regular
  map {F G} η := NatTrans.app (F := F.functor) (G := G.functor) η X.regular

end KV2Vect

/-- The morphisms between the elements of `Obj`: for any two of them a term of `T`, whose cells are
the morphisms from the first to the second, with identities and a composition. No laws are asked. -/
structure GlobularTower.Layer (T : Type (u + 2)) (cells : T → Type (u + 1)) (Obj : Type (u + 1)) :
    Type (u + 2) where
  /-- The term of `T` whose cells are the morphisms between two objects. -/
  hom : Obj → Obj → T
  /-- The identity of an object. -/
  id : ∀ x, cells (hom x x)
  /-- The composite of two morphisms. -/
  comp : ∀ {x y z}, cells (hom x y) → cells (hom y z) → cells (hom x z)

/-- The cells of dimension `1` to `n` over a type of objects: nothing for `n = 0`, and for `n + 1` a
layer in which the morphisms between two objects form a tower of height `n`. -/
def GlobularTower.Struct : ℕ → Type (u + 1) → Type (u + 2)
  | 0, _ => PUnit
  | n + 1, Obj =>
    GlobularTower.Layer (Σ O : Type (u + 1), GlobularTower.Struct n O) Sigma.fst Obj

/-- A tower of cells of height `n`: a type of objects and, if `n` is positive, a tower of height
`n - 1` between any two of them, with identities and compositions. No laws are asked. -/
def GlobularTower (n : ℕ) : Type (u + 2) := Σ Obj : Type (u + 1), GlobularTower.Struct.{u} n Obj

namespace GlobularTower

/-- The objects of a tower. -/
abbrev Obj {n : ℕ} (V : GlobularTower.{u} n) : Type (u + 1) :=
  Sigma.fst (β := GlobularTower.Struct.{u} n) V

/-- The morphisms between the objects of a tower, with their identities and their composition. -/
abbrev layer {n : ℕ} (V : GlobularTower.{u} (n + 1)) :
    Layer (GlobularTower.{u} n) Obj V.Obj :=
  Sigma.snd (β := GlobularTower.Struct.{u} (n + 1)) V

/-- The tower of the morphisms between two objects. -/
abbrev hom {n : ℕ} (V : GlobularTower.{u} (n + 1)) (x y : V.Obj) : GlobularTower.{u} n :=
  V.layer.hom x y

/-- The identity of an object. -/
abbrev id {n : ℕ} (V : GlobularTower.{u} (n + 1)) (x : V.Obj) : (V.hom x x).Obj :=
  V.layer.id x

/-- The composite of two morphisms. -/
abbrev comp {n : ℕ} (V : GlobularTower.{u} (n + 1)) {x y z : V.Obj} (f : (V.hom x y).Obj)
    (g : (V.hom y z).Obj) : (V.hom x z).Obj :=
  V.layer.comp f g

/-- The cells between the families of objects of the towers `G i`: families of cells, composed in
every coordinate. -/
def piStruct {ι : Type} : (n : ℕ) → (G : ι → GlobularTower.{u} n) →
    Struct.{u} n ((i : ι) → (G i).Obj)
  | 0, _ => PUnit.unit
  | n + 1, G =>
    (⟨fun x y => ⟨(i : ι) → ((G i).hom (x i) (y i)).Obj,
        piStruct n fun i => (G i).hom (x i) (y i)⟩,
      fun x i => (G i).id (x i), fun f g i => (G i).comp (f i) (g i)⟩ :
      Layer (GlobularTower.{u} n) Obj ((i : ι) → (G i).Obj))

/-- The product of a family of towers. -/
def pi {ι : Type} {n : ℕ} (G : ι → GlobularTower.{u} n) : GlobularTower.{u} n :=
  ⟨(i : ι) → (G i).Obj, piStruct n G⟩

/-- A zero object, a unit object, a sum and a tensor product for the objects of a tower. No laws are
asked. -/
structure SumTensor {n : ℕ} (V : GlobularTower.{u} n) where
  /-- The zero object. -/
  zero : V.Obj
  /-- The unit object. -/
  unit : V.Obj
  /-- The sum of two objects. -/
  sum : V.Obj → V.Obj → V.Obj
  /-- The tensor product of two objects. -/
  tensor : V.Obj → V.Obj → V.Obj

/-- The tower of the matrices over `V`: its objects are the natural numbers, and the morphisms from
`m` to `m'` are the `m × m'` matrices of objects of `V`, composed like matrices of numbers with the
sum and the tensor product of `S`. -/
def kv {n : ℕ} (V : GlobularTower.{u} n) (S : V.SumTensor) : GlobularTower.{u} (n + 1) :=
  ⟨ULift ℕ,
    (⟨fun m m' => pi fun _ : Fin m.down × Fin m'.down => V,
      fun _ ij => if ij.1 = ij.2 then S.unit else S.zero,
      fun {_ m' _} a b ik =>
        Fin.foldr m'.down (fun j acc => S.sum (S.tensor (a (ik.1, j)) (b (j, ik.2))) acc) S.zero⟩ :
      Layer (GlobularTower.{u} n) Obj (ULift ℕ))⟩

/-- The sum and the product of natural numbers, as the sum and the tensor product of the objects of
the tower of matrices. -/
def kvSumTensor {n : ℕ} (V : GlobularTower.{u} n) (S : V.SumTensor) : (V.kv S).SumTensor :=
  ⟨⟨0⟩, ⟨1⟩, fun a b => ⟨a.down + b.down⟩, fun a b => ⟨a.down * b.down⟩⟩

end GlobularTower

/-- The tower `KVVect k n` with the sum and the tensor product of its objects: the elements of `k`
for `n = 0`, the finite-dimensional vector spaces with their linear maps for `n = 1`, and the
matrices over the tower before for larger `n`. -/
def KVVect.withSumTensor (k : Type u) [Field k] :
    (n : ℕ) → Σ V : GlobularTower.{u} n, V.SumTensor
  | 0 => ⟨⟨ULift.{u + 1} k, PUnit.unit⟩,
      ⟨⟨0⟩, ⟨1⟩, fun a b => ⟨a.down + b.down⟩, fun a b => ⟨a.down * b.down⟩⟩⟩
  | 1 => ⟨⟨FGModuleCat.{u} k,
      (⟨fun V W => ⟨ULift.{u + 1} (V ⟶ W), PUnit.unit⟩, fun V => ⟨𝟙 V⟩,
        fun f g => ⟨f.down ≫ g.down⟩⟩ :
        GlobularTower.Layer (GlobularTower.{u} 0) GlobularTower.Obj (FGModuleCat.{u} k))⟩,
      ⟨FGModuleCat.of k PUnit, 𝟙_ (FGModuleCat.{u} k), fun V W => FGModuleCat.of k (V × W),
        fun V W => V ⊗ W⟩⟩
  | n + 2 => ⟨(withSumTensor k (n + 1)).1.kv (withSumTensor k (n + 1)).2,
      (withSumTensor k (n + 1)).1.kvSumTensor (withSumTensor k (n + 1)).2⟩

/-- The tower of the `n`-vector spaces of Kapranov and Voevodsky over `k`, without their sum and
tensor product. -/
def KVVect (k : Type u) [Field k] (n : ℕ) : GlobularTower.{u} n := (KVVect.withSumTensor k n).1

namespace CategoryTheory

/-- The functor that takes an endomorphism `f` of `x` to the value of `Z f` at the module `kⁿ`,
where `Z x` stands for `Vectⁿ`. -/
def Pseudofunctor.endRestriction {B : Type w} [Bicategory.{t, v} B] {k : Type u} [Field k]
    (Z : Pseudofunctor B (KV2Vect k)) (x : B) : (x ⟶ x) ⥤ (Z.obj x).Carrier :=
  Z.mapFunctor x x ⋙ KV2Vect.endEval (Z.obj x)

end CategoryTheory
