/-
Formal composites of generating cells under the operations of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Operations

/-!
# Formal composites

* `ComplementaryLemmas.CellTypes`: types of objects, 1-cells and 2-cells, the generators.
* `ComplementaryLemmas.CellTypes.Word`, `Path₁`, `Path₂`: the formal composites.
* `ComplementaryLemmas.CellTypes.Map.eval₀`, `eval₁`, `eval₂`: the value of a formal composite.
* `ComplementaryLemmas.CellTypes.freeOps`: the operations on the classes of formal composites that have
  the same values in every symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- Types of objects, 1-cells and 2-cells. -/
structure CellTypes where
  /-- The objects. -/
  Obj : Type
  /-- The 1-cells. -/
  Hom : Obj → Obj → Type
  /-- The 2-cells. -/
  Hom₂ : ∀ {a b : Obj}, Hom a b → Hom a b → Type

namespace CellTypes

variable (X : CellTypes)

/-- The formal tensor products of objects. -/
inductive Word : Type
  /-- A generating object. -/
  | of (a : X.Obj)
  /-- The unit object. -/
  | unit
  /-- A tensor product. -/
  | tensor (a b : Word)

/-- The formal composites of 1-cells. -/
inductive Path₁ : Word X → Word X → Type
  /-- A generating 1-cell. -/
  | of {a b : X.Obj} (f : X.Hom a b) : Path₁ (.of a) (.of b)
  /-- An identity. -/
  | id (a : Word X) : Path₁ a a
  /-- A composite. -/
  | comp {a b c : Word X} (f : Path₁ a b) (g : Path₁ b c) : Path₁ a c
  /-- A tensor product. -/
  | tensor {a b a' b' : Word X} (f : Path₁ a b) (g : Path₁ a' b') :
      Path₁ (.tensor a a') (.tensor b b')
  /-- An associator. -/
  | assoc (a b c : Word X) : Path₁ (.tensor (.tensor a b) c) (.tensor a (.tensor b c))
  /-- The inverse of an associator. -/
  | assocInv (a b c : Word X) : Path₁ (.tensor a (.tensor b c)) (.tensor (.tensor a b) c)
  /-- A left unitor. -/
  | left (a : Word X) : Path₁ (.tensor .unit a) a
  /-- The inverse of a left unitor. -/
  | leftInv (a : Word X) : Path₁ a (.tensor .unit a)
  /-- A right unitor. -/
  | right (a : Word X) : Path₁ (.tensor a .unit) a
  /-- The inverse of a right unitor. -/
  | rightInv (a : Word X) : Path₁ a (.tensor a .unit)
  /-- A braiding. -/
  | braid (a b : Word X) : Path₁ (.tensor a b) (.tensor b a)
  /-- The inverse of a braiding. -/
  | braidInv (a b : Word X) : Path₁ (.tensor b a) (.tensor a b)

/-- The operations on formal tensor products and formal composites of 1-cells. -/
def ops₁ : SymOps₁ where
  Obj := X.Word
  Hom := X.Path₁
  unit := .unit
  tensorObj := .tensor
  id := .id
  comp := .comp
  tensorHom := .tensor
  assoc := .assoc
  assocInv := .assocInv
  left := .left
  leftInv := .leftInv
  right := .right
  rightInv := .rightInv
  braid := .braid
  braidInv := .braidInv

/-- The formal composites of 2-cells. -/
inductive Path₂ : ∀ {a b : Word X}, Path₁ X a b → Path₁ X a b → Type
  /-- A generating 2-cell. -/
  | of {a b : X.Obj} {f g : X.Hom a b} (η : X.Hom₂ f g) : Path₂ (.of f) (.of g)
  /-- An identity. -/
  | id {a b : Word X} (f : Path₁ X a b) : Path₂ f f
  /-- A vertical composite. -/
  | vcomp {a b : Word X} {f g h : Path₁ X a b} (η : Path₂ f g) (θ : Path₂ g h) : Path₂ f h
  /-- A left whiskering. -/
  | whiskerLeft {a b c : Word X} (f : Path₁ X a b) {g h : Path₁ X b c} (η : Path₂ g h) :
      Path₂ (.comp f g) (.comp f h)
  /-- A right whiskering. -/
  | whiskerRight {a b c : Word X} {f g : Path₁ X a b} (η : Path₂ f g) (h : Path₁ X b c) :
      Path₂ (.comp f h) (.comp g h)
  /-- A tensor product. -/
  | tensor {a b a' b' : Word X} {f g : Path₁ X a b} {f' g' : Path₁ X a' b'} (η : Path₂ f g)
      (θ : Path₂ f' g') : Path₂ (.tensor f f') (.tensor g g')
  /-- A structure 2-cell. -/
  | cell {a b : Word X} {f g : Path₁ X a b} (x : SymCell X.ops₁ f g) : Path₂ f g
  /-- The inverse of a structure 2-cell. -/
  | cellInv {a b : Word X} {f g : Path₁ X a b} (x : SymCell X.ops₁ f g) : Path₂ g f

variable {X}

/-- Values for the generating cells. -/
structure Map (X : CellTypes) (D : SymOps) where
  /-- The values of the objects. -/
  obj : X.Obj → D.Obj
  /-- The values of the 1-cells. -/
  map {a b : X.Obj} : X.Hom a b → D.Hom (obj a) (obj b)
  /-- The values of the 2-cells. -/
  map₂ {a b : X.Obj} {f g : X.Hom a b} : X.Hom₂ f g → D.Hom₂ (map f) (map g)

namespace Map

variable {D : SymOps} (φ : X.Map D)

/-- The value of a formal tensor product. -/
noncomputable def eval₀ (a : X.Word) : D.Obj :=
  Word.rec (motive := fun _ => D.Obj) φ.obj D.unit (fun _ _ x y => D.tensorObj x y) a

/-- The value of a formal composite of 1-cells. -/
noncomputable def eval₁ {a b : X.Word} (f : X.Path₁ a b) : D.Hom (φ.eval₀ a) (φ.eval₀ b) :=
  Path₁.rec (motive := fun a b _ => D.Hom (φ.eval₀ a) (φ.eval₀ b)) (fun f => φ.map f)
    (fun a => D.id (φ.eval₀ a)) (fun _ _ x y => D.comp x y) (fun _ _ x y => D.tensorHom x y)
    (fun a b c => D.assoc (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c))
    (fun a b c => D.assocInv (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c)) (fun a => D.left (φ.eval₀ a))
    (fun a => D.leftInv (φ.eval₀ a)) (fun a => D.right (φ.eval₀ a))
    (fun a => D.rightInv (φ.eval₀ a)) (fun a b => D.braid (φ.eval₀ a) (φ.eval₀ b))
    (fun a b => D.braidInv (φ.eval₀ a) (φ.eval₀ b)) f

/-- The structure 2-cell at the values of its arguments. -/
noncomputable def evalCell {a b : X.Word} {f g : X.Path₁ a b} (x : SymCell X.ops₁ f g) :
    SymCell D.toSymOps₁ (φ.eval₁ f) (φ.eval₁ g) :=
  SymCell.rec (O := X.ops₁)
    (motive := @fun a b f g _ => SymCell D.toSymOps₁ (φ.eval₁ (a := a) (b := b) f) (φ.eval₁ g))
    (fun f g h => .assoc (φ.eval₁ f) (φ.eval₁ g) (φ.eval₁ h)) (fun f => .leftUnit (φ.eval₁ f))
    (fun f => .rightUnit (φ.eval₁ f)) (fun a b => .tensorId (φ.eval₀ a) (φ.eval₀ b))
    (fun f f' g g' => .tensorComp (φ.eval₁ f) (φ.eval₁ f') (φ.eval₁ g) (φ.eval₁ g'))
    (fun f g h => .assocNat (φ.eval₁ f) (φ.eval₁ g) (φ.eval₁ h))
    (fun f g h => .assocInvNat (φ.eval₁ f) (φ.eval₁ g) (φ.eval₁ h))
    (fun a b c => .assocUnit (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c))
    (fun a b c => .assocCounit (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c))
    (fun f => .leftNat (φ.eval₁ f)) (fun f => .leftInvNat (φ.eval₁ f))
    (fun a => .leftUnit₂ (φ.eval₀ a)) (fun a => .leftCounit (φ.eval₀ a))
    (fun f => .rightNat (φ.eval₁ f)) (fun f => .rightInvNat (φ.eval₁ f))
    (fun a => .rightUnit₂ (φ.eval₀ a)) (fun a => .rightCounit (φ.eval₀ a))
    (fun f g => .braidNat (φ.eval₁ f) (φ.eval₁ g)) (fun f g => .braidInvNat (φ.eval₁ f) (φ.eval₁ g))
    (fun a b => .braidUnit (φ.eval₀ a) (φ.eval₀ b))
    (fun a b => .braidCounit (φ.eval₀ a) (φ.eval₀ b))
    (fun a b c d => .pentagonator (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c) (φ.eval₀ d))
    (fun a b => .lambda (φ.eval₀ a) (φ.eval₀ b)) (fun a b => .mu (φ.eval₀ a) (φ.eval₀ b))
    (fun a b => .rho (φ.eval₀ a) (φ.eval₀ b))
    (fun a b c => .hexR (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c))
    (fun a b c => .hexS (φ.eval₀ a) (φ.eval₀ b) (φ.eval₀ c))
    (fun a b => .syllepsis (φ.eval₀ a) (φ.eval₀ b)) x

/-- The value of a formal composite of 2-cells. -/
noncomputable def eval₂ {a b : X.Word} {f g : X.Path₁ a b} (p : X.Path₂ f g) :
    D.Hom₂ (φ.eval₁ f) (φ.eval₁ g) :=
  Path₂.rec (motive := @fun _ _ f g _ => D.Hom₂ (φ.eval₁ f) (φ.eval₁ g)) (fun η => φ.map₂ η)
    (fun f => D.id₂ (φ.eval₁ f)) (fun _ _ x y => D.vcomp x y)
    (fun f _ _ _ x => D.whiskerLeft (φ.eval₁ f) x) (fun _ h x => D.whiskerRight x (φ.eval₁ h))
    (fun _ _ x y => D.tensor₂ x y) (fun x => D.cell (φ.evalCell x))
    (fun x => D.cellInv (φ.evalCell x)) p

end Map

/-- Two formal composites of 2-cells are identified if they have the same value in every
symmetric monoidal bicategory, whatever the values of the generating cells. -/
def Rel {a b : X.Word} {f g : X.Path₁ a b} (p q : X.Path₂ f g) : Prop :=
  ∀ (N : SymmetricMonoidalBicat.{0, 0, 0}) (φ : X.Map (.ofBicat N)), φ.eval₂ p = φ.eval₂ q

variable (X)

/-- The operations on the classes of formal composites. -/
def freeOps : SymOps where
  toSymOps₁ := X.ops₁
  Hom₂ := @fun a b (f g : X.Path₁ a b) => Quot (Rel (f := f) (g := g))
  id₂ f := Quot.mk _ (.id f)
  vcomp := Quot.map₂ .vcomp
    (fun _ _ _ h N φ => congrArg ((SymOps.ofBicat N).vcomp _) (h N φ))
    (fun _ _ _ h N φ => congrArg (fun x => (SymOps.ofBicat N).vcomp x _) (h N φ))
  whiskerLeft f := @fun _ _ => Quot.map (.whiskerLeft f)
    (fun _ _ h N φ => congrArg ((SymOps.ofBicat N).whiskerLeft _) (h N φ))
  whiskerRight η h := Quot.map (fun p => .whiskerRight p h)
    (fun _ _ h N φ => congrArg (fun x => (SymOps.ofBicat N).whiskerRight x _) (h N φ)) η
  tensor₂ := Quot.map₂ .tensor
    (fun _ _ _ h N φ => congrArg ((SymOps.ofBicat N).tensor₂ _) (h N φ))
    (fun _ _ _ h N φ => congrArg (fun x => (SymOps.ofBicat N).tensor₂ x _) (h N φ))
  cell x := Quot.mk _ (.cell x)
  cellInv x := Quot.mk _ (.cellInv x)

end CellTypes

end ComplementaryLemmas
