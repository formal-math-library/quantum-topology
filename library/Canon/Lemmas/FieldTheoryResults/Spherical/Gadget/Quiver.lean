/-
Representations of a small quiver in a monoidal category, with arrows labelled by one object.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# A quiver gadget in a monoidal category

Fix an object `G` of a monoidal category and morphisms `f i : G ⊗ G ⟶ G`. The gadget is the
category of objects placed at the nodes `s`, `s'`, `c`, `d`, `d'`, `y i` and at one further
vertex, with morphisms `G ⊗ - ⟶ -` along the arrows `s → c`, `s → d`, `s' → d'`, `c → y i`,
morphisms along the arrows `s' → c`, `d → y i`, `d' → y i`, and a number of morphisms, different
for different nodes, from every node to the further vertex. Two relations are imposed for every
`i`: the two paths from `s` to `y i` differ by `f i`, and the two paths from `s'` agree.

An equivalence of this category that is semilinear for the right tensor action fixes every
vertex, and then conjugates the multiplication of `G`; this is used for bimodule categories
that fix all module categories.

* `FieldTheoryResults.Spherical.Gadget.Rep`: the representations, with their category structure, their
  linear structure and their evaluations at the vertices.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory MonoidalCategory

universe w v u

/-- The nodes of the gadget. -/
inductive Node (n : ℕ) : Type
  | s
  | s'
  | c
  | d
  | d'
  | y (i : Fin n)
  deriving DecidableEq, Fintype

/-- The vertices of the gadget: the nodes and one further vertex. -/
inductive Vert (n : ℕ) : Type
  | node (u : Node n)
  | top
  deriving DecidableEq, Fintype

/-- The arrows of the gadget that are labelled by the object. -/
inductive GArrow (n : ℕ) : Type
  | uc
  | ud
  | ud'
  | a (i : Fin n)
  deriving DecidableEq

/-- The unlabelled arrows between nodes of the gadget. -/
inductive Arrow (n : ℕ) : Type
  | w
  | b (i : Fin n)
  | b' (i : Fin n)
  deriving DecidableEq

variable {n : ℕ}

/-- The source of a labelled arrow. -/
@[reducible]
def GArrow.src : GArrow n → Node n
  | .uc => .s
  | .ud => .s
  | .ud' => .s'
  | .a _ => .c

/-- The target of a labelled arrow. -/
@[reducible]
def GArrow.tgt : GArrow n → Node n
  | .uc => .c
  | .ud => .d
  | .ud' => .d'
  | .a i => .y i

/-- The source of an unlabelled arrow. -/
@[reducible]
def Arrow.src : Arrow n → Node n
  | .w => .s'
  | .b _ => .d
  | .b' _ => .d'

/-- The target of an unlabelled arrow. -/
@[reducible]
def Arrow.tgt : Arrow n → Node n
  | .w => .c
  | .b i => .y i
  | .b' i => .y i

/-- The number of arrows from a node to the further vertex. -/
def Node.weight : Node n → ℕ
  | .s => 1
  | .s' => 2
  | .c => 3
  | .d => 4
  | .d' => 5
  | .y i => 6 + i

/-- Every node has an arrow to the further vertex. -/
theorem Node.weight_pos (u : Node n) : 0 < u.weight := by
  cases u <;> simp only [Node.weight] <;> omega

/-- Different nodes have different numbers of arrows to the further vertex. -/
theorem Node.weight_injective : Function.Injective (Node.weight : Node n → ℕ) := by
  intro u v h
  cases u <;> cases v <;> simp [Node.weight, Fin.val_inj] at h ⊢ <;> omega

/-- The depth of a vertex; it increases along every arrow. -/
def Vert.depth : Vert n → ℕ
  | .node .s => 0
  | .node .s' => 0
  | .node .c => 1
  | .node .d => 1
  | .node .d' => 1
  | .node (.y _) => 2
  | .top => 3

/-- No vertex is deeper than the further vertex. -/
theorem Vert.depth_le (p : Vert n) : p.depth ≤ (Vert.top (n := n)).depth := by
  rcases p with u | _
  · cases u <;> simp [Vert.depth]
  · exact le_rfl

/-- The depth increases along a labelled arrow. -/
theorem GArrow.depth_lt (e : GArrow n) :
    (Vert.node e.src).depth < (Vert.node e.tgt).depth := by
  cases e <;> simp [Vert.depth]

/-- The depth increases along an unlabelled arrow. -/
theorem Arrow.depth_lt (e : Arrow n) :
    (Vert.node e.src).depth < (Vert.node e.tgt).depth := by
  cases e <;> simp [Vert.depth]

/-- The depth increases along the arrows to the further vertex. -/
theorem Node.depth_lt (u : Node n) : (Vert.node u).depth < (Vert.top (n := n)).depth := by
  cases u <;> simp [Vert.depth]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A representation of the gadget on an object `G` and morphisms `f i : G ⊗ G ⟶ G`. -/
structure Rep (G : C) (f : Fin n → (G ⊗ G ⟶ G)) where
  /-- The objects at the vertices. -/
  obj : Vert n → C
  /-- The morphisms along the labelled arrows. -/
  act : ∀ e : GArrow n, G ⊗ obj (.node e.src) ⟶ obj (.node e.tgt)
  /-- The morphisms along the unlabelled arrows. -/
  arr : ∀ e : Arrow n, obj (.node e.src) ⟶ obj (.node e.tgt)
  /-- The morphisms to the further vertex. -/
  mark : ∀ (u : Node n), Fin u.weight → (obj (.node u) ⟶ obj .top)
  /-- The two paths from `s` to `y i` differ by `f i`. -/
  rel : ∀ i, G ◁ act .uc ≫ act (.a i) =
    (α_ G G (obj (.node .s))).inv ≫ f i ▷ obj (.node .s) ≫ act .ud ≫ arr (.b i)
  /-- The two paths from `s'` to `y i` agree. -/
  rel' : ∀ i, G ◁ arr .w ≫ act (.a i) = act .ud' ≫ arr (.b' i)

namespace Rep

variable {G : C} {f : Fin n → (G ⊗ G ⟶ G)}

/-- A morphism of representations: a family of morphisms that commutes with every arrow. -/
@[ext]
structure Hom (X Y : Rep G f) where
  /-- The components. -/
  app : ∀ p, X.obj p ⟶ Y.obj p
  /-- The components commute with the labelled arrows. -/
  comm_act : ∀ e, G ◁ app (.node e.src) ≫ Y.act e = X.act e ≫ app (.node e.tgt) := by cat_disch
  /-- The components commute with the unlabelled arrows. -/
  comm_arr : ∀ e, app (.node e.src) ≫ Y.arr e = X.arr e ≫ app (.node e.tgt) := by cat_disch
  /-- The components commute with the arrows to the further vertex. -/
  comm_mark : ∀ u j, app (.node u) ≫ Y.mark u j = X.mark u j ≫ app .top := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_act Hom.comm_arr Hom.comm_mark

/-- Representations form a category. -/
instance category : Category (Rep G f) where
  Hom := Hom
  id X := { app := fun p => 𝟙 (X.obj p) }
  comp φ ψ := { app := fun p => φ.app p ≫ ψ.app p }

variable {X Y Z : Rep G f}

/-- Morphisms of representations with equal components are equal. -/
@[ext]
theorem hom_ext {φ ψ : X ⟶ Y} (h : ∀ p, φ.app p = ψ.app p) : φ = ψ :=
  Hom.ext (funext h)

/-- The components of an identity. -/
@[simp]
theorem id_app (X : Rep G f) (p : Vert n) : Hom.app (𝟙 X) p = 𝟙 (X.obj p) :=
  rfl

/-- The components of a composite. -/
@[simp, reassoc]
theorem comp_app (φ : X ⟶ Y) (ψ : Y ⟶ Z) (p : Vert n) :
    (φ ≫ ψ).app p = φ.app p ≫ ψ.app p :=
  rfl

/-- An isomorphism of representations from a morphism with invertible components. -/
@[simps]
noncomputable def isoOfComponents (φ : X ⟶ Y) (h : ∀ p, IsIso (φ.app p)) : X ≅ Y where
  hom := φ
  inv :=
    { app := fun p => inv (φ.app p)
      comm_act := fun e => by
        rw [← cancel_mono (φ.app (.node e.tgt)), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, ← φ.comm_act,
          ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      comm_arr := fun e => by
        rw [← cancel_mono (φ.app (.node e.tgt)), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, ← φ.comm_arr, IsIso.inv_hom_id_assoc]
      comm_mark := fun u j => by
        rw [← cancel_mono (φ.app .top), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, ← φ.comm_mark, IsIso.inv_hom_id_assoc] }

/-- A morphism with invertible components is invertible. -/
theorem isIso_of_app (φ : X ⟶ Y) (h : ∀ p, IsIso (φ.app p)) : IsIso φ :=
  (isoOfComponents φ h).isIso_hom

variable [Preadditive C] [MonoidalPreadditive C]

/-- Morphisms of representations add componentwise. -/
instance : Zero (X ⟶ Y) :=
  ⟨{ app := fun _ => 0 }⟩

/-- The sum of two morphisms of representations. -/
instance : Add (X ⟶ Y) :=
  ⟨fun φ ψ =>
    { app := fun p => φ.app p + ψ.app p
      comm_act := fun e => by simp
      comm_arr := fun e => by simp
      comm_mark := fun u j => by simp }⟩

/-- The opposite of a morphism of representations. -/
instance : Neg (X ⟶ Y) :=
  ⟨fun φ =>
    { app := fun p => -φ.app p
      comm_act := fun e => by
        rw [show G ◁ (-φ.app (.node e.src)) = -(G ◁ φ.app (.node e.src)) from
          (tensorLeft G).map_neg]
        simp
      comm_arr := fun e => by simp
      comm_mark := fun u j => by simp }⟩

/-- The components of a zero morphism. -/
@[simp]
theorem zero_app (p : Vert n) : (0 : X ⟶ Y).app p = 0 :=
  rfl

/-- The components of a sum. -/
@[simp]
theorem add_app (φ ψ : X ⟶ Y) (p : Vert n) : (φ + ψ).app p = φ.app p + ψ.app p :=
  rfl

/-- The components of an opposite. -/
@[simp]
theorem neg_app (φ : X ⟶ Y) (p : Vert n) : (-φ).app p = -φ.app p :=
  rfl

/-- The representations form a preadditive category. -/
instance preadditive : Preadditive (Rep G f) where
  homGroup _ _ :=
    { add_assoc := fun _ _ _ => hom_ext fun _ => add_assoc ..
      zero_add := fun _ => hom_ext fun _ => zero_add ..
      add_zero := fun _ => hom_ext fun _ => add_zero ..
      add_comm := fun _ _ => hom_ext fun _ => add_comm ..
      neg_add_cancel := fun _ => hom_ext fun _ => neg_add_cancel ..
      nsmul := nsmulRec
      zsmul := zsmulRec }
  add_comp _ _ _ _ _ _ := hom_ext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := hom_ext fun _ => Preadditive.comp_add ..

/-- The evaluation at a vertex. -/
@[simps]
def ev (p : Vert n) : Rep G f ⥤ C where
  obj X := X.obj p
  map φ := φ.app p

/-- Evaluation is additive. -/
instance ev_additive (p : Vert n) : (ev p : Rep G f ⥤ C).Additive := ⟨rfl⟩

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- The scalar multiple of a morphism of representations. -/
instance : SMul k (X ⟶ Y) :=
  ⟨fun r φ =>
    { app := fun p => r • φ.app p
      comm_act := fun e => by simp [MonoidalLinear.whiskerLeft_smul]
      comm_arr := fun e => by simp
      comm_mark := fun u j => by simp }⟩

/-- The components of a scalar multiple. -/
@[simp]
theorem smul_app (r : k) (φ : X ⟶ Y) (p : Vert n) : (r • φ).app p = r • φ.app p :=
  rfl

/-- The representations form a linear category. -/
instance linear : Linear k (Rep G f) where
  homModule _ _ :=
    { one_smul := fun _ => hom_ext fun _ => one_smul ..
      mul_smul := fun _ _ _ => hom_ext fun _ => mul_smul ..
      smul_zero := fun _ => hom_ext fun _ => smul_zero _
      smul_add := fun _ _ _ => hom_ext fun _ => smul_add ..
      add_smul := fun _ _ _ => hom_ext fun _ => add_smul ..
      zero_smul := fun _ => hom_ext fun _ => zero_smul .. }
  smul_comp _ _ _ _ _ _ := hom_ext fun _ => Linear.smul_comp ..
  comp_smul _ _ _ _ _ _ := hom_ext fun _ => Linear.comp_smul ..

/-- Evaluation is linear. -/
instance ev_linear (p : Vert n) : (ev p : Rep G f ⥤ C).Linear k := ⟨fun _ _ => rfl⟩

end Rep

end FieldTheoryResults.Spherical.Gadget
