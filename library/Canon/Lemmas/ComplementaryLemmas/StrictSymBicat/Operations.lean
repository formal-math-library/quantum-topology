/-
The operations of a symmetric monoidal bicategory as bare data on types of cells, and the
symmetric monoidal bicategory that they give when they satisfy the laws.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Laws
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat

/-!
# Operations of a symmetric monoidal bicategory

The structure of a symmetric monoidal bicategory consists of operations on its cells. This file
separates the operations from the laws.

* `ComplementaryLemmas.SymOps₁`: types of objects and 1-cells with the operations on them.
* `ComplementaryLemmas.SymCell`: the names of the invertible structure 2-cells.
* `ComplementaryLemmas.SymOps`: in addition types of 2-cells with the operations on them.
* `ComplementaryLemmas.SymOps.IsLawful`: the laws of a symmetric monoidal bicategory, in five layers.
* `ComplementaryLemmas.SymOps.toBicat`: the symmetric monoidal bicategory given by lawful operations.
* `ComplementaryLemmas.SymOps.ofBicat`: the operations of a symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- Types of objects and 1-cells with the operations of a symmetric monoidal bicategory. -/
structure SymOps₁ where
  /-- The objects. -/
  Obj : Type
  /-- The 1-cells. -/
  Hom : Obj → Obj → Type
  /-- The unit object. -/
  unit : Obj
  /-- The tensor product of objects. -/
  tensorObj : Obj → Obj → Obj
  /-- The identity 1-cells. -/
  id (a : Obj) : Hom a a
  /-- The composition of 1-cells. -/
  comp {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c
  /-- The tensor product of 1-cells. -/
  tensorHom {a b a' b' : Obj} (f : Hom a b) (g : Hom a' b') :
    Hom (tensorObj a a') (tensorObj b b')
  /-- The associator. -/
  assoc (a b c : Obj) : Hom (tensorObj (tensorObj a b) c) (tensorObj a (tensorObj b c))
  /-- The chosen inverse of the associator. -/
  assocInv (a b c : Obj) : Hom (tensorObj a (tensorObj b c)) (tensorObj (tensorObj a b) c)
  /-- The left unitor. -/
  left (a : Obj) : Hom (tensorObj unit a) a
  /-- The chosen inverse of the left unitor. -/
  leftInv (a : Obj) : Hom a (tensorObj unit a)
  /-- The right unitor. -/
  right (a : Obj) : Hom (tensorObj a unit) a
  /-- The chosen inverse of the right unitor. -/
  rightInv (a : Obj) : Hom a (tensorObj a unit)
  /-- The braiding. -/
  braid (a b : Obj) : Hom (tensorObj a b) (tensorObj b a)
  /-- The chosen inverse of the braiding. -/
  braidInv (a b : Obj) : Hom (tensorObj b a) (tensorObj a b)

/-- The names of the invertible structure 2-cells of a symmetric monoidal bicategory. -/
inductive SymCell (O : SymOps₁) : ∀ {a b : O.Obj}, O.Hom a b → O.Hom a b → Type
  /-- The associator of composition. -/
  | assoc {a b c d : O.Obj} (f : O.Hom a b) (g : O.Hom b c) (h : O.Hom c d) :
      SymCell O (O.comp (O.comp f g) h) (O.comp f (O.comp g h))
  /-- The left unitor of composition. -/
  | leftUnit {a b : O.Obj} (f : O.Hom a b) : SymCell O (O.comp (O.id a) f) f
  /-- The right unitor of composition. -/
  | rightUnit {a b : O.Obj} (f : O.Hom a b) : SymCell O (O.comp f (O.id b)) f
  /-- The comparison of the tensor product with identities. -/
  | tensorId (a b : O.Obj) :
      SymCell O (O.tensorHom (O.id a) (O.id b)) (O.id (O.tensorObj a b))
  /-- The comparison of the tensor product with composites, the tensorator. -/
  | tensorComp {a b c a' b' c' : O.Obj} (f : O.Hom a b) (f' : O.Hom b c) (g : O.Hom a' b')
      (g' : O.Hom b' c') : SymCell O (O.comp (O.tensorHom f g) (O.tensorHom f' g'))
        (O.tensorHom (O.comp f f') (O.comp g g'))
  /-- The naturality cell of the associator. -/
  | assocNat {a b c a' b' c' : O.Obj} (f : O.Hom a a') (g : O.Hom b b') (h : O.Hom c c') :
      SymCell O (O.comp (O.tensorHom (O.tensorHom f g) h) (O.assoc a' b' c'))
        (O.comp (O.assoc a b c) (O.tensorHom f (O.tensorHom g h)))
  /-- The naturality cell of the inverse of the associator. -/
  | assocInvNat {a b c a' b' c' : O.Obj} (f : O.Hom a a') (g : O.Hom b b') (h : O.Hom c c') :
      SymCell O (O.comp (O.tensorHom f (O.tensorHom g h)) (O.assocInv a' b' c'))
        (O.comp (O.assocInv a b c) (O.tensorHom (O.tensorHom f g) h))
  /-- The unit of the associator. -/
  | assocUnit (a b c : O.Obj) :
      SymCell O (O.id (O.tensorObj (O.tensorObj a b) c)) (O.comp (O.assoc a b c) (O.assocInv a b c))
  /-- The counit of the associator. -/
  | assocCounit (a b c : O.Obj) :
      SymCell O (O.comp (O.assocInv a b c) (O.assoc a b c)) (O.id (O.tensorObj a (O.tensorObj b c)))
  /-- The naturality cell of the left unitor. -/
  | leftNat {a b : O.Obj} (f : O.Hom a b) :
      SymCell O (O.comp (O.tensorHom (O.id O.unit) f) (O.left b)) (O.comp (O.left a) f)
  /-- The naturality cell of the inverse of the left unitor. -/
  | leftInvNat {a b : O.Obj} (f : O.Hom a b) :
      SymCell O (O.comp f (O.leftInv b)) (O.comp (O.leftInv a) (O.tensorHom (O.id O.unit) f))
  /-- The unit of the left unitor. -/
  | leftUnit₂ (a : O.Obj) :
      SymCell O (O.id (O.tensorObj O.unit a)) (O.comp (O.left a) (O.leftInv a))
  /-- The counit of the left unitor. -/
  | leftCounit (a : O.Obj) : SymCell O (O.comp (O.leftInv a) (O.left a)) (O.id a)
  /-- The naturality cell of the right unitor. -/
  | rightNat {a b : O.Obj} (f : O.Hom a b) :
      SymCell O (O.comp (O.tensorHom f (O.id O.unit)) (O.right b)) (O.comp (O.right a) f)
  /-- The naturality cell of the inverse of the right unitor. -/
  | rightInvNat {a b : O.Obj} (f : O.Hom a b) :
      SymCell O (O.comp f (O.rightInv b)) (O.comp (O.rightInv a) (O.tensorHom f (O.id O.unit)))
  /-- The unit of the right unitor. -/
  | rightUnit₂ (a : O.Obj) :
      SymCell O (O.id (O.tensorObj a O.unit)) (O.comp (O.right a) (O.rightInv a))
  /-- The counit of the right unitor. -/
  | rightCounit (a : O.Obj) : SymCell O (O.comp (O.rightInv a) (O.right a)) (O.id a)
  /-- The naturality cell of the braiding. -/
  | braidNat {a b a' b' : O.Obj} (f : O.Hom a a') (g : O.Hom b b') :
      SymCell O (O.comp (O.tensorHom f g) (O.braid a' b')) (O.comp (O.braid a b) (O.tensorHom g f))
  /-- The naturality cell of the inverse of the braiding. -/
  | braidInvNat {a b a' b' : O.Obj} (f : O.Hom a a') (g : O.Hom b b') :
      SymCell O (O.comp (O.tensorHom g f) (O.braidInv a' b'))
        (O.comp (O.braidInv a b) (O.tensorHom f g))
  /-- The unit of the braiding. -/
  | braidUnit (a b : O.Obj) :
      SymCell O (O.id (O.tensorObj a b)) (O.comp (O.braid a b) (O.braidInv a b))
  /-- The counit of the braiding. -/
  | braidCounit (a b : O.Obj) :
      SymCell O (O.comp (O.braidInv a b) (O.braid a b)) (O.id (O.tensorObj b a))
  /-- The pentagonator. -/
  | pentagonator (a b c d : O.Obj) :
      SymCell O (O.comp (O.tensorHom (O.assoc a b c) (O.id d))
          (O.comp (O.assoc a (O.tensorObj b c) d) (O.tensorHom (O.id a) (O.assoc b c d))))
        (O.comp (O.assoc (O.tensorObj a b) c d) (O.assoc a b (O.tensorObj c d)))
  /-- The 2-unitor `λ`. -/
  | lambda (a b : O.Obj) : SymCell O (O.tensorHom (O.left a) (O.id b))
      (O.comp (O.assoc O.unit a b) (O.left (O.tensorObj a b)))
  /-- The 2-unitor `μ`. -/
  | mu (a b : O.Obj) : SymCell O (O.tensorHom (O.right a) (O.id b))
      (O.comp (O.assoc a O.unit b) (O.tensorHom (O.id a) (O.left b)))
  /-- The 2-unitor `ρ`. -/
  | rho (a b : O.Obj) : SymCell O (O.right (O.tensorObj a b))
      (O.comp (O.assoc a b O.unit) (O.tensorHom (O.id a) (O.right b)))
  /-- The hexagonator `R`. -/
  | hexR (a b c : O.Obj) :
      SymCell O (O.comp (O.assoc a b c) (O.comp (O.braid a (O.tensorObj b c)) (O.assoc b c a)))
        (O.comp (O.tensorHom (O.braid a b) (O.id c))
          (O.comp (O.assoc b a c) (O.tensorHom (O.id b) (O.braid a c))))
  /-- The hexagonator `S`. -/
  | hexS (a b c : O.Obj) :
      SymCell O
        (O.comp (O.assocInv a b c) (O.comp (O.braid (O.tensorObj a b) c) (O.assocInv c a b)))
        (O.comp (O.tensorHom (O.id a) (O.braid b c))
          (O.comp (O.assocInv a c b) (O.tensorHom (O.braid a c) (O.id b))))
  /-- The syllepsis. -/
  | syllepsis (a b : O.Obj) : SymCell O (O.braid a b) (O.braidInv b a)

/-- Types of objects, 1-cells and 2-cells with the operations of a symmetric monoidal
bicategory. -/
structure SymOps extends SymOps₁ where
  /-- The 2-cells. -/
  Hom₂ : ∀ {a b : Obj}, Hom a b → Hom a b → Type
  /-- The identity 2-cells. -/
  id₂ {a b : Obj} (f : Hom a b) : Hom₂ f f
  /-- The vertical composition of 2-cells. -/
  vcomp {a b : Obj} {f g h : Hom a b} (η : Hom₂ f g) (θ : Hom₂ g h) : Hom₂ f h
  /-- The left whiskering. -/
  whiskerLeft {a b c : Obj} (f : Hom a b) {g h : Hom b c} (η : Hom₂ g h) :
    Hom₂ (comp f g) (comp f h)
  /-- The right whiskering. -/
  whiskerRight {a b c : Obj} {f g : Hom a b} (η : Hom₂ f g) (h : Hom b c) :
    Hom₂ (comp f h) (comp g h)
  /-- The tensor product of 2-cells. -/
  tensor₂ {a b a' b' : Obj} {f g : Hom a b} {f' g' : Hom a' b'} (η : Hom₂ f g) (θ : Hom₂ f' g') :
    Hom₂ (tensorHom f f') (tensorHom g g')
  /-- The structure 2-cells. -/
  cell {a b : Obj} {f g : Hom a b} (x : SymCell toSymOps₁ f g) : Hom₂ f g
  /-- The inverses of the structure 2-cells. -/
  cellInv {a b : Obj} {f g : Hom a b} (x : SymCell toSymOps₁ f g) : Hom₂ g f

namespace SymOps

variable (D : SymOps)

/-- The objects, with the 1-cells and 2-cells and their compositions. -/
def Cells : Type := D.Obj

instance : CategoryStruct.{0} D.Cells where
  Hom a b := D.Hom a b
  id a := D.id a
  comp f g := D.comp f g

instance (a b : D.Cells) : CategoryStruct.{0} (a ⟶ b) where
  Hom f g := D.Hom₂ f g
  id f := D.id₂ f
  comp η θ := D.vcomp η θ

/-- The first layer of laws: the cells form a bicategory, and the structure 2-cells are
invertible. -/
def Laws₁ : Prop :=
  BicategoryLaws D.Cells (fun _ _ _ f _ _ η => D.whiskerLeft f η)
    (fun _ _ _ _ _ η h => D.whiskerRight η h)
    (fun _ _ _ _ f g h => D.cell (.assoc f g h)) (fun _ _ _ _ f g h => D.cellInv (.assoc f g h))
    (fun _ _ f => D.cell (.leftUnit f)) (fun _ _ f => D.cellInv (.leftUnit f))
    (fun _ _ f => D.cell (.rightUnit f)) (fun _ _ f => D.cellInv (.rightUnit f)) ∧
  ∀ ⦃a b : D.Obj⦄ ⦃f g : D.Hom a b⦄ (x : SymCell D.toSymOps₁ f g),
    D.vcomp (D.cell x) (D.cellInv x) = D.id₂ f ∧ D.vcomp (D.cellInv x) (D.cell x) = D.id₂ g

variable {D}

/-- The objects of the bicategory given by the first layer of laws. -/
def Carrier (_h : D.Laws₁) : Type := D.Obj

/-- The bicategory given by the first layer of laws. -/
instance Carrier.bicategory (h : D.Laws₁) : Bicategory.{0, 0} (Carrier h) :=
  ofLaws (B := D.Cells) h.1

instance (h : D.Laws₁) (a b : D.Obj) : Category.{0} (@Quiver.Hom (Carrier h) _ a b) :=
  Bicategory.homCategory (B := Carrier h) a b

/-- The structure 2-cells are isomorphisms. -/
def cellIso (h : D.Laws₁) {a b : Carrier h} {f g : a ⟶ b} (x : SymCell D.toSymOps₁ f g) : f ≅ g :=
  ⟨D.cell x, D.cellInv x, (h.2 x).1, (h.2 x).2⟩

section Tensor

variable (h₁ : D.Laws₁)

/-- The tensor product on cells. -/
def tensorStruct : PrelaxFunctorStruct (Carrier h₁ × Carrier h₁) (Carrier h₁) where
  obj X := D.tensorObj X.1 X.2
  map f := D.tensorHom f.1 f.2
  map₂ η := D.tensor₂ η.1 η.2

/-- The second layer of laws: the tensor product is a pseudofunctor. -/
def Laws₂ : Prop :=
  PseudofunctorLaws (tensorStruct h₁) (fun X => cellIso h₁ (.tensorId X.1 X.2))
    fun _ _ _ f g => (cellIso h₁ (.tensorComp f.1 g.1 f.2 g.2)).symm

variable {h₁}

/-- The tensor product, as a pseudofunctor. -/
def tensor (h₂ : Laws₂ h₁) : Carrier h₁ × Carrier h₁ ⥤ᵖ Carrier h₁ where
  toPrelaxFunctorStruct := tensorStruct h₁
  map₂_id := @h₂.1
  map₂_comp := @h₂.2.1
  mapId X := cellIso h₁ (.tensorId X.1 X.2)
  mapComp f g := (cellIso h₁ (.tensorComp f.1 g.1 f.2 g.2)).symm
  map₂_whisker_left := @h₂.2.2.1
  map₂_whisker_right := @h₂.2.2.2.1
  map₂_associator := @h₂.2.2.2.2.1
  map₂_left_unitor := @h₂.2.2.2.2.2.1
  map₂_right_unitor := @h₂.2.2.2.2.2.2

end Tensor

section Structure

variable {h₁ : D.Laws₁} {h₂ : Laws₂ h₁}

/-- The third layer of laws: the associator, the unitors and the braiding are adjoint
equivalences. -/
def Laws₃ (h₂ : Laws₂ h₁) : Prop :=
  AdjointEquivalenceLaws (F := tensorLeftAssoc (tensor h₂)) (G := tensorRightAssoc (tensor h₂))
    (fun X => D.assoc X.1.1 X.1.2 X.2) (fun _ _ f => cellIso h₁ (.assocNat f.1.1 f.1.2 f.2))
    (fun X => D.assocInv X.1.1 X.1.2 X.2)
    (fun _ _ f => cellIso h₁ (.assocInvNat f.1.1 f.1.2 f.2))
    (fun X => cellIso h₁ (.assocUnit X.1.1 X.1.2 X.2))
    (fun X => cellIso h₁ (.assocCounit X.1.1 X.1.2 X.2)) ∧
  AdjointEquivalenceLaws
    (F := (Bicategory.Prod.sectR (B := Carrier h₁) D.unit (Carrier h₁)).toPseudofunctor.comp
      (tensor h₂))
    (G := Pseudofunctor.id (Carrier h₁))
    (fun a => D.left a) (fun _ _ f => cellIso h₁ (.leftNat f))
    (fun a => D.leftInv a) (fun _ _ f => cellIso h₁ (.leftInvNat f))
    (fun a => cellIso h₁ (.leftUnit₂ a)) (fun a => cellIso h₁ (.leftCounit a)) ∧
  AdjointEquivalenceLaws
    (F := (Bicategory.Prod.sectL (Carrier h₁) (C := Carrier h₁) D.unit).toPseudofunctor.comp
      (tensor h₂))
    (G := Pseudofunctor.id (Carrier h₁))
    (fun a => D.right a) (fun _ _ f => cellIso h₁ (.rightNat f))
    (fun a => D.rightInv a) (fun _ _ f => cellIso h₁ (.rightInvNat f))
    (fun a => cellIso h₁ (.rightUnit₂ a)) (fun a => cellIso h₁ (.rightCounit a)) ∧
  AdjointEquivalenceLaws (F := tensor h₂)
    (G := (Bicategory.Prod.swap (Carrier h₁) (Carrier h₁)).toPseudofunctor.comp (tensor h₂))
    (fun X => D.braid X.1 X.2) (fun _ _ f => cellIso h₁ (.braidNat f.1 f.2))
    (fun X => D.braidInv X.1 X.2) (fun _ _ f => cellIso h₁ (.braidInvNat f.1 f.2))
    (fun X => cellIso h₁ (.braidUnit X.1 X.2)) (fun X => cellIso h₁ (.braidCounit X.1 X.2))

/-- The tensor product with its associator. -/
def tensorAssociator (h₃ : Laws₃ h₂) : TensorAssociator (Carrier h₁) :=
  ⟨tensor h₂, Equivalence.ofLaws h₃.1⟩

/-- The unit with its unitors. -/
def tensorUnit (h₃ : Laws₃ h₂) : TensorUnit (tensorAssociator h₃) :=
  ⟨D.unit, Equivalence.ofLaws h₃.2.1, Equivalence.ofLaws h₃.2.2.1⟩

/-- The braiding. -/
def braiding (h₃ : Laws₃ h₂) : Braiding (tensorAssociator h₃) :=
  Equivalence.ofLaws h₃.2.2.2

variable {h₃ : Laws₃ h₂}

/-- The fourth layer of laws: the pentagonator, the 2-unitors, the hexagonators and the syllepsis
are modifications. -/
def Laws₄ (h₃ : Laws₃ h₂) : Prop :=
  (∃ π : Pentagonator (tensorAssociator h₃),
    π.app = fun a b c d => cellIso h₁ (.pentagonator a b c d)) ∧
  (∃ ν : TwoUnitors (tensorUnit h₃), ν.lambda = (fun a b => cellIso h₁ (.lambda a b)) ∧
    ν.mu = (fun a b => cellIso h₁ (.mu a b)) ∧ ν.rho = fun a b => cellIso h₁ (.rho a b)) ∧
  (∃ H : Hexagonators (braiding h₃), H.hexR = (fun a b c => cellIso h₁ (.hexR a b c)) ∧
    H.hexS = fun a b c => cellIso h₁ (.hexS a b c)) ∧
  ∃ σ : Syllepsis (braiding h₃), σ.app = fun a b => cellIso h₁ (.syllepsis a b)

/-- The pentagonator. -/
def pentagonator (h₄ : Laws₄ h₃) : Pentagonator (tensorAssociator h₃) where
  app a b c d := cellIso h₁ (.pentagonator a b c d)
  naturality := by obtain ⟨⟨_, n⟩, e⟩ := h₄.1; dsimp only at e; subst e; exact @n

/-- The 2-unitors. -/
def twoUnitors (h₄ : Laws₄ h₃) : TwoUnitors (tensorUnit h₃) where
  lambda a b := cellIso h₁ (.lambda a b)
  lambda_naturality := by
    obtain ⟨⟨_, n, _, _, _, _⟩, e, -⟩ := h₄.2.1; dsimp only at e; subst e; exact @n
  mu a b := cellIso h₁ (.mu a b)
  mu_naturality := by
    obtain ⟨⟨_, _, _, n, _, _⟩, -, e, -⟩ := h₄.2.1; dsimp only at e; subst e; exact @n
  rho a b := cellIso h₁ (.rho a b)
  rho_naturality := by
    obtain ⟨⟨_, _, _, _, _, n⟩, -, -, e⟩ := h₄.2.1; dsimp only at e; subst e; exact @n

/-- The hexagonators. -/
def hexagonators (h₄ : Laws₄ h₃) : Hexagonators (braiding h₃) where
  hexR a b c := cellIso h₁ (.hexR a b c)
  hexR_naturality := by
    obtain ⟨⟨_, n, _, _⟩, e, -⟩ := h₄.2.2.1; dsimp only at e; subst e; exact @n
  hexS a b c := cellIso h₁ (.hexS a b c)
  hexS_naturality := by
    obtain ⟨⟨_, _, _, n⟩, -, e⟩ := h₄.2.2.1; dsimp only at e; subst e; exact @n

/-- The syllepsis. -/
def syllepsis (h₄ : Laws₄ h₃) : Syllepsis (braiding h₃) where
  app a b := cellIso h₁ (.syllepsis a b)
  naturality := by obtain ⟨⟨_, n⟩, e⟩ := h₄.2.2.2; dsimp only at e; subst e; exact @n

/-- The fifth layer of laws: the axioms of a symmetric monoidal bicategory. -/
def Laws₅ (h₄ : Laws₄ h₃) : Prop :=
  (pentagonator h₄).Associahedron ∧ (twoUnitors h₄).UnitPrism₂ (pentagonator h₄) ∧
  (twoUnitors h₄).UnitPrism₃ (pentagonator h₄) ∧
  (hexagonators h₄).ShuffleOneThree (pentagonator h₄) ∧
  (hexagonators h₄).ShuffleThreeOne (pentagonator h₄) ∧
  (hexagonators h₄).ShuffleTwoTwo (pentagonator h₄) ∧ (hexagonators h₄).BreenPolytope ∧
  (syllepsis h₄).CompatR (hexagonators h₄) ∧ (syllepsis h₄).CompatS (hexagonators h₄) ∧
  (syllepsis h₄).Symmetric

end Structure

/-- The operations satisfy the laws of a symmetric monoidal bicategory. -/
def IsLawful (D : SymOps) : Prop :=
  ∃ (h₁ : D.Laws₁) (h₂ : Laws₂ h₁) (h₃ : Laws₃ h₂) (h₄ : Laws₄ h₃), Laws₅ h₄

/-- The symmetric monoidal bicategory given by operations that satisfy the laws. -/
def toBicat (D : SymOps) (h : D.IsLawful) : SymmetricMonoidalBicat.{0, 0, 0} where
  carrier := Carrier h.fst
  tensor := tensorAssociator h.snd.snd.fst
  pentagonator := pentagonator h.snd.snd.snd.fst
  associahedron := h.snd.snd.snd.snd.1
  unit := tensorUnit h.snd.snd.fst
  coherentUnitors := ⟨twoUnitors h.snd.snd.snd.fst, h.snd.snd.snd.snd.2.1, h.snd.snd.snd.snd.2.2.1⟩
  str :=
    { unitLaws := ⟨rfl, h.snd.snd.snd.snd.2.1, h.snd.snd.snd.snd.2.2.1⟩
      braiding := braiding h.snd.snd.fst
      hexagonators := hexagonators h.snd.snd.snd.fst
      shuffleOneThree := h.snd.snd.snd.snd.2.2.2.1
      shuffleThreeOne := h.snd.snd.snd.snd.2.2.2.2.1
      shuffleTwoTwo := h.snd.snd.snd.snd.2.2.2.2.2.1
      breenPolytope := h.snd.snd.snd.snd.2.2.2.2.2.2.1
      syllepsis := syllepsis h.snd.snd.snd.fst
      compatR := h.snd.snd.snd.snd.2.2.2.2.2.2.2.1
      compatS := h.snd.snd.snd.snd.2.2.2.2.2.2.2.2.1
      symmetric := h.snd.snd.snd.snd.2.2.2.2.2.2.2.2.2 }

/-- The operations of a symmetric monoidal bicategory on objects and 1-cells. -/
def ofBicat₁ (N : SymmetricMonoidalBicat.{0, 0, 0}) : SymOps₁ where
  Obj := N.carrier
  Hom a b := a ⟶ b
  unit := N.unit.unit
  tensorObj a b := N.tensor.tensorObj a b
  id a := 𝟙 a
  comp f g := f ≫ g
  tensorHom f g := N.tensor.tensorHom f g
  assoc a b c := N.tensor.assocApp a b c
  assocInv a b c := N.tensor.assocInvApp a b c
  left a := N.unit.lApp a
  leftInv a := N.unit.leftUnitor.inv.app a
  right a := N.unit.rApp a
  rightInv a := N.unit.rightUnitor.inv.app a
  braid a b := N.str.braiding.bApp a b
  braidInv a b := N.str.braiding.bInvApp a b

/-- The structure 2-cell of a symmetric monoidal bicategory with a given name. -/
noncomputable def isoOfBicat (N : SymmetricMonoidalBicat.{0, 0, 0}) {a b : N.carrier}
    {f g : a ⟶ b} (x : SymCell (ofBicat₁ N) f g) : f ≅ g :=
  SymCell.rec (O := ofBicat₁ N) (motive := @fun (a b : N.carrier) (f g : a ⟶ b) _ => f ≅ g)
    (fun f g h => Bicategory.associator (B := N.carrier) f g h)
    (fun f => Bicategory.leftUnitor (B := N.carrier) f)
    (fun f => Bicategory.rightUnitor (B := N.carrier) f) (fun a b => N.tensor.tensorIdIso a b)
    (fun f f' g g' => tensorator N.tensor.tensor f f' g g')
    (fun f g h => N.tensor.assocNat f g h) (fun f g h => N.tensor.assocInvNat f g h)
    (fun a b c => N.tensor.assocUnitIso a b c) (fun a b c => N.tensor.assocCounitIso a b c)
    (fun f => N.unit.lNat f) (fun f => N.unit.leftUnitor.inv.naturality f)
    (fun a => N.unit.leftUnitor.unitAppIso a) (fun a => N.unit.leftUnitor.counitAppIso a)
    (fun f => N.unit.rNat f) (fun f => N.unit.rightUnitor.inv.naturality f)
    (fun a => N.unit.rightUnitor.unitAppIso a) (fun a => N.unit.rightUnitor.counitAppIso a)
    (fun f g => N.str.braiding.bNat f g) (fun f g => N.str.braiding.bInvNat f g)
    (fun a b => Equivalence.unitAppIso N.str.braiding (a, b))
    (fun a b => N.str.braiding.bCounitIso a b) (fun a b c d => N.pentagonator.app a b c d)
    (fun a b => N.unitors.lambda a b) (fun a b => N.unitors.mu a b)
    (fun a b => N.unitors.rho a b) (fun a b c => N.str.hexagonators.hexR a b c)
    (fun a b c => N.str.hexagonators.hexS a b c) (fun a b => N.str.syllepsis.app a b) x

/-- The operations of a symmetric monoidal bicategory. -/
noncomputable def ofBicat (N : SymmetricMonoidalBicat.{0, 0, 0}) : SymOps where
  toSymOps₁ := ofBicat₁ N
  Hom₂ := @fun (a b : N.carrier) (f g : a ⟶ b) => f ⟶ g
  id₂ := @fun (a b : N.carrier) (f : a ⟶ b) => 𝟙 f
  vcomp := @fun (a b : N.carrier) (f g h : a ⟶ b) (η : f ⟶ g) (θ : g ⟶ h) => η ≫ θ
  whiskerLeft := @fun (a b c : N.carrier) (f : a ⟶ b) (g h : b ⟶ c) (η : g ⟶ h) => f ◁ η
  whiskerRight := @fun (a b c : N.carrier) (f g : a ⟶ b) (η : f ⟶ g) (h : b ⟶ c) => η ▷ h
  tensor₂ := @fun (a b a' b' : N.carrier) (f g : a ⟶ b) (f' g' : a' ⟶ b') (η : f ⟶ g)
    (θ : f' ⟶ g') => N.tensor.tensor.map₂ (η ×ₘ θ : f ×ₘ f' ⟶ g ×ₘ g')
  cell := @fun (a b : N.carrier) (_ _ : a ⟶ b) x => (isoOfBicat N x).hom
  cellInv := @fun (a b : N.carrier) (_ _ : a ⟶ b) x => (isoOfBicat N x).inv

end SymOps

end ComplementaryLemmas
