import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.ULift

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- `h` is a composite of `f` then `g`: some 2-simplex has faces `d₂ = f`, `d₀ = g`,
`d₁ = h` (the data of `Edge.CompStruct`, without fixing the vertices in the types).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
def IsComposite {C : SSet.{u}} (f g h : C _⦋1⦌) : Prop :=
  ∃ s : C _⦋2⦌, C.δ 2 s = f ∧ C.δ 0 s = g ∧ C.δ 1 s = h

namespace MonoidalData

variable {C : SSet.{u}} (μ : MonoidalData C)

/-- The functor `a ⊗ - : C ⟶ C`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
noncomputable def tensorLeft (a : C _⦋0⦌) : C ⟶ C := lift (const a) (𝟙 C) ≫ μ.tensor

/-- The functor `- ⊗ b : C ⟶ C`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
noncomputable def tensorRight (b : C _⦋0⦌) : C ⟶ C := lift (𝟙 C) (const b) ≫ μ.tensor

/-- For `l : a ⊗ b → d`, `r : b ⊗ c → e`, `p : d ⊗ c → t`, `q : a ⊗ e → t`, the square
`p ∘ (l ⊗ c) ≃ q ∘ (a ⊗ r) ∘ α_{a,b,c}` commutes up to homotopy: composites `h` of `l ⊗ c`, `p`
and `k` of `a ⊗ r`, `q` exist with `h` a composite of `α_{a,b,c}`, `k`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
def IsAssociative (a b c : C _⦋0⦌) (l r p q : C _⦋1⦌) : Prop :=
  ∃ h k : C _⦋1⦌, IsComposite ((μ.tensorRight c).app _ l) p h ∧
    IsComposite ((μ.tensorLeft a).app _ r) q k ∧
    IsComposite (μ.associator.component (a, b, c)).edge k h

/-- `u : 𝟙 → a` is a left unit for `act : a ⊗ m → m`: `act ∘ (u ⊗ m) ≃ λ_m`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
def IsLeftUnital (m : C _⦋0⦌) (u act : C _⦋1⦌) : Prop :=
  IsComposite ((μ.tensorRight m).app _ u) act (μ.leftUnitor.component m).edge

/-- `u : 𝟙 → a` is a right unit for `act : m ⊗ a → m`: `act ∘ (m ⊗ u) ≃ ρ_m`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
def IsRightUnital (m : C _⦋0⦌) (u act : C _⦋1⦌) : Prop :=
  IsComposite ((μ.tensorLeft m).app _ u) act (μ.rightUnitor.component m).edge

/-- An associative algebra object of a monoidal ∞-category, to first order: an object
`A`, a unit `𝟙 → A` and a multiplication `A ⊗ A → A`, associative and unital up to homotopy.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
structure AlgebraObject where
  /-- The underlying object. -/
  X : C _⦋0⦌
  /-- The unit `𝟙 → A`. -/
  one : Edge μ.unit X
  /-- The multiplication `A ⊗ A → A`. -/
  mul : Edge (μ.tensor.app _ (X, X)) X
  assoc : μ.IsAssociative X X X mul.edge mul.edge mul.edge mul.edge
  one_mul : μ.IsLeftUnital X one.edge mul.edge
  mul_one : μ.IsRightUnital X one.edge mul.edge

/-- A left module object over an algebra object `A`, to first order: an object `M` with an action
`A ⊗ M → M`, `(ab)m ≃ a(bm)` and `1m ≃ m` up to homotopy (each law the existence of 2-simplices).
This is the naive notion, not the one used in the source: on p. 12 the source takes module objects
in the sense of Lurie [L4, 2.1], with their higher coherences. No higher coherence is recorded
here. The algebra object with all its coherences is `SSet.IsAssocAlgebraObject`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
structure LeftModule (A : μ.AlgebraObject) where
  /-- The underlying object. -/
  X : C _⦋0⦌
  /-- The action `A ⊗ M → M`. -/
  act : Edge (μ.tensor.app _ (A.X, X)) X
  assoc : μ.IsAssociative A.X A.X X A.mul.edge act.edge act.edge act.edge
  one_act : μ.IsLeftUnital X A.one.edge act.edge

/-- A right module object over `A`, to first order: an object `M` with an action `M ⊗ A → M`,
`(ma)b ≃ m(ab)` and `m1 ≃ m` up to homotopy (each law the existence of 2-simplices). This is the
naive notion, not the one used in the source: on p. 12 the source takes module objects in the
sense of Lurie [L4, 2.1], with their higher coherences, and has no separate sentence for right
modules. No higher coherence is recorded here. The algebra object with all its coherences is
`SSet.IsAssocAlgebraObject`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 2.1].
Catalogue: rt-def-module-object. -/
structure RightModule (A : μ.AlgebraObject) where
  /-- The underlying object. -/
  X : C _⦋0⦌
  /-- The action `M ⊗ A → M`. -/
  act : Edge (μ.tensor.app _ (X, A.X)) X
  assoc : μ.IsAssociative X A.X A.X act.edge A.mul.edge act.edge act.edge
  act_one : μ.IsRightUnital X A.one.edge act.edge

/-- An `A`-`B`-bimodule: a left `A`-module with a right `B`-action, `(am)b ≃ a(mb)`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §5.1, unnumbered (before Definition 5.1).
Catalogue: rt-con-bimodule-structure-algebra-itself. -/
structure Bimodule (A B : μ.AlgebraObject) extends μ.LeftModule A where
  /-- The right action `M ⊗ B → M`. -/
  actRight : Edge (μ.tensor.app _ (X, B.X)) X
  assoc_right : μ.IsAssociative X B.X B.X actRight.edge B.mul.edge actRight.edge actRight.edge
  act_one_right : μ.IsRightUnital X B.one.edge actRight.edge
  middle_assoc : μ.IsAssociative A.X X B.X act.edge actRight.edge actRight.edge act.edge

variable {μ} in
/-- `A` as an `A`-bimodule, both actions the multiplication (the `A ⊗ A^op`-module `A`).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §5.1, unnumbered (before Definition 5.1).
Catalogue: rt-con-bimodule-structure-algebra-itself. -/
def AlgebraObject.regularBimodule (A : μ.AlgebraObject) : μ.Bimodule A A where
  X := A.X
  act := A.mul
  assoc := A.assoc
  one_act := A.one_mul
  actRight := A.mul
  assoc_right := A.assoc
  act_one_right := A.mul_one
  middle_assoc := A.assoc

/-- A *symmetric structure* on the monoidal structure `μ`: a natural equivalence
`β_{a,b} : b ⊗ a → a ⊗ b` that satisfies the hexagon and is its own inverse, both up to homotopy.
These are the usual laws of a symmetric monoidal category; the higher coherences of a symmetric
monoidal ∞-category are not part of it.

See more: lurie-ha p.183 -/
structure SymmetricData where
  /-- The braiding `β_{a,b} : b ⊗ a → a ⊗ b`. -/
  braiding : Homotopy (lift (snd C C) (fst C C) ≫ μ.tensor) μ.tensor
  invertible : braiding.ComponentwiseInvertible
  /-- The hexagon and the symmetry of the braiding. -/
  laws : ComplementaryLemmas.BraidingLaws μ.associator braiding

/-- An E1-algebra in a symmetric monoidal ∞-category, to first order: an algebra object
with the operation `mulOp : x ⊗ y ↦ yx` of the second component of `E1(2)`, itself unital and
associative, with `mulOp ≃ mul ∘ β` and `mul ≃ mulOp ∘ β`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §5.1, unnumbered (before Definition 5.1).
Catalogue: rt-def-opposite-algebra. -/
structure E1Algebra (σ : μ.SymmetricData) extends μ.AlgebraObject where
  /-- The reversed multiplication `x ⊗ y ↦ yx`. -/
  mulOp : Edge (μ.tensor.app _ (X, X)) X
  assoc_op : μ.IsAssociative X X X mulOp.edge mulOp.edge mulOp.edge mulOp.edge
  one_mulOp : μ.IsLeftUnital X one.edge mulOp.edge
  mulOp_one : μ.IsRightUnital X one.edge mulOp.edge
  braiding_mul : IsComposite (σ.braiding.component (X, X)).edge mul.edge mulOp.edge
  braiding_mulOp : IsComposite (σ.braiding.component (X, X)).edge mulOp.edge mul.edge

variable {μ} in
/-- The opposite algebra `A^op = τ*A`: `τ` swaps the two components of `E1(2)`, so `A^op` has
multiplication `mulOp = mul ∘ β`, `x ⊗ y ↦ yx`, and `(A^op)^op = A`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §5.1, unnumbered (before Definition 5.1).
Catalogue: rt-def-opposite-algebra. -/
def E1Algebra.op {σ : μ.SymmetricData} (A : μ.E1Algebra σ) : μ.E1Algebra σ where
  X := A.X
  one := A.one
  mul := A.mulOp
  assoc := A.assoc_op
  one_mul := A.one_mulOp
  mul_one := A.mulOp_one
  mulOp := A.mul
  assoc_op := A.assoc
  one_mulOp := A.one_mul
  mulOp_one := A.mul_one
  braiding_mul := A.braiding_mulOp
  braiding_mulOp := A.braiding_mul

variable {μ} in
/-- A map `f : M → N` of left `A`-modules, to first order: `f ∘ act ≃ act ∘ (A ⊗ f)`,
both composites of `A ⊗ M → N` witnessed by 2-simplices with a common long edge.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.2.1, unnumbered (functor (E.1)).
Catalogue: rt-con-fully-faithful-embedding-e1-algebras-pointed-dg-categories. -/
def LeftModule.IsHom {A : μ.AlgebraObject} (M N : μ.LeftModule A) (f : Edge M.X N.X) : Prop :=
  ∃ h : C _⦋1⦌, IsComposite M.act.edge f.edge h ∧
    IsComposite ((μ.tensorLeft A.X).app _ f.edge) N.act.edge h

variable {μ}

/-- The functor `- · m : C ⟶ M` of a left action.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.2.1, unnumbered (functor (E.2)).
Catalogue: rt-con-endomorphism-algebra-right-adjoint-e1-algebra-embedding. -/
noncomputable def LeftAction.actOn {M : SSet.{u}} (A : μ.LeftAction M) (m : M _⦋0⦌) : C ⟶ M :=
  lift (𝟙 C) (const m) ≫ A.act

end MonoidalData

end SSet
