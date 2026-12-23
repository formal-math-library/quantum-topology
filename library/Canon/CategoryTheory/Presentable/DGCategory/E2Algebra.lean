import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal.Duality
import Canon.CategoryTheory.Monoidal.AlgebraObject.ModuleCategory
import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Canon.CategoryTheory.Presentable.DGCategory.Cont
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- `q` is a loop square of `x` with apex `y`, exhibiting `y = Ω x`: a cartesian square
with corners `y` (`∅`), zero objects (`{0}`, `{1}`) and `x` (`{0, 1}`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.5.1.
Catalogue: rt-def-graded-commutative-algebra-associated-e2-algebra-acting-dg-c. -/
def IsLoopSquare {X : SSet.{u}} (q : cube 2 ⟶ X) (x y : X _⦋0⦌) : Prop :=
  IsCartesianCube q ∧ q.app (.op ⦋0⦌) (nerveEquiv.symm (ULift.up ∅)) = y ∧
    (∀ i : Fin 2, IsZeroObject X (q.app (.op ⦋0⦌) (nerveEquiv.symm (ULift.up {i})))) ∧
      q.app (.op ⦋0⦌) (nerveEquiv.symm (ULift.up Finset.univ)) = x

/-- `z` is a cofibre of `f : x → y`: the corner `{0, 1}` of a pushout square whose edge
`∅ → {0}` is `f` and whose corner `{1}` is a zero object.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.5.1, unnumbered.
Catalogue: rt-con-e2-algebra-o-non-cocomplete-monoidal-dg-category. -/
def IsCofiber {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) (z : X _⦋0⦌) : Prop :=
  ∃ q : cube 2 ⟶ X, IsStronglyCocartesianCube q ∧
    q.app (.op ⦋1⦌) (nerve.edgeMk (homOfLE (show (⟨∅⟩ : ULift.{u} (Finset (Fin 2))) ≤ ⟨{0}⟩ from
      Finset.empty_subset _))).edge = f.edge ∧
    IsZeroObject X (q.app (.op ⦋0⦌) (nerveEquiv.symm (ULift.up {1}))) ∧
      q.app (.op ⦋0⦌) (nerveEquiv.symm (ULift.up Finset.univ)) = z

/-- An algebra object of `DGCat^cont` (a monoidal DG category): a DG category with a monoidal
structure whose tensor product is `V`-bilinear.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.4.
Catalogue: rt-def-module-category-monoidal-category-2. -/
structure MonoidalDGCat (V : SSet.{u}) (μ : MonoidalData V) where
  /-- The underlying DG category. -/
  cat : DGCat.{w} V μ
  /-- The monoidal structure. -/
  monoidal : MonoidalData cat.carrier
  bilinear : cat.IsBilinear cat monoidal.tensor

/-- An object of `O-mod`, the ∞-category of `O`-module categories in `DGCat^cont`: a DG category
`M` with a left action of `O`, `V`-bilinear (continuous in each variable and balanced).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.4.
Catalogue: rt-def-module-category-monoidal-category-2. -/
structure MonoidalDGCat.ModuleCategory {V : SSet.{u}} {μ : MonoidalData V}
    (O : MonoidalDGCat.{w} V μ) where
  /-- The underlying DG category. -/
  cat : DGCat.{w} V μ
  /-- The action `O × M → M`. -/
  act : O.monoidal.LeftAction cat.carrier
  bilinear : O.cat.IsBilinear cat act.act

end SSet

namespace SSet.MonoidalData

variable {C : SSet.{u}} (μ : MonoidalData C)

/-- `sh : (a ⊗ b) ⊗ (c ⊗ d) → (a ⊗ c) ⊗ (b ⊗ d)` is the middle-four shuffle
`(x ⊗ y) ⊗ (z ⊗ t) ↦ (x ⊗ z) ⊗ (y ⊗ t)`, with `sh ∘ α ≃ α ∘ (g ⊗ d)` and
`g : (a ⊗ b) ⊗ c → (a ⊗ c) ⊗ b` pinned by `α ∘ g ≃ (a ⊗ β) ∘ α`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.1, unnumbered.
Catalogue: rt-def-e2-algebra. -/
def IsShuffle (σ : μ.SymmetricData) (a b c d : C _⦋0⦌) (sh : C _⦋1⦌) : Prop :=
  ∃ g k h : C _⦋1⦌, IsComposite (μ.associator.component (a, b, c)).edge
      ((μ.tensorLeft a).app _ (σ.braiding.component (c, b)).edge) k ∧
    IsComposite g (μ.associator.component (a, c, b)).edge k ∧
    IsComposite ((μ.tensorRight d).app _ g)
      (μ.associator.component (μ.tensor.app _ (a, c), b, d)).edge h ∧
    IsComposite (μ.associator.component (μ.tensor.app _ (a, b), c, d)).edge sh h

/-- The interchange law `n ∘ (m ⊗ m) ∘ sh ≃ m ∘ (n ⊗ n)` of two multiplications on `a`:
`n` is a map of `m`-algebras `a ⊗ a → a`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.1, unnumbered.
Catalogue: rt-def-e2-algebra. -/
def IsInterchange (σ : μ.SymmetricData) (a : C _⦋0⦌) (m n : C _⦋1⦌) : Prop :=
  ∃ sh k h : C _⦋1⦌, μ.IsShuffle σ a a a a sh ∧ IsComposite sh (μ.tensor.app _ (m, m)) k ∧
    IsComposite k n h ∧ IsComposite (μ.tensor.app _ (n, n)) m h

/-- An E2-algebra `A ∈ E1-Alg(E1-Alg)`, to first order: the interior E1-algebra `int`
and the exterior E1-algebra `ext` on the same object with the same unit, `ext` a map of
`int`-algebras (the interchange law for `mul` and `mulOp` of each).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.1, unnumbered.
Catalogue: rt-def-e2-algebra. -/
structure E2Algebra (σ : μ.SymmetricData) where
  /-- The interior multiplication. -/
  int : μ.E1Algebra σ
  /-- The exterior multiplication. -/
  ext : μ.E1Algebra σ
  ext_X : ext.X = int.X
  ext_one : ext.one.edge = int.one.edge
  interchange (m n : C _⦋1⦌) : m = int.mul.edge ∨ m = int.mulOp.edge →
    n = ext.mul.edge ∨ n = ext.mulOp.edge → μ.IsInterchange σ int.X m n

variable {μ} {σ : μ.SymmetricData}

/-- `A^{int-op}`, the E2-algebra with the interior multiplication reversed.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.3, unnumbered.
Catalogue: rt-def-opposite-e2-algebras-int-op-ext-op-op. -/
def E2Algebra.intOp (A : μ.E2Algebra σ) : μ.E2Algebra σ where
  int := A.int.op
  ext := A.ext
  ext_X := A.ext_X
  ext_one := A.ext_one
  interchange m n hm hn := A.interchange m n hm.symm hn

/-- For modules `M`, `N`, `P` over an algebra `B` on `A` (`A^{int-op}` for `⊗_A`), the edge
`f : M ⊗ N → P` is `ext`-equivariant: `A ⊗ A` acts on `M ⊗ N` through the middle-four shuffle and
the two actions, and on `P` through `ext`, `f ∘ (act ⊗ act) ∘ sh ≃ act ∘ (ext.mul ⊗ f)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.2.2, unnumbered.
Catalogue: rt-con-monoidal-structure-mod-e2-algebra-relative-tensor-product-m1. -/
def E2Algebra.IsExtEquivariant (A : μ.E2Algebra σ) {B : μ.AlgebraObject} (M N P : μ.LeftModule B)
    (f : C _⦋1⦌) : Prop :=
  ∃ sh k h : C _⦋1⦌, μ.IsShuffle σ B.X B.X M.X N.X sh ∧
    IsComposite sh (μ.tensor.app _ (M.act.edge, N.act.edge)) k ∧ IsComposite k f h ∧
    IsComposite (μ.tensor.app _ (A.ext.mul.edge, f)) P.act.edge h

/-- The monoidal structure on `A^{int-op}-mod` with unit object `A`, `M₁, M₂ ↦ M₁ ⊗_A M₂`,
induction along the exterior multiplication `A ⊗ A → A`: a `V`-bilinear monoidal structure whose
unit is the point `A`, with an induction unit `u : M₁ ⊗ M₂ → M₁ ⊗_A M₂` that is `ext`-equivariant.
This is a first-order truncation: `u` is only asked to be `ext`-equivariant, and no universal
property is asked of it; the universal property of induction returns only when it is stated in
`(A ⊗ A)`-mod. On `A ⊗ A → A ⊗_A A ≃ A`, `u` is `ext.mul`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.2.2, unnumbered.
Catalogue: rt-con-monoidal-structure-mod-e2-algebra-relative-tensor-product-m1. -/
structure E2Algebra.ModMonoidal (A : μ.E2Algebra σ) extends
    ModuleCategory.{w} μ A.int.op.toAlgebraObject where
  /-- The tensor product `M₁ ⊗_A M₂`. -/
  monoidal : MonoidalData cat.carrier
  bilinear : cat.IsBilinear cat monoidal.tensor
  unit_eq : monoidal.unit = point
  /-- The induction unit `M₁ ⊗ M₂ → M₁ ⊗_A M₂` on underlying objects. -/
  indUnit (x y : cat.carrier _⦋0⦌) : Edge (μ.tensor.app _ (forget.app _ x, forget.app _ y))
    (forget.app _ (monoidal.tensor.app _ (x, y)))
  indUnit_equivariant (x y : cat.carrier _⦋0⦌) : A.IsExtEquivariant (module x) (module y)
    (module (monoidal.tensor.app _ (x, y))) (indUnit x y).edge
  indUnit_point : ∃ e : Edge (monoidal.tensor.app _ (point, point)) point,
    Nonempty e.InvStruct ∧
      IsComposite (indUnit point point).edge (forget.app _ e.edge) A.ext.mul.edge

/-- `A^{int-op}-mod` as a monoidal DG category.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.2.2, unnumbered.
Catalogue: rt-con-monoidal-structure-mod-e2-algebra-relative-tensor-product-m1. -/
def E2Algebra.ModMonoidal.toMonoidalDGCat {A : μ.E2Algebra σ} (M : E2Algebra.ModMonoidal.{w} A) :
    MonoidalDGCat.{w} C μ :=
  ⟨M.cat, M.monoidal, M.bilinear⟩

/-- A (left) action of an E2-algebra `A` on a DG category `D`: a `V`-bilinear action on `D` of
the monoidal DG category `A-mod = (A^{int-op})^{int-op}-mod`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.3.2, unnumbered.
Catalogue: rt-def-left-right-action-e2-algebra-dg-category. -/
structure E2Algebra.LeftAction (A : μ.E2Algebra σ) (D : DGCat.{w} C μ) where
  /-- The monoidal DG category `A-mod`. -/
  mod : E2Algebra.ModMonoidal.{w} A.intOp
  /-- The action `A-mod × D → D`. -/
  act : mod.monoidal.LeftAction D.carrier
  bilinear : mod.cat.IsBilinear D act.act

/-- A right action of `A` on `D`: a left action of `A^{int-op}`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.3.2, unnumbered.
Catalogue: rt-def-left-right-action-e2-algebra-dg-category. -/
abbrev E2Algebra.RightAction (A : μ.E2Algebra σ) (D : DGCat.{w} C μ) : Type _ :=
  A.intOp.LeftAction D

/-- `Ā = ⊕ₙ H^{2n}(A)` of an E2-algebra `A`, with the objects `𝟙[k]` (`𝟙[k-1]` a loop object of
`𝟙[k]`, exhibited by a chosen loop square `loopSq (k - 1)`) and the equivalences
`𝟙[a] ⊗ 𝟙[b] ≃ 𝟙[a + b]` through which its product is formed: `𝟙[0] ⊗ 𝟙[b] ≃ 𝟙[b]` and
`𝟙[a] ⊗ 𝟙[0] ≃ 𝟙[a]` are the unitors, and `𝟙[a] ⊗ 𝟙[b] ≃ 𝟙[a + b]` is the loop of
`𝟙[a + 1] ⊗ 𝟙[b] ≃ 𝟙[a + b + 1]` under `Ω(x) ⊗ y ≃ Ω(x ⊗ y)`: a map from `loopSq a ⊗ 𝟙[b]` to
`loopSq (a + b)` with these components. Looping in the first variable only: the same pin in the
second variable, with the same fixed squares, differs from it by the flip of `Ω²`, a sign.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.5.1.
Catalogue: rt-def-graded-commutative-algebra-associated-e2-algebra-acting-dg-c. -/
structure E2Algebra.EvenCohomology (A : μ.E2Algebra σ) where
  /-- The object `𝟙[k]`. -/
  shift : ℤ → C _⦋0⦌
  shift_zero : shift 0 = μ.unit
  isLoop (k : ℤ) : IsLoop C (shift (k + 1)) (shift k)
  /-- The chosen loop square exhibiting `𝟙[k] = Ω 𝟙[k + 1]`. -/
  loopSq (k : ℤ) : cube 2 ⟶ C
  isLoopSquare_loopSq (k : ℤ) : IsLoopSquare (loopSq k) (shift (k + 1)) (shift k)
  /-- The equivalence `𝟙[a] ⊗ 𝟙[b] ≃ 𝟙[a + b]`. -/
  shiftMul (a b : ℤ) : Edge (μ.tensor.app _ (shift a, shift b)) (shift (a + b))
  shiftMul_inv (a b : ℤ) : Nonempty (shiftMul a b).InvStruct
  shiftMul_zero_left (b : ℤ) : IsComposite (Edge.id (μ.tensor.app _ (shift 0, shift b))).edge
    (shiftMul 0 b).edge (μ.leftUnitor.component (shift b)).edge
  shiftMul_zero_right (a : ℤ) : IsComposite (Edge.id (μ.tensor.app _ (shift a, shift 0))).edge
    (shiftMul a 0).edge (μ.rightUnitor.component (shift a)).edge
  shiftMul_loop_left (a b : ℤ) : ∃ T : Homotopy (loopSq a ≫ μ.tensorRight (shift b))
      (loopSq (a + b)),
    IsComposite (T.component (nerveEquiv.symm (ULift.up ∅))).edge (Edge.id (shift (a + b))).edge
        (shiftMul a b).edge ∧
      IsComposite (T.component (nerveEquiv.symm (ULift.up .univ))).edge
        (Edge.id (shift (a + b + 1))).edge (shiftMul (a + 1) b).edge

/-- The graded piece `H^{2n}(A)` of `Ā`: homotopy classes of maps `𝟙[-2n] → A`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.5.1.
Catalogue: rt-def-graded-commutative-algebra-associated-e2-algebra-acting-dg-c. -/
abbrev E2Algebra.EvenCohomology.piece {A : μ.E2Algebra σ} (H : A.EvenCohomology) (n : ℤ) :
    Type u :=
  Quot (Edge.Homotopic (x := H.shift (-(2 * n))) (y := A.int.X))

/-- The product of `Ā`: `z = x · y` if representatives satisfy `h ∘ (𝟙[a] ⊗ 𝟙[b] ≃ 𝟙[a+b]) ≃
m ∘ (f ⊗ g)`, with `m` the interior multiplication.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.5.1.
Catalogue: rt-def-graded-commutative-algebra-associated-e2-algebra-acting-dg-c. -/
def E2Algebra.EvenCohomology.IsMul {A : μ.E2Algebra σ} (H : A.EvenCohomology) {m n : ℤ}
    (x : H.piece m) (y : H.piece n) (z : H.piece (m + n)) : Prop :=
  ∃ (f : Edge (H.shift (-(2 * m))) A.int.X) (g : Edge (H.shift (-(2 * n))) A.int.X)
    (h : Edge (H.shift (-(2 * (m + n)))) A.int.X) (k : C _⦋1⦌),
    Quot.mk _ f = x ∧ Quot.mk _ g = y ∧ Quot.mk _ h = z ∧
    IsComposite (μ.tensor.app _ (f.edge, g.edge)) A.int.mul.edge k ∧
    IsComposite (H.shiftMul (-(2 * m)) (-(2 * n))).edge h.edge k

end SSet.MonoidalData

namespace SSet

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- `A_O`, the E2-algebra of a monoidal DG category `O`: an E2-algebra whose interior E1-algebra
is `End(1_O) = Maps_O(1_O, 1_O)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.2.3, unnumbered.
Catalogue: rt-con-e2-algebra-o-symmetric-monoidal-category. -/
structure MonoidalDGCat.UnitEndAlgebra (O : MonoidalDGCat.{w} V μ) (σ : μ.SymmetricData) where
  /-- The E2-algebra `A_O`. -/
  alg : μ.E2Algebra σ
  /-- `End(1_O)`. -/
  endo : MonoidalData.EndomorphismAlgebra σ O.cat O.monoidal.unit
  int_eq : alg.int = endo.alg

/-- A non-cocomplete monoidal DG category `′O` with `Ind(′O) = O`: a full DG subcategory of compact
objects (containing a zero object, closed under loops, suspensions and cofibres of edges between
its objects) generating `O` (an object with `Maps(s, c)` contractible for all `s ∈ ′O` is zero),
closed under `⊗` and containing the unit object `1_O`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.5.1, unnumbered.
Catalogue: rt-con-e2-algebra-o-non-cocomplete-monoidal-dg-category. -/
structure MonoidalDGCat.SmallMonoidal (O : MonoidalDGCat.{w} V μ) where
  /-- The objects of `′O`. -/
  obj : O.cat.carrier _⦋0⦌ → Prop
  compact (x : O.cat.carrier _⦋0⦌) : obj x → IsCompactObject.{w} x
  generates (c : O.cat.carrier _⦋0⦌) :
    (∀ s, obj s → trivialFibrations (toUnit (homSpace O.cat.carrier s c))) →
      IsZeroObject O.cat.carrier c
  tensor_mem (x y : O.cat.carrier _⦋0⦌) : obj x → obj y → obj (O.monoidal.tensor.app _ (x, y))
  unit_mem : obj O.monoidal.unit
  zero_mem : ∃ z, obj z ∧ IsZeroObject O.cat.carrier z
  loop_mem (x y : O.cat.carrier _⦋0⦌) : obj x → IsLoop O.cat.carrier x y → obj y
  deloop_mem (x y : O.cat.carrier _⦋0⦌) : obj y → IsLoop O.cat.carrier x y → obj x
  cofiber_mem {x y : O.cat.carrier _⦋0⦌} (f : Edge x y) (z : O.cat.carrier _⦋0⦌) :
    obj x → obj y → IsCofiber f z → obj z

/-- `A_{′O} := A_O` for `O = Ind(′O)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §F.5.1, unnumbered.
Catalogue: rt-con-e2-algebra-o-non-cocomplete-monoidal-dg-category. -/
abbrev MonoidalDGCat.SmallMonoidal.UnitEndAlgebra {O : MonoidalDGCat.{w} V μ}
    (_S : O.SmallMonoidal) (σ : μ.SymmetricData) : Type _ :=
  O.UnitEndAlgebra σ

/-- The natural transformation `H : e · - → e' · -` of an action `a` is induced by the
edge `g : e → e'`: `H` is homotopic to the whiskering `g · - : M × Δ¹ → C × M → M` as a whole
transformation, an edge of `Fun(M, M)`, not only componentwise. That is, a 2-simplex
`M × Δ² → M` of `Fun(M, M)` has faces `g · -` (`δ₂`), `H` (`δ₁`) and the identity of `e' · -`
(`δ₀`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.3.1, unnumbered.
Catalogue: rt-def-hochschild-cochain-complex-algebra. -/
def MonoidalData.LeftAction.IsInduced {C M : SSet.{u}} {ν : MonoidalData C} (a : ν.LeftAction M)
    {e e' : C _⦋0⦌} (g : Edge e e')
    (H : Homotopy (lift (const e) (𝟙 M) ≫ a.act) (lift (const e') (𝟙 M) ≫ a.act)) : Prop :=
  ∃ K : M ⊗ Δ[2] ⟶ M,
    M ◁ stdSimplex.δ 2 ≫ K = lift (snd M Δ[1] ≫ yonedaEquiv.symm g.edge) (fst M Δ[1]) ≫ a.act ∧
      M ◁ stdSimplex.δ 1 ≫ K = H.h ∧
        M ◁ stdSimplex.δ 0 ≫ K = fst M Δ[1] ≫ lift (const e') (𝟙 M) ≫ a.act

end SSet

namespace CategoryTheory.ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- `X'` is a shift of `X` by `n`: a closed invertible morphism `X' ⟶ X` of degree `n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.9, prose.
Catalogue: rt-def-pretriangulated-dg-category. -/
def IsShift (X X' : C) (n : ℤ) : Prop :=
  ∃ (e : X' ⟶ X) (e' : X ⟶ X'), e ∈ homDeg X' X n ∧ d X' X e = 0 ∧ e ≫ e' = 𝟙 X' ∧ e' ≫ e = 𝟙 X

/-- `Z` is a cone of `f : X ⟶ Y`, `Z = X[1] ⊕ Y` in Mathlib's `mappingCone` form:
`inl` (degree `1` here, `-1` cohomologically), `inr`, `fst` (degree `-1`), `snd`, with
`d inl = f ≫ inr`, `d snd = -(fst ≫ f)`, `inr`, `fst` closed.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.9, prose.
Catalogue: rt-def-pretriangulated-dg-category. -/
def IsCone {X Y : C} (f : X ⟶ Y) (Z : C) : Prop :=
  ∃ (inl : X ⟶ Z) (inr : Y ⟶ Z) (fst : Z ⟶ X) (snd : Z ⟶ Y),
    inl ∈ homDeg X Z 1 ∧ inr ∈ homDeg Y Z 0 ∧ fst ∈ homDeg Z X (-1) ∧ snd ∈ homDeg Z Y 0 ∧
    inl ≫ fst = 𝟙 X ∧ inr ≫ snd = 𝟙 Y ∧ inl ≫ snd = 0 ∧ inr ≫ fst = 0 ∧
    fst ≫ inl + snd ≫ inr = 𝟙 Z ∧ d Y Z inr = 0 ∧ d Z X fst = 0 ∧
    d X Z inl = f ≫ inr ∧ d Z Y snd = -(fst ≫ f)

variable (C) in
/-- A DG category is *strongly pretriangulated*: it has a zero object, every shift `X[n]`
(`n ∈ ℤ`) and a cone of every closed degree-`0` morphism; then `Ho(C)` is triangulated.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.9, prose.
Catalogue: rt-def-pretriangulated-dg-category. -/
def IsStronglyPretriangulated : Prop :=
  (∃ Z : C, 𝟙 Z = 0) ∧ (∀ (X : C) (n : ℤ), ∃ X', IsShift X X' n) ∧
    ∀ (X Y : C) (f : X ⟶ Y), f ∈ homDeg X Y 0 → d X Y f = 0 → ∃ Z, IsCone f Z

end CategoryTheory.ChainDGCategory
