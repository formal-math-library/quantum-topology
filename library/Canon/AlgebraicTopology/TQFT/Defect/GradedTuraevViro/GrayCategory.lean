import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum
import Mathlib.LinearAlgebra.Coevaluation

open CategoryTheory MonoidalCategory PivotalCategory Computad
open scoped TensorProduct DirectSum

noncomputable section

universe v u₁ u₂ u₃ w w' v₀ u u₀

namespace GradedTuraevViro

/-- The pre-2-category `F_d^p K_{D^G}` carrying the objects (one), 1-morphisms (words of signed
surface labels `g ∈ G`) and 2-morphisms (vertex-free diagrams, condition (4.7) on every line) of
`G^A`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered
  (following eq. 4.13).
Catalogue: qt-con-the-linear-gray-category-with-duals-g-a-associated-to-a-g-gr. -/
abbrev GrayPre (G : Type u₂) [Group G] : Type u₂ :=
  (DefectData₃.ofGroup G).computad.FreePivotalPreTwoCategory

variable {G : Type u₂} [Group G]

/-- The signed surface labels `(g, ε)` of a word of `K_d` (`ε = true` for `+`; a reversed letter
flips the sign, bulk letters carry none).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered
  (following eq. 4.13).
Catalogue: qt-con-the-linear-gray-category-with-duals-g-a-associated-to-a-g-gr. -/
def pathLabels {a : (DefectData₃.ofGroup G).computad.double.Obj} :
    ∀ {b : (DefectData₃.ofGroup G).computad.double.Obj}, Quiver.Path a b → List (G × Bool)
  | _, .nil => []
  | _, .cons p (.inl e) => pathLabels p ++
      (ULift.down e).1.elim (fun _ => []) fun y => [((y.1 : G), decide (y.2 = 1))]
  | _, .cons p (.inr e) => pathLabels p ++
      (ULift.down e).1.elim (fun _ => []) fun y => [((y.1 : G), !decide (y.2 = 1))]

variable {k : Type v} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSphericalFusion C k] {ι : Type u₃} [Finite ι]
  (A : SphericalFusionGrading k C G ι)

/-- The colourings of a word of labels: a simple `x_i` with `deg i = g` for each letter `(g, ε)`.
Auxiliary, ours: the word-level form of a colouring of the 2-strata (`c(r) ∈ I_{ℓ(r)}`, p. 50),
one simple representative per letter, `deg i` the grading's degree of the class of `x_i`; the sign
`ε` is ignored here and enters only in `H_c` (`cellData`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.14).
Catalogue: qt-def-space-of-3-morphisms-homg-a-x-y-in-the-gray-category-g-a. -/
def WordColoring (w : List (G × Bool)) : Type u₃ :=
  {c : List ι // List.Forall₂ (fun i x => A.deg i = x.1) c w}

/-- The colouring data of a diagram: its colourings, the colours they put on its bottom and top
words, and `⊗_j H_c(X_j)` over its vertices.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.14).
Catalogue: qt-def-space-of-3-morphisms-homg-a-x-y-in-the-gray-category-g-a. -/
structure ColData (ι : Type u₃) (k : Type v) [Field k] where
  /-- The colourings of the 2-strata. -/
  Col : Type u₃
  /-- The colours on the bottom word. -/
  src : Col → List ι
  /-- The colours on the top word. -/
  tgt : Col → List ι
  /-- `⊗_j H_c(X_j)`. -/
  space : Col → ModuleCat.{v} k

/-- The colouring data of a generator: a vertex `X_j` with independently coloured legs and
`H_c(X_j) = Hom(1, ⊗ x_{c(r)}^{ε})` read around it (top word, then the bottom word reversed); a
cap or cup with both legs on one 2-stratum (one colour) and no vertex.
Auxiliary, ours: the per-generator input of `colData`, not (4.14) itself. The cyclic word of a line
is read as `top ++ FreeGroup.invRev bottom` with the signs of `pathLabels`. Not claimed: that this
is the print's positive loop with its signs `ε_i` (p. 50); the opposite sense gives the dual space.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.14).
Catalogue: qt-def-space-of-3-morphisms-homg-a-x-y-in-the-gray-category-g-a. -/
def cellData {a b : (DefectData₃.ofGroup G).computad.double.Obj} {u v : Quiver.Path a b}
    (c : (DefectData₃.ofGroup G).computad.double.Cell u v) : ColData ι k :=
  match c with
  | .cell _ => ⟨WordColoring A (pathLabels u) × WordColoring A (pathLabels v), fun c => c.1.1,
      fun c => c.2.1, fun c => ModuleCat.of k (edgeSpace A id
        (List.zipWith (fun i x => (i, x.2)) c.2.1 (pathLabels v) ++
          FreeGroup.invRev (List.zipWith (fun i x => (i, x.2)) c.1.1 (pathLabels u))))⟩
  | .coev _ | .coev' _ => ⟨{c : List ι // List.Forall₂ (fun i x => A.deg i = x.1) c
      (pathLabels v) ∧ c = c.reverse}, fun _ => [], fun c => c.1, fun _ => ModuleCat.of k k⟩
  | .ev _ | .ev' _ => ⟨{c : List ι // List.Forall₂ (fun i x => A.deg i = x.1) c
      (pathLabels u) ∧ c = c.reverse}, fun c => c.1, fun _ => [], fun _ => ModuleCat.of k k⟩

/-- The colouring data of a diagram term: generators as in `cellData`; identities and whiskerings
add coloured lines and no vertex; a vertical composite has the colourings matching on the middle
word and the tensor product of the vertex spaces.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.14).
Catalogue: qt-def-space-of-3-morphisms-homg-a-x-y-in-the-gray-category-g-a. -/
def colData : ∀ {a b : (DefectData₃.ofGroup G).computad.double.Obj}
    {f g : (DefectData₃.ofGroup G).computad.double.Hom1 a b}, Term f g → ColData ι k
  | _, _, _, _, .gen c => cellData A c
  | _, _, _, _, .id f => ⟨WordColoring A (pathLabels (f.1 .nil)), fun c => c.1, fun c => c.1,
      fun _ => ModuleCat.of k k⟩
  | _, _, _, _, .comp s t => ⟨{p : (colData s).Col × (colData t).Col //
      (colData s).tgt p.1 = (colData t).src p.2}, fun p => (colData s).src p.1.1,
      fun p => (colData t).tgt p.1.2,
      fun p => ModuleCat.of k ((colData s).space p.1.1 ⊗[k] (colData t).space p.1.2)⟩
  | _, _, _, _, .whiskerLeft f t => ⟨WordColoring A (pathLabels (f.1 .nil)) × (colData t).Col,
      fun p => p.1.1 ++ (colData t).src p.2, fun p => p.1.1 ++ (colData t).tgt p.2,
      fun p => (colData t).space p.2⟩
  | _, _, _, _, .whiskerRight h t => ⟨(colData t).Col × WordColoring A (pathLabels (h.1 .nil)),
      fun p => (colData t).src p.1 ++ p.2.1, fun p => (colData t).tgt p.1 ++ p.2.1,
      fun p => (colData t).space p.1⟩

variable {a b : (DefectData₃.ofGroup G).computad.double.Obj}
  {f g : (DefectData₃.ofGroup G).computad.double.Hom1 a b}

/-- The colourings `c` of a pair of parallel diagrams `X`, `Y`: colourings of each agreeing on the
common bottom and top words.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.14).
Catalogue: qt-def-space-of-3-morphisms-homg-a-x-y-in-the-gray-category-g-a. -/
abbrev ThreeIndex (X Y : Term f g) : Type u₃ :=
  {p : (colData A X).Col × (colData A Y).Col //
    (colData A X).src p.1 = (colData A Y).src p.2 ∧ (colData A X).tgt p.1 = (colData A Y).tgt p.2}

/-- `Hom_{G^A}(X, Y) = ⊕_c Hom_k(⊗_j H_c(X_j), ⊗_k H_c(Y_k))`, eq. (4.14). Here `c` ranges over
pairs of colourings of `X` and `Y` agreeing on the common bottom and top words (`ThreeIndex`): the
colourings of the sphere glued from `X` and `Y`, as in (4.12) and the proof of Prop. 4.6. It is read
off presenting terms. Not claimed: invariance under the relations of `GrayPre`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.14).
Catalogue: qt-def-space-of-3-morphisms-homg-a-x-y-in-the-gray-category-g-a. -/
abbrev ThreeHom (X Y : Term f g) : Type (max u₃ v) :=
  ⨁ c : ThreeIndex A X Y, ((colData A X).space c.1.1 →ₗ[k] (colData A Y).space c.1.2)

open scoped Classical in
/-- Vertical composition `Hom(Y, Z) × Hom(X, Y) → Hom(X, Z)`: the blocks at colourings agreeing
on `Y` are composed as linear maps, the others give `0` (the block-matrix product).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered
  (prose following eq. 4.14).
Catalogue: qt-con-composition-2-functors-and-tensorator-of-g-a. -/
def vcomp {X Y Z : Term f g} : ThreeHom A Y Z →ₗ[k] ThreeHom A X Y →ₗ[k] ThreeHom A X Z :=
  DirectSum.toModule k _ _ fun q => (DirectSum.toModule k _ _ fun p =>
    if h : p.1.2 = q.1.1 then
      (((LinearMap.llcomp k _ _ _).compr₂ (DirectSum.lof k (ThreeIndex A X Z)
        (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A Z).space c.1.2)
        ⟨(p.1.1, q.1.2), p.2.1.trans ((congrArg _ h).trans q.2.1),
          p.2.2.trans ((congrArg _ h).trans q.2.2)⟩)).compl₂
        (LinearMap.llcomp k _ _ _ (eqToHom (congrArg (colData A Y).space h)).hom)).flip
    else 0).flip

open scoped Classical in
/-- Horizontal composition `Hom(X, Y) × Hom(X', Y') → Hom(X ⊙ X', Y ⊙ Y')` of 3-morphisms along
their common 2-morphism boundary (`X ⊙ X'` is the composite term `comp X X'`): blockwise the tensor
product of linear maps (`TensorProduct.map`) at colourings whose middle words agree on both sides;
the blocks of `Hom(X ⊙ X', Y ⊙ Y')` whose middle colourings disagree are `0`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered
  (prose following eq. 4.14).
Catalogue: qt-con-composition-2-functors-and-tensorator-of-g-a. -/
def hcomp {h : (DefectData₃.ofGroup G).computad.double.Hom1 a b} {X Y : Term f g}
    {X' Y' : Term g h} :
    ThreeHom A X Y →ₗ[k] ThreeHom A X' Y' →ₗ[k] ThreeHom A (.comp X X') (.comp Y Y') :=
  DirectSum.toModule k _ _ fun i => (DirectSum.toModule k _ _ fun j =>
    if hm : (colData A X).tgt i.1.1 = (colData A X').src j.1.1 ∧
        (colData A Y).tgt i.1.2 = (colData A Y').src j.1.2 then
      ((TensorProduct.mapBilinear (RingHom.id k) ((colData A X).space i.1.1)
        ((colData A X').space j.1.1) ((colData A Y).space i.1.2)
        ((colData A Y').space j.1.2)).compr₂ (DirectSum.lof k
        (ThreeIndex A (.comp X X') (.comp Y Y'))
        (fun c => (colData A (.comp X X')).space c.1.1 →ₗ[k] (colData A (.comp Y Y')).space c.1.2)
        ⟨(⟨(i.1.1, j.1.1), hm.1⟩, ⟨(i.1.2, j.1.2), hm.2⟩), i.2.1, j.2.2⟩)).flip
    else 0).flip

open scoped Classical in
/-- The block of the tensorator `σ_{X,Y} : (X ⊙ 1) ⊗ (1 ⊙ Y) ⇛ (1 ⊙ Y) ⊗ (X ⊙ 1)` at a pair of
colourings: the symmetric flip `x ⊗ y ↦ y ⊗ x` where the colourings of `X` and of `Y` agree, `0`
elsewhere.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered
  (prose following eq. 4.14).
Catalogue: qt-con-composition-2-functors-and-tensorator-of-g-a. -/
def tensorator {c : (DefectData₃.ofGroup G).computad.double.Obj}
    {f' : (DefectData₃.ofGroup G).computad.double.Hom1 a b}
    {g g' : (DefectData₃.ofGroup G).computad.double.Hom1 b c} (X : Term f f') (Y : Term g g')
    (i : ThreeIndex A (.comp (.whiskerRight g X) (.whiskerLeft f' Y))
      (.comp (.whiskerLeft f Y) (.whiskerRight g' X))) :
    (colData A (.comp (.whiskerRight g X) (.whiskerLeft f' Y))).space i.1.1 →ₗ[k]
      (colData A (.comp (.whiskerLeft f Y) (.whiskerRight g' X))).space i.1.2 :=
  if h : i.1.1.1.1.1 = i.1.2.1.2.1 ∧ i.1.1.1.2.2 = i.1.2.1.1.2 then
    TensorProduct.map (eqToHom (congrArg (colData A Y).space h.2)).hom
        (eqToHom (congrArg (colData A X).space h.1)).hom ∘ₗ
      (TensorProduct.comm k ((colData A X).space i.1.1.1.1.1)
        ((colData A Y).space i.1.1.1.2.2)).toLinearMap
  else 0

/-- See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.15).
Catalogue: qt-con-duals-evaluation-and-coevaluation-of-g-a. -/
def evalMap (X : Term f g) (c : (colData A X).Col) :
    (colData A X).space c ⊗[k] Module.Dual k ((colData A X).space c) →ₗ[k] k :=
  contractRight k _

/-- The block of `coev_X` at a colouring `c`: the coevaluation of the finite-dimensional
`⊗_j H_c(X_j)`. §4.3.1 prints no order of the target; p. 41
prints `coev_X : 1 → X ⊗ X†` for `T_Z`, which is this `V ⊗ V*` (Mathlib's), and its flip `V* ⊗ V`
is the partner of `evalMap` in both zigzag identities. P. 41 also prints, for `T_Z`,
`ev_X : X† ⊗ X → 1` (against (4.15)'s `X ⊗ X†`); not reconciled.
The caller supplies finite-dimensionality.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, unnumbered (eq. 4.15).
Catalogue: qt-con-duals-evaluation-and-coevaluation-of-g-a. -/
def coevalMap (X : Term f g) (c : (colData A X).Col)
    [FiniteDimensional k ((colData A X).space c)] :
    k →ₗ[k] (colData A X).space c ⊗[k] Module.Dual k ((colData A X).space c) :=
  coevaluation k _

end GradedTuraevViro

namespace CategoryTheory.GrayCategory

variable (𝒢 : GrayCategory.{w, v₀, u, u₀})

/-- A decorated cube boundary, an object of `Cube(G^pre)`: parallel 2-morphisms `sX`, `tX` on its
bottom and top faces.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14.
Catalogue: qt-con-category-cube-g-pre-of-stratified-g-decorated-cubes. -/
structure Cube where
  /-- The objects. -/
  a : 𝒢.Obj
  /-- The target object. -/
  b : 𝒢.Obj
  /-- The 1-morphisms `f, g : a ⟶ b`. -/
  f : 𝒢.Hom a b
  /-- The target 1-morphism. -/
  g : 𝒢.Hom a b
  /-- `sX`, on the bottom face. -/
  bottom : f ⟶ g
  /-- `tX`, on the top face. -/
  top : f ⟶ g

variable (k : Type*) [Field k] [∀ a b (f g : 𝒢.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : 𝒢.Hom a b), Linear k (f ⟶ g)]

/-- `evalG` on a disjoint union `L` of cubes: `⊗_{X ∈ L} G(sX, tX)`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14.
Catalogue: qt-con-evaluation-functor-evalg-cube-g-pre-vectk. -/
abbrev EvalObj (L : List 𝒢.Cube) : Type _ :=
  ⨂[k] i : Fin L.length, ((L.get i).bottom ⟶ (L.get i).top)

end CategoryTheory.GrayCategory
