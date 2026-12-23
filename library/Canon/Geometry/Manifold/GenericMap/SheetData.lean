import Canon.Geometry.Manifold.GenericMap.Graphic
import Canon.Geometry.Manifold.GenericMap.SingularityIndex
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Contractible

open Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace GenericMap

/-- The sheets of `f` over `U`: the connected components of `f⁻¹(U)` (over an open contractible
non-singular `U`, `f⁻¹(U) ≅ Sheets f U × U`), with the quotient topology of `ConnectedComponents`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered (p. 61).
Catalogue: qt-def-sheets-over-a-non-singular-contractible-open-set. -/
abbrev Sheets {M N : Type*} [TopologicalSpace M] (f : M → N) (U : Set N) : Type _ :=
  ConnectedComponents (f ⁻¹' U)

/-- Sheet data `(S, T 0, …, T (n-1))` of a normal coordinate neighbourhood that meets the graphic
only in `n` fold arcs: a finite set `S` of sheets and a two-element set `T k` for each arc. No
arc gives a set `S`, one arc the pair `(S, T)` of a fold, two arcs the triple `(S, T₀, T₁)` of a
fold crossing and three arcs the quadruple `(S, T₀, T₁, T₂)` of a triple crossing of folds. Each arc
has an upper side, on which its pair is present (`FoldsSheetData.Region`).

See more: schommer-pries-thesis-2d-extended-tqft p.92
See more: schommer-pries-thesis-2d-extended-tqft p.90
See more: schommer-pries-thesis-2d-extended-tqft p.88
Convention: the rows of Tables 1.10 and 1.11 without cusps or swallowtails, in one family indexed by the number n ≤ 3 of arcs; larger n, which no generic map has, is the same form extended. S is the sheet set of the region below every arc. -/
structure FoldsSheetData (n : ℕ) where
  S : Type
  [finite : Finite S]
  T : Fin n → Type
  card_T : ∀ k, Nat.card (T k) = 2

/-- The sheets over the region that lies above exactly the arcs `k` with `b k = true`: those of `S`
together with the pairs `T k` of these arcs.

See more: schommer-pries-thesis-2d-extended-tqft p.88, schommer-pries-thesis-2d-extended-tqft p.92
Convention: regions are indexed by the sides `b` of the arcs, `true` being the side of `S ⊔ T k`. -/
def FoldsSheetData.Region {n : ℕ} (F : FoldsSheetData n) (b : Fin n → Bool) : Type :=
  F.S ⊕ Σ k : {k // b k = true}, F.T k

/-- Fold sheet data `(S, T)` over a neighbourhood of a piece of one fold arc: the finite sheet set
`S` of the side with fewer sheets and the pair `T`; the sheet set of the other side is `S ⊔ T`.

See more: standard textbooks
Convention: the normal form of Figure 1.19, Table 1.10: the two sides' sheet sets are `FoldsSheetData.Region` on `false` and `true`, so the larger one is the smaller plus `T` by construction; which geometric side is larger is recorded where the data are placed on a graphic (`SheetData.ArcData`). -/
abbrev FoldSheetData : Type 1 := FoldsSheetData 1

/-- Fold crossing sheet data `(S, T, T')`: regions `S`, `S ⊔ T`, `S ⊔ T'`, `S ⊔ T ⊔ T'`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered
(pp. 61-62).
Catalogue: qt-def-fold-crossing-sheet-data. -/
abbrev FoldCrossingSheetData : Type 1 := FoldsSheetData 2

/-- Cusp sheet data on a set `S` of sheets outside the cusp and a set `S''` of sheets inside it:
two injective maps `i₀, i₁ : S → S''`, one for each fold arc, whose images each miss exactly two
elements of `S''`, the two missed pairs having exactly one element in common, such that `i₁ s` is
`i₀ s` whenever `i₀ s` is in the image of `i₁`, and `i₁ s` is outside the image of `i₀`
otherwise.

See more: standard textbooks
Convention: recorded by the sets `S`, `S'` and the pair of maps `i₀`, `i₁`; `T₀`, `T₁` are the complements of their images, with common element `p`, and the condition says that `i₁` is `i₀` followed by the exchange of the two elements of `(T₀ ∪ T₁) ∖ {p}`. -/
structure CuspSheetData (S S'' : Type) where
  i₀ : S → S''
  i₁ : S → S''
  injective₀ : Function.Injective i₀
  injective₁ : Function.Injective i₁
  ncard₀ : (range i₀)ᶜ.ncard = 2
  ncard₁ : (range i₁)ᶜ.ncard = 2
  ncard_inter : ((range i₀)ᶜ ∩ (range i₁)ᶜ).ncard = 1
  square : ∀ s, (i₀ s ∈ range i₁ → i₁ s = i₀ s) ∧ (i₀ s ∉ range i₁ → i₁ s ∉ range i₀)

/-- Fold gluing data between the fold sheet data of two neighbourhoods overlapping in a piece of
one arc: an isomorphism of pairs `(S₀, T₀) ≅ (S₁, T₁)`, given by its two component bijections.

See more: standard textbooks
Convention: a bijection `S₀ ⊔ T₀ → S₁ ⊔ T₁` respecting both summands is recorded as the pair of its restrictions. -/
def FoldGluingData (F G : FoldsSheetData 1) : Type := (F.S ≃ G.S) × (F.T 0 ≃ G.T 0)

/-- Swallowtail sheet data `(i₀, i₁, i₂) : S ⇒ S''`: `(i₀, i₁)` and `(i₁, i₂)` are cusp sheet data,
and `i₀(S) ∩ i₂(S) = i₀(S) ∩ i₁(S) ∩ i₂(S)`.
Dictionary: Lean `S` is the print's S, Lean `S''` is the print's S′ (the large set), and
`SwallowtailSheetData.Middle` is the print's S′′; (i₀, i₁, i₂) = (c₀₁.i₀, c₀₁.i₁, c₁₂.i₁).
`SwallowtailSheetData.bijective_triple` proves that triples of maps `S → S''` meeting the three
conditions are in bijection with `SwallowtailSheetData S S''`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered (p. 65).
Catalogue: qt-def-swallowtail-sheet-data. -/
structure SwallowtailSheetData (S S'' : Type) where
  c₀₁ : CuspSheetData S S''
  c₁₂ : CuspSheetData S S''
  shared : c₀₁.i₁ = c₁₂.i₀
  inter : range c₀₁.i₀ ∩ range c₁₂.i₁ = range c₀₁.i₀ ∩ range c₀₁.i₁ ∩ range c₁₂.i₁

/-- The sheets `i₀(S) ∩ i₂(S)` of the swallowtail region with the fewest sheets: the print's S′′
(the type parameter `S''` is the print's large set S′).
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered (p. 65).
Catalogue: qt-def-swallowtail-sheet-data. -/
def SwallowtailSheetData.Middle {S S'' : Type} (w : SwallowtailSheetData S S'') : Type :=
  ↥(range w.c₀₁.i₀ ∩ range w.c₁₂.i₁)

/-- Cusp gluing data: bijections `(f, f'') : (S, S'') → (R, R'')` commuting with `i₀` and `i₁`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered (p. 66).
Catalogue: qt-def-cusp-gluing-data-3-dimensional-case. -/
structure CuspGluingData {S S'' R R'' : Type} (c : CuspSheetData S S'') (c' : CuspSheetData R R'')
    where
  f : S ≃ R
  f'' : S'' ≃ R''
  comm₀ : ∀ s, f'' (c.i₀ s) = c'.i₀ (f s)
  comm₁ : ∀ s, f'' (c.i₁ s) = c'.i₁ (f s)

/-- The forms of sheet data that normal coordinate neighbourhoods carry in Tables 1.10 and 1.11:
`folds n` for `n` crossing folds (`n = 0` is a neighbourhood without critical points), `cusp n`
for a cusp crossed by `n` folds, and `swallowtail`.

See more: schommer-pries-thesis-2d-extended-tqft p.92, schommer-pries-thesis-2d-extended-tqft p.90
Convention: types with the same sheet data are one kind: 2D Morse and its relation are `folds 1`, crossing inversion and 2D Morse ∩ fold are `folds 2`, cusp inversion and flip are `cusp 0`; any `n` is allowed, the tables use at most 3 folds and 1 beside a cusp. -/
inductive LocalKind
  | folds (n : ℕ)
  | cusp (n : ℕ)
  | swallowtail

/-- The sheet data assigned to one normal coordinate neighbourhood, that is one entry in the right
column of Table 1.11, the table for `ℝ² × I`, whose rows include those of Table 1.10 for the
plane: a set with `n` two-element sets for `n` crossing folds, cusp sheet data with a two-element
set for each fold crossing the cusp, or, in the last row, swallowtail sheet data `(S ⇶ S')`. The
cover and the gluing data are no part of this table and are added by `GenericMap.SheetData`.

See more: schommer-pries-thesis-2d-extended-tqft p.92, schommer-pries-thesis-2d-extended-tqft p.90
See more: schommer-pries-thesis-2d-extended-tqft p.91
Convention: one constructor per form: no critical point, fold, 2D Morse, its relation, crossings and inversion are `folds n`, n = 0, 1, 1, 1, 2 or 3; cusp, inversion, flip, cusp ∩ fold are `cusp` with 0 or 1 sets `T`; any n is allowed. -/
inductive LocalSheetData : Type 1
  | folds {n : ℕ} (F : FoldsSheetData n)
  | cusp {S S'' : Type} (c : CuspSheetData S S'') {n : ℕ} (T : Fin n → Type)
      (card_T : ∀ k, Nat.card (T k) = 2)
  | swallowtail {S S'' : Type} (w : SwallowtailSheetData S S'')

namespace LocalSheetData

/-- The neighbourhood type of a local datum.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def kind : LocalSheetData → LocalKind
  | @folds n _ => .folds n
  | @cusp _ _ _ n _ _ => .cusp n
  | swallowtail _ => .swallowtail

/-- The regions (components of the complement of the graphic) of the local model.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def Region : LocalSheetData → Type
  | @folds n _ => Fin n → Bool
  | @cusp _ _ _ n _ _ => Bool × (Fin n → Bool)
  | swallowtail _ => Fin 3

/-- The sheet set over each region (inside the cusp `S''`, outside it `S`; swallowtail `S`, `S'`,
`S''`).
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def Sheets : (L : LocalSheetData) → L.Region → Type
  | folds F => F.Region
  | @cusp S S'' _ _ T _ => fun r => cond r.1 S'' S ⊕ Σ k : {k // r.2 k = true}, T k
  | @swallowtail S S'' w => ![S, w.Middle, S'']

/-- The walls of the local model: the pieces of its fold arcs, between crossings. Arc `k` of `n`
crossing folds has one piece for each side `b` of the other arcs. Each of the two fold arcs `j` of
a cusp has one per side of the crossing folds, and each crossing fold `k` one per side of the rest.
A swallowtail has the three arcs `i₀, i₁, i₂` between `S` and `S''`, and two arcs between `S'`
and `S`. A wall separates the two regions `lower` and `upper` of the neighbourhood.

See more: schommer-pries-thesis-2d-extended-tqft p.88, schommer-pries-thesis-2d-extended-tqft p.91
Convention: a fold arc cut by crossings counts once for each piece, a piece being named by the sides of the other arcs on which it lies.

See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def Wall : LocalSheetData → Type
  | @folds n _ => Σ k : Fin n, {b : Fin n → Bool // b k = false}
  | @cusp _ _ _ n _ _ =>
      (Fin 2 × (Fin n → Bool)) ⊕ Σ k : Fin n, {r : Bool × (Fin n → Bool) // r.2 k = false}
  | swallowtail _ => Fin 3 ⊕ Fin 2

/-- The region below a wall, with sheets `S`: bit `k` unset for fold `k`, outside for a cusp arc.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def lower : (L : LocalSheetData) → L.Wall → L.Region
  | folds _, w => w.2.1
  | cusp .., .inl w => (false, w.2)
  | cusp .., .inr w => w.2.1
  | swallowtail _, .inl _ => (0 : Fin 3)
  | swallowtail _, .inr _ => (1 : Fin 3)

/-- The region above a wall, with sheets `S ⊔ T`: it differs from the region below exactly in bit
`k` for fold `k`, and in the inside/outside bit for a cusp arc.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def upper : (L : LocalSheetData) → L.Wall → L.Region
  | folds _, w => fun k => w.2.1 k || decide (k = w.1)
  | cusp .., .inl w => (true, w.2)
  | cusp .., .inr w => (w.2.1.1, fun k => w.2.1.2 k || decide (k = w.1))
  | swallowtail _, .inl _ => (2 : Fin 3)
  | swallowtail _, .inr _ => (0 : Fin 3)

/-- The inclusion `S ↪ S ⊔ T` of the sheets below a wall into those above it: the identity on
`S` and on the other pairs for a fold, `i_j` on the outside sheets for cusp arc `j`, `i₀, i₁, i₂`
for a swallowtail, and `S' ⊆ i₀(S)`, `S' ⊆ i₂(S)` pulled back to `S` on its two lower arcs.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def incl : (L : LocalSheetData) → (w : L.Wall) → L.Sheets (L.lower w) → L.Sheets (L.upper w)
  | folds _, ⟨_, _, _⟩, .inl s => .inl s
  | folds _, ⟨k, _, _⟩, .inr ⟨⟨k', h⟩, t⟩ => .inr ⟨⟨k', congrArg (· || decide (k' = k)) h⟩, t⟩
  | cusp c _ _, .inl ⟨j, _⟩, .inl s => .inl (![c.i₀, c.i₁] j s)
  | cusp _ _ _, .inl ⟨_, _⟩, .inr t => .inr t
  | cusp _ _ _, .inr ⟨_, _, _⟩, .inl s => .inl s
  | cusp _ _ _, .inr ⟨k, _, _⟩, .inr ⟨⟨k', h⟩, t⟩ =>
      .inr ⟨⟨k', congrArg (· || decide (k' = k)) h⟩, t⟩
  | swallowtail w, .inl j, s => ![w.c₀₁.i₀, w.c₀₁.i₁, w.c₁₂.i₁] j s
  | swallowtail w, .inr j, m => if j = 0 then
      (Equiv.ofInjective _ w.c₀₁.injective₀).symm ⟨m.1, m.2.1⟩
    else (Equiv.ofInjective _ w.c₁₂.injective₁).symm ⟨m.1, m.2.2⟩

/-- The branch walls of a local model: the pieces of the two cusp arcs (`i₀`, `i₁`) and the five
arcs of a swallowtail. Distinct fold branches meeting a cusp or swallowtail go to distinct branch
walls, so that the two branches of a cusp carry `i₀` and `i₁`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def IsBranchWall : (L : LocalSheetData) → L.Wall → Prop
  | cusp .., .inl _ => True
  | swallowtail _, _ => True
  | _, _ => False

/-- The middle wall of a swallowtail: the arc `i₁` between `S` and `S''`, adjacent to both cusp
arcs.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
def IsMiddleWall : (L : LocalSheetData) → L.Wall → Prop
  | swallowtail _, w => w = .inl 1
  | _, _ => False

/-- `e` is the wall inclusion of `w`, read between regions `r = lower w` and `r' = upper w`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def IsInclAt (L : LocalSheetData) (w : L.Wall) {r r' : L.Region}
    (e : L.Sheets r → L.Sheets r') : Prop :=
  ∃ (h : L.lower w = r) (h' : L.upper w = r'),
    ∀ s, e (cast (congrArg L.Sheets h) s) = cast (congrArg L.Sheets h') (L.incl w s)

end LocalSheetData

/-- The map of components induced by an inclusion `s ⊆ t`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
abbrev componentsIncl {X : Type} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t) :
    ConnectedComponents s → ConnectedComponents t :=
  (continuous_inclusion h).connectedComponentsMap

/-- Sheet data for a singular locus `Ψ` with neighbourhood types `κ` and a cover `U`. The data are:
a local datum of type `κ (U i)` on each `U i`, and its regions identified with the components of
`U i \ Ψ`. A bijection of sheet sets on each component of `(U i ∩ U j) \ Ψ`, with the cocycle law.
These are the data common to graphics of the line, the plane and `ℝ² × I`; the sheet data of a
planar graphic are `SheetData2D`.

See more: schommer-pries-thesis-2d-extended-tqft p.89
Convention: `κ` stands for the classification of charts by normal coordinate neighbourhood, which is `Graphic2D.kindIn` for a planar graphic; the gluing is recorded region by region, the law that across a fold arc it is fold gluing data being `SheetData.ArcData`, a part of `SheetData2D`.

See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
structure SheetData {X : Type} [TopologicalSpace X] (Ψ : Set X) (κ : Set X → LocalKind) {ι : Type}
    (U : ι → Set X) where
  loc : ι → LocalSheetData
  kind_loc : ∀ i, (loc i).kind = κ (U i)
  region : ∀ i, ConnectedComponents ↥(U i \ Ψ) ≃ (loc i).Region
  glue : ∀ i j (c : ConnectedComponents ↥((U i ∩ U j) \ Ψ)),
    (loc i).Sheets (region i (componentsIncl (sdiff_subset_sdiff_left inter_subset_left) c)) ≃
      (loc j).Sheets (region j (componentsIncl (sdiff_subset_sdiff_left inter_subset_right) c))
  cocycle : ∀ i j k (y : X) (h : y ∈ (U i ∩ U j ∩ U k) \ Ψ),
    (glue i j (.mk ⟨y, h.1.1, h.2⟩)).trans (glue j k (.mk ⟨y, ⟨h.1.1.2, h.1.2⟩, h.2⟩)) =
      glue i k (.mk ⟨y, ⟨h.1.1.1, h.1.2⟩, h.2⟩)

/-- `C` is the component of `V \ Ψ` on side `σ` of `p` along the first coordinate `y₀` (transverse
to every fold, which is a graph `y₀ = g`): it contains `p + σ s e₀` for all small `s > 0`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def IsSideAt {m : ℕ} {V Ψ : Set (Fin (m + 1) → ℝ)} (C : ConnectedComponents ↥(V \ Ψ))
    (p : Fin (m + 1) → ℝ) (σ : ℤˣ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ h : p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1 ∈ V \ Ψ,
    ConnectedComponents.mk ⟨_, h⟩ = C

end GenericMap

namespace ComplementaryLemmas
open GenericMap

/-- Two walls of a local model carry the same map of cusp sheet data, or one of them is no piece of
a fold arc of a cusp. A fold that crosses the cusp cuts each of its two arcs into pieces, and all
pieces of arc `j` carry `i_j`. -/
def IsSameCuspArc : (L : LocalSheetData) → L.Wall → L.Wall → Prop
  | .cusp .., .inl w, .inl w' => w.1 = w'.1
  | _, _, _ => True

/-- The pieces `P` and `P'` of fold arcs, or of fold surfaces, continue each other at `p`: both come
up to `p`, and near `p` they lie on one smooth arc or surface `h = 0`, where the derivative of `h`
at `p` is not zero. This is so where another fold crosses them, and for the two arms of a fold at a
2D Morse point. The two branches of a cusp do not continue each other. -/
def IsContinuationAt {m : ℕ} (P P' : Set (Fin (m + 1) → ℝ)) (p : Fin (m + 1) → ℝ) : Prop :=
  p ∈ closure P ∧ p ∈ closure P' ∧ ∃ h : (Fin (m + 1) → ℝ) → ℝ, ContDiffAt ℝ ∞ h p ∧
    fderiv ℝ h p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ P ∪ P' → h q = 0

/-- The points of a component of `V`. -/
def componentSet {X : Type} [TopologicalSpace X] {V : Set X} (C : ConnectedComponents ↥V) : Set X :=
  {q | ∃ h : q ∈ V, ConnectedComponents.mk ⟨q, h⟩ = C}

end ComplementaryLemmas

namespace GenericMap

/-- Arc data of sheet data for smooth fold strata `Φ a` of index `idx a`. The arcs of `Φ a` in
`U i` (components of `U i ∩ Φ a`) are identified with walls of the local model. The component on
side `-idx a` of an arc is its lower region (sheets `S`), and the side `idx a` the fold opens into
is its upper region (sheets `S ⊔ T`). Across an arc in `U i ∩ U j` the gluing is fold gluing data:
the bijection above the arc extends the one below it along the wall inclusions `S ↪ S ⊔ T`, i.e.
it is `φ ⊔ ψ` for a `FoldGluingData` `(φ, ψ)`. At crossings this gives the pair or triple
isomorphisms of Table 1.12.

The two branches of a cusp carry `i₀` and `i₁`, which makes the gluing `CuspGluingData`: different
arcs go to different branch walls, unless they continue each other. Pieces of one branch carry the
same map, on the two sides of a fold that crosses it and, near a cusp flip, at a 2D Morse point; so
the sheets fit together there. A 2D Morse chart sends both arcs of its parabola to its one fold
wall.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
structure SheetData.ArcData {m : ℕ} {Ψ : Set (Fin (m + 1) → ℝ)}
    {κ : Set (Fin (m + 1) → ℝ) → LocalKind} {ι : Type} {U : ι → Set (Fin (m + 1) → ℝ)}
    (S : SheetData Ψ κ U) {α : Type} (Φ : α → Set (Fin (m + 1) → ℝ)) (idx : α → ℤˣ) where
  wall : ∀ i a, ConnectedComponents ↥(U i ∩ Φ a) → (S.loc i).Wall
  lower_side : ∀ i a p (hp : p ∈ U i ∩ Φ a) (C : ConnectedComponents ↥(U i \ Ψ)),
    IsSideAt C p (-idx a) → S.region i C = (S.loc i).lower (wall i a (.mk ⟨p, hp⟩))
  upper_side : ∀ i a p (hp : p ∈ U i ∩ Φ a) (C : ConnectedComponents ↥(U i \ Ψ)),
    IsSideAt C p (idx a) → S.region i C = (S.loc i).upper (wall i a (.mk ⟨p, hp⟩))
  glue_incl : ∀ i j a p (hi : p ∈ U i ∩ Φ a) (hj : p ∈ U j ∩ Φ a)
    (D D' : ConnectedComponents ↥((U i ∩ U j) \ Ψ)), IsSideAt D p (-idx a) →
    IsSideAt D' p (idx a) →
    ∀ (e : (S.loc i).Sheets (S.region i (componentsIncl (sdiff_subset_sdiff_left inter_subset_left)
        D)) → (S.loc i).Sheets (S.region i (componentsIncl
          (sdiff_subset_sdiff_left inter_subset_left) D')))
      (e' : (S.loc j).Sheets (S.region j (componentsIncl
          (sdiff_subset_sdiff_left inter_subset_right) D)) → (S.loc j).Sheets (S.region j
          (componentsIncl (sdiff_subset_sdiff_left inter_subset_right) D'))),
      (S.loc i).IsInclAt (wall i a (.mk ⟨p, hi⟩)) e →
      (S.loc j).IsInclAt (wall j a (.mk ⟨p, hj⟩)) e' →
      ∀ s, S.glue i j D' (e s) = e' (S.glue i j D s)
  wall_injOn : ∀ i (x : Σ a, ConnectedComponents ↥(U i ∩ Φ a)),
    (S.loc i).IsBranchWall (wall i x.1 x.2) → ∀ y : Σ a, ConnectedComponents ↥(U i ∩ Φ a),
      wall i x.1 x.2 = wall i y.1 y.2 → x = y ∨ ∃ p ∈ U i, ComplementaryLemmas.IsContinuationAt
        (ComplementaryLemmas.componentSet x.2) (ComplementaryLemmas.componentSet y.2) p
  wall_branch : ∀ i (x y : Σ a, ConnectedComponents ↥(U i ∩ Φ a)), ∀ p ∈ U i,
    ComplementaryLemmas.IsContinuationAt (ComplementaryLemmas.componentSet x.2)
      (ComplementaryLemmas.componentSet y.2) p →
    ComplementaryLemmas.IsSameCuspArc (S.loc i) (wall i x.1 x.2) (wall i y.1 y.2) := by intros; trivial

/-- The fold over `g`, `(εx₀² + g(x₁, x₂), x₁, x₂)`: a fold of index `ε` along the surface
`y₀ = g(y₁, y₂)`. With `g = 0` it is the fold normal form; the models of fold crossings, crossing
inversions and folds meeting arcs are families of such folds.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def foldOver (ε : ℤˣ) (g : ℝ → ℝ → ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun x => ![((ε : ℤ) : ℝ) * x 0 ^ 2 + g (x 1) (x 2), x 1, x 2]

/-- `V` is a normal-coordinate neighbourhood for the family `Fs` of normal forms. A flag chart `ψ`,
smooth and injective on `V`, takes the graphic `Ψ` in `V`, with its fold labels `L`, onto the
labelled graphic of `Fs`. Another class `K` of charts may be given instead.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def IsModelNbhd (Ψ : Set (Fin 3 → ℝ)) (L : ℤˣ → Set (Fin 3 → ℝ)) (V : Set (Fin 3 → ℝ))
    (Fs : List ((Fin 3 → ℝ) → Fin 3 → ℝ))
    (K : ((Fin 3 → ℝ) → Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := IsFlagChartAt) : Prop :=
  ∃ p ∈ V, ∃ ψ, K ψ p ∧ ψ p = 0 ∧ ContDiffOn ℝ ∞ ψ V ∧ InjOn ψ V ∧
    ψ '' (Ψ ∩ V) = (⋃ F ∈ Fs, Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F) ∩ ψ '' V ∧
    ∀ ε, ψ '' (L ε ∩ V) = (⋃ F ∈ Fs, foldGraphic F ε) ∩ ψ '' V

/-- The model families of Table 1.10: none (non-singular); a fold or a 2D Morse point; two
crossing folds; a cusp.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def LocalKind.Model2D : LocalKind → List ((Fin 3 → ℝ) → Fin 3 → ℝ) → Prop
  | .folds 0, Fs => Fs = []
  | .folds 1, Fs => (∃ ε, Fs = [SingularityType.fold.normalForm ε]) ∨
      ∃ i, Fs = [SingularityType.morse2D.normalForm i]
  | .folds 2, Fs => ∃ ε ε', Fs = [foldOver ε fun _ _ => 0, foldOver ε' fun u _ => u]
  | .cusp 0, Fs => ∃ ε, Fs = [SingularityType.cusp.normalForm ε]
  | _, _ => False

/-- The model families of Table 1.11: none; a fold, 2D Morse arc or 2D Morse relation; two
crossing folds, a crossing inversion or a 2D Morse arc meeting a fold; three crossing folds; a
cusp, cusp inversion or cusp flip; a cusp meeting a fold; a swallowtail.

The charts keep the time slices `v = const` and the directions of time and of `y₀`. So the events
that can happen in both directions of time come with a sign of `v`, and three crossing folds come
with a number `c > 1`: in the slice through their common point the three fold lines have the slopes
`0`, `1` and `c`, and the charts keep the ratio of the differences of these slopes.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
def LocalKind.Model3D : LocalKind → List ((Fin 3 → ℝ) → Fin 3 → ℝ) → Prop
  | .folds 0, Fs => Fs = []
  | .folds 1, Fs => (∃ ε, Fs = [SingularityType.fold.normalForm ε]) ∨
      (∃ i, Fs = [SingularityType.morse2D.normalForm i]) ∨
      ∃ i, Fs = [SingularityType.morse2DRelation.normalForm i]
  | .folds 2, Fs => (∃ ε ε', Fs = [foldOver ε fun _ _ => 0, foldOver ε' fun u _ => u]) ∨
      (∃ ε ε', ∃ σ : ℤˣ,
        Fs = [foldOver ε fun _ _ => 0, foldOver ε' fun u v => u ^ 2 + (σ : ℤ) * v]) ∨
      ∃ i ε, ∃ σ : ℤˣ,
        Fs = [SingularityType.morse2D.normalForm i, foldOver ε fun _ v => (σ : ℤ) * v]
  | .folds 3, Fs => ∃ ε₀ ε₁ ε₂, ∃ c > (1 : ℝ), ∃ σ : ℤˣ, Fs = [foldOver ε₀ fun _ _ => 0,
      foldOver ε₁ fun u _ => u, foldOver ε₂ fun u v => c * u + (σ : ℤ) * v]
  | .cusp 0, Fs => (∃ ε, Fs = [SingularityType.cusp.normalForm ε]) ∨
      (∃ i, Fs = [SingularityType.cuspInversion.normalForm i]) ∨
      ∃ i, Fs = [SingularityType.cuspFlip.normalForm i]
  | .cusp 1, Fs => ∃ ε ε', ∃ σ τ : ℤˣ,
      Fs = [SingularityType.cusp.normalForm ε, foldOver ε' fun u v => (σ : ℤ) * u + (τ : ℤ) * v]
  | .swallowtail, Fs => ∃ i, Fs = [(Graphic3D.pointType 3).normalForm i]
  | _, _ => False

end GenericMap

namespace ComplementaryLemmas
open GenericMap

/-- The charts in which a neighbourhood of a given type is read: flag charts, except that for a
swallowtail all charts count that keep the orientations of `ℝ² × I`, `ℝ × I` and `I`, as for the
singularity itself (`IsTargetChartAt`). -/
def IsKindChartAt : LocalKind → ((Fin 3 → ℝ) → Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop
  | .swallowtail => IsOrientedChartAt
  | _ => IsFlagChartAt

end ComplementaryLemmas

namespace GenericMap

open Classical in
/-- A cover member of a 1-dimensional graphic is of fold type iff it contains a critical value.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered
(pp. 56-58).
Catalogue: qt-def-sheet-data-for-a-1-manifold-morse-function. -/
def Graphic1D.kindIn (Ψ : Graphic1D) (V : Set ℝ) : LocalKind :=
  if (V ∩ Ψ.1).Nonempty then .folds 1 else .folds 0

/-- Sheet data for a Morse function on a 1-manifold. The cover of `ℝ` is connected and open, with
no triple intersections. Each member holds at most one critical value; overlaps hold none. A member
with a critical value carries fold data `(S, T)`, `T` the pair born or dying there. The component
on the `S ⊔ T` side fixes peak or valley.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered
(pp. 56-58).
Catalogue: qt-def-sheet-data-for-a-1-manifold-morse-function. -/
structure SheetData1D (Ψ : Graphic1D) {ι : Type} (U : ι → Set ℝ) extends SheetData Ψ.1 Ψ.kindIn U
    where
  isOpen : ∀ i, IsOpen (U i)
  isConnected : ∀ i, IsConnected (U i)
  iUnion_eq : ⋃ i, U i = univ
  no_triple : ∀ e : Fin 3 ↪ ι, ⋂ k, U (e k) = ∅
  subsingleton : ∀ i, (U i ∩ Ψ.1).Subsingleton
  double : ∀ i j, i ≠ j → Disjoint (U i ∩ U j) Ψ.1

/-- `D` is the sheet data of a Morse function `f : Y → ℝ` on a Hausdorff smooth 1-manifold `Y`
(second countable, as `f` is proper to `ℝ`): `f` is smooth and proper, its critical values are
`Ψ`, and its critical points are nondegenerate (fold points, `f'' ≠ 0`). Over `U i`, the
components of `f⁻¹(U i \ Ψ)` are the sheets of `D`, lying over their regions, and `f` maps each
of them homeomorphically onto its region (`f⁻¹(U i \ Ψ) ≅ Σ r, S_r × r` over `U i \ Ψ`). They
are glued by `D.glue` on the component of `(U i ∩ U j) \ Ψ` under them. At the critical value `p`
of `U i`, near a regular point over `p` the sheet labelled `s` on the `S` side continues as the
sheet labelled `incl w s` on the `S ⊔ T` side, and the two sheets of `T` meet at each critical
point over `p`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered
(pp. 56-58).
Catalogue: qt-def-sheet-data-for-a-1-manifold-morse-function. -/
structure SheetData1D.Realisation {Ψ : Graphic1D} {ι : Type} {U : ι → Set ℝ} (D : SheetData1D Ψ U)
    where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [charted : ChartedSpace ℝ carrier]
  [manifold : IsManifold 𝓘(ℝ) ∞ carrier]
  f : carrier → ℝ
  contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f
  isProperMap : IsProperMap f
  graphic_eq : Manifold.graphic 𝓘(ℝ) 𝓘(ℝ) f = Ψ.1
  nondegenerate : ∀ x ∈ Manifold.criticalSet 𝓘(ℝ) 𝓘(ℝ) f, Manifold.IsFoldPoint 𝓘(ℝ) 𝓘(ℝ) rfl f x
  sheetEquiv : ∀ i, ConnectedComponents ↥(f ⁻¹' (U i \ Ψ.1)) ≃
    Σ r, (D.loc i).Sheets (D.region i r)
  fst_sheetEquiv : ∀ i (x : f ⁻¹' (U i \ Ψ.1)),
    (sheetEquiv i (ConnectedComponents.mk x)).1 = .mk ⟨f x, x.2⟩
  homeomorph : ∀ i (x : f ⁻¹' (U i \ Ψ.1)),
    ∃ e : connectedComponent x ≃ₜ connectedComponent (⟨f x, x.2⟩ : ↥(U i \ Ψ.1)),
      ∀ y, (e y).1.1 = f y.1.1
  glue : ∀ i j (x : f ⁻¹' ((U i ∩ U j) \ Ψ.1)) a,
    sheetEquiv i (ConnectedComponents.mk ⟨x, x.2.1.1, x.2.2⟩) =
      ⟨componentsIncl _ (ConnectedComponents.mk ⟨f x, x.2⟩), a⟩ →
      sheetEquiv j (ConnectedComponents.mk ⟨x, x.2.1.2, x.2.2⟩) =
        ⟨componentsIncl _ (ConnectedComponents.mk ⟨f x, x.2⟩),
          D.glue i j (ConnectedComponents.mk ⟨f x, x.2⟩) a⟩
  continuation : ∀ i p, p ∈ U i ∩ Ψ.1 → ∀ (C C' : ConnectedComponents ↥(U i \ Ψ.1))
    (w : (D.loc i).Wall) (e : (D.loc i).Sheets (D.region i C) → (D.loc i).Sheets (D.region i C')),
    (D.loc i).IsInclAt w e → ∀ x, f x = p → x ∉ Manifold.criticalSet 𝓘(ℝ) 𝓘(ℝ) f →
    ∀ᶠ y in 𝓝 x, ∀ᶠ y' in 𝓝 x, ∀ (hy : f y ∈ U i \ Ψ.1) (hy' : f y' ∈ U i \ Ψ.1) a,
      sheetEquiv i (.mk ⟨y, hy⟩) = ⟨C, a⟩ → ConnectedComponents.mk ⟨f y', hy'⟩ = C' →
        sheetEquiv i (.mk ⟨y', hy'⟩) = ⟨C', e a⟩
  fold_pair : ∀ i p, p ∈ U i ∩ Ψ.1 → ∀ (C C' : ConnectedComponents ↥(U i \ Ψ.1))
    (w : (D.loc i).Wall) (e : (D.loc i).Sheets (D.region i C) → (D.loc i).Sheets (D.region i C')),
    (D.loc i).IsInclAt w e → ∀ x, f x = p → x ∈ Manifold.criticalSet 𝓘(ℝ) 𝓘(ℝ) f →
    ∀ t ∉ range e, ∀ V ∈ 𝓝 x, ∃ y ∈ V, ∃ hy : f y ∈ U i \ Ψ.1, sheetEquiv i (.mk ⟨y, hy⟩) = ⟨C', t⟩

attribute [instance] SheetData1D.Realisation.top SheetData1D.Realisation.t2
  SheetData1D.Realisation.charted SheetData1D.Realisation.manifold

namespace Graphic2D
variable {X : Set (Fin 2 → ℝ)} (G : Graphic2D X)

/-- The graphic as a subset of the plane: fold curves, 2D Morse points and cusps.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def locus : Set (Fin 2 → ℝ) := (⋃ c, G.curve c) ∪ ↑G.morse ∪ ↑G.cusp

/-- The smooth part of the fold curve `c`: its points on no other fold curve.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def smoothFold (c : G.Curve) : Set (Fin 2 → ℝ) := G.curve c \ ⋃ (c') (_ : c' ≠ c), G.curve c'

open Classical in
/-- The neighbourhood type of `V` (Table 1.10): a cusp; a fold crossing; a fold or 2D Morse point;
non-singular.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
def kindIn (V : Set (Fin 2 → ℝ)) : LocalKind :=
  if (V ∩ G.cusp).Nonempty then .cusp 0
  else if ∃ c c', c ≠ c' ∧ (V ∩ (G.curve c ∩ G.curve c')).Nonempty then .folds 2
  else if (V ∩ G.locus).Nonempty then .folds 1 else .folds 0

end Graphic2D

/-- Sheet data for a 2-dimensional graphic in `X` and a cover of `X` by relatively open sets.
The cover has at most triple intersections, none of them containing an isolated point. Every double
intersection holds no isolated point and no crossing, and meets the graphic in a connected set.
Each member is a contractible normal-coordinate neighbourhood of its type (Table 1.10). Its fold
arcs are identified with the walls of its model, with the `S ⊔ T` side where the fold opens, and
gluing across a fold arc is fold gluing data (`SheetData.ArcData`). Definition 1.34 is
the case `X = univ`.

See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.89
See more: schommer-pries-thesis-2d-extended-tqft p.87
Convention: the passage is the case X = univ; for a region X the cover is open in X. A member is a normal coordinate neighbourhood of its kind `Graphic2D.kindIn`, hence contractible, as p. 87 supposes so that sheets have no monodromy. The fold gluing law is the field `arcs`.

See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.34.
Catalogue: qt-def-sheet-data-for-a-2-dimensional-graphic-and-cover. -/
structure SheetData2D {X : Set (Fin 2 → ℝ)} (G : Graphic2D X) {ι : Type}
    (U : ι → Set (Fin 2 → ℝ)) extends SheetData G.locus G.kindIn U where
  isOpen : ∀ i, ∃ V, IsOpen V ∧ U i = V ∩ X
  iUnion_eq : ⋃ i, U i = X
  no_quadruple : ∀ e : Fin 4 ↪ ι, ⋂ k, U (e k) = ∅
  triple : ∀ e : Fin 3 ↪ ι, Disjoint (⋂ k, U (e k)) (↑G.morse ∪ ↑G.cusp)
  double : ∀ i j, i ≠ j → Disjoint (U i ∩ U j) (↑G.morse ∪ ↑G.cusp) ∧
    IsPreconnected (U i ∩ U j ∩ G.locus) ∧
    ∀ c c', c ≠ c' → Disjoint (U i ∩ U j) (G.curve c ∩ G.curve c')
  contractible : ∀ i, ContractibleSpace ↥(U i)
  model : ∀ i, ∃ Fs, (G.kindIn (U i)).Model2D Fs ∧ IsModelNbhd (prism G.locus univ)
    (fun ε => prism (G.foldLocus ε) univ) (prism (U i) univ) Fs
  arcs : toSheetData.ArcData G.smoothFold G.foldIndex

/-- The suspension `(x₀, x₁, x₂) ↦ (g(x₀, x₁), x₂)` of a map of the plane, through which the
normal forms and fold indices of `ℝ³ → ℝ³` read a map of surfaces.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered (p. 64).
Catalogue: qt-con-surface-constructed-from-a-graphic-cover-and-sheet-data. -/
def suspend (g : (Fin 2 → ℝ) → Fin 2 → ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun x => ![g ![x 0, x 1] 0, g ![x 0, x 1] 1, x 2]

/-- The surface built from `(Ψ, {U i}, S)`: a Hausdorff smooth surface (second countable, as `f`
is proper to `ℝ²`) with a generic proper smooth map `f` to `ℝ²` whose graphic is `Ψ`. Critical
points off the cusps are fold points, of the index of the fold curve that carries the critical
points near them (at a crossing, the curve of their own fold alone), and those over cusps are
cusps. Over `U i`, the components of `f⁻¹(U i \ Ψ)` are the
sheets of `S`, lying over their regions, and `f` maps each of them homeomorphically onto its region
(the local model: `f⁻¹(U i \ Ψ) ≅ Σ r, S_r × r` over `U i \ Ψ`). They are glued by `S.glue` on
the component of `(U i ∩ U j) \ Ψ` under them. Sheets continue across a fold arc as in the local
model: near a regular point over the arc, the sheet labelled `s` below it is labelled `incl w s`
above it, and the two sheets of the fold pair `T` meet at each critical point over the arc.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.2, unnumbered (p. 64).
Catalogue: qt-con-surface-constructed-from-a-graphic-cover-and-sheet-data. -/
structure SheetData2D.Surface {G : Graphic2D univ} {ι : Type} {U : ι → Set (Fin 2 → ℝ)}
    (S : SheetData2D G U) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [charted : ChartedSpace (Fin 2 → ℝ) carrier]
  [manifold : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ carrier]
  f : carrier → Fin 2 → ℝ
  contMDiff : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ f
  isProperMap : IsProperMap f
  graphic_eq : Manifold.graphic 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) f = G.locus
  generic : ∀ x ∈ Manifold.criticalSet 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) f,
    (f x ∉ G.cusp → Manifold.IsFoldPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) rfl f x) ∧
    (f x ∈ G.cusp → SingularityType.cusp.IsSingularityAt
      (suspend (writtenInExtChartAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) x f))
      ![extChartAt 𝓘(ℝ, Fin 2 → ℝ) x x 0, extChartAt 𝓘(ℝ, Fin 2 → ℝ) x x 1, 0]) ∧
    ∀ c, (∃ V ∈ 𝓝 x,
        f '' (V ∩ Manifold.criticalSet 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) f) ⊆ G.curve c) →
      IsFoldOfIndexAt
      (suspend (writtenInExtChartAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) x f))
      ![extChartAt 𝓘(ℝ, Fin 2 → ℝ) x x 0, extChartAt 𝓘(ℝ, Fin 2 → ℝ) x x 1, 0] (G.foldIndex c)
  sheetEquiv : ∀ i, ConnectedComponents ↥(f ⁻¹' (U i \ G.locus)) ≃
    Σ r, (S.loc i).Sheets (S.region i r)
  fst_sheetEquiv : ∀ i (x : f ⁻¹' (U i \ G.locus)),
    (sheetEquiv i (ConnectedComponents.mk x)).1 = .mk ⟨f x, x.2⟩
  homeomorph : ∀ i (x : f ⁻¹' (U i \ G.locus)),
    ∃ e : connectedComponent x ≃ₜ connectedComponent (⟨f x, x.2⟩ : ↥(U i \ G.locus)),
      ∀ y, (e y).1.1 = f y.1.1
  glue : ∀ i j (x : f ⁻¹' ((U i ∩ U j) \ G.locus)) a,
    sheetEquiv i (ConnectedComponents.mk ⟨x, x.2.1.1, x.2.2⟩) =
      ⟨componentsIncl _ (ConnectedComponents.mk ⟨f x, x.2⟩), a⟩ →
      sheetEquiv j (ConnectedComponents.mk ⟨x, x.2.1.2, x.2.2⟩) =
        ⟨componentsIncl _ (ConnectedComponents.mk ⟨f x, x.2⟩),
          S.glue i j (ConnectedComponents.mk ⟨f x, x.2⟩) a⟩
  continuation : ∀ i c p (hp : p ∈ U i ∩ G.smoothFold c)
    (C C' : ConnectedComponents ↥(U i \ G.locus))
    (e : (S.loc i).Sheets (S.region i C) → (S.loc i).Sheets (S.region i C')),
    (S.loc i).IsInclAt (S.arcs.wall i c (.mk ⟨p, hp⟩)) e → ∀ x, f x = p →
    x ∉ Manifold.criticalSet 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) f →
    ∀ᶠ y in 𝓝 x, ∀ᶠ y' in 𝓝 x, ∀ (hy : f y ∈ U i \ G.locus) (hy' : f y' ∈ U i \ G.locus) a,
      sheetEquiv i (.mk ⟨y, hy⟩) = ⟨C, a⟩ → ConnectedComponents.mk ⟨f y', hy'⟩ = C' →
        sheetEquiv i (.mk ⟨y', hy'⟩) = ⟨C', e a⟩
  fold_pair : ∀ i c p (hp : p ∈ U i ∩ G.smoothFold c)
    (C C' : ConnectedComponents ↥(U i \ G.locus))
    (e : (S.loc i).Sheets (S.region i C) → (S.loc i).Sheets (S.region i C')),
    (S.loc i).IsInclAt (S.arcs.wall i c (.mk ⟨p, hp⟩)) e → ∀ x, f x = p →
    x ∈ Manifold.criticalSet 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) f → ∀ t ∉ range e, ∀ V ∈ 𝓝 x,
      ∃ y ∈ V, ∃ hy : f y ∈ U i \ G.locus, sheetEquiv i (.mk ⟨y, hy⟩) = ⟨C', t⟩

attribute [instance] SheetData2D.Surface.top SheetData2D.Surface.t2 SheetData2D.Surface.charted
  SheetData2D.Surface.manifold

namespace Graphic3D
variable {X : Set (Fin 2 → ℝ)} (G : Graphic3D X)

/-- The graphic as a subset of `ℝ² × I`: fold surfaces, arcs and points.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
def locus : Set (Fin 3 → ℝ) := (⋃ s, G.sheet s) ∪ (⋃ a, G.arc a) ∪ ↑G.point

/-- The crossings of `n` folds: the points through which `n` branches of fold surfaces pass, in
different tangent planes. The branches may belong to one surface, as the surface that leaves the
cusp arcs of a swallowtail crosses itself.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
def crossing (n : ℕ) : Set (Fin 3 → ℝ) :=
  {p | ∃ g : Fin n → ℝ × ℝ → ℝ, (∀ i, IsLocalBranchAt G.sheet p (g i)) ∧
    Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)}

/-- The smooth part of the fold surface `s`: its points on no crossing, arc or point. The crossings
are taken with their limits, since a surface may cross itself up to the boundary of `X × I`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
def smoothFold (s : G.Sheet) : Set (Fin 3 → ℝ) :=
  G.sheet s \ (closure (G.crossing 2) ∪ (⋃ a, G.arc a) ∪ ↑G.point)

open Classical in
/-- The neighbourhood type of `V` (Table 1.11). Swallowtail; cusp meeting a fold; cusp (also cusp
inversion or flip); triple crossing. Then fold crossing (also crossing inversion, or 2D Morse
meeting a fold). Then fold (also 2D Morse, or 2D Morse relation); else non-singular.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
def kindIn (V : Set (Fin 3 → ℝ)) : LocalKind :=
  if ∃ p : G.point, p.1 ∈ V ∧ (G.pointLabel p).1 = 3 then .swallowtail
  else if ∃ s a, (G.arcLabel a).isRight ∧ (V ∩ G.arc a ∩ G.sheet s).Nonempty then .cusp 1
  else if (∃ a, (G.arcLabel a).isRight ∧ (V ∩ G.arc a).Nonempty) ∨
    ∃ p : G.point, p.1 ∈ V ∧ ((G.pointLabel p).1 = 1 ∨ (G.pointLabel p).1 = 2) then .cusp 0
  else if (V ∩ G.crossing 3).Nonempty then .folds 3
  else if (V ∩ G.crossing 2).Nonempty ∨ ∃ s a, (V ∩ G.arc a ∩ G.sheet s).Nonempty then .folds 2
  else if (V ∩ G.locus).Nonempty then .folds 1 else .folds 0

end Graphic3D

/-- A choice of sheet data for a 3-dimensional graphic in `X × I`, with a relatively open cover of
`X × I` having at most 4-fold intersections. These miss the graphic. Triple intersections miss
crossings, arcs and points and meet at most one fold surface; double intersections miss points. Each
member is a contractible normal-coordinate neighbourhood of its type (Table 1.11). Its fold arcs are
identified with the walls of its model, with the `S ⊔ T` side where the fold opens, and the gluing
has the types of Table 1.12 (`SheetData.ArcData`): pair or triple isomorphisms across folds and
crossings, cusp gluing data across cusp arcs. In a swallowtail chart the middle branch, whose
closure holds the cusp arcs of the chart, is the arc `i₁`; the other pieces go to distinct walls.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Definition 1.36.
Catalogue: qt-def-choice-of-sheet-data-for-a-3-dimensional-graphic-and-cover. -/
structure SheetData3D {X : Set (Fin 2 → ℝ)} (G : Graphic3D X) {ι : Type}
    (U : ι → Set (Fin 3 → ℝ)) extends SheetData G.locus G.kindIn U where
  isOpen : ∀ i, ∃ V, IsOpen V ∧ U i = V ∩ prism X (Icc 0 1)
  iUnion_eq : ⋃ i, U i = prism X (Icc 0 1)
  no_quintuple : ∀ e : Fin 5 ↪ ι, ⋂ k, U (e k) = ∅
  quadruple : ∀ e : Fin 4 ↪ ι, Disjoint (⋂ k, U (e k)) G.locus
  triple : ∀ e : Fin 3 ↪ ι, Disjoint (⋂ k, U (e k)) (G.crossing 2 ∪ (⋃ a, G.arc a) ∪ ↑G.point) ∧
    ∀ s s', ((⋂ k, U (e k)) ∩ G.sheet s).Nonempty → ((⋂ k, U (e k)) ∩ G.sheet s').Nonempty → s = s'
  double : ∀ i j, i ≠ j → Disjoint (U i ∩ U j) ↑G.point
  contractible : ∀ i, ContractibleSpace ↥(U i)
  model : ∀ i, ∃ Fs, (G.kindIn (U i)).Model3D Fs ∧
    IsModelNbhd G.locus (fun ε => ⋃ (s) (_ : G.sheetIndex s = ε), G.sheet s) (U i) Fs
      (ComplementaryLemmas.IsKindChartAt (G.kindIn (U i)))
  arcs : toSheetData.ArcData G.smoothFold G.sheetIndex
  middle : ∀ i s (C : ConnectedComponents ↥(U i ∩ G.smoothFold s)), G.kindIn (U i) = .swallowtail →
    U i ∩ (⋃ (a) (_ : (G.arcLabel a).isRight), G.arc a) ⊆ closure (ComplementaryLemmas.componentSet C) →
    (toSheetData.loc i).IsMiddleWall (arcs.wall i s C)

/-- A triple `(Ψ, {U i}, S)` of a 1-dimensional graphic, a cover and sheet data.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered (p. 60).
Catalogue: qt-def-equivalence-of-1-manifold-combinatorial-data-via-a-common-2. -/
structure Triple1D where
  Ψ : Graphic1D
  ι : Type
  U : ι → Set ℝ
  S : SheetData1D Ψ U

/-- The strip `ℝ × I`, time the flag coordinate `y₁`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered (p. 60).
Catalogue: qt-def-equivalence-of-1-manifold-combinatorial-data-via-a-common-2. -/
def strip : Set (Fin 2 → ℝ) := {y | y 1 ∈ Icc 0 1}

/-- The map of components induced by the slice inclusion `x ↦ (x, t)` of `V \ Ψ` into `W \ L`, for
`V` and `Ψ` the slices at time `t` of `W` and `L`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered (p. 60).
Catalogue: qt-def-equivalence-of-1-manifold-combinatorial-data-via-a-common-2. -/
def sliceIncl {V Ψ : Set ℝ} {W L : Set (Fin 2 → ℝ)} (t : ℝ) (hV : V = {x | ![x, t] ∈ W})
    (hΨ : Ψ = {x | ![x, t] ∈ L}) :
    ConnectedComponents ↥(V \ Ψ) → ConnectedComponents ↥(W \ L) :=
  Continuous.connectedComponentsMap
    (f := fun x : ↥(V \ Ψ) => (⟨![x.1, t], hV.subset x.2.1, fun hx => x.2.2 (hΨ.symm.subset hx)⟩ :
      ↥(W \ L))) (by fun_prop)

/-- `T` is the slice of `S` at time `t`. The graphic of `T` is the slice of `G`, and each cover
member of `T` is the slice of one of `U`. The sheet sets match through one bijection `φ k C` for
each component `C` of `T.U k \ Ψ`, onto the sheets over the 2D region containing the slice of `C`
(`sliceIncl`), so the matching is locally constant. It is compatible with the gluing at every point
of an overlap and with the wall inclusions: across the critical value `y` of a chart, the matching
above it extends the one below it along the 1D inclusion `S ↪ S ⊔ T` and the 2D one of the wall
at `(y, t)`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered (p. 60).
Catalogue: qt-def-equivalence-of-1-manifold-combinatorial-data-via-a-common-2. -/
def Triple1D.IsSlice (T : Triple1D) {G : Graphic2D strip} {ι : Type} {U : ι → Set (Fin 2 → ℝ)}
    (S : SheetData2D G U) (t : ℝ) : Prop :=
  ∃ hΨ : T.Ψ.1 = {x | ![x, t] ∈ G.locus}, ∃ σ : T.ι → ι,
    ∃ hU : ∀ k, T.U k = {x | ![x, t] ∈ U (σ k)},
    ∃ φ : ∀ k (C : ConnectedComponents ↥(T.U k \ T.Ψ.1)), (T.S.loc k).Sheets (T.S.region k C) ≃
      (S.loc (σ k)).Sheets (S.region (σ k) (sliceIncl t (hU k) hΨ C)),
    (∀ k l x (hk : x ∈ T.U k \ T.Ψ.1) (hl : x ∈ T.U l \ T.Ψ.1),
      (T.S.glue k l (.mk ⟨x, ⟨hk.1, hl.1⟩, hk.2⟩)).trans (φ l (.mk ⟨x, hl⟩)) =
        (φ k (.mk ⟨x, hk⟩)).trans (S.glue (σ k) (σ l) (.mk ⟨![x, t], ⟨(hU k).subset hk.1,
          (hU l).subset hl.1⟩, fun hx => hk.2 (hΨ.symm.subset hx)⟩))) ∧
    ∀ k x x' (h : x ∈ T.U k \ T.Ψ.1) (h' : x' ∈ T.U k \ T.Ψ.1) (w : (T.S.loc k).Wall)
      (e : (T.S.loc k).Sheets (T.S.region k (.mk ⟨x, h⟩)) →
        (T.S.loc k).Sheets (T.S.region k (.mk ⟨x', h'⟩))) c y
      (hy : ![y, t] ∈ U (σ k) ∩ G.smoothFold c)
      (e' : (S.loc (σ k)).Sheets (S.region (σ k) (.mk ⟨![x, t], (hU k).subset h.1,
          fun hx => h.2 (hΨ.symm.subset hx)⟩)) →
        (S.loc (σ k)).Sheets (S.region (σ k) (.mk ⟨![x', t], (hU k).subset h'.1,
          fun hx => h'.2 (hΨ.symm.subset hx)⟩))),
      (T.S.loc k).IsInclAt w e → (S.loc (σ k)).IsInclAt (S.arcs.wall (σ k) c (.mk ⟨_, hy⟩)) e' →
        ∀ s, φ k (.mk ⟨x', h'⟩) (e s) = e' (φ k (.mk ⟨x, h⟩) s)

/-- Two triples are equivalent if they are the slices at times `0`, `1` of one 2D sheet datum
on the strip whose graphic is that of a generic path of Morse functions `Y × I → ℝ × I` (Cerf
theory): fold curves and cusps only (no 2D Morse point), cusps at interior times, and a bounded
graphic (proper over the time, `Y` compact).
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.5.1, unnumbered (p. 60).
Catalogue: qt-def-equivalence-of-1-manifold-combinatorial-data-via-a-common-2. -/
def Triple1D.Equivalent (T₀ T₁ : Triple1D) : Prop :=
  ∃ (G : Graphic2D strip) (ι : Type) (U : ι → Set (Fin 2 → ℝ)) (S : SheetData2D G U),
    G.morse = ∅ ∧ (∀ p ∈ G.cusp, p 1 ∈ Ioo 0 1) ∧ Bornology.IsBounded G.locus ∧
      T₀.IsSlice S 0 ∧ T₁.IsSlice S 1

end GenericMap

end
