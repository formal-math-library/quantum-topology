import Canon.AlgebraicTopology.TQFT.TCFT.OpenCellular

open Set CategoryTheory

universe u

noncomputable section

namespace OpenClosedBoundary

variable {Λ : Type u} {n : ℕ}

/-- `{λ₀, …, λₙ}`: no closed and `n` open boundaries, the `i`-th from `λᵢ` to `λᵢ₊₁`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.2, p. 34, prose.
Catalogue: qt-not-the-object-0-n-of-d-d-open-determined-by-an-ordered-sequence. -/
def ofDBranes (l : Fin (n + 1) → Λ) : OpenClosedBoundary Λ :=
  ⟨0, n, fun i => l i.castSucc, fun i => l i.succ⟩

/-- `{λ₀, …, λₙ}^c = {λ₀, …, λₙ, λ₀}` (`n + 1` open boundaries).
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-not-the-cyclic-object-notation-0-n-1-c. -/
def cyclicOfDBranes (l : Fin (n + 1) → Λ) : OpenClosedBoundary Λ :=
  ofDBranes (Fin.snoc (α := fun _ => Λ) l (l 0))

/-- `(1, 0)`: one closed boundary, no open one.
See more: Costello, TCFTs and Calabi–Yau categories, p. 37, prose.
Catalogue: qt-def-the-annulus-chain-a-0-n-1. -/
def closedCircle : OpenClosedBoundary Λ := ⟨1, 0, Fin.elim0, Fin.elim0⟩

end OpenClosedBoundary

/-- `p 0, …, p (m - 1)` are distinct and run once counterclockwise (boundary orientation) in order.
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-disc-chain-d-0-n-1. -/
def Circle.IsCyclicallyOrdered {m : ℕ} (p : Fin m → Circle) : Prop :=
  ∃ θ : Fin m → ℝ, StrictMono θ ∧ (∀ i j, θ j < θ i + 2 * Real.pi) ∧ ∀ i, p i = Circle.exp (θ i)

/-- The degree of `D(λ₀, …, λ_{k-1})` in `D^d`: `k - 3 + d` if `k ≥ 3`, else `d`.
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-disc-chain-d-0-n-1. -/
def discChainDegree (d : ℤ) (k : ℕ) : ℤ := if 3 ≤ k then k - 3 + d else d

/-- The terms of `dD(λ₀, …, λ_{k-1})`, signs undetermined: per chord from arc `λᵢ` to arc `λⱼ` (two
marked points on each side), the labels `(λᵢ, …, λⱼ)`, `(λⱼ, …, λ_{k-1}, λ₀, …, λᵢ)` of the discs.
See more: Costello, TCFTs and Calabi–Yau categories, §6.3, p. 38, figure 10 and displayed formula.
Catalogue: qt-con-the-differential-on-the-disc-chains-d-0-n-1. -/
def discDifferential {Λ : Type u} {k : ℕ} (l : Fin k → Λ) : Multiset (List Λ × List Λ) :=
  let w := List.ofFn l
  ((List.finRange k).flatMap fun i : Fin k => (List.finRange k).filterMap fun j : Fin k =>
    if i.1 + 2 ≤ j.1 ∧ j.1 + 2 ≤ i.1 + k then
      some ((w.drop i).take (j - i + 1), w.drop j ++ w.take (i + 1))
    else none : List (List Λ × List Λ))

/-- The terms of `dA(λ₀, …, λ_{k-1})`, signs undetermined: `A(λ₀, …, λᵢ, λⱼ, …) * D(λᵢ, …, λⱼ)`
(`i + 2 ≤ j`), `A(λⱼ, …, λᵢ) * D(λᵢ, …, λ_{k-1}, λ₀, …, λⱼ)` (`j ≤ i`, `(j, i) ≠ (0, k - 1)`).
See more: Costello, TCFTs and Calabi–Yau categories, equation (6.3.1), p. 39.
Catalogue: qt-con-the-differential-on-the-annulus-chains-a-0-n-1. -/
def annulusDifferential {Λ : Type u} {k : ℕ} (l : Fin k → Λ) : Multiset (List Λ × List Λ) :=
  let w := List.ofFn l
  (((List.finRange k).flatMap fun i : Fin k => (List.finRange k).filterMap fun j : Fin k =>
    if i.1 + 2 ≤ j.1 then some (w.take (i + 1) ++ w.drop j, (w.drop i).take (j - i + 1))
    else none : List (List Λ × List Λ)) : Multiset _) +
  (((List.finRange k).flatMap fun i : Fin k => (List.finRange k).filterMap fun j : Fin k =>
    if j.1 ≤ i.1 ∧ ¬(j.1 = 0 ∧ i.1 + 1 = k) then
      some ((w.drop j).take (i - j + 1), w.drop i ++ w.take (j + 1))
    else none : List (List Λ × List Λ)) : Multiset _)

namespace BorderedNodalSurface

variable {Λ : Type u} {n : ℕ} {α β : OpenClosedBoundary Λ}

/-- `S` is a disc: no node, one hole, genus `0`.
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-disc-chain-d-0-n-1. -/
def IsDisc (S : BorderedNodalSurface α β) : Prop :=
  S.nodes = 0 ∧ S.holes = 1 ∧ ∀ i, Surface.HasGenus (connectedComponent (S.coords.point i)) 0

/-- The cell of `D(λ₀, …, λₙ)` in `G({λ₀, …, λₙ}^c, 0)`: discs, incoming points `0, …, n` in cyclic
order; `D(λ₀, …, λₙ)` is its chain (any orientation), of degree `discChainDegree d (n + 1)`.
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-disc-chain-d-0-n-1. -/
def discCell (l : Fin (n + 1) → Λ) :
    Set (Moduli (OpenClosedBoundary.cyclicOfDBranes l) ⟨0, 0, Fin.elim0, Fin.elim0⟩) :=
  {x | ∃ S, Quot.mk _ S = x ∧ S.IsDisc ∧ Circle.IsCyclicallyOrdered fun o => (S.openIn o).2}

/-- The cell of `D^+(λ₀, …, λₙ)` in `G({λ₀, …, λₙ}, {λ₀, λₙ})`: discs whose incoming points
`0, …, n - 1` and then the outgoing point run around the boundary in this cyclic order.
See more: Costello, TCFTs and Calabi–Yau categories, p. 36, prose.
Catalogue: qt-def-the-disc-chain-d-0-n-1-with-one-outgoing-boundary. -/
def plusDiscCell (l : Fin (n + 1) → Λ) : Set (Moduli (OpenClosedBoundary.ofDBranes l)
    (OpenClosedBoundary.ofDBranes ![l 0, l (Fin.last n)])) :=
  {x | ∃ S, Quot.mk _ S = x ∧ S.IsDisc ∧ Circle.IsCyclicallyOrdered
    (Fin.snoc (α := fun _ => Circle) (fun o : Fin n => (S.openIn o).2)
      (S.openOut ⟨0, Nat.zero_lt_one⟩).2)}

/-- The cell of `A(λ₀, …, λₙ)` in `G({λ₀, …, λₙ}^c, (1, 0))`: node-free annuli, incoming points
`0, …, n` in cyclic order on one circle, the closed one parametrised from point `n` (via its cut).
See more: Costello, TCFTs and Calabi–Yau categories, p. 37, prose.
Catalogue: qt-def-the-annulus-chain-a-0-n-1. -/
def annulusCell (l : Fin (n + 1) → Λ) : Set (Moduli (OpenClosedBoundary.cyclicOfDBranes l)
    OpenClosedBoundary.closedCircle) :=
  {x | ∃ S, Quot.mk _ S = x ∧ S.IsCellular ∧ S.nodes = 0 ∧ S.holes = 2 ∧
    S.coords.point (S.closedOut ⟨0, Nat.zero_lt_one⟩) ∈
      connectedComponent (S.coords.point (S.openIn (Fin.last n)).1) ∧
    Circle.IsCyclicallyOrdered (fun o => (S.openIn o).2) ∧ ∃ κ : S.AnnulusCuts,
      S.coords.boundaryParam (S.openIn (Fin.last n)).1 (S.openIn (Fin.last n)).2 ∈
        κ.cut ⟨0, Nat.zero_lt_one⟩}

/-- Holes `i`, `j` are on one nodal component: the equivalence relation generated by the
boundary points of `i` and `j` lying in one connected component, or by `i` and `j` being joined
by a node.
See more: Costello, TCFTs and Calabi–Yau categories, p. 36, prose.
Catalogue: qt-def-the-subcategory-d-open-of-discs-with-one-outgoing-boundary. -/
def NodalLink (S : BorderedNodalSurface α β) : Fin S.holes → Fin S.holes → Prop :=
  Relation.EqvGen fun i j => S.coords.point j ∈ connectedComponent (S.coords.point i) ∨
    ∃ k, (S.node k).1.1 = i ∧ (S.node k).2.1 = j

/-- `S` is cellular; each nodal component has exactly one outgoing boundary (open or closed) and
is a tree of discs and closed annuli: holes = nodes + 1 + closed boundaries.
See more: Costello, TCFTs and Calabi–Yau categories, p. 36, prose; Definition 6.2.5.
Catalogue: qt-def-the-subcategory-d-open-of-discs-with-one-outgoing-boundary,
qt-def-the-bimodule-d. -/
def IsOneOutgoing (S : BorderedNodalSurface α β) : Prop :=
  S.IsCellular ∧ ∀ i, (∃! b : Fin β.numOpen ⊕ Fin β.numClosed,
    S.NodalLink i (Sum.elim (fun o => (S.openOut o).1) (fun c => S.closedOut c) b)) ∧
    Nat.card {j // S.NodalLink i j} = Nat.card {k // S.NodalLink i (S.node k).1.1} + 1 +
      Nat.card {c // S.NodalLink i (S.closedOut c)}

/-- `D^+(α, β) ⊆ G(α, β)`: the classes of one-outgoing surfaces.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.2.5.
Catalogue: qt-def-the-bimodule-d. -/
def plusModuli (α β : OpenClosedBoundary Λ) : Set (Moduli α β) :=
  {x | ∃ S : BorderedNodalSurface α β, Quot.mk _ S = x ∧ S.IsOneOutgoing}

/-- The morphisms of `D^+_open`: unions of disc trees, each with exactly one outgoing point.
See more: Costello, TCFTs and Calabi–Yau categories, p. 36, prose.
Catalogue: qt-def-the-subcategory-d-open-of-discs-with-one-outgoing-boundary. -/
def oneOutgoingMorphisms (𝒩 : OpenCategoryData Λ) : MorphismProperty (OpenCategory 𝒩) :=
  fun X Y x => x ∈ plusModuli X.boundary Y.boundary

/-- `D^+_open ⊆ N^open`: same objects, one-outgoing morphisms (closure under gluing assumed).
See more: Costello, TCFTs and Calabi–Yau categories, p. 36, prose.
Catalogue: qt-def-the-subcategory-d-open-of-discs-with-one-outgoing-boundary. -/
abbrev OneOutgoingOpenCategory (𝒩 : OpenCategoryData Λ)
    [(oneOutgoingMorphisms 𝒩).IsMultiplicative] := WideSubcategory (oneOutgoingMorphisms 𝒩)

/-- Gluing a morphism of `D^+_open` onto a one-outgoing surface gives a one-outgoing surface.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.2.5.
Catalogue: qt-def-the-bimodule-d. -/
class OpenCategoryData.PreservesOneOutgoing (𝒩 : OpenCategoryData Λ) : Prop where
  glue_mem {X Y : OpenCategory 𝒩} {x : X ⟶ Y} {γ : OpenClosedBoundary Λ}
    {y : Moduli Y.boundary γ} : oneOutgoingMorphisms 𝒩 x → y ∈ plusModuli Y.boundary γ →
      𝒩.glue x y ∈ plusModuli X.boundary γ

/-- The bimodule `D^+` at `β ∈ Ob OC`: the right `D^+_open`-module `α ↦ D^+(α, β)` under gluing.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.2.5.
Catalogue: qt-def-the-bimodule-d. -/
def plusModuliFunctor (𝒩 : OpenCategoryData Λ) [(oneOutgoingMorphisms 𝒩).IsMultiplicative]
    [𝒩.PreservesOneOutgoing] (β : OpenClosedBoundary Λ) :
    (OneOutgoingOpenCategory 𝒩)ᵒᵖ ⥤ Type (max 1 u) where
  obj X := plusModuli X.unop.obj.boundary β
  map x := TypeCat.ofHom fun y =>
    ⟨𝒩.glue x.unop.hom y.1, OpenCategoryData.PreservesOneOutgoing.glue_mem x.unop.property y.2⟩
  map_id X := by
    ext y
    exact 𝒩.glue_identity_left _ y.1 (𝒩.exists_identity _ X.unop.obj.mem_openObjects).choose_spec
  map_comp x x' := by ext y; exact 𝒩.glue_assoc x'.unop.hom x.unop.hom y.1

/-- Hole `i` is on a small nodal component: a disc tree, `≤ 1` open marked point or two incoming.
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-subcategory-c-of-surfaces-with-no-small-exceptional-comp. -/
def IsSmallDiscComponent (S : BorderedNodalSurface α β) (i : Fin S.holes) : Prop :=
  (∀ j, S.NodalLink i j → ∀ j', S.coords.point j' ∈ connectedComponent (S.coords.point j) →
    j' = j) ∧ Nat.card {j // S.NodalLink i j} = Nat.card {k // S.NodalLink i (S.node k).1.1} + 1 ∧
  (Nat.card {o // S.NodalLink i (S.openIn o).1} + Nat.card {o // S.NodalLink i (S.openOut o).1}
      ≤ 1 ∨ Nat.card {o // S.NodalLink i (S.openIn o).1} = 2 ∧
    Nat.card {o // S.NodalLink i (S.openOut o).1} = 0)

/-- The morphisms of `C`: cellular, no small disc component, no annulus without marked points.
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-subcategory-c-of-surfaces-with-no-small-exceptional-comp. -/
def noSmallComponentMorphisms (𝒩 : OpenCategoryData Λ) : MorphismProperty (OpenCategory 𝒩) :=
  fun X Y x => ∃ S : BorderedNodalSurface X.boundary Y.boundary, Quot.mk _ S = x ∧ S.IsCellular ∧
    ∀ i, ¬S.IsSmallDiscComponent i ∧ ¬S.IsExceptionalAnnulus i

/-- `C ⊆ N^open`: same objects, morphisms without small components (closure under gluing assumed).
See more: Costello, TCFTs and Calabi–Yau categories, p. 35, prose.
Catalogue: qt-def-the-subcategory-c-of-surfaces-with-no-small-exceptional-comp. -/
abbrev NoSmallComponentOpenCategory (𝒩 : OpenCategoryData Λ)
    [(noSmallComponentMorphisms 𝒩).IsMultiplicative] :=
  WideSubcategory (noSmallComponentMorphisms 𝒩)

end BorderedNodalSurface
