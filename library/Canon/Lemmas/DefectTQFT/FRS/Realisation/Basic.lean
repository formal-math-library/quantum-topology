/-
Planar parts of networks of world sheets, and the fillings that carry them.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.Lemmas.DefectTQFT.FRS.Net.Move
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# Planar parts of networks

A network is changed in one disc at a time.  Its trace is the set of its points over the world
sheet; in a planar part all ribbons lie in the slice, are framed vertically and carry `A`, and the
coupons are vertices of any valence and edges.

## Main definitions

* `DefectTQFT.FRS.Network.trace`: the points over the world sheet.
* `DefectTQFT.FRS.Network.IsPlanarIn`: the planar parts.
* `DefectTQFT.FRS.IsCarried D N M`: the filling `M` carries the network `N`.
-/

open CategoryTheory MonoidalCategory Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

variable (N : Network X)

/-- The points of a network over the world sheet. -/
def _root_.DefectTQFT.FRS.Network.trace : Set X.carrier :=
  (⋃ c, N.plaque c '' RibbonGraphB.unitSquare) ∪
    ⋃ r, (fun s => (N.strand r s).1) '' Icc 0 1

/-- The trace is compact. -/
theorem isCompact_trace : IsCompact N.trace :=
  (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (N.plaque_contMDiffOn c).continuousOn).union
    (isCompact_iUnion fun r => isCompact_Icc.image_of_continuousOn
      (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn))

/-- The trace is closed. -/
theorem isClosed_trace : IsClosed N.trace :=
  N.isCompact_trace.isClosed

/-- The ribbon of a boundary field is planar. -/
theorem IsBoundaryLeg.isPlanar {N : Network X} {b : X.Bdry} {r : Fin N.graph.ribbons}
    (h : N.IsBoundaryLeg b r) : N.IsPlanar r := by
  rintro p above ⟨c, hc, hl⟩
  obtain ⟨c', hc', hl'⟩ := h
  obtain rfl : c = c' := by
    by_contra hne
    exact N.graph.legs_disjoint c false c' false (fun e => hne (congrArg Prod.fst e))
      (List.mem_of_getElem? hl) (List.mem_of_getElem? hl')
  cases hc'.symm.trans hc

/-- The coupon is a vertex of any valence or an edge. -/
def IsFanOrEdge (c : Fin N.graph.coupons) : Prop :=
  (∃ (n : ℕ) (top : List (Fin N.graph.ribbons)), top.length = n + 1 ∧ N.LegsAre c [] top ∧
      Arrow.mk (N.colouring.coupon c) = Arrow.mk (FrobeniusNetwork.fan A n)) ∨
    ∃ a b, N.LegsAre c [a, b] [] ∧
      Arrow.mk (N.colouring.coupon c) = Arrow.mk (FrobeniusNetwork.pairing A)

/-- Over the set `S` the network is planar: the coupons which meet `S` lie in it and are vertices
or edges, and the ribbons lie in the slice, are framed vertically and carry `A`. -/
structure IsPlanarIn (S : Set X.carrier) : Prop where
  coupon_subset : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ S →
    N.plaque c '' RibbonGraphB.unitSquare ⊆ S
  coupon : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ S → N.IsFanOrEdge c
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S → (N.strand r s).2 = 0
  framing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S → N.framing r s = (0, 1)
  colour : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S → N.colouring.ribbon r = A

end Network

/-- The filling `M` of the double is the connecting manifold of weight `0` with the network `N` in
it. -/
def IsCarried (D : Double X) (N : Network X)
    (M : DecoratedCobordism DecoratedSurface.empty D.surface) : Prop :=
  M.weight = 0 ∧ ∃ e : M.toBordismB.carrier → X.carrier × ℝ,
    D.IsConnectingManifold M.toBordismB e ∧
    (fun z => (⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) '' M.graph.figure.1 =
      N.strandFigure D.height ∧
    (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = N.couponFigure

/-- A cobordism of the construction carries a network of the prescription. -/
theorem isFRSCobordism_iff {D : Double X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} :
    IsFRSCobordism D M ↔ ∃ N : Network X, N.IsFRS D ∧ IsCarried D N M :=
  ⟨fun ⟨hw, e, N, he, hN, h1, h2⟩ => ⟨N, hN, hw, e, he, h1, h2⟩,
    fun ⟨N, hN, hw, e, he, h1, h2⟩ => ⟨hw, e, N, he, hN, h1, h2⟩⟩

end DefectTQFT.FRS

end
