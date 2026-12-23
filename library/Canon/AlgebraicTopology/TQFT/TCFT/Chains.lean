import Canon.Geometry.Manifold.RiemannSurface.OpenClosed

open Set Topology

universe w

/-- The objects of `O^d_Λ`: the boundaries with no closed part.
See more: Costello, TCFTs and Calabi–Yau categories, §1.2, unnumbered.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 3.0.1.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 3.0.2.
Catalogue: qt-con-the-purely-open-full-subcategory-o-d, qt-def-definition-3-0-1-oc-o-and-c,
qt-def-definition-3-0-2-oc-d-o-d-and-c-d. -/
def OpenClosedBoundary.openObjects {Λ : Type w} : Set (OpenClosedBoundary Λ) :=
  {α | α.numClosed = 0}

/-- The points of `Σ` lying on a unit-like component: a component of genus `0` whose counts of
closed, open and free boundary components have one of the shapes singled out in the source,
among them a disc with no closed and at most one open boundary, and a disc with one free
boundary circle and no open boundary.
See more: Costello, TCFTs and Calabi–Yau categories, §1.6, unnumbered.
Catalogue: qt-def-non-unital-subcategories-o-d-c-d-oc-d. -/
def CappedOpenClosedSurface.unitLikeLocus {cIn cOut oIn oOut : ℕ}
    (S : CappedOpenClosedSurface cIn cOut oIn oOut) : Set S.carrier :=
  {x | Surface.HasGenus (connectedComponent x) 0 ∧
    let h := Nat.card {i // S.coords.point i ∈ connectedComponent x}
    let c := Nat.card {c // S.coords.point (S.closed c) ∈ connectedComponent x}
    let o := Nat.card {o // S.coords.point (S.openHole o) ∈ connectedComponent x}
    (h = 1 ∧ c = 0 ∧ o ≤ 1) ∨ (h = 1 ∧ c = 1) ∨ (h = 2 ∧ c = 1 ∧ o = 0)}

