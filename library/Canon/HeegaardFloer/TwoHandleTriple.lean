/-
Heegaard triples of two-handle cobordisms and the invariants of their four-manifolds.
-/
import Canon.FloerAnalysis.Triangle
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Heegaard triples of two-handle cobordisms

Let `a`, `b`, `c` be three families of `d` circles on a Riemann surface `S` with a point `z`, as
in the Heegaard triple of the trace `W` of a surgery on a framed link with `n` components: `(a, b)`
is a diagram of the incoming end and `(a, c)` one of the outgoing end.  The second homology of the
four-manifold is given by the triply periodic domains, its intersection form by the intersection
numbers of their boundaries, and the first Chern class of the `Spin^c` structure of a class `ψ` of
triangles by the change of the index under the addition of a triply periodic domain.  With these
the number `(c₁² - 2 χ - 3 σ) / 4` of a class of triangles is read from the triple.

## Main definitions

* `FloerAnalysis.IsTwoHandleTriple a b c z n`: the triple is one of surgery on `n` components.
* `FloerAnalysis.IsTriplyPeriodicDomain a b c z P`: `P` is a triply periodic domain.
* `FloerAnalysis.HasIntersectionPairing`, `FloerAnalysis.IsTripleSignature`: the intersection form
  and its signature.
* `FloerAnalysis.HasTriangleChernPairing`, `FloerAnalysis.HasTriangleChernSquare`: the values
  `⟨c₁(s_z(ψ)), H(P)⟩` and `c₁(s_z(ψ))²`.
* `FloerAnalysis.HasTriangleShift`: the number `(c₁² - 2 χ - 3 σ) / 4` of such a triple.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The sign at which the curve `γ'` crosses the curve `γ` at the parameters `s`, `t`: that of the
frame of the two velocities for the orientation of the surface as a complex curve. -/
def crossingSign (γ γ' : Circle → S) (s t : Circle) : ℤ :=
  SignType.sign ((starRingEnd ℂ) (velocity γ s) * velocity γ' t).im

/-- The algebraic intersection number `γ · γ'` of two transverse closed curves: the sum of the
signs of their crossings. -/
def algebraicIntersection (γ γ' : Circle → S) : ℤ :=
  ∑ᶠ p ∈ {p : Circle × Circle | γ p.1 = γ' p.2}, crossingSign γ γ' p.1 p.2

/-- The function `P` jumps by `k` across the curve `γ`: next to every point of the curve off the
set `others`, its value on the left, the side of `i` times the velocity, less that on the right
is `k`. -/
def HasCircleJump (P : S → ℤ) (others : Set S) (γ : Circle → S) (k : ℤ) : Prop :=
  ∀ s, γ s ∉ others → ∀ᶠ r : ℝ in 𝓝[>] 0,
    P ((chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) + r * (Complex.I * velocity γ s))) -
      P ((chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) - r * (Complex.I * velocity γ s))) = k

/-- The circles of the family `g` other than the `i`-th, together with the set `T`. -/
def otherCircles (g : Fin d → Circle → S) (T : Set S) (i : Fin d) : Set S :=
  T ∪ ⋃ j ∈ {j | j ≠ i}, range (g j)

/-- The points of the surface off the circles of the three families. -/
def offTriple (a b c : Fin d → Circle → S) : Set S :=
  (Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c)ᶜ

/-- The function `P` is constant on the regions of the triple, vanishes at `z`, and its boundary
is `∑ ja i • a i + ∑ jb i • b i + ∑ jc i • c i`, every circle oriented by its parameter. -/
def HasPeriodicBoundary (a b c : Fin d → Circle → S) (z : S) (P : S → ℤ)
    (ja jb jc : Fin d → ℤ) : Prop :=
  (∀ x ∈ offTriple a b c, ∀ y ∈ connectedComponentIn (offTriple a b c) x, P y = P x) ∧
    P z = 0 ∧
    (∀ i, HasCircleJump P (otherCircles a (Manifold3.circleSet b ∪ Manifold3.circleSet c) i) (a i)
      (ja i)) ∧
    (∀ i, HasCircleJump P (otherCircles b (Manifold3.circleSet a ∪ Manifold3.circleSet c) i) (b i)
      (jb i)) ∧
    ∀ i, HasCircleJump P (otherCircles c (Manifold3.circleSet a ∪ Manifold3.circleSet b) i) (c i)
      (jc i)

/-- The function `P` is a *triply periodic domain* of the pointed triple `(a, b, c, z)`: an
integer on every region of the surface cut along the circles, zero at `z`, whose boundary is a
combination of whole circles of the three families.  Off the circles these are the multiplicities of
the singular two-chains of the surface with such a boundary and multiplicity zero at `z`:
`FloerAnalysis.isTriplyPeriodicDomain_iff_exists_twoChain`.  Off the circles the triply periodic
domains are the second homology group of the four-manifold of the triple:
`FloerAnalysis.exists_addEquiv_domainGroup`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.19 ; manolescu-ozsvath-khovanov-knot-floer p.9
Convention: a domain is a function of which only the values off the circles count; the coefficient of a circle in the boundary is the value on its left less that on its right; stated for any circles and point, the source's case being `z` off attaching circles in general position. -/
def IsTriplyPeriodicDomain [RiemannSurface S] (a b c : Fin d → Circle → S) (z : S) (P : S → ℤ) :
    Prop :=
  ∃ ja jb jc : Fin d → ℤ, HasPeriodicBoundary a b c z P ja jb jc

/-- The integer `q` is the *intersection number* `H(P) · H(P')` of the classes of two triply
periodic domains in the four-manifold `W`, the cobordism from the diagram `(a, b)` to the diagram
`(a, c)`: the intersection number on the surface of the `b`-part of the boundary of `P` with the
`c`-part of the boundary of `P'`. For every pointed triple this is the value of the intersection
form on the second homology of the four-manifold of the triple at the classes of `P` and `P'`:
`FloerAnalysis.hasIntersectionPairing_iff_intersectionForm`.  The four-manifold always exists
(`FloerAnalysis.exists_isTripleManifold`), and its second homology is the group of the domains
(`FloerAnalysis.exists_addEquiv_domainGroup`). By
`FloerAnalysis.IsCobordismMap.IsLinkTriple.hasIntersectionPairing_iff_homologyForm` it is the value
of the intersection form on `H₂(W; ℤ)` at the classes of `P` and `P'`, closed to two-cycles by discs
in the handlebodies, for the trace `W` of a framed link to which the triple is subordinate.

See more: standard ; ozsvath-szabo-knot-floer-rational-surgeries p.19
Convention: `S` has its complex orientation, the boundary of the handlebody of `a`, and `W` is bounded by the `(a, c)` end less the `(a, b)` end, so an unknot framed `m` gives `(m)`; outside general position tangencies and infinitely many crossings count zero and a covered circle has any coefficient. -/
def HasIntersectionPairing [RiemannSurface S] (a b c : Fin d → Circle → S) (z : S)
    (P P' : S → ℤ) (q : ℤ) : Prop :=
  ∃ ja jb jc ja' jb' jc' : Fin d → ℤ, HasPeriodicBoundary a b c z P ja jb jc ∧
    HasPeriodicBoundary a b c z P' ja' jb' jc' ∧
    q = ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j)

/-- The integer `σ` is the *signature* `σ(W)` of the four-manifold `W` of the triple.  For every
pointed triple this is the signature of the four-manifold glued from the product of a triangle with
the surface and the products of its sides with the three handlebodies:
`FloerAnalysis.isTripleSignature_iff_isSignature`.  By
`FloerAnalysis.IsCobordismMap.IsLinkTriple.isTripleSignature_iff_eigenvalues` it is the number of
positive less that of negative eigenvalues of the intersection form on `H²(W, ∂W; ℝ)`, where `W` is
the trace of the surgery on a framed link to which the triple is subordinate.  It is read from the
triple: for finitely many triply periodic domains that span all of them rationally, it is the number
of positive less that of negative eigenvalues of the matrix of their intersection numbers.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.21 ; standard
Convention: spanning means that a non-zero multiple of every domain is an integral combination of them off the circles; dependent domains only add zero eigenvalues. -/
def IsTripleSignature [RiemannSurface S] (a b c : Fin d → Circle → S) (z : S) (σ : ℤ) :
    Prop :=
  ∃ (N : ℕ) (P : Fin N → S → ℤ) (M : Matrix (Fin N) (Fin N) ℤ),
    (∀ i, IsTriplyPeriodicDomain a b c z (P i)) ∧
      (∀ R, IsTriplyPeriodicDomain a b c z R →
        ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p) ∧
      (∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) ∧
      σ = (M.map (Int.cast : ℤ → ℝ)).signature

/-- The circles of `g` are attaching circles of a surface of genus `d` that avoid `z`: smoothly
embedded, disjoint from one another, with connected complement. -/
def IsAttachingFamily [RiemannSurface S] (g : Fin d → Circle → S) (z : S) : Prop :=
  (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g i)) ∧
    Pairwise (Function.onFun Disjoint (range ∘ g)) ∧
    IsPreconnected (Manifold3.circleSet g)ᶜ ∧ z ∉ Manifold3.circleSet g

/-- The circles of the two families cross transversally. -/
def IsTransversePair (g g' : Fin d → Circle → S) : Prop :=
  ∀ i j s t, g i s = g' j t → crossingSign (g i) (g' j) s t ≠ 0

/-- The three families are attaching circles in general position on a closed surface of genus `d`
pointed by `z`. -/
def IsPointedTriple [RiemannSurface S] (a b c : Fin d → Circle → S) (z : S) : Prop :=
  Surface.IsOfType S d 0 0 ∧
    IsAttachingFamily a z ∧ IsAttachingFamily b z ∧ IsAttachingFamily c z ∧
    IsTransversePair a b ∧ IsTransversePair a c ∧ IsTransversePair b c ∧
    Manifold3.circleSet a ∩ Manifold3.circleSet b ∩ Manifold3.circleSet c = ∅

/-- After a renumbering, `n` circles of `b`, the meridians, meet their partners in `c`, the
framings, in one point each; each of the others meets its partner in two points and is homotopic
to it off `z` and all other circles of the two families, as a small translate is; and a circle of
`b` meets no circle of `c` but its partner. -/
def HasSubordinatePosition (b c : Fin d → Circle → S) (z : S) (n : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (L : Finset (Fin d)), L.card = n ∧
    (∀ i j, j ≠ σ i → Disjoint (range (b i)) (range (c j))) ∧
    (∀ i ∈ L, (range (b i) ∩ range (c (σ i))).ncard = 1) ∧
    ∀ i ∉ L, (range (b i) ∩ range (c (σ i))).ncard = 2 ∧
      ∃ F : unitInterval × Circle → S, Continuous F ∧ (∀ u, F (0, u) = b i u) ∧
        Function.Injective (fun u => F (1, u)) ∧
        range (fun u => F (1, u)) = range (c (σ i)) ∧
        ∀ p, F p ∉ insert z (otherCircles b ∅ i ∪ otherCircles c ∅ (σ i))

/-- The triple `(a, b, c, z)` on the Riemann surface `S` is a *Heegaard triple subordinate to a
framed link with* `n` *components*: three families of attaching circles in general position on
a closed surface of genus `d` with a basepoint, in which `b` holds `n` meridians, `c` their
framings, and the other circles of `c` are small translates of those of `b`. On a diagram of a
three-manifold these are the triples subordinate to a framed link inside the handlebody of `b`:
`FloerAnalysis.TwoHandleLink.isTwoHandleTriple_iff_exists_framedLink`. The small translates are
carried onto their circles by isotopies of the surface that fix the basepoint and all other circles
of the two families, and conversely: `FloerAnalysis.isTwoHandleTriple_iff_exists_ambientIsotopy`.
With one component, a diagram whose upper circles are `c` presents the surgery along the framed
knot: `FloerAnalysis.TwoHandleLink.exists_isOrientedDehnSurgery`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.18 ; ozsvath-szabo-branched-double-covers p.21
Convention: the link in the manifold of `(a, b)` is read from the triple, as the framings pushed into the handlebody of `b` and framed by the surface; `n` and the genus are arbitrary, one basepoint; homotopy off the other circles stands for isotopy; numbering and parametrisation are free. -/
def IsTwoHandleTriple [RiemannSurface S] (a b c : Fin d → Circle → S) (z : S) (n : ℕ) : Prop :=
  IsPointedTriple a b c z ∧ HasSubordinatePosition b c z n

variable [RiemannSurface S] [Nonempty S] {a b c : Fin d → Circle → S}
  {x y v : SymmetricProductSpace S d}

/-- The integer `F` is the quantity `μ(ψ) - 2 n_z(ψ)` of the class `ψ` of triangles. -/
def HasShiftedIndex (z : S)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (F : ℤ) : Prop :=
  ∃ μ n : ℤ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ∧
    IsTriangleMultiplicity z ψ n ∧ F = μ - 2 * n

/-- The multiplicities of the class `ψ'` are those of `ψ` plus `P` and a multiple of the whole
surface. -/
def IsTranslatedBy
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (P : S → ℤ) : Prop :=
  ∃ k : ℤ, ∀ p ∈ offTriple a b c, ∃ n : ℤ,
    IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k)

/-- The integer `l` is the value `⟨c₁(s_z(ψ)), H(P)⟩` of the *first Chern class of the* `Spin^c`
*structure of the class* `ψ` *of triangles* on the class of the triply periodic domain `P`.  It is
the value of the first Chern class of the structure `s_z(ψ)` of the four-manifold on the two-cycle
of `P`: `FloerAnalysis.TriangleSpinClass.IsPlacement.hasChernValue`.  For every class it is the
Euler measure of `P`, plus the number of the circles in its boundary, plus twice the dual spider
number of a triangle of the class and `P`
(`FurtherNotions.TriangleChern.exists_hasTriangleChernPairing_iff`), whichever triangle with such a
number is taken (`FurtherNotions.TriangleChern.hasTriangleChernPairing_iff`).  It is read from the
index: half the difference of the numbers `μ - 2 n_z` of the classes whose domains differ from that
of `ψ` by `P` and by `-P`, up to multiples of the surface.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.19 ; ozsvath-szabo-holomorphic-disks p.65
Convention: the value is read from the index rather than from the Euler measure and dual spider number of the page, and agrees with it, as adding `P` changes `μ - 2 n_z` by `⟨c₁, H(P)⟩ + H(P)²`; it is used through its square, so an overall sign does not matter. -/
def HasTriangleChernPairing (z : S)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (P : S → ℤ) (l : ℤ) : Prop :=
  ∃ (ψ₁ ψ₂ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (F₁ F₂ : ℤ), IsTranslatedBy ψ ψ₁ P ∧ IsTranslatedBy ψ ψ₂ (-P) ∧
      HasShiftedIndex z ψ₁ F₁ ∧ HasShiftedIndex z ψ₂ F₂ ∧ 2 * l = F₁ - F₂

/-- The rational `q` is the *square* `c₁(s_z(ψ))²` for the class `ψ` of triangles.  The class has a
`Spin^c` structure `s_z(ψ)` on the four-manifold of the triple, constructed from the flow lines
through the points of a triangle, and `q` is the square of its first Chern class:
`FloerAnalysis.exists_isTriangleSpinClass`. In the trace of the surgery on a framed link to which
the triple is subordinate this is
`FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleChernSquare_iff_of_isTriangleSpinClass`.  It
is read from the triple: a triply periodic domain `R` and `m > 0` have
`H(R) · H(P) = m ⟨c₁(s_z(ψ)), H(P)⟩` for every triply periodic domain `P`, so that `H(R) / m` is
rationally dual to the class, and `q = H(R)² / m²`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.21 ; standard
Convention: the square of a class that is torsion on the boundary, defined rationally; no `q` qualifies when some value `⟨c₁, H(P)⟩` is missing or the class is not torsion on the boundary. -/
def HasTriangleChernSquare (z : S)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (q : ℚ) : Prop :=
  ∃ (R : S → ℤ) (m Q : ℤ), 0 < m ∧ HasIntersectionPairing a b c z R R Q ∧
    (∀ P, IsTriplyPeriodicDomain a b c z P → ∃ l : ℤ,
      HasTriangleChernPairing z ψ P l ∧ HasIntersectionPairing a b c z R P (m * l)) ∧
    q = (Q : ℚ) / (m : ℚ) ^ 2

/-- The rational `r` is the number `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` of the trace `W` of surgery
on a framed link with `n` components and of the `Spin^c` structure `s = s_z(ψ)` of the class `ψ`
of triangles. For the trace `W` of a framed link to which the triple is subordinate it is this
number of the four-manifold `W`:
`FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleShift_iff_isChernSquare`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.21 ; ozsvath-szabo-absolutely-graded-floer p.12
Convention: the trace is the product with the interval with `n` two-handles attached, so its Euler characteristic is `n`; this needs `a`, `b`, `c`, `z` to be a triple of `n` components, and no `r` qualifies for another `n`. -/
def HasTriangleShift (z : S) (n : ℕ)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (r : ℚ) : Prop :=
  IsTwoHandleTriple a b c z n ∧ ∃ (q : ℚ) (σ : ℤ), HasTriangleChernSquare z ψ q ∧
    IsTripleSignature a b c z σ ∧ r = (q - 2 * n - 3 * σ) / 4

end FloerAnalysis
