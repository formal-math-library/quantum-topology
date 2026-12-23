/-
Bing doubles of links in the 3-sphere, iterated Bing doubles of the Hopf link, Milnor's links.
-/
import Canon.Knot.Framing
import Canon.Knot.Sphere
import Canon.Knot.Standard

/-!
# Bing doubles and Milnor's links

Bing doubling replaces a component `K` of a link of the 3-sphere by two unknotted, unlinked
curves in a tubular neighbourhood of `K`, clasped twice with each other around `K`: the image of
the Bing pattern of the solid torus `S¹ × D²` under a zero-framed tube around `K`.  The links
obtained from the Hopf link by repeated Bing doubling are the iterated Bing doubles of the Hopf
link; Milnor's links `L₂, L₃, …` are those for which every doubling after the first one is made
along a component created by the doubling just before.

## Main definitions

* `Knot.bingPattern`: the Bing pattern, two clasped curves in the coordinates `ℝ × ℂ` of a solid
  torus.
* `Knot.Link.hopfSphere`: the Hopf link of the 3-sphere, the image of two round circles of `ℝ³`.
* `Knot.Link.IsBingDouble L c L'`: the link `L'` is a Bing double of the link `L` along its
  component `c`.
* `Knot.Link.IsIteratedBingDouble L`: the link `L` is an iterated Bing double of the Hopf link.
* `Knot.Link.IsMilnorLink k L`: the link `L`, with `k + 1` components, is Milnor's link
  `L_{k+1}`.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The Bing pattern: two closed curves `s ↦ (θ, w)` in the coordinates `ℝ × ℂ` of a solid torus
`S¹ × D²` (circle coordinate `θ` modulo `2π`, disc coordinate `w`).  The curve `0` is
`θ = (2π/3) sin s`, `w = cos s / 2`; the curve `1` is `θ = π + (2π/3) sin s`, `w = i cos s / 2`.

Each curve is an ellipse in a flat annulus of the open solid torus `|w| < 1`, the curve `0` where
`w` is real and the curve `1` where `w` is imaginary; its circle coordinate sweeps only two
thirds of the circle, around `θ = 0` for the curve `0` and around `θ = π` for the curve `1`, so
it bounds a flat disc in the solid torus and does not wind around it.  The two discs are
perpendicular and meet along the core `w = 0`.  Each curve passes twice through the disc of the
other one, once in each direction: the curve `1` crosses the core at `θ = π/3` and `θ = 5π/3`,
inside the ellipse `0`, and the curve `0` crosses it at `θ = 2π/3` and `θ = 4π/3`, inside the
ellipse `1`.  So the two curves are clasped twice. -/
noncomputable def bingPattern (j : Fin 2) (s : ℝ) : ℝ × ℂ :=
  if j = 0 then (2 * Real.pi / 3 * Real.sin s, ⟨Real.cos s / 2, 0⟩)
  else (Real.pi + 2 * Real.pi / 3 * Real.sin s, ⟨0, Real.cos s / 2⟩)

namespace Link

/-- The Hopf link of the 3-sphere: the image, under the inverse of the stereographic projection, of
the link of `ℝ³` made of the two round circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (1 + cos t, 0, sin t)`, each of which passes once through the disc spanned by the other. -/
noncomputable def hopfSphere : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  (Link.ofContDiff hopfCurve contDiff_hopfCurve periodic_hopfCurve deriv_hopfCurve_ne_zero
    (fun _ _ _ _ h => hopfCurve_injective h)).toSphere

/-- The link `L'` is a Bing double of the link `L` of the 3-sphere along its component `c`: for
some zero-framed tube `T` around `L`, the link `L'` consists of the components of `L` other than
`c`, with their numbers, and of the images under the solid torus `T c` around the component `c`
of the two curves of the Bing pattern `Knot.bingPattern`; the first curve takes the number of
the component `c` and the second curve is the last component.

The tube gives a closed tubular neighbourhood of the component `c` that misses the other
components, identified with the solid torus `S¹ × D²` so that the core is the component and the
longitude `S¹ × {1}` is the zero-framed longitude, the parallel that is null-homologous in the
complement of the component.  So `L'` has one component more than `L`. -/
def IsBingDouble {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (c : Fin n) (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) : Prop :=
  ∃ T : Tube L, T.IsZeroFramed ∧ (∀ i, i ≠ c → ∀ s, L' i.castSucc s = L i s) ∧
    (∀ s, L' c.castSucc s = T c (bingPattern 0 s)) ∧
    ∀ s, L' (Fin.last n) s = T c (bingPattern 1 s)

/-- The link `L` of the 3-sphere is an iterated Bing double of the Hopf link: it is obtained from
the Hopf link by finitely many Bing doublings, each along any component of the link reached so
far, the links being taken up to equivalence of unoriented links with unnumbered components.
The Hopf link itself is the case of no doubling, and a link reached by `k - 1` doublings has
`k + 1` components.

The Hopf link is `Knot.Link.hopfSphere`, the image in the 3-sphere of two round circles of `ℝ³`
each passing through the disc of the other.  A Bing doubling along a component `K` of a link removes `K` and puts in the image of the Bing
pattern, two curves clasped twice in a solid torus, under a zero-framed identification of the
solid torus with a tubular neighbourhood of `K` that misses the other components
(`Knot.Link.IsBingDouble`).

See more: standard textbooks
Convention: a property of parametrized links of the unit sphere of `ℝ⁴`, closed under `Knot.Link.UnorientedEquivalent` (isotopy, renumbering and reversal of components) at every stage; the Bing pattern is an explicit pair of flat ellipses in `S¹ × D²`, and the tubular neighbourhood is a smooth zero-framed tube. -/
inductive IsIteratedBingDouble :
    {n : ℕ} → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → Prop
  | hopf : IsIteratedBingDouble hopfSphere
  | double {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)} (c : Fin n) :
      IsIteratedBingDouble L → L.IsBingDouble c L' → IsIteratedBingDouble L'
  | equiv {n : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
      IsIteratedBingDouble L → L.UnorientedEquivalent L' → IsIteratedBingDouble L'

/-- The link `L`, with `k + 1` components, is reached from the Hopf link by `k - 1` successive
Bing doublings of which the first is made along either component of the Hopf link and every later
one along one of the two components created by the doubling just before; `a` and `b` are the
numbers of the two components of `L` created by the last doubling, and for the Hopf link itself
(`k = 1`) they are its two components `0` and `1`.  Nothing is reached for `k = 0`.  For
`k + 2`: some link reached for `k + 1`, with last created components `a` and `b`, has `L` as a
Bing double along `c = a` or `c = b`, and the components created are the one that takes the
number of `c` and the last one. -/
def IsMilnorChain : (k : ℕ) →
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1) → Fin (k + 1) → Fin (k + 1) → Prop
  | 0, _, _, _ => False
  | 1, L, a, b => L = hopfSphere ∧ a = 0 ∧ b = 1
  | k + 2, L', a', b' =>
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1))
      (a b c : Fin (k + 1 + 1)), IsMilnorChain (k + 1) L a b ∧ (c = a ∨ c = b) ∧
        L.IsBingDouble c L' ∧ a' = c.castSucc ∧ b' = Fin.last (k + 1 + 1)

/-- The link `L` of the 3-sphere, with `k + 1` components, is Milnor's link `L_{k+1}`, for
`k ≥ 1`: up to equivalence of unoriented links with unnumbered components, it is obtained from
the Hopf link by `k - 1` Bing doublings in succession, the first along either component of the
Hopf link and every later one along one of the two components created by the doubling just
before.  So `L₂` is the Hopf link, each doubling adds one component, and the links form Milnor's
linear chain.

A Bing doubling replaces a component by its Bing double, the image of the Bing pattern under a
zero-framed tube around that component (`Knot.Link.IsBingDouble`).  Every Milnor link is an
iterated Bing double of the Hopf link (`Knot.Link.IsIteratedBingDouble`).

See more: habiro-claspers p.59
See more: habiro-claspers p.60
Convention: links in the 3-sphere, the unit sphere of `ℝ⁴`; a property of a parametrized link, closed under `Knot.Link.UnorientedEquivalent`, the construction leaving the tube and the doubled component to choice; no link is `L₁`, so the property is false for `k = 0`. -/
def IsMilnorLink (k : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    Prop :=
  ∃ (L₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) (a b : Fin (k + 1)),
    IsMilnorChain k L₀ a b ∧ L₀.UnorientedEquivalent L

end Link

end Knot
