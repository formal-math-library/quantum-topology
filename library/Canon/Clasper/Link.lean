/-
Links of a given pattern in a manifold with boundary, after Habiro, Claspers and finite type
invariants of links, §1.1.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Links with arc components in a manifold with boundary

In the theory of claspers a link in a 3-manifold `M` is allowed to have, besides its closed
components, arc components whose end points lie on the boundary of `M`; string links and tangles
in a ball are links in this sense.  The source manifold (some arcs and some circles) together
with the position of the end points is the pattern of the link, and links are always compared
within one pattern.

## Main definitions

* `Clasper.Link I M P c`: links in `M` of the pattern formed by `a` intervals and `c` circles
  and by the map `P : Fin a × Bool → M`, which places the end points of the intervals.  The
  circle components form a link `γ.toLink : Knot.Link I M c` in the sense of `Canon.Knot.Basic`.
* `Clasper.Link.carrier`: the image of a link.
* `Clasper.Link.endPoint`: the end points of the arcs, which are the points `P e`.
* `Clasper.Link.Equivalent`: ambient isotopy relative to the end points.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- A link of the pattern `(a, c, P)` in the manifold `M` (modelled on `I`, possibly with
boundary): a proper smooth embedding into `M` of the disjoint union of `a` copies of the interval
`[0, 1]` and of `c` circles which restricts on the `2a` boundary points to the map `P`, where
`P (j, false)` is the place of the initial point and `P (j, true)` the place of the final point
of the `j`-th interval.

The circles form a link `toLink` in the sense of `Knot.Link`, with components the `2π`-periodic
curves `toFun j : ℝ → M`.  The `j`-th arc is the map `arc j` of the interval `[0, 1]`, a manifold
with boundary, oriented from `arc j 0 = P (j, false)` to `arc j 1 = P (j, true)`.  The arcs are
smooth with nowhere vanishing differential, distinct points of the arcs have distinct images,
and no point of an arc lies on a circle.  The embedding is proper: a point of an arc lies on the
boundary of `M` exactly when it is an end point, the circles lie in the interior of `M`, and at
its end points an arc is not tangent to the boundary: some smooth function on `M` that vanishes
on the boundary has a non-zero derivative along the arc there.

See more: habiro-claspers p.6
Convention: the compact oriented 1-manifold is given by numbers `a` of intervals and `c` of circles; `P` is any map, and links of the pattern exist only if it embeds the end points into the boundary of `M`; a proper embedding meets the boundary only in the end points of the arcs, transversally. -/
structure Link (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    {a : ℕ} (P : Fin a × Bool → M) (c : ℕ) extends Knot.Link I M c where
  /-- The `i`-th arc component, a map of the interval `[0, 1]`. -/
  arc : Fin a → Set.Icc (0 : ℝ) 1 → M
  /-- The `i`-th arc starts at the point `P (i, false)` of the pattern. -/
  arc_zero' : ∀ i, arc i (0 : unitInterval) = P (i, false)
  /-- The `i`-th arc ends at the point `P (i, true)` of the pattern. -/
  arc_one' : ∀ i, arc i (1 : unitInterval) = P (i, true)
  /-- Each arc is a smooth map of the interval. -/
  arc_contMDiff' : ∀ i, ContMDiff (𝓡∂ 1) I ∞ (arc i)
  /-- The differential of each arc vanishes nowhere. -/
  arc_mfderiv_ne_zero' : ∀ i t, mfderiv (𝓡∂ 1) I (arc i) t ≠ 0
  /-- Distinct points of the arcs have distinct images. -/
  arc_injective' : ∀ i i' t t', arc i t = arc i' t' → i = i' ∧ t = t'
  /-- No point of an arc lies on a circle component. -/
  arc_ne_circle' : ∀ i t j s, arc i t ≠ toFun j s
  /-- A point of an arc lies on the boundary of `M` exactly when it is an end point. -/
  arc_mem_boundary_iff' : ∀ i t, arc i t ∈ I.boundary M ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1
  /-- At its end points an arc is not tangent to the boundary of `M`: some smooth function that
  vanishes on the boundary has a non-zero derivative along the arc there. -/
  arc_transverse' : ∀ i (t : Set.Icc (0 : ℝ) 1), ((t : ℝ) = 0 ∨ (t : ℝ) = 1) →
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ I.boundary M, f x = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (arc i s)) t ≠ 0
  /-- The circle components lie in the interior of `M`. -/
  circle_mem_interior' : ∀ j s, toFun j s ∈ I.interior M

namespace Link

/-- Two links with the same arcs and the same circle components are equal. -/
@[ext] theorem ext {γ γ' : Link I M P c} (harc : ∀ i t, γ.arc i t = γ'.arc i t)
    (hcircle : ∀ j s, γ.toFun j s = γ'.toFun j s) : γ = γ' := by
  obtain ⟨L, arc⟩ := γ
  obtain ⟨L', arc'⟩ := γ'
  obtain rfl : L = L' := Knot.Link.ext hcircle
  obtain rfl : arc = arc' := by
    funext i t
    exact harc i t
  rfl

/-- The `i`-th arc of a link starts at the point `P (i, false)` of its pattern. -/
theorem arc_zero (γ : Link I M P c) (i : Fin a) : γ.arc i (0 : unitInterval) = P (i, false) :=
  γ.arc_zero' i

/-- The `i`-th arc of a link ends at the point `P (i, true)` of its pattern. -/
theorem arc_one (γ : Link I M P c) (i : Fin a) : γ.arc i (1 : unitInterval) = P (i, true) :=
  γ.arc_one' i

/-- Each arc of a link is a smooth map of the interval `[0, 1]`. -/
theorem arc_contMDiff (γ : Link I M P c) (i : Fin a) : ContMDiff (𝓡∂ 1) I ∞ (γ.arc i) :=
  γ.arc_contMDiff' i

/-- The differential of an arc of a link vanishes nowhere. -/
theorem arc_mfderiv_ne_zero (γ : Link I M P c) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) I (γ.arc i) t ≠ 0 := γ.arc_mfderiv_ne_zero' i t

/-- Two parameters of arcs with the same image are the same point of the same arc. -/
theorem arc_injective (γ : Link I M P c) {i i' : Fin a} {t t' : Set.Icc (0 : ℝ) 1}
    (h : γ.arc i t = γ.arc i' t') : i = i' ∧ t = t' := γ.arc_injective' i i' t t' h

/-- No point of an arc of a link lies on a circle component. -/
theorem arc_ne_circle (γ : Link I M P c) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) (j : Fin c)
    (s : ℝ) : γ.arc i t ≠ γ.toFun j s := γ.arc_ne_circle' i t j s

/-- A point of an arc of a link lies on the boundary of the manifold exactly when it is one of
the two end points of the arc. -/
theorem arc_mem_boundary_iff (γ : Link I M P c) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    γ.arc i t ∈ I.boundary M ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := γ.arc_mem_boundary_iff' i t

/-- The circle components of a link lie in the interior of the manifold. -/
theorem circle_mem_interior (γ : Link I M P c) (j : Fin c) (s : ℝ) :
    γ.toFun j s ∈ I.interior M := γ.circle_mem_interior' j s

/-- The image of a link: the union of the images of its arcs and of its circle components. -/
def carrier (γ : Link I M P c) : Set M := (⋃ i, Set.range (γ.arc i)) ∪ γ.toLink.carrier

/-- The end points of the arcs of a link: `(i, false)` stands for the initial point `arc i 0`
and `(i, true)` for the final point `arc i 1` of the `i`-th arc.  These are the points of the
pattern, see `Clasper.Link.endPoint_eq`. -/
def endPoint (γ : Link I M P c) (e : Fin a × Bool) : M :=
  γ.arc e.1 (if e.2 then (1 : unitInterval) else (0 : unitInterval))

/-- The end points of the arcs of a link are the points of its pattern. -/
@[simp]
theorem endPoint_eq (γ : Link I M P c) (e : Fin a × Bool) : γ.endPoint e = P e := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact γ.arc_zero i
  · exact γ.arc_one i

/-- Two links of the same pattern are equivalent if an ambient isotopy relative to the end
points carries the first onto the second, component by component and with the orientations.  In
full: there are diffeomorphisms `ψ t` of `M`, depending smoothly on the real parameter `t`
jointly with the point of `M`, such that `ψ 0` is the identity, every `ψ t` fixes the points
`P e` of the pattern, which are the end points of the arcs, and `ψ 1` maps each arc and each
circle component of `γ` onto the corresponding component of `γ'` up to an orientation-preserving
change of parameter (a diffeomorphism of `[0, 1]` fixing `0`, respectively a diffeomorphism of
the line commuting with the translation by `2π`).

See more: habiro-claspers p.6
Convention: the parameter of the isotopy runs over the whole real line, the two links being compared at the times `0` and `1`; components keep their labels and orientations. -/
def Equivalent (γ γ' : Link I M P c) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl I M ∞ ∧
    (∀ t e, ψ t (P e) = P e) ∧
    (∀ i, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, γ'.arc i t = ψ 1 (γ.arc i (φ t))) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, γ'.toFun j s = ψ 1 (γ.toFun j (φ s))

end Link

end Clasper
