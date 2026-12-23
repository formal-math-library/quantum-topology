/-
Surgery along framed solid tori in a space with parametrised boundary, rel boundary.
-/
import Canon.Clasper.FramedSurgery

/-!
# Surgery rel boundary

A cobordism is a space `M` with a parametrisation `m : X → M` of its boundary.  Surgery along
framed solid tori in the interior of `M` removes the cores and glues in new solid tori, so that
the parallels become meridians; the result keeps the parametrisation of the boundary.  The
cobordisms are topological, so the regluing is stated with continuous maps: it is the topological
form of `Clasper.IsTubeRegluing`.

## Main definitions

* `FiniteTypeFoundations.IsOpenSolidTori κ`: the maps `κ x` embed disjoint open solid tori.
* `FiniteTypeFoundations.IsTopologicalRegluing κ φ ν`: the maps `φ` and `ν` present a space as
  the space with the solid tori `κ` reglued.
* `FiniteTypeFoundations.IsSurgeryRelBoundary κ m m'`: the space parametrised by `m'` is a result
  of surgery along `κ` on the space parametrised by `m`.
-/

open Set Metric

noncomputable section

namespace FiniteTypeFoundations

variable {ι X M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The maps `κ x : ℝ × ℂ → M` **embed disjoint open solid tori**: each is continuous and open
on `‖w‖ < 1`, and two points there have the same image exactly when they belong to the same
solid torus, have the same disc coordinate, and their angles agree modulo `2π`. -/
def IsOpenSolidTori (κ : ι → ℝ × ℂ → M) : Prop :=
  (∀ x, ContinuousOn (κ x) (univ ×ˢ ball (0 : ℂ) 1) ∧
      IsOpenMap ((univ ×ˢ ball (0 : ℂ) 1).domRestrict (κ x))) ∧
    ∀ x x', ∀ q ∈ univ ×ˢ ball (0 : ℂ) 1, ∀ q' ∈ univ ×ˢ ball (0 : ℂ) 1,
      κ x q = κ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)

/-- The map `φ : M → M'` and the maps `ν x : ℝ × ℂ → M'` present `M'` as the space `M` with the
solid tori `κ x` cut out along their cores and glued back with the angles exchanged:

* on the complement of the cores, `φ` is an open embedding;
* the `ν x` embed disjoint open solid tori;
* the new cores are outside the image of the complement, and this image with the new solid tori
  covers `M'`;
* `φ (κ x (t, r e^{iθ})) = ν x (-θ, r e^{it})` for `0 < r < 1`.

The values of `φ` on the cores play no role. -/
def IsTopologicalRegluing (κ : ι → ℝ × ℂ → M) (φ : M → M') (ν : ι → ℝ × ℂ → M') : Prop :=
  Topology.IsOpenEmbedding ((Clasper.GraphClasper.tubeCores κ)ᶜ.domRestrict φ) ∧
    IsOpenSolidTori ν ∧
    (∀ x (s : ℝ), ν x (s, 0) ∉ φ '' (Clasper.GraphClasper.tubeCores κ)ᶜ) ∧
    (φ '' (Clasper.GraphClasper.tubeCores κ)ᶜ ∪ ⋃ x, ν x '' (univ ×ˢ ball (0 : ℂ) 1)) = univ ∧
    ∀ (x : ι) (t θ r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      φ (κ x (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ν x (-θ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

/-- **Surgery rel boundary.**  The space `M'`, with the parametrisation `m' : X → M'` of its
boundary, is a result of surgery on `M`, parametrised by `m : X → M`, along the framed link
given by the disjoint open solid tori `κ x`: the parametrised boundary misses the link, that is,
the cores, and some maps `φ` and `ν` present `M'` as `M` with these solid tori reglued so that the
parallels become meridians, `φ` carrying `m` to `m'`.

See more: gompf-scharlemann-thompson-property-2r p.3 ; habiro-claspers p.8
Convention: a relation, not a construction; topological, so a framed component is an embedded open solid torus, its core the knot and its parallels the framing; `M'` has the topology of the glued space, both pieces being open in it; `m` and `m'` are carried along, as the surgery is in the interior. -/
def IsSurgeryRelBoundary (κ : ι → ℝ × ℂ → M) (m : X → M) (m' : X → M') : Prop :=
  IsOpenSolidTori κ ∧ (∀ x, m x ∉ Clasper.GraphClasper.tubeCores κ) ∧
    ∃ (φ : M → M') (ν : ι → ℝ × ℂ → M'),
      IsTopologicalRegluing κ φ ν ∧ ∀ x, φ (m x) = m' x

end FiniteTypeFoundations
