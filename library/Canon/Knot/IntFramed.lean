/-
Framed links whose framings are integers, and their isotopy.
-/
import Canon.Knot.Sphere
import Canon.Knot.Tube

/-!
# Integer-framed links

In the Kirby calculus and in surgery presentations of 3-manifolds a framed link is a link each of
whose components carries an integer, its framing or self-linking number: the linking number of the
component with the parallel along which the framing pushes it.

## Main definitions

* `Knot.IsSphereOrSpace I M`: the manifold `M` with model `I` is the 3-sphere `S³` or `ℝ³`.
* `Knot.IntFramedLink I M n`: framed links with `n ≥ 0` components in `M`, which is `S³` or `ℝ³`,
  the framings being integers.
* `Knot.IntFramedLink.IsotopicB`: isotopy of framed links, which are neither ordered nor oriented.
* `Knot.IntFramedLink.toSphere`: a framed link in `ℝ³` seen as a framed link in `S³`.
* `Knot.Tube.corePair`: the two-component link formed by a component of a link and its parallel
  with respect to a tube.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The manifold `M`, modelled on `ℝ³` through `I`, is the 3-sphere `S³` or the space `ℝ³`: the
model `I` is the standard one, and `M` with its topology and its charts is the unit sphere of
`ℝ⁴` or the Euclidean space `ℝ³`.  In these two manifolds, and not in an arbitrary 3-manifold, a
framing of a knot is determined up to deformation by an integer, its self-linking number. -/
def IsSphereOrSpace (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (M : Type) [t : TopologicalSpace M] [c : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop :=
  I = (𝓡 3) ∧
    ((⟨M, t, c⟩ :
          (X : Type) × (_ : TopologicalSpace X) × ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) =
        ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, inferInstance, inferInstance⟩ ∨
      (⟨M, t, c⟩ :
          (X : Type) × (_ : TopologicalSpace X) × ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) =
        ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance⟩)

instance : Fact (IsSphereOrSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨rfl, Or.inl rfl⟩

instance : Fact (IsSphereOrSpace (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⟨rfl, Or.inr rfl⟩

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Fact (IsSphereOrSpace I M)]
  {n : ℕ}

/-- A framed link with `n` components in `M`, where `M` is the 3-sphere `S³` or `ℝ³`, with
integer framings: a link together with an integer for each component, the framing (or
self-linking number) of that component.  The integer `framing i` stands for the parallel of the
`i`-th component whose linking number with that component is `framing i`; in `S³` and in `ℝ³`
these integers determine the framing up to deformation.  The number `n` of components may be
zero, and a framing may be any integer, positive, negative or zero.

The structure records the link and the integers only; that the integers are linking numbers of
parallels is expressed by the notions that use framed links, such as tubes adapted to the framing.
The components are labelled and oriented, as for links, and framed links are compared by
`Knot.IntFramedLink.IsotopicB`, which forgets the labels and the orientations.

See more: lyubashenko-invariants-mcg p.51
See more: lyubashenko-invariants-mcg p.52
See more: cdm-vassiliev-book p.32
Convention: the ambient manifold is the 3-sphere or `ℝ³`, where a framing up to deformation is determined by its self-linking number, an integer, which is recorded in place of a normal vector field; the link is smooth. -/
structure IntFramedLink
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Fact (IsSphereOrSpace I M)]
    (n : ℕ) where
  /-- The underlying link. -/
  toLink : Link I M n
  /-- The framing of each component. -/
  framing : Fin n → ℤ

namespace IntFramedLink

/-- Two framed links are isotopic if, after a bijection between their components and a reversal
of the orientation of some components, the underlying links are isotopic and corresponding
components have the same framing.  Framed links are thus taken without an ordering and without
an orientation of their components; isotopic framed links have the same number of components.

See more: lyubashenko-invariants-mcg p.52
See more: habiro-unified-wrt p.34
Convention: components carry neither an ordering nor an orientation, so an isotopy may permute them and reverse some of them, the framings following the components; the relation is stated for framed links with `m` and `n` components and can hold only if `m = n`. -/
def IsotopicB {m : ℕ} (L : IntFramedLink I M m) (L' : IntFramedLink I M n) : Prop :=
  ∃ (e : Fin n ≃ Fin m) (ε : Fin n → Bool),
    ((L.toLink.sublink e.toEmbedding).reorient ε).IsotopicB L'.toLink ∧
      ∀ j, L'.framing j = L.framing (e j)

/-- A framed link in `ℝ³` seen as a framed link in the 3-sphere `S³ = ℝ³ ∪ {∞}`: the underlying
link is carried to the sphere by the inverse stereographic projection (`Knot.Link.toSphere`) and
the framings are kept.

See more: lyubashenko-invariants-mcg p.52
Convention: the framings are kept because the inverse stereographic projection preserves linking numbers, the sphere being oriented as the boundary of the unit ball. -/
noncomputable def toSphere (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n where
  toLink := L.toLink.toSphere
  framing := L.framing

end IntFramedLink

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M n}

/-- The link with two components formed by the `i`-th component of a link and its parallel with
respect to a tube `T`: the component labelled `0` is `t ↦ T i (t, 0)`, the `i`-th component of the
link, and the component labelled `1` is `t ↦ T i (t, 1)`, the parallel `T.parallel i`. -/
def corePair (T : Tube L) (i : Fin n) : Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j t := T i (t, ((j : ℕ) : ℂ))
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
  periodic' _ t := T.periodic i t _
  mfderiv_ne_zero' j t :=
    mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t) (hasDerivAt_const t ((j : ℕ) : ℂ))
      (Or.inl one_ne_zero) (T.mfderiv_injective i _)
  injective' _ _ _ _ h :=
    ⟨Fin.ext (Nat.cast_injective (R := ℂ) (T.injective h).2.1), (T.injective h).2.2⟩

@[simp] theorem corePair_zero (T : Tube L) (i : Fin n) (t : ℝ) : T.corePair i 0 t = L i t := by
  simp [corePair, ← T.core i t]

@[simp] theorem corePair_one (T : Tube L) (i : Fin n) (t : ℝ) :
    T.corePair i 1 t = T.parallel i 0 t := by
  simp [corePair, parallel]

end Tube

end Knot
