/-
Framings of tubular neighbourhoods of links: the parallel against the meridian in the first
homology of the complement of a component.
-/
import Canon.Knot.Tube
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Framings of tubes

A tube `T : Knot.Tube L` around a link `L` in a 3-manifold `M` singles out, on the boundary torus
of each component, the parallel `t ↦ T i (t, 1)`: a closed curve that runs once along the
component.  Such a curve is a framing of the component.  This file compares the parallel with the
meridian `θ ↦ T i (0, e^{iθ})` in the first homology of the complement of the component, taken as
the abelianisation of the fundamental group.

## Main definitions

* `Knot.Tube.IsZeroFramed T`: the parallel of each component is null-homologous in the complement
  of that component.  For a knot in the 3-sphere the parallel is then the preferred longitude,
  and the surgery along it is the `0`-surgery.
* `Knot.Tube.HasFraming T i k`: the parallel of the `i`-th component is homologous to `k` times
  the meridian in the complement of that component.
-/

open scoped Manifold

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A point of a solid torus of a tube that is not on the core does not lie on the component of
the link inside that solid torus. -/
theorem apply_notMem_range (T : Tube L) (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T i (t, w) ∉ Set.range (L i) := by
  rintro ⟨s, hs⟩
  rw [← T.core i s] at hs
  exact hw (T.injective hs).2.1.symm

/-- The point `T i (0, 1)` of the `i`-th boundary torus of a tube, as a point of the complement
of the `i`-th component: the common base point of the parallel and of the meridian. -/
def framingBase (T : Tube L) (i : Fin n) : ↥(Set.range (L i))ᶜ :=
  ⟨T i (0, 1), T.apply_notMem_range i 0 one_ne_zero⟩

/-- The parallel of the `i`-th component with respect to a tube, as a loop in the complement of
that component: `s ↦ T i (2πs, 1)` for `s` in the unit interval. -/
noncomputable def parallelLoop (T : Tube L) (i : Fin n) :
    Path (T.framingBase i) (T.framingBase i) where
  toFun s := ⟨T i (2 * Real.pi * s, 1), T.apply_notMem_range i _ one_ne_zero⟩
  continuous_toFun :=
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp [framingBase]
  target' := by
    apply Subtype.ext
    have h := T.periodic i 0 1
    simpa [framingBase] using h

/-- The meridian of the `i`-th component with respect to a tube, as a loop in the complement of
that component: `s ↦ T i (0, e^{2πis})` for `s` in the unit interval. -/
noncomputable def meridianLoop (T : Tube L) (i : Fin n) :
    Path (T.framingBase i) (T.framingBase i) where
  toFun s := ⟨T i (0, Complex.exp (2 * Real.pi * s * Complex.I)),
    T.apply_notMem_range i 0 (Complex.exp_ne_zero _)⟩
  continuous_toFun :=
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp [framingBase]
  target' := by
    apply Subtype.ext
    simp [framingBase, Complex.exp_two_pi_mul_I]

/-- The class of the parallel of the `i`-th component in the first homology of the complement of
that component, the abelianisation of its fundamental group at the point `T i (0, 1)`. -/
noncomputable def parallelHomology (T : Tube L) (i : Fin n) :
    Abelianization (FundamentalGroup _ (T.framingBase i)) :=
  Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))

/-- The class of the meridian of the `i`-th component in the first homology of the complement of
that component, the abelianisation of its fundamental group at the point `T i (0, 1)`. -/
noncomputable def meridianHomology (T : Tube L) (i : Fin n) :
    Abelianization (FundamentalGroup _ (T.framingBase i)) :=
  Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i)))

/-- The tube `T` is zero-framed: for each component of the link, the parallel `t ↦ T i (t, 1)`
of the tube is null-homologous in the complement of that component, that is, its class in the
abelianised fundamental group of the complement is trivial.

For a knot in the 3-sphere this says that the parallel is the preferred longitude of the knot,
the curve on the boundary torus that runs once along the knot and is homologically trivial in the
complement; the Dehn surgery that glues the meridian of the new solid torus onto the parallel of
a zero-framed tube is the `0`-surgery on the knot.

See more: clay-rolfsen-ordered-groups p.61
See more: purcell-hyperbolic-knot-theory p.239
See more: ni-null-homotopic-property-r p.1
Convention: the first homology of the complement is the abelianisation of its fundamental group; the ambient space is any 3-manifold, the sources' case being the 3-sphere. -/
def IsZeroFramed (T : Tube L) : Prop :=
  ∀ i, T.parallelHomology i = 1

/-- The parallel of the `i`-th component of the tube `T` is homologous to `k` times the meridian:
in the first homology of the complement of that component, the class of the parallel
`t ↦ T i (t, 1)` is the `k`-th power of the class of the meridian `θ ↦ T i (0, e^{iθ})`; the
homology group is the abelianised fundamental group, written multiplicatively.

The tube is zero-framed when this holds with `k = 0` on every component.  The integer is counted
against the meridian of the tube itself, so it changes sign when the disc coordinate of the tube
is replaced by its complex conjugate. -/
def HasFraming (T : Tube L) (i : Fin n) (k : ℤ) : Prop :=
  T.parallelHomology i = T.meridianHomology i ^ k

end Tube

end Knot
