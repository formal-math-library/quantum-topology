/-
Milnor's μ-invariants of a link in the 3-sphere.
-/
import Canon.Knot.PeripheralPair
import Canon.GroupTheory.MagnusExpansion
import Mathlib.Algebra.Group.Opposite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Milnor's μ-invariants

Let `L` be a link with `m + 1` components in the 3-sphere and `L'` the link of its first `m`
components.  The last component is a loop in the complement of `L'`; after the choice of a base
point, of a meridian of each component of `L'` and of a path from the base point to the last
component, it is, modulo any term of the lower central series of the group `G` of `L'`, a word
in the meridians.  The coefficients of the Magnus expansion of such a word are Milnor's numbers
of `L`.  They depend on the choices in general, so the notion is a relation between a link, a
sequence of indices and an integer.

## Main definitions

* `Knot.Link.initSublink`, `Knot.Link.lastPoint`, `Knot.Link.lastLoop`: helpers, the link of the
  first components and the last component as a loop in its complement.
* `Knot.Link.IsMilnorNumber L I μ`: the integer `μ` is a value of Milnor's invariant of `L` with
  the indices `I`, followed by the index of the last component.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m : ℕ}

/-- The link `L'` of the first `m` components of a link `L` with `m + 1` components, numbered as
in `L`. -/
noncomputable def initSublink (L : Link (𝓡 3) M (m + 1)) : Link (𝓡 3) M m :=
  L.sublink Fin.castSuccEmb

/-- The point of the last component of `L` at the parameter `t`, as a point of the complement of
the link `L'` of the other components. -/
noncomputable def lastPoint (L : Link (𝓡 3) M (m + 1)) (t : ℝ) : L.initSublink.complement :=
  ⟨L (Fin.last m) t, (L.initSublink.mem_complement _).2 fun i _ h =>
    (Fin.castSucc_lt_last i).ne (L.injective h).1⟩

/-- The last component of `L`, run once in its direction from its point of parameter `t`, as a
loop in the complement of the link `L'` of the other components. -/
noncomputable def lastLoop (L : Link (𝓡 3) M (m + 1)) (t : ℝ) :
    Path (L.lastPoint t) (L.lastPoint t) where
  toFun s := L.lastPoint (t + 2 * Real.pi * s)
  continuous_toFun :=
    Continuous.subtype_mk ((L.contMDiff (Fin.last m)).continuous.comp (by fun_prop)) _
  source' := by simp
  target' := Subtype.ext (by simpa [lastPoint] using L.periodic (Fin.last m) t)

/-- Milnor's μ-invariant of a link in the 3-sphere, as a relation: `L.IsMilnorNumber I μ` says
that the integer `μ` is a value of `μ_{i₁ … i_k, n}(L)`, where `L = L₁ ∪ ⋯ ∪ L_n` has
`n = m + 1` components, `I = [i₁, …, i_k]` is a sequence of indices of the first `m` components
and `n` stands for the last one.  Let `L'` be the link of the first `m` components and `G` the
fundamental group of its complement at a base point `x₀`, with lower central series `G₁ = G`,
`G_{q+1} = [G, G_q]`.  Choose a meridian `mer i` in `G` of each component of `L'`, and let
`φ` be the map from the free group on `x₁, …, x_m` to `G` that reads a word from left to right:
it sends `x_i` to `mer i` and a product `u v` to the loop that runs along `φ u` and then along
`φ v`, so it is the homomorphism for the product of loops of the source, and a homomorphism to
the opposite of Mathlib's group.
Choose a path `γ` in the complement of `L'` from a point of the last component to `x₀`; it turns
the last component into an element `ℓ` of `G`.  Choose `q > k` and a word `w` with
`φ w ≡ ℓ` modulo `G_q`.  Then `μ` is the coefficient of the monomial `X_{i₁} ⋯ X_{i_k}` in the
Magnus expansion of `w`, the series got from `w` by the substitution `x_i = 1 + X_i`.  The
sequence `I` is not empty.  The number depends on the choices in general; the relation holds
for every value that some choice gives.

See more: ohtsuki-problems-invariants p.36
See more: ohtsuki-problems-invariants p.37
Convention: the components are numbered from 0, so that `L'` has the components `0, …, m - 1` and the last component is the component `m`; the lower central series of Mathlib starts with the index 0, so that the source's `G_q` is its term of index `q - 1`; meridians are those of `Knot.Link.IsMeridian`, with linking number `+1`; in the source a product of loops runs along its left factor first, while in Mathlib's fundamental group `g * h` runs along `h` first, so the word is evaluated in the opposite group; a knot (`m = 0`) has no index and no number. -/
def IsMilnorNumber (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    (I : List (Fin m)) (μ : ℤ) : Prop :=
  ∃ (x₀ : L.initSublink.complement)
    (mer : Fin m → FundamentalGroup L.initSublink.complement x₀)
    (t : ℝ) (γ : Path (L.lastPoint t) x₀) (q : ℕ) (w : FreeGroup (Fin m)),
    (∀ i, L.initSublink.IsMeridian i (mer i)) ∧ 1 ≤ I.length ∧ I.length < q ∧
    (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop⁻¹ *
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))) ∈
      (⊤ : Subgroup (FundamentalGroup L.initSublink.complement x₀)).lowerCentralSeries
        (q - 1) ∧
    (FreeAlgebra.basisFreeMonoid ℤ (Fin m)).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin m)) I.length
          (FreeGroup.magnus ℤ (Fin m) w : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))))
        (FreeMonoid.ofList I) = μ

end Link

end Knot
