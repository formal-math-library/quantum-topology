/-
The Dijkgraaf–Witten action of a principal bundle on a closed oriented manifold.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Bordism.FundamentalClass
import Canon.Lemmas.FiniteGauge.ClassifyingMap
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The Dijkgraaf–Witten action

A principal bundle `E → B` with discrete group `Γ` and contractible total space is a universal
bundle: every principal bundle `P` over a compact manifold `X` has an equivariant map
`F : P → E`, and so a map `F̄ : X → B` of the bases.  A class `α` of degree `d + 1` in the
cohomology of `B` with coefficients in `ℝ / ℤ` then gives to each bundle over a closed oriented
manifold `X` of dimension `d + 1` the number `α(F̄_*[X])`.

* `FiniteGauge.PrincipalBundleB.classifyingMap P E`: a classifying map of `P`.
* `FiniteGauge.PrincipalBundleB.dijkgraafWittenAction P E α`: the action.
-/

universe u v w

open CategoryTheory AlgebraicTopology

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ]

/-- A chosen classifying map `F̄` of `P` into the base of a bundle `E` with contractible total
space: a continuous map of the bases covered by a continuous map `F` of the total spaces that
commutes with the group.  Any two such maps are homotopic
(`FiniteGauge.PrincipalBundleB.homotopic_of_classifyingMap`). -/
noncomputable def classifyingMap {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {B : Type w} [TopologicalSpace B] (P : PrincipalBundleB Γ Y) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] :
    {Fbar : C(Y, B) // ∃ F : C(P.TotalSpace, E.TotalSpace),
      (∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q) ∧ ∀ q, E.proj (F q) = Fbar (P.proj q)} :=
  ⟨(P.exists_classifyingMap E).choose, (P.exists_classifyingMap E).choose_spec⟩

/-- The **Dijkgraaf–Witten action** `S_X(P) = α(F̄_*[X])` in `ℝ / ℤ` of a principal `Γ`-bundle
`P` over a closed oriented manifold `X` of dimension `d + 1`, for a universal bundle `E → B` and
a class `α` in `H^{d+1}(B; ℝ / ℤ)`.  A `Γ`-equivariant map `F` from `P` to `E` is chosen; `F̄` is
the map of `X` to `B` that it induces, `[X]` the fundamental class, and the value is the
Kronecker pairing of `α` with the image of `[X]` under `F̄`.  All choices of `F` give the same
value, and so do isomorphic bundles.  The exponentiated form `e^{2πi S_X(P)}` is
`AddCircle.toCircle` of this value.

See more: freed-quinn-finite-gauge-group p.5
See more: freed-quinn-finite-gauge-group p.6
Convention: a universal bundle is one whose total space is contractible, so that `B` is a classifying space; `ℝ / ℤ` is `UnitAddCircle`; the class alone is taken, a representing cocycle entering only when `X` has a boundary; `Γ` is any discrete group, finite in the source. -/
noncomputable def dijkgraafWittenAction {d : ℕ} {X : BordismB.ClosedOrientedManifold (d + 1)}
    (P : PrincipalBundleB Γ X.carrier) {B : Type} [TopologicalSpace B]
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) : UnitAddCircle :=
  singularCohomologyB.kronecker ℤ B UnitAddCircle (d + 1) α
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (P.classifyingMap E).1)).hom X.fundamentalClass)

end PrincipalBundleB

end FiniteGauge
