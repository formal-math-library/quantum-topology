/-
The moduli space of semistable bundles with trivial determinant and its torsion points.
-/
import Canon.ClassicalLanglands.BunDeterminant
import Canon.ClassicalLanglands.BunSemistable
import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.Comodule.Dual
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Canon.StatementNotions.ModuliSpace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The moduli space of semistable bundles with trivial determinant

On a smooth projective complex curve `Σ` the semistable bundles of rank `N` with trivial determinant
have a moduli space `M_Σ`, which carries the determinant line bundle `L`. Line bundles whose `N`-th
power is trivial, the `N`-torsion points of the Jacobian, act on `M_Σ` by tensoring, and a central
extension of the group of these points acts on the sections of the powers of `L`.

## Main definitions

* `AlgebraicGeometry.Scheme.SemistableModuli X N`: the moduli space with its determinant line
  bundle.
* `AlgebraicGeometry.Scheme.SemistableModuli.IsTensor`: tensoring with a line bundle.
* `AlgebraicGeometry.Scheme.ThetaGroupAction`: the action of the central extension on sections.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits HopfAlgebra ClassicalLanglands StatementNotions
open AlgebraicGeometry

namespace ComplementaryLemmas

/-- The standard representation `ℂ^N` of the group `SL_N`. -/
def specialLinearStandard (N : ℕ) : FDComod ℂ (SpecialLinearFunctions ℂ N) :=
  FDComod.ofMatrix (SpecialLinearFunctions.entry ℂ N)
    ⟨SpecialLinearFunctions.comulAlg_entry ℂ N, fun i j =>
      (SpecialLinearFunctions.counitAlg_entry ℂ N i j).trans (Matrix.one_apply ..)⟩

/-- The families of semistable bundles of rank `N` with trivial determinant on `X`, as families of
`SL_N`-bundles. -/
abbrev semistableFamilies (X : Over (Spec (.of ℂ))) (N : ℕ) :
    ObjectProperty (Bun X ((Spec (.of (SpecialLinearFunctions ℂ N))).asOver (Spec (.of ℂ)))) :=
  Bun.IsSemistable

end ComplementaryLemmas

open ComplementaryLemmas

namespace AlgebraicGeometry.Scheme

/-- The **moduli space** `M_Σ` of semistable bundles of rank `N` with trivial determinant on a
smooth projective complex curve `Σ = X`, with its **determinant line bundle** `L`.

See more: ohtsuki-problems-invariants p.124
Convention: a bundle with trivial determinant is given as an `SL_N`-bundle, so with a trivialisation of its determinant; this does not change isomorphism classes. The determinant line bundle is the one whose inverse image on the base of a family of bundles `E` is inverse to `det RΓ(E)`. -/
structure SemistableModuli (X : Over (Spec (.of ℂ))) [IsSmoothProjectiveCurve X.hom] (N : ℕ) where
  /-- The scheme `M_Σ`, with the map to it from the base of every family of bundles. -/
  space : Cocone ((semistableFamilies X N).ι ⋙ Bun.toBase)
  /-- It is the moduli space of semistable bundles. -/
  isModuliSpace : IsModuliSpace space
  /-- The determinant line bundle `L`. -/
  L : space.pt.left.LineBundle
  /-- On families of bundles, `L` is inverse to the determinant of cohomology. -/
  isDeterminant : Nonempty ((StackModule.ofScheme space.ι.app space.w L.1).tensor
    ((Bun.detCohomologyModule (specialLinearStandard N)
      (Modules.structureModule X.left)).pullback (semistableFamilies X N).ι) ≅
        StackModule.const _ (Modules.structureModule (Spec (.of ℂ))))

variable {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {N : ℕ}

namespace SemistableModuli

variable (S : SemistableModuli X N)

/-- The endomorphism `t` of the moduli space `M_Σ` is **tensoring** with the line bundle `ξ` on the
curve: if one family of bundles arises from another over the same base by tensoring its members with
`ξ`, then `t` takes the points of the latter to those of the former. The determinant of `E ⊗ ξ` is
trivial only if the `N`-th power of `ξ` is. -/
def IsTensor (ξ : X.left.LineBundle) (t : S.space.pt ⟶ S.space.pt) : Prop :=
  ∀ (T : Over (Spec (.of ℂ))) (P P' : SchemeTorsor _ (X ⊗ T)) (hP : semistableFamilies X N ⟨T, P⟩)
    (hP' : semistableFamilies X N ⟨T, P'⟩),
    Nonempty (P'.associatedBundle (specialLinearStandard N) ≅
      Bun.twistedBundle (specialLinearStandard N) ξ.1 ⟨T, P⟩) →
      S.space.ι.app ⟨⟨T, P'⟩, hP'⟩ = S.space.ι.app ⟨⟨T, P⟩, hP⟩ ≫ t

/-- The space `H⁰(M_Σ, L^⊗k)` of sections of the `k`-th power of the determinant line bundle. -/
abbrev sections (k : ℕ) : Type :=
  Γ(Modules.tensorPower S.L.1 k, ⊤)

end SemistableModuli

/-- An **action of a central extension** `E(Σ)` of the group `J^(N)(Σ)` of `N`-torsion points of the
Jacobian on the space `H⁰(M_Σ, L^⊗k)`. A torsion point, given as a line bundle, acts on `M_Σ` by
tensoring with it, and an element of `E(Σ)` over it acts on sections through a lift of this
automorphism to `L^⊗k`.

See more: ohtsuki-problems-invariants p.125
Convention: the torsion points are the line bundles on the curve with trivial `N`-th power, up to isomorphism. The source takes a finite group `E(Σ)`; here it may be any central extension that acts in this way, such as the group of all lifts. -/
structure ThetaGroupAction (S : SemistableModuli X N) (k : ℕ) where
  /-- The group `E(Σ)`. -/
  E : Type
  /-- The group law of `E(Σ)`. -/
  [group : Group E]
  /-- The torsion point beneath an element of `E(Σ)`, as a line bundle on the curve. -/
  point : E → X.left.LineBundle
  /-- The product lies over the tensor product. -/
  point_mul (a b : E) : Nonempty ((point (a * b)).1 ≅ Modules.tensorObj (point a).1 (point b).1)
  /-- The torsion points are those line bundles whose `N`-th power is trivial. -/
  exists_point_iff (ξ : X.left.LineBundle) : (∃ a, Nonempty (point a ≅ ξ)) ↔
    Nonempty (Modules.tensorPower ξ.1 N ≅ Modules.structureModule X.left)
  /-- The extension is central. -/
  central (a : E) :
    Nonempty ((point a).1 ≅ Modules.structureModule X.left) → a ∈ Subgroup.center E
  /-- The action on sections. -/
  act : E →* AddMonoid.End (S.sections k)
  /-- An element acts through a lift of the tensoring with its line bundle. -/
  act_eq (a : E) : ∃ t : S.space.pt ≅ S.space.pt, S.IsTensor (point a) t.hom ∧
    ∃ ψ : (Modules.pushforward t.hom.left).obj (Modules.tensorPower S.L.1 k) ≅
      Modules.tensorPower S.L.1 k, ∀ s, act a s = ψ.hom.app ⊤ s

attribute [instance] ThetaGroupAction.group

end AlgebraicGeometry.Scheme
