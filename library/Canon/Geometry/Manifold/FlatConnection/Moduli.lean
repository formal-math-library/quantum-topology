import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Representations of surface groups and their tangent cocycles

The representations of a surface group, and of the group of a surface with one hole, as assignments
of group elements to the letters `aᵢ` and `bᵢ`, the cocycles of such a representation as their
values on the letters, and a bilinear form on these values.
-/

open CategoryTheory MulOpposite
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FlatConnection

variable {g : ℕ} {G : Type*} [Group G]

/-- The assignments of group elements to the letters that send the word `w` to an element of the
conjugacy class `c`, with the action of the group by conjugation. -/
def wordVariety {X : Type*} (w : FreeGroup X) (c : ConjClasses G) :
    SubMulAction (ConjAct G) (X → G) where
  carrier := {ρ | ConjClasses.mk (FreeGroup.lift ρ w) = c}
  smul_mem' k ρ hρ := by
    change ConjClasses.mk _ = c
    rw [← FreeGroup.lift_unique (f := k • ρ)
      ((MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp (FreeGroup.lift ρ))
      (fun x => by
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
          Function.comp_apply, FreeGroup.lift_apply_of, MulAut.conj_apply, Pi.smul_apply,
          ConjAct.smul_def]), ← hρ, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_iff.2 ⟨ConjAct.ofConjAct k, rfl⟩).symm

/-- The word `∏ᵢ aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹` in the letters `aᵢ = (i, 0)` and `bᵢ = (i, 1)`, the one relator of
the fundamental group of a closed oriented surface of genus `g`
(`FlatConnection.nonempty_fundamentalGroup_mulEquiv`). -/
def surfaceWord (g : ℕ) : List ((Fin g × Fin 2) × Bool) :=
  (List.finRange g).flatMap fun i =>
    [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]

variable (g G)

/-- The assignments of group elements to the letters `aᵢ` and `bᵢ` for which the product of
commutators lies in the conjugacy class `c`, up to conjugation. -/
abbrev PrescribedHolonomyModuli (c : ConjClasses G) : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (wordVariety (FreeGroup.mk (surfaceWord g)) c)

variable {g G} {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The value of a cocycle with the values `v` on the letters at the letter `x` or its inverse:
`v x` at `x`, and `-A (ρ x)⁻¹ (v x)` at the inverse. -/
def letterCocycle (A : Representation k G V) (ρ : Fin g × Fin 2 → G)
    (y : (Fin g × Fin 2) × Bool) : (Fin g × Fin 2 → V) →ₗ[k] V :=
  if y.2 then LinearMap.proj y.1 else -(A (ρ y.1)⁻¹ ∘ₗ LinearMap.proj y.1)

/-- The contribution of the letter with number `l` to the value of a cocycle at the surface word:
its own value, moved by the product of the letters before it. -/
def termCocycle (A : Representation k G V) (ρ : Fin g × Fin 2 → G)
    (l : Fin (surfaceWord g).length) : (Fin g × Fin 2 → V) →ₗ[k] V :=
  A (FreeGroup.lift ρ (FreeGroup.mk ((surfaceWord g).take l))) ∘ₗ
    letterCocycle A ρ ((surfaceWord g).get l)

/-- The values on the letters for which the value at the surface word is zero. -/
def tangentCocycles (A : Representation k G V) (ρ : Fin g × Fin 2 → G) :
    Submodule k (Fin g × Fin 2 → V) :=
  LinearMap.ker (∑ l, termCocycle A ρ l)

/-- The bilinear form on the values on the letters that is the sum of `B` over all pairs of
contributions to the surface word, the earlier one in the first place, and of `B` over all letters.
-/
def goldmanForm (A : Representation k G V) (B : LinearMap.BilinForm k V) (ρ : Fin g × Fin 2 → G) :
    LinearMap.BilinForm k (Fin g × Fin 2 → V) :=
  (∑ l, ∑ m ∈ Finset.Iio l, B.compl₁₂ (termCocycle A ρ m) (termCocycle A ρ l)) +
    ∑ x, B.compl₁₂ (LinearMap.proj x) (LinearMap.proj x)

end FlatConnection

variable (EG : Type*) [NormedAddCommGroup EG] [NormedSpace ℂ EG]
  (GC : Type*) [Group GC] [TopologicalSpace GC] [ChartedSpace EG GC]
  (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A holomorphic principal bundle over the complex curve `S` whose structure group is the
complex Lie group `GC`: a principal bundle with a complex manifold structure on the total space for
which, near each point of the base, some equivariant local trivialisation is biholomorphic.

See more: teleman-five-lectures-tft p.12
Convention: holomorphic means complex analytic; any complex Lie group and any complex curve, the case of the source being the complexification of a compact simple group over a compact connected curve; the group acts on the right. -/
structure HolomorphicPrincipalBundle [LieGroup 𝓘(ℂ, EG) ω GC] [IsManifold 𝓘(ℂ) ω S]
    extends PrincipalBundle.{u} GC S where
  /-- The charts of the total space. -/
  [chartedSpace : ChartedSpace (ℂ × EG) E]
  /-- The total space is a complex manifold. -/
  [isManifold : IsManifold 𝓘(ℂ, ℂ × EG) ω E]
  /-- Near every point of the base some equivariant trivialisation is holomorphic with holomorphic
  inverse. -/
  exists_holomorphic_trivialization : ∀ s : S, ∃ e : Bundle.Trivialization GC proj,
    s ∈ e.baseSet ∧
    (∀ p ∈ e.source, ∀ a : GC, (e (op a • p)).2 = (e p).2 * a) ∧
    ContMDiffOn 𝓘(ℂ, ℂ × EG) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω e e.source ∧
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, EG)) 𝓘(ℂ, ℂ × EG) ω e.toOpenPartialHomeomorph.symm e.target

variable [LieGroup 𝓘(ℂ, EG) ω GC] [IsManifold 𝓘(ℂ) ω S]

/-- The charts of the total space of a holomorphic principal bundle. -/
instance HolomorphicPrincipalBundle.instChartedSpace (P : HolomorphicPrincipalBundle EG GC S) :
    ChartedSpace (ℂ × EG) P.E :=
  P.chartedSpace

/-- The total space of a holomorphic principal bundle is a complex manifold. -/
instance HolomorphicPrincipalBundle.instIsManifold (P : HolomorphicPrincipalBundle EG GC S) :
    IsManifold 𝓘(ℂ, ℂ × EG) ω P.E :=
  P.isManifold

instance HolomorphicPrincipalBundle.category : Category (HolomorphicPrincipalBundle EG GC S) where
  Hom P Q := {f : P.toPrincipalBundle ⟶ Q.toPrincipalBundle //
    ContMDiff 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, ℂ × EG) ω (PrincipalBundle.Hom.toFun f)}
  id P := ⟨𝟙 P.toPrincipalBundle, contMDiff_id⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.comp f.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
