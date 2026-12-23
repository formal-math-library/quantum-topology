import Canon.AlgebraicTopology.TQFT.PushPull.RiemannianBordism
import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Canon.AlgebraicTopology.TQFT.Reflection.Wick
import Mathlib.Algebra.Torsor.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.Connected.PathConnected

open scoped TensorProduct

noncomputable section

universe u v w

/-- The phases of a family of quantum systems. Let `X` be the moduli space of quantum systems with
fixed discrete invariants, and let `S ⊆ X` be the singular locus. The phases are the path
components of `X ∖ S`.
A system in `S` has no phase. With no transitions (`S = ∅`), the phases are the path components
of `X`. With `S = X`, there are no phases.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §1, unnumbered
(p. 3).
Catalogue: qt-def-phase-of-a-quantum-system. -/
def QuantumPhase (X : Type u) [TopologicalSpace X] (S : Set X) : Type u :=
  ZerothHomotopy ↥Sᶜ

/-- Wick rotation data on the translations `V` of Minkowski spacetime: a symmetric bilinear form
`⟨-, -⟩` and the timelike line `U` to be rotated (`⟨u, u⟩ > 0` for `u ∈ U`, `u ≠ 0`), whose
orthogonal complement `U^⊥` is negative definite. Then `V = U ⊕ U^⊥` and `⟨-, -⟩` has signature
`(1, n - 1)`; every form of that signature with a timelike line arises so.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
structure WickRotationData (V : Type v) [AddCommGroup V] [Module ℝ V] where
  /-- The Lorentzian inner product `⟨-, -⟩`. -/
  form : LinearMap.BilinForm ℝ V
  isSymm : form.IsSymm
  /-- The timelike line `U` rotated to imaginary time. -/
  timeLine : Submodule ℝ V
  finrank_timeLine : Module.finrank ℝ timeLine = 1
  form_pos : ∀ u ∈ timeLine, u ≠ 0 → 0 < form u u
  form_neg : ∀ x ∈ form.orthogonal timeLine, x ≠ 0 → form x x < 0

namespace WickRotationData

variable {V : Type v} [AddCommGroup V] [Module ℝ V] (W : WickRotationData V)

/-- The Euclidean translation group `V_E = √-1·U ⊕ U^⊥`: the real subspace of the
complexification `V_ℂ = ℂ ⊗[ℝ] V` of the vectors `1 ⊗ x + i ⊗ u`, `x ∈ U^⊥`, `u ∈ U`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
def euclideanTranslations : Submodule ℝ (ℂ ⊗[ℝ] V) :=
  LinearMap.range (((TensorProduct.mk ℝ ℂ V 1) ∘ₗ (W.form.orthogonal W.timeLine).subtype).coprod
    ((TensorProduct.mk ℝ ℂ V Complex.I) ∘ₗ W.timeLine.subtype))

/-- The Euclidean inner product on `V_E`: minus the real part of the complex-bilinear extension
`⟨-, -⟩_ℂ` of the Minkowski form, `⟨1 ⊗ x + i ⊗ u, 1 ⊗ x + i ⊗ u⟩_E = ⟨u, u⟩ - ⟨x, x⟩`. (The sign
turns the negative definite `⟨-, -⟩_ℂ|_{V_E}` of signature `(1, n - 1)` into a positive one.)
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
def euclideanForm : LinearMap.BilinForm ℝ W.euclideanTranslations :=
  (((W.form.baseChange ℂ).restrictScalars₁₂ ℝ ℝ).compr₂ (-Complex.reLm)).compl₁₂
    W.euclideanTranslations.subtype W.euclideanTranslations.subtype

end WickRotationData

/-- Complexified Minkowski spacetime `M_ℂ = M ×_V V_ℂ` of an affine space `M` over `V`: the
quotient of `M × (ℂ ⊗[ℝ] V)` by the translations of `V`, `(v + p, z) ~ (p, z + 1 ⊗ v)`, i.e.
`(p, z) ~ (p', z')` when `z' = z + 1 ⊗ (p - p')`; the class of `(p, z)` is the point `p + z`, and
`M` sits inside as the classes `(p, 0)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
def ComplexifiedSpacetime (V : Type v) (M : Type w) [AddCommGroup V] [Module ℝ V]
    [AddTorsor V M] : Type (max v w) :=
  Quot fun a b : M × (ℂ ⊗[ℝ] V) => b.2 = a.2 + (1 : ℂ) ⊗ₜ[ℝ] (a.1 -ᵥ b.1)

namespace ComplexifiedSpacetime

variable {V : Type v} {M : Type w} [AddCommGroup V] [Module ℝ V] [AddTorsor V M]

/-- `M_ℂ` is an affine space over `V_ℂ = ℂ ⊗[ℝ] V`: a complex translation `z` acts by
`z +ᵥ [p, z'] = [p, z + z']`, and `[p, z] -ᵥ [p', z'] = z - z' + 1 ⊗ (p - p')`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
instance instAddTorsor : AddTorsor (ℂ ⊗[ℝ] V) (ComplexifiedSpacetime V M) where
  vadd z := Quot.map (fun a => (a.1, z + a.2)) fun a b h => by
    change z + b.2 = z + a.2 + _
    rw [h, add_assoc]
  zero_vadd q := by
    induction q using Quot.ind with
    | mk a => exact congrArg (Quot.mk _ ∘ Prod.mk a.1) (zero_add a.2)
  add_vadd z z' q := by
    induction q using Quot.ind with
    | mk a => exact congrArg (Quot.mk _ ∘ Prod.mk a.1) (add_assoc z z' a.2)
  vsub := Quot.lift₂ (fun a b => a.2 - b.2 + (1 : ℂ) ⊗ₜ[ℝ] (a.1 -ᵥ b.1))
    (fun a b₁ b₂ h => by
      rw [h, ← vsub_add_vsub_cancel a.1 b₁.1 b₂.1, TensorProduct.tmul_add]
      abel)
    (fun a₁ a₂ b h => by
      rw [h, ← vsub_add_vsub_cancel a₁.1 a₂.1 b.1, TensorProduct.tmul_add]
      abel)
  nonempty := ⟨Quot.mk _ (Classical.arbitrary M, 0)⟩
  vsub_vadd' q q' := by
    induction q using Quot.ind with | mk a => ?_
    induction q' using Quot.ind with | mk b => ?_
    refine Quot.sound ?_
    change a.2 = a.2 - b.2 + (1 : ℂ) ⊗ₜ[ℝ] (a.1 -ᵥ b.1) + b.2 + (1 : ℂ) ⊗ₜ[ℝ] (b.1 -ᵥ a.1)
    rw [← neg_vsub_eq_vsub_rev, TensorProduct.tmul_neg]
    abel
  vadd_vsub' z q := by
    induction q using Quot.ind with
    | mk a =>
      change z + a.2 - a.2 + (1 : ℂ) ⊗ₜ[ℝ] (a.1 -ᵥ a.1) = z
      rw [vsub_self, TensorProduct.tmul_zero]
      abel

/-- Real Minkowski spacetime inside its complexification: the inclusion `M → M_ℂ`,
`p ↦ [p, 0]`, an affine map over the real-to-complex inclusion `V → V_ℂ`, `v ↦ 1 ⊗ v`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
def ofReal : M →ᵃ[ℝ] ComplexifiedSpacetime V M where
  toFun p := Quot.mk _ (p, 0)
  linear := TensorProduct.mk ℝ ℂ V 1
  map_vadd' p v := Quot.sound (by
    change (1 : ℂ) ⊗ₜ[ℝ] v + 0 = 0 + (1 : ℂ) ⊗ₜ[ℝ] ((v +ᵥ p) -ᵥ p)
    rw [vadd_vsub, add_zero, zero_add])

end ComplexifiedSpacetime

namespace WickRotationData

variable {V : Type v} [AddCommGroup V] [Module ℝ V] (W : WickRotationData V)

/-- The Euclidean space `E = M ×_V V_E` of the Wick rotation about `p₀ ∈ M`: the affine subspace
`p₀ + V_E` of `M_ℂ` through the real point `p₀`, with direction `V_E`, so an affine space over
`V_E`. It depends on `p₀` only through its time-zero slice `p₀ + U^⊥`, which is where it meets
real spacetime `M`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose.
Catalogue: qt-con-wick-rotation. -/
def euclideanSpace {M : Type w} [AddTorsor V M] (p₀ : M) :
    AffineSubspace ℝ (ComplexifiedSpacetime V M) :=
  AffineSubspace.mk' (ComplexifiedSpacetime.ofReal p₀) W.euclideanTranslations

end WickRotationData
