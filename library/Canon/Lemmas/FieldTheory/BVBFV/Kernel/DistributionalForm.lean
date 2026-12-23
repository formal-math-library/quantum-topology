/-
Distributional forms on products of powers of the two parts of a boundary.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Canon.Lemmas.FieldTheory.BVBFV.State.PowerKernel
import Canon.Lemmas.Manifold.SmoothFormTopology.FormSpace
import Canon.Published3.Manifold.DeRhamPullback
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Distributional forms on products of powers of the boundary

The states of abelian BF theory are integrals of boundary fields against distributional forms on
`(∂₁M)^m₁ × (∂₂M)^m₂`.  These forms, this manifold and the products of boundary fields on it are
defined here.

## Main definitions

* `BVBFV.distributionalForms I X F`: the distributional forms on `X` with values in `F`.
* `BVBFV.BoundaryPower P m₁ m₂`: the manifold `(∂₁M)^m₁ × (∂₂M)^m₂`.
* `BVBFV.boundaryProduct y`: the product of boundary fields pulled back from its factors.
-/

open scoped Manifold ContDiff
open Manifold Published3 Published3.DeRhamForms TopologicalSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section DistributionalForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F]

/-- The **distributional forms** on a closed oriented manifold `X` with values in `F`.  Such a form
`γ` is given by the functional `η ↦ ∫ γ η` on the smooth forms of all degrees, which is linear and
continuous for the `C^∞` topology: it is a current.

See more: cmr-perturbative-quantum-gauge p.21
See more: cmr-perturbative-quantum-gauge p.42 -/
def distributionalForms : Submodule ℝ (DeRhamForms I X →ₗ[ℝ] F) where
  carrier := {γ | ∀ q, Continuous fun η : FormSpace I X q => γ (of I X q η)}
  add_mem' h h' q := (h q).add (h' q)
  zero_mem' _ := continuous_const
  smul_mem' c _ h q := (h q).const_smul c

end DistributionalForms

variable {n : ℕ}

/-- The part `∂₁M` of the boundary, where the fields are `𝔸`. -/
abbrev PolarisedManifold.firstPart (P : PolarisedManifold n) : Opens P.N :=
  ⟨P.aPart, P.isClopen_aPart.isOpen⟩

/-- The part `∂₂M` of the boundary, where the fields are `𝔹`. -/
abbrev PolarisedManifold.secondPart (P : PolarisedManifold n) : Opens P.N :=
  ⟨P.bPart, P.isClopen_aPart.compl.isOpen⟩

/-- The manifold `(∂₁M)^m₁ × (∂₂M)^m₂`. -/
abbrev BoundaryPower (P : PolarisedManifold n) (m₁ m₂ : ℕ) : Type :=
  (Fin m₁ → P.firstPart) × (Fin m₂ → P.secondPart)

/-- The model with corners of `(∂₁M)^m₁ × (∂₂M)^m₂`. -/
abbrev boundaryPowerModel (n m₁ m₂ : ℕ) :=
  (ModelWithCorners.pi fun _ : Fin m₁ => 𝓡 n).prod (ModelWithCorners.pi fun _ : Fin m₂ => 𝓡 n)

variable {P : PolarisedManifold n} {m₁ m₂ : ℕ}

/-- The projection of `(∂₁M)^m₁ × (∂₂M)^m₂` to one of its factors, as a map to the boundary. -/
def BoundaryPower.point : Fin m₁ ⊕ Fin m₂ →
    C^∞⟮boundaryPowerModel n m₁ m₂, BoundaryPower P m₁ m₂; 𝓡 n, P.N⟯
  | .inl i => ⟨fun z => z.1 i,
      contMDiff_subtype_val.comp ((ComplementaryLemmas.contMDiff_eval i).comp contMDiff_fst)⟩
  | .inr j => ⟨fun z => z.2 j,
      contMDiff_subtype_val.comp ((ComplementaryLemmas.contMDiff_eval j).comp contMDiff_snd)⟩

variable (m₁ m₂) in
/-- The factors of `(∂₁M)^m₁ × (∂₂M)^m₂`, in order. -/
def boundaryFactors : List (Fin m₁ ⊕ Fin m₂) :=
  (List.finRange m₁).map Sum.inl ++ (List.finRange m₂).map Sum.inr

/-- The product `π₁*y₁ ⋯ πₘ*yₘ` of boundary fields, one for each factor of
`(∂₁M)^m₁ × (∂₂M)^m₂`, in the algebra of forms on this manifold. -/
def boundaryProduct (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) :
    DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) :=
  ((boundaryFactors m₁ m₂).map fun a => pullback (BoundaryPower.point a)
    (of (𝓡 n) P.N (boundaryDegree (y a).1)
      ⟨stateFieldForm (y a).1 (y a).2, isSmoothForm_boundaryForm (y a).1 (y a).2⟩)).prod

end BVBFV

end
