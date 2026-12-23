/-
Splittings of the residual fields of two glued pieces along the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.GluedForm

/-!
# Splittings along the seam

Let `M` be glued from `M₁` and `M₂` along `Σ`.  The glued state contains the form `∫_Σ b₂ a₁` of the
residual fields.  Sections of the restrictions to `Σ` and complements in their images split off the
fields on which this form is nondegenerate.  What is left of the residual fields of the pieces
extends over the seam and gives the residual fields of `M`.

## Main definitions

* `BVBFV.SeamSplitting G`: sections and complements.
* `Supplements.extensionA`, `extensionB`: the extension over the seam of the classes on a piece.
* `BVBFV.SeamSplitting.gluing`: the maps `h₁`, `h₂` from the reduced fields to the classes on `M`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The extension to `M` of the classes `a₁` whose restriction to the seam is in `L₂^⊥`.  The
representative of `a₁` is continued on the second piece by a closed form without residual part: the
integrals of its products with the representatives there are zero.  Only one linear map does this.
-/
def extensionA (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (p : ℕ) :
    G.unpairedA p →ₗ[ℝ] P.cohomologyA p :=
  Classical.choose (existsUnique_extensionA f₁ f₂ p)

/-- The extension to `M` of the classes `b₂` whose restriction to the seam is in `L₁^⊥`.  The
representative of `b₂` is continued on the first piece by a closed form without residual part.  Only
one linear map does this. -/
def extensionB (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (q : ℕ) :
    G.unpairedB q →ₗ[ℝ] P.cohomologyB q :=
  Classical.choose (existsUnique_extensionB f₁ f₂ q)

end Supplements

namespace BVBFV

open Supplements

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- What is **chosen to reduce the residual fields** of two pieces:

* sections `σ₁` and `σ₂` of the restrictions to the seam over their images `L₁` and `L₂`;
* complements `L₁^×` of `L₁ ∩ L₂^⊥` in `L₁` and `L₂^×` of `L₁^⊥ ∩ L₂` in `L₂`.

See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.44
Convention: the seam lies in `∂₂M₁` and in `∂₁M₂`, so that `M₁` has the role of the source's `M₂`. -/
structure SeamSplitting where
  /-- The section `σ₁`. -/
  sectionA : ∀ p, LinearMap.range (G.seamA p) →ₗ[ℝ] P₁.cohomologyA p
  seamA_sectionA : ∀ p x, G.seamA p (sectionA p x) = x
  /-- The section `σ₂`. -/
  sectionB : ∀ q, LinearMap.range (G.seamB q) →ₗ[ℝ] P₂.cohomologyB q
  seamB_sectionB : ∀ q y, G.seamB q (sectionB q y) = y
  /-- The complement `L₁^×`. -/
  crossA : ∀ p, Submodule ℝ (LinearMap.range (G.seamA p))
  isCompl_crossA : ∀ p, IsCompl (crossA p) ((G.orthogonalA p).comap (Submodule.subtype _))
  /-- The complement `L₂^×`. -/
  crossB : ∀ q, Submodule ℝ (LinearMap.range (G.seamB q))
  isCompl_crossB : ∀ q, IsCompl (crossB q) ((G.orthogonalB q).comap (Submodule.subtype _))

namespace SeamSplitting

variable {G} (C : SeamSplitting G)

/-- The classes `H(M₂, ∂₁M₂)°` that are orthogonal to `σ₂(L₂^×)`. -/
def annihilatorA (p : ℕ) : Submodule ℝ (P₂.cohomologyA p) :=
  ⨅ (q) (y ∈ C.crossB q), LinearMap.ker (classPairing P₂ p q (C.sectionB q y))

/-- The classes `H(M₁, ∂₂M₁)°` that are orthogonal to `σ₁(L₁^×)`. -/
def annihilatorB (q : ℕ) : Submodule ℝ (P₁.cohomologyB q) :=
  ⨅ (p) (x ∈ C.crossA p), LinearMap.ker ((classPairing P₁ p q).flip (C.sectionA p x))

/-- The maps `h₁` and `h₂` that **extend the classes of the reduced space to `M`**.  The classes
`a₁` of `H(M₁, ∂₁M₁)'` and `b₂` of `H(M₂, ∂₂M₂)'` are extended to the other piece, and the classes
`a₂` of `H(M₂, ∂₁M₂)°` and `b₁` of `H(M₁, ∂₂M₁)°`, which vanish on the seam, by zero.

See more: cmr-perturbative-quantum-gauge p.44
Convention: of the extensions of `a₁` and `b₂` to the other piece that are allowed, those without residual part there are taken, for any gauge fixings; `M₁` has the role of the source's `M₂`; `H'` are the preimages of `L₁ ∩ L₂^⊥` and `L₁^⊥ ∩ L₂`, and `H°` the annihilators of `σ₁(L₁^×)` and `σ₂(L₂^×)`. -/
def gluing (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) :
    (∀ p, G.unpairedA p × C.annihilatorA p →ₗ[ℝ] P.cohomologyA p) ×
      ∀ q, C.annihilatorB q × G.unpairedB q →ₗ[ℝ] P.cohomologyB q :=
  (fun p => (extensionA G f₁ f₂ p).coprod (G.extendA p ∘ₗ (C.annihilatorA p).subtype),
    fun q => (G.extendB q ∘ₗ (C.annihilatorB q).subtype).coprod (extensionB G f₁ f₂ q))

end SeamSplitting

end BVBFV
