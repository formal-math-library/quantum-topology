import Canon.AlgebraicTopology.TQFT.FiniteGauge.LevelLineBundle

/-!
# The standard coalgebra of the circle

In the gauge theory of a finite group `Γ` in dimension `2 + 1` with a cocycle, the classes of
`Γ`-bundles over the cylinder on the circle, with basepoints on both ends, are the holonomy pairs
`⟨x, g⟩`: the morphisms `g : x ⟶ g x g⁻¹` of the groupoid of `Γ` acting on itself by
conjugation.  They are composed by stacking cylinders, and the theory gives each of them a
hermitian line, with isometries `L_f ⊗ L_g ≅ L_{f ≫ g}` and unit vectors in the lines over the
identities: the circle line bundle `DijkgraafWitten.circleLineBundle` of the cocycle, a
multiplicative line bundle over that groupoid.  The space of the cylinder is the space of
sections of these lines, with the inner product in which every class has mass one.

## Main definitions

* `DijkgraafWitten.standardCoalgebra Γ ω hω`: the structure maps of the standard coalgebra `A`
  of the cocycle `ω`, as the pair of its coproduct and counit and of its antiinvolution.
* `DijkgraafWitten.lineBundleCoalgebra Γ K`: the same pair of maps on the sections of any
  multiplicative line bundle `K` over the groupoid, and `DijkgraafWitten.standardComul`,
  `DijkgraafWitten.standardCounit`, `DijkgraafWitten.standardBar`, the three maps.

That they make `A` a unitary coalgebra with antiinvolution is proved in
`Canon.Lemmas.FiniteGauge.StandardCoalgebra`.
-/

universe u w

noncomputable section

namespace DijkgraafWitten

open CategoryTheory
open scoped TensorProduct

variable (Γ : Type u) [Group Γ] (K : Groupoid.MultiplicativeLineBundle.{u, u, w} (ConjGroupoid Γ))

/-- The coproduct of the standard coalgebra: `Δa(T₁, T₂) = a(T₁ ∘ T₂)`, read in `L_{T₁} ⊗ L_{T₂}`
through the gluing isometry, when the classes are composable, and `0` otherwise. -/
def standardComul [Fintype Γ] [DecidableEq Γ] :
    K.L2Sections →ₗ[ℂ] K.L2Sections ⊗[ℂ] K.L2Sections :=
  TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
      (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap ∘ₗ
    K.comulTotal ∘ₗ (WithLp.linearEquiv 2 ℂ K.Sections).toLinearMap

/-- The counit of the standard coalgebra: `ε(a) = ∑_x a(1_x)`, the sum over the identity classes
of the values read through the trivializations of their lines. -/
def standardCounit [Fintype Γ] : K.L2Sections →ₗ[ℂ] ℂ :=
  K.counit ∘ₗ (WithLp.linearEquiv 2 ℂ K.Sections).toLinearMap

/-- The antiinvolution of the standard coalgebra: `ā(T)` is the value `a(T⁻¹)`, carried from
`L_{T⁻¹}` to `L_T` by the antilinear identification given by the gluing isometry, the
trivialization and the hermitian metric. -/
def standardBar : K.L2Sections →ₗ⋆[ℂ] K.L2Sections :=
  (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap ∘ₛₗ K.conj ∘ₛₗ
    (WithLp.linearEquiv 2 ℂ K.Sections).toLinearMap

/-- The structure maps of a coalgebra with antiinvolution on the space `K.L2Sections` of sections
of a multiplicative line bundle `K` over the groupoid of a finite group acting on itself by
conjugation: the pair of the coproduct with the counit and of the antiinvolution. -/
def lineBundleCoalgebra [Fintype Γ] [DecidableEq Γ] :
    CoalgebraStruct ℂ K.L2Sections × (K.L2Sections →ₗ⋆[ℂ] K.L2Sections) :=
  (⟨standardComul Γ K, standardCounit Γ K⟩, standardBar Γ K)

/-- The standard coalgebra `A = A_{S¹}` of the gauge theory of a finite group `Γ`, twisted by a
cocycle `ω` (a function of three group elements with values in `ℝ/ℤ` with the cocycle identity
`hω`).  Its space is the space of the sections `a` of the hermitian lines `L_T` over the classes
`T` of `Γ`-bundles on the cylinder over the standard circle, with the inner product
`(a, b) = ∑_T ⟪a(T), b(T)⟫` in which every class has mass one.  The classes are the morphisms of the groupoid `ConjGroupoid Γ`, two of them
are composable when they are composable morphisms, the glued class is the composite and the
inverse class is the inverse morphism; the lines, the isometries
`L_{T₁} ⊗ L_{T₂} ≅ L_{T₁ ∘ T₂}` and the trivializations of the lines over the identity classes
are those of the circle line bundle `circleLineBundle ω hω` of the cocycle.

The value is the pair of the structure maps of `A`.  Its first component has the coproduct
`Δa(T₁, T₂) = a(T₁ ∘ T₂)`, read in `L_{T₁} ⊗ L_{T₂}` for a composable pair and `0` for any other
pair, and the counit `ε(a) = ∑_x a(1_x)`, read through the trivializations.  Its second component
is the antiinvolution, the antilinear map `ā(T) = a(T⁻¹)` read in `L_T` through
`L_{T⁻¹} ≅ L_T* ≅ conj L_T`.  With these maps `A` is a unitary coalgebra with antiinvolution:
`standardCoalgebra.unitaryStructure`.

See more: freed-quinn-finite-gauge-group p.20
See more: freed-quinn-finite-gauge-group p.21
Convention: the classes of bundles over the cylinder are the holonomy pairs, the morphisms of `ConjGroupoid Γ`; their lines, isometries (3.11) and trivialisations (3.12) are those of `circleLineBundle` of the cocycle; the coalgebra laws and unitarity are theorems about the pair, not fields. -/
def standardCoalgebra [Fintype Γ] [DecidableEq Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0) :
    CoalgebraStruct ℂ (circleLineBundle ω hω).L2Sections ×
      ((circleLineBundle ω hω).L2Sections →ₗ⋆[ℂ] (circleLineBundle ω hω).L2Sections) :=
  lineBundleCoalgebra Γ (circleLineBundle ω hω)

end DijkgraafWitten
