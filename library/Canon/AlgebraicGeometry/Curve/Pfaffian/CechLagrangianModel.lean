import Canon.AlgebraicGeometry.Curve.Genus
import Canon.AlgebraicGeometry.Curve.Pfaffian

universe u

namespace AlgebraicGeometry.Scheme.OmegaOrthogonalBundle

open CategoryTheory Opposite

variable {X : Scheme.{u}} {k : Type u} [Field k] [Invertible (2 : k)]
  {f : X ⟶ Spec (CommRingCat.of k)}

attribute [local instance] Modules.moduleSections

/-- A Lagrangian model of `RΓ(X, Q)`: a Lagrangian triple `(V; L₊, L₋)` such that the complex
`L₊ ⊕ L₋ → V` has the cohomology of `Q`.  Here `k` acts on the cohomology through `f`, and `H¹` is
the Čech cohomology of all affine open sets.  The form of `V` induces the pairing of `H⁰` and `H¹`
that comes from the pairing of `Q` and a linear form on `H¹(X, ω)`.  The source takes `X` to be a
smooth complete curve and the linear form to be the sum of residues; here both are arbitrary.  It is
not proved that each `Q` on a curve has a model.
See more: beilinson-drinfeld-hitchin, 4.2.2, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
structure CechLagrangianModel (Q : OmegaOrthogonalBundle f) where
  /-- The finite-dimensional space `V`. -/
  V : Type u
  /-- `V` is an additive group. -/
  [addCommGroup : AddCommGroup V]
  /-- `V` is a `k`-vector space. -/
  [module : Module k V]
  [finiteDimensional : FiniteDimensional k V]
  /-- The Lagrangian triple `(V; L₊, L₋)`. -/
  triple : LinearMap.BilinForm.LagrangianTriple k V
  /-- The identification of `L₊ ∩ L₋` with `H⁰(X, Q)`. -/
  sections : letI := globalSectionsModule f Q.bundle
    ↥(triple.plus ⊓ triple.minus) ≃ₗ[k] Q.bundle.toCommPresheaf.obj (op ⊤)
  /-- The identification of `V/(L₊ + L₋)` with `H¹(X, Q)`. -/
  cohomology : letI : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
    (V ⧸ (triple.plus ⊔ triple.minus)) ≃ₗ[k] Modules.CechH1 k Q.bundle
  /-- The form of `V` is the pairing of `H⁰(X, Q)` and `H¹(X, Q)`. -/
  exists_trace : letI : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
    ∃ t : (relativeDifferentials f).Cech1 →ₗ[k] k,
      (∀ b, t ((relativeDifferentials f).cechD0 k b) = 0) ∧
      ∀ (x : ↥(triple.plus ⊓ triple.minus)) (v : V) (c : LinearMap.ker (Q.bundle.cechD1 k)),
        cohomology (Submodule.Quotient.mk v) = Submodule.Quotient.mk c →
          triple.form x v = t fun U W => Modules.sectionPairing Q.pairing (U ⊓ W)
            (Q.bundle.presheaf.map (homOfLE le_top).op (sections x)) (c.1 U W)

namespace CechLagrangianModel

variable {Q : OmegaOrthogonalBundle f} (M : CechLagrangianModel Q)

instance : AddCommGroup M.V := M.addCommGroup

instance : Module k M.V := M.module

instance : FiniteDimensional k M.V := M.finiteDimensional

end CechLagrangianModel

end AlgebraicGeometry.Scheme.OmegaOrthogonalBundle
