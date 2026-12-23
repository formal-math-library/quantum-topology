/-
The twisted character variety of a surface as a complex symplectic manifold.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.SymplecticSubmanifold
import Canon.Lemmas.FurtherNotions.SkeinFloer.Representatives
import Canon.Lemmas.FurtherNotions.SkeinFloer.TwistedVariety

/-!
# The symplectic form of the twisted character variety

The twisted character variety of a surface of genus `n + 1` is a complex symplectic manifold of
dimension `6 * n`.

## Main definitions

* `FurtherTheory.LagrangianFloer.TwistedCharacterVariety.form n`: its symplectic form.
-/

open FarTopology.SkeinFloer (twistedSurfaceForm twistedSurfaceForm_isAlt)
open Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.TwistedCharacterVariety

variable (n : ℕ)

instance : T2Space (TwistedCharacterVariety (n + 1)) :=
  FurtherNotions.t2Space_twistedCharacterVariety n

/-- The complex structure: the classes of a holomorphic family of representations are a holomorphic
family. -/
instance : ChartedSpace (Coord (n * 3) × Coord (n * 3)) (TwistedCharacterVariety (n + 1)) :=
  (FurtherNotions.exists_symplecticStructure n).choose

instance : IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω (TwistedCharacterVariety (n + 1)) :=
  (FurtherNotions.exists_symplecticStructure n).choose_spec.choose

/-- There is a symplectic form which is the cup product of cocycles, followed by the trace form, on
every holomorphic family of representations. -/
theorem exists_form : ∃ σ : (x : TwistedCharacterVariety (n + 1)) →
      TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ,
    Manifold.IsHolomorphicSymplecticForm σ ∧ IsTwistedCharacterVariety σ mk :=
  (FurtherNotions.exists_symplecticStructure n).choose_spec.choose_spec

variable {n} (x : TwistedCharacterVariety (n + 1))

/-- The coordinates around a point are the parameters of a holomorphic family of representations. -/
theorem exists_representatives : ∃ ρ : Coord (n * 3) × Coord (n * 3) →
      TwistedRep (MulEquiv.refl (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))),
    ContDiffAt ℂ ω (fun u => (ρ u).matrices) (chartAt (Coord (n * 3) × Coord (n * 3)) x x) ∧
    ∀ᶠ u in 𝓝 (chartAt (Coord (n * 3) × Coord (n * 3)) x x),
      mk (ρ u) = (chartAt (Coord (n * 3) × Coord (n * 3)) x).symm u :=
  FurtherNotions.exists_representatives (exists_form n).choose_spec.2 x

variable (n) in
/-- The complex symplectic form of the twisted character variety of a surface of genus `n + 1`.  A
tangent vector at the class of `ρ` is the derivative of a family of representations, and `dρ ρ⁻¹` is
its cocycle in `H¹(Σ; Ad ρ)`.  The form is the cup product, followed by the trace form.

See more: abouzaid-manolescu-sheaf-theoretic-model p.14
Convention: it is read on a family of representations in a chart; every such family gives it. -/
def form : TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ :=
  SkeinFloer.alternatingForm
    (twistedSurfaceForm (fun u => ((exists_representatives x).choose u).matrices)
      (chartAt (Coord (n * 3) × Coord (n * 3)) x x)) (twistedSurfaceForm_isAlt _ _)

end FurtherTheory.LagrangianFloer.TwistedCharacterVariety

end
