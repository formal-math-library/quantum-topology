/-
Linear equations on punctured surfaces as operators on functions of class L²_1.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphVariation
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJets

/-!
# The linear operator of a graph

The linear equation `dk(Y) + i dk(i Y) = B (k, dk)` with bounded coefficients is given by an
operator from the functions of class `L²_1` to the square integrable ones.  In the linearised
equation of a surface that is complex for a structure `X` and a graph over a holomorphic curve, we
subtract the part that is not complex linear where a function `θ` of the height is one.

## Main definitions

* `EmbeddedContact.termOperator hY hB`: the operator of a linear equation.
* `EmbeddedContact.graphTurn`: the complex structure of the normal planes of a graph.
* `EmbeddedContact.graphPart`: the part of the linearised equation that is not complex linear.
* `EmbeddedContact.deformedTerm`: the deformed linearised equation.
-/

universe u

open Complex FarFloer.Taubes FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M}

variable (v) in
/-- The field `B` of linear maps of jets is continuous and bounded off the punctures. -/
structure IsBoundedTerm (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : Prop where
  continuousOn : ContinuousOn B v.interior
  exists_norm_le : ∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C

section Operator

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- The operator `k ↦ dk(Y) + i dk(i Y) - B (k, dk)` on functions of class `L²_1`. -/
def termOperator (hB : IsBoundedTerm v B) : SobolevField hY →L[ℝ] SquareField hY :=
  (MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 -
    (exists_termMap hY hB.continuousOn hB.exists_norm_le).choose

end Operator

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space) (E : TangentBundle (𝓡 3) M → M) (v : Parametrisation M)
  (e : v.Domain → ℝ × Space) (Y f : v.Domain → ℂ)

/-- The complex structure of the normal planes of the graph of `f`, in the frame. -/
def graphTurn (z : v.Domain) : ℂ →L[ℝ] ℂ :=
  (graphQuotient α J E v e Y f z).comp ((X ((constantMove α J E v e (f z)).map z).2).comp
    ((normalDeriv α J E v e Y z (f z)).comp (.inr ℝ ℂ ℂ)))

/-- The linearised equation of the graph of `f`, on the function `g`. -/
def graphOperator (g : v.Domain → ℂ) (z : v.Domain) : ℂ :=
  surfaceOperator v Y 0 g z - fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z) (fieldJet Y g z)

/-- The part of the linearised equation that is not complex linear, and `δ` times the part of the
normal field that is a value of the equation. -/
def graphPart (δ : ℝ) (z : v.Domain) : ℂ →L[ℝ] ℂ :=
  let j := graphTurn α J X E v e Y f
  let h := curveDeriv (moved E v (frameSection α J v e f ())) z (Y z)
  let b := (X ((constantMove α J E v e (f z)).map z).2 h).1
  let P (w : ℂ) : ℂ := (1 / 2 : ℝ) • (graphOperator α J X E v e Y f (fun _ => w) z -
    I * j z (I * graphOperator α J X E v e Y f (fun z' => j z' w) z)) +
      δ • (I * (b • w - h.1 • j z w))
  reCLM.smulRight (P 1) + imCLM.smulRight (P I)

/-- The linearised equation of the graph of `f`, made complex linear at the heights at which `θ` is
one, where `δ` is subtracted. -/
def deformedTerm (δ : ℝ) (θ : ℝ → ℝ) (z : v.Domain) : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z) +
    θ ((constantMove α J E v e (f z)).map z).1 •
      (graphPart α J X E v e Y f δ z).comp (.fst ℝ ℂ (ℂ × ℂ))

end EmbeddedContact
