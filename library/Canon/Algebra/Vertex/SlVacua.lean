/-
The spaces of vacua of pointed curves labelled by the weights of `sl(N)` of level `K`.
-/
import Canon.Algebra.Vertex.SlAffine
import Canon.Lemmas.ConformalBlock.Integrable.SpecialLinear
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Vacua of `sl(N)` at level `K`

Tsuchiya, Ueno and Yamada attach to a curve with marked points labelled in `P_K` the linear forms
on the integrable modules of the labels that are invariant under the matrix valued functions
regular off the points.

## Main definitions

* `CFT.slModule`, `CFT.slRep`, `CFT.slHighestVector`: such a module for each weight of `P_K`.
* `CFT.slVacua`: the space of vacua of a labelled pointed curve.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

/-- Every weight of `P_K` has an integrable highest weight module. -/
theorem exists_isIntegrableHighestWeight {N K : ℕ} (hN : 2 ≤ N) {w : Fin (N - 1) → ℤ}
    (hw : w ∈ (CartanDatum.typeA (N - 1)).levelWeights K) :
    ∃ (M : ModuleCat.{0} ℂ) (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N)
      (slTraceForm_isSymm N) (K : ℂ) M) (v : M), IsIntegrableHighestWeight N K w ρ v := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨ha, hlev⟩ := (CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp hw
  obtain ⟨M, _, _, ρ, v, hv, hpos, hup, hH, hS, -⟩ :=
    AffineLaurent.exists_integrable_highestWeight_sl (slTraceForm_lieInvariant _)
      (slTraceForm_isSymm _) (fun _ _ => rfl) w ha hlev
  exact ⟨ModuleCat.of ℂ M, ρ, v, hw, hv, fun c hc x => hpos c x hc, fun i j h => hup i j h.ne h, hH, hS⟩

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})

/-- The space of an integrable highest weight module of weight `λ` and level `K`. -/
def slModule : ModuleCat.{0} ℂ :=
  (show ∃ (M : ModuleCat.{0} ℂ) (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N)
      (slTraceForm_isSymm N) (K : ℂ) M) (v : M), IsIntegrableHighestWeight N K w ρ v from
    exists_isIntegrableHighestWeight hN w.2).choose

/-- The action of the affine Lie algebra on `H_λ`. -/
def slRep : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ)
    (slModule hN w) :=
  (exists_isIntegrableHighestWeight hN w.2).choose_spec.choose

/-- The highest weight vector of `H_λ`. -/
def slHighestVector : slModule hN w :=
  (exists_isIntegrableHighestWeight hN w.2).choose_spec.choose_spec.choose

/-- The chosen module is an integrable highest weight module. -/
theorem isIntegrableHighestWeight_slRep :
    IsIntegrableHighestWeight N K w (slRep hN w) (slHighestVector hN w) :=
  (exists_isIntegrableHighestWeight hN w.2).choose_spec.choose_spec.choose_spec

/-- The space of vacua `V†` of a compact connected Riemann surface with points labelled by `P_K`
and with local coordinates at them: the linear forms on the tensor product of the integrable
highest weight modules of the labels that vanish on the image of the `sl(N)`-valued functions
holomorphic off the points, so the dual of the coinvariants.

See more: andersen-ueno-rt-from-cft p.22
See more: ohtsuki-problems-invariants p.72
See more: zhu-intro-affine-grassmannians p.51
Convention: at least one point, as for stable pointed curves; the surface is smooth; each label stands for one chosen module of that weight. -/
def slVacua {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    Submodule ℂ (Module.Dual ℂ (⨂[ℂ] i, slModule hN (lab i))) :=
  conformalBlocks P fun i => slRep hN (lab i)

end CFT

end
