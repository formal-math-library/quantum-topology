import Canon.CobordismLow.Structured.Proofs.Continuous.Retraction
import Canon.CobordismProgram.BaseChange.Proofs.RetractLift
import Canon.Models.WeakEquivalence.BallHomotopy
import Canon.Topology.Category.DeltaGenerated.Quillen.Box
import Canon.Topology.Homotopy.SerreFibration

/-!
# Serre fibrations lift homotopies of families of submanifolds

A family of submanifolds over a simplex is a retract of an open neighbourhood.  So a Serre fibration
lifts the homotopies of its total space, and where these are constant over the boundary of the
simplex the lifts may be chosen constant there.

## Main results

* `CobordismProgram.Topological.exists_homotopy_lift`
-/

open Set ContinuousMap CobordismProgram.BaseChange WeakEquivalence
open scoped Topology unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The start of a path in `X` with its image in `Y`. -/
def startAndImage (p : C(X, Y)) : C(C(I, X), {z : X × C(I, Y) // z.2 0 = p z.1}) where
  toFun γ := ⟨(γ 0, p.comp γ), rfl⟩
  continuous_toFun := ((continuous_eval_const 0).prodMk (continuous_postcomp p)).subtype_mk _

/-- A Serre fibration lifts families of paths over cubes, with given starts and given lifts over the
boundary. -/
theorem hasCubeLifts_startAndImage {p : C(X, Y)} (hp : p.IsSerreFibration) :
    HasCubeLifts (startAndImage p) := fun k b a h => by
  classical
  have hb : ∀ z : Cube.boundary (Fin k), a z 0 = (b z).1.1 ∧ ∀ t, p (a z t) = (b z).1.2 t :=
    fun z => ⟨congrArg (fun w => w.1.1) (h z), fun t => congrArg (fun w => w.1.2 t) (h z)⟩
  have hf := continuous_dite_of_isClosed (Z := DeltaGeneratedQuillen.openBox k)
    (p := fun z => z.1.2 = 0) (q := fun z => z.1.1 ∈ Cube.boundary (Fin k))
    (isClosed_eq (by fun_prop) continuous_const)
    ((DeltaGeneratedQuillen.isClosed_boundary k).preimage (by fun_prop)) (fun z => z.2)
    (fun z => (b z.1.1.1).1.1) (fun z => a ⟨z.1.1.1, z.2⟩ z.1.1.2) (by fun_prop) (by fun_prop)
    fun z h₀ h => by
      have h₁ : z.1.2 = 0 := h₀
      simp only [h₁]
      exact (hb ⟨_, h⟩).1.symm
  obtain ⟨L, hL, hpL⟩ := DeltaGeneratedQuillen.exists_lift_openBox hp k ⟨_, hf⟩
    ⟨fun z => (b z.1).1.2 z.2, by fun_prop⟩ fun z => by
      by_cases h₀ : z.1.2 = 0
      · simp only [coe_mk, dif_pos h₀]
        rw [h₀]
        exact (b z.1.1).2
      · simp only [coe_mk, dif_neg h₀]
        exact ((hb ⟨z.1.1, z.2.resolve_left h₀⟩).2 _).symm
  have hL₀ : ∀ u, L (u, 0) = (b u).1.1 := fun u => (hL ⟨(u, 0), .inl rfl⟩).trans (dif_pos rfl)
  refine ⟨L.curry, fun z => ContinuousMap.ext fun t => (hL ⟨(z, t), .inr z.2⟩).trans ?_, fun u =>
    Subtype.ext (Prod.ext (hL₀ u) (ContinuousMap.ext fun t => DFunLike.congr_fun hpL (u, t)))⟩
  by_cases h₀ : t = 0
  · subst h₀
    exact (dif_pos rfl).trans (hb z).1.symm
  · exact dif_neg h₀

/-- **Serre fibrations lift homotopies of families of submanifolds**, constantly over the boundary
of the simplex when the homotopies are constant there. -/
theorem exists_homotopy_lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d l : ℕ} {S : Set (V × stdSimplex ℝ (Fin (l + 1)))}
    (hS : Canon.Bordism.IsFibrewiseSubmanifold d S) (hcl : IsClosed S) {p : C(X, Y)}
    (hp : p.IsSerreFibration) (f : C(S, X)) (P : C(S × I, Y)) (h₀ : ∀ q, P (q, 0) = p (f q))
    (hside : ∀ q : S, q.1.2 ∈ simplexBoundary l → ∀ t, P (q, t) = P (q, 0)) :
    ∃ Q : C(S × I, X), (∀ q, Q (q, 0) = f q) ∧ (∀ q, p (Q q) = P q) ∧
      ∀ q : S, q.1.2 ∈ simplexBoundary l → ∀ t, Q (q, t) = f q := by
  have : CompactSpace (stdSimplex ℝ (Fin (l + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  obtain ⟨U, r, hU, hSU, hr, hrS, hrid⟩ := CobordismLow.exists_retraction_nhds hS isOpen_univ
    (subset_univ S) fun x hx _ => hcl.closure_subset hx
  obtain ⟨c, hc, hpc⟩ := (hasCubeLifts_startAndImage hp).exists_lift_retract hU hSU hr hrS hrid
    ⟨fun q => ⟨(f q, P.curry q), h₀ q⟩, by fun_prop⟩
    ((⟨.const I, continuous_const'⟩ : C(X, C(I, X))).comp (f.comp ⟨fun q => q.1, by fun_prop⟩))
    fun q => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
      ((hside q.1 q.2 t).trans (h₀ q.1)).symm))
  exact ⟨⟨fun q => c q.1 q.2, by fun_prop⟩, fun q => congrArg (fun w => w.1.1) (hpc q),
    fun q => congrArg (fun w => w.1.2 q.2) (hpc q.1), fun q hq t =>
      DFunLike.congr_fun (hc ⟨q, hq⟩) t⟩

end CobordismProgram.Topological
