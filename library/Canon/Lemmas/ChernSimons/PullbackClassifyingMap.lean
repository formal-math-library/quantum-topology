/-
The bundle map over a map of bases classifies exactly the pulled back connection.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Gauge.TrivialUnitsBundle

/-!
# Classifying maps over a map of bases

On trivial bundles of units the connections are the forms `a⁻¹ w + a⁻¹ (A b u) a` of potentials
`A` on the base. The product of a smooth map `f` of bases and the identity of the group is a
bundle map over `f`, and it pulls the connection of `A` back to that of `f^*A` and to no other.

## Main results

* `PrincipalBundle.prodMap_mem_connectionMaps_iff`: `f × id` lies in the classifying maps of
  `A'` exactly for `A' = f^*A`.
* `PrincipalBundle.exists_connectionMap_not_over_id`: a classifying map that does not lie over
  the identity, between connections that differ.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {B B' R : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup B'] [NormedSpace ℝ B']
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The derivative of `f × id` on the trivial bundles. -/
theorem mfderiv_prodMap_trivialUnits {f : B' → B} (hf : ContDiff ℝ ∞ f)
    (p : (trivial B' Rˣ).E) :
    mfderiv (𝓘(ℝ, B').prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
        (show (trivial B' Rˣ).E → (trivial B Rˣ).E from Prod.map f id) p =
      (fderiv ℝ f (p : B' × Rˣ).1).prodMap (ContinuousLinearMap.id ℝ R) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, B') 𝓘(ℝ, B) f (p : B' × Rˣ).1 :=
    (hf.differentiable (by simp) _).mdifferentiableAt
  exact (h1.hasMFDerivAt.prodMap (p := (p : B' × Rˣ))
    (hasMFDerivAt_id (I := 𝓘(ℝ, R)) (p : B' × Rˣ).2)).mfderiv.trans
      (by rw [mfderiv_eq_fderiv, mfderiv_id]; rfl)

/-- The product of `f` with the identity of the group classifies the connection of a potential
exactly when that potential is the pullback. -/
theorem prodMap_mem_connectionMaps_iff {f : B' → B} (hf : ContDiff ℝ ∞ f) (A : B → B →L[ℝ] R)
    (A' : B' → B' →L[ℝ] R) :
    (show (trivial B' Rˣ).E → (trivial B Rˣ).E from Prod.map f id) ∈
        connectionMaps (unitsForm A) (unitsForm A') ↔
      ∀ b, A' b = (A (f b)).comp (fderiv ℝ f b) := by
  have key : ∀ (p : B' × Rˣ) (v : B' × R),
      unitsFormAt A (f p.1, p.2) ((fderiv ℝ f p.1 v.1), v.2) =
        unitsFormAt (fun b => (A (f b)).comp (fderiv ℝ f b)) p v := fun p v => by
    simp [unitsFormAt]
  constructor
  · intro h b
    refine ContinuousLinearMap.ext fun u => ?_
    have h' := congrArg (fun L : B' × R →L[ℝ] R => L (u, (0 : R)))
      (h.2.2 (show (trivial B' Rˣ).E from ((b, 1) : B' × Rˣ)))
    rw [mfderiv_prodMap_trivialUnits hf] at h'
    have h'' : unitsFormAt A (f b, 1) (fderiv ℝ f b u, 0) = unitsFormAt A' (b, 1) (u, 0) := h'
    simpa [unitsFormAt] using h''.symm
  · intro h
    refine ⟨?_, fun g q => rfl, fun q => ?_⟩
    · exact ContMDiff.prodMap hf.contMDiff contMDiff_id
    · rw [mfderiv_prodMap_trivialUnits hf]
      refine ContinuousLinearMap.ext fun v => ?_
      have e : (fun b => (A (f b)).comp (fderiv ℝ f b)) = A' := funext fun b => (h b).symm
      have h' := key (q : B' × Rˣ) v
      rw [e] at h'
      exact h'

/-- Over the doubling of the line the connection of `A` pulls back to that of `2A`: the doubled
map classifies the latter, and it is not a map over the identity. -/
theorem exists_connectionMap_not_over_id :
    ∃ (A A' : ℝ → ℝ →L[ℝ] ℝ) (F : (trivial ℝ ℝˣ).E → (trivial ℝ ℝˣ).E),
      F ∈ connectionMaps (unitsForm A) (unitsForm A') ∧
      F ∉ connectionMaps (unitsForm A) (unitsForm A) ∧
      ∃ q, (trivial ℝ ℝˣ).proj (F q) ≠ (trivial ℝ ℝˣ).proj q := by
  have hd : ∀ b : ℝ, fderiv ℝ (fun x : ℝ => 2 * x) b = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    fun b => by
      rw [fderiv_const_mul differentiableAt_fun_id, fderiv_fun_id]
  refine ⟨fun _ => ContinuousLinearMap.id ℝ ℝ, fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ,
    _, (prodMap_mem_connectionMaps_iff (f := fun x : ℝ => 2 * x) (by fun_prop) _ _).2
      fun b => by rw [hd, ContinuousLinearMap.id_comp], fun h => ?_,
    show (trivial ℝ ℝˣ).E from ((1, 1) : ℝ × ℝˣ), ?_⟩
  · have h0 := (prodMap_mem_connectionMaps_iff (f := fun x : ℝ => 2 * x) (by fun_prop) _ _).1 h 0
    rw [hd, ContinuousLinearMap.id_comp] at h0
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h0
  · show (2 : ℝ) * 1 ≠ 1
    norm_num

end PrincipalBundle

end
