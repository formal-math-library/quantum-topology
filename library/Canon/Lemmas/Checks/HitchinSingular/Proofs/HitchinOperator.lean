/-
Hitchin's connection in the Verlinde bundle of a singular moduli space.
-/
import Canon.Lemmas.Checks.HitchinSingular.Proofs.Connection

/-!
# The connections in the Verlinde bundle of a singular moduli space

The connections in a vector bundle differ by one-forms with values in its endomorphisms.  So where
the moduli space is singular, the connections in the Verlinde bundle are given by Hitchin's formula
on the irreducible locus, up to operators that take holomorphic sections to holomorphic sections.

## Main results

* `HitchinSingular.isConnectionForm_iff_sub_mem`
* `HitchinSingular.isHitchinOperator_iff_hasFormula`
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin FurtherNotions.ExplicitFormula QuantumRep.SUn
open Bundle Supplements FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n N q r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {k : ℕ+} {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

section

variable {uG : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
  (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **The connections in the Verlinde bundle** differ by operators that take holomorphic sections to
holomorphic sections. -/
theorem isConnectionForm_iff_sub_mem (hG : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      IsOperatorAt Q k (c t) (hc.1 t) (Q.complexStructureVariation c hc t)
        (uG (c t) (markingVelocity c t))) :
    Q.IsConnectionForm k u ↔ Q.IsOperatorForm k u ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), u (c t) (markingVelocity c t) s -
        uG (c t) (markingVelocity c t) s ∈ Q.verlindeFibre k (c t) (hc.1 t) := by
  have hcov : ∀ {s s' : IrrTotal Q → ℂ}, s ∈ Q.smoothSections k → s' ∈ Q.smoothSections k →
      ∀ p v, Q.cov k s p v = Q.cov k s' p v + Q.cov k (s - s') p v := fun hs hs' p v => by
    rw [← Q.cov_add k hs'.1 (sub_mem hs hs').1, add_sub_cancel]
  refine ⟨fun hu => ⟨hu.toIsOperatorForm, fun c hc t s hs => ?_⟩, fun ⟨hu, h⟩ =>
    ⟨hu, fun c hc t s hs p w w' w'' hw' hw'' => ?_, fun c hc t s hs => ?_⟩⟩
  · have h1 := hu.mem_smoothSections c hc t s hs.1
    have h2 := (hG c hc t).mem_smoothSections s hs.1
    refine ⟨sub_mem h1 h2, fun p v w hvw => ?_, ?_⟩
    · obtain ⟨w'', hw''⟩ := Q.surjective_mfderiv_proj p
        (Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p v))
      have h3 := hu.dbar_eq c hc t s hs p v w w'' hvw hw''
      have h4 := (hG c hc t).solves_locally s hs.1 _ isOpen_univ (fun q _ => hs.2.1 q) p trivial
        v w w'' hvw hw''
      rw [hcov h1 h2, hcov h1 h2] at h3
      have h5 : Q.cov k (u (c t) (markingVelocity c t) s - uG (c t) (markingVelocity c t) s) p w =
          Complex.I * Q.cov k (u (c t) (markingVelocity c t) s -
            uG (c t) (markingVelocity c t) s) p v := by
        linear_combination h3 - h4
      exact h5
    · obtain ⟨F, hF, hFs⟩ := hu.continuous_extension c hc t s hs
      obtain ⟨F', hF', hFs'⟩ := (hG c hc t).continuous_extension s hs
      exact ⟨F - F', hF.sub hF', fun p => by rw [Pi.sub_apply, Pi.sub_apply, hFs, hFs']⟩
  · have h1 := hu.mem_smoothSections c hc t s hs.1
    have h2 := (hG c hc t).mem_smoothSections s hs.1
    have h4 := (hG c hc t).solves_locally s hs.1 _ isOpen_univ (fun q _ => hs.2.1 q) p trivial
      w w' w'' hw' hw''
    have h5 : Q.cov k (u (c t) (markingVelocity c t) s - uG (c t) (markingVelocity c t) s) p w' =
        Complex.I * Q.cov k (u (c t) (markingVelocity c t) s -
          uG (c t) (markingVelocity c t) s) p w := (h c hc t s hs).2.1 p w w' hw'
    rw [hcov h1 h2, hcov h1 h2]
    linear_combination h4 + h5
  · obtain ⟨F, hF, hFs⟩ := (h c hc t s hs).2.2
    obtain ⟨F', hF', hFs'⟩ := (hG c hc t).continuous_extension s hs
    exact ⟨F + F', hF.add hF', fun p => by
      rw [Pi.add_apply, hFs, hFs', Pi.sub_apply, sub_add_cancel]⟩

end

variable {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}

/-- The connections in the Verlinde bundle and Hitchin's formula, for given invariant data. -/
theorem isHitchinOperator_iff_of_frame (h : IsInvariantFrame Q C r H X Y W φ ψ)
    (hr : moduliDim g n = 2 * r) (hn : 2 ≤ n) (hM : ¬ HasSmoothModuli g n d)
    (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
      HasNoInvariantField Q hh)
    (hexact : letI := Q.charted
      letI := Q.isManifold
      ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 (moduliDim g n)) γ →
        Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 → ∃ f : irreducibleModuli g n d → ℝ,
          ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
            ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w])
    {u₀ : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu₀ : HasHeatLaws Q k u₀) :
    Q.IsHitchinOperator k u ↔ Q.IsOperatorForm k u ∧ ∃ uG, HasFormula Q k uG ∧
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u (c t) (markingVelocity c t) s - uG (c t) (markingVelocity c t) s ∈
          Q.verlindeFibre k (c t) (hc.1 t) := by
  have hc1 := fun h' hh => exists_eq_const (hQ h' hh)
  have h1 : IsCoordinateFormula Q C k (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ :=
    ⟨h.toIsFormulaFrame, isCoordinateFamily_of_hasHeatLaws h.isHamiltonianFrame h.isDensityFamily
      h.isPotentialFamily hr h.exists_perm h.density_twist h.potential_twist hQ hc1 hu₀⟩
  refine ⟨fun hu => ?_, fun ⟨hu, uG, hG, hval⟩ => ⟨(isConnectionForm_iff_sub_mem fun c hc t =>
    isOperatorAt_of_hasFormula h.isDensityFamily hr hn (exists_eq_const_of_levi hQ hexact) hG h1
      hc t).2 ⟨hu, hval⟩, fun h => absurd h hM⟩⟩
  obtain ⟨uG, hG, hG', -⟩ := exists_hasFormula h.isDensityFamily hr h1 hn
  obtain ⟨hu', h2⟩ := (isConnectionForm_iff_sub_mem fun c hc t =>
    isOperatorAt_of_hasHeatLaws hG' hc t).1 hu.toIsConnectionForm
  exact ⟨hu', uG, hG, h2⟩

/-- **The connections in the Verlinde bundle of a singular moduli space** of degree zero are given
by Hitchin's formula on the irreducible locus, up to operators that take holomorphic sections to
holomorphic sections. -/
theorem isHitchinOperator_iff_hasFormula {Q : QuantumModuli g n 0}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)} (hM : ¬ HasSmoothModuli g n 0) :
    Q.IsHitchinOperator k u ↔ Q.IsOperatorForm k u ∧ ∃ uG, HasFormula Q k uG ∧
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u (c t) (markingVelocity c t) s - uG (c t) (markingVelocity c t) s ∈
          Q.verlindeFibre k (c t) (hc.1 t) := by
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by have := Q.rank_pos; lia
  · exact isHitchinOperator_iff_hasFormula_of_rankOne
  have hgn := not_two_of_not_hasSmoothModuli hn hM
  obtain ⟨N, q, C, H, X, Y, W, φ, ψ, h⟩ := exists_invariantFrame hgn Q rfl
  obtain ⟨u₀, hu₀⟩ := LaszloHitchin.exists_hasHeatLaws Q hn k
  let := Q.charted
  have := Q.isManifold
  exact isHitchinOperator_iff_of_frame h rfl hn hM
    (fun _ => LaszloRigidity.hasNoInvariantField hgn Q)
      (fun _ => exists_primitive Q.two_le_genus Q.rank_pos hgn) hu₀

end HitchinSingular

end
