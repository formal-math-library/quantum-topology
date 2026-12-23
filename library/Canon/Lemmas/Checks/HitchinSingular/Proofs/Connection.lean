/-
Hitchin's connection over a singular moduli space and his explicit formula.
-/
import Canon.Lemmas.Checks.HitchinSingular.AntiholomorphicField
import Canon.Lemmas.Checks.HitchinSingular.DensityFamily
import Canon.Lemmas.Checks.HitchinSingular.Proofs.InvariantFrame
import Canon.Lemmas.Checks.HitchinSingular.RankOne
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Laws
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Proofs.Connection
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Proofs.NoInvariantField

/-!
# Hitchin's connection over a singular moduli space

Where the moduli space is singular the connection of the projectivised Verlinde bundle is given by
Hitchin's explicit formula on the irreducible locus, up to numbers and up to derivatives in
antiholomorphic directions, which vanish on holomorphic sections.

## Main results

* `HitchinSingular.isProjectiveHitchinConnection_iff_hasFormula`: for all `n` and `d`.
* `HitchinSingular.exists_hasFormula_add_smul`: the connection on holomorphic sections.
* `HitchinSingular.isProjectiveHitchinConnection_iff_hasFormula_zero`: in degree zero the operators
  keep sections over the moduli space by themselves.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open Supplements FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u uG : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- Over a singular moduli space the laws of the heat equation define Hitchin's connection. -/
theorem isProjectiveHitchinConnection_iff_hasHeatLaws (hM : ¬ HasSmoothModuli g n d) :
    Q.IsProjectiveHitchinConnection k u ↔ HasHeatLaws Q k u :=
  ⟨fun hu => hu.hasHeatLaws, fun hu => ⟨QuantumModuli.isHitchinOperator_iff.2
    ⟨hu.toIsConnectionForm, fun h => (hM h).elim⟩, fun h => (hM h).elim, fun _ => hu.solves_locally,
      fun _ => hu.symbol, fun _ => hu.commutesWithTwists⟩⟩

section

variable {N q r : ℕ} {C : TeichmullerCoordinates g N} {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  (h : IsInvariantFrame Q C r H X Y W φ ψ) (hr : moduliDim g n = 2 * r) (hn : 2 ≤ n)
  (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
    HasNoInvariantField Q hh)
  (hexact : letI := Q.charted
    letI := Q.isManifold
    ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 (moduliDim g n)) γ →
      Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 → ∃ f : irreducibleModuli g n d → ℝ,
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
          ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w])

include h hr hn hQ hexact

/-- Hitchin's operators on the irreducible locus keep the smooth sections. -/
theorem HasFormula.mem_smoothSections (hG : HasFormula Q k uG)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) :
    uG (c t) (markingVelocity c t) s ∈ Q.smoothSections k := by
  let := Q.charted
  obtain ⟨F, hF, hFφ⟩ := hG.exists_isFormulaFamily h.isDensityFamily hr hn
    (exists_eq_const_of_levi hQ hexact) h.isHamiltonianFrame
  obtain ⟨u₀, hu₀⟩ := exists_isFormulaFamily_of_contDiff (Q := Q) C
    (fun m => contMDiff_iff_contDiff.1
      (h.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))) h.two_mul_eq k
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_isFormulaFamily h.toIsFormulaFrame hu₀ hF hFφ hc t
  rw [ha s hs, h.apply_eq_sum hu₀ hc t hs]
  exact add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (moduliOperator_mem_smoothSections h.isHamiltonianFrame
      (contMDiff_complexStructure_dual h.isHamiltonianFrame) h.contMDiff
        h.isPotentialFamily.contMDiff _ a hs)) (Submodule.smul_mem _ a hs)

/-- **Hitchin's connection over a singular moduli space** is given by his formula on the irreducible
locus, for given invariant data. -/
theorem isProjectiveHitchinConnection_iff_of_frame (hM : ¬ HasSmoothModuli g n d) :
    Q.IsProjectiveHitchinConnection k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      (∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        HasContinuousExtension (fun p : Q.CircleBundle => p.1)
          (u (c t) (markingVelocity c t) s)) ∧
      ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        ∃ (a : ℂ) (Z : Q.ComplexField),
          (∀ m, Z.im m = Q.complexStructure (c t) (hc.1 t) m (Z.re m)) ∧
            ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
              uG (c t) (markingVelocity c t) s p + a * s p + Q.covField k Z s p :=
  (isProjectiveHitchinConnection_iff_hasHeatLaws hM).trans
    ((hasHeatLaws_iff_hasFormula hQ hexact h hr hn).trans (and_congr_right fun hu =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun hG => forall₃_congr fun c hc t =>
          exists_antiholomorphic_field_iff h.isHamiltonianFrame
            (fun _ => hG.mem_smoothSections h hr hn hQ hexact hc t) (hu.mem_smoothSections c hc t)))

/-- **Hitchin's connection over a singular moduli space** for given invariant data, where some
operators have the laws of the heat equation. -/
theorem isProjectiveHitchinConnection_iff_of_hasHeatLaws (hM : ¬ HasSmoothModuli g n d)
    {u₀ : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)} (hu₀ : HasHeatLaws Q k u₀) :
    Q.IsProjectiveHitchinConnection k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        ∃ (a : ℂ) (Z : Q.ComplexField),
          (∀ m, Z.im m = Q.complexStructure (c t) (hc.1 t) m (Z.re m)) ∧
            ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
              uG (c t) (markingVelocity c t) s p + a * s p + Q.covField k Z s p := by
  have hc1 := fun h' hh => exists_eq_const (hQ h' hh)
  have h1 : IsCoordinateFormula Q C k (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ :=
    ⟨h.toIsFormulaFrame, isCoordinateFamily_of_hasHeatLaws h.isHamiltonianFrame h.isDensityFamily
      h.isPotentialFamily hr h.exists_perm h.density_twist h.potential_twist hQ hc1 hu₀⟩
  have h2 := fun {uG} (hG : HasFormula Q k uG) c hc t =>
    isOperatorAt_of_hasFormula h.isDensityFamily hr hn (exists_eq_const_of_levi hQ hexact) hG h1
      (c := c) hc t
  refine (isProjectiveHitchinConnection_iff_hasHeatLaws hM).trans
    ⟨fun hu => ?_, fun ⟨hu, hΨ, uG, hG, hval⟩ => (hasHeatLaws_iff hQ hc1 (h2 hG)).2
      ⟨hu, hΨ, fun c hc t => (exists_antiholomorphic_field_iff h.isHamiltonianFrame
        (h2 hG c hc t).mem_smoothSections (hu.mem_smoothSections c hc t)).2 (hval c hc t)⟩⟩
  obtain ⟨uG, hG, -⟩ := exists_hasFormula h.isDensityFamily hr h1 hn
  obtain ⟨hu', hΨ, hval⟩ := (hasHeatLaws_iff hQ hc1 (h2 hG)).1 hu
  exact ⟨hu', hΨ, uG, hG, fun c hc t => (exists_antiholomorphic_field_iff h.isHamiltonianFrame
    (h2 hG c hc t).mem_smoothSections (hu.mem_smoothSections c hc t)).1 (hval c hc t)⟩

end

/-- Where the moduli space is singular, genus and `n` are not both two. -/
theorem not_two_of_not_hasSmoothModuli (hn : 2 ≤ n) (hM : ¬ HasSmoothModuli g n d) :
    ¬(g = 2 ∧ n = 2) := by
  rintro ⟨rfl, rfl⟩
  have h : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  rcases h d with rfl | rfl
  exacts [hM (.inr ⟨rfl, rfl, rfl⟩), hM (.inl ⟨hn, by decide⟩)]

/-- The data of Hitchin's formula on the irreducible locus, unless genus and `n` are two. -/
theorem exists_invariantFrame (hgn : ¬(g = 2 ∧ n = 2)) (Q : QuantumModuli g n d) {r : ℕ}
    (hr : moduliDim g n = 2 * r) : ∃ (N q : ℕ) (C : TeichmullerCoordinates g N)
      (H : Fin q → irreducibleModuli g n d → ℝ)
      (X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ),
        IsInvariantFrame Q C r H X Y W φ ψ := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨φ, hφ⟩ := exists_isDensityFamily (Q := Q) hgn C hr
  obtain ⟨q, H, X, Y, W, φ, ψ, h⟩ := exists_isInvariantFrame hφ hr
    (fun _ => exists_primitive Q.two_le_genus Q.rank_pos hgn)
      fun _ hh => exists_eq_const (LaszloRigidity.hasNoInvariantField hgn Q hh)
  exact ⟨N, q, C, H, X, Y, W, φ, ψ, h⟩

/-- **Hitchin's connection over a singular moduli space.**  Operators `u(v)` give the connection of
the projectivised Verlinde bundle exactly if they respect the torsion points of the Jacobian, keep
sections over the moduli space, and are `u_{G(v)} + a + ∇_Z` on the irreducible locus, with the
operators of Hitchin's formula, a number `a` and a field `Z` of type `(0, 1)` for every tangent
vector `v` of Teichmüller space.  On holomorphic sections `∇_Z` is zero. -/
theorem isProjectiveHitchinConnection_iff_hasFormula (hM : ¬ HasSmoothModuli g n d) :
    Q.IsProjectiveHitchinConnection k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      (∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        HasContinuousExtension (fun p : Q.CircleBundle => p.1)
          (u (c t) (markingVelocity c t) s)) ∧
      ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        ∃ (a : ℂ) (Z : Q.ComplexField),
          (∀ m, Z.im m = Q.complexStructure (c t) (hc.1 t) m (Z.re m)) ∧
            ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
              uG (c t) (markingVelocity c t) s p + a * s p + Q.covField k Z s p := by
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by have := Q.rank_pos; lia
  · rw [isProjectiveHitchinConnection_iff_hasFormula_of_rankOne]
    exact ⟨fun h => ⟨h.1, h.2.1, (isProjectiveHitchinConnection_iff_hasFormula_of_rankOne.2
      h).continuous_extension, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have hgn := not_two_of_not_hasSmoothModuli hn hM
  obtain ⟨N, q, C, H, X, Y, W, φ, ψ, h⟩ := exists_invariantFrame hgn Q rfl
  let := Q.charted
  have := Q.isManifold
  exact isProjectiveHitchinConnection_iff_of_frame h rfl hn
    (fun _ => LaszloRigidity.hasNoInvariantField hgn Q)
      (fun _ => exists_primitive Q.two_le_genus Q.rank_pos hgn) hM

/-- **Hitchin's connection on holomorphic sections.**  For every `n` and `d`, the operators of the
connection of the projectivised Verlinde bundle are on its sections those of Hitchin's formula on
the irreducible locus, up to a number for every tangent vector of Teichmüller space. -/
theorem exists_hasFormula_add_smul (hu : Q.IsProjectiveHitchinConnection k u) :
    ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ a : ℂ,
      ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u (c t) (markingVelocity c t) s = uG (c t) (markingVelocity c t) s + a • s := by
  by_cases hM : HasSmoothModuli g n d
  · exact ⟨u, hasFormula_of_hasExplicitFormula (hu.formula hM), fun c hc t => ⟨0, fun s _ => by
      rw [zero_smul, add_zero]⟩⟩
  obtain ⟨-, -, -, uG, hG, h⟩ := (isProjectiveHitchinConnection_iff_hasFormula hM).1 hu
  refine ⟨uG, hG, fun c hc t => ?_⟩
  obtain ⟨a, Z, hZ, hs⟩ := h c hc t
  exact ⟨a, fun s h => funext fun p => by
    rw [hs s h.1 p, covField_eq_zero (h.2.1 p) (hZ _), add_zero]
    rfl⟩

/-- **Hitchin's connection over the singular moduli spaces of degree zero.** -/
theorem isProjectiveHitchinConnection_iff_hasFormula_zero {Q : QuantumModuli g n 0}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)} (hM : ¬ HasSmoothModuli g n 0) :
    Q.IsProjectiveHitchinConnection k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        ∃ (a : ℂ) (Z : Q.ComplexField),
          (∀ m, Z.im m = Q.complexStructure (c t) (hc.1 t) m (Z.re m)) ∧
            ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
              uG (c t) (markingVelocity c t) s p + a * s p + Q.covField k Z s p := by
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by have := Q.rank_pos; lia
  · exact isProjectiveHitchinConnection_iff_hasFormula_of_rankOne
  have hgn := not_two_of_not_hasSmoothModuli hn hM
  obtain ⟨N, q, C, H, X, Y, W, φ, ψ, h⟩ := exists_invariantFrame hgn Q rfl
  obtain ⟨u₀, hu₀⟩ := LaszloHitchin.exists_hasHeatLaws Q hn k
  let := Q.charted
  have := Q.isManifold
  exact isProjectiveHitchinConnection_iff_of_hasHeatLaws h rfl hn
    (fun _ => LaszloRigidity.hasNoInvariantField hgn Q)
      (fun _ => exists_primitive Q.two_le_genus Q.rank_pos hgn) hM hu₀

end HitchinSingular

end
