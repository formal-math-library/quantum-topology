/-
Hitchin's connection and his formula on the irreducible locus.
-/
import Canon.Lemmas.Checks.HitchinSingular.Assembly
import Canon.Lemmas.Checks.HitchinSingular.Extension
import Canon.Lemmas.Checks.HitchinSingular.Pluriharmonic
import Canon.Lemmas.Checks.HitchinSingular.Proofs.Constant

/-!
# Hitchin's connection and his formula on the irreducible locus

Among the connections in the Verlinde bundle that the torsion points of the Jacobian respect those
with the laws of the heat equation are given by Hitchin's formula on the irreducible locus, up to
operators that are numbers on the local holomorphic sections.

## Main result

* `HitchinSingular.hasHeatLaws_iff_hasFormula`
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin FurtherNotions.ExplicitFormula QuantumRep.SUn
open Bundle Supplements FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n N q r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {k : ℕ+} {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  {u uG : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The coordinates of the velocity of a line. -/
theorem dcoord_line (C : TeichmullerCoordinates g N) (y v : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    C.dcoord (C.lift (y + t • v)) (markingVelocity (fun τ => C.lift (y + τ • v)) t) = v := by
  have h1 := C.hasDerivAt_coord (C.isSmoothMarkingCurve_line y v) t
  simp only [C.coord_lift] at h1
  refine h1.unique ?_
  simpa using ((hasDerivAt_id t).smul_const v).const_add y

/-- The operators for the coordinate directions are those of a formula, up to numbers. -/
theorem exists_moduliOperator_eq_add_smul
    (h : IsFormulaFrame Q C (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : ∀ h, IsTeichmullerPoint h → ∃ b, ∀ m, F h m = 2⁻¹ * φ (C.coord h) m + b)
    (hu : IsFormulaFamily Q k F u) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∃ a : ℂ, ∀ s ∈ Q.smoothSections k, moduliOperator Q C X Y W φ ψ k y i s =
      u (C.lift (y + (0 : ℝ) • EuclideanSpace.single i 1))
        (markingVelocity (fun τ => C.lift (y + τ • EuclideanSpace.single i 1)) 0) s + a • s := by
  let := Q.charted
  obtain ⟨u₀, hu₀⟩ := exists_isFormulaFamily_of_contDiff (Q := Q) C
    (fun m => contMDiff_iff_contDiff.1
      (h.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))) h.two_mul_eq k
  have hc := C.isSmoothMarkingCurve_line y (EuclideanSpace.single i 1)
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_isFormulaFamily h hu₀ hu hF hc 0
  refine ⟨-a, fun s hs => ?_⟩
  have h1 := h.apply_eq_sum hu₀ hc 0 hs
  rw [dcoord_line] at h1
  have h2 : moduliOperator Q C X Y W φ ψ k (C.coord (C.lift (y + (0 : ℝ) •
      EuclideanSpace.single i 1))) i s = moduliOperator Q C X Y W φ ψ k y i s := by
    rw [C.coord_lift, zero_smul, add_zero]
  rw [ha s hs, h1, neg_smul, add_neg_cancel_right, ← h2]
  simp [PiLp.single_apply]

/-- **Twist invariant data** for Hitchin's formula on the irreducible locus: a Hamiltonian frame of
functions that the twists permute, and invariant logarithms `φ` of the densities of the Kähler forms
and potentials `ψ`. -/
structure IsInvariantFrame (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N) (r : ℕ)
    (H : Fin q → irreducibleModuli g n d → ℝ)
    (X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ) : Prop
    extends IsFormulaFrame Q C (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ where
  isDensityFamily : IsDensityFamily Q C r φ
  isPotentialFamily : IsPotentialFamily Q C r φ ψ
  exists_perm : ∀ χ : Fin g × Fin 2 → ZMod n,
    ∃ σ : Equiv.Perm (Fin q), ∀ i m, H (σ i) (twistModuli χ m) = H i m
  density_twist : ∀ y χ m, φ y (twistModuli χ m) = φ y m
  potential_twist : ∀ y a χ m, ψ y a (twistModuli χ m) = ψ y a m

/-- Hitchin's formula on the irreducible locus gives operators with the properties of the operators
of his connection if these keep holomorphic sections continuous. -/
theorem IsInvariantFrame.isCoordinateFormula (h : IsInvariantFrame Q C r H X Y W φ ψ)
    (hr : moduliDim g n = 2 * r)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : ∀ h, IsTeichmullerPoint h → ∃ b, ∀ m, F h m = 2⁻¹ * φ (C.coord h) m + b)
    (hu : IsFormulaFamily Q k F u) (hext : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), HasContinuousExtension (fun p : IrrTotal Q => p.1)
        (u (c t) (markingVelocity c t) s)) :
    IsCoordinateFormula Q C k (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ := by
  refine ⟨h.toIsFormulaFrame, isCoordinateFamily_of_hasContinuousExtension h.isHamiltonianFrame
    h.isDensityFamily h.isPotentialFamily h.exists_perm h.density_twist h.potential_twist hr k
    fun y i s hs => ?_⟩
  have hc := C.isSmoothMarkingCurve_line y (EuclideanSpace.single i 1)
  have h0 : y + (0 : ℝ) • EuclideanSpace.single i 1 = y := by rw [zero_smul, add_zero]
  obtain ⟨a, ha⟩ := exists_moduliOperator_eq_add_smul h.toIsFormulaFrame hF hu y i
  obtain ⟨G, hG, hGs⟩ := hext _ hc 0 s (by
    beta_reduce
    convert hs)
  obtain ⟨G', hG', hGs'⟩ := hs.2.2
  refine ⟨fun x => G x + a * G' x, hG.add (continuous_const.mul hG'), fun p => ?_⟩
  rw [ha s hs.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hGs, ← hGs']

section

variable (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
    HasNoInvariantField Q hh)
  (hexact : letI := Q.charted
    letI := Q.isManifold
    ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 (moduliDim g n)) γ →
      Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 → ∃ f : irreducibleModuli g n d → ℝ,
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
          ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w])

include hQ hexact

/-- Functions on the irreducible locus without Levi form are constant, where closed one-forms are
exact and no holomorphic vector field but zero is invariant under the twists. -/
theorem exists_eq_const_of_levi (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (f : irreducibleModuli g n d → ℝ) (hf : Q.IsSmoothFunction f)
    (hl : letI := Q.charted
      ∀ m, ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ), m ∈ c.source ∧
        IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c ∧
          levi (fun y => f (c.symm y)) (c m) = 0) : ∃ a, ∀ m, f m = a :=
  letI := Q.charted
  letI := Q.isManifold
  exists_forall_eq_of_levi_eq_zero (J := fun m => (Q.complexStructureData h hh m).1) hexact
    (exists_eq_const (hQ h hh)) hf fun m => ⟨r, hl m⟩

/-- **Hitchin's connection and his formula** on the irreducible locus, for given invariant data. -/
theorem hasHeatLaws_iff_hasFormula (h : IsInvariantFrame Q C r H X Y W φ ψ)
    (hr : moduliDim g n = 2 * r) (hn : 2 ≤ n) :
    HasHeatLaws Q k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      (∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        HasContinuousExtension (fun p : IrrTotal Q => p.1) (u (c t) (markingVelocity c t) s)) ∧
      ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        (∃ a : ℂ, ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k (c t) (hc.1 t) O, ∀ p ∈ O,
          u (c t) (markingVelocity c t) s p = uG (c t) (markingVelocity c t) s p + a * s p) ∧
        ∀ s ∈ Q.smoothSections k, ∀ f, Q.IsSmoothFunction f → ∀ p, f (Q.projIrr p) = 0 →
          u (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
            uG (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p := by
  let := Q.charted
  let := Q.isManifold
  have hc1 := fun h' hh => exists_eq_const (hQ h' hh)
  have hc2 := exists_eq_const_of_levi (r := r) hQ hexact
  refine ⟨fun hu => ?_, fun ⟨hu, hΨ, hext, uG, hG, hval⟩ => ?_⟩
  · have h1 : IsCoordinateFormula Q C k (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ :=
      ⟨h.toIsFormulaFrame, isCoordinateFamily_of_hasHeatLaws h.isHamiltonianFrame h.isDensityFamily
        h.isPotentialFamily hr h.exists_perm h.density_twist h.potential_twist hQ hc1 hu⟩
    obtain ⟨uG, hG, hG', -⟩ := exists_hasFormula h.isDensityFamily hr h1 hn
    obtain ⟨-, h2, h3⟩ := (hasHeatLaws_iff hQ hc1 fun c hc t =>
      isOperatorAt_of_hasHeatLaws hG' hc t).1 hu
    exact ⟨hu.toIsOperatorForm, h2, hu.continuous_extension, uG, hG, h3⟩
  · obtain ⟨F, hF, hFφ⟩ := hG.exists_isFormulaFamily h.isDensityFamily hr hn hc2
      h.isHamiltonianFrame
    have h1 := h.isCoordinateFormula hr hFφ hF fun c hc t s hs => by
      obtain ⟨a, ha⟩ := (hval c hc t).1
      obtain ⟨G, hG', hGs⟩ := hext c hc t s hs
      obtain ⟨G', hG'', hGs'⟩ := hs.2.2
      exact ⟨fun x => G x - a * G' x, hG'.sub (continuous_const.mul hG''), fun p => by
        beta_reduce
        rw [hGs, hGs', ha _ isOpen_univ s ⟨hs.1, fun q _ => hs.2.1 q⟩ p trivial,
          add_sub_cancel_right]⟩
    exact (hasHeatLaws_iff hQ hc1 fun c hc t =>
      isOperatorAt_of_hasFormula h.isDensityFamily hr hn hc2 hG h1 hc t).2
        ⟨hu, hΨ, hval⟩

end

end HitchinSingular

end
