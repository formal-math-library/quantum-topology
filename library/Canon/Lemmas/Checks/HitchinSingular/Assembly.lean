/-
Hitchin's operators on the irreducible locus and the laws of the heat equation.
-/
import Canon.Lemmas.Checks.HitchinSingular.Constants
import Canon.Lemmas.Checks.HitchinSingular.Equivalence
import Canon.Lemmas.Checks.HitchinSingular.Potential
import Canon.Lemmas.Supplements.PrequantumIntegrality.Irreducible
import Canon.Lemmas.Supplements.QuantumRep.HitchinExists

/-!
# Hitchin's operators on the irreducible locus

Hitchin's formula on the irreducible locus of a moduli space gives operators with the properties of
the operators of his connection, where the formula in coordinates of Teichmüller space does so for
one family of potentials and a function without Levi form is constant.

## Main results

* `HitchinSingular.exists_hasFormula`: there are such operators.
* `HitchinSingular.isOperatorAt_of_hasFormula`: their properties.
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin FurtherNotions.ExplicitFormula QuantumRep.SUn
open Bundle Supplements FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

section

variable {g n N q r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} (hφ : IsDensityFamily Q C r φ)
  (hr : moduliDim g n = 2 * r)

include hφ hr

/-- The densities of a family solve the equation of the Ricci potentials. -/
theorem solvesRicciEquation_of_isDensityFamily {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {γ : letI := Q.charted
      letI := Q.isManifold
      ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y)) :
    letI := Q.charted
    letI := Q.isManifold
    SolvesRicciEquation γ (Q.J h hh) Q.hitchinForm n fun m => -(2⁻¹ * φ (C.coord h) m) := by
  let := Q.charted
  let := Q.isManifold
  have h1 : Q.IsSmoothFunction (φ (C.coord h)) :=
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 : Q.IsSmoothFunction fun m => -(2⁻¹ * φ (C.coord h) m) := (contMDiff_const.mul h1).neg
  refine ⟨h2, fun m X Y =>
    ⟨hγ m X Y, (ricciTensor_eq_iff_levi Q hh hr hγ h2).2 (fun m => ?_) m X Y⟩⟩
  obtain ⟨c, hm, hc⟩ := exists_moduliChart (Q := Q) hr hh m
  refine ⟨c, hm, hc, ?_⟩
  simp only [neg_neg, mul_inv_cancel_left₀ (two_ne_zero' ℝ)]
  refine hφ.levi_logDensity (C.coord h) c.symm (c m) ?_
  rw [← funext (complexStructure_eq_lift (C := C) (fun h h' e => complexStructure_congr Q e) hh)]
  exact hc.isHolomorphicParam (c.map_source hm)

/-- The solutions of the equation of the Ricci potentials are determined up to constants, where a
function without Levi form is constant. -/
theorem exists_neg_eq_add {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hconst : letI := Q.charted
      ∀ f : irreducibleModuli g n d → ℝ, Q.IsSmoothFunction f →
        (∀ m, ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ), m ∈ c.source ∧
          IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c ∧
            levi (fun y => f (c.symm y)) (c m) = 0) → ∃ a, ∀ m, f m = a)
    {γ : letI := Q.charted
      letI := Q.isManifold
      ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    {F : irreducibleModuli g n d → ℝ} (hF : letI := Q.charted
      letI := Q.isManifold
      SolvesRicciEquation γ (Q.J h hh) Q.hitchinForm n F) :
    ∃ b, ∀ m, -F m = 2⁻¹ * φ (C.coord h) m + b := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have h1 : Q.IsSmoothFunction (φ (C.coord h)) :=
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 : Q.IsSmoothFunction fun m => 2 * -F m := contMDiff_const.mul hF.1.neg
  obtain ⟨a, ha⟩ := hconst (fun m => 2 * -F m - φ (C.coord h) m) (h2.sub h1) fun m => by
    obtain ⟨c, hm, hc, hl⟩ := (ricciTensor_eq_iff_levi Q hh hr (fun m X Y => (hF.2 m X Y).1) hF.1).1
      (fun m X Y => (hF.2 m X Y).2) m
    refine ⟨c, hm, hc, levi_sub_eq_zero (isKahlerForm_form Q hh) h2 h1 hc hm (hl.trans ?_)⟩
    refine (hφ.levi_logDensity (C.coord h) c.symm (c m) ?_).symm
    rw [← funext (complexStructure_eq_lift (C := C) (fun h h' e => complexStructure_congr Q e) hh)]
    exact hc.isHolomorphicParam (c.map_source hm)
  exact ⟨2⁻¹ * a, fun m => by rw [← ha m]; ring⟩

variable {k : ℕ+} {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  (h : IsCoordinateFormula Q C k (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ)

include h

/-- **Hitchin's operators exist** on the irreducible locus, and they have the laws of the heat
equation. -/
theorem exists_hasFormula (hn : 2 ≤ n) : ∃ uG, HasFormula Q k uG ∧ HasHeatLaws Q k uG ∧
    IsFormulaFamily Q k (fun h m => 2⁻¹ * φ (C.coord h) m) uG := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨u, hu⟩ := exists_isFormulaFamily_of_contDiff (Q := Q) C (fun m => contMDiff_iff_contDiff.1
    (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))) h.two_mul_eq k
  obtain ⟨γ, hγ⟩ := exists_hitchinMetrics Q
  refine ⟨u, ⟨γ, fun h m => -(2⁻¹ * φ (C.coord h) m), k * ampleMultiple n d,
    fun m => (hasLevel_iff Q hn m).2 rfl m,
    fun h hh => solvesRicciEquation_of_isDensityFamily hφ hr hh (hγ h hh),
    (isFormulaFamily_neg_iff h.isHamiltonianFrame hγ).2 ?_⟩, h.hasHeatLaws hu, hu⟩
  exact hu.congr fun h _ => funext fun m => (neg_neg _).symm

end

section

variable {g n N q r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} (hφ : IsDensityFamily Q C r φ)
  (hr : moduliDim g n = 2 * r) (hn : 2 ≤ n)
  (hconst : letI := Q.charted
    ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (f : irreducibleModuli g n d → ℝ), Q.IsSmoothFunction f →
        (∀ m, ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ), m ∈ c.source ∧
          IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c ∧
            levi (fun y => f (c.symm y)) (c m) = 0) → ∃ a, ∀ m, f m = a)
  {k : ℕ+} {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  {uG : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hG : HasFormula Q k uG)

include hφ hr hn hconst hG

/-- The potentials of Hitchin's formula on the irreducible locus are, up to constants, those of one
family, where a function without Levi form is constant. -/
theorem HasFormula.exists_isFormulaFamily (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W) :
    ∃ F, IsFormulaFamily Q k F uG ∧
      ∀ h, IsTeichmullerPoint h → ∃ b, ∀ m, F h m = 2⁻¹ * φ (C.coord h) m + b := by
  have : NeZero n := ⟨by lia⟩
  obtain ⟨γ, F, κ, hκ, hF', hG⟩ := hG
  obtain ⟨ρ⟩ := nonempty_irreducibleRep Q.two_le_genus d
  obtain rfl := (hasLevel_iff Q hn ρ.toModuli).1 hκ
  exact ⟨fun h m => -F h m,
    (isFormulaFamily_neg_iff hF fun h hh m X Y => ((hF' h hh).2 m X Y).1).1 hG,
    fun h hh => exists_neg_eq_add hφ hr hh (hconst h hh) (hF' h hh)⟩

/-- **Hitchin's operators on the irreducible locus** have the properties of the operators of his
connection, where a function without Levi form is constant. -/
theorem isOperatorAt_of_hasFormula
    (h : IsCoordinateFormula Q C k (fun h m => 2⁻¹ * φ (C.coord h) m) H X Y W φ ψ)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    IsOperatorAt Q k (c t) (hc.1 t) (Q.complexStructureVariation c hc t)
      (uG (c t) (markingVelocity c t)) := by
  obtain ⟨u, -, hu, hu'⟩ := exists_hasFormula hφ hr h hn
  obtain ⟨F, hF, hFφ⟩ := hG.exists_isFormulaFamily hφ hr hn hconst h.isHamiltonianFrame
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_isFormulaFamily h.toIsFormulaFrame hu' hF hFφ hc t
  exact isOperatorAt_of_eq_add_smul (isOperatorAt_of_hasHeatLaws hu hc t) ha

end

end HitchinSingular

end
