/-
The equation of the Ricci potential on the irreducible locus.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.ModuliPotential

/-!
# The equation of the Ricci potential

For the metric in Hitchin's formula the equation `Ric = 2nη + 2√-1∂∂̄F` of the Ricci potential on
the irreducible locus says that the density `exp (-2F)` times the volume form has a multiple of the
metric as Levi form.

## Main result

* `HitchinSingular.ricciTensor_eq_iff_levi`
-/

open Bundle FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace HitchinSingular

variable {g n r : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)

/-- **The equation of the Ricci potential** in holomorphic charts of the irreducible locus. -/
theorem ricciTensor_eq_iff_levi (hr : moduliDim g n = 2 * r) {γ : letI := Q.charted
      letI := Q.isManifold
      ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y))
    {F : irreducibleModuli g n d → ℝ} (hF : Q.IsSmoothFunction F) :
    letI := Q.charted
    letI := Q.isManifold
    (∀ m X Y, Riemannian.ricciTensor γ m X (Q.J h hh m Y) =
      2 * n * Q.hitchinForm m X Y + Manifold.extDeriv (𝓡 (moduliDim g n))
        (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          (-(mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) F y).comp (Q.J h hh y))) m ![X, Y]) ↔
    ∀ m, ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ), m ∈ c.source ∧
      IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c ∧
        levi (logDensity (𝓡 (moduliDim g n)) Q.form (fun x => 2 * -F x) c.symm) (c m) =
          (-2 * Nat.gcd n d.val : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c m) := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨K, hK, ric, hric⟩ := exists_isRicciForm_moduli Q hr hh
  have ha : (0 : ℝ) < ampleMultiple n d := by linarith [ampleMultiple_pos Q]
  have hn : (ampleMultiple n d : ℝ) * ricciConstant n d = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n d.val)
  have hl : n * (ampleMultiple n d : ℝ)⁻¹ = ricciConstant n d := by
    rw [← hn]
    field_simp
  have hKf : IsKahlerForm (𝓡 (moduliDim g n)) (fun x => K.J x) Q.form := by
    rw [hK]
    exact isKahlerForm_form Q hh
  have h1 := ricciTensor_eq_iff (hitchinMetric_apply Q hh hγ K hK) hric hl (hitchinForm_eq Q) hF
  rw [hK] at h1
  refine h1.trans ⟨fun h m => ?_, fun h => ?_⟩
  · obtain ⟨c, hm, hc⟩ := exists_moduliChart (Q := Q) hr hh m
    refine ⟨c, hm, hc, levi_logDensity_of_ric_eq (K := K) ?_ hKf (fun _ _ _ => rfl)
      (c.map_source hm) hric hF.neg h⟩
    rw [hK]
    exact hc
  · refine ric_eq_of_levi (r := r) hKf (fun _ _ _ => rfl) hric hF.neg fun m => ?_
    rw [hK]
    exact h m

end HitchinSingular

end
