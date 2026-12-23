import Canon.GPPV.Proofs.Invariance
import Canon.Lemmas.GukovManolescu.SurgeryFormula
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Formula
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Homology
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.KnotLabels
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Presentation
import Canon.FurtherTheorems.PlumbedSurgery.Statements

/-!
# Dehn surgery on plumbed knots: proof

The series of a plumbed knot is the lattice sum of the tree with one more edge at the vertex of the
knot, and the surgery formula for such sums gives the q-series of the surgeries.

## Main results

* `FurtherTheorems.PlumbedSurgery.exists_zhatCoeff_eq_laplaceCoeff_proved`
-/

open scoped Manifold ContDiff

open Matrix Plumbing GukovManolescu

namespace FurtherTheorems.PlumbedSurgery

variable {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {m : ℤ}

/-- The series of a plumbed knot is given by its coefficients, which are lattice sums over the
labels of the tree with one more edge. -/
theorem exists_coeff_knotSeries (hneg : Γ.IsNegativeDefinite) (hdet : IsUnit Γ.linkingMatrix.det) :
    ∃ σ d₀ : ℚ, (σ = 1 ∨ σ = -1) ∧ ∀ k e,
      (knotSeries (Γ.attachChain v ![m]) (Fin.last s) k).coeff e =
        σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧
          Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l := by
  have h := exists_selfConjugate (v := v) (m := m) hdet
  obtain ⟨φ, hφ⟩ := Γ.exists_plumbingSeries v hneg hdet
    (-(-1) ^ ((Γ.attachChain v ![m]).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia)
    ((3 * (((Γ.attachChain v ![m]).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) -
      ∑ i, ((Γ.attachChain v ![m]).weight i : ℚ)) / 4)
  have hk (k : ℤ) : complementCoeff (Γ.attachChain v ![m]) (Fin.last s) h.choose 0 k =
      (φ k).coeff := funext fun e =>
    (complementCoeff_eq hdet h.choose_spec.1 h.choose_spec.2 k e).trans (hφ k e).symm
  refine ⟨_, _, ?_, fun k e => (congrArg (HahnSeries.coeff · e) ?_).trans (hφ k e)⟩
  · rw [neg_inj, neg_eq_iff_eq_neg, or_comm]
    exact neg_one_pow_eq_or ℚ _
  · rw [knotSeries, dif_pos h, complementSeries, dif_pos (hk k ▸ (φ k).isPWO_support)]
    exact HahnSeries.ext (hk k)

/-- **The Dehn surgery formula for plumbed knots**, proved.

Route: that the surgery is plumbed, by the chain of the solid torus, is
`exists_isPlumbingPresentation_attachChain`; that the series of the knot converges is
`exists_coeff_knotSeries`, from its terms in `complementCoeff_eq`, and its symmetry is
`Plumbing.Graph.plumbingSeries_neg`.  Departs from the paper at the gluing formula and the series of
the solid torus, which are not used: the theorem `surgery_formula_neg` compares the two lattice
sums, by elimination along the chain (`exists_chain_elimination`).  The Seifert framing enters by
`framing_eq`, and the conjugation of spinᶜ structures by `laplaceCoeff_neg` and
`Plumbing.Graph.zhatCoeff_neg`.  That other trees of the surgery have the same series is the
invariance under blow-ups, `Plumbing.Graph.zhatCoeff_eq_of_isBlowUp_proved`. -/
theorem exists_zhatCoeff_eq_laplaceCoeff_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K) (hU : U.IsZeroFramed)
    {s : ℕ} (Γ : Plumbing.Graph s) (hΓ : Γ.IsNegativeDefinite) (v : Fin s) (m : ℤ)
    (hK : FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (p : ℤ) (r : ℕ) (hp : p ≠ 0) (hr : 0 < r) (hpr : IsCoprime p (r : ℤ))
    (hN : Manifold3.IsOrientedDehnSurgery o U (fun _ => p) (fun _ => (r : ℤ)) oN)
    {n : ℕ} (w : Fin (n + 1) → ℤ)
    (hw : ChernSimons.IsSurgeryChain (p + r * m) r (List.ofFn w)) :
    (∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (n + 1)))
        (V : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        (Γ.attachChain v w).IsPlumbingPresentation V oN φ) ∧
      ((Γ.attachChain v w).IsWeaklyNegativeDefinite →
        ∃ (ε : ℤˣ) (d : ℚ), ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
          IsLaplaceDefined p r (surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a)
            (surgerySeries r (knotSeries (Γ.attachChain v ![m]) (Fin.last s))) ∧
          (∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
            laplaceCoeff p r (surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a)
              (surgerySeries r (knotSeries (Γ.attachChain v ![m]) (Fin.last s))) (e - d)) ∧
          ∀ (t : ℕ) (Δ : Plumbing.Graph t) (b : Fin t → ℤ),
            Plumbing.BlowUpEquivalent (Γ.attachChain v w) a Δ b →
              ∀ e : ℚ, Δ.zhatCoeff b e = (Γ.attachChain v w).zhatCoeff a e) := by
  refine ⟨exists_isPlumbingPresentation_attachChain hK hN hw.2.2, fun hweak => ?_⟩
  have hdet := isUnit_det_linkingMatrix hK hM
  have hm : (m : ℚ) = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v := by
    have h := framing_eq hK hdet.ne_zero (U.isZeroFramed_iff_forall_hasFraming_zero.1 hU 0)
    push_cast at h
    linarith
  obtain ⟨σ, d₀, hσ, hφ⟩ := exists_coeff_knotSeries (v := v) (m := m) hΓ hdet
  have heven := surgerySeries_neg (Graph.plumbingSeries_neg hφ) r
  obtain ⟨ε, d, -, -, -, h⟩ := surgery_formula_neg hdet hσ hφ hp hr hpr w hweak
    (eq_seifertCoefficient hdet.ne_zero hm hr hw.2.2) rfl
  refine ⟨ε, d, fun a ha => ?_⟩
  have hb : -(p * (((Γ.attachChain v w).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
      fun i => (a i : ℚ)) (Fin.natAdd s 0)) / 2 =
      -surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a := by
    rw [surgeryLabel]
    ring
  obtain ⟨h1, h2⟩ := h a ha
  simp only [hb] at h1 h2
  refine ⟨neg_neg (surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a) ▸
    isLaplaceDefined_neg heven h1, fun e => by rw [h2, laplaceCoeff_neg heven],
    fun t Δ b hb e => ?_⟩
  rw [← Δ.zhatCoeff_neg, ← Graph.zhatCoeff_neg _ a]
  exact Graph.zhatCoeff_eq_of_isBlowUp_proved.2 _ _ _ _ _ _ hb e

end FurtherTheorems.PlumbedSurgery
