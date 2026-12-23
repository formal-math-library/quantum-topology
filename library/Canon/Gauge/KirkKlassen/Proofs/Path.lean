/-
Proof of the path formula of Kirk and Klassen for `SU(2)`.
-/
import Canon.Gauge.KirkKlassen.Proofs.Frames
import Canon.Gauge.KirkKlassen.Proofs.Invariant
import Canon.Gauge.KirkKlassen.Statements
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Gauge.KirkKlassen.PathFormula

/-!
# The path formula of Kirk and Klassen

The invariants of the two ends are the values of `Gauge.exists_frameInvariant` at parameters of
the path, whose increment is `-2 ∫ β α'` by `Gauge.sub_eq_neg_two_integral_of_path`.

## Main result

* `Gauge.chernSimonsInvariant_sub_eq_neg_two_integral_proved`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set

noncomputable section

namespace Gauge

open Matrix (specialUnitaryGroup)
open FundamentalGroup (gridLoop)

/-- An invariant of a representation is one of its conjugates. -/
theorem IsChernSimonsInvariant.conj {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation I M} {x₀ : M} {n : ℕ}
    {ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin n) ℂ} {c : AddCircle (1 : ℝ)}
    (h : IsChernSimonsInvariant o ρ c) (g : specialUnitaryGroup (Fin n) ℂ) :
    IsChernSimonsInvariant o ((MulAut.conj g).toMonoidHom.comp ρ) c := by
  obtain ⟨A, k, hA, hk, hc⟩ := h
  refine ⟨A, k * g⁻¹, hA, ?_, hc⟩
  convert hk using 1
  refine MonoidHom.ext fun γ => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- **The path formula of Kirk and Klassen for `SU(2)`**, proved.

Route: the page cites Kirk and Klassen, who put flat connections into a normal form at the boundary
torus, extend them over the solid torus and integrate the derivative of the functional.  The normal
form is `Gauge.FrameCover.blendConnection_eq_tubeNormalForm`, the flat connection over the solid
torus `Gauge.exists_isFlat_of_tubeNormalForm`, the derivative
`Gauge.fderiv_chernSimons_re_of_tubeNormalForm`, the invariance modulo integers
`Gauge.GaugeEquivalent.exists_int_chernSimons` and so the uniqueness of the invariant
`Gauge.existsUnique_isChernSimonsInvariant`; the topology is
`Knot.Tube.exists_monoidHom_comp_map_exterior_eq`.  Departure: the paper differentiates along a
smooth lift of the path to flat connections, which a continuous path need not have, so instead the
invariant is extended to a function of finitely many values of the representation
(`Gauge.exists_frameInvariant`) with differential `-2 b da` at representations, and constancy
follows from a null-image lemma (`Gauge.sub_eq_neg_two_integral_of_path`). -/
theorem chernSimonsInvariant_sub_eq_neg_two_integral_proved
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation oY) (x₀ : T.exterior) (hx₀ : (x₀ : Y) = T 0 (0, 1))
    (m l : Path x₀ x₀)
    (hm : ∀ s : unitInterval,
      (m s : Y) = T 0 (0, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)))
    (hl : ∀ s : unitInterval, (l s : Y) = T 0 (-(2 * Real.pi * (s : ℝ)), 1))
    (incl : C(T.exterior, Y)) (hincl : ∀ x, incl x = x) :
    T.exterior ∪ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) = univ ∧
    (∀ σ : FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      σ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
        ∃ σY : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
          σY.comp (FundamentalGroup.map incl x₀) = σ) ∧
    (∀ σY : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃! c, IsChernSimonsInvariant oY σY c) ∧
    ∀ (ρ : ℝ → FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (α β : ℝ → ℝ),
      (∀ γ, ContinuousOn (fun t => ρ t γ) (Icc 0 1)) →
      IsPiecewiseContDiffOn α 0 1 → IsPiecewiseContDiffOn β 0 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((g * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) * g⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) * g⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))]) →
      ρ 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
      ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
      ∀ (ρ₀ ρ₁ : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (c₀ c₁ : AddCircle (1 : ℝ)),
        ρ₀.comp (FundamentalGroup.map incl x₀) = ρ 0 →
        ρ₁.comp (FundamentalGroup.map incl x₀) = ρ 1 →
        IsChernSimonsInvariant oY ρ₀ c₀ → IsChernSimonsInvariant oY ρ₁ c₁ →
          c₁ - c₀ = ((-2 * ∫ t in (0 : ℝ)..1, β t * deriv α t : ℝ) : AddCircle (1 : ℝ)) := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨T.exterior_union_image_closedBall,
    fun σ hσ => T.exists_monoidHom_comp_map_exterior_eq m hm incl hincl σ hσ,
    fun σY => existsUnique_isChernSimonsInvariant oY σY,
    fun ρ α β hρ hα hβ hex hm₀ hm₁ ρ₀ ρ₁ c₀ c₁ hρ₀ hρ₁ hc₀ hc₁ => ?_⟩
  have h0 : torusPoint T (0, 0) = x₀ := Subtype.ext (by simp [torusPoint, hx₀])
  obtain ⟨N, c, Φ, hP1, hP2⟩ := exists_frameInvariant oY T hT h0
  have hμ : m = gridLoop (continuous_torusPoint T) (torusPoint_add_one_left T)
      (torusPoint_add_one_right T) h0 1 0 := Path.ext <| funext fun s => Subtype.ext <| by
    rw [hm, FundamentalGroup.gridLoop_apply]
    simp [torusPoint]
  have hν : l = gridLoop (continuous_torusPoint T) (torusPoint_add_one_left T)
      (torusPoint_add_one_right T) h0 0 1 := Path.ext <| funext fun s => Subtype.ext <| by
    rw [hl, FundamentalGroup.gridLoop_apply]
    simp [torusPoint]
  set μ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)
  set ν := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)
  let param : (FundamentalGroup T.exterior x₀ →* specialUnitaryGroup (Fin 2) ℂ) →
      specialUnitaryGroup (Fin 2) ℂ → ℝ → ℝ → FrameParam N := fun σ g x y =>
    (x, y, fun i => ((g * σ (c i) * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ))
  have hparam : ∀ σ g (x y : ℝ),
      ((g * σ μ * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * x),
            Complex.exp (-(2 * Real.pi * Complex.I * x))] ∧
        ((g * σ ν * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * y),
            Complex.exp (-(2 * Real.pi * Complex.I * y))] →
      IsParamOf h0 c ((MulAut.conj g).toMonoidHom.comp σ) (param σ g x y) := by
    intro σ g x y h
    exact ⟨fun k => rfl, hμ ▸ Subtype.ext (h.1.trans (coe_torusAngle x).symm),
      hν ▸ Subtype.ext (h.2.trans (coe_torusAngle y).symm)⟩
  obtain ⟨ga, gb, hga, hgb, h⟩ := sub_eq_neg_two_integral_of_path c μ ν
    (Φ := fun σ g x y => Φ (param σ g x y))
    (fun σ g x y hσ => by
      obtain ⟨U, F, hU, hmem, hF, hUF⟩ := hP1 _ _ (hparam σ g x y hσ)
      exact ⟨U, F, hU, hmem, hF, fun σ' g' x' y' hσ' hx => hUF _ _ (hparam σ' g' x' y' hσ') hx⟩)
    zero_le_one ρ hρ hα hβ hex
  -- an end that kills the meridian has an integer angle and the invariant of its extension
  have key : ∀ t g (σY : FundamentalGroup Y (incl x₀) →* specialUnitaryGroup (Fin 2) ℂ) c',
      ρ t μ = 1 →
      ((g * ρ t μ * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g * ρ t ν * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))] →
      σY.comp (FundamentalGroup.map incl x₀) = ρ t → IsChernSimonsInvariant oY σY c' →
      Φ (param (ρ t) g (α t) (β t)) = c' := by
    intro t g σY c' hone hg hσY hc'
    obtain ⟨k, hk⟩ : ∃ k : ℤ, α t = k := by
      have h00 := congrFun (congrFun hg.1 0) 0
      rw [hone, mul_one, mul_inv_cancel] at h00
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (by simpa using h00.symm)
      have h : (α t : ℂ) = k :=
        mul_left_cancel₀ Complex.two_pi_I_ne_zero (hk.trans (mul_comm _ _))
      exact ⟨k, by exact_mod_cast h⟩
    refine hP2 _ _ k (hparam (ρ t) g _ _ hg) hk incl hincl
      ((MulAut.conj g).toMonoidHom.comp σY) c' ?_ (hc'.conj g)
    rw [MonoidHom.comp_assoc, hσY]
  rw [← key 1 gb ρ₁ c₁ hm₁ hgb hρ₁ hc₁, ← key 0 ga ρ₀ c₀ hm₀ hga hρ₀ hc₀]
  exact h

end Gauge
