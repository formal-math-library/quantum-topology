/-
A uniform inverse near the turned spliced section in the glued chart family at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCoefficientsClose
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerInverse

/-!
# The inverse in the glued family at the middle vertex

The coefficients of the equation in the glued chart family are, turned back and moved, near those
of the disc and of the triangle turned back.  So near the turned spliced section a form that is
positive on the kernel vector of the disc completes the linearisation of the equation with one
bound of the inverse for all high levels and late necks.

## Main results

* `FarFloer.Signs.IsJoinedCorner.isJoinedPieces`: the two are joined pieces.
* `FarFloer.Signs.IsJoinedCorner.exists_corner_inverse`: the inverse.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Coefficients)
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- Deep at the middle vertex the family is the path of that vertex. -/
theorem exists_family_eq_corner_path
    (hS : IsTriangleSetting Tα Tβ Tγ x y' v Jab Jbc Jac K) :
    ∃ T₀ : ℝ, ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 < -T₀ →
      K (trianglePoint q) = Jbc (cornerCoordinate q).1 := by
  obtain ⟨T₀, -, -, hlate⟩ := hS.late
  refine ⟨|T₀| + 1, fun q hq hq' => ?_⟩
  obtain ⟨-, hmem, -, hback, -, hle, -⟩ := deep_facts hq (.inl (by linarith [abs_nonneg T₀]))
  have h := hlate _ hmem (hle.trans (by linarith [le_abs_self T₀]))
  rw [hback, Orientation.stripPoint_eq_stripMap] at h
  exact h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
  [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p (G k)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The disc and the triangle turned back are joined pieces.** -/
theorem IsJoinedCorner.isJoinedPieces
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {R₀ : ℝ} (hR₀ : R < R₀) (hrad : ∀ k, (P k).coeff.radius = r)
    (hb : ∀ q w, (P false).coeff.b q w =
      scaledZero ∅ (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w)) :
    IsJoinedPieces P R₀ where
  radius_eq := by rw [hrad, hrad]
  zero_end := by
    filter_upwards [ae_mem_puncturedStrip (vertexPunctures (!false))] with q hq ht
    rw [hb]
    exact smul_eq_zero_of_right _ (chartB_comp_zero_eq_zero h.snd (Θ := id)
      differentiableAt_id hq.1 (hR₀.trans_le (ht.trans (le_abs_self _))) _)
  small k ε hε := by
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' (P k).sol hε
    refine ⟨T, ?_⟩
    filter_upwards [ae_mem_puncturedStrip (vertexPunctures (!k)), (P k).isStoredJets (P k).sol,
      rep_ae_eq (P k).sol] with q hq hs hr' ht
    rw [hs.1, hr']
    refine hT q hq (Or.inl (ht.trans ?_))
    cases k <;> simp [endHeight, le_abs_self, neg_le_abs]

/-- **The inverse at the middle vertex.**  A form positive on the kernel vector of the disc
completes, for high levels and late necks, the linearisations near the turned spliced section in
the glued family with one bound of the inverse and one of the coefficients. -/
theorem IsJoinedCorner.exists_corner_inverse [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hS : IsTriangleSetting Tα Tβ Tγ x y' v Jab Jbc Jac K) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r) (hreg : ∀ k, (P k).IsNondegenerate)
    (ha : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hb : ∀ q w, (P false).coeff.b q w =
      scaledZero ∅ (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    {c₁ : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)} {B₀ : ℝ}
    (hturn : IsTurnedCoeff (P true).coeff c₁)
    (hc₁a : ∀ q w, c₁.a q w = triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hc₁b : ∀ q w, c₁.b q w =
      scaledZero {(0 : ℝ)} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hc₁0 : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ‖c₁.b q 0‖ ≤ B₀)
    {π₀ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π₀ ξ = 0)
    {xD : PuncturedSections d (isSpaced_vertexPunctures (!false)) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall xD = 0) (hπ : π₀ xD = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep xD p₀)) :
    ∃ M C : ℝ, ∃ δ₀ > 0, ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ᶠ T : ℝ in atTop,
      ∀ hL : IsLongNeck (fun k => vertexPunctures (!k)) (T - Real.log 2 / (2 * π)),
      ∃ c : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
        (c.bound ≤ C ∧ c.radius = r ∧
          (∀ q w, c.a q w = triangleLead (glueCornerChart N T g Φ₁ Φ₂)
            (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
          ∀ q w, c.b q w = scaledZero {(0 : ℝ)}
            (triangleZero (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              q (0, w)) ∧
        ∀ g₀ : PuncturedSections d isSpaced_zero p, (∀ q, ‖rep g₀ q‖ ≤ r / 2) →
          ‖g₀ - turnedFrame hL (gluedSection P hL)‖ ≤ δ₀ →
          ∃ E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
              Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ,
            (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
              ℓ (rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) ∧
            ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
              PuncturedSections d isSpaced_zero p)‖ ≤ M := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨T₀, hK⟩ := exists_family_eq_corner_path hS
  obtain ⟨B, hB⟩ := h.exists_corner_coefficients (P := P) (R₀ := R + 2) hS.almostComplex_bc hS.coeff
    hK rfl rfl hrad hr (by linarith) ha hb hturn (hturn.radius.trans (hrad true)) hc₁a hc₁b hc₁0
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := isSpaced_singleton) hp hp'
  have hst : IsStoredJets J := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  obtain ⟨M, δ, hδ, hM⟩ := exists_turned_glued_inverse P hp hp'
    (h.isJoinedPieces hp hp' (by linarith : R < R + 2) hrad hb) hrad hreg B hfun hx hπ hp₀ hpos hst
  obtain ⟨N₀, hN₀⟩ := hB δ hδ
  refine ⟨M, B, δ, hδ, N₀, fun N hN => ?_⟩
  have hshift : Tendsto (fun T : ℝ => T - Real.log 2 / (2 * π)) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop
      (-(Real.log 2 / (2 * π))) tendsto_id
  filter_upwards [hN₀ N hN, hshift.eventually hM, eventually_corner_near hp₀ hδ]
    with T hT hMT hnear hL
  obtain ⟨c, c', cg, ⟨hcr, hcB, hca, hcb⟩, ⟨hc', hc'B⟩, ⟨hgr, hgeq⟩, hg⟩ := hT hL
  refine ⟨c, ⟨hcB, hcr, hca, hcb⟩, fun g₀ hgr' hclose => ?_⟩
  have hin : c.InBall J g₀ := by
    filter_upwards [hst g₀, rep_ae_eq g₀] with q h₁ h₂
    rw [mem_closedBall_zero_iff, hcr, h₁.1, h₂]
    linarith [hgr' q]
  have hfield : ∀ q : ℝ × ℝ,
      moveTime (2 * (T - Real.log 2 / (2 * π))) (q + (0, 2 * (T - Real.log 2 / (2 * π)))) = q :=
    fun q => Prod.ext (add_zero _) (add_sub_cancel_right _ _)
  obtain ⟨E, hE, hn⟩ := hMT hL cg hg c' c hc'B hcB hc' hgr.symm
    (fun q => by
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hgeq (q + (0, 2 * (T - Real.log 2 / (2 * π))))
      rw [e₁, e₂, e₃, e₄, hfield]
      exact ⟨rfl, rfl, rfl, rfl⟩)
    _ hnear.1 hnear.2 g₀ hclose hin
  exact ⟨E, fun η => (hE η).trans (Prod.ext (DFunLike.congr_fun (deriv_eq_fderiv_triangleEquation
    hst hca hcb hin (half_pos hr0) fun q => by rw [hcr]; linarith [hgr' q]) η) rfl), hn⟩

end FarFloer.Signs

end
