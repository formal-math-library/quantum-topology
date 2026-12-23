/-
Lemmas only: cuts of the pieces at the middle vertex whose sums have the sign of the configuration.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerCutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerDefectBound
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerCutPieces

/-!
# Cuts with the sign of the configuration at the middle vertex

The cuts of a rigid triangle and of an evaluated disc at its middle vertex may be taken so near the
two that, where the opposite form completes the linearisation at their sum in the glued family with
a given bound of the inverse, the change of potential there is small.  So such sums have minus the
sign of the configuration.

## Main results

* `FarFloer.Signs.exists_sign_corner_sums`: the sign at sums of small cuts.
* `FarFloer.Signs.exists_corner_cuts`: the cuts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep isSpaced_empty
  isSpaced_vertexPunctures)
open FarFloer.ContactIndependence (TriangleOrientation triangleSections cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {F : Orientation.FramedTori (d := d) Tβ Tγ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The sign at the sums of small cuts.**  Where the equation of a cut of the disc is so small
that the change of potential is small against the bound of the inverse, the sums late in the neck
have the product of the two signs of the cuts, turned by the degree. -/
theorem exists_sign_corner_sums (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤) (hJbc : Jbc ∈ 𝒥bc)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    {χ : TriangleClass Tα Tβ Tγ (x : X) y' v}
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ}
    (hJ : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ D g ρ R) (hr : r < ρ)
    (hwit : ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y' v u),
        Quot.mk _ ⟨u, hu⟩ = χ ∧
          ∃ ξ, IsTriangleSection (glueCornerChart N T g Φ₁ Φ₂) ρ ξ u)
    {c : TriangleClass Tα Tβ Tγ (x : X) y v} {φ : WhitneyClass Tβ Tγ (y' : X) y}
    {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {L : ℝ} (hL : 1 ≤ L) (hf₁r : ∀ q, ‖f₁ q‖ ≤ r / 2)
    (hv₁ : ∀ q : ℝ × ℝ, L ≤ |q.2| ∨ (cornerCoord q).2 ≤ -L → f₁ q = 0)
    (hover : ContactIndependence.IsOverTriangle (triangleRep Φ₁ K f₁) K c)
    (hfr₁ : (Orientation.noBorder d).IsFraming
      (ContactIndependence.triangleOperator (triangleRep Φ₁ K f₁) K) (triangleSections d)
      (ContactIndependence.triangleTargets d) (ContactIndependence.triangleForms d))
    (hfs : ContDiffOn ℝ ∞ f₂ strip) (hf₂r : ∀ q ∈ strip, ‖f₂ q‖ ≤ r / 2)
    (hv₂ : ∀ q ∈ strip, L - 1 ≤ |q.2| → f₂ q = 0) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {s₂ : ℤ}
    (hst : ∀ R' > L - 1, R + 1 ≤ R' →
      (stillRep (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂) R').IsOver φ ∧
      (stillRep (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂) R').IsStaticBeyond R' ∧
      (∀ q ∈ HeegaardFloer.strip, AgreeAt
        (stillRep (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂) R')
        (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂) q q) ∧
      (Continuation.evalBorder p₀ ℓ).IsFraming
        ((stillRep (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂) R').operator Jbc)
        (stripSections d) (stripTargets d) (stripForms d) ∧
      obc.sign φ Jbc (stillRep (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂) R')
        (Continuation.evalBorder p₀ ℓ) = s₂)
    {M S C : ℝ} (hC : 0 ≤ C)
    (hdef : ∀ N T : ℝ, N + 4 ≤ 2 * T → ∀ q ∈ FloerAnalysis.triangleStrip,
      ‖Punctured.scale ({0} : Finset ℝ) q • cornerDefect Φ₂ Jbc f₂ N T q‖ ≤ C * S)
    (hS0 : 0 ≤ S) (hM : M * (C * S) < 1) :
    ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁, ∀ g₀ : PuncturedSections d isSpaced_zero p,
      rep g₀ ∈ triangleSections d → (∀ q, ‖rep g₀ q‖ ≤ r / 2) →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (cornerCoord q).2 < -1 → rep g₀ q = f₁ q + f₂ (stripPointAtCorner T q)) →
      (∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → rep g₀ q = f₁ q) →
      ∀ E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ,
        (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
          ℓ (rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) →
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          PuncturedSections d isSpaced_zero p)‖ ≤ M →
        o.sign χ K (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (rep g₀))
          (Continuation.evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ) =
          (-1) ^ (o.degree x).val *
            (s₂ * o.sign c K (triangleRep Φ₁ K f₁) (Orientation.noBorder d)) := by
  have hr0 : 0 ≤ r := by linarith [(norm_nonneg _).trans (hf₁r 0)]
  obtain ⟨N₀, hN₀⟩ := hwit
  refine ⟨max (max N₀ (L + 1)) (max (R + 1) (|p₀.2| + 1)), fun N hN => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨hN0, hNL⟩, hNR, hNp⟩ := hN
  obtain ⟨hst', hstat, hag, hfr₂, hs₂⟩ := hst N (by linarith) hNR
  obtain ⟨T₁, hT₁⟩ := exists_sign_glueCorner_cut o (p := p) hJbc hK hp hp' hS₁ hS hJ (N := N)
    (by linarith) hNR (f₁ := f₁) (f₂ := f₂) (fun q _ => (hf₁r q).trans_lt (by linarith))
    (fun q hq => (hf₂r q hq).trans_lt (by linarith))
    (fun q _ h => hv₁ q (h.imp (fun h => by linarith) fun h => by linarith))
    (fun q hq h => hv₂ q hq (by linarith)) hfs hover hfr₁ hag hst' hstat hp₀ (by linarith) hfr₂
  obtain ⟨T₀, hT₀⟩ := hN₀ N hN0
  refine ⟨max (max T₁ T₀) (N + 4), fun T hT g₀ hg₀ hgr hdeep hhigh E hE hEn => ?_⟩
  simp only [max_lt_iff] at hT
  obtain ⟨⟨hT1, hT0⟩, hTN⟩ := hT
  obtain ⟨u', hu', hχ, ξ₀, hξ₀⟩ := hT₀ T hT0
  have h := hT₁ T hT1.le g₀ hg₀ hdeep hhigh (show r / 2 < ρ by linarith) hgr u' hu' ξ₀ hξ₀ E hE
    hEn
    (mul_nonneg hC hS0) hM fun q hq => hdef N T (by linarith) q hq
  rw [hχ] at h
  rw [h, hs₂]

/-- **The cuts with their sign.**  For every bound of the inverse the cuts near the two pieces may
be so small in their equations that at their late sums, completed by the opposite form within that
bound, the border has minus the sign of the configuration. -/
theorem exists_corner_cuts (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤) {S : ℝ}
    (hI : Orientation.complexPath d X ∈ 𝒥bc) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tβ Tγ (fun _ => Jbc) S) (hJbc : Jbc ∈ 𝒥bc)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) Jbc ∈ 𝒥bc)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    {χ : TriangleClass Tα Tβ Tγ (x : X) y' v}
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ}
    (hJ : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ D g ρ R) (hr : r < ρ)
    (hwit : ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y' v u),
        Quot.mk _ ⟨u, hu⟩ = χ ∧
          ∃ ξ, IsTriangleSection (glueCornerChart N T g Φ₁ Φ₂) ρ ξ u)
    {c : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u) (hc : Quot.mk _ ⟨u, hu⟩ = c)
    {φ : WhitneyClass Tβ Tγ (y' : X) y} {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tβ Tγ (y' : X) y w) (hφ : Quot.mk _ ⟨w, hw⟩ = φ)
    {O : Set C(closedBall (0 : ℂ) 1, X)} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Qt : PuncturedPiece (CR.realSubspace d) isSpaced_zero p E₁}
    {Qd : PuncturedPiece (CR.realSubspace d) isSpaced_empty p E₂} {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ}
    {xD : PuncturedSections d isSpaced_empty p}
    (hQt : IsRigidPiece o K c u Φ₁ ρ r Qt)
    (hQd : IsEvaluatedDisc obc φ O Jbc w Φ₂ Ψ₂ ρ r Qd p₀ ℓ π xD) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℝ) (η₁ : PuncturedSections d isSpaced_zero p)
      (η₂ : PuncturedSections d isSpaced_empty p) (f₂ : ℝ × ℝ → Fin d → ℂ),
      1 ≤ L ∧ (EqOn (rep η₂) f₂ strip ∧ ContDiffOn ℝ ∞ f₂ strip ∧
        (∀ q ∈ strip, L ≤ |q.2| → f₂ q = 0) ∧ ∀ q, ‖rep η₂ q‖ ≤ r / 2) ∧
      (rep η₁ ∈ triangleSections d ∧
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (L ≤ |q.2| ∨ (cornerCoord q).2 ≤ -L) → rep η₁ q = 0) ∧
        ∀ q, ‖rep η₁ q‖ ≤ r / 2) ∧
      (‖η₁ - Qt.sol‖ ≤ δ ∧ ‖η₂ - Qd.sol‖ ≤ δ ∧
        ‖triangleEquation (p := p) Φ₁ K η₁‖ ≤ δ ∧ ‖Qd.coeff.op Qd.jets η₂‖ ≤ δ) ∧
      ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁, ∀ g₀ : PuncturedSections d isSpaced_zero p,
        rep g₀ ∈ triangleSections d → (∀ q, ‖rep g₀ q‖ ≤ r / 2) →
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (cornerCoord q).2 < -1 → rep g₀ q = rep η₁ q + f₂ (stripPointAtCorner T q)) →
        (∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → rep g₀ q = rep η₁ q) →
        ∀ E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
            Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ,
          (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
            (-ℓ) (rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) →
          ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
            PuncturedSections d isSpaced_zero p)‖ ≤ M →
          o.sign χ K (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (rep g₀))
            (Continuation.evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) (-ℓ)) =
            -((-1) ^ (o.degree x).val * (obc.diskSign Jbc φ O * o.triangleSign K c u)) := by
  have hr0 : 0 < r := hQd.radius_eq ▸ Qd.coeff.radius_pos
  have hp₀ : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hQd.point.1, mem_univ _⟩
  obtain ⟨Cd, hCd, hdef⟩ := exists_norm_scale_smul_cornerDefect_le hJ.snd hS.almostComplex_bc hr
  have hden : 0 < |M| * Cd + 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_cut_triangle_piece o hK hp hp' hS₁ hJ.fst hr hu hc hQt hδ
  obtain ⟨N₂, hN₂⟩ := exists_cut_disc_piece hp hp' hI hF hL hJbc hS.almostComplex_bc hs hJ.snd hr
    hw hφ hQd (lt_min hδ (one_div_pos.2 hden))
  set L := max (max N₁ N₂) 1
  obtain ⟨η₁, hg₁, hη₁r, hv₁, hd₁, -, he₁, hover, hfr₁, hs₁⟩ :=
    hN₁ L ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨η₂, f₂, hη₂, hfs, hv₂, hf₂r, hd₂, -, he₂, hdisc, hst⟩ :=
    hN₂ L ((le_max_right _ _).trans (le_max_left _ _))
  have hL1 : 1 ≤ L := le_max_right _ _
  have hM : M * (Cd * (1 / (|M| * Cd + 1))) < 1 := by
    rw [← mul_assoc, mul_one_div, div_lt_one hden]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self M) hCd]
  obtain ⟨N₃, hN₃⟩ := exists_sign_corner_sums o (p := p) hK hp hp' hJbc hS₁ hS hJ hr hwit hL1 hη₁r
    hv₁ hover hfr₁ hfs hf₂r hv₂ hp₀ hst hCd (fun N T hNT q hq => hdef f₂ _
      (fun a ha => (hf₂r a ha).trans (by linarith)) (one_div_pos.2 hden).le
      (fun a ha => (hdisc a ha).trans (min_le_right _ _)) N T hNT q hq)
    (one_div_pos.2 hden).le hM
  refine ⟨L, η₁, η₂, f₂, hL1, ⟨hη₂, hfs, fun q hq h => hv₂ q hq (by linarith), fun q => ?_⟩,
    ⟨hg₁, fun q _ => hv₁ q, hη₁r⟩,
    ⟨hd₁, hd₂.trans (min_le_left _ _), he₁, he₂.trans (min_le_left _ _)⟩, N₃, fun N hN => ?_⟩
  · by_cases hq : q ∈ HeegaardFloer.strip
    · exact (hη₂ hq).symm ▸ hf₂r q hq
    · rw [Punctured.rep_of_notMem _ fun h => hq h.1, norm_zero]
      exact (half_pos hr0).le
  obtain ⟨T₁, hT₁⟩ := hN₃ N hN
  refine ⟨T₁, fun T hT g₀ hg₀ hgr hdeep hhigh E hE hEn => ?_⟩
  rw [hT₁ T hT g₀ hg₀ hgr hdeep hhigh E hE hEn, hs₁, neg_mul, mul_neg]

end FarFloer.Signs

end
