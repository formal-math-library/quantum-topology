/-
Lemmas only: the sign at cut sections glued at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerAgree
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerBorder
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerOver
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerSeam
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.PotentialChange

/-!
# Signs at cut sections glued at the middle vertex

Let a section of a triangle vanish deep at the three ends and be rigid, and one of a disc vanish
late and be completed by an evaluation.  Where at their sum in the glued chart family the moved
evaluation completes the linearisation with a bounded inverse and the change of potential is
small, the sum has the sign of the two representatives spliced at the middle vertex, which is that
of the disc times that of the triangle, turned by the degree of the first corner.

## Main results

* `FarFloer.Signs.exists_sign_glueCorner_cut`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Continuation (evalBorder memberRep)
open FloerAnalysis.Orientation (noBorder)
open FarFloer.ContactIndependence (TriangleOrientation IsOverTriangle triangleOperator
  triangleSections triangleTargets triangleForms cornerPoint cornerCoordinate cornerRep)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R : ℝ}

/-- **The sign at glued cut sections.**  Late in the neck the moved evaluation at the sum of the
two sections, where it completes the linearisation with an inverse bounded by `M` and the change
of potential is bounded by `η` with `M η < 1`, has the sign of the evaluation at the disc times
that of the empty border at the triangle, turned by the degree of the first corner. -/
theorem exists_sign_glueCorner_cut (hJbc : Jbc ∈ 𝒥bc) (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hS₂ : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    (hJ : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    {N : ℝ} (hN : 1 ≤ N) (hRN : R + 1 ≤ N) {f₁ f₂ : ℝ × ℝ → Fin d → ℂ}
    (hs₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ < ρ) (hs₂ : ∀ q ∈ strip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₁ q = 0)
    (hf₂ : ∀ q ∈ strip, N - 1 ≤ |q.2| → f₂ q = 0) (hfs : ContDiffOn ℝ ∞ f₂ strip)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} (hψ : IsOverTriangle (triangleRep Φ₁ K f₁) K ψ)
    (hb₁ : (noBorder d).IsFraming (triangleOperator (triangleRep Φ₁ K f₁) K) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    {φ : WhitneyClass Tβ Tγ (y' : X) y} {r₂ : StripRep d X}
    (hr₂ : ∀ q ∈ strip, AgreeAt r₂ (memberRep Φ₂ (fun _ => Jbc) f₂) q q) (hφ : r₂.IsOver φ)
    {S : ℝ} (hS : r₂.IsStaticBeyond S) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) (hp₀N : |p₀.2| < N)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb₂ : (evalBorder p₀ ℓ).IsFraming (r₂.operator Jbc) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₁ : ℝ, ∀ T ≥ T₁, ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      Punctured.rep ξ ∈ triangleSections d →
      (∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 < -1 →
        Punctured.rep ξ q = f₁ q + f₂ (stripPointAtCorner T q)) →
      (∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → Punctured.rep ξ q = f₁ q) →
      ∀ {r : ℝ}, r < ρ → (∀ q, ‖Punctured.rep ξ q‖ ≤ r) →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y' v u)
        (ξ₀ : ℝ × ℝ → Fin d → ℂ), IsTriangleSection (glueCornerChart N T g Φ₁ Φ₂) ρ ξ₀ u →
      ∀ (E : Punctured.PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ) {M η : ℝ},
        (∀ w, E w = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) ξ w,
          ℓ (Punctured.rep w (cornerPoint (p₀.1, p₀.2 - 2 * T))))) →
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          Punctured.PuncturedSections d isSpaced_zero p)‖ ≤ M →
        0 ≤ η → M * η < 1 →
        (∀ q ∈ FloerAnalysis.triangleStrip,
          ‖Punctured.scale ({0} : Finset ℝ) q • cornerDefect Φ₂ Jbc f₂ N T q‖ ≤ η) →
        o.sign (Quot.mk _ ⟨u, hu⟩) K
            (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (Punctured.rep ξ))
            (evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ) =
          (-1) ^ (o.degree x).val *
            (obc.sign φ Jbc r₂ (evalBorder p₀ ℓ) *
              o.sign ψ K (triangleRep Φ₁ K f₁) (noBorder d)) := by
  have hR := hJ.fst.time_nonneg
  have hRN' : R < N := by linarith
  obtain ⟨R', hab⟩ := hS₁.coeff _ _ _ _ _ _ hJ.fst
  obtain ⟨T₀, hKab, hKac, hKbc⟩ := hS₁.late
  have hfr := isFramedOn_triangle hψ
  have hflat := isCornerFlat_triangleRep hJ.fst hab hN hRN'
    fun q hq => hf₁ q hq.1 (.inr hq.2.le)
  -- a common time of standing still
  obtain ⟨S', hS', hSN, hST⟩ : ∃ S' : ℝ, S ≤ S' ∧ N + 4 ≤ S' ∧ T₀ ≤ S' :=
    ⟨max S (max (N + 4) T₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hst := isTriangleStatic_cornerStill_triangleRep hJ.fst hab hN hRN' hf₁ hfr hKab hKac hKbc
    hSN hST
  have hst₂ := isStaticBeyond_of_le hS hS'
  -- the empty border in the mixed frame
  have he₁ : (noBorder d).transport
      ((triangleRep Φ₁ K f₁).reframe (cornerStill (triangleRep Φ₁ K f₁) K N) 0)
      ((cornerStill (triangleRep Φ₁ K f₁) K N).reframe (triangleRep Φ₁ K f₁) 0) = noBorder d :=
    Orientation.eq_noBorder rfl rfl
  have hb₁' := isFraming_cornerStill hψ hflat hb₁
  have hsign₁ := sign_cornerStill o.toTriangleDeterminantOrientation hK hψ hflat hb₁
  rw [he₁] at hb₁' hsign₁
  -- the seam
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1, r₂.frame (s, S') =
      (cornerRep (cornerStill (triangleRep Φ₁ K f₁) K N) K).frame (s, -S') := fun s hs => by
    have hstrip : ((s, S') : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
    obtain ⟨hz, -, -⟩ := levelPoint_mem hN hs
    rw [(cornerStill_static hflat hfr (q := (s, -S')) ⟨hs, mem_univ _⟩
        (show -S' ≤ -(N + 4) by linarith)).2.1, (hr₂ _ hstrip).2.1, frame_triangleRep,
      Continuation.frame_memberRep, hf₁ _ hz.1 (.inr hz.2.le),
      hf₂ _ hstrip (show N - 1 ≤ |S'| by rw [abs_of_nonneg (by linarith)]; linarith)]
    exact (hJ.fibreDeriv_seam_levelPoint hN hRN' hs (by linarith)).symm
  have hover₁ := isOverTriangle_cornerStill hψ hflat
  obtain ⟨T₂, hlaw⟩ := exists_sign_glueCorner_eval o hJbc hK hover₁ hφ hst hst₂ hseam hb₁' hb₂
  obtain ⟨T₃, hover⟩ :=
    exists_isOverTriangle_glueCorner (r' := r₂) hS₁.almostComplex_bc hover₁ hφ hst
  refine ⟨max (max T₂ T₃) (max (max (2 * N + R + 6) (T₀ + N)) (S' + 1)),
    fun T hT ξ hξs hξd hξu r hr hξr u hu ξ₀ hu₀ E M η hE hM hη0 hMη hη => ?_⟩
  obtain ⟨hT1, hT4⟩ := max_le_iff.1 hT
  obtain ⟨hT2, hT3⟩ := max_le_iff.1 hT1
  obtain ⟨hT5, hTS⟩ := max_le_iff.1 hT4
  obtain ⟨hTN, hTT⟩ := max_le_iff.1 hT5
  have hc := hJ.isTriangleChart_glue hRN' (T := T) (by linarith)
  obtain ⟨R'', habG⟩ := hS₂.coeff _ _ _ _ _ _ hc
  -- the point of the evaluation
  obtain ⟨hp₁, hp₂⟩ := abs_lt.1 hp₀N
  have hq : ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) ∈ strip := ⟨hp₀.1, mem_univ _⟩
  have hq0 : p₀.2 - 2 * T < 0 := by linarith
  have hq₀ : cornerPoint (p₀.1, p₀.2 - 2 * T) ∈ ContactIndependence.triangleStrip :=
    (cornerPoint_mem_of_endRegion ⟨hq, show (1 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * (p₀.2 - 2 * T) by
      push_cast; linarith⟩).1
  have hwin : |(stripPointAtCorner T (cornerPoint (p₀.1, p₀.2 - 2 * T))).2| < N := by
    simp only [stripPointAtCorner,
      ContactIndependence.cornerCoordinate_cornerPoint (q := (p₀.1, p₀.2 - 2 * T)) hq0 hq.1]
    simpa using hp₀N
  -- the representative with the defect
  obtain ⟨P, hP⟩ : ∃ P : StripRep d X,
      P = ((triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (Punctured.rep ξ)).map,
        (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (Punctured.rep ξ)).frame,
        (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (Punctured.rep ξ)).coframe,
        fun q => (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (Punctured.rep ξ)).potential q +
          cornerDefect Φ₂ Jbc f₂ N T q) := ⟨_, rfl⟩
  obtain ⟨hoverP, hfrP, hsignP⟩ := sign_eval_potential_change hS₂ hp hp' hc hu hu₀
    o.toTriangleDeterminantOrientation hK hξs hr hξr hq₀ E hE hM
    (contDiffOn_cornerDefect hJ.snd hS₁.almostComplex_bc (by linarith) (by linarith) hf₂ hfs hs₂)
    (T₁ := max 1 (2 * T + N))
    (fun q hq h => cornerDefect_eq_zero_of_deep (by linarith) hq (h.imp
      (le_max_left _ _).trans fun h => h.trans (neg_le_neg (le_max_right _ _))))
    hη hη0 hMη hP
  -- the spliced representative
  have hag := agree_or_flat_glueCorner hJ hS₁.almostComplex_bc hab habG hKbc hN hRN hTN hTT hs₁
    hs₂ hf₁ hf₂ hfs hξd (fun a ha hle => hξu a ha (by linarith)) hr₂ hst₂ hSN hTS hseam hfr hP
  obtain ⟨⟨w, hw, hwχ, hmap⟩, -⟩ := id hoverP
  have hoverG := hover T hT3 (fun a ha hlt => ?_) (Quot.mk _ ⟨u, hu⟩)
    ⟨w, hw, hwχ, fun q hq => (hag q hq).1.trans (hmap q hq)⟩
  obtain ⟨-, hsignG⟩ := sign_evalBorder_of_flat o.toTriangleDeterminantOrientation hK hoverP
    hoverG (fun q hq => (hag q hq).1) (fun q hq => (hag q hq).2.2) hq₀ ((hag _ hq₀).2.1 hwin) hfrP
  swap
  · -- deep past the splicing time the fields are those of the disc
    by_cases hle : (cornerCoordinate a).2 ≤ -T
    · exact ⟨if_pos hle, if_pos hle, if_pos hle⟩
    obtain ⟨g₁, g₂, -, g₄⟩ := glueCorner_apply_of_not_le
      (r := cornerStill (triangleRep Φ₁ K f₁) K N) (r' := r₂) (Jbc := Jbc) hle
    obtain ⟨e₁, e₂, e₄⟩ := cornerStill_eq_late hJ hS₁.almostComplex_bc hab hKbc hN hRN hTN hTT
      hf₁ hf₂ hr₂ hst₂ hSN hTS hseam hfr ha (not_le.1 hle) hlt
    exact ⟨g₁.trans e₁, g₂.trans e₂, g₄.trans e₄⟩
  refine hsignP.symm.trans (hsignG.symm.trans ((hlaw T hT2 _ hoverG).trans ?_))
  exact congrArg (fun a => (-1) ^ (o.degree x).val *
    (obc.sign φ Jbc r₂ (evalBorder p₀ ℓ) * a)) hsign₁

end FarFloer.Signs

end
