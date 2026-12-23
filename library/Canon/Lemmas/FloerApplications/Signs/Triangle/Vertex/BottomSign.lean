/-
The sign of the evaluation at the disc near a spliced section at the first vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TopSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomCutSign

/-!
# The sign near a spliced section at the first vertex

Let a disc and a rigid triangle be the pieces at the first vertex, and suppose that near their
spliced section, read in the frame of the triangle, the evaluation at the disc completes the
linearisation.  The cuts of the two, moved apart and added, lie as near the spliced section as
wished, so along the segment to any good section near it the sign is constant: it is the sign of
the disc times that of the triangle.

## Main results

* `FarFloer.Signs.exists_cut_sum_bottom`: the cut sum.
* `FarFloer.Signs.exists_sign_bottom_slice`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleSections IsOverTriangle TriangleDeterminantOrientation)
open FloerAnalysis.Continuation (evalBorder memberRep)
open FloerAnalysis.Orientation (noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- Two small cuts moved apart, added and read in the frame of the triangle are good, small and
near the spliced section. -/
theorem exists_cut_sum_bottom {r A δ N T : ℝ} (hC₁ : C false = ∅) (hC₂ : C true = {0})
    (hr : 0 ≤ r) (hN₁ : 1 ≤ N)
    (hpair : ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
      (η₂ : PuncturedSections d (hC true) p),
      ‖frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂) -
          frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤
        A * (‖η₁ - (P false).sol‖ + ‖η₂ - (P true).sol‖))
    (hA : 0 < A) {η₁ : PuncturedSections d (hC false) p} {η₂ : PuncturedSections d (hC true) p}
    {f : ℝ × ℝ → Fin d → ℂ} (hη₁ : EqOn (rep η₁) f HeegaardFloer.strip)
    (hfs : ContDiffOn ℝ ∞ f HeegaardFloer.strip)
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2)
    (hf0 : ∀ q ∈ HeegaardFloer.strip, N ≤ |q.2| → f q = 0)
    (hη₁d : ‖η₁ - (P false).sol‖ ≤ δ / (2 * A)) (hη₂ : rep η₂ ∈ triangleSections d)
    (hη₂r : ∀ q, ‖rep η₂ q‖ ≤ r / 2)
    (hf₂ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₂ q = 0)
    (hη₂d : ‖η₂ - (P true).sol‖ ≤ δ / (2 * A)) (hN : IsLongNeck C T) (hT : N + 2 ≤ T) :
    rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) ∈ triangleSections d ∧
      (∀ q ∈ FloerAnalysis.triangleStrip,
        rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) q =
          f (q + (0, 2 * T)) + rep η₂ q) ∧
      (∀ q, ‖rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) q‖ ≤ 3 * r / 4) ∧
      ‖frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂) -
          frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δ := by
  obtain ⟨hζs, hζ⟩ := exists_glued_cut_section_bottom hC₁ hC₂ hN₁ η₁ η₂
    (fun q hq h => (hη₁ hq).trans (hf0 q hq h)) (hfs.congr fun q hq => hη₁ hq) hf₂ hη₂ hT hN
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, 2 * T) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  have hg : ∀ q ∈ FloerAnalysis.triangleStrip,
      rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) q =
        f (q + (0, 2 * T)) + rep η₂ q := fun q hq => by rw [hζ q hq, hη₁ (hsh q hq)]
  refine ⟨hζs, hg, fun q => ?_, (hpair T (by linarith) hN η₁ η₂).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add hη₁d hη₂d) hA.le).trans_eq (by field_simp; ring)⟩
  by_cases hq : q ∈ FloerAnalysis.triangleStrip
  · rw [hg q hq]
    rcases le_or_gt q.2 (-N) with h | h
    · rw [hf₂ q hq (.inl (by linarith [neg_le_abs q.2])), add_zero]
      linarith [hf₁ _ (hsh q hq)]
    · rw [hf0 _ (hsh q hq) (by rw [le_abs]; left; simp only [Prod.snd_add]; linarith), zero_add]
      linarith [hη₂r q]
  · rw [show rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) q = 0 from
      hζs.1.1 q hq, norm_zero]
    linarith

/-- The constant of nearness to the spliced section may be taken positive. -/
theorem exists_pos_norm_frame_shiftPair_sub_le (hC₁ : C false = ∅)
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) :
    ∃ A > (0 : ℝ), ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
      (η₂ : PuncturedSections d (hC true) p),
      ‖frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂) -
          frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤
        A * (‖η₁ - (P false).sol‖ + ‖η₂ - (P true).sol‖) := by
  obtain ⟨A, hA, h⟩ := exists_norm_frame_shiftPair_sub_le hC₁ P
  exact ⟨A + 1, by linarith, fun T hT hN η₁ η₂ =>
    (h T hT hN η₁ η₂).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {oab : CoherentOrientation 𝒥 Tα Tβ}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {x x' : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r S : ℝ}
  {u₀ : C(closedBall (0 : ℂ) 1, X)} {φ : WhitneyClass Tα Tβ (x : X) x'}

/-- **The sign near the spliced section.**  Where, for late necks, the evaluation at the disc
completes the linearisation at the small sections of one ball about the spliced section in the
frame of the triangle, its sign at the good ones is that of the disc times that of the rigid
triangle. -/
theorem exists_sign_bottom_slice (hlaw : o.HasIncomingLaw oab Jab Jbc Jac) (hJab : Jab ∈ 𝒥)
    (hK : K ∈ 𝒦)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x' : X) y v Jab Jbc Jac K)
    (hS₂ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hJ : IsJoinedBottom Tα Tβ Tγ (x : X) x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hC₁ : C false = ∅) (hC₂ : C true = {0}) (hrad : ∀ k, (P k).coeff.radius = r)
    (hp : 2 < p) (hp' : p ≠ ⊤) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hslice : ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hC true) p), (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δ →
      Function.Bijective fun w : PuncturedSections d (hC true) p =>
        (fderiv ℝ (fun η : PuncturedSections d (hC true) p => puncturedMap
            (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
          ℓ (rep w (p₀.1, p₀.2 - 2 * T))))
    (hu₀W : IsWhitneyTriangle Tα Tβ Tγ (x' : X) y v u₀)
    (hu₀ : IsTriangleSection Φ₂ ρ (rep (P true).sol) u₀)
    (hgood : rep (P true).sol ∈ triangleSections d)
    (hrigid : Function.Bijective (fderiv ℝ (fun η : PuncturedSections d (hC true) p =>
      puncturedMap (triangleLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) (P true).sol))
    (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tα Tβ (fun _ => Jab) S)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) Jab ∈ 𝒥)
    {ξD : TR.StripSections d p} (hξD : Continuation.IsDecayingSection ρ (CR.rep ξD))
    (D : {D : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (x : X) x' D})
    (hD : ∀ q ∈ HeegaardFloer.strip, stripForm D.1 q = Φ₁ (q, CR.rep ξD q))
    (hφ : Quot.mk _ D = φ)
    (hsol₁ : EqOn (rep (P false).sol) (CR.rep ξD) HeegaardFloer.strip)
    (hbD : Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (Continuation.equation (p := p) Φ₁ fun _ => Jab) ξD w, ℓ (CR.rep w p₀))) :
    ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hC true) p), rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δ →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u),
      IsTriangleSection (glueBottom T Φ₁ Φ₂) ρ (rep ξ) u →
        (Function.Bijective fun w : PuncturedSections d (hC true) p =>
          (fderiv ℝ (fun η : PuncturedSections d (hC true) p => puncturedMap
              (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
            ℓ (rep w (p₀.1, p₀.2 - 2 * T)))) ∧
        o.sign (Quot.mk _ ⟨u, hu⟩) K (triangleRep (glueBottom T Φ₁ Φ₂) K (rep ξ))
            (evalBorder (p₀.1, p₀.2 - 2 * T) ℓ) =
          Orientation.familySign oab φ (memberRep Φ₁ (fun _ => Jab) (CR.rep ξD)) (fun _ => Jab)
              (evalBorder p₀ ℓ) *
            o.sign (Quot.mk _ ⟨u₀, hu₀W⟩) K (triangleRep Φ₂ K (rep (P true).sol))
              (noBorder d) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hR := hJ.fst.time_nonneg
  obtain ⟨δs, hδs, Ts, hslice⟩ := hslice
  obtain ⟨A, hA, hpair⟩ := exists_pos_norm_frame_shiftPair_sub_le hC₁ P
  have hδ₁ : 0 < δs / (2 * A) := div_pos hδs (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_cut_rigid o hS₁ hK hp hp' hJ.snd hu₀W hu₀ (r := r / 2) (by linarith)
    hC₂ hgood (norm_rep_sol_le hrad true) hrigid hδ₁
  obtain ⟨N₁, hN₁⟩ := exists_cut_disc (o := oab) hI hF hp hp' hL hJ.fst hξD D hD hφ hp₀ hbD hC₁
    hsol₁ hδ₁
  obtain ⟨N, hNN₁, hNN₂, hN1, hNR⟩ : ∃ N : ℝ, N₁ ≤ N ∧ N₂ ≤ N ∧ 1 ≤ N ∧ R ≤ N :=
    ⟨max (max N₁ N₂) (max 1 R), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨η₁, f, hη₁, hfd, hf0, hfle, hη₁d, hfo, hffr, hfs, -⟩ := hN₁ N hNN₁
  obtain ⟨η₂, hη₂, hη₂r, hη₂0, hη₂d, hfr₂, hs₂⟩ := hN₂ N hNN₂
  obtain ⟨hst, hstat, hag, hbst, hsst⟩ := sign_stillRep_memberRep (o := oab) hI hF hL hJab hs
    hJ.fst hf0 hfo (R' := max (N + 2) (R + 1)) (lt_max_of_lt_left (by linarith))
    (le_max_right _ _) (g := evalBorder p₀ ℓ) rfl
    (fun _ _ h => funext fun _ => congrArg ℓ (h hp₀)) hffr
  obtain ⟨R', habΦ⟩ := hS₁.coeff _ _ _ _ _ _ hJ.snd
  obtain ⟨T₁, hKab, hKac, hKbc⟩ := hS₁.late
  have hf₂ : ∀ q ∈ FloerAnalysis.triangleStrip,
      (N + 1 ≤ |q.2| ∨ (cornerCoord q).2 ≤ -(N + 1)) → rep η₂ q = 0 := fun q _ => hη₂0 q
  have hf₁ : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2 := fun q hq =>
    (hfle q hq).trans ((hsol₁ hq ▸ norm_rep_sol_le hrad false q))
  have hψ : IsOverTriangle (triangleRep Φ₂ K (rep η₂)) K (Quot.mk _ ⟨u₀, hu₀W⟩) :=
    isOverTriangle_of_section hS₁ hp hp' hJ.snd hu₀W hu₀ hη₂ (show r / 2 < ρ by linarith)
      fun q _ => hη₂r q
  obtain ⟨T₂, hcut⟩ := exists_sign_glueBottom_cut o hlaw hJab hK hJ habΦ hKab hKac hKbc
    (show 1 ≤ N + 1 by linarith) (show R < N + 1 by linarith)
    (fun q hq => (hf₁ q hq).trans_lt (by linarith)) (fun q _ => (hη₂r q).trans_lt (by linarith))
    (fun q hq hle => hf0 q hq (by linarith [le_abs_self q.2])) hf₂ hψ hfr₂ hag hst hstat hp₀ hbst
  refine ⟨δs, hδs, max (max Ts T₂) (max (N + 3) |p₀.2|),
    fun T hT hN ξ hξs hξb hξδ u hu hξu => ?_⟩
  obtain ⟨hT1, hT2⟩ := max_lt_iff.1 hT
  obtain ⟨hTs, hTc⟩ := max_lt_iff.1 hT1
  obtain ⟨hTN, hTp⟩ := max_lt_iff.1 hT2
  -- the cut sum
  obtain ⟨hζs, hg, hζb, hζδ⟩ := exists_cut_sum_bottom hC₁ hC₂ hr0.le
    (show 1 ≤ N + 1 by linarith) hpair hA hη₁ hfd.contDiffOn hf₁ hf0 hη₁d hη₂ hη₂r hf₂ hη₂d hN
    (show N + 1 + 2 ≤ T by linarith)
  -- the segment
  have hq₀ : ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) ∈ ContactIndependence.triangleStrip :=
    ⟨⟨hp₀.1, mem_univ _⟩, fun h => by
      have h2 : p₀.2 - 2 * T = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith [le_abs_self p₀.2, abs_nonneg p₀.2]⟩
  refine ⟨hslice T hTs hN ξ hξb hξδ, ?_⟩
  have hc := hJ.isTriangleChart_glue (T := T) (by linarith)
  obtain ⟨hfr, hseg⟩ := sign_eval_ball_punctured o hS₂ hK hp hp' hc hu hξu
    (r := 3 * r / 4) (by linarith) hC₂ hζs hξs hζb hξb hq₀ (ℓ := ℓ) hζδ hξδ fun η h₁ h₂ =>
      hslice T hTs hN η h₁ h₂
  have hover : IsOverTriangle (triangleRep (glueBottom T Φ₁ Φ₂) K
      (rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)))) K
      (Quot.mk _ ⟨u, hu⟩) :=
    isOverTriangle_of_section hS₂ hp hp' hc hu hξu hζs (show 3 * r / 4 < ρ by linarith)
      fun q _ => hζb q
  rw [hseg, hcut T hTc.le _ hg _ hover hfr, hs₂, hsst, hfs]

end FarFloer.Signs

end
