/-
The sign at cut sections glued at the first vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.FlatSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.Agree
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomAgree

/-!
# Signs at cut sections glued at the first vertex

Let a section of a disc vanish late and be completed by an evaluation, and let one of a triangle
vanish deep at the three ends and be rigid.  Moved apart and added in chart families joined at the
first vertex they give, in the frame of the mixed abscissa, on the triangle the two representatives
spliced there, so an orientation that multiplies under splicing gives the moved evaluation the
product of the two signs.

## Main results

* `FarFloer.Signs.exists_sign_glueBottom_cut`: the sign at glued cut sections.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle IsTriangleStatic TriangleDeterminantOrientation cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming incomingBorder)
open FloerAnalysis.Continuation (evalBorder memberRep)
open FloerAnalysis.Orientation (noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The evaluation of a disc at the first corner followed by the empty border of a triangle is the
moved evaluation. -/
theorem incomingBorder_append_noBorder (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    (incomingBorder (evalBorder p₀ ℓ) T).append (noBorder d) =
      evalBorder (p₀.1, p₀.2 - 2 * T) ℓ := by
  show (⟨0, 1, _, fun u => Fin.append (fun _ : Fin 1 => ℓ (stripShift (2 * T) u p₀))
      Fin.elim0, _⟩ : StripBorder d) =
    ⟨0, 1, Fin.elim0, fun u _ => ℓ (u (p₀.1, p₀.2 - 2 * T)), 0⟩
  refine border_ext (funext fun u => funext fun i => ?_)
  obtain rfl : i = Fin.castAdd 0 (0 : Fin 1) := Fin.ext (by have := i.isLt; simp)
  rw [Fin.append_left]
  simp [stripShift, sub_eq_add_neg]

variable {x x' : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' N S T₀ : ℝ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {r₁ : StripRep d X}
  {φ : WhitneyClass Tα Tβ (x : X) x'} {ψ : TriangleClass Tα Tβ Tγ (x' : X) y v}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The seam at the first vertex**: the fibre derivatives of the joined families are one
there. -/
theorem fibreDeriv_seam_bottom
    (hJ : IsJoinedBottom Tα Tβ Tγ (x : X) x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) {s t t' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) (ht' : t' < -R) :
    GLUB.fibreDeriv Φ₁ ((s, t), (0 : Fin d → ℂ)) = GLUB.fibreDeriv Φ₂ ((s, t'), 0) := by
  have hR := hJ.fst.time_nonneg
  have h₂ : (((s, t') : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V₂ := hJ.snd.subset_source
    ⟨⟨⟨hs, mem_univ _⟩, fun h => by
      have h2 : t' = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith⟩, mem_ball_self hJ.fst.radius_pos⟩
  have e : ((s, t') : ℝ × ℝ) + (0, 2 * ((t - t') / 2)) = (s, t) :=
    Prod.ext (add_zero s) (show t' + 2 * ((t - t') / 2) = t by ring)
  have h₁ : ((((s, t') : ℝ × ℝ) + (0, 2 * ((t - t') / 2)) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V₁ := by
    rw [e]
    exact hJ.fst.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hJ.fst.radius_pos⟩
  have hev : Φ₂ =ᶠ[𝓝 (((s, t') : ℝ × ℝ), (0 : Fin d → ℂ))]
      fun q => Φ₁ (q.1 + (0, 2 * ((t - t') / 2)), q.2) :=
    (glueBottom_eventuallyEq_right (T := (t - t') / 2) hJ.agree hJ.snd.isOpen_source
      (show R - 2 * ((t - t') / 2) < t' by linarith) h₂).symm.trans
      (glueBottom_eventuallyEq_left (T := (t - t') / 2) hJ.agree hJ.fst.isOpen_source
        (show t' < -R from ht') h₁)
  have key : GLUB.fibreDeriv Φ₂ (((s, t') : ℝ × ℝ), (0 : Fin d → ℂ)) =
      GLUB.fibreDeriv Φ₁ (((s, t') : ℝ × ℝ) + (0, 2 * ((t - t') / 2)), 0) :=
    ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
      ((hJ.fst.contMDiffOn.contMDiffAt (hJ.fst.isOpen_source.mem_nhds h₁)).mdifferentiableAt
        (by simp)) hev _
  rw [e] at key
  exact key.symm

/-- **The sign at glued cut sections.**  Under the law of splicing at the first corner the moved
evaluation at the two sections, moved apart and added, has the sign of the evaluation at the
first times that of the empty border at the second. -/
theorem exists_sign_glueBottom_cut (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    {oab : CoherentOrientation 𝒥 Tα Tβ} (hlaw : o.HasIncomingLaw oab Jab Jbc Jac)
    (hJab : Jab ∈ 𝒥) (hK : K ∈ 𝒦)
    (hJ : IsJoinedBottom Tα Tβ Tγ (x : X) x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    (hN : 1 ≤ N) (hRN : R < N) (hs₁ : ∀ q ∈ HeegaardFloer.strip, ‖f₁ q‖ < ρ)
    (hs₂ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, N ≤ q.2 → f₁ q = 0)
    (hf₂ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₂ q = 0)
    (hψ : IsOverTriangle (triangleRep Φ₂ K f₂) K ψ)
    (hb₂ : (noBorder d).IsFraming (triangleOperator (triangleRep Φ₂ K f₂) K) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    (hr₁ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₁ (memberRep Φ₁ (fun _ => Jab) f₁) q q)
    (hφ : r₁.IsOver φ) (hS : r₁.IsStaticBeyond S) (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (hb₁ : (evalBorder p₀ ℓ).IsFraming (r₁.operator Jab) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₁ : ℝ, ∀ T ≥ T₁, ∀ g : ℝ × ℝ → Fin d → ℂ,
      (∀ q ∈ FloerAnalysis.triangleStrip, g q = f₁ (q + (0, 2 * T)) + f₂ q) →
      ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v,
      IsOverTriangle (triangleRep (glueBottom T Φ₁ Φ₂) K g) K χ →
      (evalBorder (p₀.1, p₀.2 - 2 * T) ℓ).IsFraming
        (triangleOperator (triangleRep (glueBottom T Φ₁ Φ₂) K g) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) →
        o.sign χ K (triangleRep (glueBottom T Φ₁ Φ₂) K g) (evalBorder (p₀.1, p₀.2 - 2 * T) ℓ) =
          oab.sign φ Jab r₁ (evalBorder p₀ ℓ) *
            o.sign ψ K (triangleRep Φ₂ K f₂) (noBorder d) := by
  have hfz : ∀ q ∈ cornerZone N, f₂ q = 0 := fun q hq => hf₂ q hq.1 (.inr hq.2.le)
  have hflat := isCornerFlat_triangleRep hJ.snd hab hN hRN hfz
  have hfr := isFramedOn_triangle hψ
  -- a common time of standing still
  obtain ⟨S', hS', hSN, hST⟩ : ∃ S' : ℝ, S ≤ S' ∧ N + 4 ≤ S' ∧ T₀ ≤ S' :=
    ⟨max S (max (N + 4) T₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hst := isTriangleStatic_cornerStill_triangleRep hJ.snd hab hN hRN hf₂ hfr hKab hKac hKbc
    hSN hST
  -- the empty border in the mixed frame
  have he₂ : (noBorder d).transport
      ((triangleRep Φ₂ K f₂).reframe (cornerStill (triangleRep Φ₂ K f₂) K N) 0)
      ((cornerStill (triangleRep Φ₂ K f₂) K N).reframe (triangleRep Φ₂ K f₂) 0) = noBorder d :=
    Orientation.eq_noBorder rfl rfl
  have hb₂' := isFraming_cornerStill hψ hflat hb₂
  have hsign₂ := sign_cornerStill o hK hψ hflat hb₂
  rw [he₂] at hb₂' hsign₂
  -- the seam
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1,
      r₁.frame (s, S') = (cornerStill (triangleRep Φ₂ K f₂) K N).frame (s, -S') := fun s hs => by
    have hmem : ((s, -S') : ℝ × ℝ) ∈ FloerAnalysis.triangleStrip := ⟨⟨hs, mem_univ _⟩, fun h => by
      have h2 : -S' = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith⟩
    have hout : ((s, -S') : ℝ × ℝ) ∉ cornerZone N := fun hz => by
      have h2 : |-S'| < 1 / 4 := (cornerZone_subset hN hz).2
      rw [abs_neg, abs_of_nonneg (by linarith)] at h2
      linarith
    have hstrip : ((s, S') : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hs, mem_univ _⟩
    rw [(cornerStill_of_notMem hout).2.1, (hr₁ _ hstrip).2.1, frame_triangleRep,
      Continuation.frame_memberRep,
      hf₂ _ hmem (.inl (show N ≤ |-S'| by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)),
      hf₁ _ hstrip (show N ≤ S' by linarith)]
    exact fibreDeriv_seam_bottom hJ hs (by linarith) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hlaw φ ψ K r₁ _ (evalBorder p₀ ℓ) (noBorder d) S' hJab hK hφ
    (isOverTriangle_cornerStill hψ hflat) (isStaticBeyond_of_le hS hS') hst hseam hb₁ hb₂'
  refine ⟨max (max T₂ (N + 4)) (max T₀ (|p₀.2| + 1)), fun T hT g hg χ hχ hfr₀ => ?_⟩
  have hT2 : T₂ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTN : N + 4 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT0 : T₀ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTp : |p₀.2| + 1 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  -- the glued representative
  have hag : ∀ q ∈ ContactIndependence.triangleStrip, AgreeAt
      (triangleRep (glueBottom T Φ₁ Φ₂) K g) (glueIncoming r₁ (triangleRep Φ₂ K f₂) T) q q :=
    fun q hq => agreeAt_glueBottom_triangleRep hJ hKab (by linarith) (show N < T by linarith) hT0
      hs₁ hs₂ hf₁ (fun a ha hNa => hf₂ a ha (.inl (by linarith [neg_le_abs a.2]))) hg hr₁ hq
  have hzone : ∀ q ∈ cornerZone N, AgreeAt (triangleRep (glueBottom T Φ₁ Φ₂) K g)
      (triangleRep Φ₂ K f₂) q q := fun q hq => by
    have hlt : ¬ q.2 ≤ -T := fun h => by
      have := abs_lt.1 (cornerZone_subset hN hq).2
      linarith [this.1]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hag q hq.1
    exact ⟨h₁.trans (if_neg hlt), h₂.trans (if_neg hlt), h₃.trans (if_neg hlt),
      h₄.trans (if_neg hlt)⟩
  have hflatG := isCornerFlat_congr hflat hzone
  have hout : ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) ∈ ContactIndependence.triangleStrip ∧
      ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) ∉ cornerZone N := by
    have h0 := le_abs_self p₀.2
    refine ⟨⟨⟨hp₀.1, mem_univ _⟩, fun h => ?_⟩, fun hz => ?_⟩
    · have h2 : p₀.2 - 2 * T = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith
    · have h2 : -(1 / 4) < p₀.2 - 2 * T := (abs_lt.1 (cornerZone_subset hN hz).2).1
      linarith
  -- the mixed frame at the glued section
  have heG : (evalBorder (p₀.1, p₀.2 - 2 * T) ℓ).transport
      ((triangleRep (glueBottom T Φ₁ Φ₂) K g).reframe
        (cornerStill (triangleRep (glueBottom T Φ₁ Φ₂) K g) K N) 0)
      ((cornerStill (triangleRep (glueBottom T Φ₁ Φ₂) K g) K N).reframe
        (triangleRep (glueBottom T Φ₁ Φ₂) K g) 0) = evalBorder (p₀.1, p₀.2 - 2 * T) ℓ := by
    refine border_ext (funext fun u => funext fun _ => congrArg ℓ ?_)
    simp only [StripRep.reframe, sub_zero, (cornerStill_of_notMem hout.2).2.1]
    exact (isFramedOn_triangle hχ).coframe_frame hout.1 _
  have hsignG := sign_cornerStill o hK hχ hflatG hfr₀
  have hfrG := isFraming_cornerStill hχ hflatG hfr₀
  rw [heG] at hsignG hfrG
  -- the spliced representative
  have hagS : ∀ q ∈ ContactIndependence.triangleStrip,
      AgreeAt (glueIncoming r₁ (cornerStill (triangleRep Φ₂ K f₂) K N) T)
        (cornerStill (triangleRep (glueBottom T Φ₁ Φ₂) K g) K N) q q := by
    intro q hq
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hag q hq
    by_cases hle : q.2 ≤ -T
    · have hz : q ∉ cornerZone N := fun hz => by
        have := abs_lt.1 (cornerZone_subset hN hz).2
        linarith [this.1]
      obtain ⟨k₁, k₂, k₃, k₄⟩ := cornerStill_of_notMem
        (r := triangleRep (glueBottom T Φ₁ Φ₂) K g) (K := K) hz
      exact ⟨((if_pos hle).trans (if_pos hle).symm).trans (k₁.trans h₁).symm,
        ((if_pos hle).trans (if_pos hle).symm).trans (k₂.trans h₂).symm,
        ((if_pos hle).trans (if_pos hle).symm).trans (k₃.trans h₃).symm,
        ((if_pos hle).trans (if_pos hle).symm).trans (k₄.trans h₄).symm⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := cornerStill_congr (K := K) hN hzone (p := q)
        ⟨h₁.trans (if_neg hle), h₂.trans (if_neg hle), h₃.trans (if_neg hle),
          h₄.trans (if_neg hle)⟩
      exact ⟨(if_neg hle).trans k₁.symm, (if_neg hle).trans k₂.symm, (if_neg hle).trans k₃.symm,
        (if_neg hle).trans k₄.symm⟩
  have hχG := isOverTriangle_cornerStill hχ hflatG
  have hlawT := hT₂ T hT2 χ (isOverTriangle_congr_triangle hχG hagS)
  rw [incomingBorder_append_noBorder,
    sign_congr_triangle o hK hχG hagS (b := evalBorder (p₀.1, p₀.2 - 2 * T) ℓ) rfl
      (fun ξ ξ' he => funext fun _ => congrArg ℓ (he hout.1)) hfrG, hsignG, hsign₂] at hlawT
  rw [hlawT]
  simp [StripRep.gluingSign, show (noBorder d).m = 0 from rfl,
    show (evalBorder p₀ ℓ).m = 0 from rfl]

end FarFloer.Signs

end
