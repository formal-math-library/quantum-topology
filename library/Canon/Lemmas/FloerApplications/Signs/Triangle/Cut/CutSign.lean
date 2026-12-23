/-
The sign at cut sections glued at the top vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.FlatSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.Agree
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GlueAgree

/-!
# Signs at glued cut sections

Let a section of a triangle vanish deep at the three ends and be rigid, and let one of a disc
vanish late and be completed by an evaluation.  Moved apart and added in chart families joined at
the top vertex they give, in the frame of the mixed abscissa, on the triangle the two
representatives spliced there, so an orientation that multiplies under splicing gives the moved
evaluation the product of the two signs.

## Main results

* `FarFloer.Signs.exists_sign_glueTop_cut`: the sign at glued cut sections.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle IsTriangleStatic TriangleDeterminantOrientation cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (glueOutgoing outgoingBorder)
open FloerAnalysis.Continuation (evalBorder memberRep)
open FloerAnalysis.Orientation (noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A representative that stands still beyond a time stands still beyond every later one. -/
theorem isStaticBeyond_of_le {r : StripRep d X} {R R' : ℝ} (h : r.IsStaticBeyond R)
    (hR : R ≤ R') : r.IsStaticBeyond R' :=
  fun s t t' htt ht ht' => h s t t' htt (hR.trans ht) (hR.trans ht')

/-- The empty border of a triangle followed by the evaluation of a disc at the last corner is the
moved evaluation. -/
theorem noBorder_append_outgoingBorder (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    (noBorder d).append (outgoingBorder (evalBorder p₀ ℓ) T) =
      evalBorder (p₀.1, p₀.2 + 2 * T) ℓ := by
  show (⟨0, 1, _, fun u => Fin.append Fin.elim0
      (fun _ : Fin 1 => ℓ (stripShift (-(2 * T)) u p₀)), _⟩ : StripBorder d) =
    ⟨0, 1, Fin.elim0, fun u _ => ℓ (u (p₀.1, p₀.2 + 2 * T)), 0⟩
  refine border_ext (funext fun u => funext fun i => ?_)
  obtain rfl : i = Fin.natAdd 0 (0 : Fin 1) := Fin.ext (by have := i.isLt; simp)
  rw [Fin.append_right]
  simp [stripShift]

variable {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v z : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' N S T₀ : ℝ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {r₂ : StripRep d X}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {φ : WhitneyClass Tα Tγ (v : X) z}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The seam at the top vertex**: the fibre derivatives of the joined families are one there. -/
theorem fibreDeriv_seam_top
    (hJ : IsJoinedTop Tα Tβ Tγ (x : X) y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) {s t t' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) (ht' : t' < -R) :
    GLUB.fibreDeriv Φ₁ ((s, t), (0 : Fin d → ℂ)) = GLUB.fibreDeriv Φ₂ ((s, t'), 0) := by
  have hR := hJ.fst.time_nonneg
  have h₁ : (((s, t) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V₁ := hJ.fst.subset_source
    ⟨⟨⟨hs, mem_univ _⟩, fun h => by
      have h2 : t = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith⟩, mem_ball_self hJ.fst.radius_pos⟩
  have e : ((s, t) : ℝ × ℝ) + (0, -(2 * ((t - t') / 2))) = (s, t') :=
    Prod.ext (add_zero s) (show t + -(2 * ((t - t') / 2)) = t' by ring)
  have h₂ : ((((s, t) : ℝ × ℝ) + (0, -(2 * ((t - t') / 2))) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V₂ := by
    rw [e]
    exact hJ.snd.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hJ.fst.radius_pos⟩
  have hev : Φ₁ =ᶠ[𝓝 (((s, t) : ℝ × ℝ), (0 : Fin d → ℂ))]
      fun q => Φ₂ (q.1 + (0, -(2 * ((t - t') / 2))), q.2) :=
    (glueTop_eventuallyEq_left (T := (t - t') / 2) hJ.agree hJ.fst.isOpen_source
      (show t < 2 * ((t - t') / 2) - R by linarith) h₁).symm.trans
      (glueTop_eventuallyEq_right (T := (t - t') / 2) hJ.agree hJ.snd.isOpen_source
        (show R < t from ht) h₂)
  have key : GLUB.fibreDeriv Φ₁ (((s, t) : ℝ × ℝ), (0 : Fin d → ℂ)) =
      GLUB.fibreDeriv Φ₂ (((s, t) : ℝ × ℝ) + (0, -(2 * ((t - t') / 2))), 0) :=
    ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
      ((hJ.snd.contMDiffOn.contMDiffAt (hJ.snd.isOpen_source.mem_nhds h₂)).mdifferentiableAt
        (by simp)) hev _
  rwa [e] at key

/-- **The sign at glued cut sections.**  Under the law of splicing at the last corner the moved
evaluation at the two sections, moved apart and added, has the sign of the empty border at the
first times that of the evaluation at the second. -/
theorem exists_sign_glueTop_cut (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    {oac : CoherentOrientation 𝒥 Tα Tγ} (hlaw : o.HasOutgoingLaw oac Jab Jbc Jac)
    (hJac : Jac ∈ 𝒥) (hK : K ∈ 𝒦)
    (hJ : IsJoinedTop Tα Tβ Tγ (x : X) y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    (hN : 1 ≤ N) (hRN : R < N) (hs₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ < ρ)
    (hs₂ : ∀ q ∈ HeegaardFloer.strip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₁ q = 0)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -N → f₂ q = 0)
    (hψ : IsOverTriangle (triangleRep Φ₁ K f₁) K ψ)
    (hb₁ : (noBorder d).IsFraming (triangleOperator (triangleRep Φ₁ K f₁) K) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    (hr₂ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₂ (memberRep Φ₂ (fun _ => Jac) f₂) q q)
    (hφ : r₂.IsOver φ) (hS : r₂.IsStaticBeyond S) (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (hb₂ : (evalBorder p₀ ℓ).IsFraming (r₂.operator Jac) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₁ : ℝ, ∀ T ≥ T₁, ∀ g : ℝ × ℝ → Fin d → ℂ,
      (∀ q ∈ FloerAnalysis.triangleStrip, g q = f₁ q + f₂ (q + (0, -(2 * T)))) →
      ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y z,
      IsOverTriangle (triangleRep (glueTop T Φ₁ Φ₂) K g) K χ →
      (evalBorder (p₀.1, p₀.2 + 2 * T) ℓ).IsFraming
        (triangleOperator (triangleRep (glueTop T Φ₁ Φ₂) K g) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) →
        o.sign χ K (triangleRep (glueTop T Φ₁ Φ₂) K g) (evalBorder (p₀.1, p₀.2 + 2 * T) ℓ) =
          o.sign ψ K (triangleRep Φ₁ K f₁) (noBorder d) *
            oac.sign φ Jac r₂ (evalBorder p₀ ℓ) := by
  have hfz : ∀ q ∈ cornerZone N, f₁ q = 0 := fun q hq => hf₁ q hq.1 (.inr hq.2.le)
  have hflat := isCornerFlat_triangleRep hJ.fst hab hN hRN hfz
  have hfr := isFramedOn_triangle hψ
  -- a common time of standing still
  obtain ⟨S', hS', hSN, hST⟩ : ∃ S' : ℝ, S ≤ S' ∧ N + 4 ≤ S' ∧ T₀ ≤ S' :=
    ⟨max S (max (N + 4) T₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hst := isTriangleStatic_cornerStill_triangleRep hJ.fst hab hN hRN hf₁ hfr hKab hKac hKbc
    hSN hST
  -- the empty border in the mixed frame
  have hno : ∀ b : StripBorder d, b.m = 0 → b.n = 0 → b = noBorder d := fun b =>
    Orientation.eq_noBorder
  have he₁ : (noBorder d).transport
      ((triangleRep Φ₁ K f₁).reframe (cornerStill (triangleRep Φ₁ K f₁) K N) 0)
      ((cornerStill (triangleRep Φ₁ K f₁) K N).reframe (triangleRep Φ₁ K f₁) 0) = noBorder d :=
    hno _ rfl rfl
  have hb₁' := isFraming_cornerStill hψ hflat hb₁
  have hsign₁ := sign_cornerStill o hK hψ hflat hb₁
  rw [he₁] at hb₁' hsign₁
  -- the seam
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1,
      (cornerStill (triangleRep Φ₁ K f₁) K N).frame (s, S') = r₂.frame (s, -S') := fun s hs => by
    have hmem : ((s, S') : ℝ × ℝ) ∈ FloerAnalysis.triangleStrip := ⟨⟨hs, mem_univ _⟩, fun h => by
      have h2 : S' = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith⟩
    have hout : ((s, S') : ℝ × ℝ) ∉ cornerZone N := fun hz => by
      have h2 : |S'| < 1 / 4 := (cornerZone_subset hN hz).2
      rw [abs_of_nonneg (by linarith)] at h2
      linarith
    have hstrip : ((s, -S') : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hs, mem_univ _⟩
    rw [(cornerStill_of_notMem hout).2.1, (hr₂ _ hstrip).2.1, frame_triangleRep,
      Continuation.frame_memberRep,
      hf₁ _ hmem (.inl (show N ≤ |S'| by rw [abs_of_nonneg (by linarith)]; linarith)),
      hf₂ _ hstrip (show -S' ≤ -N by linarith)]
    exact fibreDeriv_seam_top hJ hs (by linarith) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hlaw ψ φ K _ r₂ (noBorder d) (evalBorder p₀ ℓ) S' hJac hK
    (isOverTriangle_cornerStill hψ hflat) hφ hst (isStaticBeyond_of_le hS hS') hseam hb₁' hb₂
  refine ⟨max (max T₂ (N + 4)) (max T₀ (|p₀.2| + 1)), fun T hT g hg χ hχ hfr₀ => ?_⟩
  have hT2 : T₂ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTN : N + 4 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT0 : T₀ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTp : |p₀.2| + 1 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  -- the glued representative
  have hag : ∀ q ∈ ContactIndependence.triangleStrip,
      AgreeAt (triangleRep (glueTop T Φ₁ Φ₂) K g) (glueOutgoing (triangleRep Φ₁ K f₁) r₂ T) q q :=
    fun q hq => agreeAt_glueTop_triangleRep hJ hKac (by linarith) (show N < T by linarith) hT0
      hs₁ hs₂ (fun a ha hNa => hf₁ a ha (.inl (hNa.trans (le_abs_self _)))) hf₂ hg hr₂ hq
  have hzone : ∀ q ∈ cornerZone N, AgreeAt (triangleRep (glueTop T Φ₁ Φ₂) K g)
      (triangleRep Φ₁ K f₁) q q := fun q hq => by
    have hlt : ¬ T ≤ q.2 := fun h => by
      have := abs_lt.1 (cornerZone_subset hN hq).2
      linarith [this.2]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hag q hq.1
    exact ⟨h₁.trans (if_neg hlt), h₂.trans (if_neg hlt), h₃.trans (if_neg hlt),
      h₄.trans (if_neg hlt)⟩
  have hflatG := isCornerFlat_congr hflat hzone
  have hout : ((p₀.1, p₀.2 + 2 * T) : ℝ × ℝ) ∈ ContactIndependence.triangleStrip ∧
      ((p₀.1, p₀.2 + 2 * T) : ℝ × ℝ) ∉ cornerZone N := by
    have h0 := neg_abs_le p₀.2
    refine ⟨⟨⟨hp₀.1, mem_univ _⟩, fun h => ?_⟩, fun hz => ?_⟩
    · have h2 : p₀.2 + 2 * T = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith
    · have h2 : p₀.2 + 2 * T < 1 / 4 := (abs_lt.1 (cornerZone_subset hN hz).2).2
      linarith
  -- the mixed frame at the glued section
  have heG : (evalBorder (p₀.1, p₀.2 + 2 * T) ℓ).transport
      ((triangleRep (glueTop T Φ₁ Φ₂) K g).reframe
        (cornerStill (triangleRep (glueTop T Φ₁ Φ₂) K g) K N) 0)
      ((cornerStill (triangleRep (glueTop T Φ₁ Φ₂) K g) K N).reframe
        (triangleRep (glueTop T Φ₁ Φ₂) K g) 0) = evalBorder (p₀.1, p₀.2 + 2 * T) ℓ := by
    refine border_ext (funext fun u => funext fun _ => congrArg ℓ ?_)
    simp only [StripRep.reframe, sub_zero, (cornerStill_of_notMem hout.2).2.1]
    exact (isFramedOn_triangle hχ).coframe_frame hout.1 _
  have hsignG := sign_cornerStill o hK hχ hflatG hfr₀
  have hfrG := isFraming_cornerStill hχ hflatG hfr₀
  rw [heG] at hsignG hfrG
  -- the spliced representative
  have hagS : ∀ q ∈ ContactIndependence.triangleStrip,
      AgreeAt (glueOutgoing (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ T)
        (cornerStill (triangleRep (glueTop T Φ₁ Φ₂) K g) K N) q q := by
    intro q hq
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hag q hq
    by_cases hle : T ≤ q.2
    · have hz : q ∉ cornerZone N := fun hz => by
        have := abs_lt.1 (cornerZone_subset hN hz).2
        linarith [this.2]
      obtain ⟨k₁, k₂, k₃, k₄⟩ := cornerStill_of_notMem
        (r := triangleRep (glueTop T Φ₁ Φ₂) K g) (K := K) hz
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
  rw [noBorder_append_outgoingBorder,
    sign_congr_triangle o hK hχG hagS (b := evalBorder (p₀.1, p₀.2 + 2 * T) ℓ) rfl
      (fun ξ ξ' he => funext fun _ => congrArg ℓ (he hout.1)) hfrG, hsignG, hsign₁] at hlawT
  rw [hlawT]
  simp [show (noBorder d).m = 0 from rfl]

end FarFloer.Signs

end
