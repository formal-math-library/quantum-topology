/-
The sign of the evaluation at the disc near a spliced section at the top vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TopCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.DiscCut
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GluedCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.RigidNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TriangleCut

/-!
# The sign near a spliced section

Let a rigid triangle and a disc be the pieces at the top vertex.  Their cuts, moved apart and
added, lie as near the spliced section as wished, and there the evaluation at the disc completes
the linearisation.  So along the segment to any good section of the same ball its sign is constant:
it is the sign of the triangle times that of the disc.

## Main results

* `FarFloer.Signs.exists_cut_rigid`: the triangle cut off late.
* `FarFloer.Signs.sign_eval_ball_punctured`: balls on a strip with the one puncture.
* `FarFloer.Signs.exists_sign_top_slice`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle TriangleDeterminantOrientation)
open FloerAnalysis.Continuation (evalBorder memberRep)
open FloerAnalysis.Orientation (noBorder)
open GLUB (Coefficients)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section OnePuncture

variable {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ₀ : ℝ × ℝ → Fin d → ℂ} {C₀ : Finset ℝ}
  {hC₀ : IsSpaced C₀}
  (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (hu₀ : IsTriangleSection Φ ρ ξ₀ u)
  (hr : r < ρ) (h₀ : C₀ = {0})
include hS hK hp hp' hc hu hu₀ hr h₀

/-- **The triangle cut off late.**  A rigid good section has as near as wished good ones that vanish
deep at the three ends, at which the empty border frames with the same sign. -/
theorem exists_cut_rigid {ξ : PuncturedSections d hC₀ p} (hf : rep ξ ∈ triangleSections d)
    (hξ : ∀ q, ‖rep ξ q‖ ≤ r)
    (hb : Function.Bijective (fderiv ℝ (fun η : PuncturedSections d hC₀ p =>
      puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ η : PuncturedSections d hC₀ p,
      rep η ∈ triangleSections d ∧ (∀ q, ‖rep η q‖ ≤ r) ∧
      (∀ q : ℝ × ℝ, N + 1 ≤ |q.2| ∨ (cornerCoord q).2 ≤ -(N + 1) → rep η q = 0) ∧
      ‖η - ξ‖ ≤ δ ∧
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (rep η)) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) ∧
      o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
          (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (rep η)) (noBorder d) =
        o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
          (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (rep ξ)) (noBorder d) := by
  subst h₀
  obtain ⟨δ₁, hδ₁, hnear⟩ := exists_sign_rigid_near hS hp hp' hc o hK hu hu₀ hf hr hξ hb
  obtain ⟨N₀, hN₀⟩ := exists_triangleSection_vanishing (p := p) hp hp' ⟨rep ξ, hf⟩
    (fun q _ => hξ q) (lt_min hδ hδ₁)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨g, hgr, hg0, hgd⟩ := hN₀ N hN
  have he : triangleSectionEmb (p := p) hp hp' ⟨rep ξ, hf⟩ = ξ :=
    eq_of_rep_eq hp hp' (rep_triangleSectionEmb hp hp' _)
  have hg := rep_triangleSectionEmb (p := p) hp hp' g
  rw [he] at hgd
  have hmem : rep (triangleSectionEmb (p := p) hp hp' g) ∈ triangleSections d := by
    rw [hg]
    exact g.2
  have hle : ∀ q, ‖rep (triangleSectionEmb (p := p) hp hp' g) q‖ ≤ r := fun q => by
    rw [hg]
    by_cases hq : q ∈ FloerAnalysis.triangleStrip
    · exact hgr q hq
    · rw [g.2.1.1 q hq, norm_zero]
      exact (norm_nonneg _).trans (hξ q)
  exact ⟨_, hmem, hle, fun q hq => by rw [hg]; exact hg0 q hq, hgd.trans (min_le_left _ _),
    hnear _ hmem hle (hgd.trans (min_le_right _ _))⟩

/-- **Balls on the strip with the one puncture**: where an evaluation completes in a ball of small
sections it frames and has one sign at the good ones. -/
theorem sign_eval_ball_punctured {ξ₁ ξ₂ : PuncturedSections d hC₀ p}
    (hf₁ : rep ξ₁ ∈ triangleSections d) (hf₂ : rep ξ₂ ∈ triangleSections d)
    (hr₁ : ∀ q, ‖rep ξ₁ q‖ ≤ r) (hr₂ : ∀ q, ‖rep ξ₂ q‖ ≤ r) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {c : PuncturedSections d hC₀ p} {δ : ℝ} (h₁ : ‖ξ₁ - c‖ ≤ δ) (h₂ : ‖ξ₂ - c‖ ≤ δ)
    (hb : ∀ ξ : PuncturedSections d hC₀ p, (∀ q, ‖rep ξ q‖ ≤ r) → ‖ξ - c‖ ≤ δ →
      Function.Bijective fun w : PuncturedSections d hC₀ p =>
        (fderiv ℝ (fun η : PuncturedSections d hC₀ p =>
            puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
          ℓ (rep w q₀))) :
    (evalBorder q₀ ℓ).IsFraming (triangleOperator (triangleRep Φ K (rep ξ₁)) K)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
          (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (rep ξ₂)) (evalBorder q₀ ℓ) =
        o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
          (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (rep ξ₁)) (evalBorder q₀ ℓ) := by
  subst h₀
  refine ⟨isFraming_triangleRep_eval hS hp hp' hc hf₁ ⟨r, hr, hr₁⟩ hq₀ (hb ξ₁ hr₁ h₁),
    sign_eval_segment hS hp hp' hc hu hu₀ o hK hf₁ hf₂ hr hr₁ hr₂ hq₀ fun τ hτ =>
      hb _ (fun q => ?_) ?_⟩
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
    nlinarith [hr₁ q, hr₂ q, hτ.1, hτ.2]
  · exact mem_closedBall_iff_norm.1 (convex_closedBall c δ (mem_closedBall_iff_norm.2 h₁)
      (mem_closedBall_iff_norm.2 h₂) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ))

end OnePuncture

section CutSum

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)} {r A δ N T : ℝ}

/-- Two small cuts moved apart and added are good, small and near the spliced section. -/
theorem exists_cut_sum (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hr : 0 ≤ r) (hN₁ : 1 ≤ N)
    (hpair : ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
      (η₂ : PuncturedSections d (hC true) p), ‖shiftPair hN η₁ η₂ - gluedSection P hN‖ ≤
        A * (‖η₁ - (P false).sol‖ + ‖η₂ - (P true).sol‖))
    (hA : 0 < A) {η₁ : PuncturedSections d (hC false) p} {η₂ : PuncturedSections d (hC true) p}
    {f : ℝ × ℝ → Fin d → ℂ} (hη₁ : rep η₁ ∈ triangleSections d) (hη₁r : ∀ q, ‖rep η₁ q‖ ≤ r / 2)
    (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₁ q = 0)
    (hη₁d : ‖η₁ - (P false).sol‖ ≤ δ / (2 * A)) (hη₂ : EqOn (rep η₂) f HeegaardFloer.strip)
    (hfs : ContDiffOn ℝ ∞ f HeegaardFloer.strip)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2)
    (hf0 : ∀ q ∈ HeegaardFloer.strip, N ≤ |q.2| → f q = 0)
    (hη₂d : ‖η₂ - (P true).sol‖ ≤ δ / (2 * A)) (hN : IsLongNeck C T) (hT : N + 2 ≤ T) :
    rep (shiftPair hN η₁ η₂) ∈ triangleSections d ∧
      (∀ q ∈ FloerAnalysis.triangleStrip,
        rep (shiftPair hN η₁ η₂) q = rep η₁ q + f (q + (0, -(2 * T)))) ∧
      (∀ q, ‖rep (shiftPair hN η₁ η₂) q‖ ≤ 3 * r / 4) ∧
      ‖shiftPair hN η₁ η₂ - gluedSection P hN‖ ≤ δ := by
  obtain ⟨hζs, hζ⟩ := exists_glued_cut_section hC₁ hC₂ hN₁ η₁ η₂ hf₁ hη₁
    (fun q hq h => (hη₂ hq).trans (hf0 q hq h)) (hfs.congr fun q hq => hη₂ hq) hT hN
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, -(2 * T)) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  have hg : ∀ q ∈ FloerAnalysis.triangleStrip, rep (shiftPair hN η₁ η₂) q =
      rep η₁ q + f (q + (0, -(2 * T))) := fun q hq => by rw [hζ q hq, hη₂ (hsh q hq)]
  refine ⟨hζs, hg, fun q => ?_, (hpair T (by linarith) hN η₁ η₂).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add hη₁d hη₂d) hA.le).trans_eq (by field_simp; ring)⟩
  by_cases hq : q ∈ FloerAnalysis.triangleStrip
  · rw [hg q hq]
    rcases le_or_gt N q.2 with h | h
    · rw [hf₁ q hq (.inl (h.trans (le_abs_self _))), zero_add]
      linarith [hf₂ _ (hsh q hq)]
    · rw [hf0 _ (hsh q hq) (by rw [le_abs]; right; simp only [Prod.snd_add]; linarith), add_zero]
      linarith [hη₁r q]
  · rw [show rep (shiftPair hN η₁ η₂) q = 0 from hζs.1.1 q hq, norm_zero]
    linarith

end CutSum

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {oac : CoherentOrientation 𝒥 Tα Tγ}
  {F : Orientation.FramedTori (d := d) Tα Tγ}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v z : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r S : ℝ}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {u₀ : C(closedBall (0 : ℂ) 1, X)} {φ : WhitneyClass Tα Tγ (v : X) z}

/-- **The sign near the spliced section.**  At the good sections of one ball about the spliced
section, for late necks, the evaluation at the disc completes the linearisation, with the sign of
the rigid triangle times that of the disc. -/
theorem exists_sign_top_slice [∀ k, CompleteSpace (G k)] [Subsingleton (G false)]
    (hlaw : o.HasOutgoingLaw oac Jab Jbc Jac) (hJac : Jac ∈ 𝒥) (hK : K ∈ 𝒦)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hS₂ : IsTriangleSetting Tα Tβ Tγ (x : X) y z Jab Jbc Jac K)
    (hJ : IsJoinedTop Tα Tβ Tγ (x : X) y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ B : ℝ} (hPj : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hab : ∀ᶠ T in atTop, ∃ R₁, IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K))
    {π : PuncturedSections d (hC true) p →L[ℝ] ℝ} (hfun : ∀ ξ, (P true).functional ξ = 0 ↔ π ξ = 0)
    {xD : PuncturedSections d (hC true) p}
    (hxD : (P true).coeff.deriv (P true).jets (P true).inBall xD = 0) (hπ1 : π xD = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hpos : 0 < ℓ (rep xD p₀))
    (hu₀W : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u₀)
    (hu₀ : IsTriangleSection Φ₁ ρ (rep (P false).sol) u₀)
    (hgood : rep (P false).sol ∈ triangleSections d)
    (hrigid : Function.Bijective (fderiv ℝ (fun η : PuncturedSections d (hC false) p =>
      puncturedMap (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) (P false).sol))
    (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tα Tγ (fun _ => Jac) S)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) Jac ∈ 𝒥)
    {ξD : TR.StripSections d p} (hξD : Continuation.IsDecayingSection ρ (CR.rep ξD))
    (D : {D : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tγ (v : X) z D})
    (hD : ∀ q ∈ HeegaardFloer.strip, stripForm D.1 q = Φ₂ (q, CR.rep ξD q))
    (hφ : Quot.mk _ D = φ)
    (hsol₂ : EqOn (rep (P true).sol) (CR.rep ξD) HeegaardFloer.strip)
    (hbD : Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (Continuation.equation (p := p) Φ₂ fun _ => Jac) ξD w, ℓ (CR.rep w p₀))) :
    ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) → ‖ξ - gluedSection P hN‖ ≤ δ →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y z u),
      IsTriangleSection (glueTop T Φ₁ Φ₂) ρ (rep ξ) u →
        (Function.Bijective fun w : PuncturedSections d (hN.isSpaced hC) p =>
          (fderiv ℝ (fun η => gluedEquation Φ₁ Φ₂ K T η) ξ w, ℓ (rep w (p₀ + (0, 2 * T))))) ∧
        o.sign (Quot.mk _ ⟨u, hu⟩) K (triangleRep (glueTop T Φ₁ Φ₂) K (rep ξ))
            (evalBorder (p₀ + (0, 2 * T)) ℓ) =
          o.sign (Quot.mk _ ⟨u₀, hu₀W⟩) K (triangleRep Φ₁ K (rep (P false).sol)) (noBorder d) *
            Orientation.familySign oac φ (memberRep Φ₂ (fun _ => Jac) (CR.rep ξD)) (fun _ => Jac)
              (evalBorder p₀ ℓ) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hR := hJ.fst.time_nonneg
  obtain ⟨δs, hδs, Ts, hslice⟩ := exists_top_slice (Φ₁ := Φ₁) (Φ₂ := Φ₂) (J := K) hr hC₁ hC₂ hrad
    hp hp' hPj hreg hcoef hab hfun hxD hπ1 hp₀ hpos
  obtain ⟨A, hA, hpair⟩ := exists_norm_shiftPair_sub_le (p := p) P
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hδ₁ : 0 < δs / (2 * A) := div_pos hδs (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_cut_rigid o hS₁ hK hp hp' hJ.fst hu₀W hu₀ (r := r / 2) (by linarith)
    hC₁ hgood (norm_rep_sol_le hrad false) hrigid hδ₁
  obtain ⟨N₂, hN₂⟩ := exists_cut_disc (o := oac) hI hF hp hp' hL hJ.snd hξD D hD hφ hp₀ hbD hC₂
    hsol₂ hδ₁
  obtain ⟨N, hNN₁, hNN₂, hN1, hNR⟩ : ∃ N : ℝ, N₁ ≤ N ∧ N₂ ≤ N ∧ 1 ≤ N ∧ R ≤ N :=
    ⟨max (max N₁ N₂) (max 1 R), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨η₁, hη₁, hη₁r, hη₁0, hη₁d, hfr₁, hs₁⟩ := hN₁ N hNN₁
  obtain ⟨η₂, f, hη₂, hfd, hf0, hfle, hη₂d, hfo, hffr, hfs, -⟩ := hN₂ N hNN₂
  obtain ⟨hst, hstat, hag, hbst, hsst⟩ := sign_stillRep_memberRep (o := oac) hI hF hL hJac hs
    hJ.snd hf0 hfo (R' := max (N + 2) (R + 1)) (lt_max_of_lt_left (by linarith))
    (le_max_right _ _) (g := evalBorder p₀ ℓ) rfl
    (fun _ _ h => funext fun _ => congrArg ℓ (h hp₀)) hffr
  obtain ⟨R', habΦ⟩ := hS₁.coeff _ _ _ _ _ _ hJ.fst
  obtain ⟨T₁, hKab, hKac, hKbc⟩ := hS₁.late
  have hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip,
      (N + 1 ≤ |q.2| ∨ (cornerCoord q).2 ≤ -(N + 1)) → rep η₁ q = 0 := fun q _ => hη₁0 q
  have hf₂ : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2 := fun q hq =>
    (hfle q hq).trans ((hsol₂ hq ▸ norm_rep_sol_le hrad true q))
  have hψ : IsOverTriangle (triangleRep Φ₁ K (rep η₁)) K (Quot.mk _ ⟨u₀, hu₀W⟩) :=
    isOverTriangle_of_section hS₁ hp hp' hJ.fst hu₀W hu₀ hη₁ (show r / 2 < ρ by linarith)
      fun q _ => hη₁r q
  obtain ⟨T₂, hcut⟩ := exists_sign_glueTop_cut o hlaw hJac hK hJ habΦ hKab hKac hKbc
    (show 1 ≤ N + 1 by linarith) (show R < N + 1 by linarith)
    (fun q _ => (hη₁r q).trans_lt (by linarith)) (fun q hq => (hf₂ q hq).trans_lt (by linarith))
    hf₁ (fun q hq hle => hf0 q hq (by linarith [neg_le_abs q.2])) hψ hfr₁ hag hst hstat hp₀ hbst
  refine ⟨δs, hδs, max (max Ts T₂) (max (N + 3) |p₀.2|),
    fun T hT hN ξ hξs hξb hξδ u hu hξu => ?_⟩
  obtain ⟨hT1, hT2⟩ := max_lt_iff.1 hT
  obtain ⟨hTs, hTc⟩ := max_lt_iff.1 hT1
  obtain ⟨hTN, hTp⟩ := max_lt_iff.1 hT2
  -- the cut sum
  obtain ⟨hζs, hg, hζb, hζδ⟩ := exists_cut_sum hC₁ hC₂ (by linarith) (show 1 ≤ N + 1 by linarith)
    hpair hA0 hη₁ hη₁r hf₁ hη₁d hη₂ hfd.contDiffOn hf₂ hf0 hη₂d hN
    (show N + 1 + 2 ≤ T by linarith)
  -- the segment
  have hC' : gluePunctures C T = {0} := by simp [gluePunctures, hC₁, hC₂]
  have hq₀ : p₀ + (0, 2 * T) ∈ ContactIndependence.triangleStrip :=
    ⟨⟨by simpa using hp₀.1, mem_univ _⟩, fun h => by
      have h2 : p₀.2 + 2 * T = 0 := by simpa using congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith [neg_abs_le p₀.2]⟩
  have hge : (fun η : PuncturedSections d (hN.isSpaced hC) p => gluedEquation Φ₁ Φ₂ K T η) =
      fun η => puncturedMap
        (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η) := rfl
  obtain ⟨-, -, -, -, -, hbij⟩ := hslice T hTs hN ξ hξb hξδ
  refine ⟨hbij, ?_⟩
  have hc := hJ.isTriangleChart_glue (T := T) (by linarith)
  obtain ⟨hfr, hseg⟩ := sign_eval_ball_punctured o hS₂ hK hp hp' hc hu hξu
    (r := 3 * r / 4) (by linarith) hC' hζs hξs hζb hξb hq₀ (ℓ := ℓ) hζδ hξδ fun η h₁ h₂ => by
      obtain ⟨-, -, -, -, -, h⟩ := hslice T hTs hN η h₁ h₂
      rwa [hge] at h
  have hover : IsOverTriangle (triangleRep (glueTop T Φ₁ Φ₂) K (rep (shiftPair hN η₁ η₂))) K
      (Quot.mk _ ⟨u, hu⟩) :=
    isOverTriangle_of_section hS₂ hp hp' hc hu hξu hζs (show 3 * r / 4 < ρ by linarith)
      fun q _ => hζb q
  have he : p₀ + ((0 : ℝ), 2 * T) = (p₀.1, p₀.2 + 2 * T) := Prod.ext (add_zero _) rfl
  rw [he] at hfr hseg ⊢
  rw [hseg, hcut T hTc.le _ hg _ hover hfr, hs₁, hsst, hfs]

end FarFloer.Signs

end
