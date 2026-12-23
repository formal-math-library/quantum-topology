/-
Approximate sections and evaluations along the neck at the top vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.CentredSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.GluedNear
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Evaluations at the top vertex

At a long neck `2 T` the spliced section approximates the triangles spliced at lengths a little
above `2 T`: their readings are uniformly near it, so their sections are near it in norm, where
the evaluation at the disc has one sign.  The value of the form follows the disc moved down, so it
is lower at the greater length.

## Main results

* `FarFloer.Signs.exists_endpoint_window`: a form that grows along the disc separates two times.
* `FarFloer.Signs.exists_top_approximations`: the approximations along the neck.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleDeterminantOrientation triangleSections)
open GLUB (Coefficients)
open HeegaardFloer (strip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A form that grows along a map at a point takes, near the value a little before and near the
value at the point, values that are strictly apart. -/
theorem exists_endpoint_window {Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {W₂ : Set ((ℝ × ℝ) × X)}
    (hW : IsOpen W₂) (hΨ : ContinuousOn Ψ₂ W₂) {f : ℝ → X} (hf : Continuous f) {p₀ : ℝ × ℝ}
    (hmem : (p₀, f 0) ∈ W₂) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {v : ℝ} (hv : 0 < v)
    (hder : HasDerivAt (fun h => ℓ (Ψ₂ (p₀, f h))) v 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ η ∧ ∃ e > 0, ∀ x x', dist x (f 0) ≤ e → dist x' (f (-δ)) ≤ e →
      ℓ (Ψ₂ (p₀, x')) < ℓ (Ψ₂ (p₀, x)) := by
  set F : X → ℝ := fun x => ℓ (Ψ₂ (p₀, x))
  have hO : IsOpen {x : X | (p₀, x) ∈ W₂} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have hF : ∀ x, (p₀, x) ∈ W₂ → ContinuousAt F x := fun x hx =>
    ℓ.continuous.continuousAt.comp ((hΨ.continuousAt (hW.mem_nhds hx)).comp
      (f := fun x => (p₀, x)) (continuous_const.prodMk continuous_id).continuousAt)
  have hpos : ∀ᶠ h in 𝓝[<] (0 : ℝ), F (f h) < F (f 0) ∧ (p₀, f h) ∈ W₂ := by
    refine (((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono 0 fun h hh => ne_of_lt hh)).eventually (lt_mem_nhds hv)).and
      (eventually_nhdsWithin_of_eventually_nhds
        (hf.continuousAt.eventually_mem (hO.mem_nhds hmem))) |>.mp ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0) ⟨hs, hm⟩
    rw [slope_def_field, sub_zero, div_pos_iff] at hs
    refine ⟨?_, hm⟩
    rcases hs with ⟨-, h0⟩ | ⟨hlt, -⟩
    · linarith
    · exact sub_neg.1 hlt
  obtain ⟨h, ⟨hlt, hm⟩, hh⟩ := (hpos.and (Ioo_mem_nhdsLT (neg_lt_zero.2 hη))).exists
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
  obtain ⟨e₁, he₁, hb₁⟩ :=
    Metric.eventually_nhds_iff.1 ((hF _ hmem).eventually (lt_mem_nhds hc₂))
  obtain ⟨e₂, he₂, hb₂⟩ :=
    Metric.eventually_nhds_iff.1 ((hF _ hm).eventually (gt_mem_nhds hc₁))
  refine ⟨-h, neg_pos.2 hh.2, by linarith [hh.1], min e₁ e₂ / 2, half_pos (lt_min he₁ he₂),
    fun x x' hx hx' => ?_⟩
  rw [neg_neg] at hx'
  exact (hb₂ (hx'.trans_lt ((half_lt_self (lt_min he₁ he₂)).trans_le (min_le_right _ _)))).trans
    (hb₁ (hx.trans_lt ((half_lt_self (lt_min he₁ he₂)).trans_le (min_le_left _ _))))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A map of the disk read along the line through a point of the strip is continuous. -/
theorem continuous_stripForm_moved (D : C(closedBall (0 : ℂ) 1, X)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) : Continuous fun h : ℝ => stripForm D (p₀.1, p₀.2 + h) :=
  (D.continuous.comp (GLUB.continuous_stripPointIn.comp
    ((continuous_const (y := (⟨p₀.1, hp₀.1⟩ : Icc (0 : ℝ) 1))).prodMk
      (continuous_const.add continuous_id)))).congr fun h =>
    GLUB.apply_stripPointIn D ⟨p₀.1, hp₀.1⟩ (p₀.2 + h)

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A map spliced at one time is uniformly near the splice at a nearby time. -/
theorem dist_splice_le_of_isSplicedAt {f₁ f₂ w : Icc (0 : ℝ) 1 → ℝ → X} {b b' ε e : ℝ}
    (h : GLUB.IsSplicedAt f₁ f₂ ε 0 b w) (hε : ε ≤ e / 2)
    (hd : ∀ s t, dist (GLUB.splice f₁ f₂ 0 b s t) (GLUB.splice f₁ f₂ 0 b' s t) ≤ e / 2)
    (s : Icc (0 : ℝ) 1) (t : ℝ) : dist (w s t) (GLUB.splice f₁ f₂ 0 b' s t) ≤ e :=
  (dist_triangle _ _ _).trans ((add_le_add ((h.2 s t).trans hε) (hd s t)).trans (add_halves e).le)

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At the neck `2 T` the value of the form at the disc follows the disc moved down, so where it
separates two times it is lower at maps spliced at the length `2 T + δ` than at `2 T`. -/
theorem triangleCoordinate_glueTop_lt {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {f₁ : Icc (0 : ℝ) 1 → ℝ → X} {D w w' : C(closedBall (0 : ℂ) 1, X)} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {T δ ε e : ℝ} (hδ : 0 ≤ δ)
    (hT : |p₀.2| + δ + 1 < T) (hε : ε ≤ e)
    (hwin : ∀ x x', dist x (stripForm D (p₀.1, p₀.2 + 0)) ≤ e →
      dist x' (stripForm D (p₀.1, p₀.2 + -δ)) ≤ e → ℓ (Ψ₂ (p₀, x')) < ℓ (Ψ₂ (p₀, x)))
    (hw : GLUB.IsSplicedAt f₁ (fun s t => D (GLUB.stripPointIn s t)) ε 0 (2 * T)
      fun s t => w (GLUB.stripPointIn s t))
    (hw' : GLUB.IsSplicedAt f₁ (fun s t => D (GLUB.stripPointIn s t)) ε 0 (2 * T + δ)
      fun s t => w' (GLUB.stripPointIn s t)) :
    triangleCoordinate (glueTop T Ψ₁ Ψ₂) (p₀ + (0, 2 * T)) ℓ w' <
      triangleCoordinate (glueTop T Ψ₁ Ψ₂) (p₀ + (0, 2 * T)) ℓ w := by
  have he : p₀ + ((0 : ℝ), 2 * T) = (p₀.1, p₀.2 + 2 * T) := by ext <;> simp
  have hlt : T < (p₀.1, p₀.2 + 2 * T).2 := by linarith [neg_abs_le p₀.2]
  have hval : ∀ u : C(closedBall (0 : ℂ) 1, X),
      triangleCoordinate (glueTop T Ψ₁ Ψ₂) (p₀.1, p₀.2 + 2 * T) ℓ u =
        ℓ (Ψ₂ (p₀, stripForm u (p₀.1, p₀.2 + 2 * T))) := fun u => by
    rw [triangleCoordinate, glueTop_of_lt hlt]
    simp
  have hdist : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (c : ℝ), 0 ≤ c → c ≤ δ →
      GLUB.IsSplicedAt f₁ (fun s t => D (GLUB.stripPointIn s t)) ε 0 (2 * T + c)
        (fun s t => u (GLUB.stripPointIn s t)) →
      dist (stripForm u (p₀.1, p₀.2 + 2 * T)) (stripForm D (p₀.1, p₀.2 + -c)) ≤ e :=
    fun u c hc₀ hcδ hs => by
      have h := hs.2 ⟨p₀.1, hp₀.1⟩ (p₀.2 + 2 * T)
      simp only [GLUB.splice, GLUB.apply_stripPointIn] at h
      rw [if_neg (by linarith [neg_abs_le p₀.2]),
        show p₀.2 + 2 * T - (2 * T + c) = p₀.2 + -c by ring] at h
      exact h.trans hε
  have dw := hdist w 0 le_rfl hδ (by simpa using hw)
  rw [neg_zero] at dw
  rw [he, hval, hval]
  exact hwin _ _ dw (hdist w' δ hδ le_rfl hw')

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- What holds of the good zeros near a map on a strip with the one puncture holds of those on the
strip punctured at zero. -/
theorem eval_of_puncture_eq {C' : Finset ℝ} {hC' : IsSpaced C'} (h : C' = {0})
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    {g : ℝ × ℝ → Fin d → ℂ} {m : ℝ} {q₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Prop}
    (H : ∀ ζ : PuncturedSections d hC' p, IsTriangleSection Φ ρ (rep ζ) u →
      rep ζ ∈ triangleSections d →
      puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ζ) = 0 →
      (∀ q ∈ triangleStrip, ‖rep ζ q - g q‖ ≤ m) →
      (Function.Bijective fun w : PuncturedSections d hC' p =>
        (fderiv ℝ (fun η => puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ζ w,
          ℓ (rep w q₀))) ∧ Q (rep ζ))
    (ξ : PuncturedSections d isSpaced_zero p) (h₁ : IsTriangleSection Φ ρ (rep ξ) u)
    (h₂ : rep ξ ∈ triangleSections d) (h₃ : triangleEquation (p := p) Φ K ξ = 0)
    (h₄ : ∀ q ∈ triangleStrip, ‖rep ξ q - g q‖ ≤ m) :
    (Function.Bijective fun w : PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (rep w q₀))) ∧ Q (rep ξ) := by
  subst h
  exact H ξ h₁ h₂ h₃ h₄

variable (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v z : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {u₀ D : C(closedBall (0 : ℂ) 1, X)} {A : Type*} [TopologicalSpace A]
  {ev : A → C(closedBall (0 : ℂ) 1, X)} {χ : TriangleClass Tα Tβ Tγ (x : X) y z}

/-- The good zeros of the space within `m` of the spliced section in the values are near it in
norm, so the evaluation at the disc completes the linearisation there with the sign `s`. -/
theorem sign_top_member (hC₁ : C false = {0}) (hC₂ : C true = ∅)
    (hrad : ∀ k, (P k).coeff.radius = r) {T : ℝ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × X)} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {R : ℝ}
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y z (glueTop T Φ₁ Φ₂) Ψ V W ρ R)
    (hA : IsTriangleSpace p K χ ev) (hN : IsLongNeck C T) {m mN δs : ℝ}
    (hnear : ∀ ζ : PuncturedSections d (hN.isSpaced hC) p,
      gluedEquation Φ₁ Φ₂ K T (gluedSection P hN + ζ) = 0 → (∀ q, ‖rep ζ q‖ ≤ mN) → ‖ζ‖ ≤ δs)
    {q₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {s : ℤ}
    (hsign : ∀ ξ : PuncturedSections d (hN.isSpaced hC) p, rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) → ‖ξ - gluedSection P hN‖ ≤ δs →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y z u),
      IsTriangleSection (glueTop T Φ₁ Φ₂) ρ (rep ξ) u →
        (Function.Bijective fun w : PuncturedSections d (hN.isSpaced hC) p =>
          (fderiv ℝ (fun η => gluedEquation Φ₁ Φ₂ K T η) ξ w, ℓ (rep w q₀))) ∧
        o.sign (Quot.mk _ ⟨u, hu⟩) K (triangleRep (glueTop T Φ₁ Φ₂) K (rep ξ))
            (Continuation.evalBorder q₀ ℓ) = s)
    (hmN : m ≤ mN) (hmr : m ≤ r / 4) (hm : 0 ≤ m) (a : A)
    (ξ : PuncturedSections d isSpaced_zero p)
    (hξ : IsTriangleSection (glueTop T Φ₁ Φ₂) ρ (rep ξ) (ev a))
    (hξm : ∀ q ∈ triangleStrip, ‖rep ξ q - rep (gluedSection P hN) q‖ ≤ m) :
    (Function.Bijective fun w : PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) (glueTop T Φ₁ Φ₂) K) ξ w, ℓ (rep w q₀))) ∧
    o.sign χ K (triangleRep (glueTop T Φ₁ Φ₂) K (rep ξ)) (Continuation.evalBorder q₀ ℓ) = s := by
  have hC' : gluePunctures C T = {0} := by simp [gluePunctures, hC₁, hC₂]
  obtain ⟨hu, hχ⟩ := hA.class_eq a
  obtain ⟨hgood, hzero⟩ := hA.good _ _ _ _ _ _ hc a ξ hξ
  refine eval_of_puncture_eq (hC' := hN.isSpaced hC) hC' (Q := fun f =>
    o.sign χ K (triangleRep (glueTop T Φ₁ Φ₂) K f) (Continuation.evalBorder q₀ ℓ) = s)
    (fun ζ h₁ h₂ h₃ h₄ => ?_) ξ hξ hgood hzero hξm
  have hsup : ∀ q, ‖rep (ζ - gluedSection P hN) q‖ ≤ m := fun q => by
    by_cases hq : q ∈ triangleStrip
    · rw [map_sub, Pi.sub_apply]
      exact h₄ q hq
    · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue hC₁ hC₂]), norm_zero]
      exact hm
  have hb : ∀ q, ‖rep ζ q‖ ≤ 3 * r / 4 := fun q => by
    have h := hsup q
    rw [map_sub, Pi.sub_apply] at h
    linarith [norm_le_norm_add_norm_sub' (rep ζ q) (rep (gluedSection P hN) q),
      norm_rep_gluedSection_le (P := P) hC₁ hC₂ hrad hN q]
  have hz : gluedEquation Φ₁ Φ₂ K T (gluedSection P hN + (ζ - gluedSection P hN)) = 0 := by
    rw [add_sub_cancel]
    exact h₃
  obtain ⟨hbij, hs⟩ := hsign ζ h₂ hb (hnear _ hz fun q => (hsup q).trans hmN) (ev a) hu h₁
  exact ⟨hbij, hχ ▸ hs⟩

/-- **The approximations at the top vertex.**  Where the evaluation at the disc completes the
linearisation near the spliced section with the sign `s` and grows along the disc, the spliced
sections approximate the maps spliced along short intervals of late lengths, with that sign, and
the value of the form is lower at the far end. -/
theorem exists_top_approximations [∀ k, CompleteSpace (G k)]
    (hJ : IsJoinedTop Tα Tβ Tγ (x : X) y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hu₀ : IsTriangleSection Φ₁ ρ (rep (P false).sol) u₀)
    (hsol₂ : ∀ q ∈ strip, stripForm D q = Φ₂ (q, rep (P true).sol q))
    (hnode : D (vertexPoint 2) = u₀ (vertexPoint 0))
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ B : ℝ} (hPj : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hbd : ∀ k, ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L * m)
    (hA : IsTriangleSpace p K χ ev) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hder : HasDerivAt (fun h => ℓ (Ψ₂ (p₀, stripForm D (p₀.1, p₀.2 + h)))) w₀ 0) {s : ℤ}
    (hsign : ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) → ‖ξ - gluedSection P hN‖ ≤ δ →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y z u),
      IsTriangleSection (glueTop T Φ₁ Φ₂) ρ (rep ξ) u →
        (Function.Bijective fun w : PuncturedSections d (hN.isSpaced hC) p =>
          (fderiv ℝ (fun η => gluedEquation Φ₁ Φ₂ K T η) ξ w, ℓ (rep w (p₀ + (0, 2 * T))))) ∧
        o.sign (Quot.mk _ ⟨u, hu⟩) K (triangleRep (glueTop T Φ₁ Φ₂) K (rep ξ))
            (Continuation.evalBorder (p₀ + (0, 2 * T)) ℓ) = s) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (r m : ℝ) (g : ℝ × ℝ → Fin d → ℂ),
        IsTriangleChart Tα Tβ Tγ (x : X) y z Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧ r < ρ ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 0 s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (vertexReading 0 s t)) →
          ∀ q ∈ triangleStrip, (q, stripForm (ev a) q) ∈ W ∧
            ‖Ψ (q, stripForm (ev a) q)‖ ≤ r ∧ ‖Ψ (q, stripForm (ev a) q) - g q‖ ≤ m) ∧
        (∀ a (ξ : PuncturedSections d isSpaced_zero p),
          IsTriangleSection Φ ρ (rep ξ) (ev a) →
          (∀ q ∈ triangleStrip, ‖rep ξ q - g q‖ ≤ m) →
          (Function.Bijective fun w : PuncturedSections d isSpaced_zero p =>
            (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (rep w q₀))) ∧
          o.sign χ K (triangleRep Φ K (rep ξ)) (Continuation.evalBorder q₀ ℓ) = s) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 0 s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 L₀ (fun s t => ev a (vertexReading 0 s t)) →
          GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 0 s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading 0 s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hsol₁ : ∀ q ∈ triangleStrip, stripForm u₀ q = Φ₁ (q, rep (P false).sol q) :=
    hu₀.2
  have hp₀W : (p₀, stripForm D p₀) ∈ W₂ := by
    rw [hsol₂ p₀ hp₀]
    exact (hJ.snd.left_inv (p₀, rep (P true).sol p₀) (hJ.snd.subset_source ⟨hp₀,
      mem_ball_zero_iff.2 ((norm_rep_sol_le hrad true p₀).trans_lt (by linarith))⟩)).1
  obtain ⟨δs, hδs, Ts, hsign⟩ := hsign
  obtain ⟨mN, hmN, hNev⟩ := exists_norm_glued_zero_le hp hp' hrad hPj hreg hcoef hbd hδs
  set m := min mN (r / 4)
  have hm : 0 < m := lt_min hmN (by linarith)
  obtain ⟨εr, hεr, Tr, hread⟩ := exists_reading_of_close hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hm
  obtain ⟨ηs, hηs, Gs, hshift⟩ := GLUB.exists_dist_splice_le (hasLimits_stripPointIn u₀)
    (hnode ▸ hasLimits_stripPointIn D) (u₀.continuous.comp GLUB.continuous_stripPointIn)
    (D.continuous.comp GLUB.continuous_stripPointIn) (half_pos hεr)
  obtain ⟨δ, hδ, hδη, e, he, hwin⟩ := exists_endpoint_window hJ.snd.isOpen_target
    hJ.snd.contMDiffOn_inverse.continuousOn (continuous_stripForm_moved D hp₀)
    (p₀ := p₀) (by rwa [add_zero]) hw₀ hder hηs
  obtain ⟨TN, hTN⟩ := eventually_atTop.1 (hNev.and ((eventually_isLongNeck C).and
    ((eventually_gt_atTop (max (max Ts Tr) (max Gs (R + 1)))).and
      (eventually_gt_atTop (|p₀.2| + δ + 1)))))
  refine ⟨min (εr / 2) e, lt_min (half_pos hεr) he, δ, hδ, 2 * TN, fun L₀ hL₀ => ?_⟩
  obtain ⟨T, rfl⟩ : ∃ T, L₀ = 2 * T := ⟨L₀ / 2, by ring⟩
  obtain ⟨hnear, hN, hTmax, hTp⟩ := hTN T (by linarith)
  obtain ⟨⟨hTs, hTr⟩, hTG, hTR⟩ : (Ts < T ∧ Tr < T) ∧ Gs < T ∧ R + 1 < T := by
    simpa only [max_lt_iff] using hTmax
  have hTpos : 0 < T := hN.pos
  have hC' : gluePunctures C T = {0} := by simp [gluePunctures, hC₁, hC₂]
  have hq₀ : p₀ + (0, 2 * T) ∈ ContactIndependence.triangleStrip :=
    ⟨⟨by simpa using hp₀.1, mem_univ _⟩, fun h => by
      have h2 : p₀.2 + 2 * T = 0 := by simpa using congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith [neg_abs_le p₀.2]⟩
  have hc := hJ.isTriangleChart_glue (T := T) hTR.le
  refine ⟨_, _, _, _, ρ, _, p₀ + (0, 2 * T), ℓ, r, m, rep (gluedSection P hN), hc, hq₀, hr,
    fun a T' hT' hs q hq => ?_, fun a ξ hξ hξm => ?_, fun a b ha hb => ?_⟩
  · obtain ⟨h₁, -, h₃, h₄⟩ := hread T hTr hN (ev a) (fun s t =>
      dist_splice_le_of_isSplicedAt hs (min_le_left _ _) (hshift 0 T' 0 (2 * T)
        (by linarith [hT'.1]) (by simpa using hηs.le)
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hT'.1])]; linarith [hT'.2])) s t) q hq
    exact ⟨h₁, h₃, h₄⟩
  · exact sign_top_member o hC₁ hC₂ hrad hc hA hN (hnear hN) (hsign T hTs hN) (min_le_left _ _)
      (min_le_right _ _) hm.le a ξ hξ hξm
  · exact triangleCoordinate_glueTop_lt hp₀ hδ.le hTp (min_le_right _ _) hwin
      ha hb

end FarFloer.Signs

end
