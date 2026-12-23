/-
Lemmas only: evaluations at maps spliced at the middle vertex from approximate sections there.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerClose
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerReading
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerReadings
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.InverseEvaluations

/-!
# Evaluations at the middle vertex

In chart families joined at the middle vertex the glued family reads a map spliced at the length
`2 T - log 2 / π` near the triangle above the level `-T` and near the disc moved down by `2 T`
below it.  Where a form falls along the disc at a point, its value at that point moved down is
lower at the greater length.  With approximate sections of one sign near those two, with bounded
inverses and small defects, the form completes the linearisation at the spliced maps with that
sign.

## Main results

* `FarFloer.Signs.exists_dist_cornerSplice_of_isSplicedAt`: spliced maps near the two zones.
* `FarFloer.Signs.IsJoinedCorner.glue_cornerPoint`: the glued family at a moved point of the disc.
* `FarFloer.Signs.exists_corner_evaluations`: the evaluations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections cornerPoint
  cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

section Readings

variable {X : Type*} [MetricSpace X] {U w : C(closedBall (0 : ℂ) 1, X)}

/-- **Spliced maps near the two zones.**  A map spliced at the middle vertex with the half turn of
`w` at a length a little above `2 T - log 2 / π` is near the triangle above the level `-T` and near
`w` in the turned coordinates moved by `2 T` below it. -/
theorem exists_dist_cornerSplice_of_isSplicedAt
    (hnode : Duality.halfTurn w (vertexPoint 2) = U (vertexPoint 1)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ L ∈ Icc (2 * T - Real.log 2 / Real.pi) (2 * T - Real.log 2 / Real.pi + δ),
        ∀ u : C(closedBall (0 : ℂ) 1, X),
          GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
            (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 L
            (fun s t => u (vertexReading 1 s t)) →
          ∀ q ∈ FloerAnalysis.triangleStrip, dist (stripForm u q)
            (if -T ≤ (cornerCoord q).2 then stripForm U q
              else stripForm w (cornerCoordinate q + (0, 2 * T))) ≤ η := by
  obtain ⟨ε, hε, T₁, hzones⟩ :=
    exists_dist_le_of_isSplicedAt_middle hnode 1 (half_pos hη)
  obtain ⟨δ, hδ, N₁, hturn⟩ := exists_dist_halfTurn_le (Duality.halfTurn w) (half_pos hη)
  obtain ⟨N₂, hcoord⟩ := exists_norm_cornerCoord_sub_cornerCoordinate_le (half_pos hδ)
  refine ⟨ε, hε, min (δ / 2) 1, lt_min (half_pos hδ) one_pos,
    max (T₁ / 2 + 1) (max N₁ N₂), fun T hT L hL u hu q hq => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_lt_iff.1 hT
  obtain ⟨hTN₁, hTN₂⟩ := max_lt_iff.1 hT₂
  have hlog : Real.log 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hlog0 : 0 ≤ Real.log 2 / Real.pi :=
    div_nonneg (Real.log_nonneg one_le_two) Real.pi_pos.le
  obtain ⟨hL₁, hL₂⟩ := hL
  have hδ1 := min_le_right (δ / 2) 1
  obtain ⟨hup, hdown⟩ := hzones L (by linarith) u hu q hq
  split_ifs with hlev
  · exact (hup (by linarith)).trans (half_le_self hη.le)
  · rw [not_le] at hlev
    obtain ⟨hcs, hcd⟩ := hcoord q hq (by linarith)
    have hp : cornerCoordinate q + (0, 2 * T) ∈ strip :=
      ⟨by simpa using hcs.1, mem_univ _⟩
    have h := hturn L q hq (by linarith) _ hp ?_
    · rw [Duality.halfTurn_halfTurn] at h
      exact (dist_triangle _ _ _).trans ((add_le_add (hdown (by linarith)) h).trans (by linarith))
    · have e : cornerCoordinate q + (0, 2 * T) - (cornerCoord q + (0, L)) =
          -(cornerCoord q - (cornerCoordinate q + (0, Real.log 2 / Real.pi))) +
            ((0 : ℝ), 2 * T - Real.log 2 / Real.pi - L) := by
        ext <;> simp; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have h2 : ‖((0 : ℝ), 2 * T - Real.log 2 / Real.pi - L)‖ ≤ δ / 2 := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_le]
        constructor <;> linarith [min_le_left (δ / 2) 1]
      linarith

end Readings

/-- Two vectors within half of `m` of a third are within `m`. -/
theorem norm_sub_le_of_halves {E : Type*} [SeminormedAddCommGroup E] {a b c : E} {m : ℝ}
    (h : ‖a - b‖ ≤ m / 2) (h' : ‖c - b‖ ≤ m / 2) : ‖a - c‖ ≤ m :=
  (norm_sub_le_norm_sub_add_norm_sub a b c).trans
    ((add_le_add h ((norm_sub_rev b c).le.trans h')).trans (add_halves m).le)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R : ℝ}

/-- **The glued family at a moved point of the disc.**  Late in the neck the inverse of the glued
family at a point of the disc moved down by `2 T` is that of the family along the disc. -/
theorem IsJoinedCorner.glue_cornerPoint {x y' y v : X}
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) {p : ℝ × ℝ}
    (hp : p ∈ strip) {N T : ℝ} (hN : R < N) (hpN : |p.2| ≤ N) (hT : 2 * N + R + 4 ≤ T) (z : X)
    (hz : (p, z) ∈ W₂) :
    glueCornerChart N T g Ψ₁ Ψ₂ (cornerPoint (p.1, p.2 - 2 * T), z) = Ψ₂ (p, z) := by
  have hR := h.fst.time_nonneg
  have hp₂ := abs_le.1 hpN
  have hq : ((p.1, p.2 - 2 * T) : ℝ × ℝ) ∈ strip := ⟨hp.1, mem_univ _⟩
  have hq0 : ((p.1, p.2 - 2 * T) : ℝ × ℝ).2 < 0 := show p.2 - 2 * T < 0 by linarith
  obtain ⟨hmem, hle⟩ := cornerCoord_cornerPoint_le hq
    (show p.2 - 2 * T ≤ -1 by linarith)
  set q₀ := cornerPoint ((p.1, p.2 - 2 * T) : ℝ × ℝ)
  have hlev : (cornerCoord q₀).2 ≤ p.2 - 2 * T + 1 := hle
  have hO := h.subset_extension hmem
  have hg : g q₀ = cornerCoord q₀ := h.eq_coordinate hmem
  have hgR : (g q₀).2 < -R := by rw [hg]; linarith
  obtain ⟨-, hs0, -, -⟩ := cornerShift_small (h.near _ hO hgR)
  have e := cornerCoordinate_eq_add_cornerShift hmem (by linarith)
  rw [ContactIndependence.cornerCoordinate_cornerPoint hq0 hp.1] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  have hdeep : deepPoint N T g q₀ = p := by
    rw [deepPoint, hg, deepWeight_eq_one (by linarith) (by linarith), one_mul, ← e1]
    exact Prod.ext rfl (show (cornerCoord q₀).2 + (cornerShift q₀).2 + 2 * T = p.2 by linarith)
  obtain ⟨wd, -⟩ := h.glue_spec (N := N) (T := T) hN (by linarith)
    fun a ha hga t ht z => h.agree_inverse ha hga ht z
  rw [wd (q₀, z) hO hgR (by rw [hdeep]; exact hz), hdeep]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {A : Type*} [TopologicalSpace A] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {χ : TriangleClass Tα Tβ Tγ (x : X) y' v}
  {ev : A → C(closedBall (0 : ℂ) 1, X)}

/-- **Evaluations at the middle vertex.**  Let a triangle and a disc be sections in chart families
joined at the middle vertex, and let a form fall along the disc at a point.  If for every size,
high levels and late necks the glued family has an approximate section near the two, with the
sign `s`, small defect and an inverse of the completed linearisation within fixed bounds, then at
the maps spliced at late lengths the form completes the linearisation with the sign `s` and is
lower at the greater length. -/
theorem exists_corner_evaluations
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K) (hA : IsTriangleSpace p K χ ev)
    (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsec : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ (x : X) y' v Φ Ψ V W ρ R → ∀ (a : A) (r : ℝ), r < ρ →
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (q, stripForm (ev a) q) ∈ W ∧ ‖Ψ (q, stripForm (ev a) q)‖ ≤ r) →
        ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
          IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a))
    (hJ : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) {r : ℝ}
    (hr : r < ρ) {U w : C(closedBall (0 : ℂ) 1, X)} {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ}
    (hb₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ strip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ FloerAnalysis.triangleStrip,
      (cornerCoord q).2 ≤ -R' → ‖ξ₁ q‖ ≤ δ)
    (hU : ∀ q ∈ FloerAnalysis.triangleStrip, stripForm U q = Φ₁ (q, ξ₁ q))
    (hw : ∀ q ∈ strip, stripForm w q = Φ₂ (q, ξ₂ q))
    (hnode : Duality.halfTurn w (vertexPoint 2) = U (vertexPoint 1))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : c₀ < 0)
    (hder : HasDerivAt (fun h => ℓ (Ψ₂ (p₀, stripForm w (p₀.1, p₀.2 + h)))) c₀ 0)
    {s : ℤ} {M C B r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcut : ∀ m > 0, ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁,
      ∃ (g₀ : Punctured.PuncturedSections d isSpaced_zero p)
        (c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ))
        (E : Punctured.PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ),
        Punctured.rep g₀ ∈ triangleSections d ∧
        o.sign χ K (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (Punctured.rep g₀))
          (Continuation.evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ) = s ∧
        (c.bound ≤ C ∧ c.radius < ρ ∧
          (∀ q w, c.a q w = triangleLead (glueCornerChart N T g Φ₁ Φ₂)
            (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
          ∀ q w, c.b q w = Punctured.scaledZero {(0 : ℝ)}
            (triangleZero (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              q (0, w)) ∧
        (‖g₀‖ ≤ B ∧ ∀ q, ‖Punctured.rep g₀ q‖ + r₀ ≤ c.radius) ∧
        (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
          ℓ (Punctured.rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          Punctured.PuncturedSections d isSpaced_zero p)‖ ≤ M ∧
        ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀‖ ≤ m ∧
        ∀ q ∈ FloerAnalysis.triangleStrip, ‖Punctured.rep g₀ q -
          (if -T ≤ (cornerCoord q).2 then ξ₁ q
            else ξ₂ (cornerCoordinate q + (0, 2 * T)))‖ ≤ m) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
        IsTriangleChart Tα Tβ Tγ (x : X) y' v Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
            (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 T
            (fun s t => ev a (vertexReading 1 s t)) →
          ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
            IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) ∧
            (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
              (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀))) ∧
            o.sign χ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) = s) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
            (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 L₀
            (fun s t => ev a (vertexReading 1 s t)) →
          GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
            (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading 1 s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a) := by
  have hp₀W : (p₀, stripForm w p₀) ∈ W₂ := by
    rw [hw p₀ hp₀]
    exact (hJ.snd.left_inv (p₀, ξ₂ p₀) (hJ.snd.subset_source
      ⟨hp₀, mem_ball_zero_iff.2 ((hb₂ p₀ hp₀).trans_lt hr)⟩)).1
  obtain ⟨δ₀, hδ₀, hfall⟩ := exists_triangleCoordinate_lt_of_falls U hJ.snd.isOpen_target
    hJ.snd.contMDiffOn_inverse.continuousOn hp₀ hp₀W hder hc₀
  refine exists_evaluations_of_inverse o hS hA hK hp hp' hsec (M := M) (C := C)
    (B := max B ‖ℓ‖) hr₀ (U := U) (D := Duality.halfTurn w) (k := 1) (s := s) fun m hm => ?_
  obtain ⟨η, hη, N₀, hclose⟩ :=
    hJ.exists_dist_cornerSplice_le (f := stripForm U) (w := stripForm w) hr hb₁ hb₂ hs₁ hU hw
      (half_pos hm)
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, T₁, hsplice⟩ := exists_dist_cornerSplice_of_isSplicedAt hnode hη
  obtain ⟨ε₂, hε₂, T₂, hends⟩ := hfall (min δ₀ δ₁) ⟨lt_min hδ₀ hδ₁, min_le_left _ _⟩
  obtain ⟨N₁, hN₁⟩ := hcut (m / 2) (half_pos hm)
  set N := max (max N₀ N₁) (max (R + 1) |p₀.2|) with hN
  have hNR : R < N := by
    linarith [(le_max_left (R + 1) |p₀.2|).trans (le_max_right (max N₀ N₁) _)]
  obtain ⟨T₃, hT₃⟩ := hclose N ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨T₄, hT₄⟩ := hN₁ N ((le_max_right _ _).trans (le_max_left _ _))
  set c := Real.log 2 / Real.pi with hc
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min δ₀ δ₁, lt_min hδ₀ hδ₁,
    max (max (2 * max T₃ T₄ - c) T₂) (max (2 * T₁ - c) (2 * (2 * N + R + 4) - c)),
    fun L₀ hL => ?_⟩
  simp only [max_lt_iff] at hL
  obtain ⟨⟨hL₃, hL₂⟩, hL₁, hLN⟩ := hL
  obtain ⟨T, hT⟩ : ∃ T, L₀ = 2 * T - c := ⟨(L₀ + c) / 2, by ring⟩
  have h3 := le_max_left T₃ T₄
  have h4 := le_max_right T₃ T₄
  obtain ⟨g₀, cf, E, hg₀, hsign, hcoef, ⟨hgB, hgr⟩, hE, hEn, hdef, hnear⟩ :=
    hT₄ T (by linarith)
  have hchart := hJ.isTriangleChart_glue hNR (T := T) (by linarith [hJ.fst.time_nonneg])
  obtain ⟨hq₀, hends⟩ := hends L₀ hL₂
  rw [show p₀.2 - (L₀ + Real.log 2 / Real.pi) = p₀.2 - 2 * T by rw [hT, hc]; ring] at hq₀ hends
  refine ⟨_, _, _, _, ρ, _, cornerPoint (p₀.1, p₀.2 - 2 * T), ℓ, g₀, cf, E, hchart, hq₀, hg₀,
    hsign, hcoef, ⟨hgB.trans (le_max_left _ _), le_max_right _ _, hgr⟩, hE, hEn,
    hdef.trans (half_le_self hm.le), fun a L hLI hs q hq => ?_, fun a b ha hb => ?_⟩
  · have h := hsplice T (by linarith) L ⟨by linarith [hLI.1],
      by linarith [hLI.2, min_le_right δ₀ δ₁]⟩ (ev a) (hs.mono (lt_min hε₁ hε₂) (min_le_left _ _))
    obtain ⟨hW, -, hd⟩ := hT₃ T (by linarith) (stripForm (ev a)) h q hq
    refine ⟨hW, ?_⟩
    exact norm_sub_le_of_halves hd (hnear q hq)
  · exact hends _ (fun z hz => hJ.glue_cornerPoint hp₀ hNR
      ((le_max_right _ _).trans (le_max_right _ _)) (by linarith) z hz) (ev a) (ev b)
      (ha.mono (lt_min hε₁ hε₂) (min_le_right _ _)) (hb.mono (lt_min hε₁ hε₂) (min_le_right _ _))

end FarFloer.Signs

end
