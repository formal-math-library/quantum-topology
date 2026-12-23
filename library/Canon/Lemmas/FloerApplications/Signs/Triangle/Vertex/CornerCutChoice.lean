/-
Approximate sections at late necks at the middle vertex from cut pieces and a uniform inverse.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerClose
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerEquationBound

/-!
# Approximate sections at late necks at the middle vertex

Where near the turned spliced section the completed linearisations have one bound of the inverse,
cut sections of a triangle and of a disc close to the two zeros, moved apart and added, are, for
high levels and late necks, bounded approximate sections in the glued chart family with that bound,
near the triangle above the level `-T` and the disc moved down by `2 T` below it, with any sign
that all such sums have.

## Main results

* `FarFloer.Signs.exists_corner_sums`: sums of cuts at late necks.
* `FarFloer.Signs.exists_corner_approximations`: the approximate sections.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleDeterminantOrientation triangleSections cornerPoint
  cornerCoordinate)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {Jab Jbc Jac Jab' Jac' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {χ : TriangleClass Tα Tβ Tγ (x : X) y' v}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p (G k))

/-- A size that is within several bounds. -/
theorem exists_cut_size {A U D δ₀ m : ℝ} (hA : 0 ≤ A) (hU : 0 < U) (hD : 0 ≤ D) (hδ₀ : 0 < δ₀)
    (hm : 0 < m) : ∃ δ > 0, δ ≤ 1 ∧ A * (2 + U) * δ ≤ δ₀ ∧ (1 + D) * δ ≤ m := by
  refine ⟨min 1 (min (δ₀ / (A * (2 + U) + 1)) (m / (1 + D))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm δ₀]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀.le
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq ?_
    field_simp

/-- **The two zones of a sum at the middle vertex.**  A sum of a first function vanishing below the
level `-L` and a moved second one is the moved one there; it is bounded by their bound, and as near
any two in their zones as they are. -/
theorem corner_sum_zones {g₀ f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {L T b : ℝ} (hT : L < T) (hT1 : 1 ≤ T)
    (hdeep : ∀ q ∈ FloerAnalysis.triangleStrip,
      (cornerCoord q).2 < -1 → g₀ q = f₁ q + f₂ (stripPointAtCorner T q))
    (hhigh : ∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → g₀ q = f₁ q)
    (hv₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 ≤ -L → f₁ q = 0)
    (hb₁ : ∀ q, ‖f₁ q‖ ≤ b) (hb₂ : ∀ q ∈ strip, ‖f₂ q‖ ≤ b) :
    ∀ q ∈ FloerAnalysis.triangleStrip, ‖g₀ q‖ ≤ b ∧
      ((cornerCoord q).2 ≤ -L → (cornerCoord q).2 < -1 → g₀ q = f₂ (stripPointAtCorner T q)) ∧
      ∀ (ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ) (m : ℝ), (∀ q, ‖f₁ q - ξ₁ q‖ ≤ m) →
        (∀ q ∈ strip, ‖f₂ q - ξ₂ q‖ ≤ m) →
        ‖g₀ q - if -T ≤ (cornerCoord q).2 then ξ₁ q
          else ξ₂ (cornerCoordinate q + (0, 2 * T))‖ ≤ m := by
  intro q hq
  have hstr : (cornerCoord q).2 < -1 → stripPointAtCorner T q ∈ strip := fun hl =>
    ⟨(deep_facts hq (.inl hl)).2.1.1, mem_univ _⟩
  have hlow : (cornerCoord q).2 ≤ -L → (cornerCoord q).2 < -1 →
      g₀ q = f₂ (stripPointAtCorner T q) := fun hl hl1 => by
    rw [hdeep q hq hl1, hv₁ q hq hl, zero_add]
  refine ⟨?_, hlow, fun ξ₁ ξ₂ m h₁ h₂ => ?_⟩
  · rcases le_or_gt (-T) (cornerCoord q).2 with hl | hl
    · exact (hhigh q hq hl).symm ▸ hb₁ q
    · exact (hlow (by linarith) (by linarith)).symm ▸ hb₂ _ (hstr (by linarith))
  · split_ifs with hl
    · exact (hhigh q hq hl).symm ▸ h₁ q
    · rw [not_le] at hl
      rw [hlow (by linarith) (by linarith),
        show cornerCoordinate q + (0, 2 * T) = stripPointAtCorner T q from
          Prod.ext (by simp [stripPointAtCorner]) (by simp [stripPointAtCorner])]
      exact h₂ _ (hstr (by linarith))

/-- **Sums of cuts as approximate sections.**  For high levels and late necks two cuts close to the
pieces add up to a good section within half the radius, bounded, near the turned spliced section,
with small equation, near the two pieces in their zones. -/
theorem exists_corner_sums (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab' Jbc Jac' K)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    (h : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hr : r < ρ)
    (hrad : (P false).coeff.radius = r)
    (ha : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hb : ∀ q w, (P false).coeff.b q w =
      scaledZero ∅ (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    {ξ₁ : PuncturedSections d isSpaced_zero p} (hξ₁ : turnedBack ξ₁ = (P true).sol) :
    ∃ A U D B : ℝ, 0 ≤ A ∧ 0 < U ∧ 0 ≤ D ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {L : ℝ}, 1 ≤ L →
      ∀ {η₁ : PuncturedSections d isSpaced_zero p}
        {η₂ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p}
        {f₂ : ℝ × ℝ → Fin d → ℂ},
      EqOn (rep η₂) f₂ strip → ContDiffOn ℝ ∞ f₂ strip →
      (∀ q ∈ strip, L ≤ |q.2| → f₂ q = 0) → (∀ q, ‖rep η₂ q‖ ≤ r / 2) →
      rep η₁ ∈ triangleSections d →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (L ≤ |q.2| ∨ (cornerCoord q).2 ≤ -L) → rep η₁ q = 0) →
      (∀ q, ‖rep η₁ q‖ ≤ r / 2) → ‖η₁ - ξ₁‖ ≤ δ → ‖η₂ - (P false).sol‖ ≤ δ →
      ‖triangleEquation (p := p) Φ₁ K η₁‖ ≤ δ → ‖(P false).coeff.op (P false).jets η₂‖ ≤ δ →
      ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁, ∃ g₀ : PuncturedSections d isSpaced_zero p,
        (rep g₀ ∈ triangleSections d ∧ (∀ q, ‖rep g₀ q‖ ≤ r / 2) ∧
          (∀ q ∈ FloerAnalysis.triangleStrip,
            (cornerCoord q).2 < -1 → rep g₀ q = rep η₁ q + f₂ (stripPointAtCorner T q)) ∧
          ∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → rep g₀ q = rep η₁ q) ∧
        ‖g₀‖ ≤ B ∧
        (∀ hL : IsLongNeck (fun k => vertexPunctures (!k)) (T - Real.log 2 / (2 * π)),
          ‖g₀ - turnedFrame hL (gluedSection P hL)‖ ≤ A * (2 + U) * δ) ∧
        ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀‖ ≤ (1 + D) * δ ∧
        ∀ q ∈ FloerAnalysis.triangleStrip, ‖rep g₀ q -
          (if -T ≤ (cornerCoord q).2 then rep ξ₁ q
            else rep (P false).sol (cornerCoordinate q + (0, 2 * T)))‖ ≤ (1 + D) * δ := by
  obtain ⟨A, hA, hsec⟩ := exists_corner_cut_sections P hp'
  obtain ⟨U, hU, hUle⟩ := (turnedBack (d := d) (p := p)).bound
  obtain ⟨K₁, hK₁, hsup₁⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨K₂, hK₂, hsup₂⟩ :=
    exists_norm_rep_le (d := d) (hC := isSpaced_vertexPunctures (!false)) hp hp'
  obtain ⟨D, hD, heq⟩ := exists_norm_corner_equation_le hp hp' hS₁ hS h (P false).coeff
    (hrad ▸ hr) ha hb (P false).isStoredJets
  refine ⟨A, U, D + K₁ + K₂, A * (‖(P false).sol‖ + 1 + U * (‖ξ₁‖ + 1) + 1), hA, hU,
    add_nonneg (add_nonneg hD hK₁) hK₂, ?_⟩
  intro δ hδ hδ1 L hL1 η₁ η₂ f₂ hη₂ hfs hf0 hη₂r hg₁ hv₁ hη₁r hd₁ hd₂ he₁ he₂
  have hr2 : r / 2 ≤ r := half_le_self (hrad ▸ (P false).coeff.radius_pos.le)
  obtain ⟨N₂, hN₂⟩ := heq (max L 2) (le_max_right _ _)
  refine ⟨N₂, fun N hN2 => ?_⟩
  obtain ⟨T₂, hT₂⟩ := hN₂ N hN2
  obtain ⟨T₄, hT₄⟩ := hsec hL1 η₂ η₁ hη₂ hfs hf0 hg₁ hv₁ δ hδ
  refine ⟨max (max T₂ T₄) (max L 2), fun T hT => ?_⟩
  simp only [max_lt_iff] at hT
  obtain ⟨⟨hT2, hT4⟩, hTL, hTtwo⟩ := hT
  obtain ⟨g₀, hg₀, hdeep, hhigh, hgn, hgd⟩ := hT₄ T hT4
  -- the sum in the two zones
  have hzones := corner_sum_zones hTL (one_le_two.trans hTtwo.le) hdeep hhigh
    (fun q hq hl => hv₁ q hq (.inr hl)) hη₁r (fun q hq => (hη₂ hq) ▸ hη₂r q)
  have hgr : ∀ q, ‖rep g₀ q‖ ≤ r / 2 := fun q => by
    by_cases hq : q ∈ FloerAnalysis.triangleStrip
    · exact (hzones q hq).1
    · rw [rep_of_notMem _ (by rwa [puncturedStrip_zero]), norm_zero]
      exact (norm_nonneg _).trans (hη₁r q)
  have hback : ‖turnedBack η₁ - (P true).sol‖ ≤ U * δ := by
    rw [← hξ₁, ← map_sub]
    exact (hUle _).trans (mul_le_mul_of_nonneg_left hd₁ hU.le)
  refine ⟨g₀, ⟨hg₀, hgr, hdeep, hhigh⟩, hgn.trans (mul_le_mul_of_nonneg_left ?_ hA),
    fun hL => ?_, ?_, fun q hq => ?_⟩
  · have h₁ := (hUle η₁).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_add_norm_sub' η₁ ξ₁).trans (add_le_add le_rfl (hd₁.trans hδ1))) hU.le)
    linarith [norm_le_norm_add_norm_sub' η₂ (P false).sol]
  · rw [mul_assoc]
    exact (hgd hL).trans (mul_le_mul_of_nonneg_left (by linarith) hA)
  · refine ((hT₂ T hT2 η₁ g₀ η₂ hg₁ (hfs.congr hη₂) hg₀ (fun q hq hl => hv₁ q hq (.inr ?_))
      (fun q hq hl => (hη₂ hq).trans (hf0 q hq ((le_max_left L 2).trans hl))) (fun q hq => ?_)
      (fun q => ?_) (fun q => ?_) fun q => ?_).trans (add_le_add he₁
        (mul_le_mul_of_nonneg_left he₂ hD))).trans ?_
    · linarith [le_max_left L 2]
    · refine ⟨fun hl => ?_, fun hl => ((hzones q hq).2.1 (by linarith [le_max_left L 2])
        (by linarith [le_max_right L 2])).trans (hη₂ (show stripPointAtCorner T q ∈ strip from
          ⟨(deep_facts hq (.inl (by linarith [le_max_right L 2]))).2.1.1, mem_univ _⟩)).symm⟩
      exact hhigh q hq (by linarith [max_lt hTL hTtwo])
    · exact ((hη₁r q).trans hr2).trans hrad.ge
    · exact ((hη₂r q).trans hr2).trans hrad.ge
    · exact ((hgr q).trans hr2).trans hrad.ge
    · rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  · refine (hzones q hq).2.2 _ _ _ (fun q => ?_) (fun q hq => ?_)
    · rw [← Pi.sub_apply, ← map_sub]
      exact ((hsup₁ _ q).trans (mul_le_mul_of_nonneg_left hd₁ hK₁)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
    · rw [← hη₂ hq, ← Pi.sub_apply, ← map_sub]
      exact ((hsup₂ _ q).trans (mul_le_mul_of_nonneg_left hd₂ hK₂)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hδ.le)

/-- **Approximate sections at the middle vertex.**  With the uniform inverse near the turned
spliced section and cut pieces as close as wished, of one sign at their sums, there are bounds so
that for every size, high levels and late necks there is an approximate section within them, of
that sign, that is that close to the two pieces. -/
theorem exists_corner_approximations (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab' Jbc Jac' K)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    (h : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hr : r < ρ)
    (hrad : (P false).coeff.radius = r)
    (ha : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hb : ∀ q w, (P false).coeff.b q w =
      scaledZero ∅ (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    {ξ₁ : PuncturedSections d isSpaced_zero p} (hξ₁ : turnedBack ξ₁ = (P true).sol)
    {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {s : ℤ} {M C δ₀ : ℝ} (hδ₀ : 0 < δ₀) {N₀ : ℝ}
    (hinv : ∀ N ≥ N₀, ∀ᶠ T : ℝ in atTop,
      ∀ hL : IsLongNeck (fun k => vertexPunctures (!k)) (T - Real.log 2 / (2 * π)),
      ∃ c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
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
              PuncturedSections d isSpaced_zero p)‖ ≤ M)
    (hpieces : ∀ δ > 0, ∃ (L : ℝ) (η₁ : PuncturedSections d isSpaced_zero p)
        (η₂ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p)
        (f₂ : ℝ × ℝ → Fin d → ℂ),
      1 ≤ L ∧ (EqOn (rep η₂) f₂ strip ∧ ContDiffOn ℝ ∞ f₂ strip ∧
        (∀ q ∈ strip, L ≤ |q.2| → f₂ q = 0) ∧ ∀ q, ‖rep η₂ q‖ ≤ r / 2) ∧
      (rep η₁ ∈ triangleSections d ∧
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (L ≤ |q.2| ∨ (cornerCoord q).2 ≤ -L) → rep η₁ q = 0) ∧
        ∀ q, ‖rep η₁ q‖ ≤ r / 2) ∧
      (‖η₁ - ξ₁‖ ≤ δ ∧ ‖η₂ - (P false).sol‖ ≤ δ ∧
        ‖triangleEquation (p := p) Φ₁ K η₁‖ ≤ δ ∧
        ‖(P false).coeff.op (P false).jets η₂‖ ≤ δ) ∧
      ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁, ∀ g₀ : PuncturedSections d isSpaced_zero p,
        rep g₀ ∈ triangleSections d → (∀ q, ‖rep g₀ q‖ ≤ r / 2) →
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (cornerCoord q).2 < -1 → rep g₀ q = rep η₁ q + f₂ (stripPointAtCorner T q)) →
        (∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → rep g₀ q = rep η₁ q) →
        ∀ E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
            Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ,
          (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
            ℓ (rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) →
          ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
            PuncturedSections d isSpaced_zero p)‖ ≤ M →
          o.sign χ K (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (rep g₀))
            (Continuation.evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ) = s) :
    ∃ B : ℝ, ∀ m > 0, ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁,
      ∃ (g₀ : PuncturedSections d isSpaced_zero p)
        (cf : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ))
        (E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ),
        rep g₀ ∈ triangleSections d ∧
        o.sign χ K (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (rep g₀))
          (Continuation.evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ) = s ∧
        (cf.bound ≤ C ∧ cf.radius < ρ ∧
          (∀ q w, cf.a q w = triangleLead (glueCornerChart N T g Φ₁ Φ₂)
            (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
          ∀ q w, cf.b q w = scaledZero {(0 : ℝ)}
            (triangleZero (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              q (0, w)) ∧
        (‖g₀‖ ≤ B ∧ ∀ q, ‖rep g₀ q‖ + r / 2 ≤ cf.radius) ∧
        (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
          ℓ (rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          PuncturedSections d isSpaced_zero p)‖ ≤ M ∧
        ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀‖ ≤ m ∧
        ∀ q ∈ FloerAnalysis.triangleStrip, ‖rep g₀ q -
          (if -T ≤ (cornerCoord q).2 then rep ξ₁ q
            else rep (P false).sol (cornerCoordinate q + (0, 2 * T)))‖ ≤ m := by
  obtain ⟨A, U, D, B, hA, hU, hD, hsum⟩ :=
    exists_corner_sums P hp hp' hS₁ hS h hr hrad ha hb hξ₁
  refine ⟨B, fun m hm => ?_⟩
  obtain ⟨δ, hδ, hδ1, hδA, hδm⟩ := exists_cut_size hA hU hD hδ₀ hm
  obtain ⟨L, η₁, η₂, f₂, hL1, ⟨hη₂, hfs, hf0, hη₂r⟩, ⟨hg₁, hv₁, hη₁r⟩,
    ⟨hd₁, hd₂, he₁, he₂⟩, N₁, hsign⟩ := hpieces δ hδ
  obtain ⟨N₂, hN₂⟩ := hsum hδ hδ1 hL1 hη₂ hfs hf0 hη₂r hg₁ hv₁ hη₁r hd₁ hd₂ he₁ he₂
  refine ⟨max (max N₀ N₁) N₂, fun N hN => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨T₂, hT₂⟩ := hN₂ N hN.2
  obtain ⟨T₃, hT₃⟩ := hsign N hN.1.2
  obtain ⟨T₅, hT₅⟩ := eventually_atTop.1 (hinv N hN.1.1)
  obtain ⟨T₆, hT₆⟩ := eventually_atTop.1 (eventually_isLongNeck (fun k => vertexPunctures (!k)))
  refine ⟨max (max T₂ T₃) (max T₅ (T₆ + Real.log 2 / (2 * π))), fun T hT => ?_⟩
  simp only [max_lt_iff] at hT
  obtain ⟨⟨hT2, hT3⟩, hT5, hT6⟩ := hT
  have hneck := hT₆ (T - Real.log 2 / (2 * π)) (by linarith)
  obtain ⟨g₀, ⟨hg₀, hgr, hdeep, hhigh⟩, hgn, hgd, hdef, hclose⟩ := hT₂ T hT2
  obtain ⟨c, ⟨hcC, hcr, hca, hcb⟩, hc⟩ := hT₅ T hT5.le hneck
  obtain ⟨E, hE, hEn⟩ := hc g₀ hgr ((hgd hneck).trans hδA)
  exact ⟨g₀, c, E, hg₀, hT₃ T hT3 g₀ hg₀ hgr hdeep hhigh E hE hEn, ⟨hcC, hcr ▸ hr, hca, hcb⟩,
    ⟨hgn, fun q => by rw [hcr]; linarith [hgr q]⟩, hE, hEn, hdef.trans hδm,
    fun q hq => (hclose q hq).trans hδm⟩

end FarFloer.Signs

end
