/-
The triangles of a path of families near a splice.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedZeros
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedMembers

/-!
# Glued triangles along a path

With glued zeros along a path of families, the pairs of a time and a triangle of the spliced
class have, at every late neck length, exactly one member with time near the base time that is
spliced there with centred disc (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.exists_path_spliced_of_centre`: existence.
* `FloerAnalysis.exists_forall_path_eq_of_centre`: uniqueness.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer MeasureTheory

noncomputable section

namespace FloerAnalysis

open Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X} {x y v z : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {τ₀ : ℝ}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {u₀ D : C(closedBall (0 : ℂ) 1, X)} {k : TriangleClass Tα Tβ Tγ x y z}
  (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  (hC₁ : C false = {0}) (hC₂ : C true = ∅)
  (hsq : ∀ τ, ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    H τ w q (H τ w q t) = -t)

include hJ hr hC₁ hC₂ hsq

/-- **Zeros give pairs.**  At every time, a small zero of the glued equation whose triangle is
near the splice is read by a pair of the space of the spliced class. -/
theorem exists_pair_of_glued_zero [CompactSpace X] {N : Set (X × X)}
    (hN : CloseMaps.JoinsCloseMaps ![Tα, Tβ, Tγ] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hz : z ∈ Tα ∩ Tγ)
    (hu₀ : IsWhitneyTriangle Tα Tβ Tγ x y v u₀) (hD : IsWhitneyDisk Tα Tγ v z D)
    (hk : k = spliceThird (Quot.mk _ ⟨u₀, hu₀⟩) (Quot.mk _ ⟨D, hD⟩))
    (hab : ∀ τ T, R + 1 ≤ T → ∃ R', IsPuncturedCoeff {0}
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => H τ)
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => H τ)) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (τ : ℝ)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ r) →
      gluedEquation Φ₁ Φ₂ (H τ) T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a : pathModuli H k, a.1.1 = τ ∧
        ∀ q ∈ triangleStrip, stripForm a.1.2 q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
  subst hk
  obtain ⟨e, he, T₀, hclass⟩ := exists_triangleClass_eq_spliceThird hN hopen hdiag hu₀ hD
  refine ⟨e, he, max T₀ (R + 1), fun T hT hN τ ξ hξ hop hdist => ?_⟩
  obtain ⟨hT₀, hTR⟩ := max_lt_iff.1 hT
  obtain ⟨R', hab⟩ := hab τ T hTR.le
  have key : ∀ (C' : Finset ℝ) (h : IsSpaced C') (ξ : PuncturedSections d h p), C' = {0} →
      (∀ q, ‖rep ξ q‖ ≤ r) → gluedEquation Φ₁ Φ₂ (H τ) T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a : pathModuli H (spliceThird (Quot.mk _ ⟨u₀, hu₀⟩) (Quot.mk _ ⟨D, hD⟩) :
          TriangleClass Tα Tβ Tγ x y z), a.1.1 = τ ∧
        ∀ q ∈ triangleStrip, stripForm a.1.2 q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
    rintro C' h ξ rfl hξ hop hdist
    obtain ⟨u, hu, hsm, heq, hsec⟩ := exists_triangle_of_zero hp hp'
      (hJ.isTriangleChart_glue hTR.le) hab (hsq τ) hx hy hz ⟨r, hr, hξ⟩ hop
    refine ⟨⟨(τ, u), hu, hclass T hT₀ u hu fun s t hst => ?_, hsm, heq⟩, rfl,
      fun q hq => hsec.2 q hq⟩
    rw [GLUB.apply_stripPointIn, hsec.2 _ hst]
    exact hdist s t hst
  exact key _ _ ξ (by simp [gluePunctures, hC₁, hC₂]) hξ hop hdist

/-- **Pairs give zeros.**  A pair whose triangle is of a piece and has small reading in the glued
family is a section that solves the glued equation at its time. -/
theorem exists_section_of_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : X → E} {T₀' T₁' : Set X}
    (he : IsStripTarget (E := Fin d → ℂ) T₀' T₁' e) (hp' : p ≠ ⊤)
    (hA : ∀ a : pathModuli H k,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension a.1.2) puncturedTriangle ∧
        ∃ K > 0, IsPieceTriangle e x y z K a.1.2) :
    ∀ T, R + 1 ≤ T → ∀ (hN : IsLongNeck C T) (a : pathModuli H k),
      (∀ q ∈ triangleStrip, (q, stripForm a.1.2 q) ∈ glueTopSet T R W₁ W₂ ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced hC) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ (H a.1.1) T ξ = 0 := by
  intro T hT hN a hread
  have key : ∀ (C' : Finset ℝ) (h : IsSpaced C'), C' = {0} → ∃ ξ : PuncturedSections d h p,
      EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ (H a.1.1) T ξ = 0 := by
    rintro C' h rfl
    obtain ⟨hsm, K, hK, hu⟩ := hA a
    obtain ⟨hW, -, -, heq⟩ := a.2
    exact (hJ.isTriangleChart_glue hT).exists_section_of_pieceTriangle he hp' hr hK (hsq _) hW
      hsm heq hu hread
  exact key _ _ (by simp [gluePunctures, hC₁, hC₂])

omit hsq

variable {Φc : pathModuli H k → ℝ → ℝ} (hrad : ∀ k, (P k).coeff.radius = r)
  (hsol₁ : ∀ q ∈ triangleStrip, stripForm u₀ q = Φ₁ (q, rep (P false).sol q))
  (hsol₂ : ∀ q ∈ strip, stripForm D q = Φ₂ (q, rep (P true).sol q))

include hrad hsol₁ hsol₂

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Existence.** -/
theorem exists_path_spliced_of_centre (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu₀ : IsWhitneyTriangle Tα Tβ Tγ x y v u₀) (hglue : HasGluedPathZeros P Φ₁ Φ₂ H τ₀)
    (hmem : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (τ : ℝ)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ r) →
      gluedEquation Φ₁ Φ₂ (H τ) T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a : pathModuli H k, a.1.1 = τ ∧
        ∀ q ∈ triangleStrip, stripForm a.1.2 q = glueTop T Φ₁ Φ₂ (q, rep ξ q))
    (hcen : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : pathModuli H k)
      (ζ : PuncturedSections d (hN.isSpaced hC) p),
      EqOn (rep (gluedSection P hN + ζ)) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q))
        triangleStrip →
      (∀ s t, dist (a.1.2 (GLUB.stripPointIn s t))
        (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      (Φc a (2 * T) = 0 ↔ gluedFunctional P hN true ζ = 0)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a : pathModuli H k, |a.1.1 - τ₀| ≤ ε ∧
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) ε 0 T
          (fun s t => a.1.2 (GLUB.stripPointIn s t)) ∧
      Φc a T = 0 := by
  intro ε hε
  obtain ⟨e₁, he₁, T₁, hT₁⟩ := hmem
  obtain ⟨e₂, he₂, T₂, hT₂⟩ := hcen
  set e := min ε (min e₁ e₂)
  have he : 0 < e := lt_min hε (lt_min he₁ he₂)
  obtain ⟨m, hm, T₃, hT₃⟩ :=
    exists_dist_gluedSection_le hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' he
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hKb' : ∀ {C' : Finset ℝ} {h : IsSpaced C'}, C' = {0} →
      ∀ (ξ : PuncturedSections d h p) q, ‖rep ξ q‖ ≤ K * ‖ξ‖ := by
    rintro C' h rfl
    exact hKb
  obtain ⟨mz, -, hz⟩ := hglue
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 ((hz (min ε (m / (K + 1)))
    (lt_min hε (by positivity))).and ((eventually_isLongNeck C).and (eventually_ge_atTop (R + 1))))
  refine ⟨2 * max (max T₁ T₂) (max (max T₃ T₄) ε⁻¹), fun T hT => ?_⟩
  have hinv := inv_pos.2 hε
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hT
  obtain ⟨⟨hT₁', hT₂'⟩, ⟨hT₃', hT₄'⟩, hTε⟩ := hT
  obtain ⟨hex, hN, hTR⟩ := hT₄ (T / 2) (by linarith)
  obtain ⟨τ, η, hτ, hη, hop, hl, -⟩ := hex hN
  have hηm : ∀ q, ‖rep η q‖ ≤ m := fun q => by
    refine (hKb' (by simp [gluePunctures, hC₁, hC₂]) η q).trans
      ((mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hK).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hball, hd⟩ := hT₃ (T / 2) (by linarith) hN η hηm
  obtain ⟨a, haτ, ha⟩ := hT₁ (T / 2) (by linarith) hN τ _ hball hop fun s t hst =>
    (hd s t hst).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hWa : IsWhitneyTriangle Tα Tβ Tγ x y z a.1.2 := a.2.1
  have hclose : ∀ s t, dist (a.1.2 (GLUB.stripPointIn s t))
      (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * (T / 2)) s t) ≤ e := fun s t => by
    by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
    · rw [GLUB.apply_stripPointIn, ha _ hst]
      exact hd s t hst
    · have h0 : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
        by_contra h
        exact hst ⟨⟨s.2, mem_univ _⟩, h⟩
      obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
      have hm1 : (GLUB.stripPointIn s t : ℂ) = -1 := by
        simp [GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair, hs0, ht0,
          stripMap_zero_eq]
      simp only [GLUB.splice, zero_add, sub_zero]
      rw [if_pos (by rw [ht0]; linarith [hN.pos]), hWa.2.1 _ hm1, hu₀.2.1 _ hm1, dist_self]
      exact he.le
  have hrep : EqOn (rep (gluedSection P hN + η))
      (fun q => glueTop (T / 2) Ψ₁ Ψ₂ (q, stripForm a.1.2 q)) triangleStrip := fun q hq => by
    have h := hJ.isTriangleChart_glue hTR
    show _ = glueTop (T / 2) Ψ₁ Ψ₂ (q, stripForm a.1.2 q)
    rw [ha q hq]
    exact (h.left_inv (q, _) (h.subset_source
      ⟨hq, mem_ball_zero_iff.2 ((hball q).trans_lt hr)⟩)).2.symm
  have hΦ := (hT₂ (T / 2) (by linarith) hN a η hrep fun s t => (hclose s t).trans
    ((min_le_right _ _).trans (min_le_right _ _))).2 (hl true)
  rw [show 2 * (T / 2) = T by ring] at hΦ hclose
  exact ⟨a, by rw [haτ]; exact hτ.trans (min_le_left _ _),
    ⟨by linarith, fun s t => (hclose s t).trans (min_le_left _ _)⟩, hΦ⟩

/-- **Uniqueness.** -/
theorem exists_forall_path_eq_of_centre (hp : 2 < p) (hp' : p ≠ ⊤) [Subsingleton (G false)]
    (hglue : HasGluedPathZeros P Φ₁ Φ₂ H τ₀)
    (hsec : ∀ T, R + 1 ≤ T → ∀ (hN : IsLongNeck C T) (a : pathModuli H k),
      (∀ q ∈ triangleStrip, (q, stripForm a.1.2 q) ∈ glueTopSet T R W₁ W₂ ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced hC) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ (H a.1.1) T ξ = 0)
    (hcen : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : pathModuli H k)
      (ζ : PuncturedSections d (hN.isSpaced hC) p),
      EqOn (rep (gluedSection P hN + ζ)) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q))
        triangleStrip →
      (∀ s t, dist (a.1.2 (GLUB.stripPointIn s t))
        (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      (Φc a (2 * T) = 0 ↔ gluedFunctional P hN true ζ = 0)) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a' : pathModuli H k,
      |a.1.1 - τ₀| ≤ ε → |a'.1.1 - τ₀| ≤ ε →
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T
            (fun s t => a.1.2 (GLUB.stripPointIn s t)) →
        Φc a T = 0 →
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T
            (fun s t => a'.1.2 (GLUB.stripPointIn s t)) →
        Φc a' T = 0 → a = a' := by
  obtain ⟨e₂, he₂, T₂, hT₂⟩ := hcen
  obtain ⟨m, hm, hz⟩ := hglue
  obtain ⟨e₃, he₃, T₃, hT₃⟩ :=
    exists_reading_of_close hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hm
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1
    ((hz 1 one_pos).and ((eventually_isLongNeck C).and (eventually_ge_atTop (R + 1))))
  refine ⟨min m (min e₂ e₃), lt_min hm (lt_min he₂ he₃), 2 * max T₂ (max T₃ T₄),
    fun T hT a a' hτa hτa' ha h0 ha' h0' => ?_⟩
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hT
  obtain ⟨hT₂', hT₃', hT₄'⟩ := hT
  obtain ⟨hex, hN, hTR⟩ := hT₄ (T / 2) (by linarith)
  obtain ⟨τ, η, -, -, -, -, huniq⟩ := hex hN
  have hTT : 2 * (T / 2) = T := by ring
  have key : ∀ w : pathModuli H k, |w.1.1 - τ₀| ≤ m →
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) (min m (min e₂ e₃)) 0 T
          (fun s t => w.1.2 (GLUB.stripPointIn s t)) → Φc w T = 0 →
      w.1.1 = τ ∧ ∀ q ∈ triangleStrip,
        glueTop (T / 2) Φ₁ Φ₂ (q, rep (gluedSection P hN + η) q) = stripForm w.1.2 q := by
    intro w hτw hw hw0
    rw [← hTT] at hw hw0
    have hread := hT₃ (T / 2) (by linarith) hN w.1.2 fun s t =>
      (hw.2 s t).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨ξ, hξ, hop⟩ :=
      hsec (T / 2) hTR hN w fun q hq => ⟨(hread q hq).1, (hread q hq).2.2.1⟩
    have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
    have hl : ∀ k, gluedFunctional P hN k (ξ - gluedSection P hN) = 0 := fun k => by
      cases k
      · exact Subsingleton.elim _ _
      · exact (hT₂ (T / 2) (by linarith) hN w _ (hadd.symm ▸ hξ) fun s t =>
          (hw.2 s t).trans ((min_le_right _ _).trans (min_le_left _ _))).1 hw0
    have hsmall : ∀ q, ‖rep (ξ - gluedSection P hN) q‖ ≤ m := fun q => by
      by_cases hq : q ∈ triangleStrip
      · rw [map_sub, Pi.sub_apply, hξ hq]
        exact (hread q hq).2.2.2
      · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue hC₁ hC₂]), norm_zero]
        exact hm.le
    obtain ⟨e₁, e₂'⟩ := huniq w.1.1 _ hτw (hadd.symm ▸ hop) hl hsmall
    refine ⟨e₁, fun q hq => ?_⟩
    rw [← e₂', hadd, hξ hq]
    exact (hread q hq).2.1
  obtain ⟨hτ₁, h₁⟩ := key a (hτa.trans (min_le_left _ _)) ha h0
  obtain ⟨hτ₂, h₂⟩ := key a' (hτa'.trans (min_le_left _ _)) ha' h0'
  refine Subtype.ext (Prod.ext (hτ₁.trans hτ₂.symm) (GLUB.eq_of_forall_stripPointIn fun s t => ?_))
  by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
  · rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, ← h₁ _ hst, ← h₂ _ hst]
  · have h : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
      by_contra h
      exact hst ⟨⟨s.2, mem_univ _⟩, h⟩
    obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h
    simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
    have hm1 : (GLUB.stripPointIn s t : ℂ) = -1 := by
      simp [GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair, hs0, ht0,
        stripMap_zero_eq]
    have hWa : IsWhitneyTriangle Tα Tβ Tγ x y z a.1.2 := a.2.1
    have hWa' : IsWhitneyTriangle Tα Tβ Tγ x y z a'.1.2 := a'.2.1
    rw [hWa.2.1 _ hm1, hWa'.2.1 _ hm1]

end FloerAnalysis
