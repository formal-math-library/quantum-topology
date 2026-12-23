/-
The rectangles of a family near two spliced triangles and the zeros of the glued equation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.FloerAnalysis.TRI.RectangleZero
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking

/-!
# Members near a pair of triangles

For a family over rectangles whose coefficients at large heights in the glued chart tend to those
of two pieces, as for the family plumbed from two families over triangles, the small zeros of the glued equation near the splice of two triangles are rectangles
of the class of the pair, and the rectangles of that class with small reading in the glued chart
family are sections that solve the glued equation (Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.MultiDiagram.exists_joinsCloseMaps_four`: close maps for four families.
* `FloerAnalysis.IsJoinedPair.exists_rectangle_member_of_glued_zero`: zeros give rectangles.
* `FloerAnalysis.IsJoinedPair.exists_section_of_rectangle_member`: rectangles give zeros.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- A neighbourhood of the diagonal joins close maps with boundary in the tori of four
families. -/
theorem MultiDiagram.exists_joinsCloseMaps_four {N : ℕ} (D : MultiDiagram N) (i j l o : Fin N) :
    ∃ Nc : Set (SymmetricProductSpace D.Surface D.d × SymmetricProductSpace D.Surface D.d),
      IsOpen Nc ∧ (∀ p, (p, p) ∈ Nc) ∧ CloseMaps.JoinsCloseMaps
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l),
          torus (range ∘ D.curve o)] Nc := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := CloseMaps.exists_nhds_torus
    (c := ![D.curve i, D.curve j, D.curve l, D.curve o]) SymmetricProductSpace.mk.continuous
    (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1)
    (fun a => by fin_cases a <;> exact D.isCurveFamily_curve _)
  refine ⟨Nc, hNo, hNd, ?_⟩
  convert hNc using 1
  funext a
  fin_cases a <;> rfl

section Vertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q}
  {Ta Tb Tc Td : Set X} {x y z v : X} {k : RectangleClass Ta Tb Tc Td x y z v}

/-- At the origin of the strip a rectangle of a space takes the first middle vertex. -/
theorem apply_stripPointIn_zero_of_mem (a : rectangleModuli J k) (s : Icc (0 : ℝ) 1)
    (hs : (s : ℝ) = 0) : a.1.2 (GLUB.stripPointIn s 0) = y := by
  obtain ⟨hh, hu, -, -⟩ := a.2
  rw [GLUB.apply_stripPointIn, hs]
  simpa [stripForm, rectangleVertex, heightPoint, StripDisc.diskExtension_apply] using
    (StripDisc.diskExtension_apply (rectangleVertex a.1.1 1).2).trans (apply_rectangleVertex hu 1)

/-- At its height on the left edge a rectangle of a space takes the second middle vertex. -/
theorem apply_stripPointIn_height_of_mem (a : rectangleModuli J k) (s : Icc (0 : ℝ) 1)
    (hs : (s : ℝ) = 0) : a.1.2 (GLUB.stripPointIn s a.1.1) = z := by
  obtain ⟨hh, hu, -, -⟩ := a.2
  rw [GLUB.apply_stripPointIn, hs]
  simpa [stripForm, rectangleVertex, heightPoint, StripDisc.diskExtension_apply] using
    (StripDisc.diskExtension_apply (rectangleVertex a.1.1 2).2).trans (apply_rectangleVertex hu 2)

/-- A rectangle of a space is given by its height and its map. -/
theorem rectangleModuli_ext {a a' : rectangleModuli J k} (hL : a.1.1 = a'.1.1)
    (he : a.1.2 = a'.1.2) : a = a' :=
  Subtype.ext (Prod.ext hL he)

/-- A holomorphic rectangle for one family is one for a family that agrees with it inside. -/
theorem IsHolomorphicRectangle.congr_family {h : ℝ}
    {J₀ J₁ : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q} {f : ℂ → X}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J₀ f) (hJ : ∀ w ∈ ball (0 : ℂ) 1, J₁ w = J₀ w) :
    IsHolomorphicRectangle Ta Tb Tc Td h J₁ f where
  height_nonneg := hf.height_nonneg
  sq w hw := by rw [hJ w hw]; exact hf.sq w hw
  smooth := hf.smooth
  holomorphic w hw := by rw [hJ w hw]; exact hf.holomorphic w hw
  edge_right := hf.edge_right
  edge_lower := hf.edge_lower
  edge_middle := hf.edge_middle
  edge_upper := hf.edge_upper

end Vertices

namespace IsJoinedPair

open Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  {TJ : ℝ}
  (hJT : ∀ T > TJ, ∀ z, (2 * T, z) ∈ rectangleDomain → J (2 * T, z) = K T z)

include h hr hJT

/-- **Zeros give rectangles of the class of the pair.**  A small zero of the glued equation at a
long neck that is near the splice of the two triangles is read by a rectangle of the space of the
pair. -/
theorem exists_rectangle_member_of_glued_zero [CompactSpace X] {N : Set (X × X)}
    (hN : CloseMaps.JoinsCloseMaps ![Tα, Tβ, Tγ, Tδ] N) (hopen : IsOpen N)
    (hdiag : ∀ q, (q, q) ∈ N) (hp : 2 < p) (hp' : p ≠ ⊤)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} (h₁ : IsWhitneyTriangle Tα Tβ Tγ x₁ y₁ w u₁)
    (h₂ : IsWhitneyTriangle Tα Tγ Tδ w y₂ v u₂)
    {k : RectangleClass Tα Tβ Tγ Tδ x₁ y₁ y₂ v}
    (hk : k = spliceFirstPair (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩))
    (hsq : ∀ L > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (ζ : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J (L, z) q (J (L, z) q ζ) = -ζ)
    (hreg : ∀ L > (0 : ℝ), ∀ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * L)) Tα Tβ Tγ Tδ x₁ y₁ y₂ v) u →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
          J (L, z) (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) →
      IsHolomorphicRectangle Tα Tβ Tγ Tδ L (fun z => J (L, z)) (diskExtension u))
    {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}
    (hrad : ∀ k, (P k).coeff.radius = r) {R₀ B : ℝ}
    (hK : HasNeckCoefficients P Φ₁ Φ₂ K R₀ B)
    (hsmooth : ∀ᶠ T in atTop, HasSmoothGluedCoefficients T ρ Φ₁ Φ₂ (K T)) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
        (ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p),
      (∀ q, ‖rep ξ q‖ ≤ r) → gluedEquation Φ₁ Φ₂ ((K T)) T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈
          puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T) →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₁ (GLUB.stripPointIn s t))
            (fun s t => u₂ (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a : rectangleModuli J k, a.1.1 = 2 * T ∧
        ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
          stripForm a.1.2 q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
  subst hk
  obtain ⟨e, he, T₀, hclass⟩ := exists_rectangleClass_eq_spliceFirstPair hN hopen hdiag h₁ h₂
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hK 1 one_pos).and hsmooth)
  refine ⟨e, he, max (max T₀ TJ) (max T₁ (R + 1)), fun T hT hN ξ hξ hop hdist => ?_⟩
  obtain ⟨hT', hTb⟩ := max_lt_iff.1 hT
  obtain ⟨hT₀, hTJ⟩ := max_lt_iff.1 hT'
  obtain ⟨hT₁', hTR⟩ := max_lt_iff.1 hTb
  obtain ⟨hKT, hsmT⟩ := hT₁ T hT₁'.le
  obtain ⟨c, hc, hca, hcb⟩ := hKT hN
  have hR := h.fst.time_nonneg
  have hpos : 0 < 2 * T := by linarith
  have hdom : ∀ z ∈ ball (0 : ℂ) 1, ((2 * T, z) : ℝ × ℂ) ∈ rectangleDomain := fun z hz =>
    ⟨hpos, ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners (2 * T)) hz⟩
  obtain ⟨u, hu, hsm, heq, hform⟩ := h.exists_rectangle_of_zero hsmT hp hp' hN hr
    ((hc.radius_eq false).trans (hrad false)) hca hcb hξ hop hTR.le
    (fun z hz => hJT T hTJ z (hdom z hz) ▸ hsq _ hpos z hz)
  have hhol := hreg _ hpos u hu hsm fun z hz => by
    rw [hJT T hTJ z (hdom z hz)]
    exact heq z hz
  have heq' : Real.tanh (π * (2 * T)) = Real.tanh (2 * π * T) := by ring_nf
  have hlm : -1 < (0 : ℝ) ∧ 0 < Real.tanh (2 * π * T) ∧ Real.tanh (2 * π * T) < 1 :=
    heq' ▸ tanh_heights hpos
  refine ⟨⟨(2 * T, u), hpos, hu, hhol, ?_⟩, rfl, hform⟩
  refine (rectangleClassAt_congr _ hlm hu (heq' ▸ hu) rfl heq' rfl).trans
    (hclass T hT₀ hlm u _ fun s t h0 h1 => ?_)
  have hst := mem_puncturedStrip_pair.2 ⟨⟨s.2, mem_univ _⟩, h0, h1⟩
  rw [GLUB.apply_stripPointIn, hform _ hst]
  exact hdist s t hst

/-- **Rectangles of the space give zeros.**  A rectangle of height `2T` whose reading in the glued
chart family is small is a section that solves the glued equation. -/
theorem exists_section_of_rectangle_member {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : X → E} {T₀' T₁' : Set X}
    (he : IsStripTarget (E := Fin d → ℂ) T₀' T₁' e) (hp' : p ≠ ⊤)
    {k : RectangleClass Tα Tβ Tγ Tδ x₁ y₁ y₂ v}
    (hbounds : ∀ a : rectangleModuli J k,
      (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ q ∈ strip, q.2 ≤ -R₀ →
        dist (e (stripForm a.1.2 q)) (e x₁) ≤ C₀ * Real.exp (η * q.2) ∧
        ‖fderivWithin ℝ (e ∘ stripForm a.1.2) strip q‖ ≤ C₀ * Real.exp (η * q.2)) ∧
      (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ q ∈ strip, R₀ ≤ q.2 →
        dist (e (stripForm a.1.2 q)) (e v) ≤ C₀ * Real.exp (-η * q.2) ∧
        ‖fderivWithin ℝ (e ∘ stripForm a.1.2) strip q‖ ≤ C₀ * Real.exp (-η * q.2)) ∧
      (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ q ∈ strip, R₀ ≤ (-1) * q.2 →
        ContinuousWithinAt (fun q => stripForm a.1.2 (holoMap (cornerInv 0) q)) strip q ∧
        DifferentiableWithinAt ℝ (e ∘ fun q => stripForm a.1.2 (holoMap (cornerInv 0) q)) strip q ∧
        dist (e (stripForm a.1.2 (holoMap (cornerInv 0) q))) (e y₁) ≤
          C₀ * Real.exp (-η * ((-1) * q.2)) ∧
        ‖fderivWithin ℝ (e ∘ fun q => stripForm a.1.2 (holoMap (cornerInv 0) q)) strip q‖ ≤
          C₀ * Real.exp (-η * ((-1) * q.2))) ∧
      ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ q ∈ strip, R₀ ≤ (-1) * q.2 →
        ContinuousWithinAt (fun q => stripForm a.1.2 (holoMap (cornerInv a.1.1) q)) strip q ∧
        DifferentiableWithinAt ℝ (e ∘ fun q => stripForm a.1.2 (holoMap (cornerInv a.1.1) q))
          strip q ∧
        dist (e (stripForm a.1.2 (holoMap (cornerInv a.1.1) q))) (e y₂) ≤
          C₀ * Real.exp (-η * ((-1) * q.2)) ∧
        ‖fderivWithin ℝ (e ∘ fun q => stripForm a.1.2 (holoMap (cornerInv a.1.1) q)) strip q‖ ≤
          C₀ * Real.exp (-η * ((-1) * q.2))) :
    ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
      (a : rectangleModuli J k), a.1.1 = 2 * T →
      (∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        (q, stripForm a.1.2 q) ∈ glueTopSet T R W₁ W₂ ∧
          ‖glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q))
          (puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)) ∧
        gluedEquation Φ₁ Φ₂ ((K T)) T ξ = 0 := by
  refine ⟨max TJ (R + 1), fun T hT hN a ha hread => ?_⟩
  obtain ⟨hTJ, hTR⟩ := max_lt_iff.1 hT
  have hR := h.fst.time_nonneg
  have key : ∀ (C' : Finset ℝ) (hC' : IsSpaced C'), C' = {0, 2 * T} →
      (∀ q ∈ puncturedStrip C', (q, stripForm a.1.2 q) ∈ glueTopSet T R W₁ W₂ ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d hC' p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm a.1.2 q)) (puncturedStrip C') ∧
        gluedEquation Φ₁ Φ₂ ((K T)) T ξ = 0 := by
    rintro C' hC' rfl hread
    obtain ⟨hh, hu, hf, -⟩ := a.2
    obtain ⟨hx, hv, hy, hz⟩ := hbounds a
    rw [ha] at hz hf
    have H := h.isRectangleChart_glue hTR.le
    rw [← rectangleStrip_eq] at hread ⊢
    obtain ⟨C₁, c₁, hC₁, hc₁, hdec⟩ := H.exists_decay_of_form he hC' hf.contMDiffOn_stripForm
      (fun t => hf.edge_right _ (norm_stripMap_of_re_eq_one (by simp))
        (re_stripMap_pos_of_re_eq_one (by simp)).le)
      (fun t ht => by simpa [stripForm, Function.comp_def] using hf.edge_lower t ht.le)
      (fun t ht ht' => by simpa [stripForm, Function.comp_def] using hf.edge_middle t ht.le ht'.le)
      (fun t ht => by simpa [stripForm, Function.comp_def] using hf.edge_upper t ht.le)
      hx hv hy hz hr hread
    obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := hC') hp' hC₁ hc₁ hdec
    rw [← rectangleStrip_eq] at hξ
    have hsec : IsRectangleSection (2 * T) (glueTop T Φ₁ Φ₂) ρ (rep ξ) a.1.2 :=
      ⟨⟨r, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩, fun q hq => by
        rw [hξ hq]; exact (H.right_inv _ (hread q hq).1).2.symm⟩
    refine ⟨ξ, hξ, H.puncturedMap_eq_zero
      (P := fun _ : EuclideanSpace ℝ (Fin 0) => (K T))
      (hf.congr_family fun z hz => ?_) hsec⟩
    exact (hJT T hTJ z ⟨by linarith, ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners (2 * T)) hz⟩).symm
  refine key _ _ ?_ hread
  ext c
  simp [gluePunctures]

end IsJoinedPair

end FloerAnalysis
