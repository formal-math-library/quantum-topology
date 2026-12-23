/-
The gluing of a regular rectangle and a regular disc at an infinite end of its strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckMembers
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexExists
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVertexPieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros
import Canon.Lemmas.FloerAnalysis.TRI.VertexDisjoint

/-!
# Gluing at an infinite end of a rectangle

A regular rectangle of index `-1` of a family with moved coordinates and a regular disc of index
one at one of the two infinite ends of its strip are glued: near the configuration the rectangles
of the spliced class have exactly one member at every late length of the neck (Ozsváth and Szabó,
proof of Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.isGluedEnd_frameEndSet_of_class`: the end for a class that the
  rectangles near the splice have.
* `FloerAnalysis.MultiAnalyticData.isGluedEnd_frameEndSet_last`,
  `FloerAnalysis.MultiAnalyticData.isGluedEnd_frameEndSet_first`: the ends at `i` and at `-i`.
-/

open Set Metric Filter MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Type*} [MetricSpace W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : Topology.IsEmbedding e)
  {a b c g : Fin N} {P : Fin 4 → D.PathOn} {σ : Fin 4 → ℝ → ℝ}
  {J : RectangleFields D.Surface D.d} {x y z v w : SymmetricProductSpace D.Surface D.d}
  {R : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **The end at an infinite end.**  A regular rectangle of index `-1` and a regular disc of
index one at the vertex `v` (`k = false`) or `x` (`k = true`) give an end of the space of
rectangles of the class that those near the splice have. -/
theorem isGluedEnd_frameEndSet_of_class (hp : 2 < p) (hp' : p ≠ ⊤) (hab : a ≠ b) (hbc : b ≠ c)
    (hcg : c ≠ g) (hga : g ≠ a) (hac : a ≠ c)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (hq : q ∈ rectangleModuli J R)
    (hqreg : IsRegularRectangle (D.curve a) (D.curve b) (D.curve c) (D.curve g) p J q)
    (hR : Polygon.IsRectangleClassIndex (D.curve a) (D.curve b) (D.curve c) (D.curve g) R (-1))
    (k : Bool)
    {φ : WhitneyClass (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v) (bif k then x else w)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P (bif k then 0 else 3))
      (torus (range ∘ D.curve a)) (torus (range ∘ D.curve (bif k then b else g)))
      (bif k then w else v) (bif k then x else w) φ)
    (hureg : TR.IsRegularDisc p (P (bif k then 0 else 3)) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v)
      (bif k then x else w) u)
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve (bif k then b else g)) φ 1)
    {κ : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) (bif k then w else x) y z
      (bif k then v else w)}
    (hclass : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ)
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hu' : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) (torus (range ∘ D.curve a))
          (torus (range ∘ D.curve b)) (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g))
          (bif k then w else x) y z (bif k then v else w)) u'), |ℓ - q.1| ≤ ε →
        (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn k u' (stripPointIn s t))
          (GLUB.splice (fun s t => frameTurn k q.2 (stripPointIn s t))
            (fun s t => frameTurn k u (stripPointIn s t)) 0 (2 * T) s t) ≤ ε) →
        rectangleClassAt (tanh_heights hℓ) u' hu' = κ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (frameEndSet (fun m : ↥(rectangleModuli J κ) => m.1.2) (fun m => m.1.1) k
      q.1 q.2 u) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have hag : a ≠ g := hga.symm
  have his : a ≠ bif k then b else g := by cases k <;> assumption
  obtain ⟨hh₀, hW, -, -⟩ := id hq
  obtain ⟨-, hWw, huq, hhol⟩ := id hu
  have hend : ∀ z' : closedBall (0 : ℂ) 1, ‖(z' : ℂ)‖ = 1 → (z' : ℂ).re = 0 → u z' ∈
      torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve (bif k then b else g)) :=
    fun z' hn hre => ⟨hWw.2.2.1 z' hn hre.ge, hWw.2.2.2 z' hn hre.le⟩
  have hd₀ := hWw.1 StripPath.bottomPoint rfl ▸
    hend StripPath.bottomPoint (by simp [StripPath.bottomPoint]) (by simp [StripPath.bottomPoint])
  have hd₁ := hWw.2.1 StripPath.topPoint rfl ▸
    hend StripPath.topPoint (by simp [StripPath.topPoint]) (by simp [StripPath.topPoint])
  have hw : w ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve (bif k then b else g)) := by
    cases k
    exacts [hd₁, hd₀]
  -- the chart families and the coefficients in them
  have hcoef := Δ.hasRectangleCoefficients hab hbc hcg P σ
  obtain ⟨h, c₀, Φ, Ψ, V, W', ρ, R₀, hq0, hh, hc₀, H, hnear, hsec⟩ :=
    Δ.exists_rectangleVertexCharts hab hbc hcg hag hp hp' hP hcoef hJ k hR hq hqreg hw hu
  have hρ := H.rectangle.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  obtain ⟨C, hCk, hC₀⟩ : ∃ C : Bool → Finset ℝ, C k = {0, h} ∧ C (!k) = ∅ :=
    ⟨fun m => if m = k then {0, h} else ∅, if_pos rfl, if_neg (Bool.not_ne_self k)⟩
  have hC : ∀ m, IsSpaced (C m) := fun m => by
    rcases Bool.eq_or_eq_not m k with rfl | rfl
    · exact hCk ▸ isSpaced_pair hh
    · exact hC₀ ▸ Punctured.isSpaced_empty
  obtain ⟨ξ, hξ, hξle, ⟨R₁, hab₁⟩, hzero, hbij⟩ := hsec (C k) (hC k) hCk
  have habT : ∀ᶠ T in atTop, ∃ R', Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (rectangleLead h (glueVertex k T Φ) fun _ => J)
      (rectangleZero h (glueVertex k T Φ) fun _ => J) := by
    filter_upwards [eventually_ge_atTop (|h| + R₀ + 1)] with T hT
    exact hcoef _ _ _ _ h hh _ _ _ _ _ _ (H.isRectangleChart_glue hT) univ _ isOpen_univ
      (hJ.isSmoothRectangleFamilies 0)
  have hdisc : TR.IsDiscChart (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v)
      (bif k then x else w) (Φ !k) (Ψ !k) (V !k) (W' !k) ρ R₀ := by
    cases k <;> exact H.disc
  have hWD : IsWhitneyDisk (torus (range ∘ D.curve a))
      (bif k then torus (range ∘ D.curve b) else torus (range ∘ D.curve g))
      (bif k then w else v) (bif k then x else w) u := by
    cases k <;> exact hWw
  -- the centre of the disc and the pieces
  obtain ⟨z₁, z₂, hne⟩ := GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve _) (D.pair a _ his).crosses hd₀ hφ one_ne_zero hWw huq
  have hne' : ∀ c', ∃ q', u q' ≠ c' := fun c' => by
    by_contra! hc'
    exact hne ((hc' z₁).trans (hc' z₂).symm)
  obtain ⟨ψ, Rc, εc, Φc, hεc, hsupp, hψ, hpair, hcen, hid⟩ := H.exists_frameCentre
    (S := rectangleModuli J κ) (ev := fun m : rectangleModuli J κ => m.1.2)
    (continuous_snd.comp continuous_subtype_val) hWD (hne' _)
    (StripDisc.contMDiffOn_stripForm hhol.1)
    fun q' hq' => (hnear q' ⟨Ioo_subset_Icc_self hq', mem_univ _⟩).1
  obtain ⟨m, Q, hm, hrad, hU, hD, ha₁, hb₁, ⟨hreg₂, ha₂, hb₂, hfun⟩, col, hreg₁, B, hB, δ, hδ,
      hδr, hδU, F, -, hF, hFv⟩ :=
    Δ.exists_rectangleVertexPieces hab hag hp hp' (hP (bif k then 0 else 3)) hφ hd₀ hd₁ hu hureg
      hc₀ H hnear hC₀ hξ hξle hab₁ hzero hbij hψ hsupp hpair
  -- glued zeros
  have hpos : 0 < h + c₀ := hq0 ▸ hh₀
  obtain ⟨η₁, M₁, L₁, σ₁, -, hend₁⟩ := hJ.exists_hasEndPath hpos k
  obtain ⟨η₂, M₂, L₂, σ₂, -, hend₂⟩ := hJ.exists_hasEndPath hpos (!k)
  have hI : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hglue : Punctured.HasGluedBandZeros Q hC₀ h Φ J c₀ :=
    H.hasGluedBandZeros hp hp' hC₀ hCk hr hrad hc₀ hab₁
      (habT.mono fun T => fun ⟨R', hR'⟩ => ⟨R', hCk.symm ▸ isPuncturedCoeff_height hR'⟩)
      hend₁ hend₂ (Δ.isStripCoeff_movedPath his k (hP _) hdisc) hI isOpen_Ioo hI
      (fun x₀ => contDiffOn_coefficients_movedPath (!k) (hP _).1 x₀)
      (fun s hs => movedPath_zero k _ hs) ha₁ hb₁ ha₂ hb₂ hreg₁ hreg₂ hB hδ hδr hδU hF hFv
  -- members and readings
  obtain ⟨n, e', he⟩ := Δ.exists_isStripTarget
  have hmem := H.exists_member_of_frame_zero (hC := hC) (p := p) (U := q.2) (D := u) (k := κ)
    (J := J) (c₀ := c₀) hr hCk hp hp' hc₀ habT
    (fun L hL ζ hζ q' t => (hJ.nearlySymmetric (L, ζ) ⟨hL, ball_subset_closedBall hζ,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hζ⟩).1.1 0
      (left_mem_Icc.2 zero_le_one) q' t)
    (fun L hL u' hu' hsm heq =>
      Δ.isHolomorphicRectangle_of_moved hab hcg hag hJ hL hu' hsm heq)
    (hq0 ▸ hclass)
  have hsec' : ∀ T, |h| + R₀ + 1 ≤ T → ∀ m : rectangleModuli J κ, |m.1.1 - h| < bandRadius h →
      (∀ q' ∈ rectangleStrip h,
        (q', stripForm m.1.2 (bandPoint h (m.1.1 - h) q')) ∈ glueVertexSet k T R₀ W' ∧
        ‖glueVertex k T Ψ (q', stripForm m.1.2 (bandPoint h (m.1.1 - h) q'))‖ ≤ ρ / 2) →
      ∃ ξ : Punctured.PuncturedSections D.d (hC k) p,
        EqOn (Punctured.rep ξ)
          (fun q' => glueVertex k T Ψ (q', stripForm m.1.2 (bandPoint h (m.1.1 - h) q')))
          (rectangleStrip h) ∧
        rectangleEquation h (glueVertex k T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, m.1.1 - h), ξ) = 0 := by
    intro T hT m hm hread
    obtain ⟨hℓ, hWm, hhm, -⟩ := m.2
    obtain ⟨bx, bv, by', bz⟩ := Δ.rectangle_moved_bounds hab hbc hcg hag hJ hℓ hWm hP hhm
      (he a b hab).contMDiff
    exact H.exists_frameSection_of_reading (hC := hC) hCk (he a b hab) hp' hr hT hm hhm
      bx bv by' bz hread
  -- the rectangle is not constant
  obtain ⟨⟨⟨hxa, hxb⟩, -, hyc⟩, -⟩ := rectangle_vertices_mem hh₀ hW
  have hneU : ∃ q', q.2 q' ≠ bif k then v else x := by
    by_contra! hc'
    have e₀ := (apply_rectangleVertex hW 0).symm.trans (hc' _)
    have e₁ := (apply_rectangleVertex hW 1).symm.trans (hc' _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e₀ e₁
    exact D.notMem_torus_of_mem hab hbc hac hxa hxb (e₀.trans e₁.symm ▸ hyc)
  have : Subsingleton (Fin (m k) → ℝ) := by rw [hm]; infer_instance
  rw [hq0] at hW ⊢
  exact H.isGluedEnd_frameEndSet hr hCk hC₀ hrad hU hD hp hp' hc₀ hglue
    (H.exists_frameCentre_iff hr hCk hC₀ hrad hD (ℓ := fun m : rectangleModuli J κ => m.1.1) hεc
      hsupp hid hfun)
    hmem hsec' hW hWD hneU (hne' w) (hcen q.2)

/-- **The end at `i`.**  A regular rectangle of index `-1` and a regular disc of index one that
follows it at the last vertex are glued. -/
theorem isGluedEnd_frameEndSet_last (hp : 2 < p) (hp' : p ≠ ⊤) (hab : a ≠ b) (hbc : b ≠ c)
    (hcg : c ≠ g) (hga : g ≠ a) (hac : a ≠ c)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (hq : q ∈ rectangleModuli J R)
    (hqreg : IsRegularRectangle (D.curve a) (D.curve b) (D.curve c) (D.curve g) p J q)
    (hR : Polygon.IsRectangleClassIndex (D.curve a) (D.curve b) (D.curve c) (D.curve g) R (-1))
    {φ : WhitneyClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve g)) v w}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve g)) v w φ)
    (hureg : TR.IsRegularDisc p (P 3) (torus (range ∘ D.curve a)) (torus (range ∘ D.curve g))
      v w u)
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve g) φ 1) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (frameEndSet (fun m : ↥(rectangleModuli J (spliceRectangleLast R φ)) => m.1.2)
      (fun m => m.1.1) false q.1 q.2 u) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four a b c g
  obtain ⟨hh, hW, -, hWq⟩ := id hq
  obtain ⟨-, hWw, huq, -⟩ := id hu
  refine isGluedEnd_frameEndSet_of_class Δ hemb hp hp' hab hbc hcg hga hac hP hJ hq hqreg hR
    false hu hureg hφ ?_
  rw [← hWq, ← huq]
  exact exists_rectangleClass_eq_spliceRectangleLast hNc hNo hNd hh hW hWw

/-- **The end at `-i`.**  A regular rectangle of index `-1` and a regular disc of index one that
precedes it at the first vertex are glued. -/
theorem isGluedEnd_frameEndSet_first (hp : 2 < p) (hp' : p ≠ ⊤) (hab : a ≠ b) (hbc : b ≠ c)
    (hcg : c ≠ g) (hga : g ≠ a) (hac : a ≠ c)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (hq : q ∈ rectangleModuli J R)
    (hqreg : IsRegularRectangle (D.curve a) (D.curve b) (D.curve c) (D.curve g) p J q)
    (hR : Polygon.IsRectangleClassIndex (D.curve a) (D.curve b) (D.curve c) (D.curve g) R (-1))
    {φ : WhitneyClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) w x}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) w x φ)
    (hureg : TR.IsRegularDisc p (P 0) (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      w x u)
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (frameEndSet (fun m : ↥(rectangleModuli J (spliceRectangleFirst φ R)) => m.1.2)
      (fun m => m.1.1) true q.1 q.2 u) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four a b c g
  obtain ⟨hh, hW, -, hWq⟩ := id hq
  obtain ⟨-, hWw, huq, -⟩ := id hu
  refine isGluedEnd_frameEndSet_of_class Δ hemb hp hp' hab hbc hcg hga hac hP hJ hq hqreg hR
    true hu hureg hφ ?_
  rw [← hWq, ← huq]
  exact exists_rectangleClass_eq_spliceRectangleFirst hNc hNo hNd hh hW hWw

end MultiAnalyticData

end FloerAnalysis
