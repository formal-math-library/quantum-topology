/-
The end of rectangles at one configuration with a disc at an infinite end.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEndSet
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexMembers
import Canon.Lemmas.FloerAnalysis.TRI.VertexEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEnds.Basic

/-!
# The end at a rectangle with a disc at an infinite end

With glued zeros of the band equation, the space of rectangles of the spliced class has, at every
late length of the neck, exactly one member of nearby height that is spliced there with centred
disc.  So the neighbourhoods of the configuration in the frame of the rectangle form an end
(Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerAnalysis.IsJoinedRectangleVertex.exists_frame_spliced_of_centre`: existence.
* `FloerAnalysis.IsJoinedRectangleVertex.exists_forall_frame_eq_of_centre`: uniqueness.
* `FloerAnalysis.IsJoinedRectangleVertex.isGluedEnd_frameEndSet`: the end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter
open HeegaardFloer (strip diskExtension IsWhitneyDisk)

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (stripPointIn)

namespace IsJoinedRectangleVertex

variable {j : Bool} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X} {h ρ R r c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {U D : C(closedBall (0 : ℂ) 1, X)}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {k : RectangleClass Ta Tb Tc Td (bif j then w else x) y z (bif j then v else w)}
  {Φc : rectangleModuli J k → ℝ → ℝ}
  (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (hr : r < ρ)
  (hCj : C j = {0, h}) (hC₀ : C (!j) = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
  (hU : ∀ q ∈ rectangleStrip h, stripForm U (bandPoint h c₀ q) = Φ j (q, rep (P j).sol q))
  (hD : ∀ q ∈ strip, stripForm D q = Φ (!j) (q, rep (P !j).sol q))
  (hp : 2 < p) (hp' : p ≠ ⊤) (hc : |c₀| < bandRadius h)
  (hglue : HasGluedBandZeros P hC₀ h Φ J c₀)
  (hcen : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : rectangleModuli J k)
    (ζ : PuncturedSections d (hN.isSpaced hC) p),
    (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j a.1.2 (stripPointIn s t))
      (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
        (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
    EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)))
      (fun q => glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
      (rectangleStrip h) →
    (Φc a (2 * T) = 0 ↔ gluedFunctional P hN (!j) ζ = 0))
  (hmem : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (δ : ℝ) (ξ : PuncturedSections d (hC j) p),
    |δ - c₀| ≤ e → (∀ q, ‖rep ξ q‖ ≤ r) →
    rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0, δ), ξ) = 0 →
    (∀ u' : C(closedBall (0 : ℂ) 1, X),
      (∀ q ∈ rectangleStrip h,
        stripForm u' (bandPoint h δ q) = glueVertex j T Φ (q, rep ξ q)) →
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u' (stripPointIn s t))
        (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
    ∃ a : rectangleModuli J k, a.1.1 = h + δ ∧ ∀ q ∈ rectangleStrip h,
      stripForm a.1.2 (bandPoint h δ q) = glueVertex j T Φ (q, rep ξ q))
  (hsec : ∀ T, |h| + R + 1 ≤ T → ∀ a : rectangleModuli J k, |a.1.1 - h| < bandRadius h →
    (∀ q ∈ rectangleStrip h,
      (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)) ∈ glueVertexSet j T R W ∧
      ‖glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q))‖ ≤ r) →
    ∃ ξ : PuncturedSections d (hC j) p,
      EqOn (rep ξ) (fun q => glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
        (rectangleStrip h) ∧
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, a.1.1 - h), ξ) = 0)

include H hr hCj hrad hU hD hp hp' hc hglue hcen

include hmem in
/-- **Existence:** at every late length of the neck some rectangle of the class of nearby height
is spliced there with centred disc. -/
theorem exists_frame_spliced_of_centre :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a : rectangleModuli J k, |a.1.1 - (h + c₀)| ≤ ε ∧
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
        (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
          (fun s t => frameTurn j a.1.2 (stripPointIn s t)) ∧
      Φc a T = 0 := by
  intro ε hε
  obtain ⟨e₁, he₁, T₁, hT₁⟩ := hmem
  obtain ⟨e₂, he₂, T₂, hT₂⟩ := hcen
  set e := min ε (min e₁ e₂)
  have he : 0 < e := lt_min hε (lt_min he₁ he₂)
  obtain ⟨m, hm, hev⟩ := exists_dist_frameSections_le H hr hCj hC₀ hrad hU hD hp hp' hc he
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le_frame (d := d) (hC := hC) hC₀ hp hp'
  obtain ⟨m₀, -, hz⟩ := hglue
  set ε' := min (min ε e₁) (min m (m / (K + 1)))
  have hε' : 0 < ε' := lt_min (lt_min hε he₁) (lt_min hm (by positivity))
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 ((hev.and (hz ε' hε')).and
    ((eventually_isLongNeck C).and (eventually_ge_atTop (|h| + R + 1))))
  refine ⟨2 * max (max T₁ T₂) (max T₃ ε⁻¹), fun T hT => ?_⟩
  have hinv := inv_pos.2 hε
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hT
  obtain ⟨⟨hT₁', hT₂'⟩, hT₃', hTε⟩ := hT
  obtain ⟨⟨hd, hex⟩, hN, hTR⟩ := hT₃ (T / 2) (by linarith)
  obtain ⟨t, η, ht, hη, hop, hl, -⟩ := hex hN
  have htm : |t - c₀| ≤ m := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηm : ∀ q, ‖rep η q‖ ≤ m := fun q => by
    refine (hKb _ hN η q).trans ((mul_le_mul_of_nonneg_left
      (hη.trans ((min_le_right _ _).trans (min_le_right _ _))) hK).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hball, hclose⟩ := hd hN t η htm hηm
  obtain ⟨a, hat, ha⟩ := hT₁ (T / 2) (by linarith) t _
    (ht.trans ((min_le_left _ _).trans (min_le_right _ _))) hball hop fun u' hu' s τ =>
      (hclose u' hu' s τ).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hat' : a.1.1 - h = t := by rw [hat]; ring
  have hrep : EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN + η)))
      (fun q => glueVertex j (T / 2) Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
      (rectangleStrip h) := fun q hq => by
    have hG := H.isRectangleChart_glue hTR
    show _ = glueVertex j (T / 2) Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q))
    rw [hat', ha q hq]
    exact (hG.left_inv (q, _)
      (hG.subset_source ⟨hq, mem_ball_zero_iff.2 ((hball q).trans_lt hr)⟩)).2.symm
  have hΦ := (hT₂ (T / 2) (by linarith) hN a η (fun s τ => (hclose a.1.2 ha s τ).trans
    ((min_le_right _ _).trans (min_le_right _ _))) hrep).2 (hl _)
  have hTT : 2 * (T / 2) = T := by ring
  rw [hTT] at hΦ hclose
  refine ⟨a, ?_, ⟨by linarith, fun s τ => (hclose a.1.2 ha s τ).trans (min_le_left _ _)⟩, hΦ⟩
  rw [hat, add_sub_add_left_eq_sub]
  exact ht.trans ((min_le_left _ _).trans (min_le_left _ _))

include hsec in
/-- **Uniqueness:** at a late length of the neck only one rectangle of nearby height is spliced
there with centred disc. -/
theorem exists_forall_frame_eq_of_centre [Subsingleton (G j)] :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a' : rectangleModuli J k,
      |a.1.1 - (h + c₀)| ≤ ε → |a'.1.1 - (h + c₀)| ≤ ε →
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
            (fun s t => frameTurn j a.1.2 (stripPointIn s t)) →
        Φc a T = 0 →
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
            (fun s t => frameTurn j a'.1.2 (stripPointIn s t)) →
        Φc a' T = 0 → a = a' := by
  obtain ⟨e₂, he₂, T₂, hT₂⟩ := hcen
  obtain ⟨m, hm, hz⟩ := hglue
  obtain ⟨e₃, he₃, T₃, hT₃⟩ := exists_reading_of_near H hr hCj hC₀ hrad hU hD hp hp' hc hm
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 ((hz 1 one_pos).and
    ((eventually_isLongNeck C).and (eventually_ge_atTop (|h| + R + 1))))
  refine ⟨min m (min e₂ e₃), lt_min hm (lt_min he₂ he₃), 2 * max T₂ (max T₃ T₄),
    fun T hT a a' ha ha' hs h0 hs' h0' => ?_⟩
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hT
  obtain ⟨hT₂', hT₃', hT₄'⟩ := hT
  obtain ⟨hex, hN, hTR⟩ := hT₄ (T / 2) (by linarith)
  obtain ⟨t, η, -, -, -, -, huniq⟩ := hex hN
  have hTT : 2 * (T / 2) = T := by ring
  have key : ∀ b : rectangleModuli J k, |b.1.1 - (h + c₀)| ≤ min m (min e₂ e₃) →
      GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
        (fun s t => frameTurn j D (stripPointIn s t)) (min m (min e₂ e₃)) 0 T
          (fun s t => frameTurn j b.1.2 (stripPointIn s t)) → Φc b T = 0 →
      b.1.1 - h = t ∧ ∀ q ∈ rectangleStrip h, stripForm b.1.2 (bandPoint h t q) =
        glueVertex j (T / 2) Φ (q, rep (frameSections hC hC₀ hN (gluedSection P hN + η)) q) := by
    intro b hb hbs hb0
    rw [← hTT] at hbs hb0
    obtain ⟨hℓ, hread⟩ := hT₃ (T / 2) (by linarith) hN b.1.1 b.1.2
      (hb.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (fun s τ => (hbs.2 s τ).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨ξ, hξ, hop⟩ := hsec (T / 2) hTR b hℓ fun q hq => ⟨(hread q hq).1, (hread q hq).2.1⟩
    obtain ⟨ξ', rfl⟩ := (bijective_frameSections hC₀ hN).2 ξ
    obtain ⟨ζ, rfl⟩ : ∃ ζ, ξ' = gluedSection P hN + ζ :=
      ⟨ξ' - gluedSection P hN, (add_sub_cancel _ _).symm⟩
    have hl : ∀ i, gluedFunctional P hN i ζ = 0 := fun i => by
      rcases Bool.eq_or_eq_not i j with rfl | rfl
      · exact Subsingleton.elim _ _
      · exact (hT₂ (T / 2) (by linarith) hN b ζ (fun s τ => (hbs.2 s τ).trans
          ((min_le_right _ _).trans (min_le_left _ _))) hξ).1 hb0
    have hsmall : ∀ q, ‖rep ζ q‖ ≤ m := fun q => by
      rw [← sub_add_cancel q ((0, glueShift (T / 2) j) : ℝ × ℝ),
        ← rep_frameSections (hC := hC) hC₀ hN ζ]
      set q' := q - ((0, glueShift (T / 2) j) : ℝ × ℝ)
      by_cases hq : q' ∈ rectangleStrip h
      · have e : rep (frameSections hC hC₀ hN ζ) q' =
            rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)) q' -
              rep (frameSections hC hC₀ hN (gluedSection P hN)) q' := by
          simp [map_add]
        rw [e, hξ hq]
        exact (hread q' hq).2.2
      · rw [rep_of_notMem _ (by rwa [hCj, ← rectangleStrip_eq]), norm_zero]
        exact hm.le
    obtain ⟨e, e'⟩ := huniq (b.1.1 - h) ζ (by
      rw [sub_sub]; exact hb.trans (min_le_left _ _)) hop hl hsmall
    refine ⟨e, fun q hq => ?_⟩
    rw [← e', hξ hq, ← e]
    exact (((H.isRectangleChart_glue hTR).right_inv _ (hread q hq).1).2).symm
  obtain ⟨e₁, h₁⟩ := key a ha hs h0
  obtain ⟨e₁', h₁'⟩ := key a' ha' hs' h0'
  refine Subtype.ext (Prod.ext (by linarith) (dist_le_zero.1
    (dist_le_of_forall_bandPoint (δ := t) H.rectangle.height_pos le_rfl fun q hq => ?_)))
  have hq' := openStrip_subset_rectangleStrip h hq
  rw [h₁ q hq', h₁' q hq', dist_self]

include hmem hsec in
/-- **The end at one configuration in the frame of the rectangle.**  With glued zeros, members
from small zeros, readings of near members and a centre of the disc, the neighbourhoods of the
configuration form an end of the space of rectangles of the spliced class. -/
theorem isGluedEnd_frameEndSet [Subsingleton (G j)]
    (hWU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + c₀))) Ta Tb Tc Td x y z v) U)
    (hWD : IsWhitneyDisk Ta (bif j then Tb else Td) (bif j then w else v) (bif j then x else w) D)
    (hneU : ∃ a, U a ≠ bif j then v else x) (hneD : ∃ a, D a ≠ w)
    (hΦc : GLUB.IsCentre (fun (a : rectangleModuli J k) s t => frameTurn j a.1.2 (stripPointIn s t))
      (fun s t => frameTurn j U (stripPointIn s t))
      (fun s t => frameTurn j D (stripPointIn s t)) (fun _ b => b) Φc) :
    IsGluedEnd (frameEndSet (fun a : rectangleModuli J k => a.1.2) (fun a => a.1.1) j (h + c₀)
      U D) := by
  have hI : ∀ {u : C(closedBall (0 : ℂ) 1, X)} {ℓ : ℝ} {x y z v : X},
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u →
      frameTurn j u (vertexPoint 2) = (bif j then v else x) ∧
        frameTurn j u (vertexPoint 0) = (bif j then x else v) := by
    intro u ℓ x y z v hu
    have h₀ := apply_rectangleVertex hu 0
    have h₃ := apply_rectangleVertex hu 3
    cases j
    · exact ⟨(congrArg u
          (Subtype.ext (by simp [vertexPoint, rectangleVertex, endVertex]))).trans h₀,
        (congrArg u (Subtype.ext (by simp [vertexPoint, rectangleVertex, endVertex]))).trans h₃⟩
    · exact ⟨(congrArg u (Subtype.ext
          (by simp [Duality.negDisk, vertexPoint, rectangleVertex, endVertex]))).trans h₃,
        (congrArg u (Subtype.ext
          (by simp [Duality.negDisk, vertexPoint, rectangleVertex, endVertex]))).trans h₀⟩
  obtain ⟨hU₂, hU₀⟩ := hI hWU
  have hD₂ : frameTurn j D (vertexPoint 2) = (bif j then x else v) := by
    cases j
    · exact hWD.1 _ (by simp [vertexPoint])
    · exact hWD.2.1 _ (by simp [Duality.negDisk, vertexPoint])
  have hD₀ : frameTurn j D (vertexPoint 0) = w := by
    cases j
    · exact hWD.2.1 _ (by simp [vertexPoint])
    · exact hWD.1 _ (by simp [Duality.negDisk, vertexPoint])
  have hne : ∀ {u : C(closedBall (0 : ℂ) 1, X)} {c : X}, (∃ a, u a ≠ c) →
      ∃ s t, frameTurn j u (stripPointIn s t) ≠ c := by
    intro u c ⟨a, ha⟩
    by_contra hall
    push Not at hall
    have e : frameTurn j u = ContinuousMap.const _ c := GLUB.eq_of_forall_stripPointIn hall
    refine ha ?_
    rw [← frameTurn_frameTurn j u, e]
    cases j <;> rfl
  have hcont : ∀ u : C(closedBall (0 : ℂ) 1, X),
      Continuous fun q : Icc (0 : ℝ) 1 × ℝ => frameTurn j u (stripPointIn q.1 q.2) := fun u =>
    (frameTurn j u).continuous.comp GLUB.continuous_stripPointIn
  have hlim := fun u : C(closedBall (0 : ℂ) 1, X) => hasLimits_stripPointIn (frameTurn j u)
  refine isGluedEnd_of_vertex_gluing
    (ev := fun a : rectangleModuli J k => frameTurn j a.1.2)
    ((continuous_frameTurn j).comp (continuous_snd.comp continuous_subtype_val))
    continuous_height (x := bif j then v else x) (y := bif j then x else v) (z := w)
    (hU₀ ▸ hU₂ ▸ hlim U) (hD₀ ▸ hD₂ ▸ hlim D) (fun a => ?_) (hne hneU) (hne hneD) (hcont U)
    (hcont D) hΦc (exists_frame_spliced_of_centre H hr hCj hC₀ hrad hU hD hp hp' hc hglue hcen
      hmem)
    (exists_forall_frame_eq_of_centre H hr hCj hC₀ hrad hU hD hp hp' hc hglue hcen hsec)
  obtain ⟨⟨ℓ, u⟩, -, hu, -⟩ := a
  obtain ⟨e₂, e₀⟩ := hI hu
  have h' := hlim u
  rw [e₂, e₀] at h'
  show GLUB.HasLimits (fun s t => frameTurn j u (stripPointIn s t)) _ _
  cases j <;> exact h'

end IsJoinedRectangleVertex

end FloerAnalysis
