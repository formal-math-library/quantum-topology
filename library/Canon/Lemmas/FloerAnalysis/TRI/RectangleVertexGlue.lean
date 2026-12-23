/-
The chart family of a rectangle glued with a disc at a vertex, and its coefficients.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandEquation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexJoined
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A rectangle chart glued with a disc chart

In the frame of the rectangle the disc is moved to the far side of the neck, out by twice the
gluing time.  Glued joined chart families are a chart family along a rectangle with the same two
punctures and the outer vertex of the disc, and the coefficients of the equation of rectangles in
it are those of the two families: beyond the band the translation term is zero.

## Main definitions

* `FloerAnalysis.IsRectangleSide`, `FloerAnalysis.IsDiscSide`: the two overlapping sides of the
  neck.

## Main results

* `FloerAnalysis.IsJoinedRectangleVertex.isRectangleChart_glue`: the glued family is a chart
  family.
* `FloerAnalysis.IsJoinedRectangleVertex.rectangle_coefficients`,
  `FloerAnalysis.IsJoinedRectangleVertex.disc_coefficients`: its coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

open GLUB (AgreeBeyond glueTime glueSet)

/-- The times of the frame of the rectangle before the far end of the neck. -/
def IsRectangleSide (j : Bool) (T R t : ℝ) : Prop :=
  bif j then R - 2 * T < t else t < 2 * T - R

/-- The times of the frame of the rectangle beyond the near end of the neck. -/
def IsDiscSide (j : Bool) (R t : ℝ) : Prop :=
  bif j then t < -R else R < t

/-- The move to the frame of the disc. -/
def discMove (j : Bool) (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + (0, -(2 * GLUA.pieceShift T j))

variable {Z Y : Type*} {j : Bool} {T R : ℝ}

/-- The sides cover all times. -/
theorem isRectangleSide_or_isDiscSide (hT : R < T) (t : ℝ) :
    IsRectangleSide j T R t ∨ IsDiscSide j R t := by
  cases j <;> simp only [IsRectangleSide, IsDiscSide, cond_false, cond_true]
  · rcases lt_or_ge t (2 * T - R) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rcases lt_or_ge (R - 2 * T) t with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- The move to the frame of the disc keeps the abscissa. -/
theorem discMove_mem_strip {p : ℝ × ℝ} (hp : p ∈ strip) : discMove j T p ∈ strip :=
  ⟨by simpa [discMove] using hp.1, mem_univ _⟩

/-- The set of the glued points. -/
theorem mem_glueVertexSet_iff {S : Bool → Set ((ℝ × ℝ) × Z)} {q : (ℝ × ℝ) × Z} :
    q ∈ glueVertexSet j T R S ↔ (IsRectangleSide j T R q.1.2 ∧ q ∈ S j) ∨
      (IsDiscSide j R q.1.2 ∧ (discMove j T q.1, q.2) ∈ S !j) := by
  obtain ⟨⟨s, t⟩, v⟩ := q
  cases j
  · simp only [glueVertexSet, glueSet, GLUA.pieceShift, IsRectangleSide, IsDiscSide, discMove,
      cond_false, Bool.not_false, mem_preimage, mem_union, mem_ofPred_eq, Prod.mk_add_mk,
      add_zero]
    rw [show t + -T + T = t by ring, show t + -T + -T = t + -(2 * T) by ring]
    constructor <;> rintro (⟨h, hm⟩ | ⟨h, hm⟩)
    exacts [Or.inl ⟨by linarith, hm⟩, Or.inr ⟨by linarith, hm⟩, Or.inl ⟨by linarith, hm⟩,
      Or.inr ⟨by linarith, hm⟩]
  · simp only [glueVertexSet, glueSet, GLUA.pieceShift, IsRectangleSide, IsDiscSide, discMove,
      cond_true, Bool.not_true, mem_preimage, mem_union, mem_ofPred_eq, Prod.mk_add_mk,
      add_zero]
    rw [show t + - -T + T = t + -(2 * -T) by ring, show t + - -T + -T = t by ring]
    constructor <;> rintro (⟨h, hm⟩ | ⟨h, hm⟩)
    exacts [Or.inr ⟨by linarith, hm⟩, Or.inl ⟨by linarith, hm⟩, Or.inr ⟨by linarith, hm⟩,
      Or.inl ⟨by linarith, hm⟩]

/-- The glued set of open sets is open. -/
theorem isOpen_glueVertexSet [TopologicalSpace Z] {S : Bool → Set ((ℝ × ℝ) × Z)}
    (hS : ∀ k, IsOpen (S k)) : IsOpen (glueVertexSet j T R S) :=
  (GLUB.isOpen_glueSet (hS false) (hS true)).preimage (by fun_prop)

section Agree

variable {f : Bool → (ℝ × ℝ) × Z → Y} {S : Bool → Set ((ℝ × ℝ) × Z)}
  (h : AgreeBeyond R (f false) (f true) (S false) (S true))
include h

/-- On the side of the rectangle the glued function is that of the rectangle. -/
theorem glueVertex_rectangle {q : (ℝ × ℝ) × Z} (hq : IsRectangleSide j T R q.1.2) (hm : q ∈ S j) :
    glueVertex j T f q = f j q := by
  obtain ⟨⟨s, t⟩, v⟩ := q
  cases j <;> simp only [IsRectangleSide, cond_false, cond_true] at hq
  · rw [glueVertex, h.glueTime_left (by simp [GLUA.pieceShift]; linarith)
      (by simpa [GLUA.pieceShift] using hm)]
    simp [GLUA.pieceShift]
  · rw [glueVertex, h.glueTime_right (by simp [GLUA.pieceShift]; linarith)
      (by simpa [GLUA.pieceShift] using hm)]
    simp [GLUA.pieceShift]

/-- On the side of the disc the glued function is that of the disc, moved. -/
theorem glueVertex_disc {q : (ℝ × ℝ) × Z} (hq : IsDiscSide j R q.1.2)
    (hm : (discMove j T q.1, q.2) ∈ S !j) :
    glueVertex j T f q = f (!j) (discMove j T q.1, q.2) := by
  obtain ⟨⟨s, t⟩, v⟩ := q
  cases j <;> simp only [IsDiscSide, cond_false, cond_true] at hq
  · have e : t + -T + -T = t + -(2 * T) := by ring
    rw [glueVertex, h.glueTime_right (by simp [GLUA.pieceShift]; exact hq)
      (by simpa [GLUA.pieceShift, discMove, e] using hm)]
    simp [GLUA.pieceShift, discMove, e]
  · have e : t + T + T = t + 2 * T := by ring
    rw [glueVertex, h.glueTime_left (by simp [GLUA.pieceShift]; linarith)
      (by simpa [GLUA.pieceShift, discMove, e] using hm)]
    simp [GLUA.pieceShift, discMove, e]

/-- On the side of the rectangle a point of the glued set comes from that of the rectangle. -/
theorem mem_of_isRectangleSide {q : (ℝ × ℝ) × Z} (hq : q ∈ glueVertexSet j T R S)
    (hr : IsRectangleSide j T R q.1.2) : q ∈ S j := by
  rcases mem_glueVertexSet_iff.1 hq with ⟨-, hm⟩ | ⟨hd, hm⟩
  · exact hm
  obtain ⟨⟨s, t⟩, v⟩ := q
  cases j <;> simp only [IsRectangleSide, IsDiscSide, cond_false, cond_true] at hr hd
  · exact (h s t (t + -(2 * T)) v hd (by linarith)).1.2
      (by simpa [discMove, GLUA.pieceShift] using hm)
  · exact (h s (t + 2 * T) t v (sub_lt_iff_lt_add.1 hr) hd).1.1
      (by simpa [discMove, GLUA.pieceShift] using hm)

/-- Near a point of the rectangle on its side the glued function is that of the rectangle. -/
theorem glueVertex_eventuallyEq_rectangle [TopologicalSpace Z] (hS : IsOpen (S j))
    {q : (ℝ × ℝ) × Z} (hq : IsRectangleSide j T R q.1.2) (hm : q ∈ S j) :
    glueVertex j T f =ᶠ[𝓝 q] f j := by
  have ho : IsOpen {r : (ℝ × ℝ) × Z | IsRectangleSide j T R r.1.2} := by
    cases j
    · exact isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
    · exact isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
  exact mem_of_superset ((ho.inter hS).mem_nhds ⟨hq, hm⟩) fun r hr =>
    glueVertex_rectangle h hr.1 hr.2

/-- Near a point of the moved disc on its side the glued function is that of the disc, moved. -/
theorem glueVertex_eventuallyEq_disc [TopologicalSpace Z] (hS : IsOpen (S !j))
    {q : (ℝ × ℝ) × Z} (hq : IsDiscSide j R q.1.2) (hm : (discMove j T q.1, q.2) ∈ S !j) :
    glueVertex j T f =ᶠ[𝓝 q] fun r => f (!j) (discMove j T r.1, r.2) := by
  have ho : IsOpen {r : (ℝ × ℝ) × Z | IsDiscSide j R r.1.2} := by
    cases j
    · exact isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
    · exact isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
  have hc : Continuous fun r : (ℝ × ℝ) × Z => (discMove j T r.1, r.2) := by
    unfold discMove; fun_prop
  exact mem_of_superset ((ho.inter (hS.preimage hc)).mem_nhds ⟨hq, hm⟩) fun r hr =>
    glueVertex_disc h hr.1 hr.2

end Agree

namespace IsJoinedRectangleVertex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v w : X} {ρ : ℝ}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
include H

/-- All sources are open. -/
theorem isOpen_source (k : Bool) : IsOpen (V k) := by
  rcases Bool.eq_or_eq_not k j with rfl | rfl
  · exact H.rectangle.isOpen_source
  · exact H.disc.isOpen_source

/-- All targets are open. -/
theorem isOpen_target (k : Bool) : IsOpen (W k) := by
  rcases Bool.eq_or_eq_not k j with rfl | rfl
  · exact H.rectangle.isOpen_target
  · exact H.disc.isOpen_target

/-- The inverses agree at the common vertex. -/
theorem agree_inverse : AgreeBeyond R (Ψ false) (Ψ true) (W false) (W true) := by
  cases j
  · exact H.agree.inverse H.rectangle.left_inv H.disc.left_inv H.rectangle.right_inv
      H.disc.right_inv
  · exact H.agree.inverse H.disc.left_inv H.rectangle.left_inv H.disc.right_inv
      H.rectangle.right_inv

/-- On the side of the rectangle the coefficients of the glued family are those of the
rectangle. -/
theorem coefficients_rectangle
    (K : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : IsRectangleSide j T R q.1.2) (hm : q ∈ V j) :
    GLUB.chartA (glueVertex j T Φ) K q = GLUB.chartA (Φ j) K q ∧
      GLUB.chartB (glueVertex j T Φ) K q = GLUB.chartB (Φ j) K q := by
  have h0 : ∀ p : ℝ × ℝ, p + (0, 0) = p := fun p => by ext <;> simp
  have hev : glueVertex j T Φ =ᶠ[𝓝 q] fun q => Φ j (q.1 + (0, 0), q.2) := by
    simpa only [h0, Prod.mk.eta] using
      glueVertex_eventuallyEq_rectangle H.agree H.rectangle.isOpen_source hq hm
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (Φ j)
      (q.1 + (0, 0), q.2) := by
    rw [h0]
    exact (H.rectangle.contMDiffOn.contMDiffAt
      (H.rectangle.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  exact ⟨by simpa only [h0] using GLUB.chartA_congr_translate hd hev,
    by simpa only [h0] using GLUB.chartB_congr_translate hd hev⟩

/-- On the side of the disc they are those of the disc, moved. -/
theorem coefficients_disc
    (K : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : IsDiscSide j R q.1.2)
    (hm : (discMove j T q.1, q.2) ∈ V !j) :
    GLUB.chartA (glueVertex j T Φ) K q = GLUB.chartA (Φ !j) K (discMove j T q.1, q.2) ∧
      GLUB.chartB (glueVertex j T Φ) K q = GLUB.chartB (Φ !j) K (discMove j T q.1, q.2) := by
  have hev := glueVertex_eventuallyEq_disc H.agree H.disc.isOpen_source hq hm
  have hd := (H.disc.contMDiffOn.contMDiffAt
    (H.disc.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  exact ⟨GLUB.chartA_congr_translate hd hev, GLUB.chartB_congr_translate hd hev⟩

/-- **The glued family** is a chart family along a rectangle with the outer vertex of the disc in
place of the common vertex. -/
theorem isRectangleChart_glue (hT : |h| + R + 1 ≤ T) :
    IsRectangleChart Ta Tb Tc Td h (bif j then w else x) y z (bif j then v else w)
      (glueVertex j T Φ) (glueVertex j T Ψ) (glueVertexSet j T R V) (glueVertexSet j T R W) ρ
      (R + 2 * T) := by
  have hh := H.rectangle.height_pos
  rw [abs_of_pos hh] at hT
  have hR := H.rectangle.time_nonneg
  have hRT : R < T := (lt_add_of_lt_of_nonneg (lt_add_of_pos_left _ hh) zero_le_one).trans_le hT
  have hmid : ∀ t : ℝ, |t| ≤ T → IsRectangleSide j T R t := fun t ht => by
    cases j <;> simp only [IsRectangleSide, cond_false, cond_true] <;>
      linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
  have hedge : ∀ (s t : ℝ) (S : Set X) (ξ : Fin d → ℂ),
      ξ ∈ ball (0 : Fin d → ℂ) ρ → ((s, t) : ℝ × ℝ) ∈ rectangleStrip h →
      (IsRectangleSide j T R t → (Φ j ((s, t), ξ) ∈ S ↔ ξ ∈ realVectors d)) →
      (IsDiscSide j R t → ¬ IsRectangleSide j T R t →
        (Φ (!j) (discMove j T (s, t), ξ) ∈ S ↔ ξ ∈ realVectors d)) →
      (glueVertex j T Φ ((s, t), ξ) ∈ S ↔ ξ ∈ realVectors d) := by
    intro s t S ξ hξ hst h₁ h₂
    by_cases hr : IsRectangleSide j T R t
    · rw [glueVertex_rectangle H.agree (q := ((s, t), ξ)) hr
        (H.rectangle.subset_source (mk_mem_prod hst hξ))]
      exact h₁ hr
    · have hd := (isRectangleSide_or_isDiscSide (j := j) hRT t).resolve_left hr
      rw [glueVertex_disc H.agree (q := ((s, t), ξ)) hd
        (H.disc.subset_source (mk_mem_prod (discMove_mem_strip hst.1) hξ))]
      exact h₂ hd hr
  have hdeep : ∀ c ∈ ({0, h} : Finset ℝ), ∀ p : ℝ × ℝ,
      (holoMap (cornerMap c) p).2 < -(R + 2 * T) →
      IsRectangleSide j T R p.2 ∧ (holoMap (cornerMap c) p).2 < -R := by
    intro c hc p hp
    refine ⟨hmid _ ?_, by linarith⟩
    rw [holoMap_cornerMap_eq] at hp
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p + (0, -c)) (by linarith))
    simp only [Prod.snd_add] at h₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  refine
    { height_pos := hh
      radius_pos := H.rectangle.radius_pos
      time_nonneg := by linarith
      isOpen_source := isOpen_glueVertexSet H.isOpen_source
      isOpen_target := isOpen_glueVertexSet H.isOpen_target
      subset_source := ?_
      contMDiffOn := ?_
      isInvertible := ?_
      contMDiffOn_inverse := ?_
      left_inv := ?_
      right_inv := ?_
      static_pos := ?_
      static_neg := ?_
      static_puncture := ?_
      zero_pos := ?_
      zero_neg := ?_
      zero_origin := ?_
      zero_height := ?_
      edge_one := ?_
      edge_lower := ?_
      edge_middle := ?_
      edge_upper := ?_ }
  · rintro ⟨p, ξ⟩ ⟨hp, hξ⟩
    refine mem_glueVertexSet_iff.2 ((isRectangleSide_or_isDiscSide hRT p.2).imp
      (fun hr => ⟨hr, H.rectangle.subset_source ⟨hp, hξ⟩⟩)
      fun hd => ⟨hd, H.disc.subset_source ⟨discMove_mem_strip hp.1, hξ⟩⟩)
  · intro q hq
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩
    · exact ((H.rectangle.contMDiffOn.contMDiffAt
        (H.rectangle.isOpen_source.mem_nhds hm)).congr_of_eventuallyEq
        (glueVertex_eventuallyEq_rectangle H.agree H.rectangle.isOpen_source hs
          hm)).contMDiffWithinAt
    · exact (((H.disc.contMDiffOn.contMDiffAt (H.disc.isOpen_source.mem_nhds hm)).comp q
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq
        (glueVertex_eventuallyEq_disc H.agree H.disc.isOpen_source hs hm)).contMDiffWithinAt
  · intro q hq
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩
    · have hf : GLUB.fibreDeriv (glueVertex j T Φ) q = GLUB.fibreDeriv (Φ j) q := by
        simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
        rw [(glueVertex_eventuallyEq_rectangle H.agree H.rectangle.isOpen_source hs hm).mfderiv_eq]
      exact hf ▸ H.rectangle.isInvertible _ hm
    · have hf : GLUB.fibreDeriv (glueVertex j T Φ) q =
          GLUB.fibreDeriv (Φ !j) (discMove j T q.1, q.2) :=
        ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
          ((H.disc.contMDiffOn.contMDiffAt
            (H.disc.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
          (glueVertex_eventuallyEq_disc H.agree H.disc.isOpen_source hs hm) _
      exact hf ▸ H.disc.isInvertible _ hm
  · intro q hq
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩
    · exact ((H.rectangle.contMDiffOn_inverse.contMDiffAt
        (H.rectangle.isOpen_target.mem_nhds hm)).congr_of_eventuallyEq
        (glueVertex_eventuallyEq_rectangle H.agree_inverse H.rectangle.isOpen_target hs
          hm)).contMDiffWithinAt
    · exact (((H.disc.contMDiffOn_inverse.contMDiffAt (H.disc.isOpen_target.mem_nhds hm)).comp q
        (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffAt).congr_of_eventuallyEq
        (glueVertex_eventuallyEq_disc H.agree_inverse H.disc.isOpen_target hs
          hm)).contMDiffWithinAt
  · intro q hq
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩
    · obtain ⟨hW, hinv⟩ := H.rectangle.left_inv _ hm
      rw [glueVertex_rectangle H.agree hs hm]
      exact ⟨mem_glueVertexSet_iff.2 (Or.inl ⟨hs, hW⟩),
        (glueVertex_rectangle H.agree_inverse (q := (q.1, Φ j q)) hs hW).trans hinv⟩
    · obtain ⟨hW, hinv⟩ := H.disc.left_inv _ hm
      rw [glueVertex_disc H.agree hs hm]
      exact ⟨mem_glueVertexSet_iff.2 (Or.inr ⟨hs, hW⟩),
        (glueVertex_disc H.agree_inverse
          (q := (q.1, Φ (!j) (discMove j T q.1, q.2))) hs hW).trans hinv⟩
  · intro q hq
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩
    · obtain ⟨hV, hinv⟩ := H.rectangle.right_inv _ hm
      rw [glueVertex_rectangle H.agree_inverse hs hm]
      exact ⟨mem_glueVertexSet_iff.2 (Or.inl ⟨hs, hV⟩),
        (glueVertex_rectangle H.agree (q := (q.1, Ψ j q)) hs hV).trans hinv⟩
    · obtain ⟨hV, hinv⟩ := H.disc.right_inv _ hm
      rw [glueVertex_disc H.agree_inverse hs hm]
      exact ⟨mem_glueVertexSet_iff.2 (Or.inr ⟨hs, hV⟩),
        (glueVertex_disc H.agree
          (q := (q.1, Ψ (!j) (discMove j T q.1, q.2))) hs hV).trans hinv⟩
  · rintro ⟨⟨s, r⟩, ξ⟩ t hq hr ht
    simp only at hr
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩ <;> cases j <;>
      try exact absurd hs (by simp [IsRectangleSide, IsDiscSide]; linarith)
    · obtain ⟨hm', he⟩ := H.rectangle.static_pos _ t hm (show R < r by linarith) (by linarith)
      refine ⟨mem_glueVertexSet_iff.2 (Or.inl ⟨show R - 2 * T < t by linarith, hm'⟩), ?_⟩
      rw [glueVertex_rectangle (j := true) H.agree hs hm,
        glueVertex_rectangle (j := true) H.agree (q := ((s, t), ξ))
          (show R - 2 * T < t by linarith) hm']
      exact he
    · simp only [discMove, GLUA.pieceShift, cond_false, Prod.mk_add_mk, add_zero] at hm
      obtain ⟨hm', he⟩ := H.disc.static_pos _ (t + -(2 * T)) hm
        (show R < r + -(2 * T) by linarith) (by linarith)
      have hm'' : (discMove false T (s, t), ξ) ∈ V !false := by
        simpa [discMove, GLUA.pieceShift] using hm'
      refine ⟨mem_glueVertexSet_iff.2 (Or.inr ⟨show R < t by linarith, hm''⟩), ?_⟩
      rw [glueVertex_disc (j := false) H.agree hs (by simpa [discMove, GLUA.pieceShift] using hm),
        glueVertex_disc (j := false) H.agree (q := ((s, t), ξ)) (show R < t by linarith) hm'']
      simpa [discMove, GLUA.pieceShift] using he
  · rintro ⟨⟨s, r⟩, ξ⟩ t hq hr ht
    simp only at hr
    rcases mem_glueVertexSet_iff.1 hq with ⟨hs, hm⟩ | ⟨hs, hm⟩ <;> cases j <;>
      try exact absurd hs (by simp [IsRectangleSide, IsDiscSide]; linarith)
    · obtain ⟨hm', he⟩ := H.rectangle.static_neg _ t hm (show r < -R by linarith) (by linarith)
      refine ⟨mem_glueVertexSet_iff.2 (Or.inl ⟨show t < 2 * T - R by linarith, hm'⟩), ?_⟩
      rw [glueVertex_rectangle (j := false) H.agree hs hm,
        glueVertex_rectangle (j := false) H.agree (q := ((s, t), ξ))
          (show t < 2 * T - R by linarith) hm']
      exact he
    · simp only [discMove, GLUA.pieceShift, cond_true, Prod.mk_add_mk, add_zero] at hm
      obtain ⟨hm', he⟩ := H.disc.static_neg _ (t + -(2 * -T)) hm
        (show r + -(2 * -T) < -R by linarith) (by linarith)
      have hm'' : (discMove true T (s, t), ξ) ∈ V !true := by
        simpa [discMove, GLUA.pieceShift] using hm'
      refine ⟨mem_glueVertexSet_iff.2 (Or.inr ⟨show t < -R by linarith, hm''⟩), ?_⟩
      rw [glueVertex_disc (j := true) H.agree hs (by simpa [discMove, GLUA.pieceShift] using hm),
        glueVertex_disc (j := true) H.agree (q := ((s, t), ξ)) (show t < -R by linarith) hm'']
      simpa [discMove, GLUA.pieceShift] using he
  · intro c hc q p hq hqs hps hq' hp' he
    obtain ⟨hsq, hq''⟩ := hdeep c hc q.1 hq'
    obtain ⟨hsp, hp''⟩ := hdeep c hc p hp'
    have hm := mem_of_isRectangleSide H.agree hq hsq
    obtain ⟨hm', he'⟩ := H.rectangle.static_puncture c hc q p hm hqs hps hq'' hp'' he
    refine ⟨mem_glueVertexSet_iff.2 (Or.inl ⟨hsp, hm'⟩), ?_⟩
    rw [glueVertex_rectangle H.agree hsq hm, glueVertex_rectangle H.agree (q := (p, q.2)) hsp hm']
    exact he'
  · intro p hp hpR
    rcases mem_glueVertexSet_iff.1 hp with ⟨hs, hm⟩ | ⟨hs, hm⟩ <;> cases j <;>
      try exact absurd hs (by simp [IsRectangleSide, IsDiscSide]; linarith)
    · rw [glueVertex_rectangle (j := true) H.agree hs hm]
      exact H.rectangle.zero_pos _ hm (by linarith)
    · rw [glueVertex_disc (j := false) H.agree hs hm]
      exact H.disc.zero_pos _ hm (by simp [discMove, GLUA.pieceShift]; exact hpR)
  · intro p hp hpR
    rcases mem_glueVertexSet_iff.1 hp with ⟨hs, hm⟩ | ⟨hs, hm⟩ <;> cases j <;>
      try exact absurd hs (by simp [IsRectangleSide, IsDiscSide]; linarith)
    · rw [glueVertex_rectangle (j := false) H.agree hs hm]
      exact H.rectangle.zero_neg _ hm (by linarith)
    · rw [glueVertex_disc (j := true) H.agree hs hm]
      exact H.disc.zero_neg _ hm (by simp [discMove, GLUA.pieceShift]; linarith)
  · intro p hp hd
    obtain ⟨hs, hd'⟩ := hdeep 0 (by simp) p hd
    rw [glueVertex_rectangle H.agree hs (H.rectangle.zero_mem hp)]
    exact H.rectangle.zero_origin p hp hd'
  · intro p hp hd
    obtain ⟨hs, hd'⟩ := hdeep h (by simp) p hd
    rw [glueVertex_rectangle H.agree hs (H.rectangle.zero_mem hp)]
    exact H.rectangle.zero_height p hp hd'
  · intro t ξ hξ
    refine hedge 1 t Ta ξ hξ ⟨⟨by simp, mem_univ _⟩, by simp [Prod.ext_iff]⟩
      (fun _ => H.rectangle.edge_one t ξ hξ) fun _ _ => ?_
    simpa [discMove] using H.disc.edge_one (t + -(2 * GLUA.pieceShift T j)) ξ hξ
  · intro t ht ξ hξ
    refine hedge 0 t Tb ξ hξ
      ⟨⟨by simp, mem_univ _⟩, by simp [Prod.ext_iff, ht.ne, (ht.trans hh).ne]⟩
      (fun _ => H.rectangle.edge_lower t ht ξ hξ) fun _ hr => ?_
    cases j
    · exact absurd (show t < 2 * T - R by linarith) hr
    · simpa [discMove] using H.disc.edge_zero (t + -(2 * GLUA.pieceShift T true)) ξ hξ
  · intro t ht ht' ξ hξ
    refine hedge 0 t Tc ξ hξ
      ⟨⟨by simp, mem_univ _⟩, by simp [Prod.ext_iff, ht.ne', ht'.ne]⟩
      (fun _ => H.rectangle.edge_middle t ht ht' ξ hξ) fun _ hr => ?_
    exact absurd (hmid t (abs_le.2 ⟨by linarith, by linarith⟩)) hr
  · intro t ht ξ hξ
    refine hedge 0 t Td ξ hξ
      ⟨⟨by simp, mem_univ _⟩, by simp [Prod.ext_iff, (hh.trans ht).ne', ht.ne']⟩
      (fun _ => H.rectangle.edge_upper t ht ξ hξ) fun _ hr => ?_
    cases j
    · simpa [discMove] using H.disc.edge_zero (t + -(2 * GLUA.pieceShift T false)) ξ hξ
    · exact absurd (show R - 2 * T < t by linarith) hr

variable {P : Type*}
  {J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- On the side of the rectangle the coefficients of the equation of rectangles in the glued
family are those in the family of the rectangle. -/
theorem rectangle_coefficients {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h)
    (ht : IsRectangleSide j T R p.2) {a : (P × ℝ) × (Fin d → ℂ)} (ha : a.2 ∈ ball 0 ρ) :
    rectangleLead h (glueVertex j T Φ) J p a = rectangleLead h (Φ j) J p a ∧
      rectangleZero h (glueVertex j T Φ) J p a = rectangleZero h (Φ j) J p a := by
  have hm : (p, a.2) ∈ V j := H.rectangle.subset_source ⟨hp, ha⟩
  obtain ⟨h₁, h₂⟩ := H.coefficients_rectangle
    (fun _ => J a.1.1 (rectanglePoint h a.1.2 p)) (q := (p, a.2)) ht hm
  obtain ⟨-, h₃⟩ := H.coefficients_rectangle (fun _ _ => 0) (q := (p, a.2)) ht hm
  exact ⟨h₁, by rw [rectangleZero, h₂, h₃]; rfl⟩

/-- On the side of the disc beyond the band they are those of the disc, moved, for the family at
the height and the point of the rectangle: the translation term is zero. -/
theorem disc_coefficients {p : ℝ × ℝ} (hp : p ∈ strip) (hband : 3 * h < |p.2|)
    (ht : IsDiscSide j R p.2) {a : (P × ℝ) × (Fin d → ℂ)} (ha : a.2 ∈ ball 0 ρ) :
    rectangleLead h (glueVertex j T Φ) J p a =
        GLUB.chartA (Φ !j) (fun _ => J a.1.1 (rectanglePoint h a.1.2 p))
          (discMove j T p, a.2) ∧
      rectangleZero h (glueVertex j T Φ) J p a =
        GLUB.chartB (Φ !j) (fun _ => J a.1.1 (rectanglePoint h a.1.2 p))
          (discMove j T p, a.2) := by
  have hh := H.rectangle.height_pos
  have hm : (discMove j T p, a.2) ∈ V !j :=
    H.disc.subset_source ⟨discMove_mem_strip hp, ha⟩
  obtain ⟨h₁, h₂⟩ := H.coefficients_disc
    (fun _ => J a.1.1 (rectanglePoint h a.1.2 p)) (q := (p, a.2)) ht hm
  have hw : deriv (rectangleBandWeight h) p.2 = 0 := by
    have hopen : IsOpen {t : ℝ | 3 * h < |t|} := isOpen_lt continuous_const continuous_abs
    have hev : rectangleBandWeight h =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) :=
      mem_of_superset (hopen.mem_nhds hband) fun t (ht : 3 * h < |t|) =>
        bandWeight_eq_zero hh ((lt_abs.1 ht).symm.imp (fun e => by linarith) le_of_lt)
    rw [hev.deriv_eq, deriv_const]
  exact ⟨h₁, by rw [rectangleZero, hw, mul_zero, zero_smul, add_zero, h₂]⟩

end IsJoinedRectangleVertex

end FloerAnalysis
