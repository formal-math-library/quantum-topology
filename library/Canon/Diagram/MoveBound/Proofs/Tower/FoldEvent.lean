/-
The moves when the end of a folded edge crosses the edge before it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.EventFamily
import Canon.Diagram.MoveBound.Proofs.Tower.FoldPath
import Canon.Diagram.MoveBound.Proofs.Tower.Rounding
import Canon.Lemmas.LowDimensionalTopology.Moves.FoldEvents

/-!
# A fold event

When the projected end of an edge crosses the edge before it, regular paths on either side of the
event lead to the two ends of the canonical slide, which moves the vertex along the edge after it.
The roundings of these ends are joined without moves to the ends of the canonical family through
the fold, whose events are a cusp and one triple point for each edge across the overlap.

## Main results

* `LowDimensionalTopology.Tower.exists_joinedWithin_of_fold`.
-/

open Set Diagram
open Reidemeister hiding IsEmbedded
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- The slide changes the side of the end of the folded edge at constant speed. -/
private theorem lineSide_foldSlide {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {g : Fin k × ZMod m} {s₀ : ℝ} (h : IsFoldPosition shadowL v g s₀) (τ : ℝ) :
    lineSide shadowL (cyclicNext (Fin k) m) (foldSlide v g τ) g
        (cyclicNext (Fin k) m (cyclicNext (Fin k) m g)) =
      τ * planeDet (pdir shadowL (cyclicNext (Fin k) m) v g)
        (pdir shadowL (cyclicNext (Fin k) m) v
          (cyclicNext (Fin k) m (cyclicNext (Fin k) m g))) := by
  obtain ⟨-, hgc, hgc'⟩ := ne_of_fold h.mem h.fold h.side
  have h0 := (lineSide_of_start v h.fold).1
  simp only [lineSide, pdir, foldSlide, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hgc, Pi.single_eq_of_ne hgc', smul_zero, add_zero, map_add, map_smul,
    map_sub] at h0 ⊢
  rw [add_sub_right_comm, planeDet_add_right, h0, zero_add, planeDet_smul_right]

/-- The family is smooth in all its arguments. -/
private theorem contDiff_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {g : Fin k × ZMod m} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (i : Fin k) {a b x : F → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun p => foldCurve shadowL v g ε (a p) (b p) i (x p) := by
  have h := (contDiff_foldCurve shadowL v g hε hε4 i).comp (ha.prodMk (hb.prodMk hx))
  simpa only [Function.comp_def] using h

/-- The rounding of a regular end of the slide is isotopic to the small families at that time. -/
private theorem exists_end [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {g : Fin k × ZMod m} {σ δN : ℝ} (hδN : 0 < δN) (hσ : |σ| < δN)
    (hlink : ∀ ε τ η : ℝ, 0 < ε → ε < δN → |τ| < δN → |η| < δN →
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        ∀ i x, L i x = foldCurve shadowL v g ε τ η i (x * (m / (2 * Real.pi))))
    (hreg : Regular (cyclicNext (Fin k) m) (foldSlide v g σ)) {E : PlaneDiagram k}
    (hE : IsRoundingOf E (foldSlide v g σ)) :
    ∃ δ > 0, ∀ ε η : ℝ, 0 < ε → ε < δ → |η| < δ →
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : PlaneDiagram k),
        (∀ i x, L i x = foldCurve shadowL v g ε σ η i (x * (m / (2 * Real.pi)))) ∧
        D.IsProjectionOf L ∧ JoinedWithin 0 E D := by
  obtain ⟨ε₀, hε₀, hE⟩ := hE
  obtain ⟨ηR, hηR, hgen⟩ := exists_isGeneric_of_regular hreg
  set C := ‖(shadowL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
  have hC : 0 ≤ C := norm_nonneg _
  obtain ⟨δσ, hδσ, hnear⟩ :=
    exists_isNearPolygon_foldCurve shadowL v g σ (η₁ := ηR / (C + 1)) (by positivity)
  refine ⟨min (min δN δσ) (min ε₀ (1 / 4)), by positivity, fun ε η hε hεδ hη => ?_⟩
  simp only [lt_min_iff] at hεδ hη
  obtain ⟨⟨hεN, hεσ⟩, hε₀', hε4⟩ := hεδ
  have small : ∀ s ∈ Icc (0 : ℝ) 1, |s * η| ≤ |η| := fun s hs => by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg η) hs.2
  have hlink' : ∀ s ∈ Icc (0 : ℝ) 1, ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) k, ∀ i x,
        L i x = foldCurve shadowL v g ε σ (s * η) i (x * (m / (2 * Real.pi))) := fun s hs =>
    hlink ε σ _ hε hεN hσ ((small s hs).trans_lt hη.1.1)
  have hgen' : ∀ s ∈ Icc (0 : ℝ) 1, IsGeneric (2 * Real.pi) fun i x =>
      shadowL (foldCurve shadowL v g ε σ (s * η) i (x * (m / (2 * Real.pi)))) := fun s hs => by
    refine hgen (fun i x => shadowL (foldCurve shadowL v g ε σ (s * η) i x))
      (((hnear ε σ _ hε hεσ (by rw [sub_self, abs_zero]; exact hδσ)
        ((small s hs).trans_lt hη.1.2)).map shadowL).mono ?_)
    have h1 : 0 ≤ ηR / (C + 1) := by positivity
    have h2 : ηR / (C + 1) * (C + 1) = ηR := div_mul_cancel₀ _ (by positivity)
    exact max_le (by nlinarith) (by linarith)
  obtain ⟨L₀, D₀, hL₀, hD₀, hiso⟩ := hE ε ⟨hε, hε₀'⟩
  obtain ⟨L, hL⟩ := hlink' 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_mul] at hL
  obtain ⟨D, hD⟩ := Moves.exists_diagram_of_isGeneric L (by
    simpa only [hL, ← shadowL_eq_vertProj, one_mul] using hgen' 1 (right_mem_Icc.2 zero_le_one))
  refine ⟨L, D, hL, hD, ?_⟩
  have key := joinedWithin_of_curves (fun s i x => foldCurve shadowL v g ε σ (s * η) i x)
    zero_lt_one (fun i => contDiff_family hε hε4.le i (a := fun _ => σ) contDiff_const
      (contDiff_fst.mul contDiff_const) contDiff_snd)
    hlink' finite_empty (notMem_empty _) (notMem_empty _) (fun s hs _ => hgen' s hs)
    (fun _ _ _ _ _ h => (notMem_empty _ h).elim) (L := L₀) (L' := L)
    (fun i x => by rw [hL₀, zero_mul, foldCurve_zero]) (fun i x => by rw [hL, one_mul]) hD₀ hD
  exact ((joinedWithin_of_planeIsotopic hiso 0).trans key).mono (by simp)

/-- **A fold event is crossed within one move for each edge and one for the fold.** -/
theorem exists_joinedWithin_of_fold [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {g : Fin k × ZMod m} (hm : 4 ≤ m)
    (hev : IsVertexEvent shadowL (cyclicNext (Fin k) m) v (cyclicNext (Fin k) m g) g) :
    ∃ δ > 0, ∀ w w' : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
      (∀ a, ‖w a - v a‖ < δ) → (∀ a, ‖w' a - v a‖ < δ) →
      lineSide shadowL (cyclicNext (Fin k) m) w g
            (cyclicNext (Fin k) m (cyclicNext (Fin k) m g)) *
          lineSide shadowL (cyclicNext (Fin k) m) w' g
            (cyclicNext (Fin k) m (cyclicNext (Fin k) m g)) < 0 →
      ∀ D D' : PlaneDiagram k, IsRoundingOf D w → IsRoundingOf D' w' →
        JoinedWithin (k * m + 1) D D' := by
  classical
  set next := cyclicNext (Fin k) m
  set c := next (next g)
  obtain ⟨s₀, hpos⟩ := exists_isFoldPosition hm hev
  set δ₀ := planeDet (pdir shadowL next v g) (pdir shadowL next v c)
  have hδ₀ : δ₀ ≠ 0 := hpos.det_ne_zero
  obtain ⟨δp, hδp, hpath⟩ := exists_regular_path_of_fold hm hev
  obtain ⟨δE, hδE, hevents⟩ := hpos.exists_events
  obtain ⟨ηL, hηL, hlinkL⟩ := exists_link_of_isNearPolygon hev.emb
  obtain ⟨δN, hδN, hnearN⟩ := exists_isNearPolygon_foldCurve shadowL v g 0 hηL
  have hlink : ∀ ε τ η : ℝ, 0 < ε → ε < min δN (1 / 4) → |τ| < min δN (1 / 4) →
      |η| < min δN (1 / 4) →
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        ∀ i x, L i x = foldCurve shadowL v g ε τ η i (x * (m / (2 * Real.pi))) := by
    intro ε τ η hε hεδ hτ hη
    simp only [lt_min_iff] at hεδ hτ hη
    have hN := hnearN ε τ η hε hεδ.1 (by simpa using hτ.1) hη.1
    rw [show foldSlide v g 0 = v by simp [foldSlide]] at hN
    exact hlinkL _ hN fun i => contDiff_family hε hεδ.2.le i (a := fun _ => τ) (b := fun _ => η)
      (x := fun x => x) contDiff_const contDiff_const contDiff_id
  -- the two ends of the canonical slide
  set N := v (next c) - v c
  set τ₁ := min (min δN (1 / 4)) (min δE (δp / (‖N‖ + 1))) / 2 with hτ₁def
  have hτ₁ : 0 < τ₁ := by positivity
  have hτlt : τ₁ < min (min δN (1 / 4)) (min δE (δp / (‖N‖ + 1))) :=
    half_lt_self (by positivity)
  obtain ⟨hτN, hτE, hτp⟩ := (lt_min_iff.1 hτlt).imp_right lt_min_iff.1
  have hslide : ∀ σ, |σ| = τ₁ → ∀ a, ‖foldSlide v g σ a - v a‖ < δp := fun σ hσ a => by
    simp only [foldSlide, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, hσ]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hτ₁.le)
      ((lt_div_iff₀ (by positivity)).1 hτp)
    rcases eq_or_ne a c with rfl | ha
    · rw [Pi.single_eq_same]; exact le_add_of_nonneg_right zero_le_one
    · rw [Pi.single_eq_of_ne ha, norm_zero]; positivity
  have hside : ∀ σ : ℝ, lineSide shadowL next (foldSlide v g σ) g c = σ * δ₀ :=
    lineSide_foldSlide hpos
  have hends : ∀ σ, |σ| = τ₁ → Regular next (foldSlide v g σ) ∧
      ∃ E, IsRoundingOf E (foldSlide v g σ) := fun σ hσ => by
    obtain ⟨γ, -, h0, -, hγ⟩ := hpath _ _ (hslide σ hσ) (hslide σ hσ) (by
      rw [hside]
      exact mul_self_pos.2 (mul_ne_zero (abs_pos.1 (hσ.symm ▸ hτ₁)) hδ₀))
    obtain ⟨he, hr⟩ := hγ 0 (left_mem_Icc.2 zero_le_one)
    rw [h0] at he hr
    exact ⟨hr, exists_isRoundingOf hr he⟩
  obtain ⟨hr₁, E₁, hE₁⟩ := hends τ₁ (abs_of_pos hτ₁)
  obtain ⟨hr₂, E₂, hE₂⟩ := hends (-τ₁) (by rw [abs_neg, abs_of_pos hτ₁])
  -- the moves along the canonical family
  have key : JoinedWithin (k * m + 1) E₂ E₁ := by
    have hN' : 0 < min δN (1 / 4) := by positivity
    obtain ⟨δ₁, hδ₁, end₁⟩ := exists_end hN' (by rwa [abs_of_pos hτ₁]) hlink hr₁ hE₁
    obtain ⟨δ₂, hδ₂, end₂⟩ := exists_end hN' (by rwa [abs_neg, abs_of_pos hτ₁]) hlink hr₂ hE₂
    obtain ⟨ε, hε, hεlt⟩ := exists_between
      (show (0 : ℝ) < min (min (min δN (1 / 4)) δE) (min (min δ₁ δ₂) τ₁) by positivity)
    obtain ⟨⟨hεN, hεE⟩, ⟨hεd₁, hεd₂⟩, hετ⟩ :=
      (lt_min_iff.1 hεlt).imp lt_min_iff.1 (fun h => (lt_min_iff.1 h).imp_left lt_min_iff.1)
    have habs : |ε| = ε := abs_of_pos hε
    obtain ⟨L₁, D₁, hL₁, hD₁, hJ₁⟩ := end₁ ε ε hε hεd₁ (by rwa [habs])
    obtain ⟨L₂, D₂, hL₂, hD₂, hJ₂⟩ := end₂ ε ε hε hεd₂ (by rwa [habs])
    obtain ⟨T, hcard, hTη, hgen, hevt⟩ := hevents ε ε hε hεE hε hεE
    have hnot : ∀ τ, |τ| = τ₁ → τ ∉ (T : Set ℝ) := fun τ hτ h => by
      linarith [hTη τ h]
    have hsmall : ∀ τ ∈ Icc (-τ₁) τ₁, |τ| ≤ τ₁ := fun τ hτ => abs_le.2 hτ
    have mid := joinedWithin_of_curves (fun τ i x => foldCurve shadowL v g ε τ ε i x)
      (show -τ₁ < τ₁ by linarith)
      (fun i => contDiff_family hε (lt_min_iff.1 hεN).2.le i (b := fun _ => ε) contDiff_fst
        contDiff_const contDiff_snd)
      (fun τ hτ => hlink ε τ ε hε hεN ((hsmall τ hτ).trans_lt hτN) (by rwa [habs]))
      T.finite_toSet (hnot _ (by rw [abs_neg, abs_of_pos hτ₁])) (hnot _ (abs_of_pos hτ₁))
      (fun τ hτ hτT => isGeneric_comp_rate (hgen τ ((hsmall τ hτ).trans_lt hτE) hτT))
      (fun σ hσ u hu hI hT => hevt σ hσ u hu ((hsmall _ (Ioo_subset_Icc_self hI)).trans_lt hτE) hT)
      hL₂ hL₁ hD₂ hD₁
    exact ((hJ₂.trans mid).trans hJ₁.symm).mono (by simpa using hcard)
  refine ⟨δp, hδp, fun w w' hw hw' hneg D D' hD hD' => ?_⟩
  have side : ∀ {u : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {F : PlaneDiagram k} {σ : ℝ}
      {E : PlaneDiagram k}, (∀ a, ‖u a - v a‖ < δp) → IsRoundingOf F u → |σ| = τ₁ →
      IsRoundingOf E (foldSlide v g σ) → 0 < lineSide shadowL next u g c * (σ * δ₀) →
      JoinedWithin 0 F E := by
    intro u F σ E hu hF hσ hE hpn
    rw [← hside] at hpn
    obtain ⟨γ, hc, h0, h1, hγ⟩ := hpath _ _ hu (hslide σ hσ) hpn
    exact joinedWithin_of_planeIsotopic (planeIsotopic_of_regular_path γ hc hγ (h0.symm ▸ hF)
      (h1.symm ▸ hE)) 0
  have h₁ : |τ₁| = τ₁ := abs_of_pos hτ₁
  have h₂ : |-τ₁| = τ₁ := by rw [abs_neg, h₁]
  set p := lineSide shadowL next w g c
  set q := lineSide shadowL next w' g c
  have hpq : p * δ₀ * (q * δ₀) < 0 := by
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos hneg (mul_self_pos.2 hδ₀)
  rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul hneg.ne) hδ₀) with h | h
  · have hq : 0 < q * (τ₁ * δ₀) := by
      nlinarith [pos_of_mul_neg_right hpq h.le]
    exact (((side hw hD h₂ hE₂ (by nlinarith)).trans key).trans
      (side hw' hD' h₁ hE₁ hq).symm).mono (by simp)
  · have hq : 0 < q * (-τ₁ * δ₀) := by
      nlinarith [neg_of_mul_neg_right hpq h.le]
    exact (((side hw hD h₁ hE₁ (by nlinarith)).trans key.symm).trans
      (side hw' hD' h₂ hE₂ hq).symm).mono (by simp)

end LowDimensionalTopology.Tower
