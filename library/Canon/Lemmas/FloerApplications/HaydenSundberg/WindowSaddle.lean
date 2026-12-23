/-
The band of a window as a link cobordism and as a saddle step.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowBand
import Canon.Lemmas.Knot.Cobordism.SaddleStep
import Canon.Lemmas.Knot.Cobordism.SpaceMap

/-!
# The saddle of a band in a window

The surface of a band in a window is a link cobordism from the link to every top of the band,
and, placed in the plane by an affine map that keeps the vertical lines vertical, it is the
elementary cobordism of every saddle step whose relations are those of two frames on its ends.

## Main results

* `FarFloer.HaydenSundberg.IsBandWindow.exists_windowCobordism`.
* `FarFloer.HaydenSundberg.IsBandWindow.isSaddleStep`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open TopologicalFour.BallSurfaces Set
open Knot (saddlePlaneCoord saddlePlaneIncl IsPositiveChart wedge collarCoframe)

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n m : ℕ} {c : ℝ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n} {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) m}

/-- Outside the middle of the square the pair of forms is positive on the cylinder. -/
theorem wedge_bandCoframe_pos_outside (hL : IsBandWindow L c) (hL' : IsWindowTop L c L')
    {vB vT : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
        (hvB : ∀ i s, vB (L i s) = deriv (L i) s)
    (hvT : ∀ i s, vT (L' i s) = deriv (L' i) s) {i : Fin n} {θ t : ℝ}
    (h : c < |L i θ 0| ∨ 3 / 5 < |L i θ 1|) :
    0 < wedge (bandCoframe c vB vT (L i θ, t)) (deriv (L i) θ, 0) (0, 1) := by
  have hne : deriv (L i) θ ≠ 0 := L.deriv_ne_zero i θ
  have hbot := Knot.wedge_collarCoframe_pos hne
  rw [← hvB] at hbot
  rw [bandCoframe]
  rcases lt_or_ge t (1 / 4) with ht | ht
  · rw [if_pos ht, ← hvB]
    exact hbot
  rw [if_neg (not_lt.2 ht)]
  rcases lt_or_ge (5 / 8) t with ht' | ht'
  · rw [if_pos ht']
    have hmem : (L i θ, (1 : ℝ)) ∈ windowCarrier L c :=
      (hL.mem_windowCarrier_iff_of_outside (p := (L i θ, 1)) h).2
        (Knot.Link.apply_mem_carrier L i θ)
    obtain ⟨k, s, hs⟩ :=
      (TopologicalFour.BallSurfaces.mem_carrier_iff L').1 ((hL'.mem_carrier _).2 hmem)
    obtain ⟨a, ha, had⟩ := hL'.outside k s i θ hs (by rwa [hs])
    rw [← hs, hvT, had]
    have e : wedge (collarCoframe (a • deriv (L i) θ)) (deriv (L i) θ, (0 : ℝ))
        ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) = a * ‖deriv (L i) θ‖ ^ 2 := by
      simp [Knot.wedge_apply, collarCoframe]
    rw [e]
    positivity
  · rw [if_neg (not_lt.2 ht'), if_neg (by rintro ⟨a, b⟩; rcases h with h | h <;> linarith), ← hvB]
    exact hbot

/-- Over the square the pair of forms is positive on the oriented tangent pairs of the level
surface. -/
theorem wedge_bandCoframe_pos_inside (hL : IsBandWindow L c) (hL' : IsWindowTop L c L')
    {vB vT : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
        (hvB : ∀ i s, vB (L i s) = deriv (L i) s)
    (hvT : ∀ i s, vT (L' i s) = deriv (L' i) s) {Q : ℝ × ℝ × ℝ} (h0 : |Q.1| < 1)
    (h1 : |Q.2.1| < 1) (hH : bandFun c Q = 0) {u w' : ℝ × ℝ × ℝ} {s : ℝ} (hs : 0 < s)
    (hor : IsOrientedBy (bandFun c) Q u w' s) :
    0 < wedge (bandCoframe c vB vT (saddlePlaneIncl Q)) (saddlePlaneIncl u)
      (saddlePlaneIncl w') := by
  have hc := hL.c_pos
  -- on the constant part of the level the velocity of the link is a multiple of the field
  have hstraight : 1 / 4 < Q.2.1 ^ 2 + bandShift Q.2.2 →
      ∃ a : ℝ, 0 < a ∧ vB (saddlePlaneIncl Q).1 = a • levelField c Q := by
    intro hu
    have hx := abs_eq_of_level_eq_one hc hH (bandShape_of_ge hu.le)
    have hmem : (saddlePlaneIncl Q).1 ∈ L.carrier :=
      hL.mem _ (by simpa using (by linarith : |Q.2.1| ≤ 3 / 2)) (by simp) (by simpa using hx)
    obtain ⟨i, θ, hθ⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff L).1 hmem
    obtain ⟨a, ha, had⟩ := hL.velocity i θ (by rw [hθ]; simpa using h0.le)
      (by rw [hθ]; simpa using h1.trans (by norm_num))
    refine ⟨a, ha, ?_⟩
    rw [← hθ, hvB, had, levelField, deriv_bandLevel_eq_zero hu, hθ]
    simp
  rw [bandCoframe]
  simp only [Knot.saddlePlaneIncl_snd, Knot.saddlePlaneIncl_fst_zero, Knot.saddlePlaneIncl_fst_one]
  rcases lt_or_ge Q.2.2 (1 / 4) with ht | ht
  · rw [if_pos ht]
    have hu : 1 / 4 < Q.2.1 ^ 2 + bandShift Q.2.2 := by
      rw [bandShift_of_le ht.le]
      nlinarith [sq_nonneg Q.2.1]
    obtain ⟨a, ha, hv⟩ := hstraight hu
    rw [hv]
    exact wedge_collarCoframe_levelField_pos hs ha hor
      (sq_add_sq_pos hc hH fun hN => by obtain ⟨a', b'⟩ := abs_lt.1 hN.2; linarith)
  rw [if_neg (not_lt.2 ht)]
  rcases lt_or_ge (5 / 8) Q.2.2 with ht' | ht'
  · rw [if_pos ht']
    have hmem : ((saddlePlaneIncl Q).1, (1 : ℝ)) ∈ windowCarrier L c := by
      refine (hL.mem_windowCarrier_iff_of_inside (by simpa using h0) (by simpa using h1)).2
        ⟨by simp, ?_⟩
      rw [← hH]
      show (saddlePlaneIncl Q).1 0 ^ 2 - c ^ 2 * bandLevel ((saddlePlaneIncl Q).1 1) 1 =
        Q.1 ^ 2 - c ^ 2 * bandLevel Q.2.1 Q.2.2
      rw [bandLevel_of_ge _ ht'.le, bandLevel_of_ge _ (by norm_num)]
      simp
    obtain ⟨i, σ, hσ⟩ :=
      (TopologicalFour.BallSurfaces.mem_carrier_iff L').1 ((hL'.mem_carrier _).2 hmem)
    obtain ⟨a, ha, had⟩ := hL'.inside i σ (by rw [hσ]; simpa using h0)
      (by rw [hσ]; simpa using h1)
    have hfield : levelField c (L' i σ 0, L' i σ 1, 1) = levelField c Q := by
      have hfun : (fun q => bandLevel q Q.2.2) = fun q => bandLevel q 1 := funext fun q => by
        rw [bandLevel_of_ge _ ht'.le, bandLevel_of_ge _ (by norm_num)]
      rw [hσ, levelField, levelField, hfun]
      simp
    rw [← hσ, hvT, had, hfield]
    exact wedge_collarCoframe_levelField_pos hs ha hor
      (sq_add_sq_pos hc hH fun hN => by obtain ⟨a', b'⟩ := abs_lt.1 hN.2; linarith)
  rw [if_neg (not_lt.2 ht')]
  by_cases hmid : |Q.1| ≤ c ∧ |Q.2.1| ≤ 3 / 5
  · rw [if_pos hmid]
    by_cases hN : |Q.2.1| < 1 / 8 ∧ |Q.2.2 - 1 / 2| < 1 / 16
    · rw [if_pos hN]
      obtain ⟨-, -, h3⟩ := hor
      rw [fderiv_bandFun_thd, deriv_bandLevel_snd hN.1 hN.2] at h3
      rw [Knot.wedge_apply]
      simp
      nlinarith [mul_pos hs (pow_pos hc 2)]
    · rw [if_neg hN, Knot.saddlePlaneCoord_saddlePlaneIncl, ← one_smul ℝ (levelField c Q)]
      exact wedge_collarCoframe_levelField_pos hs one_pos hor (sq_add_sq_pos hc hH hN)
  · rw [if_neg hmid]
    have hq : 3 / 5 < |Q.2.1| := by
      by_contra hq
      exact hmid ⟨abs_le_of_bandFun_eq_zero hc hH, not_lt.1 hq⟩
    have hu : 1 / 4 < Q.2.1 ^ 2 + bandShift Q.2.2 := by
      nlinarith [sq_abs Q.2.1, neg_sixteenth_le_bandShift Q.2.2]
    obtain ⟨a, ha, hv⟩ := hstraight hu
    rw [hv]
    exact wedge_collarCoframe_levelField_pos hs ha hor
      (sq_add_sq_pos hc hH fun hN => by linarith [hN.1])

namespace IsBandWindow

/-- **The saddle of a band in a window.**  The band is a link cobordism from the link to every
top of the band. -/
theorem exists_windowCobordism (hL : IsBandWindow L c) (hL' : IsWindowTop L c L') :
    ∃ E : Knot.LinkCobordism L L', E.carrier = windowCarrier L c := by
  obtain ⟨vB, hvB⟩ := L.exists_velocity_field
  obtain ⟨vT, hvT⟩ := L'.exists_velocity_field
  refine ⟨{
    carrier := windowCarrier L c
    coframe := bandCoframe c vB vT
    exists_chart' := fun p hp => ?_
    isCompact' := hL.isCompact_windowCarrier_inter
    bottom' := ⟨1 / 4, by norm_num, fun t ht =>
      ⟨fun x => hL.mem_windowCarrier_iff_of_le x ht.le, fun i s => by
        rw [bandCoframe, if_pos (show ((L i s), t).2 < 1 / 4 from ht), hvB]⟩⟩
    top' := ⟨3 / 8, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => by
      have h : ¬ t < 1 / 4 := by linarith
      rw [bandCoframe, if_neg h, if_pos (show (5 / 8 : ℝ) < t by linarith), hvT]⟩⟩ }, rfl⟩
  · by_cases hout : c < |p.1 0| ∨ 3 / 5 < |p.1 1|
    · -- the cylinder over the link
      have hpL := (hL.mem_windowCarrier_iff_of_outside hout).1 hp
      obtain ⟨i, θ, hθ⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff L).1 hpL
      set U : Set ((EuclideanSpace ℝ (Fin 3)) × ℝ) := {q | c < |q.1 0| ∨ 3 / 5 < |q.1 1|}
      have hU : IsOpen U :=
        (isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).abs).union
          (isOpen_lt continuous_const
            ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs)
      set φ : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) × ℝ := fun q => (L i q.1, q.2) with hφdef
      have h0 := Knot.isPositiveChart_cylinderMap L (fun q => collarCoframe (vB q.1)) i
        isOpen_univ θ le_rfl fun τ _ s => by
          rw [hvB]
          exact Knot.wedge_collarCoframe_pos (L.deriv_ne_zero i s)
      have hφU : IsOpen (φ ⁻¹' U) := hU.preimage (L.contDiff_cylinderMap i).continuous
      have h1 := (h0.mono (V₁ := Set.Ioo (θ - Real.pi) (θ + Real.pi) ×ˢ Set.univ ∩ φ ⁻¹' U)
        Set.inter_subset_left ((isOpen_Ioo.prod isOpen_univ).inter hφU)).of_inter_eq
        (S' := windowCarrier L c) (c' := fun q => collarCoframe (vB q.1)) hU
        (by
          ext q
          constructor <;> rintro ⟨hq, hqU⟩
          · exact ⟨(hL.mem_windowCarrier_iff_of_outside hqU).2 hq, hqU⟩
          · exact ⟨(hL.mem_windowCarrier_iff_of_outside hqU).1 hq, hqU⟩)
        (fun q hq => hq.2) fun q hq => rfl
      refine ⟨_, φ, ⟨h1.isOpen, h1.contDiffOn, h1.injOn,
        fun V' hV' hV'o => h1.exists_isOpen_image hV' hV'o, fun q hq => ?_⟩, (θ, p.2),
        ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩, ?_⟩, ?_⟩
      · rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
        exact wedge_bandCoframe_pos_outside hL hL' hvB hvT hq.2
      · show (L i θ, p.2) ∈ U
        rw [hθ]
        exact hout
      · show (L i θ, p.2) = p
        rw [hθ]
    · -- the level surface
      rw [not_or, not_lt, not_lt] at hout
      have hp0 : |p.1 0| < 1 := hout.1.trans_lt hL.c_lt
      have hp1 : |p.1 1| < 1 := by linarith [hout.2]
      refine exists_isPositiveChart_levelSurface (contDiff_bandFun c)
        (U := {q | |q.1 0| < 1 ∧ |q.1 1| < 1})
        ((isOpen_lt ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).abs
          continuous_const).inter
          (isOpen_lt ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs
            continuous_const))
        (fun x hx => hL.mem_windowCarrier_iff_of_inside hx.1 hx.2) ?_ hp ⟨hp0, hp1⟩ ?_
      · intro Q hQ hH u w' s hs hor
        exact wedge_bandCoframe_pos_inside hL hL' hvB hvT (by simpa using hQ.1)
          (by simpa using hQ.2) hH hs hor
      · exact fderiv_bandFun_ne_zero hL.c_pos
          ((hL.mem_windowCarrier_iff_of_inside hp0 hp1).1 hp).2
  · rw [hL'.mem_carrier x]
    have hfun :
        bandFun c (saddlePlaneCoord (x, t)) = bandFun c (saddlePlaneCoord (x, (1 : ℝ))) := by
      show x 0 ^ 2 - c ^ 2 * bandLevel (x 1) t = x 0 ^ 2 - c ^ 2 * bandLevel (x 1) 1
      rw [bandLevel_of_ge _ (show (5 / 8 : ℝ) ≤ t by linarith), bandLevel_of_ge _ (by norm_num)]
    simp only [windowCarrier, Set.mem_ofPred_eq, hfun]

/-- The level of the band in the closed square. -/
theorem mem_windowCarrier_iff_of_mem_unitSquare (hL : IsBandWindow L c)
    {x : EuclideanSpace ℝ (Fin 3)} (t : ℝ)
    (h0 : |x 0| ≤ 1) (h1 : |x 1| ≤ 1) :
    (x, t) ∈ windowCarrier L c ↔ x 2 = 0 ∧ x 0 ^ 2 = c ^ 2 * bandLevel (x 1) t := by
  have hH : bandFun c (saddlePlaneCoord (x, t)) = 0 ↔ x 0 ^ 2 = c ^ 2 * bandLevel (x 1) t :=
    sub_eq_zero
  by_cases h : c < |x 0| ∨ 3 / 5 < |x 1|
  · rw [hL.mem_windowCarrier_iff_of_outside (p := (x, t)) h]
    constructor
    · intro hx
      obtain ⟨h2, hc'⟩ := hL.window x hx h0 (by linarith)
      refine ⟨h2, ?_⟩
      rw [bandLevel_of_le_sq (by nlinarith [sq_abs (x 1), h.resolve_left (not_lt.2 hc'.le)]),
        mul_one, ← hc', sq_abs]
    · rintro ⟨h2, hx⟩
      have hle := abs_le_of_bandFun_eq_zero (P := saddlePlaneCoord (x, t)) hL.c_pos (hH.2 hx)
      refine hL.mem x (by linarith) h2 (abs_eq_of_level_eq_one (P := saddlePlaneCoord (x, t))
        hL.c_pos (hH.2 hx) (bandLevel_of_le_sq (show 5 / 16 ≤ x 1 ^ 2 by
          nlinarith [sq_abs (x 1), h.resolve_left (not_lt.2 hle)]) t))
  · rw [not_or, not_lt, not_lt] at h
    rw [hL.mem_windowCarrier_iff_of_inside (p := (x, t)) (h.1.trans_lt hL.c_lt)
      (show |x 1| < 1 by linarith [h.2]), hH]

/-- Outside the vertical cylinder over the square the band does not move. -/
theorem mem_windowCarrier_iff_of_notMem_unitSquare (hL : IsBandWindow L c)
    {x : EuclideanSpace ℝ (Fin 3)} (t : ℝ)
    (h : ¬ (|x 0| ≤ 1 ∧ |x 1| ≤ 1)) : (x, t) ∈ windowCarrier L c ↔ x ∈ L.carrier := by
  refine hL.mem_windowCarrier_iff_of_outside (p := (x, t)) ?_
  rcases not_and_or.1 h with h | h
  · exact Or.inl (hL.c_lt.trans (not_le.1 h))
  · exact Or.inr ((by norm_num : (3 : ℝ) / 5 < 1).trans (not_le.1 h))

/-- **A band in a window is a saddle step.**  The window is placed in space by a diffeomorphism
that covers an affine bijection of the plane and is affine in the height. -/
theorem isSaddleStep (hL : IsBandWindow L c) (φ : (EuclideanSpace ℝ (Fin 3))
    ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ (EuclideanSpace ℝ (Fin 3)))
    {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {a z₀ : ℝ} (ha : a ≠ 0)
    (hproj : ∀ x, Diagram.vertProj (φ x) = e (Diagram.vertProj x))
    (hheight : ∀ x, φ x 2 = a * x 2 + z₀) {X Y : Σ P : Diagram.PD, P.Orientation}
    {F : Knot.Frame X} {G : Knot.Frame Y} {E : Knot.LinkCobordism F.link G.link}
    (hF : ∀ x, x ∈ F.link.carrier ↔ φ.symm x ∈ L.carrier)
    (hE : ∀ x t, (x, t) ∈ E.carrier ↔ (φ.symm x, t) ∈ windowCarrier L c)
    {s : Knot.MovieStep X Y} (hs : Knot.TracksStatic F G s) : Knot.IsSaddleStep F G E s := by
  have hcyl : ∀ x, x ∈ Knot.vertCylinder (e '' Knot.unitSquare) ↔
      |φ.symm x 0| ≤ 1 ∧ |φ.symm x 1| ≤ 1 := by
    intro x
    conv_lhs => rw [← φ.apply_symm_apply x]
    show Diagram.vertProj (φ (φ.symm x)) ∈ e '' Knot.unitSquare ↔ _
    rw [hproj, e.injective.mem_set_image, ← Knot.mem_vertCylinder_unitSquare_iff]
    rfl
  refine ⟨e, z₀, 1 / 2, fun q t => c ^ 2 * bandLevel q t, by norm_num, by norm_num,
    fun t _ x hx => ?_, fun t _ x hx => ?_, fun t _ q _ => ?_, Or.inl fun t _ => ⟨fun ht q _ => ?_,
    fun ht => ?_⟩, hs⟩
  · rw [hE, hF, hL.mem_windowCarrier_iff_of_notMem_unitSquare t fun h => hx ((hcyl x).2 h)]
  · rw [hE, hL.mem_windowCarrier_iff_of_mem_unitSquare t ((hcyl x).1 hx).1 ((hcyl x).1 hx).2]
    set y := φ.symm x
    have hxy : x = φ y := (φ.apply_symm_apply x).symm
    rw [hxy]
    refine and_congr ?_ ?_
    · rw [hheight]
      constructor <;> intro h
      · rw [h, mul_zero, zero_add]
      · exact (mul_eq_zero.1 (show a * y 2 = 0 by linarith)).resolve_left ha
    · constructor
      · exact fun h => ⟨Diagram.vertProj y, (hproj y).symm, by simpa [Diagram.vertProj] using h⟩
      · rintro ⟨z, hz, h⟩
        rw [hproj] at hz
        simpa [e.injective hz, Diagram.vertProj] using h
  · have h1 : c ^ 2 * bandLevel q t ≤ c ^ 2 := by
      nlinarith [bandLevel_le_one q t, sq_nonneg c]
    nlinarith [hL.c_pos, hL.c_lt]
  · exact mul_pos (pow_pos hL.c_pos 2) (bandLevel_pos ht)
  · obtain ⟨r, hr, hr4, hr'⟩ := exists_bandLevel_zeros ht
    refine ⟨-r, r, by linarith, by linarith, by linarith, fun q _ => ?_⟩
    have hc2 : (0 : ℝ) < c ^ 2 := pow_pos hL.c_pos 2
    rw [← (hr' q).1, ← (hr' q).2]
    exact ⟨smul_neg_iff_of_pos_left hc2, mul_eq_zero.trans (or_iff_right hc2.ne')⟩

end IsBandWindow

end FarFloer.HaydenSundberg

end
