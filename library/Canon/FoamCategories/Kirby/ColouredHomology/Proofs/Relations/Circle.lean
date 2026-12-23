/-
The value of the circle of a birth and a death.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.BallCharts
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Collar
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Cut
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.PictureSheets
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Replace
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Sphere
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Core

/-!
# A birth and then a death are twice the identity

The circle of a birth followed by a death is, beside the other parallels, the sheet of
`circleFn` in a pane, and this is isotopic to the round tube about the circle direction.  Cutting
the tube gives the pinched sphere, dotted at either of its tips, and with one dot it may be
taken out.

## Main results

* `FoamCat.KirbyColour.exists_circlePane`: a sheet in the box beside the other parallels.
* `FoamCat.KirbyColour.deathMap_comp_birthMap`: the circle is `2`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift levelFrames normalVec)

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {i : Fin n}
  {j : ℕ} {m : Fin n → ℕ}

/-- Zeros at heights below `21/4` and places below `8` are in the box. -/
theorem mem_box_of_bounds {G : Slice → ℝ} (hv : ∀ q, G q = 0 → |paneHeight q.1| < 21 / 4)
    (hu : ∀ q, G q = 0 → |pairPlace j q.2| < 8) {q : Slice} (hq : q ∈ paneSheet G) :
    lift q ∈ paneBox j (21 / 4) :=
  lift_mem_paneBox (by norm_num) (hv q hq.1) (hu q hq.1)

/-- **A sheet in the box beside the old parallels**: every equation with its zeros in the box
gives a diagram, with every turn of the field. -/
theorem exists_circlePane (hj : j ≤ m i) {G : Slice → ℝ} (hG : IsPaneSheet G)
    (hv : ∀ q, G q = 0 → |paneHeight q.1| < 21 / 4) (hu : ∀ q, G q = 0 → |pairPlace j q.2| < 8)
    (θ : ℝ) :
    ∃ D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      (∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q) ∧
        HasPane T i D.surface
          (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j))
          G (turnedField j θ G) := by
  obtain ⟨D, hb, hD⟩ := (isPlanar_circleRest hj).exists_diagram T two_pos
  have he : paneSheet (fun _ : Slice => (1 : ℝ)) = ∅ :=
    eq_empty_of_forall_notMem fun q hq => one_ne_zero hq.1
  have h0 : HasPane T i D.surface
      (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j))
      (fun _ => (1 : ℝ)) fun _ => normalVec := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hD.carrier_eq, paneCarrier, he, image_empty, image_empty, union_empty]
    · rw [hD.frames_eq, paneFrames, he]
      simp [levelFrames]
    · rw [hD.normal_eq, paneNormal, he, image_empty, union_empty]
  obtain ⟨D', hb', hD'⟩ := exists_replaced (h := 21 / 4) (N' := turnedField j θ G)
    (isPlanar_circleRest hj) (ι := id) injective_id D hb h0 hG
    (contDiff_turnedField j θ hG.contDiff) (isPaneField_turnedField j θ hG)
    (disjoint_circleRest hj) (by simp [paneCarrier, he])
    (fun q hq => .inl (mem_box_of_bounds hv hu hq)) fun q hw h => by
      exfalso
      rcases h with h | h
      · exact one_ne_zero h
      · have h1 := hv q h
        rw [abs_paneHeight_of_paneWindow hw] at h1
        norm_num at h1
  exact ⟨D', fun q => by rw [hb']; exact hb q, hD'⟩

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The circle is two.**  A birth and then the death of the same pair is twice the identity. -/
theorem deathMap_comp_birthMap (hA : A.IsKhRTwo) (hx : A.IsDot x)
    {m' : Fin n → ℕ} (hj : j ≤ m i) (hm : addPair m i = m') :
    deathMap A T hj hm ∘ₗ birthMap A T hj hm = (2 : k) • LinearMap.id := by
  subst hm
  have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hψ := isNeckChart_pinch j
  obtain ⟨θ, -, hins⟩ := exists_neckInsertions (T := T) (i := i) hψ
  -- the three pictures
  have hvC : ∀ q, paneFn j circleFn q = 0 → |paneHeight q.1| < 21 / 4 := fun q h =>
    abs_paneHeight_lt_of_circleMix hs0 (by rw [mixFn_zero]; exact h)
  have huC : ∀ q, paneFn j circleFn q = 0 → |pairPlace j q.2| < 8 := fun q h =>
    abs_pairPlace_lt_of_circleMix hs0 (by rw [mixFn_zero]; exact h)
  obtain ⟨D₁, hb₁, hD₁⟩ :=
    exists_circlePane (T := T) hj (isPaneSheet_circleFn j) hvC huC 0
  obtain ⟨D₂, hb₂, hD₂⟩ := exists_circlePane (T := T) hj (isPaneSheet_roundFn j)
    (fun q h => abs_paneHeight_lt_of_circleMix hs1 (by rw [mixFn_one]; exact h))
    (fun q h => abs_pairPlace_lt_of_circleMix hs1 (by rw [mixFn_one]; exact h)) θ
  obtain ⟨D₃, hb₃, hD₃⟩ := exists_circlePane (T := T) hj (isPaneSheet_pinchedFn j)
    (fun q h => abs_paneHeight_lt_of_pinchedFn h)
    (fun q h => abs_pairPlace_lt_of_pinchedFn h) θ
  rw [← totalMap_circle A T hj D₁ hb₁ (hasPane_circle_iff.2 hD₁)]
  -- the circle is isotopic to the round tube
  have hiso : D₁.IsIsotopicRel D₂ :=
    isIsotopicRel_of_stages (h := 21 / 4)
      (G := fun p => paneFn j (mixFn circleFn roundFn p.1) p.2)
      (isPlanar_circleRest hj) (ι := id) injective_id (by norm_num) (disjoint_circleRest hj)
      (disjoint_paneCarrier (G := fun _ => (1 : ℝ)) (disjoint_circleRest hj)
        (by simp [paneCarrier, paneSheet])
        fun q hq => .inl (mem_box_of_bounds hvC huC hq))
      (contDiff_paneFn_mixFn j contDiff_circleFn contDiff_roundFn)
      (by simp [mixFn_zero]) (by simp [mixFn_one])
      (fun s hs => isPaneSheet_circleMix j hs)
      (fun s hs q hq => .inl (mem_box_of_bounds
        (fun q h => abs_paneHeight_lt_of_circleMix hs h)
        (fun q h => abs_pairPlace_lt_of_circleMix hs h) hq))
      hD₁ hD₂ hb₁ hb₂
  rw [A.totalMap_eq_of_isIsotopicRel hiso]
  -- the cut
  have hr : levelRadius 2 0 ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨levelRadius_pos 2 0, levelRadius_two_zero.le⟩
  obtain ⟨W, M, O, hW, hM, hinW, hinM, htip⟩ :=
    hins D₂ D₃ _ hr (fun q _ => hb₂ q) (fun q _ => hb₃ q) hD₂ hD₃ (disjoint_circleRest hj)
  have htips : ∀ s, (O.ball none).toFun (Lasagna.TubeNeck.tipPoint s) ∈
      paneCarrier T i (paneFn j pinchedFn) := by
    intro s
    rw [htip]
    set y : EuclideanSpace ℝ (Fin 3) := !₂[Lasagna.TubeNeck.sideSign s * (3 / 10), 0, 0] with hy
    have h2 : ∀ a : ℝ, (![a, 0, 0] : Fin 3 → ℝ) 2 = 0 := fun _ => rfl
    have hn : ‖y‖ ≤ 1 := by
      rw [hy, EuclideanSpace.norm_eq, Real.sqrt_le_one]
      cases s <;> norm_num [Fin.sum_univ_three, Lasagna.TubeNeck.sideSign, h2]
    have hbox := (hψ.mem y (mem_ball_zero_iff.2 (by linarith))).1
    refine mem_image_of_mem _ (mem_image_of_mem _ ⟨(hψ.zero₀ y hn).2 ?_, ?_⟩)
    · cases s <;> norm_num [hy, discsModelFn, Lasagna.TubeNeck.sideSign, discDrop_tip, h2,
        show discDrop (-(3 / 10)) = 1 by rw [discDrop, smoothAbs_neg]; exact discDrop_tip]
    · exact paneWindow_nonneg_iff.2 (Ioo_subset_Icc_self hbox.1)
  have hdot : ∀ s, ∃ G, D₃.IsDottedOn G ∧
      (G.ball none).toFun 0 = (O.ball none).toFun (Lasagna.TubeNeck.tipPoint s) := fun s => by
    have hint := pinched_subset_interior T i j hr (fun q _ => hb₃ q) hD₃ (htips s)
    obtain ⟨G, hG, -, hc, -⟩ := D₃.exists_isDottedOn hint.1 hint.2 isOpen_univ (mem_univ _)
    exact ⟨G, hG, hc⟩
  choose G hG hGc using hdot
  rw [Lasagna.TubeNeck.totalMap_eq_add hA.hasUnlinkValues hx hW hM hinW hinM hG hGc]
  -- each dotted sphere leaves the old parallels
  obtain ⟨DR, hbR, hDR⟩ := (isPlanar_circleRest hj).exists_diagram T two_pos
  have hid : A.totalMap DR = LinearMap.id := by
    rw [(isPlanar_circleRest hj).map_eq A T two_pos DR hbR hDR, map_circleRest A T hj]
  have hone : ∀ s, A.dotMap (G s) x = LinearMap.id := fun s =>
    (dotMap_pinched T i hA hx j hr (fun q _ => hb₃ q) hD₃ (disjoint_circleRest hj)
      (fun q _ => hbR q) hDR (hG s) ((hGc s).symm ▸ htips s)).trans hid
  rw [hone, hone, two_smul]

end FoamCat.KirbyColour

end
