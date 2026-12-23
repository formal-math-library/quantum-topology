/-
Framed normal forms in two lanes of cells as holed balls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledBall
import Canon.Lemmas.DefectTQFT.Gray.Crossing.SoftAxis
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Columns
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Three

/-!
# Holed balls from frames

A framed normal form in two lanes of cells, each moved along the middle axis, is a holed ball:
its height, the middle coordinate of each lane and its level are made soft.

## Main results

* `DefectTQFT.Presentation.IsHoledBall.of_frame`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- The side of a lane is known by the nearest height between the lanes. -/
theorem lane_side_congr {v w : ℝ} (e : max 0 (min 3 v) = max 0 (min 3 w)) :
    (3 / 2 ≤ v ↔ 3 / 2 ≤ w) ∧ max 0 (min 1 (v - 2)) = max 0 (min 1 (w - 2)) ∧
      max 0 (min 1 v) = max 0 (min 1 w) := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {K K' : SurfaceWord A.data d e}
  {U W : StepSequence G K K'} {s : P.sphere X X' ⊗ P.sphere Y Y' ⟶ P.sphere U W}
  {p q : ℕ → ℝ → ℝ}

/-- A framed normal form in two lanes of cells moved along the middle axis, with known shares near
the two ends, is a holed ball. -/
theorem IsHoledBall.of_frame {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {k₀ k₁ N : ℝ}
    (hk₀ : 0 ≤ k₀) (hk₀' : k₀ + 1 ≤ N) (hk₁ : 0 ≤ 2 + k₁) (hk₁' : 2 + k₁ + 1 ≤ N)
    (hs : IsFrameNormal s (fun x => ((P.sphereChart U W).toHomeomorph x).1)
      (sphereMark glyph U W) F 0 ![3, N, 1]
      (laneCells (fun r => sphereCell glyph Y Y' (r - Pi.single 1 k₀))
        fun r => sphereCell glyph X X' (r - Pi.single 1 k₁))
      (lanePart ((fun r => r - Pi.single 1 k₀) ⁻¹' offCube)
        ((fun r => r - Pi.single 1 k₁) ⁻¹' offCube))
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + Pi.single 1 k₁)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 k₀))
    (hsh : ∃ ε > 0, ∀ r : Fin 3 → ℝ,
      (r 2 ≤ ε → cellShare X.gens.length (F r 1 - 2 - k₁) = p 1 ((1 - r 1) * U.gens.length) ∧
        cellShare Y.gens.length (F r 1 - k₀) = p 0 ((1 - r 1) * U.gens.length)) ∧
      (1 - ε ≤ r 2 → cellShare X'.gens.length (F r 1 - 2 - k₁) = q 1 ((1 - r 1) * W.gens.length) ∧
        cellShare Y'.gens.length (F r 1 - k₀) = q 0 ((1 - r 1) * W.gens.length))) :
    P.IsHoledBall s p q := by
  obtain ⟨hF, ⟨δ, hn⟩, hb⟩ := hs
  obtain ⟨ε, hε, hsh⟩ := hsh
  have pa : ∀ i, IsPiecewiseAffine fun r => F r i := hF.isPiecewiseAffine.apply
  have pc : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (u v w : W → ℝ),
      IsPiecewiseAffine u → IsPiecewiseAffine v → IsPiecewiseAffine w →
        IsPiecewiseAffine fun z => (![u z, v z, w z] : Fin 3 → ℝ) := fun u v w hu hv hw =>
    IsPiecewiseAffine.pi fun i => by fin_cases i <;> simpa
  have lo : ∀ i, F 0 i < 0 := fun i => by simpa using hF.zero_lt i
  have hi : ∀ i, (![3, N, 1] : Fin 3 → ℝ) i < F 1 i := hF.lt_one
  have hi0 : 3 < F 1 0 := hi 0
  have hi1 : N < F 1 1 := hi 1
  have hi2 : 1 < F 1 2 := hi 2
  have F1 : ∀ r : Fin 3 → ℝ, F r 1 = F ![0, r 1, r 2] 1 := fun r =>
    hF.toIsTriangular.apply_eq 1 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢
  have F2 : ∀ r : Fin 3 → ℝ, F r 2 = F ![0, 0, r 2] 2 := fun r =>
    hF.toIsTriangular.apply_eq 2 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢
  obtain ⟨h, ph, mh, h0, h1, hc, hex⟩ := exists_softAxis (N := 3)
    (d := min (-F 0 0) (F 1 0 - 3)) (τ := fun p : ℝ × ℝ × ℝ => F ![p.1, p.2.1, p.2.2] 0)
    (by norm_num) (lt_min (by linarith [lo 0]) (by linarith))
    ((pa 0).comp (pc _ _ _ IsPiecewiseAffine.fst
      (IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd)
      (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd)))
    (fun w x x' hx => (hF.toIsTriangular.lt_iff 0 _ _ fun j hj => by
      fin_cases j <;> simp at hj ⊢).2 (by simpa using hx))
    (fun w => by
      rw [hF.apply_zero ![0, w.1, w.2] 0 rfl]
      linarith [min_le_left (-F 0 0) (F 1 0 - 3)])
    (fun w => by
      rw [hF.apply_one ![1, w.1, w.2] 0 rfl]
      linarith [min_le_right (-F 0 0) (F 1 0 - 3)])
  have clock : ∀ o : ℝ, 0 ≤ o → o + 1 ≤ N → ∃ E : ℝ × ℝ → ℝ, IsPiecewiseAffine E ∧
      (∀ z, StrictMono fun y => E (y, z)) ∧ (∀ z, ∀ y ≤ 0, E (y, z) = y - 1 / 2) ∧
      (∀ z y, 1 ≤ y → E (y, z) = y + (1 - 1 / 2)) ∧
      (∀ z y, max 0 (min 1 (E (y, z))) = max 0 (min 1 (F ![0, y, z] 1 - o))) ∧
      ∀ z y, F ![0, y, z] 1 - o ∈ Icc (0 : ℝ) 1 → E (y, z) = F ![0, y, z] 1 - o := fun o ho ho' =>
    exists_softAxis (N := 1) (d := min (-F 0 1) (F 1 1 - N))
      (τ := fun p : ℝ × ℝ => F ![0, p.1, p.2] 1 - o) zero_le_one
      (lt_min (by linarith [lo 1]) (by linarith))
      (((pa 1).comp (pc _ _ _ (IsPiecewiseAffine.const 0) IsPiecewiseAffine.fst
        IsPiecewiseAffine.snd)).sub (IsPiecewiseAffine.const o))
      (fun z y y' hy => sub_lt_sub_right ((hF.toIsTriangular.lt_iff 1 _ _ fun j hj => by
        fin_cases j <;> simp at hj ⊢).2 (by simpa using hy)) o)
      (fun z => by
        rw [hF.apply_zero ![0, 0, z] 1 rfl]
        linarith [min_le_left (-F 0 1) (F 1 1 - N)])
      (fun z => by
        rw [hF.apply_one ![0, 1, z] 1 rfl]
        linarith [min_le_right (-F 0 1) (F 1 1 - N)])
  obtain ⟨E₀, pE₀, mE₀, a0, a1, ac, aex⟩ := clock k₀ hk₀ hk₀'
  obtain ⟨E₁, pE₁, mE₁, b0, b1, bc, bex⟩ := clock (2 + k₁) hk₁ hk₁'
  obtain ⟨L, pL, mL, L0, L1, Lc, Lex⟩ := exists_softAxis (N := 1)
    (d := min (-F 0 2) (F 1 2 - 1)) (τ := fun p : ℝ × ℝ => F ![0, 0, p.1] 2) zero_le_one
    (lt_min (by linarith [lo 2]) (by linarith))
    ((pa 2).comp (pc _ _ _ (IsPiecewiseAffine.const 0) (IsPiecewiseAffine.const 0)
      IsPiecewiseAffine.fst))
    (fun _ z z' hz => (hF.toIsTriangular.lt_iff 2 _ _ fun j hj => by
      fin_cases j <;> simp at hj ⊢).2 (by simpa using hz))
    (fun _ => by
      rw [hF.apply_zero ![0, 0, 0] 2 rfl]
      linarith [min_le_left (-F 0 2) (F 1 2 - 1)])
    (fun _ => by
      rw [hF.apply_one ![0, 0, 1] 2 rfl]
      linarith [min_le_right (-F 0 2) (F 1 2 - 1)])
  set E : ℕ → ℝ × ℝ → ℝ := fun l => if l = 0 then E₀ else E₁ with hE
  set k : ℝ → ℝ := fun z => L (z, 0) with hk
  have hE₀ : E 0 = E₀ := if_pos rfl
  have hE₁ : E 1 = E₁ := if_neg one_ne_zero
  have hframe : IsHoledFrame h E k :=
    { height := ph
      height_mono := fun y z => mh (y, z)
      height_le := fun y z x hx => h0 (y, z) x hx
      height_ge := fun y z x hx => by rw [h1 (y, z) x hx]; norm_num
      clock := fun l _ => by simp only [hE]; split_ifs <;> assumption
      clock_mono := fun l _ => by simp only [hE]; split_ifs <;> assumption
      clock_le := fun l _ => by simp only [hE]; split_ifs <;> assumption
      clock_ge := fun l _ z y hy => by
        simp only [hE]; split_ifs <;> [rw [a1 z y hy]; rw [b1 z y hy]] <;> norm_num
      level := pL.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 0))
      level_mono := mL 0
      level_le := L0 0
      level_ge := fun z hz => by simp only [hk]; rw [L1 0 z hz]; norm_num }
  -- what the soft coordinates see
  have Fr : ∀ r : Fin 3 → ℝ, F ![r 0, r 1, r 2] = F r := fun r =>
    congrArg F (funext fun i => by fin_cases i <;> rfl)
  have seen : ∀ r : Fin 3 → ℝ, (3 / 2 ≤ h (r 0, r 1, r 2) ↔ 3 / 2 ≤ F r 0) ∧
      cubeClamp (holedPoint h E k r - laneCorner) = (if 3 / 2 ≤ F r 0
        then cubeClamp (F r - laneCorner - Pi.single 1 k₁)
        else cubeClamp (holedPoint h E k r - laneCorner)) ∧
      cubeClamp (holedPoint h E k r) = (if 3 / 2 ≤ F r 0
        then cubeClamp (holedPoint h E k r) else cubeClamp (F r - Pi.single 1 k₀)) := fun r => by
    have eh := hc (r 1, r 2) (r 0)
    simp only [Fr] at eh
    obtain ⟨side, e₂, e₀⟩ := lane_side_congr eh
    have ek := Lc 0 (r 2)
    rw [← F2 r] at ek
    have ec₀ := ac (r 2) (r 1)
    have ec₁ := bc (r 2) (r 1)
    rw [← F1 r] at ec₀ ec₁
    refine ⟨side, ?_, ?_⟩ <;> split_ifs with hh <;> try rfl
    · funext i
      fin_cases i <;> simp only [cubeClamp, holedPoint, laneCorner, Pi.sub_apply, Pi.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, side.2 hh, hE₁]
      · exact e₂
      · rw [add_sub_cancel_right, sub_sub]; exact ec₁
      · exact ek
    · funext i
      fin_cases i <;> simp only [cubeClamp, holedPoint, Pi.sub_apply, Pi.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, mt side.1 hh, hE₀]
      · exact e₀
      · exact ec₀
      · exact ek
  have off : ∀ v w : Fin 3 → ℝ, cubeClamp v = cubeClamp w → (v ∈ offCube ↔ w ∈ offCube) :=
    fun v w e => by rw [← cubeClamp_mem_offCube v, e, cubeClamp_mem_offCube]
  have marks : ∀ r, holedMovie glyph X X' Y Y' h E k r =
      laneCells (fun r => sphereCell glyph Y Y' (r - Pi.single 1 k₀))
        (fun r => sphereCell glyph X X' (r - Pi.single 1 k₁)) (F r) := fun r => by
    obtain ⟨side, e₁, e₀⟩ := seen r
    rw [holedMovie_eq_laneCells]
    have hp : holedPoint h E k r 0 = h (r 0, r 1, r 2) := rfl
    simp only [laneCells, hp]
    by_cases hh : 3 / 2 ≤ F r 0
    · rw [if_pos hh] at e₁
      rw [if_pos hh, if_pos (side.2 hh), ← sphereCell_clamp, e₁, sphereCell_clamp]
    · rw [if_neg hh] at e₀
      rw [if_neg hh, if_neg (mt side.1 hh), ← sphereCell_clamp, e₀, sphereCell_clamp]
  have part : {r : Fin 3 → ℝ | (∀ i, r i ∈ Icc (0 : ℝ) 1) ∧
      F r ∈ lanePart ((fun r => r - Pi.single 1 k₀) ⁻¹' offCube)
        ((fun r => r - Pi.single 1 k₁) ⁻¹' offCube)} = holedPart h E k := by
    ext r
    refine and_congr_right' ?_
    obtain ⟨side, e₁, e₀⟩ := seen r
    have hp : holedPoint h E k r 0 = h (r 0, r 1, r 2) := rfl
    simp only [lanePart, mem_ofPred_eq, mem_preimage, hp, ← not_le, side]
    by_cases hh : 3 / 2 ≤ F r 0
    · rw [if_pos hh] at e₁
      simp [hh, off _ _ e₁]
    · rw [if_neg hh] at e₀
      simp [hh, off _ _ e₀]
  rw [part] at hn
  obtain ⟨ε', hε', hε'ε, hklo, hkhi⟩ : ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ k ε' ≤ 0 ∧ 1 ≤ k (1 - ε') := by
    have h₀ : ∀ᶠ z in nhds (0 : ℝ), k z < 0 := hframe.level.continuous.continuousAt.eventually
      (gt_mem_nhds (by rw [hframe.level_le 0 le_rfl]; norm_num))
    have h₁ : ∀ᶠ z in nhds (0 : ℝ), 1 < k (1 - z) :=
      (hframe.level.continuous.comp (by fun_prop : Continuous fun z : ℝ => 1 - z)).continuousAt
        |>.eventually (lt_mem_nhds (by simp [hframe.level_ge 1 le_rfl]))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (h₀.and h₁)
    refine ⟨min ε (η / 2), lt_min hε (half_pos hη), min_le_left _ _, ?_⟩
    have := @hball (min ε (η / 2)) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (lt_min hε (half_pos hη))]
      linarith [min_le_right ε (η / 2)])
    exact ⟨this.1.le, this.2.le⟩
  refine ⟨δ, h, E, k, _, ε', hframe, hn.congr_picture fun r _ => marks r, fun z => ?_,
    fun r hr => (marks r).trans (hb hr), hε', ⟨hklo, hkhi⟩, fun l hl y z => ?_⟩
  · -- the places are exact
    set r := F.symm (tensorPlace
      (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + Pi.single 1 k₁)
      (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 k₀) z) with hr
    have hFr := F.apply_symm_apply (tensorPlace
      (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + Pi.single 1 k₁)
      (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 k₀) z)
    rw [← hr] at hFr
    rcases exists_tensor_point _ _ z with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [tensorPlace_left u z hu] at hFr ⊢
      have hm := ((P.sphereChart X X').toHomeomorph u).2.1
      set v := ((P.sphereChart X X').toHomeomorph u).1
      have h₀ := congrFun hFr 0
      have h₁ := congrFun hFr 1
      have h₂ := congrFun hFr 2
      simp only [laneCorner, Pi.add_apply, Pi.single_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceEq, if_true, if_false, add_zero] at h₀ h₁ h₂
      have eh : h (r 0, r 1, r 2) = v 0 + 2 := by
        rw [hex (r 1, r 2) (r 0) (by
          simp only [Fr, h₀]; exact ⟨by linarith [(hm 0).1], by linarith [(hm 0).2]⟩)]
        simp only [Fr, h₀]
      have eE : E₁ (r 1, r 2) = v 1 := by
        rw [bex (r 2) (r 1) (by rw [← F1, h₁]; constructor <;> linarith [(hm 1).1, (hm 1).2]),
          ← F1, h₁]
        ring
      have ek : k (r 2) = v 2 := by
        simp only [hk]
        rw [Lex 0 (r 2) (by rw [← F2, h₂]; exact hm 2), ← F2, h₂]
      funext i
      fin_cases i <;>
        simp [holedPoint, laneCorner, eh, ek, hE₁, eE, show 3 / 2 ≤ v 0 + 2 by linarith [(hm 0).1]]
    · rw [tensorPlace_right u z hu] at hFr ⊢
      have hm := ((P.sphereChart Y Y').toHomeomorph u).2.1
      set v := ((P.sphereChart Y Y').toHomeomorph u).1
      have h₀ := congrFun hFr 0
      have h₁ := congrFun hFr 1
      have h₂ := congrFun hFr 2
      simp only [Pi.add_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false,
        add_zero] at h₀ h₁ h₂
      have eh : h (r 0, r 1, r 2) = v 0 := by
        rw [hex (r 1, r 2) (r 0) (by
          simp only [Fr, h₀]; exact ⟨(hm 0).1, by linarith [(hm 0).2]⟩)]
        simp only [Fr, h₀]
      have eE : E₀ (r 1, r 2) = v 1 := by
        rw [aex (r 2) (r 1) (by rw [← F1, h₁]; constructor <;> linarith [(hm 1).1, (hm 1).2]),
          ← F1, h₁]
        ring
      have ek : k (r 2) = v 2 := by
        simp only [hk]
        rw [Lex 0 (r 2) (by rw [← F2, h₂]; exact hm 2), ← F2, h₂]
      funext i
      fin_cases i <;>
        simp [holedPoint, eh, ek, hE₀, eE, show ¬ 3 / 2 ≤ v 0 by linarith [(hm 0).2]]
  · have clamped : ∀ (m : ℕ) {u v : ℝ}, max 0 (min 1 u) = max 0 (min 1 v) →
        cellShare m u = cellShare m v := fun m u v e => by
      rw [cellShare, cellShare, ← stepShare_clamp, e, stepShare_clamp]
    obtain ⟨s₁, s₂⟩ := hsh ![0, y, z]
    simp only [Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, sub_sub] at s₁ s₂
    have g₀ := ac z y
    have g₁ := bc z y
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
    · exact ⟨fun hz => by
        rw [hE₀, show laneLength X Y 0 = Y.gens.length from if_pos rfl, clamped _ g₀]
        exact (s₁ (hz.trans hε'ε)).2,
        fun hz => by
        rw [hE₀, show laneLength X' Y' 0 = Y'.gens.length from if_pos rfl, clamped _ g₀]
        exact (s₂ (by linarith)).2⟩
    · exact ⟨fun hz => by
        rw [hE₁, show laneLength X Y 1 = X.gens.length from if_neg one_ne_zero, clamped _ g₁]
        exact (s₁ (hz.trans hε'ε)).1,
        fun hz => by
        rw [hE₁, show laneLength X' Y' 1 = X'.gens.length from if_neg one_ne_zero, clamped _ g₁]
        exact (s₂ (by linarith)).1⟩

end Presentation

end DefectTQFT

end
