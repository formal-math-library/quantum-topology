/-
Movies with holes above and below movies of two lanes.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledMovie
import Canon.Lemmas.DefectTQFT.Gray.Crossing.SoftAxis
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StackNormal

/-!
# Movies with holes above and below movies of lanes

A movie with holes and a movie of the two lanes of one of its ends, at the levels of the two
quarters, are shown by a single movie with holes. Heights and clocks are blended between the two,
where only shares are seen, and the holes are the holes of the first at the level of its quarter.

## Main results

* `DefectTQFT.IsHoledFrame.exists_blendFrame`.
* `DefectTQFT.IsHoledFrame.exists_stackAbove`, `DefectTQFT.IsHoledFrame.exists_stackBelow`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X X' U : StepSequence G f f'} {Y Y' W : StepSequence G g g'}
  {h h₁ h₂ : ℝ × ℝ × ℝ → ℝ} {E E₁ σ₂ : ℕ → ℝ × ℝ → ℝ} {k k₁ : ℝ → ℝ}

/-- A movie with holes sees of its level only the nearest value in the unit interval. -/
theorem holedMovie_congr_level {q q' : Fin 3 → ℝ}
    (eh : h (q 0, q 1, q 2) = h₁ (q' 0, q' 1, q' 2))
    (eE : ∀ l ≤ 1, E l (q 1, q 2) = E₁ l (q' 1, q' 2))
    (ek : max 0 (min 1 (k (q 2))) = max 0 (min 1 (k₁ (q' 2)))) :
    holedMovie glyph X X' Y Y' h E k q = holedMovie glyph X X' Y Y' h₁ E₁ k₁ q' := by
  have key : ∀ l x v, holedCells glyph X X' Y Y' l ![x, v, k (q 2)] =
      holedCells glyph X X' Y Y' l ![x, v, k₁ (q' 2)] := fun l x v => by
    have e : cubeClamp ![x, v, k (q 2)] = cubeClamp ![x, v, k₁ (q' 2)] := funext fun i => by
      fin_cases i <;> simp [cubeClamp, ek]
    unfold holedCells
    split_ifs <;> simp only [sphereCell, e]
  simp only [holedMovie, laneMark_succ, laneMark_zero, eh, key, eE 0 zero_le_one, eE 1 le_rfl]

namespace IsHoledFrame

variable (F : IsHoledFrame h₁ E₁ k₁)
include F

/-- A frame with holes read at the quarter from `r` and a frame of lanes at that from `r'` are
blended by the weight `t`, which is zero on the quarter of the holes. -/
theorem exists_blendFrame (F₂ : IsLaneFrame U W h₂ σ₂) {r r' : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3 / 4)
    {t : ℝ → ℝ} (ht : IsPiecewiseAffine t) (ht₀ : ∀ z ∈ Icc r (r + 1 / 4), t z = 0) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ), IsHoledFrame h E k ∧
      holedPart h E k =
        piercedCube (levelPoint r '' ({q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ holedPart h₁ E₁ k₁)) ∧
      (∀ q, k₁ (q 2) ∈ Icc (0 : ℝ) 1 →
        holedPoint h E k (levelPoint r q) = holedPoint h₁ E₁ k₁ q) ∧
      (∀ z, max 0 (min 1 (k z)) = max 0 (min 1 (k₁ (holeLevel r z)))) ∧
      (∀ x y z, h (x, y, z) ∈ uIcc (h₁ (x, y, holeLevel r z)) (h₂ (x, y, holeLevel r' z)) ∧
        (t z = 0 → h (x, y, z) = h₁ (x, y, holeLevel r z)) ∧
        (t z = 1 → h (x, y, z) = h₂ (x, y, holeLevel r' z))) ∧
      ∀ l ≤ 1, ∀ y z, (t z = 0 → E l (y, z) = E₁ l (y, holeLevel r z)) ∧
        (t z = 1 → cellShare (laneLength U W l) (E l (y, z)) =
          stepShare (laneLength U W l) (σ₂ l (y, holeLevel r' z))) ∧
        (cellShare (laneLength U W l) (E₁ l (y, holeLevel r z)) =
            stepShare (laneLength U W l) (σ₂ l (y, holeLevel r' z)) →
          cellShare (laneLength U W l) (E l (y, z)) =
            cellShare (laneLength U W l) (E₁ l (y, holeLevel r z))) := by
  -- the level
  have k₁0 : k₁ 0 = -(1 / 2) := by simpa using F.level_le 0 le_rfl
  have k₁1 : k₁ 1 = 3 / 2 := (F.level_ge 1 le_rfl).trans (by norm_num)
  have k₁in : ∀ u, k₁ u ∈ Icc (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨F.level_mono.lt_iff_lt.1 (by linarith [hu.1]), F.level_mono.lt_iff_lt.1 (by linarith [hu.2])⟩
  obtain ⟨τ, pτ, mτ, loτ, hiτ, clτ, exτ⟩ := exists_softAxis (W := ℝ)
    (τ := fun p => k₁ (4 * (p.1 - r))) (N := 1) (d := 1 / 2) zero_le_one (by norm_num)
    (F.level.comp ((IsPiecewiseAffine.fst.sub (IsPiecewiseAffine.const r)).const_mul 4))
    (fun _ z z' e => F.level_mono (by linarith))
    (fun _ => by
      show k₁ _ ≤ _
      rw [← k₁0]
      exact F.level_mono.monotone (by linarith))
    (fun _ => by
      show _ ≤ k₁ _
      rw [show (1 : ℝ) + 1 / 2 = k₁ 1 by rw [k₁1]; norm_num]
      exact F.level_mono.monotone (by linarith))
  set k : ℝ → ℝ := fun z => τ (z, 0)
  have kcl : ∀ z, max 0 (min 1 (k z)) = max 0 (min 1 (k₁ (holeLevel r z))) := fun z => by
    rw [show max 0 (min 1 (k z)) = _ from clτ 0 z]
    show max 0 (min 1 (k₁ (4 * (z - r)))) = _
    rcases le_total (4 * (z - r)) 0 with hz | hz
    · have := F.level_mono.monotone hz
      rw [show holeLevel r z = 0 by simp only [holeLevel]; grind, k₁0]
      grind
    rcases le_total 1 (4 * (z - r)) with hz' | hz'
    · have := F.level_mono.monotone hz'
      rw [show holeLevel r z = 1 by simp only [holeLevel]; grind, k₁1]
      grind
    · rw [show holeLevel r z = 4 * (z - r) by simp only [holeLevel]; grind]
  -- the clocks of the lanes
  have hE₂ : ∀ l, ∃ τ₂ : ℝ × ℝ → ℝ, l ≤ 1 → IsPiecewiseAffine τ₂ ∧
      (∀ z, StrictMono fun y => τ₂ (y, z)) ∧ (∀ z, ∀ y ≤ 0, τ₂ (y, z) = y - 1 / 2) ∧
      (∀ z y, 1 ≤ y → τ₂ (y, z) = y + 1 / 2) ∧
      ∀ y z, cellShare (laneLength U W l) (τ₂ (y, z)) =
        stepShare (laneLength U W l) (σ₂ l (y, z)) := fun l => by
    by_cases hl : l ≤ 1
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hl⟩
    set m := laneLength U W l
    have key : ∃ τ₀ : ℝ × ℝ → ℝ, IsPiecewiseAffine τ₀ ∧ (∀ z, StrictMono fun y => τ₀ (y, z)) ∧
        (∀ z, τ₀ (0, z) ≤ -(1 / (8 * ((m : ℝ) + 1)))) ∧
        (∀ z, 1 + 1 / (8 * ((m : ℝ) + 1)) ≤ τ₀ (1, z)) ∧
        ∀ y z, cellShare m (τ₀ (y, z)) = stepShare m (σ₂ l (y, z)) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · refine ⟨fun p => p.1 * 2 - 1 / 2,
          (IsPiecewiseAffine.fst.mul_const 2).sub (IsPiecewiseAffine.const _),
          fun z y y' e => by show y * 2 - 1 / 2 < y' * 2 - 1 / 2; linarith,
          fun z => by norm_num [hm], fun z => by norm_num [hm], fun y z => ?_⟩
        simp only [hm, cellShare, stepShare_zero]
      · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
        refine ⟨fun p => 1 - σ₂ l p * (m : ℝ)⁻¹,
          (IsPiecewiseAffine.const 1).sub ((F₂.time l hl).mul_const _),
          fun z y y' e => sub_lt_sub_left
            (mul_lt_mul_of_pos_right (F₂.time_anti l hl z e) (inv_pos.2 hm')) 1,
          fun z => ?_, fun z => ?_, fun y z => ?_⟩
        · have : (m : ℝ) + 1 / 8 ≤ σ₂ l (0, z) := F₂.time_zero l hl z
          have h8 : 1 / (8 * ((m : ℝ) + 1)) ≤ 1 / 8 * (m : ℝ)⁻¹ := by
            rw [← one_div_mul_one_div, ← one_div (m : ℝ)]
            gcongr
            linarith
          have := mul_le_mul_of_nonneg_right this (inv_pos.2 hm').le
          rw [add_mul, mul_inv_cancel₀ hm'.ne'] at this
          linarith
        · have : σ₂ l (1, z) ≤ -(1 / 8) := F₂.time_one l hl z
          have h8 : 1 / (8 * ((m : ℝ) + 1)) ≤ 1 / 8 * (m : ℝ)⁻¹ := by
            rw [← one_div_mul_one_div, ← one_div (m : ℝ)]
            gcongr
            linarith
          have := mul_le_mul_of_nonneg_right this (inv_pos.2 hm').le
          linarith
        · simp only [cellShare, sub_sub_cancel, inv_mul_cancel_right₀ hm'.ne']
    obtain ⟨τ₀, p₀, m₀, lo₀, hi₀, sh₀⟩ := key
    obtain ⟨τ₂, p₂, m₂, lo₂, hi₂, cl₂, -⟩ :=
      exists_softAxis zero_le_one (by positivity) p₀ m₀ lo₀ hi₀
    exact ⟨τ₂, fun _ => ⟨p₂, m₂, lo₂, fun z y hy => (hi₂ z y hy).trans (by norm_num),
      fun y z => by
        rw [← sh₀, cellShare, cellShare, ← stepShare_clamp, cl₂, stepShare_clamp]⟩⟩
  choose E₂ hE₂ using hE₂
  have hg : ∀ v, IsPiecewiseAffine (holeLevel v) := fun v =>
    (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min
      ((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const v)).mul_const 4))
  have pz : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => p.2.2 :=
    IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd
  have py : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => p.2.1 :=
    IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd
  set h : ℝ × ℝ × ℝ → ℝ := fun p => blend 4 (t p.2.2) (h₁ (p.1, p.2.1, holeLevel r p.2.2))
    (h₂ (p.1, p.2.1, holeLevel r' p.2.2))
  set E : ℕ → ℝ × ℝ → ℝ := fun l w => blend 2 (t w.2) (E₁ l (w.1, holeLevel r w.2))
    (E₂ l (w.1, holeLevel r' w.2))
  have hgap : ∀ x y w w', |h₁ (x, y, w) - h₂ (x, y, w')| ≤ 4 := fun x y w w' => by
    have := abs_sub_le_of_eq_outside zero_le_one (f := fun x => h₁ (x, y, w))
      (g := fun x => h₂ (x, y, w')) (F.height_mono y w).monotone (F₂.height_mono y w').monotone
      (fun x hx => by rw [F.height_le y w x hx, F₂.height_le y w' x hx])
      (fun x hx => by rw [F.height_ge y w x hx, F₂.height_ge y w' x hx]) x
    norm_num [F.height_le y w 0 le_rfl, F.height_ge y w 1 le_rfl] at this ⊢
    exact this
  have Egap : ∀ l ≤ 1, ∀ y w w', |E₁ l (y, w) - E₂ l (y, w')| ≤ 2 := fun l hl y w w' => by
    obtain ⟨-, m₂, lo₂, hi₂, -⟩ := hE₂ l hl
    have := abs_sub_le_of_eq_outside zero_le_one (f := fun y => E₁ l (y, w))
      (g := fun y => E₂ l (y, w')) (F.clock_mono l hl w).monotone (m₂ w').monotone
      (fun y hy => by rw [F.clock_le l hl w y hy, lo₂ w' y hy])
      (fun y hy => by rw [F.clock_ge l hl w y hy, hi₂ w' y hy]) y
    norm_num [F.clock_le l hl w 0 le_rfl, F.clock_ge l hl w 1 le_rfl] at this ⊢
    exact this
  have hF : IsHoledFrame h E k :=
    { height := IsPiecewiseAffine.blend 4 (ht.comp pz)
        (F.height.comp (IsPiecewiseAffine.fst.prodMk (py.prodMk ((hg r).comp pz))))
        (F₂.height.comp (IsPiecewiseAffine.fst.prodMk (py.prodMk ((hg r').comp pz))))
      height_mono := fun y z => blend_strictMono (f := fun x => h₁ (x, y, holeLevel r z))
        (g := fun x => h₂ (x, y, holeLevel r' z)) 4 (t z) (F.height_mono _ _) (F₂.height_mono _ _)
      height_le := fun y z x hx => by
        simp only [h, F.height_le _ _ x hx, F₂.height_le _ _ x hx, blend_self]
      height_ge := fun y z x hx => by
        simp only [h, F.height_ge _ _ x hx, F₂.height_ge _ _ x hx, blend_self]
      clock := fun l hl => IsPiecewiseAffine.blend 2 (ht.comp IsPiecewiseAffine.snd)
        ((F.clock l hl).comp (IsPiecewiseAffine.fst.prodMk ((hg r).comp IsPiecewiseAffine.snd)))
        ((hE₂ l hl).1.comp (IsPiecewiseAffine.fst.prodMk ((hg r').comp IsPiecewiseAffine.snd)))
      clock_mono := fun l hl z => blend_strictMono (f := fun y => E₁ l (y, holeLevel r z))
        (g := fun y => E₂ l (y, holeLevel r' z)) 2 (t z) (F.clock_mono l hl _) ((hE₂ l hl).2.1 _)
      clock_le := fun l hl z y hy => by
        simp only [E, F.clock_le l hl _ y hy, (hE₂ l hl).2.2.1 _ y hy, blend_self]
      clock_ge := fun l hl z y hy => by
        simp only [E, F.clock_ge l hl _ y hy, (hE₂ l hl).2.2.2.1 _ y hy, blend_self]
      level := pτ.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 0))
      level_mono := mτ 0
      level_le := loτ 0
      level_ge := fun z hz => (hiτ 0 z hz).trans (by norm_num) }
  have point : ∀ q, k₁ (q 2) ∈ Icc (0 : ℝ) 1 →
      holedPoint h E k (levelPoint r q) = holedPoint h₁ E₁ k₁ q := fun q hq => by
    obtain ⟨hq₀, hq₁⟩ := k₁in _ hq
    have el : holeLevel r (r + q 2 / 4) = q 2 := by simp only [holeLevel]; grind
    have et : t (r + q 2 / 4) = 0 := ht₀ _ ⟨by linarith, by linarith⟩
    have e4 : 4 * (r + q 2 / 4 - r) = q 2 := by ring
    have ek : k (r + q 2 / 4) = k₁ (q 2) := (exτ 0 _ (by
      show k₁ _ ∈ Icc (0 : ℝ) 1
      rw [e4]; exact hq)).trans (congrArg k₁ e4)
    simp [holedPoint, levelPoint, h, E, el, et, ek, blend_zero (hgap _ _ _ _),
      blend_zero (Egap 0 zero_le_one _ _ _), blend_zero (Egap 1 le_rfl _ _ _)]
  have lev : ∀ {h E k} {q : Fin 3 → ℝ}, holedPoint h E k q ∉ lanePart offCube offCube →
      k (q 2) ∈ Ioo (0 : ℝ) 1 := fun hq => by
    by_contra hn
    refine hq (holedPoint_mem_of_level ?_)
    simp only [mem_Ioo, not_and, not_lt] at hn
    exact (le_or_gt _ _).imp id hn
  refine ⟨h, E, k, hF, ?_, point, kcl,
    fun x y z => ⟨blend_mem_uIcc _ _ _ _,
      fun e => by simp [h, e, blend_zero (hgap _ _ _ _)],
      fun e => by simp [h, e, blend_one]⟩,
    fun l hl y z => ⟨fun e => by simp [E, e, blend_zero (Egap l hl _ _ _)],
      fun e => by simp [E, e, blend_one, (hE₂ l hl).2.2.2.2], fun e => ?_⟩⟩
  · ext q
    simp only [holedPart, piercedCube, mem_sdiff, mem_ofPred_eq, mem_image, not_exists, not_and]
    refine and_congr_right fun hq => ⟨?_, fun hn => ?_⟩
    · rintro hm p ⟨hp, hp'⟩ rfl
      have hp'' := hp' hp
      exact hp'' (point p (Ioo_subset_Icc_self (lev hp'')) ▸ hm)
    · by_contra hm
      have hk := lev hm
      have e := kcl (q 2)
      rw [min_eq_right hk.2.le, max_eq_right hk.1.le] at e
      have hin : k₁ (holeLevel r (q 2)) ∈ Icc (0 : ℝ) 1 := by grind
      obtain ⟨h₀, h₁'⟩ := k₁in _ hin
      set p : Fin 3 → ℝ := ![q 0, q 1, holeLevel r (q 2)] with hp
      have hpq : levelPoint r p = q := funext fun i => by
        fin_cases i <;> simp [levelPoint, hp]
        simp only [holeLevel] at h₀ h₁' ⊢
        grind
      refine hn p ⟨fun i => ?_, fun _ hp' => hm ?_⟩ hpq
      · fin_cases i <;> simp [hp, h₀.le, h₁'.le]
        exacts [hq 0, hq 1]
      · rw [← hpq, point p (by simpa [hp] using hin)]
        exact hp'
  · obtain ⟨-, -, -, -, sh₂⟩ := hE₂ l hl
    refine stepShare_eq_of_mem (e.trans (sh₂ y _).symm) ?_
    exact Antitone.image_uIcc_subset (f := fun v => (1 - v) * (laneLength U W l : ℝ))
      (fun v v' hv => mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      ⟨_, blend_mem_uIcc 2 (t z) _ _, rfl⟩

variable (glyph) in
/-- A movie with holes below a movie of the lanes of its upper sequences is a movie with holes. -/
theorem exists_stackAbove (hglyph : glyph.IsLineOrTurn) (F₂ : IsLaneFrame X' Y' h₂ σ₂)
    (esh : ∀ l ≤ 1, ∀ y, cellShare (laneLength X' Y' l) (E₁ l (y, 1)) =
      stepShare (laneLength X' Y' l) (σ₂ l (y, 0)))
    (e : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x, holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![x, y, 1] =
      laneMovie glyph X' Y' h₂ σ₂ ![x, y, 0]) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ), IsHoledFrame h E k ∧
      (∀ q : Fin 3 → ℝ, q 1 ∈ Icc (0 : ℝ) 1 → holedMovie glyph X X' Y Y' h E k q = if q 2 ≤ 1 / 2
        then holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![q 0, q 1, holeLevel (1 / 8) (q 2)]
        else laneMovie glyph X' Y' h₂ σ₂ ![q 0, q 1, holeLevel (5 / 8) (q 2)]) ∧
      holedPart h E k = piercedCube
        (levelPoint (1 / 8) '' ({q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ holedPart h₁ E₁ k₁)) ∧
      (∀ q, k₁ (q 2) ∈ Icc (0 : ℝ) 1 →
        holedPoint h E k (levelPoint (1 / 8) q) = holedPoint h₁ E₁ k₁ q) ∧
      ∃ ε : ℝ, 0 < ε ∧ (k ε ≤ 0 ∧ 1 ≤ k (1 - ε)) ∧ ∀ l ≤ 1, ∀ y z,
        (z ≤ ε → cellShare (laneLength X Y l) (E l (y, z)) =
          cellShare (laneLength X Y l) (E₁ l (y, 0))) ∧
        (1 - ε ≤ z → cellShare (laneLength X' Y' l) (E l (y, z)) =
          stepShare (laneLength X' Y' l) (σ₂ l (y, 1))) := by
  obtain ⟨h, E, k, hF, hpart, hpt, hk, hh, hE⟩ := F.exists_blendFrame F₂ (r := 1 / 8)
    (r' := 5 / 8) (by norm_num) (by norm_num) (t := fun z => ramp (7 / 16) (9 / 16) z)
    (isPiecewiseAffine_ramp _ _) fun z hz => ramp_of_le (by norm_num) (by linarith [hz.2])
  have k₁0 : k₁ 0 = -(1 / 2) := by simpa using F.level_le 0 le_rfl
  have k₁1 : 1 ≤ k₁ 1 := by rw [F.level_ge 1 le_rfl]; norm_num
  have high : ∀ z, 3 / 8 ≤ z → holeLevel (1 / 8) z = 1 ∧ 1 ≤ k z := fun z hz => by
    have e₁ : holeLevel (1 / 8) z = 1 := by simp only [holeLevel]; grind
    have := hk z
    rw [e₁] at this
    exact ⟨e₁, by grind⟩
  have low : ∀ z, z ≤ 1 / 8 → k z ≤ 0 := fun z hz => by
    have := hk z
    rw [show holeLevel (1 / 8) z = 0 by simp only [holeLevel]; grind, k₁0] at this
    grind
  refine ⟨h, E, k, hF, fun q hq => ?_, hpart, hpt, 1 / 16, by norm_num,
    ⟨low _ (by norm_num), (high _ (by norm_num)).2⟩, fun l hl y z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · set σA : ℕ → ℝ × ℝ → ℝ := fun l w => (1 - E₁ l w) * laneLength X' Y' l
    have mid : holeLevel (1 / 8) (q 2) = 1 → holeLevel (5 / 8) (q 2) = 0 → 1 ≤ k (q 2) →
        holedMovie glyph X X' Y Y' h E k q =
          holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![q 0, q 1, 1] ∧
        holedMovie glyph X X' Y Y' h E k q = laneMovie glyph X' Y' h₂ σ₂ ![q 0, q 1, 0] :=
      fun a₁ a₂ ak => by
      have e' : ∀ x, laneMovie glyph X' Y' h₁ σA ![x, q 1, 1] =
          laneMovie glyph X' Y' h₂ σ₂ ![x, q 1, 0] := fun x =>
        (holedMovie_of_ge glyph X X' Y Y' ![x, q 1, 1] (by simpa using k₁1)).symm.trans (e _ hq x)
      have hm := laneMovie_eq_of_between hglyph (X := X') (Y := Y') (h := h₁) (h' := h₂) (σ := σA)
        (σ' := σ₂) (y := q 1) (z := 1) (y' := q 1) (z' := 0) (F.height_mono _ _)
        (F.height_surjective _ _) (F₂.height_mono _ _) (fun l hl => (esh l hl _).symm) e'
        (h'' := h) (σ'' := fun l w => (1 - E l w) * laneLength X' Y' l) (q := q)
        (by simpa only [a₁, a₂] using (hh (q 0) (q 1) (q 2)).1)
        fun l hl => by
          refine ((hE l hl (q 1) (q 2)).2.2 ?_).trans ?_
          · rw [a₁, a₂]; exact esh l hl _
          · rw [a₁]; rfl
      have hl := (holedMovie_of_ge glyph X X' Y Y' (h := h) (E := E) q ak).trans hm
      exact ⟨hl.trans (holedMovie_of_ge glyph X X' Y Y' ![q 0, q 1, 1] (by simpa using k₁1)).symm,
        hl.trans (e' _)⟩
    by_cases hz : q 2 ≤ 1 / 2
    · rw [if_pos hz]
      by_cases hb : q 2 ≤ 7 / 16
      · have t0 := ramp_of_le (by norm_num : (7 : ℝ) / 16 < 9 / 16) hb
        refine holedMovie_congr_level ?_ (fun l hl => ?_) ?_
        · simpa using (hh _ _ _).2.1 t0
        · simpa using (hE l hl _ _).1 t0
        · simpa using hk (q 2)
      · have a₁ := high (q 2) (by linarith)
        rw [(mid a₁.1 (by simp only [holeLevel]; grind) a₁.2).1, a₁.1]
    · rw [if_neg hz]
      have a₁ := high (q 2) (by linarith)
      by_cases hb : 9 / 16 ≤ q 2
      · have t1 := ramp_of_ge (by norm_num : (7 : ℝ) / 16 < 9 / 16) hb
        refine (holedMovie_of_ge glyph X X' Y Y' q a₁.2).trans (laneMovie_congr
          (glyph := glyph) (q := ![q 0, q 1, holeLevel (5 / 8) (q 2)]) (q' := q) ?_ fun l hl => ?_)
        · simpa using (hh _ _ _).2.2 t1
        · simpa [cellShare] using (hE l hl _ _).2.1 t1
      · have a₂ : holeLevel (5 / 8) (q 2) = 0 := by simp only [holeLevel]; grind
        rw [(mid a₁.1 a₂ a₁.2).2, a₂]
  · rw [(hE l hl y z).1 (ramp_of_le (by norm_num) (by linarith)),
      show holeLevel (1 / 8) z = 0 by simp only [holeLevel]; grind]
  · rw [(hE l hl y z).2.1 (ramp_of_ge (by norm_num) (by linarith)),
      show holeLevel (5 / 8) z = 1 by simp only [holeLevel]; grind]

variable (glyph) in
/-- A movie with holes above a movie of the lanes of its lower sequences is a movie with holes. -/
theorem exists_stackBelow (hglyph : glyph.IsLineOrTurn) (F₂ : IsLaneFrame X Y h₂ σ₂)
    (esh : ∀ l ≤ 1, ∀ y, cellShare (laneLength X Y l) (E₁ l (y, 0)) =
      stepShare (laneLength X Y l) (σ₂ l (y, 1)))
    (e : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x, laneMovie glyph X Y h₂ σ₂ ![x, y, 1] =
      holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![x, y, 0]) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ), IsHoledFrame h E k ∧
      (∀ q : Fin 3 → ℝ, q 1 ∈ Icc (0 : ℝ) 1 → holedMovie glyph X X' Y Y' h E k q = if q 2 ≤ 1 / 2
        then laneMovie glyph X Y h₂ σ₂ ![q 0, q 1, holeLevel (1 / 8) (q 2)]
        else holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![q 0, q 1, holeLevel (5 / 8) (q 2)]) ∧
      holedPart h E k = piercedCube
        (levelPoint (5 / 8) '' ({q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ holedPart h₁ E₁ k₁)) ∧
      (∀ q, k₁ (q 2) ∈ Icc (0 : ℝ) 1 →
        holedPoint h E k (levelPoint (5 / 8) q) = holedPoint h₁ E₁ k₁ q) ∧
      ∃ ε : ℝ, 0 < ε ∧ (k ε ≤ 0 ∧ 1 ≤ k (1 - ε)) ∧ ∀ l ≤ 1, ∀ y z,
        (z ≤ ε → cellShare (laneLength X Y l) (E l (y, z)) =
          stepShare (laneLength X Y l) (σ₂ l (y, 0))) ∧
        (1 - ε ≤ z → cellShare (laneLength X' Y' l) (E l (y, z)) =
          cellShare (laneLength X' Y' l) (E₁ l (y, 1))) := by
  obtain ⟨h, E, k, hF, hpart, hpt, hk, hh, hE⟩ := F.exists_blendFrame F₂ (r := 5 / 8)
    (r' := 1 / 8) (by norm_num) (by norm_num) (t := fun z => 1 - ramp (7 / 16) (9 / 16) z)
    ((IsPiecewiseAffine.const 1).sub (isPiecewiseAffine_ramp _ _)) fun z hz => by
      rw [ramp_of_ge (by norm_num) (by linarith [hz.1]), sub_self]
  have k₁0 : k₁ 0 = -(1 / 2) := by simpa using F.level_le 0 le_rfl
  have k₁1 : 1 ≤ k₁ 1 := by rw [F.level_ge 1 le_rfl]; norm_num
  have low : ∀ z, z ≤ 5 / 8 → holeLevel (5 / 8) z = 0 ∧ k z ≤ 0 := fun z hz => by
    have e₁ : holeLevel (5 / 8) z = 0 := by simp only [holeLevel]; grind
    have := hk z
    rw [e₁, k₁0] at this
    exact ⟨e₁, by grind⟩
  have high : ∀ z, 7 / 8 ≤ z → 1 ≤ k z := fun z hz => by
    have := hk z
    rw [show holeLevel (5 / 8) z = 1 by simp only [holeLevel]; grind] at this
    grind
  have t0 : ∀ {z : ℝ}, 9 / 16 ≤ z → 1 - ramp (7 / 16) (9 / 16) z = 0 := fun hz => by
    rw [ramp_of_ge (by norm_num) hz, sub_self]
  have t1 : ∀ {z : ℝ}, z ≤ 7 / 16 → 1 - ramp (7 / 16) (9 / 16) z = 1 := fun hz => by
    rw [ramp_of_le (by norm_num) hz, sub_zero]
  refine ⟨h, E, k, hF, fun q hq => ?_, hpart, hpt, 1 / 16, by norm_num,
    ⟨(low _ (by norm_num)).2, high _ (by norm_num)⟩, fun l hl y z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · set σA : ℕ → ℝ × ℝ → ℝ := fun l w => (1 - E₁ l w) * laneLength X Y l
    have h0 : k₁ ((![q 0, q 1, 0] : Fin 3 → ℝ) 2) ≤ 0 := by simp [k₁0]
    have mid : holeLevel (1 / 8) (q 2) = 1 → holeLevel (5 / 8) (q 2) = 0 → k (q 2) ≤ 0 →
        holedMovie glyph X X' Y Y' h E k q = laneMovie glyph X Y h₂ σ₂ ![q 0, q 1, 1] ∧
        holedMovie glyph X X' Y Y' h E k q =
          holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![q 0, q 1, 0] :=
      fun a₂ a₁ ak => by
      have e' : ∀ x, laneMovie glyph X Y h₁ σA ![x, q 1, 0] =
          laneMovie glyph X Y h₂ σ₂ ![x, q 1, 1] := fun x =>
        (holedMovie_of_le glyph X X' Y Y' ![x, q 1, 0] (by simp [k₁0])).symm.trans (e _ hq x).symm
      have hm := laneMovie_eq_of_between hglyph (X := X) (Y := Y) (h := h₁) (h' := h₂) (σ := σA)
        (σ' := σ₂) (y := q 1) (z := 0) (y' := q 1) (z' := 1) (F.height_mono _ _)
        (F.height_surjective _ _) (F₂.height_mono _ _) (fun l hl => (esh l hl _).symm) e'
        (h'' := h) (σ'' := fun l w => (1 - E l w) * laneLength X Y l) (q := q)
        (by simpa only [a₁, a₂] using (hh (q 0) (q 1) (q 2)).1)
        fun l hl => by
          refine ((hE l hl (q 1) (q 2)).2.2 ?_).trans ?_
          · rw [a₁, a₂]; exact esh l hl _
          · rw [a₁]; rfl
      have hl := (holedMovie_of_le glyph X X' Y Y' (h := h) (E := E) q ak).trans hm
      exact ⟨hl.trans (e' _),
        hl.trans (holedMovie_of_le glyph X X' Y Y' ![q 0, q 1, 0] h0).symm⟩
    by_cases hz : q 2 ≤ 1 / 2
    · rw [if_pos hz]
      have a₁ := low (q 2) (by linarith)
      by_cases hb : q 2 ≤ 7 / 16
      · refine (holedMovie_of_le glyph X X' Y Y' q a₁.2).trans (laneMovie_congr
          (glyph := glyph) (q := ![q 0, q 1, holeLevel (1 / 8) (q 2)]) (q' := q) ?_ fun l hl => ?_)
        · simpa using (hh _ _ _).2.2 (t1 hb)
        · simpa [cellShare] using (hE l hl _ _).2.1 (t1 hb)
      · have a₂ : holeLevel (1 / 8) (q 2) = 1 := by simp only [holeLevel]; grind
        rw [(mid a₂ a₁.1 a₁.2).1, a₂]
    · rw [if_neg hz]
      by_cases hb : 9 / 16 ≤ q 2
      · refine holedMovie_congr_level ?_ (fun l hl => ?_) ?_
        · simpa using (hh _ _ _).2.1 (t0 hb)
        · simpa using (hE l hl _ _).1 (t0 hb)
        · simpa using hk (q 2)
      · have a₁ := low (q 2) (by linarith)
        rw [(mid (by simp only [holeLevel]; grind) a₁.1 a₁.2).2, a₁.1]
  · rw [(hE l hl y z).2.1 (t1 (by linarith)),
      show holeLevel (1 / 8) z = 0 by simp only [holeLevel]; grind]
  · rw [(hE l hl y z).1 (t0 (by linarith)),
      show holeLevel (5 / 8) z = 1 by simp only [holeLevel]; grind]

end IsHoledFrame

end DefectTQFT

end
