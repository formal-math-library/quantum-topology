/-
The isotopy from circles with fingers to the closed track of their slots.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.FingerCircles
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.LoopHomotopy

/-!
# Circles with fingers as a closed track

For slow clocks the circles with fingers are a link. Moving the fingers to the standard one,
drawing back and sliding them, then removing the bend of the time and speeding the clocks up makes
the curves of every slot graphs over the time, and turning the plane makes them the closed track.

## Main results

* `GraphLink.exists_fingerCircles`: circles with fingers are isotopic to the closed track, the
  names kept.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Canon.StrandSystem (base base_injective plateau contDiff_plateau plateau_eq_one plateau_eq_zero
  spread spread_base strictMono_spread contDiff_spread sweep IsTripleMotion tripleTrack tripleMotion
  tripleMotion_apply tripleMotion_of_ne Track)
open Canon.YGraphModel (boxPoint line IsLineFamily IsFinger fingers middlePoint fingerLoop
  standardFinger finalCurve straightenMap)
open Canon.ClaspModel (clamp contDiff_clamp exists_hasDerivAt_clamp)

variable {N d : ℕ}

/-! ### Triples of curves in the coordinates of a slot -/

/-- Three regular disjoint curves by the time, the three lines from `T` off the middle on. -/
structure IsSlotTriple (D : Fin 3 → ℝ → V) (T : ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (D j)
  rest : ∀ j S, T ≤ |S - 1 / 2| → D j S = boxPoint (slotPos j, 0) S
  deriv_ne_zero : ∀ j S, deriv (D j) S ≠ 0
  injective : Injective fun x : Fin 3 × ℝ => D x.1 x.2

/-- The clock is slow enough to keep the curves in the inside of the unit of time. -/
structure IsSlowClock (D : Fin 3 → ℝ → V) (T c : ℝ) : Prop where
  pos : 0 < c
  mul_le : c * T ≤ 2 / 5
  bound : ∀ j S, |S - 1 / 2| < T → c * |D j S 2 - 1 / 2| ≤ 2 / 5

/-- Squeezed coordinates take the line of a rank to the strand over its base point, with the time
slowed. -/
theorem squeezeCoords_line {t : Fin 3 → Fin N} (fw : Bool) (c : ℝ) (q : Fin 3) (S : ℝ) :
    squeezeCoords t fw c (boxPoint (slotPos (lineOfRank q), 0) S) =
      boxPoint (base (t q)) (1 / 2 + dirSign fw * (c * (S - 1 / 2))) := by
  have h : rankMap (slotPos (lineOfRank q)) = (q : ℝ) + 1 := by
    rw [rankMap_slotPos, lineOfRank_involutive q]
  have hb : base (t q) = (((t q : ℕ) : ℝ) + 1, 0) := rfl
  ext i
  fin_cases i <;> simp [squeezeCoords, boxPoint, h, hb, spread_base, clamp_zero]

/-- The local time is inverse to slowing and turning the time about one half. -/
theorem localTime_clock (fw : Bool) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    1 / 2 + dirSign fw * (c * (localTime fw c s - 1 / 2)) = s := by
  rw [localTime, add_sub_cancel_left, mul_left_comm c, mul_div_cancel₀ _ hc, ← mul_assoc]
  cases fw <;> simp [dirSign]

/-- The local time magnifies the distance from one half by the inverse of the clock speed. -/
theorem abs_localTime (fw : Bool) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    |localTime fw c s - 1 / 2| = |s - 1 / 2| / c := by
  rw [localTime, add_sub_cancel_left, abs_mul, abs_dirSign, one_mul, abs_div, abs_of_pos hc]

/-- For increasing strands and a non-zero speed the squeezed coordinates are injective. -/
theorem injective_squeezeCoords {t : Fin 3 → Fin N} (ht : StrictMono t) (fw : Bool) {c : ℝ}
    (hc : c ≠ 0) : Injective (squeezeCoords t fw c) := by
  intro r r' h
  have h0 : spread t (rankMap (r 0)) = spread t (rankMap (r' 0)) := by
    simpa [squeezeCoords] using congrArg (fun p : V => p 0) h
  have h1 : clamp 2 (5 / 2) (r 1) = clamp 2 (5 / 2) (r' 1) := by
    simpa [squeezeCoords] using congrArg (fun p : V => p 1) h
  have h2 : dirSign fw * (c * (r 2 - 1 / 2)) = dirSign fw * (c * (r' 2 - 1 / 2)) := by
    simpa [squeezeCoords] using congrArg (fun p : V => p 2) h
  have h2' := mul_left_cancel₀ hc (mul_left_cancel₀ (dirSign_ne_zero fw) h2)
  ext i
  fin_cases i
  · exact strictMono_rankMap.injective ((strictMono_spread ht).injective h0)
  · exact strictMono_clamp.injective h1
  · exact sub_left_injective h2'

/-- Squeezed coordinates depend smoothly on the speed and the point. -/
theorem contDiff_squeezeCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Fin 3 → Fin N) (fw : Bool) {c : E → ℝ} {r : E → V} (hc : ContDiff ℝ ∞ c)
    (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ fun x => squeezeCoords t fw (c x) (r x) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [squeezeCoords]
  · exact ((contDiff_spread t).comp contDiff_rankMap).comp ((contDiff_coord 0).comp hr)
  · exact contDiff_clamp.comp ((contDiff_coord 1).comp hr)
  · exact contDiff_const.add (contDiff_const.mul
      (hc.mul (((contDiff_coord 2).comp hr).sub contDiff_const)))

/-- The point of a box depends smoothly on its plane coordinates and time. -/
theorem contDiff_boxPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → ℝ × ℝ}
    {t : E → ℝ} (hv : ContDiff ℝ ∞ v) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => boxPoint (v x) (t x) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [boxPoint]
  exacts [hv.fst, hv.snd, ht]

/-- Families of slot triples and clocks give smooth families of curves of slots. -/
theorem contDiff_slotCurves (t : Fin 3 → Fin N) (fw : Bool) {D : ℝ → Fin 3 → ℝ → V} {c : ℝ → ℝ}
    (hD : ∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => D x.1 j x.2) (hc : ContDiff ℝ ∞ c)
    (hc₀ : ∀ u, c u ≠ 0) (p : Fin N) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => slotCurves t fw (c x.1) (D x.1) p x.2 := by
  by_cases h : ∃ q, t q = p
  · simp only [slotCurves, dif_pos h]
    have hS : ContDiff ℝ ∞ fun x : ℝ × ℝ => localTime fw (c x.1) x.2 :=
      contDiff_const.add (contDiff_const.mul
        ((contDiff_snd.sub contDiff_const).div (hc.comp contDiff_fst) fun x => hc₀ x.1))
    exact contDiff_squeezeCoords t fw (hc.comp contDiff_fst)
      ((hD _).comp (contDiff_fst.prodMk hS))
  · simp only [slotCurves, dif_neg h]
    exact contDiff_boxPoint (contDiff_const.prodMk
      (contDiff_const.mul ((contDiff_plateau 0).comp contDiff_snd))) contDiff_snd

/-- The derivative of a coordinate of a curve. -/
theorem hasDerivAt_apply {f : ℝ → V} {f' : V} {x : ℝ} (h : HasDerivAt f f' x) (i : Fin 3) :
    HasDerivAt (fun t => f t i) (f' i) x := by
  simpa [comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x h

variable {t : Fin 3 → Fin N} {D : Fin 3 → ℝ → V} {T c : ℝ}

/-- A slot curve with a slow clock misses a circle stepping aside. -/
theorem slotCurves_ne_of_ne {fw : Bool}
    (key : ∀ (q : Fin 3) (s : ℝ), slotCurves t fw c D (t q) s = boxPoint (base (t q)) s ∨
      s ∈ Ioo (1 / 10 : ℝ) (9 / 10) ∧
        slotCurves t fw c D (t q) s 2 ∈ Icc (1 / 10 : ℝ) (9 / 10))
    {p : Fin N} (hp : ∀ q, t q ≠ p) (q : Fin 3) (s u : ℝ) :
    slotCurves t fw c D (t q) s ≠ slotCurves t fw c D p u := by
  intro e
  rw [slotCurves_of_ne hp] at e
  rcases key q s with h | ⟨-, h⟩
  · rw [h] at e
    have h0 := congrArg (fun r : V => r 0) e
    simp [boxPoint, base] at h0
    exact hp q (Fin.ext h0)
  · have h2 := congrArg (fun r : V => r 2) e
    have h1 := congrArg (fun r : V => r 1) e
    simp [boxPoint] at h2
    rw [h2] at h
    rw [plateau_eq_one (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])] at h1
    have hlt : slotCurves t fw c D (t q) s 1 < 5 / 2 := by
      have he : ∃ a, t a = t q := ⟨q, rfl⟩
      simp only [slotCurves, dif_pos he]
      simpa [squeezeCoords, squeezePoint] using squeezePoint_snd_lt
        (D (lineOfRank he.choose) (localTime fw c s) 0,
          D (lineOfRank he.choose) (localTime fw c s) 1)
    simp [boxPoint] at h1
    linarith

/-- With a slow clock a slot triple and the circles stepping aside are curves of a slot. -/
theorem isSlotCurves_slotCurves (ht : StrictMono t) (fw : Bool) (hD : IsSlotTriple D T)
    (hc : IsSlowClock D T c) : IsSlotCurves (slotCurves t fw c D) := by
  have key : ∀ (q : Fin 3) (s : ℝ), slotCurves t fw c D (t q) s = boxPoint (base (t q)) s ∨
      s ∈ Ioo (1 / 10 : ℝ) (9 / 10) ∧
        slotCurves t fw c D (t q) s 2 ∈ Icc (1 / 10 : ℝ) (9 / 10) := by
    intro q s
    rw [slotCurves_apply ht.injective]
    rcases le_or_gt T |localTime fw c s - 1 / 2| with h | h
    · left
      rw [hD.rest _ _ h, squeezeCoords_line, localTime_clock fw hc.pos.ne']
    · right
      have hb := hc.bound (lineOfRank q) _ h
      rw [abs_localTime fw hc.pos, div_lt_iff₀ hc.pos, mul_comm] at h
      have h' := abs_lt.1 (h.trans_le hc.mul_le)
      refine ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, ?_⟩
      have hb' : |dirSign fw * (c * (D (lineOfRank q) (localTime fw c s) 2 - 1 / 2))| ≤ 2 / 5 := by
        rw [abs_mul, abs_dirSign, one_mul, abs_mul, abs_of_pos hc.pos]
        exact hb
      have := abs_le.1 hb'
      simp [squeezeCoords]
      constructor <;> linarith [this.1, this.2]
  have rest : ∀ p s, s ≤ 0 ∨ 1 ≤ s → slotCurves t fw c D p s = boxPoint (base p) s := by
    intro p s hs
    by_cases hp : ∃ q, t q = p
    · obtain ⟨q, rfl⟩ := hp
      rcases key q s with h | ⟨⟨h₁, h₂⟩, -⟩
      · exact h
      · rcases hs with hs | hs <;> linarith
    · have hz : plateau 0 s = 0 :=
        plateau_eq_zero (hs.imp (fun h => by push_cast; linarith) fun h => by push_cast; linarith)
      rw [slotCurves_of_ne (fun q e => hp ⟨q, e⟩), hz, mul_zero]
      rfl
  refine ⟨fun p => ?_, rest, fun p s hs => ?_, fun p s => ?_, fun p q s u hs hu e => ?_⟩
  · have h := contDiff_slotCurves t fw (D := fun _ => D) (c := fun _ => c)
      (fun j => (hD.contDiff j).comp contDiff_snd) contDiff_const (fun _ => hc.pos.ne') p
    exact h.comp (f := fun s : ℝ => ((0 : ℝ), s)) (contDiff_const.prodMk contDiff_id)
  · by_cases hp : ∃ q, t q = p
    · obtain ⟨q, rfl⟩ := hp
      rcases key q s with h | ⟨-, h⟩
      · rw [h]; simpa [boxPoint] using hs
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [slotCurves_of_ne (fun q e => hp ⟨q, e⟩)]
      simpa [boxPoint] using hs
  · intro h0
    have hcd := contDiff_slotCurves t fw (D := fun _ => D) (c := fun _ => c)
      (fun j => (hD.contDiff j).comp contDiff_snd) contDiff_const (fun _ => hc.pos.ne') p
    have hf := ((hcd.comp (f := fun s : ℝ => ((0 : ℝ), s))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
    simp only [comp_def] at hf
    rw [h0] at hf
    have hi := fun i => hasDerivAt_apply hf i
    by_cases hp : ∃ q, t q = p
    · obtain ⟨q, rfl⟩ := hp
      simp only [slotCurves_apply ht.injective] at hi
      set j := lineOfRank q
      set a := dirSign fw * (1 / c)
      have hl : HasDerivAt (localTime fw c) a s :=
        ((((hasDerivAt_id s).sub_const (1 / 2)).div_const c).const_mul
          (dirSign fw)).const_add (1 / 2 : ℝ)
      have ha : a ≠ 0 := mul_ne_zero (dirSign_ne_zero fw) (one_div_ne_zero hc.pos.ne')
      have hR := ((hD.contDiff j).differentiable (by simp) (localTime fw c s)).hasDerivAt
      set R := deriv (D j) (localTime fw c s)
      have hr := fun i => (hasDerivAt_apply hR i).comp s hl
      obtain ⟨a₀, ha₀, h₀⟩ := exists_hasDerivAt_rankMap (D j (localTime fw c s) 0)
      obtain ⟨e₀, he₀, g₀⟩ := exists_hasDerivAt_spread ht (rankMap (D j (localTime fw c s) 0))
      obtain ⟨a₁, ha₁, h₁⟩ := exists_hasDerivAt_clamp zero_le_two
        (by norm_num : (2 : ℝ) < 5 / 2) (D j (localTime fw c s) 1)
      have E₀ := ((hi 0).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [squeezeCoords, j])).unique
          ((g₀.comp _ h₀).comp s (hr 0))
      have E₁ := ((hi 1).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [squeezeCoords, j])).unique (h₁.comp s (hr 1))
      have E₂ := ((hi 2).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [squeezeCoords, j])).unique
          (((((hr 2).sub_const (1 / 2)).const_mul c).const_mul (dirSign fw)).const_add
            (1 / 2 : ℝ))
      simp only [PiLp.zero_apply] at E₀ E₁ E₂
      refine hD.deriv_ne_zero j (localTime fw c s) ?_
      ext i
      fin_cases i
      · simpa [ha, ha₀.ne', he₀.ne'] using E₀.symm
      · simpa [ha, ha₁.ne'] using E₁.symm
      · simpa [ha, hc.pos.ne', dirSign_ne_zero] using E₂.symm
    · simp only [slotCurves_of_ne (fun q e => hp ⟨q, e⟩)] at hi
      have E₂ := ((hi 2).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [boxPoint])).unique (hasDerivAt_id s)
      simp at E₂
  · by_cases hp : ∃ a, t a = p <;> by_cases hq : ∃ a, t a = q
    · obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      rw [slotCurves_apply ht.injective, slotCurves_apply ht.injective] at e
      have h := hD.injective (a₁ := (lineOfRank a, localTime fw c s))
        (a₂ := (lineOfRank b, localTime fw c u)) (injective_squeezeCoords ht fw hc.pos.ne' e)
      obtain rfl := lineOfRank_involutive.injective (congrArg Prod.fst h)
      refine ⟨rfl, ?_⟩
      rw [← localTime_clock fw hc.pos.ne' s,
        show localTime fw c s = localTime fw c u from congrArg Prod.snd h,
        localTime_clock fw hc.pos.ne']
    · obtain ⟨a, rfl⟩ := hp
      exact absurd e (slotCurves_ne_of_ne key (fun b => fun h => hq ⟨b, h⟩) a s u)
    · obtain ⟨b, rfl⟩ := hq
      exact absurd e.symm (slotCurves_ne_of_ne key (fun a => fun h => hp ⟨a, h⟩) b u s)
    · rw [slotCurves_of_ne (fun a h => hp ⟨a, h⟩), slotCurves_of_ne (fun a h => hq ⟨a, h⟩)] at e
      have h0 := congrArg (fun r : V => r 0) e
      have h2 := congrArg (fun r : V => r 2) e
      simp [boxPoint] at h0 h2
      exact ⟨Fin.ext h0, h2⟩

/-- A bounded part of a family has slow clocks. -/
theorem exists_slowClock (D : ℝ → Fin 3 → ℝ → V)
    (hD : ∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => D x.1 j x.2) (T : ℝ) :
    ∃ c₀ > 0, ∀ c ∈ Ioc 0 c₀, ∀ u ∈ Icc (0 : ℝ) 1, IsSlowClock (D u) T c := by
  have hb : ∀ j, ∃ R, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 - T) (1 / 2 + T),
      |D x.1 j x.2 2 - 1 / 2| ≤ R := fun j =>
    ((isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (((contDiff_coord 2).comp (hD j)).continuous.sub continuous_const).continuousOn).imp
      fun R hR x hx => by simpa [Real.norm_eq_abs] using hR x hx
  choose R hR using hb
  set M := |T| + (|R 0| + |R 1| + |R 2|) + 1
  have hM : 0 < M := by positivity
  refine ⟨2 / 5 / M, by positivity, fun c hc u hu => ?_⟩
  have hcM : c * M ≤ 2 / 5 := (le_div_iff₀ hM).1 hc.2
  refine ⟨hc.1, le_trans (mul_le_mul_of_nonneg_left ?_ hc.1.le) hcM, fun j S hS => ?_⟩
  · linarith [le_abs_self T, abs_nonneg (R 0), abs_nonneg (R 1), abs_nonneg (R 2)]
  · have h := hR j (u, S) ⟨hu, by constructor <;> linarith [(abs_lt.1 hS).1, (abs_lt.1 hS).2]⟩
    refine le_trans (mul_le_mul_of_nonneg_left (h.trans ?_) hc.1.le) hcM
    fin_cases j <;> simp [M] <;>
      linarith [le_abs_self (R 0), le_abs_self (R 1), le_abs_self (R 2), abs_nonneg T,
        abs_nonneg (R 0), abs_nonneg (R 1), abs_nonneg (R 2)]

/-! ### Line families in the coordinates of a slot -/

/-- Curves over the lines seen in the coordinates of a slot, by the time. -/
def lineTriple (C : Fin 3 → ℝ → V) (j : Fin 3) (S : ℝ) : V := slotMap (C j (lineParam j S))

/-- The curves of a smooth line family in slot coordinates are smooth in both variables. -/
theorem contDiff_lineTriple {F : ℝ → Fin 3 → ℝ → V} (hF : IsLineFamily F) (j : Fin 3) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => lineTriple (F x.1) j x.2 :=
  contDiff_slotMap.comp ((hF.contDiff j).comp (contDiff_fst.prodMk
    (contDiff_const.mul (contDiff_const.mul (contDiff_snd.sub contDiff_const)))))

/-- One bound serves as the slot bound for all curves of a line family over the unit interval. -/
theorem exists_isSlotTriple_lineTriple {F : ℝ → Fin 3 → ℝ → V} (hF : IsLineFamily F) :
    ∃ T, ∀ u ∈ Icc (0 : ℝ) 1, IsSlotTriple (lineTriple (F u)) T := by
  obtain ⟨T, hT⟩ := hF.eq_line
  have hsign : ∀ j : Fin 3, (![1, -1, 1] j : ℝ) * ![1, -1, 1] j = 1 := fun j => by
    fin_cases j <;> simp
  have habs : ∀ j : Fin 3, |(![1, -1, 1] j : ℝ)| = 1 ∧ |slotTime j - 1 / 2| ≤ 1 := fun j => by
    fin_cases j <;> norm_num [slotTime, abs_le, abs_of_pos]
  refine ⟨|T| / 5 + 1, fun u hu =>
    ⟨fun j => (contDiff_lineTriple hF j).comp (f := fun S : ℝ => (u, S))
      (contDiff_const.prodMk contDiff_id), fun j S hS => ?_, fun j S => ?_, ?_⟩⟩
  · have hb : T ≤ |lineParam j S| := by
      rw [lineParam, abs_mul, (habs j).1, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have := abs_sub_le S (slotTime j) (1 / 2)
      linarith [(habs j).2, le_abs_self T]
    have e : slotTime j + ![1, -1, 1] j * lineParam j S / 5 = S := by
      rw [lineParam, ← mul_assoc, hsign]; ring
    rw [lineTriple, hT u hu j _ hb, slotMap_line, e]
    rfl
  · have hl : HasDerivAt (lineParam j) (![1, -1, 1] j * 5) S := by
      have h := (((hasDerivAt_id S).sub_const (slotTime j)).const_mul (5 : ℝ)).const_mul
        (![1, -1, 1] j : ℝ)
      simp only [mul_one, id_eq] at h
      exact h
    have hC : ContDiff ℝ ∞ (F u j) := (hF.contDiff j).comp (f := fun b : ℝ => (u, b))
      (contDiff_const.prodMk contDiff_id)
    have hh := (contDiff_slotMap.differentiable (by simp) (F u j (lineParam j S))).hasFDerivAt
      |>.comp_hasDerivAt S (((hC.differentiable (by simp) _).hasDerivAt).scomp S hl)
    intro h0
    have he : HasDerivAt (lineTriple (F u) j) _ S := hh
    rw [he.deriv] at h0
    have := (LinearMap.equivOfDetNeZero _ (det_fderiv_slotMap_pos _).ne').injective
      (h0.trans (map_zero (fderiv ℝ slotMap (F u j (lineParam j S)))).symm)
    refine hF.deriv_ne_zero u hu j (lineParam j S) ?_
    rcases smul_eq_zero.1 this with h | h
    · rw [mul_eq_zero] at h
      have := hsign j
      rcases h with h | h
      · rw [h] at this; norm_num at this
      · norm_num at h
    · exact h
  · rintro ⟨j, S⟩ ⟨k, S'⟩ h
    have h' := hF.injective u hu (a₁ := (j, lineParam j S)) (a₂ := (k, lineParam k S'))
      (injective_slotMap h)
    obtain ⟨rfl, hp⟩ := Prod.mk.injEq .. ▸ h'
    simp only [lineParam] at hp
    have hs : (![1, -1, 1] j : ℝ) ≠ 0 := fun h0 => by simpa [h0] using hsign j
    have := mul_left_cancel₀ hs hp
    exact Prod.ext rfl (by linarith)

/-! ### The graphs over the time -/

/-- The bent loop of the finger as curves by the time, the time bent by `k`. -/
def graphTriple (k : ℝ) (j : Fin 3) (S : ℝ) : V :=
  !₂[(bentPoint 1 (fingerPoints j S)).1, (bentPoint 1 (fingerPoints j S)).2,
    S - k * (timeWeight (bentPoint 1 (fingerPoints j S)).1 *
      (bentPoint 1 (fingerPoints j S)).2)]

/-- Straightening takes each line to the constant strand over its base point. -/
theorem straightenMap_line (j : Fin 3) (S : ℝ) :
    straightenMap (line j (lineParam j S)) = boxPoint (base j) S := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · rw [Canon.YGraphModel.straighten_line_zero]
    ext i; fin_cases i <;> simp [boxPoint, base, lineParam, slotTime]; ring
  · rw [Canon.YGraphModel.straighten_line_one]
    ext i; fin_cases i <;> norm_num [boxPoint, base, lineParam, slotTime]; ring
  · rw [Canon.YGraphModel.straighten_line_two]
    ext i; fin_cases i <;> norm_num [boxPoint, base, lineParam, slotTime, Matrix.cons_val_two]; ring

/-- The full shears take a base point to its slot position at height zero. -/
theorem bentPoint_base (j : Fin 3) : bentPoint 1 (base j) = (slotPos j, 0) := by
  have h := slotMap_line j (lineParam j 0)
  rw [slotMap, straightenMap_line] at h
  rw [bentPoint_eq 1 (base j) 0]
  simp [h]

/-- The slot bend of a point of a box shears the plane and shifts the time by its weight. -/
theorem slotBend_boxPoint (v : ℝ × ℝ) (S : ℝ) :
    slotBend 1 (boxPoint v S) =
      !₂[(bentPoint 1 v).1, (bentPoint 1 v).2,
        S - timeWeight (bentPoint 1 v).1 * (bentPoint 1 v).2] := by
  ext i
  fin_cases i <;> simp [bentPoint, slotBend, boxPoint]

/-- The slid lines in slot coordinates are the graphs over the time bent by one. -/
theorem lineTriple_slide_one : lineTriple (Canon.YGraphModel.slide 1) = graphTriple 1 := by
  funext j S
  have e : straightenMap (Canon.YGraphModel.slide 1 j (lineParam j S)) =
      boxPoint (fingerPoints j S) S := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · simpa [Canon.YGraphModel.slide, middlePoint] using straightenMap_line 0 S
    · have hz : lineParam 1 S = 7 / 3 - 5 * S := by simp [lineParam, slotTime]; ring
      show straightenMap (finalCurve (lineParam 1 S)) = _
      rw [Canon.YGraphModel.straighten_finalCurve, hz]
      ext i
      fin_cases i <;> simp [boxPoint, middlePoint, fingerLoop]
    · simpa [Canon.YGraphModel.slide, middlePoint] using straightenMap_line 2 S
  rw [lineTriple, slotMap, e, slotBend_boxPoint, graphTriple, one_mul]

/-- The graphs over the time are smooth in the bend and the time. -/
theorem contDiff_graphTriple (j : Fin 3) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => graphTriple x.1 j x.2 := by
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => bentPoint 1 (fingerPoints j x.2) :=
    contDiff_bentPoint.comp
      ((contDiff_const (c := (1 : ℝ))).prodMk ((contDiff_fingerPoints j).comp contDiff_snd))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [graphTriple]
  exacts [hb.fst, hb.snd,
    contDiff_snd.sub (contDiff_fst.mul ((contDiff_timeWeight.comp hb.fst).mul hb.snd))]

/-- The graphs over the time are slot triples with bound two fifths. -/
theorem isSlotTriple_graphTriple (k : ℝ) : IsSlotTriple (graphTriple k) (2 / 5) where
  contDiff j := (contDiff_graphTriple j).comp (f := fun S : ℝ => (k, S))
    (contDiff_const.prodMk contDiff_id)
  rest j S hS := by
    have h : S ≤ 1 / 10 ∨ 9 / 10 ≤ S := by
      rcases le_total (S - 1 / 2) 0 with h | h
      · rw [abs_of_nonpos h] at hS; left; linarith
      · rw [abs_of_nonneg h] at hS; right; linarith
    rw [graphTriple, fingerPoints_rest j h, bentPoint_base]
    ext i; fin_cases i <;> simp [boxPoint]
  deriv_ne_zero j S := by
    intro h0
    have hg := (((contDiff_graphTriple j).comp (f := fun x : ℝ => (k, x))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) S).hasDerivAt
    simp only [comp_def] at hg
    rw [h0] at hg
    have hX : HasDerivAt (fun x => (bentPoint 1 (fingerPoints j x)).1) 0 S := by
      simpa [graphTriple] using hasDerivAt_apply hg 0
    have hY : HasDerivAt (fun x => (bentPoint 1 (fingerPoints j x)).2) 0 S := by
      simpa [graphTriple] using hasDerivAt_apply hg 1
    have hW := ((contDiff_timeWeight.differentiable (by simp)
      (bentPoint 1 (fingerPoints j S)).1).hasDerivAt.comp S hX).mul hY
    have e := ((hasDerivAt_apply hg 2).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [graphTriple])).unique
        ((hasDerivAt_id S).sub (hW.const_mul k))
    simp at e
  injective := by
    rintro ⟨j, S⟩ ⟨i, S'⟩ h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [graphTriple] at h0 h1 h2
    rw [h0, h1] at h2
    obtain rfl : S = S' := sub_left_injective h2
    exact Prod.ext (injective_fingerPoints S (injective_bentPoint 1 (Prod.ext h0 h1))) rfl

/-! ### The isotopy -/

variable [NeZero d] {t : Fin d → Fin 3 → Fin N}

/-- A rotation of the plane that turns it a quarter at `1`. -/
def turnBy (u : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (u * (π / 2)) * v.1 + Real.sin (u * (π / 2)) * v.2,
    -(Real.sin (u * (π / 2)) * v.1) + Real.cos (u * (π / 2)) * v.2)

/-- Each turn of the plane is injective. -/
theorem injective_turnBy (u : ℝ) : Injective (turnBy u) := by
  intro v w h
  simp only [turnBy, Prod.mk.injEq] at h
  have hs := Real.sin_sq_add_cos_sq (u * (π / 2))
  set a := Real.cos (u * (π / 2))
  set b := Real.sin (u * (π / 2))
  exact Prod.ext
    (by linear_combination a * h.1 - b * h.2 - (v.1 - w.1) * hs)
    (by linear_combination b * h.1 + a * h.2 - (v.2 - w.2) * hs)

/-- Curves that are graphs over the time of the tracks of the slots are, component by component,
isotopic to the closed row. -/
theorem slotsLink_isIsotopicMatching_row {Q : Fin d → Fin N → ℝ → V}
    (hQ : ∀ v, IsSlotCurves (Q v)) (T : Fin d → Track N) (hp : ∀ v, (T v).perm = 1)
    (hl : ∀ v, (T v).len ≤ 1) (hQT : ∀ v p s, Q v p s = boxPoint ((T v).point p s) s)
    (hd : (0 : ℝ) < d) :
    (slotsLink hQ).IsIsotopicMatching ((Track.row T hp hl).close d le_rfl hd).toLink id
      ((Track.row T hp hl).close d le_rfl hd).componentOf := by
  set P := (Track.row T hp hl).close d le_rfl hd
  have hP : P.perm = 1 := rfl
  let R : Canon.StrandSystem N :=
    { perm := P.perm
      point := fun p t => turnPlane (P.point p t)
      contDiff := fun p => ((P.contDiff p).snd).prodMk ((P.contDiff p).fst).neg
      point_add_one := fun p t => by simp [P.point_add_one]
      injective := fun t => injective_turnPlane.comp (P.injective t) }
  have h₁ : P.toLink.IsIsotopicMatching R.toLink P.componentOf R.componentOf := by
    refine Canon.StrandSystem.isIsotopicMatching_of_family
      (H := fun u p t => turnBy u (P.point p t)) (fun p => ?_) (fun u _ p t => ?_)
      (fun u _ t => (injective_turnBy u).comp (P.injective t)) (fun p t => ?_) (fun p t => ?_) rfl
    · have h := (P.contDiff p).comp (contDiff_snd (E := ℝ) (F := ℝ))
      have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 * (π / 2) := contDiff_fst.mul contDiff_const
      exact ((ha.cos.mul h.fst).add (ha.sin.mul h.snd)).prodMk
        ((ha.sin.mul h.fst).neg.add (ha.cos.mul h.snd))
    · rw [P.point_add_one]
    · simp [turnBy]
    · simp [turnBy, R, turnPlane]
  have hmk : ∀ p : Fin N, (Quotient.mk (Equiv.Perm.SameCycle.setoid R.perm) p).out = p :=
    fun p => by
      obtain ⟨i, hi⟩ := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid R.perm) p
      simpa [R, hP] using hi
  let e : R.Component ≃ Fin N :=
    { toFun := fun c => c.out
      invFun := Quotient.mk _
      left_inv := fun c => Quotient.out_eq c
      right_inv := hmk }
  have h₂ : (slotsLink hQ).IsIsotopicMatching R.toLink e R.componentEquiv := by
    refine R.isIsotopicMatching_toLink (L := slotsLink hQ) e (fun c => c.out) (fun c => .refl _ _)
      fun c θ => ?_
    have hn : R.turnCount c = 1 := by
      show minimalPeriod R.perm c.out = 1
      exact minimalPeriod_eq_one_iff_isFixedPt.2 (by simp [R, hP, IsFixedPt])
    set p : Fin N := c.out
    have hfl : (⌊(d : ℝ) * Int.fract θ⌋₊ : ℕ) < d := (Nat.floor_lt (by positivity)).2
      (mul_lt_of_lt_one_right hd (Int.fract_lt_one θ))
    set v : Fin d := ⟨⌊(d : ℝ) * Int.fract θ⌋₊, hfl⟩
    have hv : ((v : ℕ) : ℝ) ≤ d * Int.fract θ ∧ (d : ℝ) * Int.fract θ < (v : ℕ) + 1 :=
      ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    have hpt : P.point p θ = (T v).point p (d * Int.fract θ - (v : ℕ)) := by
      simp only [P, Track.close, Canon.StrandSystem.repeatPoint]
      rw [show (Track.row T hp hl).perm = 1 from rfl, one_zpow, Equiv.Perm.one_apply,
        mul_comm (Int.fract θ)]
      exact Canon.StrandSystem.Track.rowPoint_eq T hp hl v ⟨hv.1, hv.2.le⟩ p
    show slotLoops Q p θ = _
    rw [slotLoops_eq Q p v hv.1 hv.2, hQT, hn, unitSpace]
    simp only [Nat.cast_one, one_mul, R, hpt]
    simp [boxPoint, NeZero.ne d]
    rw [← Canon.StrandSystem.sweep_add_int (Int.fract θ) ⌊θ⌋, Int.fract_add_floor]
  have h₃ : (slotsLink hQ).IsIsotopicMatching R.toLink id R.componentOf := by
    obtain ⟨σ, ψ, k, hc, hn⟩ := h₂
    refine ⟨σ, ψ, k, hc, fun p => ?_⟩
    have := hn (Quotient.mk _ p)
    rwa [show e (Quotient.mk _ p) = p from hmk p] at this
  exact h₃.trans h₁.symm

/-- The unbent graphs accept every clock speed in `(0, 1]`. -/
theorem isSlowClock_graphTriple_zero {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    IsSlowClock (graphTriple 0) (2 / 5) c :=
  ⟨hc, by nlinarith, fun j S hS => by
    have e : graphTriple 0 j S 2 = S := by simp [graphTriple]
    rw [e]
    nlinarith [abs_nonneg (S - 1 / 2)]⟩

/-- Graphs over the time let the clocks speed up. -/
theorem slotsLink_isIsotopicMatching_speedUp (ht : ∀ v, StrictMono (t v)) (fw : Fin d → Bool)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hJ : ∀ v, IsSlotCurves (slotCurves (t v) (fw v) c (graphTriple 0)))
    (hK : ∀ v, IsSlotCurves (slotCurves (t v) (fw v) 1 (graphTriple 0))) :
    (slotsLink hJ).IsIsotopicMatching (slotsLink hK) (id : Fin N → Fin N) id := by
  set cu : ℝ → ℝ := fun u => c + Real.smoothTransition u * (1 - c) with hcu_def
  have hcu : ∀ u, 0 < cu u ∧ cu u ≤ 1 := fun u => by
    have h₀ := Real.smoothTransition.nonneg u
    have h₁ := Real.smoothTransition.le_one u
    constructor <;> simp only [hcu_def] <;> nlinarith
  have hu : ∀ u v, IsSlotCurves (slotCurves (t v) (fw v) (cu u) (graphTriple 0)) := fun u v =>
    isSlotCurves_slotCurves (ht v) (fw v) (isSlotTriple_graphTriple 0)
      (isSlowClock_graphTriple_zero (hcu u).1 (hcu u).2)
  have cd : ∀ v p, ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      slotCurves (t v) (fw v) (cu x.1) (graphTriple 0) p x.2 := fun v p =>
    contDiff_slotCurves (t v) (fw v) (D := fun _ => graphTriple 0) (c := cu)
      (fun j => (contDiff_graphTriple j).comp (f := fun x : ℝ × ℝ => ((0 : ℝ), x.2))
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd))
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))
      (fun u => (hcu u).1.ne') p
  exact isIsotopicMatching_slotsLink hJ hK
    (fun u v => slotCurves (t v) (fw v) (cu u) (graphTriple 0)) cd (fun u _ => hu u)
    (by simp [hcu_def]) (by simp [hcu_def])

/-- At full speed the graph over the time is the motion of the slot. -/
theorem slotCurves_graphTriple_one {t : Fin 3 → Fin N} (ht : StrictMono t) (fw : Bool)
    (hF : IsTripleMotion fun q τ => slotMotion q (if fw then τ else 1 - τ)) (p : Fin N) (s : ℝ) :
    slotCurves t fw 1 (graphTriple 0) p s = boxPoint ((tripleTrack ht hF).point p s) s := by
  show _ = boxPoint (tripleMotion t _ p s) s
  by_cases hp : ∃ q, t q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [slotCurves_apply ht.injective, tripleMotion_apply ht.injective]
    have e : localTime fw 1 s = if fw then s else 1 - s := by
      cases fw
      · simp [localTime, dirSign]; ring
      · simp [localTime, dirSign]
    have e₂ : 1 / 2 + dirSign fw * (localTime fw 1 s - 1 / 2) = s := by
      simpa using localTime_clock fw (one_ne_zero (α := ℝ)) s
    rw [← e]
    ext i
    fin_cases i <;> simp [squeezeCoords, graphTriple, boxPoint, slotMotion, squeezePoint]
    simpa using e₂
  · rw [slotCurves_of_ne (fun q e => hp ⟨q, e⟩), tripleMotion_of_ne (fun q e => hp ⟨q, e⟩)]

/-- Circles with fingers are, for slow clocks, a link isotopic to the closed track of their
slots, the circle at each position kept. -/
theorem exists_fingerCircles (t : Fin d → Fin 3 → Fin N) (ht : ∀ v, StrictMono (t v))
    (fw : Fin d → Bool) {G : ℝ → ℝ} (hG : IsFinger G) :
    ∃ c₀ > 0, ∀ c ∈ Ioc 0 c₀, ∃ (L : Canon.Link) (e : Fin N ≃ Fin L.numComponents),
      (∀ p θ, L.curve (e p) θ = circleCurve t fw c (fun _ => fingers fun _ => G) p θ) ∧
      ∀ (hF : ∀ v, IsTripleMotion fun q τ => slotMotion q (if fw v then τ else 1 - τ))
        (hd : (0 : ℝ) < d),
        L.IsIsotopicMatching
          ((Track.row (fun v => tripleTrack (ht v) (hF v)) (fun _ => rfl)
            fun _ => le_rfl).close d le_rfl hd).toLink e
          ((Track.row (fun v => tripleTrack (ht v) (hF v)) (fun _ => rfl)
            fun _ => le_rfl).close d le_rfl hd).componentOf := by
  set F₁ : ℝ → Fin 3 → ℝ → V := fun s => fingers fun _ b => (1 - s) * G b + s * standardFinger b
  have hF₁ : IsLineFamily F₁ := Canon.YGraphModel.isLineFamily_fingers (fun _ => hG)
    (fun _ => Canon.YGraphModel.isFinger_standardFinger)
  have stage : ∀ {F : ℝ → Fin 3 → ℝ → V}, IsLineFamily F → ∃ T, ∃ c₀ > 0,
      ∀ c ∈ Ioc 0 c₀, ∀ u ∈ Icc (0 : ℝ) 1,
        IsSlotTriple (lineTriple (F u)) T ∧ IsSlowClock (lineTriple (F u)) T c := by
    intro F hF
    obtain ⟨T, hT⟩ := exists_isSlotTriple_lineTriple hF
    obtain ⟨c₀, h₀, hc⟩ := exists_slowClock (fun u => lineTriple (F u)) (contDiff_lineTriple hF) T
    exact ⟨T, c₀, h₀, fun c hc' u hu => ⟨hT u hu, hc c hc' u hu⟩⟩
  obtain ⟨T₁, c₁, hc₁, s₁⟩ := stage hF₁
  obtain ⟨T₂, c₂, hc₂, s₂⟩ := stage Canon.YGraphModel.isLineFamily_retractThird
  obtain ⟨T₃, c₃, hc₃, s₃⟩ := stage Canon.YGraphModel.isLineFamily_retractFirst
  obtain ⟨T₄, c₄, hc₄, s₄⟩ := stage Canon.YGraphModel.isLineFamily_slide
  have cshear : ∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => graphTriple (1 - x.1) j x.2 := fun j =>
    (contDiff_graphTriple j).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  obtain ⟨c₅, hc₅, s₅⟩ := exists_slowClock (fun u => graphTriple (1 - u)) cshear (2 / 5)
  refine ⟨min (min (min c₁ c₂) (min c₃ c₄)) (min c₅ 1), by positivity, fun c hc => ?_⟩
  obtain ⟨hc0, hcle⟩ := hc
  simp only [le_min_iff] at hcle
  obtain ⟨⟨⟨l₁, l₂⟩, l₃, l₄⟩, l₅, l₆⟩ := hcle
  let Q : (Fin 3 → ℝ → V) → Fin d → Fin N → ℝ → V :=
    fun D v => slotCurves (t v) (fw v) c D
  -- one stage at a fixed speed
  have move : ∀ (D : ℝ → Fin 3 → ℝ → V) (T : ℝ),
      (∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => D x.1 j x.2) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsSlotTriple (D u) T ∧ IsSlowClock (D u) T c) →
      ∀ {A B : Fin 3 → ℝ → V}, D 0 = A → D 1 = B →
      ∃ (hA : ∀ v, IsSlotCurves (Q A v)) (hB : ∀ v, IsSlotCurves (Q B v)),
        (slotsLink hA).IsIsotopicMatching (slotsLink hB) (id : Fin N → Fin N) id := by
    intro D T hD h A B hA hB
    subst hA hB
    have hu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v, IsSlotCurves (Q (D u) v) := fun u hu v =>
      isSlotCurves_slotCurves (ht v) (fw v) (h u hu).1 (h u hu).2
    refine ⟨hu 0 (left_mem_Icc.2 zero_le_one), hu 1 (right_mem_Icc.2 zero_le_one),
      isIsotopicMatching_slotsLink _ _ (fun u => Q (D u)) (fun v p => ?_) hu rfl rfl⟩
    exact contDiff_slotCurves (t v) (fw v) hD contDiff_const (fun _ => hc0.ne') p
  obtain ⟨hA, hB, m₁⟩ := move (fun u => lineTriple (F₁ u)) T₁ (contDiff_lineTriple hF₁)
    (s₁ c ⟨hc0, l₁⟩) (A := lineTriple (fingers fun _ => G))
    (B := lineTriple (Canon.YGraphModel.retractThird 0))
    (by simp [F₁]) (by simp [F₁, Canon.YGraphModel.retractThird_zero])
  obtain ⟨_, hC, m₂⟩ := move (fun u => lineTriple (Canon.YGraphModel.retractThird u)) T₂
    (contDiff_lineTriple Canon.YGraphModel.isLineFamily_retractThird) (s₂ c ⟨hc0, l₂⟩)
    (A := lineTriple (Canon.YGraphModel.retractThird 0))
    (B := lineTriple (Canon.YGraphModel.retractFirst 0))
    rfl (by rw [Canon.YGraphModel.retractFirst_zero])
  obtain ⟨_, hE, m₃⟩ := move (fun u => lineTriple (Canon.YGraphModel.retractFirst u)) T₃
    (contDiff_lineTriple Canon.YGraphModel.isLineFamily_retractFirst) (s₃ c ⟨hc0, l₃⟩)
    (A := lineTriple (Canon.YGraphModel.retractFirst 0))
    (B := lineTriple (Canon.YGraphModel.slide 0))
    rfl (by rw [Canon.YGraphModel.slide_zero])
  obtain ⟨_, hI, m₄⟩ := move (fun u => lineTriple (Canon.YGraphModel.slide u)) T₄
    (contDiff_lineTriple Canon.YGraphModel.isLineFamily_slide) (s₄ c ⟨hc0, l₄⟩)
    (A := lineTriple (Canon.YGraphModel.slide 0)) (B := graphTriple 1) rfl lineTriple_slide_one
  obtain ⟨_, hJ, m₅⟩ := move (fun u => graphTriple (1 - u)) (2 / 5) cshear
    (fun u hu => ⟨isSlotTriple_graphTriple _, s₅ c ⟨hc0, l₅⟩ u hu⟩)
    (A := graphTriple 1) (B := graphTriple 0) (by simp) (by simp)
  refine ⟨slotsLink hA, Equiv.refl _, fun p θ => rfl, fun hF hd => ?_⟩
  have hK : ∀ v, IsSlotCurves (slotCurves (t v) (fw v) 1 (graphTriple 0)) := fun v =>
    isSlotCurves_slotCurves (ht v) (fw v) (isSlotTriple_graphTriple 0)
      (isSlowClock_graphTriple_zero one_pos le_rfl)
  exact (((((m₁.trans m₂).trans m₃).trans m₄).trans m₅).trans
    (slotsLink_isIsotopicMatching_speedUp ht fw hc0 l₆ hJ hK)).trans
    (slotsLink_isIsotopicMatching_row hK (fun v => tripleTrack (ht v) (hF v)) (fun _ => rfl)
      (fun _ => le_rfl) (fun v => slotCurves_graphTriple_one (ht v) (fw v) (hF v)) hd)

end Manifold3.GraphLink
