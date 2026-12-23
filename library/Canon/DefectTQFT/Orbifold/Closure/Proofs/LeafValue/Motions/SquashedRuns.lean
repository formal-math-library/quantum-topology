/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedArms

/-!
# The runs of the squashed layers

A run of a layer on a side of the middle time consists of segments from one of its triangles to
the next: the arms of the two side legs between them, one after the other.  A segment rises and
crosses once each level that is between its triangles and out of their rooms.  The levels of the
stairs are at the places in the middle between two strands, and before and after all.

## Main definitions

* `FurtherProofs.Orbifold.SquashedPicture.runLevel`: the places across of the levels.
* `FurtherProofs.Orbifold.SquashedPicture.IsNearSide`: a point of a run seen from a triangle.
* `FurtherProofs.Orbifold.SquashedPicture.IsSegment`: a segment of a run.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.exists_segments`: the segments of a run.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- Both layers have triangles. -/
theorem exists_layer (i : Fin 2) : ∃ x : RegionIndex g, layerOf x = i := by
  fin_cases i
  · exact ⟨.inr (0, false), by simp [layerOf, regionAbove]⟩
  · exact ⟨.inr (0, true), by simp [layerOf, regionAbove]⟩

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- The place across of the `m`-th level of a run. -/
def runLevel (m : ℕ) : ℝ :=
  if m = 0 then P.first else if h : m < (regionOrder g).length then
    (rayPlace ((regionOrder g)[m - 1]'((Nat.sub_le m 1).trans_lt h)) +
      rayPlace ((regionOrder g)[m]'h)) / 2
  else P.last

/-- **A level has a gap to the strands before it and to those after it.** -/
theorem runLevel_gap {m : ℕ} (hm : m ≤ (regionOrder g).length) (m' : Fin (regionOrder g).length) :
    ((m' : ℕ) < m → rayPlace (regionOrder g)[m'] + P.gap < P.runLevel m) ∧
      (m ≤ (m' : ℕ) → P.runLevel m + P.gap < rayPlace (regionOrder g)[m']) := by
  unfold runLevel
  split_ifs with h0 h
  · exact ⟨fun h => by omega, fun _ => P.first_lt _⟩
  · set a : Fin (regionOrder g).length := ⟨m - 1, (Nat.sub_le m 1).trans_lt h⟩
    set b : Fin (regionOrder g).length := ⟨m, h⟩
    have hab : a < b := by show m - 1 < m; omega
    have sep : 3 * P.gap < rayPlace (regionOrder g)[b] - rayPlace (regionOrder g)[a] := by
      have := rayPlace_lt hab
      have h3 := P.gap_sep _ _ fun e => this.ne (congrArg rayPlace e).symm.symm
      rwa [abs_of_neg (sub_neg.2 this), neg_sub] at h3
    have hg := P.gap_pos
    change ((m' : ℕ) < m → _ + P.gap < (rayPlace (regionOrder g)[a] +
        rayPlace (regionOrder g)[b]) / 2) ∧
      (m ≤ (m' : ℕ) → (rayPlace (regionOrder g)[a] + rayPlace (regionOrder g)[b]) / 2 + P.gap < _)
    refine ⟨fun hlt => ?_, fun hle => ?_⟩
    · have : rayPlace (regionOrder g)[m'] ≤ rayPlace (regionOrder g)[a] := by
        rcases (show m' ≤ a by show (m' : ℕ) ≤ m - 1; omega).eq_or_lt with e | e
        · subst e; exact le_rfl
        · exact (rayPlace_lt e).le
      linarith
    · have : rayPlace (regionOrder g)[b] ≤ rayPlace (regionOrder g)[m'] := by
        rcases (show b ≤ m' from hle).eq_or_lt with e | e
        · rw [← e]
        · exact (rayPlace_lt e).le
      linarith
  · exact ⟨fun _ => P.lt_last _, fun hle => by omega⟩

/-- **A level is apart from all strands and in the range of the runs.** -/
theorem runLevel_apart {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    P.runLevel m ∈ Icc P.first P.last ∧
      ∀ s : RegionStrand g, P.gap < |P.runLevel m - rayPlace s| := by
  refine ⟨?_, fun s => ?_⟩
  · unfold runLevel
    obtain ⟨x, -⟩ := exists_layer (g := g) 0
    have := P.first_lt (.inl x); have := P.lt_last (.inl x); have := P.gap_pos
    split_ifs with h0 h
    · constructor <;> linarith
    · set s₁ := (regionOrder g)[m - 1]
      set s₂ := (regionOrder g)[m]
      constructor <;>
        linarith [P.first_lt s₁, P.lt_last s₁, P.first_lt s₂, P.lt_last s₂]
    · constructor <;> linarith
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (mem_regionOrder s)
    obtain ⟨h₁, h₂⟩ := P.runLevel_gap hm ⟨k, hk⟩
    rcases lt_or_ge k m with h | h
    · have := h₁ h
      simp only [Fin.getElem_fin] at this
      exact lt_abs.2 (.inl (by linarith))
    · have := h₂ h
      simp only [Fin.getElem_fin] at this
      exact lt_abs.2 (.inr (by linarith))

/-- The levels increase. -/
theorem runLevel_lt {m m' : ℕ} (h : m < m') (hm' : m' ≤ (regionOrder g).length) :
    P.runLevel m < P.runLevel m' := by
  have h₁ := (P.runLevel_gap (h.le.trans hm') ⟨m, h.trans_le hm'⟩).2 le_rfl
  have h₂ := (P.runLevel_gap hm' ⟨m, h.trans_le hm'⟩).1 h
  linarith [P.gap_pos]

/-- **A leg starts at its coupon**, so its ribbon is no annulus. -/
theorem leg_free (x : RegionIndex g) (c : Bool) (j : Fin 4) : IsFree E (P.leg x c j 0) := by
  intro r s hs e
  obtain ⟨hbox, l₀, r₀, lo, hi, hlr, hlh, -, hfun, hleg⟩ := P.box_mem x c
  obtain ⟨k, hk⟩ := hbox
  have ek : ∀ a : unitSquare, E.plaque k a = P.box x c a := fun a =>
    congrFun (congrArg Prod.fst hk) a
  obtain ⟨⟨v, hv, e0⟩, -⟩ := hleg j
  set b : ℝ := bif (legCorner x c j).1 then hi else lo
  have hq : (((v - l₀) / (r₀ - l₀), (b - lo) / (hi - lo)) : ℝ × ℝ) ∈ unitSquare := by
    have hw : 0 < r₀ - l₀ := sub_pos.2 hlr
    have hh : 0 < hi - lo := sub_pos.2 hlh
    have hb : b ∈ Icc lo hi := by
      simp only [b]
      cases (legCorner x c j).1 <;> simp [hlh.le]
    exact ⟨⟨div_nonneg (by linarith [hv.1]) hw.le, (div_le_one hw).2 (by linarith [hv.2])⟩,
      ⟨div_nonneg (by linarith [hb.1]) hh.le, (div_le_one hh).2 (by linarith [hb.2])⟩⟩
  refine annular_eq_false_of_plaque hs (c := k) hq (e.trans ?_)
  show P.leg x c j 0 = E.plaque k ((⟨_, hq⟩ : unitSquare) : ℝ × ℝ)
  rw [ek ⟨_, hq⟩, hfun]
  rw [show P.leg x c j 0 = (1 / 2, v, b) from e0]
  have hw : r₀ - l₀ ≠ 0 := (sub_pos.2 hlr).ne'
  have hh : hi - lo ≠ 0 := (sub_pos.2 hlh).ne'
  simp only [Prod.mk.injEq, true_and]
  constructor <;> field_simp <;> ring

/-- **A point of a run seen from a triangle** on the side `out`: on its own leg within the range,
or out of its room and farther in time than such a point out of the room. -/
def IsNearSide (x : RegionIndex g) (c out : Bool) (p : ℝ × ℝ × ℝ) : Prop :=
  (∃ t ∈ Icc (0 : ℝ) 1, p = P.leg x c (outLeg x out) t ∧ p.2.1 ∈ Icc P.first P.last) ∨
    P.room ≤ outward out * (p.2.1 - rayPlace (.inl x)) ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      (P.leg x c (outLeg x out) t).2.1 ∈ Icc P.first P.last ∧
      P.room ≤ |(P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| ∧
      0 < outward out * (sheetTime c p.2.2 - sheetTime c (P.leg x c (outLeg x out) t).2.2)

/-- **A segment of the run** of the layer `i` on the side `c`, `S` being the triangles on its
left. -/
structure IsSegment (c : Bool) (i : Fin 2) (S : Set (RegionIndex g))
    (γ : ℝ → ℝ × ℝ × ℝ) : Prop where
  shows : ShowsPath E.figure T c γ (Icc 0 1)
  rises : ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward c * (deriv γ u).2.2
  time : ∀ u ∈ Icc (0 : ℝ) 1,
    P.cutTime i ≤ sheetTime c (γ u).2.2 ∧ sheetTime c (γ u).2.2 < P.high i
  points : ∀ u ∈ Icc (0 : ℝ) 1, ∃ x out, layerOf x = i ∧
    ∃ t ∈ Icc (0 : ℝ) 1, γ u = P.leg x c (outLeg x out) t
  crossing : ∀ v ∈ Icc P.first P.last, (∀ x, layerOf x = i →
      P.room < |v - rayPlace (.inl x)| ∧ (x ∈ S ↔ rayPlace (.inl x) < v)) →
    ∃ θ ∈ Ioc (0 : ℝ) 1, (γ θ).2.1 = v ∧ (∀ u ∈ Ico 0 θ, (γ u).2.1 < v) ∧
      ∀ u ∈ Ioc θ 1, v < (γ u).2.1
  start : (∃ x ∈ S, layerOf x = i ∧
      (∀ x' ∈ S, layerOf x' = i → rayPlace (.inl x') ≤ rayPlace (.inl x)) ∧
      γ 0 = P.leg x c (outLeg x true) 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c true (γ u)) ∨
    (∀ x, layerOf x = i → x ∉ S) ∧ (γ 0).2.1 < P.first ∧
      sheetTime c (γ 0).2.2 = P.cutTime i ∧ ∃ x, layerOf x = i ∧ IsRim x false ∧
        ∃ t ∈ Icc (0 : ℝ) 1, γ 0 = P.leg x c (outLeg x false) t
  stop : (∃ x, x ∉ S ∧ layerOf x = i ∧
      (∀ x', x' ∉ S → layerOf x' = i → rayPlace (.inl x) ≤ rayPlace (.inl x')) ∧
      γ 1 = P.leg x c (outLeg x false) 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c false (γ u)) ∨
    (∀ x, layerOf x = i → x ∈ S) ∧ (γ 1).2.1 = P.last ∧
      ∃ x, layerOf x = i ∧ IsRim x true ∧
        ∃ t ∈ Icc (0 : ℝ) 1, γ 1 = P.leg x c (outLeg x true) t
  covers : ∀ x, layerOf x = i → ∀ out : Bool, (x ∈ S ↔ out = true) →
    (∀ x', layerOf x' = i → (x' ∈ S ↔ out = true) →
      0 ≤ outward out * (rayPlace (.inl x) - rayPlace (.inl x'))) →
    ∀ t ∈ Icc (0 : ℝ) 1, (IsRim x out → if out then (P.leg x c (outLeg x out) t).2.1 ≤ P.last
        else P.cutTime i ≤ sheetTime c (P.leg x c (outLeg x out) t).2.2) →
      ∃ u ∈ Icc (0 : ℝ) 1, γ u = P.leg x c (outLeg x out) t

variable {P}

/-- **The arm of a side leg as a path**, from the coupon outwards. -/
theorem IsArm.path {x : RegionIndex g} {c out : Bool} {te : ℝ} (h : P.IsArm x c out te) :
    ShowsPath E.figure T (out == c) (fun u => P.leg x c (outLeg x out) (te * u)) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, te * u ∈ Icc 0 te ∧
        deriv (fun u => P.leg x c (outLeg x out) (te * u)) u =
          te • deriv (P.leg x c (outLeg x out)) (te * u) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, te * u ∈ Icc 0 te := fun u hu =>
    ⟨mul_nonneg h.mem.1.le hu.1, mul_le_of_le_one_right h.mem.1.le hu.2⟩
  have hsub : ∀ t ∈ Icc 0 te, t ∈ Icc (0 : ℝ) 1 ∩ {t | (P.leg x c (outLeg x out) t).2.2 ∈
      Icc (1 / 2 - P.fin) (1 / 2 + P.fin)} := fun t ht =>
    ⟨⟨ht.1, ht.2.trans h.mem.2⟩, P.window_of_sheet
      (((P.lev_pos.trans (P.cutTime_lt _).2).le).trans (h.time t ht).1)
      ((h.time t ht).2.trans (P.times _).2.2).le⟩
  have hs := P.leg_shows x c (outLeg x out)
  rw [(outLeg_corner T sl x c out).1] at hs
  refine ⟨hs.comp (θ := fun u => te * u) fun u hu =>
    ⟨by fun_prop, hsub _ (hmem u hu), ?_⟩, fun u hu => ⟨hmem u hu, ?_⟩⟩
  · rw [outward_mul_self, one_mul, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
    exact h.mem.1
  · have hd : HasDerivAt (fun u : ℝ => te * u) te u := by
      simpa using (hasDerivAt_id u).const_mul te
    exact (((hs _ (hsub _ (hmem u hu))).1.differentiableAt (by simp)).hasDerivAt.scomp u hd).deriv

/-- An arm crosses a level out of the room of its triangle towards its side. -/
theorem IsArm.across_level {x : RegionIndex g} {c out : Bool} {te : ℝ} (h : P.IsArm x c out te)
    {v : ℝ} (hv : v ∈ Icc P.first P.last) (hfar : P.room < |v - rayPlace (.inl x)|) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (e : (P.leg x c (outLeg x out) (te * u)).2.1 = v) :
    0 < outward out * (deriv (fun u => P.leg x c (outLeg x out) (te * u)) u).2.1 := by
  obtain ⟨ht, hd⟩ := h.path.2 u hu
  rw [hd, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_left_comm]
  refine mul_pos h.mem.1 ?_
  rcases h.across _ ht with h' | ⟨-, h'⟩
  · rw [e] at h'
    exact absurd h' hfar.not_gt
  · exact h' (e ▸ hv)

/-- The height along an arm rises towards its side. -/
theorem IsArm.rises_path {x : RegionIndex g} {c out : Bool} {te : ℝ} (h : P.IsArm x c out te)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < outward out * outward c *
      (deriv (fun u => P.leg x c (outLeg x out) (te * u)) u).2.2 := by
  obtain ⟨ht, hd⟩ := h.path.2 u hu
  rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
  exact mul_pos h.mem.1 (h.rises _ ht)

omit P in
/-- The derivative of a path run backwards. -/
theorem deriv_backwards (γ : ℝ → ℝ × ℝ × ℝ) (u : ℝ) :
    deriv (fun u => γ (1 - u)) u = -deriv γ (1 - u) :=
  deriv_comp_const_sub γ 1 u

/-- The time of a rising path increases. -/
theorem sheet_lt_of_rises {c : Bool} {γ : ℝ → ℝ × ℝ × ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward c * (deriv γ u).2.2) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (hlt : u < u') :
    sheetTime c (γ u).2.2 < sheetTime c (γ u').2.2 := by
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ u := fun u hu => by
    by_contra hn
    have := h u hu
    rw [deriv_zero_of_not_differentiableAt hn] at this
    simp at this
  have := strictMonoOn_of_sign (f := fun u => (γ u).2.2) (c := outward c)
    (fun u hu => (hasDerivAt_components (hd u hu)).2.differentiableAt)
    (fun u hu => by
      rw [(hasDerivAt_components (hd u (Ioo_subset_Icc_self hu))).2.deriv]
      exact h u (Ioo_subset_Icc_self hu)) hu hu' hlt
  simp only at this
  unfold sheetTime
  linarith

variable (P)

/-- **The segment from the cut to the first triangle.** -/
theorem exists_segment_first (c : Bool) {i : Fin 2} {S : Set (RegionIndex g)} {x : RegionIndex g}
    (hx : layerOf x = i) (hS : ∀ x' : RegionIndex g, layerOf x' = i → x' ∉ S)
    (hmin : ∀ x' : RegionIndex g, layerOf x' = i → rayPlace (.inl x) ≤ rayPlace (.inl x'))
    (hr : IsRim x false) : ∃ γ, P.IsSegment c i S γ := by
  obtain ⟨te, h⟩ := P.exists_arm x c false
  obtain ⟨hfirst, hcut⟩ := h.stop_left hr rfl
  have hshow := h.path.1.reverse
  rw [show (!(false == c)) = c by cases c <;> rfl] at hshow
  set L := P.leg x c (outLeg x false) with hL
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1,
      0 < outward c * (deriv (fun u => L (te * (1 - u))) u).2.2 := fun u hu => by
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [deriv_backwards (fun u => L (te * u)), Prod.snd_neg, Prod.snd_neg]
    have := h.rises_path hu'
    simp only [outward, Bool.false_eq_true, if_false, neg_mul] at this ⊢
    linarith
  have hstart : (L (te * (1 - 1))).2.1 ∈ Icc P.first P.last ∧
      |(L (te * (1 - 1))).2.1 - rayPlace (.inl x)| < P.room := by
    rw [sub_self, mul_zero]
    exact ⟨P.start_mem x c false, (P.side_start x c false).2⟩
  have hcross : ∀ v ∈ Icc P.first P.last, (∀ x', layerOf x' = i →
      P.room < |v - rayPlace (.inl x')| ∧ (x' ∈ S ↔ rayPlace (.inl x') < v)) →
      ∃ θ ∈ Ioc (0 : ℝ) 1, (L (te * (1 - θ))).2.1 = v ∧
        (∀ u ∈ Ico 0 θ, (L (te * (1 - u))).2.1 < v) ∧
        ∀ u ∈ Ioc θ 1, v < (L (te * (1 - u))).2.1 := fun v hv hgood => by
    obtain ⟨hfar, hiff⟩ := hgood x hx
    have hlt : v < rayPlace (.inl x) - P.room := by
      rcases lt_abs.1 hfar with h' | h'
      · exact absurd (hiff.2 (by linarith [P.room_pos])) (hS x hx)
      · linarith
    refine exists_crossing (f := fun u => (L (te * (1 - u))).2.1) zero_le_one
      (fun u hu => (hasDerivAt_components ((hshow u hu).1.differentiableAt (by simp))).1
        |>.differentiableAt) ?_ ?_ fun u hu e => ?_
    · simp only [sub_zero, mul_one]
      exact hfirst.trans_le hv.1
    · linarith [(abs_lt.1 hstart.2).1]
    · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [(hasDerivAt_components ((hshow u hu).1.differentiableAt (by simp))).1.deriv,
        deriv_backwards (fun u => L (te * u)), Prod.snd_neg, Prod.fst_neg]
      have := h.across_level hv hfar hu' e
      simp only [outward, Bool.false_eq_true, if_false, neg_mul] at this ⊢
      linarith
  refine ⟨fun u => L (te * (1 - u)), ⟨hshow, hrise, fun u hu => ?_, fun u hu => ?_, hcross,
    .inr ⟨hS, ?_, ?_, x, hx, hr, te * (1 - 0), ?_, rfl⟩, .inl ⟨x, hS x hx, hx,
      fun x' _ hx' => hmin x' hx', ?_, fun u hu => ?_⟩, fun x' hx' out hout hext t ht hcond => ?_⟩⟩
  · exact hx ▸ h.time _ (h.path.2 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1
  · have := (h.path.2 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1
    exact ⟨x, false, hx, _, ⟨this.1, this.2.trans h.mem.2⟩, rfl⟩
  · simpa using hfirst
  · simpa [hx] using hcut
  · simpa using ⟨h.mem.1.le, h.mem.2⟩
  · simp [hL]
  · -- before the first place a point is earlier than the crossing of it
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have ht := (h.path.2 _ hu').1
    by_cases hge : P.first ≤ (L (te * (1 - u))).2.1
    · refine .inl ⟨_, ⟨ht.1, ht.2.trans h.mem.2⟩, rfl, hge, ?_⟩
      rcases h.across _ ht with h' | ⟨h', -⟩
      · linarith [(abs_lt.1 h').2, P.lt_last (.inl x), P.room_lt]
      · simp only [outward, Bool.false_eq_true, if_false] at h'
        linarith [P.lt_last (.inl x), P.gap_pos, P.room_pos]
    · have hgood : ∀ x', layerOf x' = i → P.room < |P.first - rayPlace (.inl x')| ∧
          (x' ∈ S ↔ rayPlace (.inl x') < P.first) := fun x' hx' => by
        have := P.first_lt (.inl x')
        refine ⟨lt_abs.2 (.inr (by linarith [P.room_lt])), iff_of_false (hS x' hx') ?_⟩
        linarith [P.gap_pos]
      obtain ⟨θ, hθ, eθ, -, habove⟩ := hcross P.first ⟨le_rfl, by
        linarith [P.first_lt (.inl x), P.lt_last (.inl x), P.gap_pos]⟩ hgood
      have hlt : u < θ := by
        refine not_le.1 fun hle => hge ?_
        rcases hle.eq_or_lt with e | e
        · rw [← e, eθ]
        · exact (habove u ⟨e, hu.2⟩).le
      have hθ' := (h.path.2 (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩).1
      refine .inr ⟨?_, te * (1 - θ), ⟨hθ'.1, hθ'.2.trans h.mem.2⟩, ?_, ?_, ?_⟩
      · simp only [outward, Bool.false_eq_true, if_false]
        linarith [P.first_lt (.inl x), P.room_lt, not_le.1 hge]
      · rw [eθ]
        exact ⟨le_rfl, by linarith [P.first_lt (.inl x), P.lt_last (.inl x), P.gap_pos]⟩
      · rw [eθ]
        exact le_abs.2 (.inr (by linarith [P.first_lt (.inl x), P.room_lt]))
      · have := sheet_lt_of_rises hrise hu (Ioc_subset_Icc_self hθ) hlt
        simp only [outward, Bool.false_eq_true, if_false]
        linarith
  · have hout' : out = false := by simpa [hS x' hx'] using hout
    subst hout'
    have hxx : x' = x := by
      have h₁ := hext x hx (by simp [hS x hx])
      have h₂ := hmin x' hx'
      simp only [outward, Bool.false_eq_true, if_false] at h₁
      exact Sum.inl_injective (rayPlace_injective (le_antisymm (by linarith) h₂))
    subst hxx
    have hle := h.covers t ht (hx ▸ hcond)
    refine ⟨1 - t / te, ⟨?_, ?_⟩, ?_⟩
    · linarith [(div_le_one h.mem.1).2 hle]
    · linarith [div_nonneg ht.1 h.mem.1.le]
    · simp only [sub_sub_cancel, hL]
      rw [mul_div_cancel₀ _ h.mem.1.ne']

/-- **The segment from the last triangle to the last place.** -/
theorem exists_segment_last (c : Bool) {i : Fin 2} {S : Set (RegionIndex g)} {x : RegionIndex g}
    (hx : layerOf x = i) (hS : ∀ x' : RegionIndex g, layerOf x' = i → x' ∈ S)
    (hmax : ∀ x' : RegionIndex g, layerOf x' = i → rayPlace (.inl x') ≤ rayPlace (.inl x))
    (hr : IsRim x true) : ∃ γ, P.IsSegment c i S γ := by
  obtain ⟨te, h⟩ := P.exists_arm x c true
  have hlast := h.stop_right hr rfl
  have hshow := h.path.1
  rw [show (true == c) = c by cases c <;> rfl] at hshow
  set L := P.leg x c (outLeg x true) with hL
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1,
      0 < outward c * (deriv (fun u => L (te * u)) u).2.2 := fun u hu => by
    simpa [outward] using h.rises_path hu
  have hcross : ∀ v ∈ Icc P.first P.last, (∀ x', layerOf x' = i →
      P.room < |v - rayPlace (.inl x')| ∧ (x' ∈ S ↔ rayPlace (.inl x') < v)) →
      ∃ θ ∈ Ioc (0 : ℝ) 1, (L (te * θ)).2.1 = v ∧ (∀ u ∈ Ico 0 θ, (L (te * u)).2.1 < v) ∧
        ∀ u ∈ Ioc θ 1, v < (L (te * u)).2.1 := fun v hv hgood => by
    obtain ⟨hfar, hiff⟩ := hgood x hx
    have hlt : rayPlace (.inl x) + P.room < v := by
      rcases lt_abs.1 hfar with h' | h'
      · linarith
      · linarith [hiff.1 (hS x hx), P.room_pos]
    refine exists_crossing (f := fun u => (L (te * u)).2.1) zero_le_one
      (fun u hu => (hasDerivAt_components ((hshow u hu).1.differentiableAt (by simp))).1
        |>.differentiableAt) ?_ ?_ fun u hu e => ?_
    · simp only [mul_zero]
      linarith [(abs_lt.1 (P.side_start x c true).2).2]
    · simp only [mul_one]
      exact hlast ▸ hv.2
    · rw [(hasDerivAt_components ((hshow u hu).1.differentiableAt (by simp))).1.deriv]
      simpa [outward] using h.across_level hv hfar hu e
  refine ⟨fun u => L (te * u), ⟨hshow, hrise, fun u hu => hx ▸ h.time _ (h.path.2 u hu).1,
    fun u hu => ⟨x, true, hx, _, ⟨(h.path.2 u hu).1.1, (h.path.2 u hu).1.2.trans h.mem.2⟩, rfl⟩,
    hcross, .inl ⟨x, hS x hx, hx, fun x' _ hx' => hmax x' hx', ?_, fun u hu => ?_⟩,
    .inr ⟨hS, ?_, x, hx, hr, te * 1, ?_, rfl⟩, fun x' hx' out hout hext t ht hcond => ?_⟩⟩
  · simp [hL]
  · have ht := (h.path.2 u hu).1
    refine .inl ⟨_, ⟨ht.1, ht.2.trans h.mem.2⟩, rfl, ?_, ?_⟩
    · have := P.first_lt (.inl x)
      rcases h.across _ ht with h' | ⟨h', -⟩
      · linarith [(abs_lt.1 h').1, P.room_lt]
      · simp only [outward, if_true] at h'
        linarith [P.gap_pos, P.room_pos]
    · have hgood : ∀ x', layerOf x' = i → P.room < |P.last - rayPlace (.inl x')| ∧
          (x' ∈ S ↔ rayPlace (.inl x') < P.last) := fun x' hx' => by
        have := P.lt_last (.inl x')
        exact ⟨lt_abs.2 (.inl (by linarith [P.room_lt])),
          iff_of_true (hS x' hx') (by linarith [P.gap_pos])⟩
      obtain ⟨θ, hθ, eθ, hbelow, habove⟩ := hcross P.last ⟨by
        linarith [P.first_lt (.inl x), P.lt_last (.inl x), P.gap_pos], le_rfl⟩ hgood
      have hθ1 : θ = 1 := le_antisymm hθ.2 (not_lt.1 fun h1 =>
        (habove 1 ⟨h1, le_rfl⟩).ne' (by simpa using hlast))
      rcases hu.2.eq_or_lt with e | e
      · simp [e, hlast]
      · exact (hbelow u ⟨hu.1, hθ1 ▸ e⟩).le
  · simpa using hlast
  · simpa using ⟨h.mem.1.le, h.mem.2⟩
  · have hout' : out = true := by simpa [hS x' hx'] using hout
    subst hout'
    have hxx : x' = x := by
      have h₁ := hext x hx (by simp [hS x hx])
      have h₂ := hmax x' hx'
      simp only [outward, if_true] at h₁
      exact Sum.inl_injective (rayPlace_injective (le_antisymm h₂ (by linarith)))
    subst hxx
    have hle := h.covers t ht (hx ▸ hcond)
    refine ⟨t / te, ⟨div_nonneg ht.1 h.mem.1.le, (div_le_one h.mem.1).2 hle⟩, ?_⟩
    simp only [hL]
    rw [mul_div_cancel₀ _ h.mem.1.ne']

/-- **The segment between two neighbours in a layer.** -/
theorem exists_segment_between (c : Bool) {i : Fin 2} {S : Set (RegionIndex g)}
    {x x' : RegionIndex g} {l : Fin 3} (hx : layerOf x = i) (hx' : layerOf x' = i)
    (hl : regionAcross x (bif true == x.isLeft then leftIdx (regionAbove x)
      else rightIdx (regionAbove x)) = some (x', l))
    (hr : ¬ IsRim x true) (hr' : ¬ IsRim x' false) (hlt : rayPlace (.inl x) < rayPlace (.inl x'))
    (hS : ∀ x'' : RegionIndex g, layerOf x'' = i → (x'' ∈ S ↔
      rayPlace (.inl x'') ≤ rayPlace (.inl x)))
    (hnext : ∀ x'' : RegionIndex g, layerOf x'' = i → rayPlace (.inl x'') ≤ rayPlace (.inl x) ∨
      rayPlace (.inl x') ≤ rayPlace (.inl x'')) : ∃ γ, P.IsSegment c i S γ := by
  obtain ⟨te, h₁⟩ := P.exists_arm x c true
  obtain ⟨te', h₂⟩ := P.exists_arm x' c false
  obtain rfl := h₁.stop_inner hr
  obtain rfl := h₂.stop_inner hr'
  have hs₁ := h₁.path.1
  have hs₂ := h₂.path.1.reverse
  rw [show (true == c) = c by cases c <;> rfl] at hs₁
  rw [show (!(false == c)) = c by cases c <;> rfl] at hs₂
  set L := P.leg x c (outLeg x true) with hL
  set L' := P.leg x' c (outLeg x' false) with hL'
  obtain ⟨hjoin, hj₁, hj₂⟩ := P.side_join x c true x' l hl
  simp only [Bool.not_true, outward, if_true, one_mul] at hjoin hj₁ hj₂
  have hm : L (1 * 1) = L' (1 * (1 - 0)) := by simpa [hL, hL'] using hjoin
  have hfree : IsFree E (L (1 * 1)) := by
    refine ShowsPath.isFree zero_le_one hs₁ (left_mem_Icc.2 zero_le_one) ?_
      (right_mem_Icc.2 zero_le_one)
    simpa [hL] using P.leg_free x c (outLeg x true)
  obtain ⟨γ, σ, φ₁, φ₂, hγ, hJ⟩ := exists_joined hs₁ hs₂ hm hfree
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward c * (deriv γ u).2.2 := fun u hu => by
    rcases hJ.cases hu with ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩ <;> refine hf.height_pos ?_
    · simpa [outward] using h₁.rises_path ht
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := h₂.rises_path ht'
      rw [deriv_backwards (fun u => L' (1 * u)), Prod.snd_neg, Prod.snd_neg]
      simp only [outward, Bool.false_eq_true, if_false, neg_mul] at this ⊢
      linarith
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ u := fun u hu =>
    (hγ u hu).1.differentiableAt (by simp)
  have hends : γ 0 = L 0 ∧ γ 1 = L' 0 := ⟨by simpa using hJ.start.2, by simpa using hJ.stop.2⟩
  have hcross : ∀ v ∈ Icc P.first P.last, rayPlace (.inl x) + P.room < v →
      v < rayPlace (.inl x') - P.room →
      ∃ θ ∈ Ioc (0 : ℝ) 1, (γ θ).2.1 = v ∧ (∀ u ∈ Ico 0 θ, (γ u).2.1 < v) ∧
        ∀ u ∈ Ioc θ 1, v < (γ u).2.1 := fun v hv hv₁ hv₂ => by
    refine exists_crossing (f := fun u => (γ u).2.1) zero_le_one
      (fun u hu => (hasDerivAt_components (hd u hu)).1.differentiableAt) ?_ ?_ fun u hu e => ?_
    · rw [hends.1]
      linarith [(abs_lt.1 (P.side_start x c true).2).2]
    · rw [hends.2]
      linarith [(abs_lt.1 (P.side_start x' c false).2).1]
    · rw [(hasDerivAt_components (hd u hu)).1.deriv]
      rcases hJ.cases hu with ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩
      · rw [hf.eq] at e
        have := h₁.across_level hv (lt_abs.2 (.inl (by linarith))) ht e
        exact one_mul (deriv γ u).2.1 ▸ hf.across_pos (a := 1) (by simpa [outward] using this)
      · rw [hf.eq] at e
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have := h₂.across_level hv (lt_abs.2 (.inr (by linarith))) ht' e
        refine one_mul (deriv γ u).2.1 ▸ hf.across_pos (a := 1) ?_
        rw [deriv_backwards (fun u => L' (1 * u)), Prod.snd_neg, Prod.fst_neg]
        simp only [outward, Bool.false_eq_true, if_false, neg_mul] at this ⊢
        linarith
  -- the shared end separates the two arms
  have hσ := Ioo_subset_Icc_self hJ.mem
  have hJσ : γ σ = L 1 := by
    obtain ⟨u, hu, e⟩ := hJ.surj₁.superset (right_mem_Icc.2 (zero_le_one (α := ℝ)))
    have hle := hJ.mono₁.monotoneOn hu (right_mem_Icc.2 hσ.1) hu.2
    have hφ : φ₁ σ = 1 := le_antisymm
      (hJ.surj₁.subset (mem_image_of_mem _ (right_mem_Icc.2 hσ.1))).2 (by rwa [e] at hle)
    rw [(hJ.follows₁ σ (right_mem_Icc.2 hσ.1)).eq, hφ, one_mul]
  have hrange : (L 1).2.1 ∈ Icc P.first P.last := by
    have := P.first_lt (.inl x); have := P.lt_last (.inl x')
    have := P.room_pos; have := P.gap_pos
    constructor <;> linarith
  obtain ⟨θ, hθ, eθ, hbelow, habove⟩ :=
    hcross _ hrange (by linarith) (by linarith)
  have hθσ : θ = σ := by
    rcases lt_trichotomy θ σ with h' | h' | h'
    · exact absurd (habove σ ⟨h', hσ.2⟩) (by rw [hJσ]; exact lt_irrefl _)
    · exact h'
    · exact absurd (hbelow σ ⟨hσ.1, h'⟩) (by rw [hJσ]; exact lt_irrefl _)
  subst hθσ
  have hfirstPart : ∀ u ∈ Icc (0 : ℝ) θ, (γ u).2.1 ≤ (L 1).2.1 := fun u hu => by
    rcases hu.2.eq_or_lt with e | e
    · rw [e, eθ]
    · exact (hbelow u ⟨hu.1, e⟩).le
  have hsecondPart : ∀ u ∈ Icc θ (1 : ℝ), (L 1).2.1 ≤ (γ u).2.1 := fun u hu => by
    rcases hu.1.eq_or_lt with e | e
    · rw [← e, eθ]
    · exact (habove u ⟨e, hu.2⟩).le
  have hown₁ : ∀ u ∈ Icc (0 : ℝ) θ, ∃ t ∈ Icc (0 : ℝ) 1, γ u = L t := fun u hu =>
    ⟨φ₁ u, hJ.surj₁.subset (mem_image_of_mem _ hu), by rw [(hJ.follows₁ u hu).eq, one_mul]⟩
  have hown₂ : ∀ u ∈ Icc θ (1 : ℝ), ∃ t ∈ Icc (0 : ℝ) 1, γ u = L' t := fun u hu => by
    have := hJ.surj₂.subset (mem_image_of_mem _ hu)
    exact ⟨1 - φ₂ u, ⟨by linarith [this.2], by linarith [this.1]⟩,
      by rw [(hJ.follows₂ u hu).eq, one_mul]⟩
  have hfar : ∀ {u}, u ∈ Icc (0 : ℝ) 1 →
      rayPlace (.inl x) - P.room < (γ u).2.1 ∧ (γ u).2.1 < rayPlace (.inl x') + P.room := by
    intro u hu
    rcases le_total u θ with hle | hle
    · have h1 := hfirstPart u ⟨hu.1, hle⟩
      refine ⟨?_, by linarith [P.room_pos]⟩
      obtain ⟨t, ht, e⟩ := hown₁ u ⟨hu.1, hle⟩
      rcases h₁.across t ht with h' | ⟨h', -⟩
      · rw [e]; linarith [(abs_lt.1 h').1]
      · simp only [outward, if_true, one_mul, ← hL] at h'
        rw [e]; linarith [P.room_pos]
    · have h1 := hsecondPart u ⟨hle, hu.2⟩
      refine ⟨by linarith [P.room_pos], ?_⟩
      obtain ⟨t, ht, e⟩ := hown₂ u ⟨hle, hu.2⟩
      rcases h₂.across t ht with h' | ⟨h', -⟩
      · rw [e]; linarith [(abs_lt.1 h').2]
      · simp only [outward, Bool.false_eq_true, if_false, ← hL'] at h'
        rw [e]; linarith [P.room_pos]
  have hin : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → (γ u).2.1 ∈ Icc P.first P.last := fun {u} hu => by
    have := hfar hu
    have := P.first_lt (.inl x); have := P.lt_last (.inl x'); have := P.room_lt
    constructor <;> linarith
  refine ⟨γ, ⟨hγ, hrise, fun u hu => ?_, fun u hu => ?_, fun v hv hgood => ?_,
    .inl ⟨x, (hS x hx).2 le_rfl, hx, fun x'' h'' hx'' => (hS x'' hx'').1 h'', hends.1,
      fun u hu => ?_⟩,
    .inl ⟨x', fun h'' => ((hS x' hx').1 h'').not_gt hlt, hx',
      fun x'' h'' hx'' => (hnext x'' hx'').resolve_left fun hle => h'' ((hS x'' hx'').2 hle),
      hends.2, fun u hu => ?_⟩,
    fun x'' hx'' out hout hext t ht _ => ?_⟩⟩
  · rcases le_total u θ with hle | hle
    · obtain ⟨t, ht, e⟩ := hown₁ u ⟨hu.1, hle⟩
      rw [e]
      exact hx ▸ h₁.time t ht
    · obtain ⟨t, ht, e⟩ := hown₂ u ⟨hle, hu.2⟩
      rw [e]
      exact hx' ▸ h₂.time t ht
  · rcases le_total u θ with hle | hle
    · exact ⟨x, true, hx, hown₁ u ⟨hu.1, hle⟩⟩
    · exact ⟨x', false, hx', hown₂ u ⟨hle, hu.2⟩⟩
  · obtain ⟨hf, hiff⟩ := hgood x hx
    obtain ⟨hf', hiff'⟩ := hgood x' hx'
    have hp := hiff.1 ((hS x hx).2 le_rfl)
    have hp' : ¬ rayPlace (.inl x') < v := fun h'' => ((hS x' hx').1 (hiff'.2 h'')).not_gt hlt
    refine hcross v hv ?_ ?_
    · rw [abs_of_pos (sub_pos.2 hp)] at hf
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hp'))] at hf'
      linarith
  · rcases le_or_gt u θ with hle | hle
    · obtain ⟨t, ht, e⟩ := hown₁ u ⟨hu.1, hle⟩
      exact .inl ⟨t, ht, e, hin hu⟩
    · refine .inr ⟨?_, 1, right_mem_Icc.2 zero_le_one, hrange, ?_, ?_⟩
      · simp only [outward, if_true, one_mul]
        linarith [hsecondPart u ⟨hle.le, hu.2⟩]
      · exact le_abs.2 (.inl (by linarith))
      · have := sheet_lt_of_rises hrise (Ioc_subset_Icc_self hθ) hu hle
        rw [hJσ] at this
        simp only [outward, if_true, one_mul, ← hL]
        linarith
  · rcases le_or_gt θ u with hle | hle
    · obtain ⟨t, ht, e⟩ := hown₂ u ⟨hle, hu.2⟩
      exact .inl ⟨t, ht, e, hin hu⟩
    · refine .inr ⟨?_, 1, right_mem_Icc.2 zero_le_one, hjoin ▸ hrange, ?_, ?_⟩
      · simp only [outward, Bool.false_eq_true, if_false]
        linarith [hfirstPart u ⟨hu.1, hle.le⟩]
      · rw [← hjoin]
        exact le_abs.2 (.inr (by linarith))
      · have := sheet_lt_of_rises hrise hu (Ioc_subset_Icc_self hθ) hle
        rw [hJσ] at this
        rw [← hjoin]
        simp only [outward, Bool.false_eq_true, if_false]
        linarith
  · cases out
    · have hnot : x'' ∉ S := by simpa using hout
      have hxx : x'' = x' := by
        have h₁' := hext x' hx' (iff_of_false (fun h'' => ((hS x' hx').1 h'').not_gt hlt) (by simp))
        have h₂' := (hnext x'' hx'').resolve_left fun hle => hnot ((hS x'' hx'').2 hle)
        simp only [outward, Bool.false_eq_true, if_false] at h₁'
        exact Sum.inl_injective (rayPlace_injective (le_antisymm (by linarith) h₂'))
      subst hxx
      obtain ⟨u, hu, e⟩ := hJ.surj₂.superset
        (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact ⟨u, ⟨hθ.1.le.trans hu.1, hu.2⟩, by rw [(hJ.follows₂ u hu).eq, e]; simp [hL']⟩
    · have hin' : x'' ∈ S := by simpa using hout
      have hxx : x'' = x := by
        have h₁' := hext x hx (iff_of_true ((hS x hx).2 le_rfl) rfl)
        have h₂' := (hS x'' hx'').1 hin'
        simp only [outward, if_true] at h₁'
        exact Sum.inl_injective (rayPlace_injective (le_antisymm h₂' (by linarith)))
      subst hxx
      obtain ⟨u, hu, e⟩ := hJ.surj₁.superset ht
      exact ⟨u, ⟨hu.1, hu.2.trans hθ.2⟩, by rw [(hJ.follows₁ u hu).eq, e]; simp [hL]⟩

/-- **The segments of a run**, one for each set of triangles on the left of a level. -/
theorem exists_segments (c : Bool) (i : Fin 2) :
    ∃ Γ : Set (RegionIndex g) → ℝ → ℝ × ℝ × ℝ, ∀ m ≤ (regionOrder g).length,
      P.IsSegment c i {x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m}
        (Γ {x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m}) := by
  classical
  have key : ∀ m ≤ (regionOrder g).length,
      ∃ γ, P.IsSegment c i {x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m} γ := by
    intro m hm
    set v := P.runLevel m
    set S : Set (RegionIndex g) := {x | layerOf x = i ∧ rayPlace (.inl x) < v}
    set own : Finset (RegionIndex g) := Finset.univ.filter fun x => layerOf x = i
    obtain ⟨x₀, hx₀⟩ := exists_layer (g := g) i
    by_cases hne : (own.filter fun x => x ∈ S).Nonempty
    · obtain ⟨x, hxm, hmax⟩ := Finset.exists_max_image _
        (fun x : RegionIndex g => rayPlace (.inl x)) hne
      simp only [own, Finset.mem_filter, Finset.mem_univ, true_and] at hxm
      have hmax' : ∀ x', layerOf x' = i → x' ∈ S → rayPlace (.inl x') ≤ rayPlace (.inl x) :=
        fun x' h₁ h₂ => hmax x' (by simp [own, h₁, h₂])
      by_cases hr : IsRim x true
      · have hall : ∀ x' : RegionIndex g, layerOf x' = i →
            rayPlace (.inl x') ≤ rayPlace (.inl x) := by
          intro x' hx'
          have := rim_outermost hr x' (hx'.trans hxm.1.symm)
          simp only [outward, if_true] at this
          linarith
        exact P.exists_segment_last c hxm.1
          (fun x' hx' => ⟨hx', (hall x' hx').trans_lt hxm.2.2⟩) hall hr
      · obtain ⟨x', l, hl, hlay, hr', hpos, hnext⟩ := exists_neighbour hr
        simp only [outward, if_true, one_mul, sub_pos] at hpos
        have hx' : layerOf x' = i := hlay.trans hxm.1
        refine P.exists_segment_between c hxm.1 hx' hl hr hr' hpos
          (fun x'' hx'' => ⟨hmax' x'' hx'', fun h => ⟨hx'', h.trans_lt hxm.2.2⟩⟩) fun x'' hx'' => ?_
        have := hnext x'' (hx''.trans hxm.1.symm)
        simpa [outward, sub_nonpos, sub_nonneg] using this
    · have hnot : ∀ x, layerOf x = i → x ∉ S := fun x hx h => hne ⟨x, by simp [own, hx, h]⟩
      obtain ⟨x, hxm, hmin⟩ := Finset.exists_min_image own
        (fun x : RegionIndex g => rayPlace (.inl x)) ⟨x₀, by simp [own, hx₀]⟩
      simp only [own, Finset.mem_filter, Finset.mem_univ, true_and] at hxm
      have hmin' : ∀ x', layerOf x' = i → rayPlace (.inl x) ≤ rayPlace (.inl x') :=
        fun x' hx' => hmin x' (by simp [own, hx'])
      refine P.exists_segment_first c hxm hnot hmin' ?_
      by_contra hr
      obtain ⟨x', -, -, hlay, -, hpos, -⟩ := exists_neighbour hr
      simp only [outward, Bool.false_eq_true, if_false] at hpos
      linarith [hmin' x' (hlay.trans hxm)]
  refine ⟨fun S => if h : ∃ m ≤ (regionOrder g).length,
      {x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m} = S then
      (key h.choose h.choose_spec.1).choose
    else fun _ => 0, fun m hm => ?_⟩
  have h : ∃ m' ≤ (regionOrder g).length, ({x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m'} :
      Set (RegionIndex g)) = {x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m} := ⟨m, hm, rfl⟩
  simp only [dif_pos h]
  exact h.choose_spec.2.subst (motive := fun S => P.IsSegment c i S _)
    (key h.choose h.choose_spec.1).choose_spec

end SquashedPicture

end FurtherProofs.Orbifold

end
