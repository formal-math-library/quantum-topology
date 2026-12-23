/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedThreads

/-!
# The bands of the squashed runs

Between two levels a run is a thread where it passes a strand not of its layer.  At a triangle of
its layer the four legs go from the coupon to the levels, and at each height the left ones are on
the left.

## Main definitions

* `FurtherProofs.Orbifold.SquashedPicture.IsCorner`: a leg in the band of its triangle.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.exists_runnerLine`: a run passing a strand.
* `FurtherProofs.Orbifold.SquashedPicture.exists_band`: a triangle with its legs and strand.
* `FurtherProofs.Orbifold.SquashedPicture.corner_left`: the left legs are on the left.
* `FurtherProofs.Orbifold.SquashedPicture.segment_cases`: the bands take up all of a run.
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

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- A point of a segment up to a level is not beyond it. -/
theorem segment_le (c : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) {u : ℝ}
    (hu : u ∈ Icc 0 (P.crossTime c i m)) : (P.segment c i m u).2.1 ≤ P.runLevel m := by
  obtain ⟨-, hb, ha⟩ := P.crossTime_spec c i hm
  rcases hu.2.eq_or_lt with e | e
  · rcases Nat.eq_zero_or_pos m with rfl | h0
    · have := (P.levelPoint_zero c i).1
      rw [runLevel, if_pos rfl, e, ← levelPoint]
      exact this.le
    · rw [e, ← levelPoint, (ha h0).2.1]
  · exact (hb u ⟨hu.1, e⟩).le

/-- A point of a segment from a later level is not before it. -/
theorem segment_ge (c : Bool) (i : Fin 2) {m : ℕ} (h0 : 0 < m) (hm : m ≤ (regionOrder g).length)
    {u : ℝ} (hu : u ∈ Icc (P.crossTime c i m) 1) : P.runLevel m ≤ (P.segment c i m u).2.1 := by
  obtain ⟨-, e', ha⟩ := (P.crossTime_spec c i hm).2.2 h0
  rcases hu.1.eq_or_lt with e | e
  · rw [← e, ← levelPoint, e']
  · exact (ha u ⟨e, hu.2⟩).le

/-- A point of a run out of all rooms of its layer is at its depth. -/
theorem segment_depth (c : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : ∀ x : RegionIndex g, layerOf x = i →
      P.room ≤ |(P.segment c i m u).2.1 - rayPlace (.inl x)|) :
    layerSide i * (1 / 2 - (P.segment c i m u).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) := by
  obtain ⟨x, out, hx, t, ht, e⟩ := (P.isSegment c i hm).points u hu
  have := h x hx
  rw [e] at this ⊢
  rw [← hx]
  exact (P.leg_depth x c _ t ht).resolve_right fun h' => h'.1.not_ge this

/-- **A run at a strand not of its layer** is a thread between the levels, between the places
before and after. -/
theorem exists_runnerLine (c : Bool) {i : Fin 2} (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) :
    ∃ δ, ShowsThread E.figure (T, true) δ
        (runTime c (P.levelPoint c i m).2.2 (P.levelPoint c i (m + 1)).2.2) ∧
      δ (P.levelPoint c i m).2.2 = P.levelPoint c i m ∧
      δ (P.levelPoint c i (m + 1)).2.2 = P.levelPoint c i (m + 1) ∧
      (∀ z ∈ runTime c (P.levelPoint c i m).2.2 (P.levelPoint c i (m + 1)).2.2,
        layerSide i * (1 / 2 - (δ z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
        (δ z).2.1 ≤ P.runLevel (m + 1) ∧
        ∀ m' : Fin (regionOrder g).length, m' < m →
          rayPlace (regionOrder g)[m'] + P.gap < (δ z).2.1) ∧
      ∀ u ∈ Icc (P.crossTime c i m) (P.crossTime c i (m + 1)),
        (P.segment c i m u).2.2 ∈
            runTime c (P.levelPoint c i m).2.2 (P.levelPoint c i (m + 1)).2.2 ∧
          δ (P.segment c i m u).2.2 = P.segment c i m u := by
  have hm' : (m : ℕ) + 1 ≤ (regionOrder g).length := m.2
  obtain ⟨hseg, hlt⟩ := P.segment_succ c m hm
  have hS := P.isSegment c i m.2.le
  set θ := P.crossTime c i m with hθdef
  set θ' := P.crossTime c i (m + 1) with hθdef'
  have hθ : θ ∈ Icc (0 : ℝ) 1 := (P.crossTime_spec c i m.2.le).1
  have hθ' : θ' ∈ Icc (0 : ℝ) 1 := (P.crossTime_spec c i hm').1
  have hend : P.levelPoint c i (m + 1) = P.segment c i m θ' := by rw [levelPoint, hseg]
  have hsub : Icc θ θ' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hθ.1 hθ'.2
  obtain ⟨hp, hv⟩ := hS.shows.restrict hlt hsub
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1,
      0 < outward c * (deriv (fun u => P.segment c i m (θ + (θ' - θ) * u)) u).2.2 := fun u hu => by
    obtain ⟨hu', hd⟩ := hv u hu
    rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
    exact mul_pos (sub_pos.2 hlt) (hS.rises _ (hsub hu'))
  have hfree : IsFree E (P.segment c i m (θ + (θ' - θ) * 0)) := by
    rcases hS.stop with ⟨x, -, -, -, e, -⟩ | ⟨hall, -⟩
    · exact hS.shows.isFree zero_le_one (right_mem_Icc.2 zero_le_one) (e ▸ P.leg_free x c _)
        (hsub (hv 0 (left_mem_Icc.2 zero_le_one)).1)
    · rcases hS.start with ⟨x', -, -, -, e', -⟩ | ⟨hnone, -⟩
      · exact hS.shows.isFree zero_le_one (left_mem_Icc.2 zero_le_one) (e' ▸ P.leg_free x' c _)
          (hsub (hv 0 (left_mem_Icc.2 zero_le_one)).1)
      · obtain ⟨x', hx'⟩ := exists_layer (g := g) i
        exact absurd (hall x' hx') (hnone x' hx')
  obtain ⟨δ, hδ, heq, hcov⟩ := exists_thread_of_path hp hfree hrise
  rw [show (c == c) = true by simp] at hδ
  have e0 : P.segment c i m (θ + (θ' - θ) * 0) = P.levelPoint c i m := by
    rw [mul_zero, add_zero, hθdef, ← levelPoint]
  have e1 : P.segment c i m (θ + (θ' - θ) * 1) = P.levelPoint c i (m + 1) := by
    rw [mul_one, add_sub_cancel, hend]
  rw [e0, e1] at hδ hcov
  have hI : runTime c (P.levelPoint c i m).2.2 (P.levelPoint c i (m + 1)).2.2 =
      uIcc (P.levelPoint c i m).2.2 (P.levelPoint c i (m + 1)).2.2 := by
    have hlt' := P.levelSheet_lt c i m
    simp only [levelSheet, sheetTime] at hlt'
    unfold runTime
    cases c <;> simp [outward] at hlt' ⊢
    · rw [uIcc_of_ge (by linarith)]
    · rw [uIcc_of_le (by linarith)]
  rw [hI]
  refine ⟨δ, hδ, ?_, ?_, fun z hz => ?_, fun u hu => ?_⟩
  · rw [← e0]; exact heq 0 (left_mem_Icc.2 zero_le_one)
  · rw [← e1]; exact heq 1 (right_mem_Icc.2 zero_le_one)
  · obtain ⟨u, hu, rfl⟩ := hcov z hz
    rw [heq u hu]
    obtain ⟨hu', -⟩ := hv u hu
    have hin := hsub hu'
    have hle : (P.segment c i m (θ + (θ' - θ) * u)).2.1 ≤ P.runLevel (m + 1) := by
      rw [← hseg]
      exact P.segment_le c i hm' ⟨hin.1, hu'.2⟩
    have hge : ∀ m' : Fin (regionOrder g).length, m' < m →
        rayPlace (regionOrder g)[m'] + P.gap < (P.segment c i m (θ + (θ' - θ) * u)).2.1 :=
      fun m' hlt'' => ((P.runLevel_gap m.2.le m').1 hlt'').trans_le
        (P.segment_ge c i ((Nat.zero_le _).trans_lt hlt'') m.2.le ⟨hu'.1, hin.2⟩)
    refine ⟨P.segment_depth c i m.2.le hin fun x hx => ?_, hle, hge⟩
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x : RegionStrand g))
    rcases lt_trichotomy k (m : ℕ) with h | h | h
    · have := hge ⟨k, hk⟩ h
      simp only [Fin.getElem_fin, e] at this
      exact le_abs.2 (.inl (by linarith [P.room_lt]))
    · exact absurd hx (hm x (by subst h; simpa [Fin.getElem_fin] using e))
    · have := (P.runLevel_gap hm' ⟨k, hk⟩).2 h
      simp only [Fin.getElem_fin, e] at this
      exact le_abs.2 (.inr (by linarith [P.room_lt]))
  · have hne : θ' - θ ≠ 0 := (sub_pos.2 hlt).ne'
    have hw : (u - θ) / (θ' - θ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hu.1]) (sub_pos.2 hlt).le,
        (div_le_one (sub_pos.2 hlt)).2 (by linarith [hu.2])⟩
    have harg : θ + (θ' - θ) * ((u - θ) / (θ' - θ)) = u := by field_simp; ring
    have hval := heq _ hw
    rw [harg] at hval
    refine ⟨?_, hval⟩
    have hmono := strictMonoOn_of_sign (f := fun v => (P.segment c i m v).2.2) (c := outward c)
      (a := 0) (b := 1)
      (fun v hv => (hasDerivAt_components ((hS.shows v hv).1.differentiableAt (by simp))).2
        |>.differentiableAt)
      (fun v hv => by
        rw [(hasDerivAt_components ((hS.shows v (Ioo_subset_Icc_self hv)).1.differentiableAt
          (by simp))).2.deriv]
        exact hS.rises v (Ioo_subset_Icc_self hv))
    have a₁ := hmono.monotoneOn hθ (hsub hu) hu.1
    have a₂ := hmono.monotoneOn (hsub hu) hθ' hu.2
    rw [hend, show P.levelPoint c i m = P.segment c i m θ from rfl]
    cases c <;> simp [outward] at a₁ a₂
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)

/-- A point seen from a triangle, at the times of the layer, is in the room or out towards the
side, with a point of the leg out there that is no farther in time. -/
theorem near_cases {x : RegionIndex g} {c out : Bool} {p : ℝ × ℝ × ℝ}
    (h : P.IsNearSide x c out p) :
    (|p.2.1 - rayPlace (.inl x)| < P.room ∧
      ∃ t ∈ Icc (0 : ℝ) 1, p = P.leg x c (outLeg x out) t) ∨
    P.room ≤ outward out * (p.2.1 - rayPlace (.inl x)) ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      (P.leg x c (outLeg x out) t).2.1 ∈ Icc P.first P.last ∧
      P.room ≤ |(P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| ∧
      0 ≤ outward out * (sheetTime c p.2.2 - sheetTime c (P.leg x c (outLeg x out) t).2.2) := by
  rcases h with ⟨t, ht, e, hr⟩ | ⟨hf, t, ht, h₁, h₂, h₃⟩
  · obtain ⟨te, harm⟩ := P.exists_arm x c out
    rw [e] at hr
    have hte : t ≤ te := harm.covers t ht fun _ => by
      cases out
      · simpa using ((P.times _).1.trans (P.side_time x c false t ht hr).1).le
      · simpa using hr.2
    rcases harm.across t ⟨ht.1, hte⟩ with h | ⟨h, -⟩
    · exact .inl ⟨by rw [e]; exact h, t, ht, e⟩
    · refine .inr ⟨by rw [e]; exact h, t, ht, hr, ?_, by rw [e, sub_self, mul_zero]⟩
      cases out <;> simp [outward] at h
      · exact le_abs.2 (.inr (by linarith))
      · exact le_abs.2 (.inl h)
  · exact .inr ⟨hf, t, ht, h₁, h₂, h₃.le⟩

/-- **A leg in the band of its triangle**, from the coupon to a level. -/
structure IsCorner (c : Bool) (x : RegionIndex g) (m : Fin (regionOrder g).length) (j : Fin 4)
    (K : ℝ → ℝ × ℝ × ℝ) : Prop where
  shows : ShowsPath E.figure T (legCorner x c j).1 K (Icc 0 1)
  start : K 0 = P.leg x c j 0
  stop : sheetTime c (K 1).2.2 = P.levelSheet c (layerOf x)
    (if ((legCorner x c j).1 == cornerBent T sl c x (legCorner x c j)) = c then (m : ℕ) else m + 1)
  inside : ∀ u ∈ Ico (0 : ℝ) 1, P.levelSheet c (layerOf x) m < sheetTime c (K u).2.2 ∧
    sheetTime c (K u).2.2 < P.levelSheet c (layerOf x) (m + 1)
  off_box : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ a, (P.box x c a).2 ≠ (K u).2
  straight : cornerBent T sl c x (legCorner x c j) = false →
    ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward (legCorner x c j).1 * (deriv K u).2.2
  bent : cornerBent T sl c x (legCorner x c j) = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
    (∀ u ∈ Ico 0 t₀, 0 < outward (legCorner x c j).1 * (deriv K u).2.2) ∧
    (∀ u ∈ Ioc t₀ 1, outward (legCorner x c j).1 * (deriv K u).2.2 < 0) ∧
    iteratedDeriv 2 (fun u => (K u).2.2) t₀ ≠ 0 ∧
    ∀ u ∈ Ioc t₀ 1, |(K u).2.1 - rayPlace (.inl x)| < P.room ∧
      (∀ u' ∈ Icc 0 t₀, (K u').2.2 = (K u).2.2 →
        outward (legCorner x c j).2 * (K u').2.1 < outward (legCorner x c j).2 * (K u).2.1) ∧
      ∀ t' ∈ Icc (0 : ℝ) 1, let j' := outLeg x !(legCorner x c j).2
        (P.leg x c j' t').2.1 ∈ Icc P.first P.last → (P.leg x c j' t').2.2 = (K u).2.2 →
          outward (legCorner x c j).2 * (P.leg x c j' t').2.1 <
            outward (legCorner x c j).2 * (K u).2.1
  cases : ∀ u ∈ Icc (0 : ℝ) 1,
    (|(K u).2.1 - rayPlace (.inl x)| < P.room ∧ ∃ t ∈ Icc (0 : ℝ) 1, K u = P.leg x c j t) ∨
    (|(K u).2.1 - rayPlace (.inl x)| < P.room ∧ j = oldLeg x ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j',
      j' ≠ oldLeg x → |(P.leg x c j' t).2.1 - rayPlace (.inl x)| ≤ P.room →
        sheetTime c (K u).2.2 < sheetTime c (P.leg x c j' t).2.2) ∨
    ∃ out, j = outLeg x out ∧ P.room ≤ outward out * ((K u).2.1 - rayPlace (.inl x)) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, (P.leg x c (outLeg x out) t).2.1 ∈ Icc P.first P.last ∧
        P.room ≤ |(P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| ∧
        0 ≤ outward out * (sheetTime c (K u).2.2 - sheetTime c (P.leg x c (outLeg x out) t).2.2)
  side : ∀ out, j = outLeg x out → ∀ u ∈ Icc (0 : ℝ) 1,
    0 ≤ outward out * (sheetTime c (K u).2.2 - sheetTime c (P.leg x c (outLeg x out) 0).2.2)
  order : ∀ up, j = strandLeg x up → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (P.leg x c (outLeg x !up) t').2.1 ∈ Icc P.first P.last →
    P.room ≤ |(P.leg x c (outLeg x !up) t').2.1 - rayPlace (.inl x)| →
      0 < outward (!up) *
        (sheetTime c (P.leg x c (outLeg x !up) t').2.2 - sheetTime c (K u).2.2)
  bounds : ∀ u ∈ Icc (0 : ℝ) 1, (K u).2.1 ≤ P.last ∧
    (P.gap ≤ |(K u).2.1 - rayPlace (.inl x)| →
      layerSide (layerOf x) * (1 / 2 - (K u).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
    (∀ m' : Fin (regionOrder g).length, m' < m →
      rayPlace (regionOrder g)[m'] + P.gap < (K u).2.1) ∧
    ∀ m' : Fin (regionOrder g).length, m < m' →
      (K u).2.1 + P.gap < rayPlace (regionOrder g)[m']

/-- A point in the room of a triangle is apart from the other strands. -/
theorem near_bounds {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) {a : ℝ} (h : |a - rayPlace (.inl x)| < P.room) :
    a ≤ P.last ∧
      (∀ m' : Fin (regionOrder g).length, m' < m → rayPlace (regionOrder g)[m'] + P.gap < a) ∧
      ∀ m' : Fin (regionOrder g).length, m < m' → a + P.gap < rayPlace (regionOrder g)[m'] := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  refine ⟨by linarith [P.lt_last (.inl x), P.room_lt], fun m' hlt => ?_, fun m' hlt => ?_⟩ <;>
    have hp := rayPlace_lt hlt <;>
    have hs := P.gap_sep _ _ (fun e => hp.ne (congrArg rayPlace e)) <;>
    rw [hm] at hp hs <;> rw [abs_of_neg (sub_neg.2 hp)] at hs <;> linarith [P.room_lt]

/-- **The side leg in the band**: from the coupon along the segment to the level. -/
theorem exists_sideCorner (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (out : Bool) :
    ∃ K, P.IsCorner c x m (outLeg x out) K ∧
      K 1 = P.levelPoint c (layerOf x) (if out then (m : ℕ) + 1 else m) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, (if out then v ≤ P.crossTime c (layerOf x) (m + 1)
          else P.crossTime c (layerOf x) m ≤ v) →
        ∃ u ∈ Icc (0 : ℝ) 1,
          K u = P.segment c (layerOf x) (if out then (m : ℕ) + 1 else m) v := by
  set i := layerOf x with hi
  have hm' : (m : ℕ) + 1 ≤ (regionOrder g).length := m.2
  obtain ⟨e₁, n₁, e₂, n₂, hθ₁, hθ₂⟩ := P.segment_own c m hm rfl
  obtain ⟨hdir, hbent, -⟩ := outLeg_corner T sl x c out
  set k := (if out then (m : ℕ) + 1 else m) with hk
  have hkn : k ≤ (regionOrder g).length := by
    simp only [hk]; split_ifs <;> omega
  have hS := P.isSegment c i hkn
  have hθ := (P.crossTime_spec c i hkn).1
  -- the times from the coupon to the level
  set a : ℝ := if out then 0 else 1 with ha
  set b := P.crossTime c i k with hb
  have hab : 0 < outward out * (b - a) := by
    cases out <;> simp [hk, ha, hb, outward]
    · exact hθ₁
    · exact hθ₂
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    uIcc_subset_Icc (by simp only [ha]; split_ifs <;> simp) hθ (affine_mem hu)
  set K : ℝ → ℝ × ℝ × ℝ := fun u => P.segment c i k (a + (b - a) * u) with hK
  have hshows : ShowsPath E.figure T (out == c) K (Icc 0 1) :=
    hS.shows.comp (θ := fun u => a + (b - a) * u) fun u hu => ⟨affine_spec.1, hmem u hu, by
      rw [affine_spec.2, outward_beq]
      have := outward_mul_self c
      rw [show outward c * (outward out * outward c) * (b - a) =
        (outward c * outward c) * (outward out * (b - a)) by ring, this, one_mul]
      exact hab⟩
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, deriv K u = (b - a) • deriv (P.segment c i k) (a + (b - a) * u) :=
    fun u hu => by
      have h := (((hS.shows _ (hmem u hu)).1.differentiableAt (by simp)).hasDerivAt.scomp u
        ((affine_spec (a := a) (b := b)).1.differentiableAt (by simp)).hasDerivAt).deriv
      rw [affine_spec.2] at h
      exact h
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward (out == c) * (deriv K u).2.2 := fun u hu => by
    rw [hd u hu, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, outward_beq]
    have h := mul_pos hab (hS.rises _ (hmem u hu))
    linarith
  have hmono : ∀ {u u'}, u ∈ Icc (0 : ℝ) 1 → u' ∈ Icc (0 : ℝ) 1 → u < u' →
      0 < outward out * (sheetTime c (K u').2.2 - sheetTime c (K u).2.2) := by
    intro u u' hu hu' h
    have h1 := strictMonoOn_of_sign (f := fun u => (K u).2.2) (c := outward (out == c))
      (fun v hv => (hasDerivAt_components ((hshows v hv).1.differentiableAt (by simp))).2
        |>.differentiableAt)
      (fun v hv => by
        rw [(hasDerivAt_components ((hshows v (Ioo_subset_Icc_self hv)).1.differentiableAt
          (by simp))).2.deriv]
        exact hrise v (Ioo_subset_Icc_self hv)) hu hu' h
    simp only [outward_beq] at h1
    simp only [sheetTime]
    linarith
  have h0 : K 0 = P.leg x c (outLeg x out) 0 := by
    simp only [hK, mul_zero, add_zero]
    cases out
    · simpa [hk, ha] using e₁
    · simpa [hk, ha] using e₂
  have h1 : K 1 = P.levelPoint c i k := by simp [hK, hb, levelPoint]
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c out (K u) := fun u hu => by
    cases out
    · exact n₁ _ (hmem u hu)
    · exact n₂ _ (hmem u hu)
  have hstart := P.coupon_sheet x c
  have hband := fun j => P.band_of_between c m hm hi.symm (.inr (hstart.2.1 j))
  have hinside : ∀ u ∈ Ico (0 : ℝ) 1, P.levelSheet c i m < sheetTime c (K u).2.2 ∧
      sheetTime c (K u).2.2 < P.levelSheet c i (m + 1) := fun u hu => by
    have hlt := hmono (Ico_subset_Icc_self hu) (right_mem_Icc.2 zero_le_one) hu.2
    have hb0 := hband (outLeg x out)
    rw [h1, ← levelSheet] at hlt
    rw [← h0] at hb0
    rcases hu.1.eq_or_lt with e | e
    · rw [← e]; exact hb0
    · have hgt := hmono (left_mem_Icc.2 zero_le_one) (Ico_subset_Icc_self hu) e
      cases out <;> simp [hk, outward] at hlt hgt ⊢ <;> constructor <;> linarith [hb0.1, hb0.2]
  refine ⟨K, ⟨by rw [hdir]; exact hshows, h0, ?_, hinside, fun u hu p e => ?_,
    fun _ u hu => by rw [hdir]; exact hrise u hu, fun h => ?_, fun u hu => ?_,
    fun out' h u hu => ?_, fun up h => ?_, fun u hu => ?_⟩, h1, fun v hv hcond => ?_⟩
  · rw [h1, hdir, hbent, ← levelSheet, hk, hi]
    cases out <;> cases c <;> simp
  · -- the coupon is in the room and at the start of the leg
    rcases P.near_cases (hnear u (Ioc_subset_Icc_self hu)) with ⟨-, t, ht, et⟩ | ⟨hf, -⟩
    · rw [et] at e
      rcases ht.1.eq_or_lt with e0 | e0
      · have := hmono (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hu) hu.1
        rw [et, ← e0, h0, sub_self, mul_zero] at this
        exact lt_irrefl _ this
      · exact P.leg_off_box x c _ ⟨e0, ht.2⟩ p e
    · obtain ⟨-, l, r, lo, hi', hlr, -, hsub, hfun, -⟩ := P.box_mem x c
      have hpu : (P.box x c p).2.1 ∈
          Ioo (rayPlace (.inl x) - P.room) (rayPlace (.inl x) + P.room) :=
        hsub (by rw [hfun]; exact ⟨by nlinarith [p.2.1.1], by nlinarith [p.2.1.2]⟩)
      rw [e] at hpu
      cases out <;> simp [outward] at hf <;> linarith [hpu.1, hpu.2]
  · rw [hbent] at h; exact absurd h Bool.false_ne_true
  · rcases P.near_cases (hnear u hu) with h | h
    · exact .inl h
    · exact .inr (.inr ⟨out, rfl, h⟩)
  · obtain rfl : out' = out := by
      have := (leg_ne x).2.2
      cases out <;> cases out' <;> first | rfl | exact absurd h this | exact absurd h.symm this
    rcases hu.1.eq_or_lt with e | e
    · rw [← e, h0, sub_self, mul_zero]
    · have := hmono (left_mem_Icc.2 zero_le_one) hu e
      rw [h0] at this
      exact this.le
  · rcases strandLeg_or x up with e | e <;> rw [e] at h
    · exact absurd h ((leg_ne x).2.1 out).1
    · exact absurd h ((leg_ne x).2.1 out).2
  · have hv := hmem u hu
    have hlm : P.runLevel m + P.gap < rayPlace (.inl x) :=
      hm ▸ (P.runLevel_gap m.2.le m).2 le_rfl
    have hrm : rayPlace (.inl x) + P.gap < P.runLevel (m + 1) :=
      hm ▸ (P.runLevel_gap hm' m).1 (Nat.lt_succ_self _)
    have hlast := (P.runLevel_apart hm').1.2
    have hroom := P.room_lt
    have hcases : (∀ m' : Fin (regionOrder g).length, m' < m →
        rayPlace (regionOrder g)[m'] + P.gap < (K u).2.1) ∧
        (K u).2.1 ≤ P.last ∧ ∀ m' : Fin (regionOrder g).length, m < m' →
          (K u).2.1 + P.gap < rayPlace (regionOrder g)[m'] := by
      rcases P.near_cases (hnear u hu) with ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨p₁, p₂, p₃⟩ := P.near_bounds m hm h
        exact ⟨p₂, p₁, p₃⟩
      · cases out
        · simp [outward] at h
          have hle : (K u).2.1 < rayPlace (.inl x) := by linarith [P.room_pos]
          have hu' : a + (b - a) * u ∈ Icc b 1 := by
            have := affine_mem (a := a) (b := b) hu
            rw [uIcc_of_ge (by simpa [ha, hb, hk] using hθ₁.le)] at this
            simpa [ha] using this
          refine ⟨fun m' hlt => ((P.runLevel_gap m.2.le m').1 hlt).trans_le ?_,
            by linarith [P.lt_last (.inl x), P.gap_pos], fun m' hlt => ?_⟩
          · simpa [hK, hk] using P.segment_ge c i ((Nat.zero_le _).trans_lt hlt) m.2.le hu'
          · have := rayPlace_lt hlt
            rw [hm] at this
            have hs := P.gap_sep _ _ (fun e => this.ne (congrArg rayPlace e))
            rw [abs_of_neg (sub_neg.2 this)] at hs
            linarith [P.gap_pos]
        · simp [outward] at h
          have hge : rayPlace (.inl x) < (K u).2.1 := by linarith [P.room_pos]
          have hu' : a + (b - a) * u ∈ Icc 0 b := by
            have := affine_mem (a := a) (b := b) hu
            rw [uIcc_of_le (by simpa [ha, hb, hk] using hθ₂.le)] at this
            simpa [ha] using this
          have hle : (K u).2.1 ≤ P.runLevel (m + 1) := P.segment_le c i hm' hu'
          refine ⟨fun m' hlt => ?_, hle.trans hlast, fun m' hlt => ?_⟩
          · have := rayPlace_lt hlt
            rw [hm] at this
            have hs := P.gap_sep _ _ (fun e => this.ne (congrArg rayPlace e))
            rw [abs_of_neg (sub_neg.2 this)] at hs
            linarith [P.gap_pos]
          · linarith [(P.runLevel_gap hm' m').2 hlt]
    refine ⟨hcases.2.1, fun hgap => P.segment_depth c i hkn hv fun x' hx' => ?_, hcases.1,
      hcases.2.2⟩
    obtain ⟨k', hk', e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x' : RegionStrand g))
    rcases lt_trichotomy k' (m : ℕ) with h | h | h
    · have := hcases.1 ⟨k', hk'⟩ h
      simp only [Fin.getElem_fin, e] at this
      exact le_abs.2 (.inl (by simp only [hK] at this; linarith))
    · subst h
      rw [Fin.getElem_fin, e] at hm
      rw [Sum.inl_injective hm]
      exact hroom.le.trans hgap
    · have := hcases.2.2 ⟨k', hk'⟩ h
      simp only [Fin.getElem_fin, e] at this
      exact le_abs.2 (.inr (by simp only [hK] at this; linarith))
  · have hne : b - a ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact lt_irrefl _ hab
    refine ⟨(v - a) / (b - a), ?_, ?_⟩
    · cases out <;> simp [ha, hb, hk] at hcond hne ⊢
      · exact ⟨div_nonneg_of_nonpos (by linarith [hv.2]) (by linarith [hθ₁]),
          (div_le_one_of_neg (by linarith [hθ₁])).2 (by linarith)⟩
      · exact ⟨div_nonneg hv.1 hθ₂.le, (div_le_one hθ₂).2 hcond⟩
    · simp only [hK]
      congr 1
      field_simp
      ring

/-- **A triangle with its legs and its strand**: the four legs in the band, reaching the levels
and the strand, and the strand off the band. -/
theorem exists_band (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) :
    ∃ (δ : ℝ → ℝ × ℝ × ℝ) (K : Fin 4 → ℝ → ℝ × ℝ × ℝ),
      ShowsThread E.figure (regionFactor T sl (.inl x)) δ (P.strandSpan c (layerOf x) m) ∧
      (∀ z ∈ P.strandSpan c (layerOf x) m, |(δ z).2.1 - rayPlace (.inl x)| < P.gap ∧
        (sheetTime c z < P.fin →
          layerSide (layerOf x) * (1 / 2 - (δ z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10))) ∧
      (∀ j, P.IsCorner c x m j (K j)) ∧
      (∀ out, K (outLeg x out) 1 = P.levelPoint c (layerOf x) (if out then (m : ℕ) + 1 else m)) ∧
      (∀ out, ∀ v ∈ Icc (0 : ℝ) 1, (if out then v ≤ P.crossTime c (layerOf x) (m + 1)
          else P.crossTime c (layerOf x) m ≤ v) →
        ∃ u ∈ Icc (0 : ℝ) 1, K (outLeg x out) u =
          P.segment c (layerOf x) (if out then (m : ℕ) + 1 else m) v) ∧
      (∀ up, K (strandLeg x up) 1 = δ (K (strandLeg x up) 1).2.2) ∧
      (∀ z, sheetTime c z ∈ Ico P.fin (1 / 2) → δ z = P.endLine (.inl x) c z) ∧
      ∀ p : ℝ × ℝ × ℝ, P.cutTime 0 ≤ sheetTime c p.2.2 →
        ((∃ up, ∃ t ∈ Icc (0 : ℝ) 1, p = P.leg x c (strandLeg x up) t ∧
            p.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) ∨
          ∃ z, sheetTime c z ∈
            Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2) ∧ p = P.stem x c z) →
        (∃ up, ∃ u ∈ Icc (0 : ℝ) 1, p = K (strandLeg x up) u) ∨
          p.2.2 ∈ P.strandSpan c (layerOf x) m ∧ p = δ p.2.2 := by
  classical
  obtain ⟨δ, V, hδ, hδp, hV, hend, hcov⟩ := P.exists_strandLine c m hm
  choose S hS hS1 hScov using P.exists_sideCorner c m hm
  obtain ⟨hne, hne', hne''⟩ := leg_ne x
  set K : Fin 4 → ℝ → ℝ × ℝ × ℝ := fun j =>
    if j = oldLeg x then V false else if j = freshLeg x then V true
    else if j = outLeg x false then S false else S true with hK
  have hKv : ∀ up, K (strandLeg x up) = V up := fun up => by
    cases up
    · simp [hK, strandLeg]
    · simp [hK, strandLeg, hne.symm]
  have hKs : ∀ out, K (outLeg x out) = S out := fun out => by
    cases out
    · simp [hK, (hne' false).1, (hne' false).2]
    · simp [hK, (hne' true).1, (hne' true).2, hne''.symm]
  have hvert : ∀ up, P.IsCorner c x m (strandLeg x up) (V up) := fun up => by
    obtain ⟨hL, -⟩ := hV up
    have hj := strandLeg_or x up
    have hroom : ∀ u ∈ Icc (0 : ℝ) 1, |(V up u).2.1 - rayPlace (.inl x)| < P.room := hL.place
    refine ⟨hL.shows, hL.start, ?_, hL.inside, hL.off_box, hL.straight, fun h => ?_,
      fun u hu => ?_, fun out h => ?_, fun up' h => ?_, fun u hu => ?_⟩
    · rw [hL.stop]
      obtain ⟨h₁, h₂, -⟩ := vertical_corner T sl x c
      cases up
      · have e : ((legCorner x c (strandLeg x false)).1 ==
          cornerBent T sl c x (legCorner x c (strandLeg x false))) = c := h₁
        simp [e]
      · have e : ((legCorner x c (strandLeg x true)).1 ==
          cornerBent T sl c x (legCorner x c (strandLeg x true))) = !c := h₂
        cases c <;> simp [e]
    · obtain ⟨t₀, ht₀, hb, ha, hit, hcl⟩ := hL.bent h
      exact ⟨t₀, ht₀, hb, ha, hit, fun u hu =>
        ⟨hroom u ⟨ht₀.1.le.trans hu.1.le, hu.2⟩, hcl u hu⟩⟩
    · rcases hL.leg_or_below u hu with h | h
      · exact .inl ⟨hroom u hu, h⟩
      · cases up
        · exact .inr (.inl ⟨hroom u hu, rfl, h⟩)
        · -- the path of the fresh leg has nothing below the coupon
          exact .inl ⟨hroom u hu, hL.fresh rfl u hu⟩
    · rcases hj with e | e <;> rw [e] at h
      · exact absurd h.symm (hne' out).1
      · exact absurd h.symm (hne' out).2
    · obtain rfl : up' = up := by
        cases up <;> cases up' <;> simp [strandLeg] at h ⊢
        · exact hne h
        · exact hne h.symm
      exact hL.order
    · obtain ⟨p₁, p₂, p₃⟩ := P.near_bounds m hm (hroom u hu)
      exact ⟨p₁, fun h => absurd (P.room_lt.trans_le h) (hroom u hu).not_gt, p₂, p₃⟩
  refine ⟨δ, K, hδ, hδp, fun j => ?_, fun out => ?_, fun out => ?_, fun up => ?_, hend,
    fun p hp hor => ?_⟩
  · rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
    · simpa [hK, strandLeg] using hvert false
    · simpa [hK, hne.symm, strandLeg] using hvert true
    · rw [hKs]; exact hS false
    · rw [hKs]; exact hS true
  · rw [hKs]; exact hS1 out
  · rw [hKs]; exact hScov out
  · rw [hKv]; exact (hV up).2
  · rcases hor with ⟨up, t, ht, e, hw⟩ | ⟨z, hz, e⟩
    · rcases hcov up p hp (.inl ⟨t, ht, e, hw⟩) with ⟨u, hu, e'⟩ | h
      · exact .inl ⟨up, u, hu, by rw [hKv]; exact e'⟩
      · exact .inr h
    · rcases hcov false p hp (.inr ⟨rfl, z, hz, e⟩) with ⟨u, hu, e'⟩ | h
      · exact .inl ⟨false, u, hu, by rw [hKv]; exact e'⟩
      · exact .inr h

variable {P}

/-- **The left legs in a band are on the left** at each height. -/
theorem corner_left {c : Bool} {x : RegionIndex g} {m : Fin (regionOrder g).length}
    {K : Fin 4 → ℝ → ℝ × ℝ × ℝ} (hK : ∀ j, P.IsCorner c x m j (K j)) {j j' : Fin 4}
    (hj : (legCorner x c j).2 = false) (hj' : (legCorner x c j').2 = true) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (e : (K j u).2.2 = (K j' u').2.2) : (K j u).2.1 < (K j' u').2.1 := by
  -- two side legs are never at one height
  have sides : ∀ {o o' : Bool} {v v' : ℝ}, o ≠ o' → v ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 →
      (K (outLeg x o) v).2.2 ≠ (K (outLeg x o') v').2.2 := fun {o o' v v'} hne hv hv' he => by
    have h₁ := (hK (outLeg x o)).side o rfl v hv
    have h₂ := (hK (outLeg x o')).side o' rfl v' hv'
    have hlt := (P.coupon_sheet x c).1
    rw [he] at h₁
    cases o <;> cases o' <;> simp [outward] at hne h₁ h₂ <;> linarith
  -- a side leg out of the room and the leg at the strand on the other side
  have crossed : ∀ {o : Bool} {v v' : ℝ} {jv : Fin 4}, (legCorner x c (outLeg x o)).2 ≠ o →
      (legCorner x c jv).2 ≠ (legCorner x c (outLeg x o)).2 →
      v ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 →
      (∃ t ∈ Icc (0 : ℝ) 1, (P.leg x c (outLeg x o) t).2.1 ∈ Icc P.first P.last ∧
        P.room ≤ |(P.leg x c (outLeg x o) t).2.1 - rayPlace (.inl x)| ∧
        0 ≤ outward o * (sheetTime c (K (outLeg x o) v).2.2 -
          sheetTime c (P.leg x c (outLeg x o) t).2.2)) →
      (K (outLeg x o) v).2.2 ≠ (K jv v').2.2 := by
    intro o v v' jv hc hjv hv hv' ⟨t, ht, hr, hf, hs⟩ he
    have hside : ∀ o', jv ≠ outLeg x o' := fun o' ej => by
      subst ej
      exact sides (fun e' => hjv (by rw [e'])) hv hv' he
    have hup : jv = strandLeg x !o := by
      have hp := (corner_pairs T sl x c).1 o hc
      rcases crossingLeg_cases x jv with rfl | rfl | rfl | rfl
      · cases o
        · exact absurd (by simpa using hp) hjv
        · rfl
      · cases o
        · rfl
        · exact absurd (by simpa using hp) hjv
      · exact absurd rfl (hside false)
      · exact absurd rfl (hside true)
    have := (hK jv).order (!o) hup v' hv' t ht (by rw [Bool.not_not]; exact hr)
      (by rw [Bool.not_not]; exact hf)
    rw [Bool.not_not] at this
    rw [he] at hs
    linarith
  have hjj : j ≠ j' := fun h => by rw [h, hj'] at hj; exact absurd hj (by simp)
  rcases (hK j).cases u hu with ⟨hn, t, ht, et⟩ | ⟨hn, hold, hbelow⟩ | ⟨o, rfl, hf, hq⟩ <;>
    rcases (hK j').cases u' hu' with
      ⟨hn', t', ht', et'⟩ | ⟨hn', hold', hbelow'⟩ | ⟨o', rfl, hf', hq'⟩
  · rw [et, et'] at e ⊢
    rw [et] at hn
    rw [et'] at hn'
    exact P.leg_left x c j j' hj hj' t ht t' ht' (P.mem_range_of_near (hn.le.trans P.room_lt.le))
      (P.mem_range_of_near (hn'.le.trans P.room_lt.le)) e
  · rw [et] at e hn
    exact absurd (congrArg (sheetTime c) e)
      (hbelow' t ht j (hold' ▸ hjj) hn.le).ne'
  · by_cases hnat : (legCorner x c (outLeg x o')).2 = o'
    · rw [hj'] at hnat; subst hnat
      simp [outward] at hf'
      linarith [(abs_lt.1 hn).2]
    · exact absurd e.symm (crossed hnat (by rw [hj, hj']; simp) hu' hu hq')
  · rw [et'] at e hn'
    exact absurd (congrArg (sheetTime c) e)
      (hbelow t' ht' j' (hold ▸ hjj.symm) hn'.le).ne
  · exact absurd (hold.trans hold'.symm) hjj
  · by_cases hnat : (legCorner x c (outLeg x o')).2 = o'
    · rw [hj'] at hnat; subst hnat
      simp [outward] at hf'
      linarith [(abs_lt.1 hn).2]
    · exact absurd e.symm (crossed hnat (by rw [hj, hj']; simp) hu' hu hq')
  · by_cases hnat : (legCorner x c (outLeg x o)).2 = o
    · rw [hj] at hnat; subst hnat
      simp [outward] at hf
      linarith [(abs_lt.1 hn').1]
    · exact absurd e (crossed hnat (by rw [hj, hj']; simp) hu hu' hq)
  · by_cases hnat : (legCorner x c (outLeg x o)).2 = o
    · rw [hj] at hnat; subst hnat
      simp [outward] at hf
      linarith [(abs_lt.1 hn').1]
    · exact absurd e (crossed hnat (by rw [hj, hj']; simp) hu hu' hq)
  · exact absurd e (sides (fun h => hjj (by rw [h])) hu hu')

variable (P)

/-- **The bands take up all of a run.** -/
theorem segment_cases (c : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (∃ k : Fin (regionOrder g).length, (∀ x, (regionOrder g)[k] = .inl x → layerOf x ≠ i) ∧
      ∃ v ∈ Icc (P.crossTime c i k) (P.crossTime c i (k + 1)),
        P.segment c i m u = P.segment c i k v) ∨
    (∃ k : Fin (regionOrder g).length, ∃ x, (regionOrder g)[k] = .inl x ∧ layerOf x = i ∧
      ∃ out : Bool, ∃ v ∈ Icc (0 : ℝ) 1, (if out then v ≤ P.crossTime c i (k + 1)
          else P.crossTime c i k ≤ v) ∧
        P.segment c i m u = P.segment c i (if out then (k : ℕ) + 1 else k) v) ∨
    P.segment c i m u = P.levelPoint c i 0 ∨
      P.segment c i m u = P.levelPoint c i (regionOrder g).length := by
  have low : ∀ k ≤ (regionOrder g).length, ∀ v ∈ Icc 0 (P.crossTime c i k),
      (∃ k' : Fin (regionOrder g).length, (∀ x, (regionOrder g)[k'] = .inl x → layerOf x ≠ i) ∧
        ∃ w ∈ Icc (P.crossTime c i k') (P.crossTime c i (k' + 1)),
          P.segment c i k v = P.segment c i k' w) ∨
      (∃ k' : Fin (regionOrder g).length, ∃ x, (regionOrder g)[k'] = .inl x ∧ layerOf x = i ∧
        ∃ out : Bool, ∃ w ∈ Icc (0 : ℝ) 1, (if out then w ≤ P.crossTime c i (k' + 1)
            else P.crossTime c i k' ≤ w) ∧
          P.segment c i k v = P.segment c i (if out then (k' : ℕ) + 1 else k') w) ∨
      P.segment c i k v = P.levelPoint c i 0 := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      rw [P.crossTime_zero] at hv
      exact .inr (.inr (by rw [levelPoint, P.crossTime_zero, le_antisymm hv.2 hv.1]))
    | succ k ih =>
      intro hk v hv
      set k₀ : Fin (regionOrder g).length := ⟨k, hk⟩
      by_cases hown : ∃ x, (regionOrder g)[k₀] = .inl x ∧ layerOf x = i
      · obtain ⟨x, hx, hxi⟩ := hown
        exact .inr (.inl ⟨k₀, x, hx, hxi, true, v,
          ⟨hv.1, hv.2.trans (P.crossTime_spec c i hk).1.2⟩, by simpa using hv.2, by simp [k₀]⟩)
      · push Not at hown
        have hseg := (P.segment_succ c k₀ hown).1
        simp only [k₀] at hseg
        rw [hseg]
        rcases le_total v (P.crossTime c i k) with h | h
        · exact ih (Nat.le_of_succ_le hk) v ⟨hv.1, h⟩
        · exact .inl ⟨k₀, hown, v, ⟨h, hv.2⟩, rfl⟩
  rcases le_total u (P.crossTime c i m) with h | h
  · rcases low m hm u ⟨hu.1, h⟩ with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    clear low
    induction d generalizing m u with
    | zero =>
      simp only [add_zero] at hd
      subst hd
      rw [P.crossTime_last] at h
      exact .inr (.inr (.inr (by rw [levelPoint, P.crossTime_last, le_antisymm hu.2 h])))
    | succ d ih =>
      set k₀ : Fin (regionOrder g).length := ⟨m, by omega⟩
      by_cases hown : ∃ x, (regionOrder g)[k₀] = .inl x ∧ layerOf x = i
      · obtain ⟨x, hx, hxi⟩ := hown
        exact .inr (.inl ⟨k₀, x, hx, hxi, false, u, hu, by simpa using h, by simp [k₀]⟩)
      · push Not at hown
        have hseg := (P.segment_succ c k₀ hown).1
        simp only [k₀] at hseg
        rcases le_total u (P.crossTime c i (m + 1)) with h' | h'
        · exact .inl ⟨k₀, hown, u, ⟨h, h'⟩, rfl⟩
        · rw [← hseg]
          exact ih (m := m + 1) (by omega) hu h' (by omega)

end SquashedPicture

end FurtherProofs.Orbifold

end
