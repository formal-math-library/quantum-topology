/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.FlipPlan
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Static

/-!
# The shears that stand the spiders at rest upright

The flips of the excursions at rest are nine, two of them for any number of slits, and their
inverses.  Each takes its five rows from a flip of a crossing with the same signs, so no value of
a row vanishes along a leg and the later events are those of that table.  Only at the start may
two legs cross that do not cross there: the corners at rest decide this and who is in front.

## Main definitions

* `Cell.RestKind`, `Cell.restFlip`: the flips at rest.
* `Cell.RestKind.planIndex`, `Cell.RestKind.planBack`: the flip of a crossing with the same rows.
* `Cell.RestKind.crossing`: the crossing at the start.

## Main results

* `Cell.exists_restFlip`: every flip at rest is of one of the kinds.
* `Cell.restFlip_positive`, `Cell.heightForm_restFlip`: sign and height are those of the table.
* `Cell.exists_restGains`: the shears.
* `Cell.depth_rest_pos`, `Cell.across_rest_pos`, `Cell.across_rest_sidePair`,
  `Cell.depth_rest_crossing_lt`: the start.
-/

open RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip IsStage slots staticFlips staticWalks)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position mid halfWide peak)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (vertex)

/-- The kinds of flips at rest. -/
inductive RestKind : ℕ → Type
  | cornerLeft (n : ℕ) : RestKind n
  | cornerRight (n : ℕ) : RestKind n
  | middle : RestKind 0
  | lowRight : RestKind 1
  | highLeft : RestKind 1
  | sideLeft : RestKind 1
  | lowLeft : RestKind 1
  | sideRight : RestKind 1
  | highRight : RestKind 1

namespace RestKind

/-- The flip of a kind, on its way out. -/
def flip : {n : ℕ} → RestKind n → Flip (Vertex n) (4 * (n + 1))
  | _, .cornerLeft n => Stages.cornerLeft n
  | _, .cornerRight n => Stages.cornerRight n
  | _, .middle => Stages.middleFlip
  | _, .lowRight => Stages.lowRightFlip
  | _, .highLeft => Stages.highLeftFlip
  | _, .sideLeft => Stages.sideLeftFlip
  | _, .lowLeft => Stages.lowLeftFlip
  | _, .sideRight => Stages.sideRightFlip
  | _, .highRight => Stages.highRightFlip

variable {n : ℕ}

/-- The flip of a crossing with the same rows. -/
def planIndex : RestKind n → Fin 9
  | .cornerLeft _ | .cornerRight _ => 4
  | .lowLeft => 5
  | .highRight => 7
  | _ => 2

/-- Whether the flip of a crossing with the same rows is an inverse. -/
def planBack : RestKind n → Bool → Bool
  | .cornerLeft _, b | .cornerRight _, b | .middle, b | .sideLeft, b | .sideRight, b => !b
  | _, b => b

/-- The legs that cross at the start, the one behind first. -/
def crossing : RestKind n → List (Fin 4 × Fin 4)
  | .cornerLeft _ | .cornerRight _ => [(0, 3)]
  | .lowLeft => [(0, 2)]
  | .highRight => [(1, 3)]
  | _ => []

/-- The sign of the depth along a leg. -/
def depthSign : RestKind n → Fin 4 → ℝ
  | .cornerLeft _ | .lowRight | .lowLeft | .sideRight => ![-1, 1, 1, 1]
  | .middle => ![-1, -1, 1, 1]
  | _ => ![-1, -1, -1, 1]

/-- The sign of the place across along a leg at the start. -/
def acrossSign : RestKind n → Fin 4 → ℝ
  | .middle => ![1, -1, 1, -1]
  | s => -s.depthSign

end RestKind

variable {n : ℕ}

/-- The flip at rest of a kind, or its inverse. -/
def restFlip (s : RestKind n) (back : Bool) : Flip (Vertex n) (4 * (n + 1)) :=
  bif back then s.flip.back else s.flip

/-- The corners of a kind of flip at rest. -/
def restCorner (s : RestKind n) (m : Fin 4) : ℂ :=
  position (slots n) (s.flip.vertex m)

theorem position_restFlip (s : RestKind n) (back : Bool) :
    position (slots n) ∘ (restFlip s back).vertex = restCorner s := by
  cases back <;> rfl

/-- **Every flip at rest is of one of the kinds.** -/
theorem exists_restFlip {f : Flip (Vertex n) (4 * (n + 1))} (hf : f ∈ staticFlips n) :
    ∃ s back, f = restFlip s back := by
  have key : ∀ E ∈ staticWalks n, ∀ g ∈ E, ∃ s : RestKind n, g = s.flip := by
    intro E hE g hg
    match n with
    | 0 =>
      simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;> subst hg
      exacts [⟨.cornerLeft 0, rfl⟩, ⟨.cornerRight 0, rfl⟩, ⟨.middle, rfl⟩]
    | 1 =>
      simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      exacts [hg ▸ ⟨.cornerLeft 1, rfl⟩, hg ▸ ⟨.cornerRight 1, rfl⟩, hg ▸ ⟨.lowRight, rfl⟩,
        hg ▸ ⟨.highLeft, rfl⟩,
        hg.elim (fun h => h ▸ ⟨.cornerLeft 1, rfl⟩) fun h => h ▸ ⟨.sideLeft, rfl⟩,
        hg.elim (fun h => h ▸ ⟨.cornerLeft 1, rfl⟩) fun h => h ▸ ⟨.lowLeft, rfl⟩,
        hg.elim (fun h => h ▸ ⟨.cornerRight 1, rfl⟩) fun h => h ▸ ⟨.sideRight, rfl⟩,
        hg.elim (fun h => h ▸ ⟨.cornerRight 1, rfl⟩) fun h => h ▸ ⟨.highRight, rfl⟩]
    | m + 2 =>
      simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;> subst hg
      exacts [⟨.cornerLeft _, rfl⟩, ⟨.cornerRight _, rfl⟩]
  obtain ⟨E, hE, hf⟩ := List.mem_flatMap.1 hf
  rcases List.mem_append.1 hf with h | h
  · obtain ⟨s, hs⟩ := key E hE f h
    exact ⟨s, false, hs⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    obtain ⟨s, hs⟩ := key E hE g (List.mem_reverse.1 hg)
    exact ⟨s, true, congrArg Flip.back hs⟩

theorem restFlip_mem (s : RestKind n) (back : Bool) : restFlip s back ∈ staticFlips n := by
  cases s with
  | cornerLeft => rcases n with _ | _ | m <;> cases back <;>
      simp [staticFlips, staticWalks, restFlip, RestKind.flip]
  | cornerRight => rcases n with _ | _ | m <;> cases back <;>
      simp [staticFlips, staticWalks, restFlip, RestKind.flip]
  | _ => cases back <;> simp [staticFlips, staticWalks, restFlip, RestKind.flip]

/-- A flip at rest is made at a stage. -/
theorem exists_valid_restFlip (s : RestKind n) (back : Bool) :
    ∃ T, (restFlip s back).Valid T ∧ IsStage (slots n) T := by
  obtain ⟨d, -, -, hle, hst, hv⟩ := (Stages.runs_staticFlips n).1.exists_depth
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (restFlip_mem s back)
  exact ⟨_, e ▸ hv j hj, hst j hj.le (d j) ⟨le_rfl, hle j hj.le⟩⟩

/-- **The sign of a flip at rest is that of the table.** -/
theorem restFlip_positive (s : RestKind n) (back : Bool) :
    (restFlip s back).positive = (planFlip s.planIndex (s.planBack back)).positive := by
  cases s <;> cases back <;> rfl

/-- **The height of a flip at rest is the first row of the table.** -/
theorem heightForm_restFlip (s : RestKind n) (back : Bool) :
    heightForm (restFlip s back).order = realRow s.planIndex (s.planBack back) 0 := by
  rw [← heightForm_planFlip]
  refine congrArg vertexForm (funext fun m => ?_)
  cases s <;> cases back <;> fin_cases m <;> rfl

/-- The two later corners are above the two earlier ones. -/
theorem restCorner_im_lt (s : RestKind n) :
    (restCorner s 0).im + (restCorner s 1).im < (restCorner s 2).im + (restCorner s 3).im := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases s with
  | cornerLeft =>
    have h := abs_le.1 (Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl).1
    simp [restCorner, RestKind.flip, Stages.cornerLeft, Stages.quadFlip, position, peak] at h ⊢
    linarith
  | cornerRight =>
    have h := abs_le.1 (Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl).1
    simp [restCorner, RestKind.flip, Stages.cornerRight, Stages.quadFlip, position, peak] at h ⊢
    linarith
  | middle =>
    simp [restCorner, RestKind.flip, Stages.middleFlip, Stages.quadFlip, position, peak]
    norm_num
  | _ =>
    simp [restCorner, RestKind.flip, Stages.lowRightFlip, Stages.highLeftFlip,
      Stages.sideLeftFlip, Stages.lowLeftFlip, Stages.sideRightFlip, Stages.highRightFlip,
      Stages.quadFlip, Stages.position_slots_one]
    norm_num

/-- **The depth keeps the rows on their sides.** -/
theorem rowDet_rest (s : RestKind n) (back : Bool) {t : ℕ} (ht : t < 4) :
    0 < outward (planFlip s.planIndex (s.planBack back)).positive *
      ScreenShear.rowDet (depthForm (restCorner s))
        (realRow s.planIndex (s.planBack back)) t := by
  have h := restCorner_im_lt s
  rw [rowDet_depthForm _ _ _ ht]
  interval_cases t <;> cases s <;>
    simp [RestKind.planIndex, rowWeight, Fin.sum_univ_four] at h ⊢ <;> linarith

/-- **The shears of a flip at rest.** -/
theorem exists_restGains (s : RestKind n) (back : Bool) :
    ∃ g : ℕ → ℝ × ℝ, ∃ μ : ℕ → ℝ, μ 0 = 1 ∧ (∀ t ≤ 4, 0 < μ t) ∧ ∀ v, ∀ t < 4,
      ScreenShear.kept t (ScreenShear.state g (ScreenShear.read (depthForm (restCorner s))
          (acrossForm (restCorner s)) (heightForm (restFlip s back).order) v) t) =
        μ t * dot3 (realRow s.planIndex (s.planBack back) t) v ∧
      ScreenShear.moved t (ScreenShear.state g (ScreenShear.read (depthForm (restCorner s))
          (acrossForm (restCorner s)) (heightForm (restFlip s back).order) v) (t + 1)) =
        μ (t + 1) * dot3 (realRow s.planIndex (s.planBack back) (t + 1)) v ∧
      ScreenShear.moved (t + 1) (ScreenShear.state g (ScreenShear.read
          (depthForm (restCorner s)) (acrossForm (restCorner s))
          (heightForm (restFlip s back).order) v) (t + 1)) =
        μ t * dot3 (realRow s.planIndex (s.planBack back) t) v := by
  obtain ⟨T, hv, hT⟩ := exists_valid_restFlip s back
  have hD := outward_mul_det3_forms hv hT
  rw [position_restFlip, restFlip_positive, heightForm_restFlip] at hD
  rw [heightForm_restFlip]
  exact exists_planGains _ _ _ (fun t ht => rowDet_rest s back ht) hD

/-- **The depth does not vanish along a leg.** -/
theorem depth_rest_pos (s : RestKind n) (j : Fin 4) :
    0 < s.depthSign j * dot3 (depthForm (restCorner s)) (-vertex j) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [depthForm, dot3_vertexForm_neg, Fin.sum_univ_four]
  cases s with
  | cornerLeft =>
    have h := abs_le.1 (Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl).1
    fin_cases j <;> simp [restCorner, RestKind.depthSign, RestKind.flip, Stages.cornerLeft,
      Stages.quadFlip, position, peak] at h ⊢ <;> linarith
  | cornerRight =>
    have h := abs_le.1 (Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl).1
    fin_cases j <;> simp [restCorner, RestKind.depthSign, RestKind.flip, Stages.cornerRight,
      Stages.quadFlip, position, peak] at h ⊢ <;> linarith
  | middle =>
    fin_cases j <;> simp [restCorner, RestKind.depthSign, RestKind.flip, Stages.middleFlip,
      Stages.quadFlip, position, peak]
  | _ =>
    fin_cases j <;> simp [restCorner, RestKind.depthSign, RestKind.flip, Stages.lowRightFlip,
      Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip, Stages.sideRightFlip,
      Stages.highRightFlip, Stages.quadFlip, Stages.position_slots_one] <;> norm_num

/-- **The place across does not vanish along a leg at the start.** -/
theorem across_rest_pos (s : RestKind n) (j : Fin 4) :
    0 < s.acrossSign j * dot3 (acrossForm (restCorner s)) (-vertex j) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [acrossForm, dot3_vertexForm_neg, Fin.sum_univ_four]
  cases s with
  | cornerLeft =>
    obtain ⟨hi, hhi, hlo⟩ := Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl
    rw [abs_le] at hi
    fin_cases j <;> simp [restCorner, RestKind.acrossSign, RestKind.depthSign, RestKind.flip,
      Stages.cornerLeft, Stages.quadFlip, position, peak, mid, halfWide] at hi hhi hlo ⊢ <;>
      linarith
  | cornerRight =>
    obtain ⟨hi, hlo, hhi⟩ := Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl
    rw [abs_le] at hi
    fin_cases j <;> simp [restCorner, RestKind.acrossSign, RestKind.depthSign, RestKind.flip,
      Stages.cornerRight, Stages.quadFlip, position, peak, mid, halfWide] at hi hhi hlo ⊢ <;>
      linarith
  | middle =>
    fin_cases j <;> simp [restCorner, RestKind.acrossSign, RestKind.flip, Stages.middleFlip,
      Stages.quadFlip, position, peak, mid, halfWide] <;> norm_num
  | _ =>
    fin_cases j <;> simp [restCorner, RestKind.acrossSign, RestKind.depthSign, RestKind.flip,
      Stages.lowRightFlip, Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip,
      Stages.sideRightFlip, Stages.highRightFlip, Stages.quadFlip,
      Stages.position_slots_one] <;> norm_num

/-- Minus one at a pair that crosses at the start and one elsewhere. -/
def restCrossSign (s : RestKind n) (p q : Fin 4) : ℝ :=
  if (p, q) ∈ s.crossing ∨ (q, p) ∈ s.crossing then -1 else 1

/-- The table has no crossing at the start for the rows of a flip at rest: after the first shear
the pairs of legs on one side have the tabled order. -/
theorem slopeGap_rest_pos (s : RestKind n) (back : Bool) {p q : Fin 4}
    (h : (p, q) ∈ sidePairs s.planIndex) :
    0 < slopeGap s.planIndex (s.planBack back) 0 1 p q := by
  have h' := crossings_first s.planIndex (s.planBack back) p q h
  have e : crossSign s.planIndex 0 p q = 1 := by cases s <;> rfl
  rwa [e, one_mul] at h'

/-- **At the start the tabled order across is reversed exactly at a crossing.** -/
theorem across_rest_sidePair (s : RestKind n) {p q : Fin 4}
    (h : (p, q) ∈ sidePairs s.planIndex) :
    0 < restCrossSign s p q * (dot3 (acrossForm (restCorner s)) (-vertex p) -
      dot3 (acrossForm (restCorner s)) (-vertex q)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [acrossForm, dot3_vertexForm_neg, Fin.sum_univ_four]
  cases s with
  | cornerLeft =>
    obtain ⟨hi, hhi, hlo⟩ := Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl
    rw [abs_le] at hi
    simp [RestKind.planIndex, sidePairs] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [restCrossSign, RestKind.crossing, restCorner, RestKind.flip, Stages.cornerLeft,
        Stages.quadFlip, position, peak, mid, halfWide] at hi hhi hlo ⊢ <;> linarith
  | cornerRight =>
    obtain ⟨hi, hlo, hhi⟩ := Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl
    rw [abs_le] at hi
    simp [RestKind.planIndex, sidePairs] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [restCrossSign, RestKind.crossing, restCorner, RestKind.flip, Stages.cornerRight,
        Stages.quadFlip, position, peak, mid, halfWide] at hi hhi hlo ⊢ <;> linarith
  | middle =>
    simp [RestKind.planIndex, sidePairs] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [restCrossSign, RestKind.crossing, restCorner, RestKind.flip, Stages.middleFlip,
        Stages.quadFlip, position, peak, mid, halfWide] <;> norm_num
  | _ =>
    simp [RestKind.planIndex, sidePairs] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [restCrossSign, RestKind.crossing, restCorner, RestKind.flip, Stages.lowRightFlip,
        Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip, Stages.sideRightFlip,
        Stages.highRightFlip, Stages.quadFlip, Stages.position_slots_one] <;> norm_num

/-- **At a crossing at rest the tabled leg is in front.** -/
theorem depth_rest_crossing_lt (s : RestKind n) {b f : Fin 4} (h : (b, f) ∈ s.crossing) :
    dot3 (depthForm (restCorner s)) (-vertex b) <
      dot3 (depthForm (restCorner s)) (-vertex f) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [depthForm, dot3_vertexForm_neg, Fin.sum_univ_four]
  cases s with
  | cornerLeft =>
    simp [RestKind.crossing] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [restCorner, RestKind.flip, Stages.cornerLeft, Stages.quadFlip, position, peak]
    linarith
  | cornerRight =>
    simp [RestKind.crossing] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [restCorner, RestKind.flip, Stages.cornerRight, Stages.quadFlip, position, peak]
    linarith
  | _ =>
    simp [RestKind.crossing] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    simp [restCorner, RestKind.flip, Stages.lowLeftFlip, Stages.highRightFlip, Stages.quadFlip,
      Stages.position_slots_one] <;> norm_num

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
