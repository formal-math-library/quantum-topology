/-
The band ends at the points of a two-sided pattern of numbers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutSide
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatEndCells
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice

/-!
# The band ends at the points of a pattern

A point of the pattern of numbers with a choice of one of the two sides of the surface gives a
point a quarter of a gap off it on its edge.  It does not depend on the dart, two of these points
are one only for one point of the surface and one side, and at the points of a disc they lie at
one level of it.

## Main definitions and results

* `LowDimensionalTopology.Tower.bandSpot`: the point on the band end.
* `LowDimensionalTopology.Tower.bandSpot_eq_iff`: when two of them are one.
* `LowDimensionalTopology.Tower.discLevel_spotBary`: its level.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex StateCircles
open Simplicial (EdgeDart far apex ends_ne ends_flip_rot)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} (h : IsStageData V)

/-- The part of its edge before the band end at a point on the side `b`. -/
def spotRatio (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x)) (b : Bool) : ℝ :=
  ((p.2.1 : ℝ) + 1 + if b = s p then 1 / 4 else -(1 / 4)) / (h.edgePoints x p.1 + 1 : ℕ)

/-- The band end at a point on the side `b`, in the tetrahedron of the point. -/
def spotBary (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x)) (b : Bool) :
    Fin 4 → ℝ :=
  edgePoint (h.dartCoord p.1).2.1 (far (h.dartCoord p.1).2) (spotRatio h s p b)

/-- The band end at a point on the side `b`. -/
def bandSpot (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x)) (b : Bool) :
    Fin N → ℝ :=
  placeMap V (h.dartCoord p.1).1 (spotBary h s p b)

variable {s : Point (h.edgePoints x) → Bool} {p q : Point (h.edgePoints x)} {b b' : Bool}

/-- The end is inside its edge. -/
theorem spotRatio_mem (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x)) (b : Bool) :
    spotRatio h s p b ∈ Ioo (0 : ℝ) 1 := by
  have hp : (p.2.1 : ℝ) + 1 ≤ h.edgePoints x p.1 := by exact_mod_cast p.2.2
  have h0 : (0 : ℝ) ≤ p.2.1 := Nat.cast_nonneg _
  have hN : (0 : ℝ) < (h.edgePoints x p.1 + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
  unfold spotRatio
  rw [mem_Ioo, lt_div_iff₀ hN, div_lt_one hN]
  push_cast
  constructor <;> split_ifs <;> linarith

/-- The coordinates of the end are those of a point inside its edge. -/
theorem spotBary_spec (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x)) (b : Bool) :
    spotBary h s p b ∈ stdSimplex ℝ (Fin 4) ∧ ∀ c, spotBary h s p b c = 0 ↔
      c ≠ (h.dartCoord p.1).2.1 ∧ c ≠ far (h.dartCoord p.1).2 := by
  obtain ⟨hab, -, -⟩ := ends_ne (h.dartCoord p.1).2
  obtain ⟨hr₀, hr₁⟩ := spotRatio_mem h s p b
  obtain ⟨ea, eb, ec⟩ := edgePoint_apply hab (spotRatio h s p b)
  refine ⟨edgePoint_mem hab hr₀.le hr₁.le, fun c => ⟨fun hc => ⟨fun e => ?_, fun e => ?_⟩,
    fun hc => ec c hc.1 hc.2⟩⟩
  · rw [spotBary, e, ea] at hc
    linarith
  · rw [spotBary, e, eb] at hc
    linarith

variable (hx : IsLabelledNumbers V x)
include hx

/-- **The end is the same from the other end of the edge.** -/
theorem bandSpot_flipPoint (hs : (h.numbersPattern hx).IsCoorientation s)
    (p : Point (h.edgePoints x)) (b : Bool) :
    bandSpot h s ((h.numbersPattern hx).flipPoint p) b = bandSpot h s p b := by
  set q := (h.numbersPattern hx).flipPoint p with hq
  have e₁ : q.1 = h.simplicialComplex.flip p.1 := Pattern.fst_flipPoint _ _
  have e₂ : q.2.1 = h.edgePoints x p.1 - 1 - p.2.1 := Pattern.val_flipPoint _ _
  have e₃ : s q = !s p := hs.flip p
  have hd : h.dartCoord q.1 = ((h.dartCoord p.1).1, Simplicial.flip (h.dartCoord p.1).2) := by
    rw [e₁, h.dartCoord_flip]
  have hc : h.edgePoints x q.1 = h.edgePoints x p.1 := by rw [e₁, h.edgePoints_flip]
  have hr : spotRatio h s q b = 1 - spotRatio h s p b := by
    have hp := p.2.2
    have hN : (0 : ℝ) < (h.edgePoints x p.1 + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
    rw [spotRatio, spotRatio, e₂, e₃, hc, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN.ne',
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    cases b <;> cases s p <;> norm_num <;> ring
  rw [bandSpot, bandSpot, spotBary, spotBary, hd, hr]
  dsimp only
  rw [(ends_flip_rot _).1, (ends_flip_rot _).2.1, edgePoint_comm]

/-- **The end is the same from the glued region.** -/
theorem bandSpot_gluePoint (hs : (h.numbersPattern hx).IsCoorientation s)
    (p : Point (h.edgePoints x)) (b : Bool) :
    bandSpot h s ((h.numbersPattern hx).gluePoint p) b = bandSpot h s p b := by
  by_cases hk : h.simplicialComplex.kind p.1 = .glued
  swap
  · rw [(h.numbersPattern hx).gluePoint_eq_self hk]
  set q := (h.numbersPattern hx).gluePoint p with hq
  have e₁ : q.1 = h.simplicialComplex.glue p.1 := Pattern.fst_gluePoint _ _
  have e₂ : q.2.1 = h.edgePoints x p.1 - 1 - p.2.1 :=
    Pattern.val_gluePoint (P := h.numbersPattern hx) hk
  have e₃ : s q = !s p := hs.glue p hk
  have hc : h.edgePoints x q.1 = h.edgePoints x p.1 := by rw [e₁, h.edgePoints_glue hx]
  have hr : spotRatio h s q b = 1 - spotRatio h s p b := by
    have hp := p.2.2
    have hN : (0 : ℝ) < (h.edgePoints x p.1 + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
    rw [spotRatio, spotRatio, e₂, e₃, hc, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN.ne',
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    cases b <;> cases s p <;> norm_num <;> ring
  obtain ⟨t, π, h₁, h₂, h₃, -, hπ⟩ := h.exists_dartCoord_glue p.1 hk
  rw [← e₁] at h₁ h₂ h₃
  rw [bandSpot, bandSpot, spotBary, spotBary, hr, placeMap_edgePoint, placeMap_edgePoint, h₁, h₂,
    h₃, hπ _ (ends_ne _).2.1, hπ _ (ends_ne _).2.2, sub_sub_cancel, add_comm]

/-- Ends along a circle of the two involutions at one edge are one. -/
theorem bandSpot_eq_of_circle (hs : (h.numbersPattern hx).IsCoorientation s)
    (he : circleSetoid (h.numbersPattern hx).flipPoint (h.numbersPattern hx).gluePoint p q)
    (b : Bool) : bandSpot h s p b = bandSpot h s q b :=
  circleSetoid_le (r := Setoid.ker fun z => bandSpot h s z b)
    (fun z => (bandSpot_flipPoint h hx hs z b).symm)
    (fun z => (bandSpot_gluePoint h hx hs z b).symm) he

/-- **Two ends that are one lie on one edge with one number.** -/
theorem exists_aligned (hs : (h.numbersPattern hx).IsCoorientation s)
    (he : bandSpot h s p b = bandSpot h s q b') :
    ∃ r, (r = q ∨ r = (h.numbersPattern hx).flipPoint q) ∧
      V (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 = V (h.dartCoord r.1).1 (h.dartCoord r.1).2.1 ∧
      V (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) =
        V (h.dartCoord r.1).1 (far (h.dartCoord r.1).2) ∧
      r.2.1 = p.2.1 ∧ (b = s p ↔ b' = s r) := by
  suffices key : ∀ r : Point (h.edgePoints x),
      V (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 = V (h.dartCoord r.1).1 (h.dartCoord r.1).2.1 →
      V (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) =
        V (h.dartCoord r.1).1 (far (h.dartCoord r.1).2) →
      spotRatio h s p b = spotRatio h s r b' → r.2.1 = p.2.1 ∧ (b = s p ↔ b' = s r) by
    obtain ⟨hp₀, hp₁⟩ := spotRatio_mem h s p b
    rcases label_eq_of_placeMap_eq hx (ends_ne (h.dartCoord p.1).2).1
      (ends_ne (h.dartCoord q.1).2).1 hp₀ hp₁ he with ⟨ha, hb, hr⟩ | ⟨ha, hb, hr⟩
    · exact ⟨q, Or.inl rfl, ha, hb, key q ha hb hr⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      set r := (h.numbersPattern hx).flipPoint q with hr'
      have hd : h.dartCoord r.1 = ((h.dartCoord q.1).1, Simplicial.flip (h.dartCoord q.1).2) := by
        rw [hr', Pattern.fst_flipPoint, h.dartCoord_flip]
      have ha' : V (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 =
          V (h.dartCoord r.1).1 (h.dartCoord r.1).2.1 := by rw [hd, (ends_flip_rot _).1]; exact ha
      have hb' : V (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) =
          V (h.dartCoord r.1).1 (far (h.dartCoord r.1).2) := by
        rw [hd, (ends_flip_rot _).2.1]; exact hb
      refine ⟨ha', hb', key r ha' hb' ?_⟩
      have hflip : bandSpot h s r b' = bandSpot h s q b' := bandSpot_flipPoint h hx hs q b'
      rw [← he] at hflip
      have := congrFun hflip (V (h.dartCoord p.1).1 (far (h.dartCoord p.1).2))
      obtain ⟨-, ep, -⟩ := edgePoint_apply (ends_ne (h.dartCoord p.1).2).1 (spotRatio h s p b)
      obtain ⟨-, er, -⟩ := edgePoint_apply (ends_ne (h.dartCoord r.1).2).1 (spotRatio h s r b')
      conv_lhs at this => rw [bandSpot, hb', placeMap_apply_label hx.label_injective, spotBary, er]
      rw [bandSpot, placeMap_apply_label hx.label_injective, spotBary, ep] at this
      exact this.symm
  intro r ha hb hr
  have hg : h.edgePoints x p.1 + 1 = h.edgePoints x r.1 + 1 := by
    rw [← h.edgeGaps_dart, ← h.edgeGaps_dart]
    exact hx.edgeGaps_eq _ _ _ _ _ _ ha hb
  rw [spotRatio, spotRatio, ← hg, div_left_inj' (by positivity)] at hr
  by_cases h₁ : b = s p <;> by_cases h₂ : b' = s r <;> simp only [h₁, h₂, if_true, if_false] at hr
  · exact ⟨Nat.cast_injective (R := ℝ) (by linarith), iff_of_true h₁ h₂⟩
  · exfalso
    have h2 : ((2 * r.2.1 : ℕ) : ℝ) = ((2 * p.2.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  · exfalso
    have h2 : ((2 * p.2.1 : ℕ) : ℝ) = ((2 * r.2.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  · exact ⟨Nat.cast_injective (R := ℝ) (by linarith), iff_of_false h₁ h₂⟩

/-- An end in the tetrahedron of a point that is an end of that point is the point or its flip. -/
theorem eq_or_eq_flipPoint (hs : (h.numbersPattern hx).IsCoorientation s)
    (he : bandSpot h s p b = bandSpot h s q b')
    (ht : (h.dartCoord p.1).1 = (h.dartCoord q.1).1) :
    q = p ∨ q = (h.numbersPattern hx).flipPoint p := by
  obtain ⟨r, hr, ha, hb, hi, -⟩ := exists_aligned h hx hs he
  have htr : (h.dartCoord r.1).1 = (h.dartCoord p.1).1 := by
    rcases hr with rfl | rfl
    · exact ht.symm
    · rw [Pattern.fst_flipPoint, h.dartCoord_flip]; exact ht.symm
  rw [htr] at ha hb
  obtain rfl : r = p := Point.ext_val ((Simplicial.edgeDartEquiv n).injective (Prod.ext htr
    (Simplicial.eq_of_fst_eq_far_eq _ _ (hx.label_injective _ ha).symm
      (hx.label_injective _ hb).symm))) hi
  rcases hr with rfl | hr
  · exact Or.inl rfl
  · exact Or.inr (by rw [hr, Pattern.flipPoint_flipPoint])

variable (hlink : IsEdgeLinked V)
include hlink

/-- **Points of one number on the darts with one pair of labels are one point of the surface.** -/
theorem circleSetoid_of_labels
    (ha : V (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 = V (h.dartCoord q.1).1 (h.dartCoord q.1).2.1)
    (hb : V (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) =
      V (h.dartCoord q.1).1 (far (h.dartCoord q.1).2))
    (hi : p.2.1 = q.2.1) :
    circleSetoid (h.numbersPattern hx).flipPoint (h.numbersPattern hx).gluePoint p q := by
  set P := h.numbersPattern hx
  set t := (h.dartCoord p.1).1 with ht
  suffices key : ∀ w, Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      V w i = V t (h.dartCoord p.1).2.1 ∧ V w j = V t (far (h.dartCoord p.1).2) ∧ w ≠ w' ∧
      ∀ d, d ≠ a → V w d ∈ range (V w')) t w →
      ∃ r : Point (h.edgePoints x), (h.dartCoord r.1).1 = w ∧
        V w (h.dartCoord r.1).2.1 = V t (h.dartCoord p.1).2.1 ∧
        V w (far (h.dartCoord r.1).2) = V t (far (h.dartCoord p.1).2) ∧ r.2.1 = p.2.1 ∧
        circleSetoid P.flipPoint P.gluePoint p r by
    obtain ⟨r, rw', rb, rc, ri, rs⟩ := key _ (hlink t _ _ _ _ _ (ends_ne _).1 ha hb)
    have hd : r.1 = q.1 := (Simplicial.edgeDartEquiv n).injective (Prod.ext rw'
      (Simplicial.eq_of_fst_eq_far_eq _ _ (hx.label_injective _ (rb.trans ha))
        (hx.label_injective _ (rc.trans hb))))
    rwa [Point.ext_val hd (ri.trans hi)] at rs
  intro w hw
  induction hw with
  | refl => exact ⟨p, rfl, rfl, rfl, rfl, Setoid.refl' _ _⟩
  | @tail w w' _ hstep ih =>
    obtain ⟨r, rw', rb, rc, ri, rs⟩ := ih
    obtain ⟨a, i, j, -, hia, hja, ei, ej, hne, hsub⟩ := hstep
    obtain ⟨a', e⟩ := h.exists_matched_of_subset hne hsub
    have za : (h.dartCoord r.1).2.1 ≠ a := by
      rw [hx.label_injective w (rb.trans ei.symm)]; exact hia
    have zb : far (h.dartCoord r.1).2 ≠ a := by
      rw [hx.label_injective w (rc.trans ej.symm)]; exact hja
    -- the dart in the common face
    have cross : ∀ r₁ : Point (h.edgePoints x), (h.dartCoord r₁.1).1 = w →
        apex (h.dartCoord r₁.1).2 = a →
        h.simplicialComplex.kind r₁.1 = .glued ∧ (h.dartCoord (P.gluePoint r₁).1).1 = w' ∧
          V w' (h.dartCoord (P.gluePoint r₁).1).2.1 = V w (far (h.dartCoord r₁.1).2) ∧
          V w' (far (h.dartCoord (P.gluePoint r₁).1).2) = V w (h.dartCoord r₁.1).2.1 ∧
          (P.gluePoint r₁).2.1 = h.edgePoints x r₁.1 - 1 - r₁.2.1 := by
      intro r₁ h₁ h₂
      have em : Stage.Matched V ((dartEquiv h r₁.1).1, apex (dartEquiv h r₁.1).2) (w', a') := by
        show Stage.Matched V ((h.dartCoord r₁.1).1, apex (h.dartCoord r₁.1).2) (w', a')
        rw [h₁, h₂]
        exact e
      have hk := kind_of_matched em
      obtain ⟨c, hc, g₁, -, g₂, g₃⟩ := exists_matched_glue hk
      obtain rfl : c = (w', a') := h.matched_unique _ _ _ hc em
      refine ⟨hk, ?_, ?_, ?_, Pattern.val_gluePoint (P := P) hk⟩
      · rw [Pattern.fst_gluePoint]; exact g₁
      · rw [Pattern.fst_gluePoint, ← h₁]; exact g₂
      · rw [Pattern.fst_gluePoint, ← h₁]; exact g₃
    have hlt := r.2.2
    rcases Simplicial.apex_or_apex_flip _ a za zb with hy | hy
    · obtain ⟨hk, g₁, g₂, g₃, g₄⟩ := cross r rw' hy
      refine ⟨P.flipPoint (P.gluePoint r), ?_, ?_, ?_, ?_, ?_⟩
      · rw [Pattern.fst_flipPoint, h.dartCoord_flip]; exact g₁
      · rw [Pattern.fst_flipPoint, h.dartCoord_flip, (ends_flip_rot _).1, g₃, rb]
      · rw [Pattern.fst_flipPoint, h.dartCoord_flip, (ends_flip_rot _).2.1, g₂, rc]
      · rw [P.val_flipPoint, g₄, Pattern.fst_gluePoint, P.count_glue]
        show h.edgePoints x r.1 - 1 - (h.edgePoints x r.1 - 1 - r.2.1) = _
        omega
      · exact Setoid.trans' _ rs (Setoid.trans' _ (circleSetoid_right P.flipPoint P.gluePoint r)
          (circleSetoid_left P.flipPoint P.gluePoint _))
    · have e₁ : h.dartCoord (P.flipPoint r).1 = (w, Simplicial.flip (h.dartCoord r.1).2) := by
        rw [Pattern.fst_flipPoint, h.dartCoord_flip, rw']
      obtain ⟨hk, g₁, g₂, g₃, g₄⟩ := cross (P.flipPoint r) (by rw [e₁]) (by rw [e₁]; exact hy)
      simp only [e₁, (ends_flip_rot _).1, (ends_flip_rot _).2.1] at g₂ g₃
      refine ⟨P.gluePoint (P.flipPoint r), g₁, g₂.trans rb, g₃.trans rc, ?_, ?_⟩
      · rw [g₄, P.val_flipPoint, Pattern.fst_flipPoint]
        show h.edgePoints x (h.simplicialComplex.flip r.1) - 1 -
          (h.edgePoints x r.1 - 1 - r.2.1) = _
        rw [h.edgePoints_flip]
        omega
      · exact Setoid.trans' _ rs (Setoid.trans' _ (circleSetoid_left P.flipPoint P.gluePoint r)
          (circleSetoid_right P.flipPoint P.gluePoint _))

/-- **Ends are one exactly for one point of the surface and one side.** -/
theorem bandSpot_eq_iff (hs : (h.numbersPattern hx).IsCoorientation s) :
    bandSpot h s p b = bandSpot h s q b' ↔ b = b' ∧
      circleSetoid (h.numbersPattern hx).flipPoint (h.numbersPattern hx).gluePoint p q := by
  constructor
  · intro he
    obtain ⟨r, hr, ha, hb, hi, hside⟩ := exists_aligned h hx hs he
    have hspr : s p = s r := h.side_eq_of_labels hlink hs ha hb hi.symm
    have hc := circleSetoid_of_labels h hx hlink ha hb hi.symm
    refine ⟨?_, ?_⟩
    · rw [hspr] at hside
      revert hside
      cases b <;> cases b' <;> cases s r <;> simp
    · rcases hr with rfl | rfl
      · exact hc
      · exact Setoid.trans' _ hc (Setoid.symm' _ (circleSetoid_left _ _ q))
  · rintro ⟨rfl, hc⟩
    exact bandSpot_eq_of_circle h hx hs hc b

omit hlink in
/-- **The level of an end at its disc**, for a side read from a side of the disc. -/
theorem discLevel_spotBary {σ : Fin n → Fin 7 → ℕ → Bool} (hσ : h.sideSign hx σ = s)
    {k : Fin 7} {j : ℕ} (hk : h.pointDisc hx p = (k, j)) (b : Bool) :
    j < x ((h.dartCoord p.1).1, k.castLE (by norm_num)) ∧
      discLevel x (h.dartCoord p.1).1 k (spotBary h s p b) =
        j + 1 + if b = σ (h.dartCoord p.1).1 k j then 1 / 4 else -(1 / 4) := by
  obtain ⟨hj, -⟩ := h.discLevel_pointDisc hx p
  obtain ⟨hsep, hval⟩ := h.val_add_eq_of_pointDisc hx p
  simp only [hk] at hj hsep hval
  refine ⟨hj, ?_⟩
  have hN : (0 : ℝ) < (h.edgePoints x p.1 + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hlev : discLevel x (h.dartCoord p.1).1 k (spotBary h s p b) =
      discWeight x (h.dartCoord p.1).1 k (h.dartCoord p.1).2.1 + spotRatio h s p b *
        (discWeight x (h.dartCoord p.1).1 k (far (h.dartCoord p.1).2) -
          discWeight x (h.dartCoord p.1).1 k (h.dartCoord p.1).2.1) := by
    rw [discLevel_eq_sum, spotBary, sum_edgePoint_mul]
    ring
  have hsp : s p = (σ (h.dartCoord p.1).1 k j ==
      decide ((h.dartCoord p.1).2.1 ∈ separatedCorners k)) := by
    rw [← hσ, IsStageData.sideSign, hk]
  rw [hlev, spotRatio, hsp]
  have hjpos : 0 < x ((h.dartCoord p.1).1, k.castLE (by norm_num)) :=
    lt_of_le_of_lt (Nat.zero_le _) hj
  by_cases ha : (h.dartCoord p.1).2.1 ∈ separatedCorners k
  · rw [if_pos ha] at hval
    have hw := discWeight_sub_eq_edgeGaps hx.numbers hjpos
      ⟨((h.dartCoord p.1).2.1, far (h.dartCoord p.1).2), ha, hsep.1 ha⟩
    simp only at hw
    rw [hw, h.edgeGaps_dart x p.1, div_mul_cancel₀ _ hN.ne', decide_eq_true ha]
    cases σ (h.dartCoord p.1).1 k j <;> cases b <;> norm_num <;> linarith
  · rw [if_neg ha] at hval
    have hb : far (h.dartCoord p.1).2 ∈ separatedCorners k := not_not.1 fun g => ha (hsep.2 g)
    have hw := discWeight_sub_eq_edgeGaps hx.numbers hjpos
      ⟨(far (h.dartCoord p.1).2, (h.dartCoord p.1).2.1), hb, ha⟩
    simp only at hw
    rw [edgeGaps_comm, h.edgeGaps_dart x p.1] at hw
    rw [show discWeight x (h.dartCoord p.1).1 k (far (h.dartCoord p.1).2) -
        discWeight x (h.dartCoord p.1).1 k (h.dartCoord p.1).2.1 =
          -((h.edgePoints x p.1 + 1 : ℕ) : ℝ) by linarith,
      mul_neg, div_mul_cancel₀ _ hN.ne', decide_eq_false ha]
    cases σ (h.dartCoord p.1).1 k j <;> cases b <;> norm_num <;> linarith

end LowDimensionalTopology.Tower
