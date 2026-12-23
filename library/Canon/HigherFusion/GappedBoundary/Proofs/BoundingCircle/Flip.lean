import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarCellPath

/-!
# The cell at the step against the orientation

The planar map of a normal `1`-cell sends the step rising against its orientation to the cell
with its time reversed, up to a path: the turn of that step is the turn of the step crossing in
the sense of the opposite orientation seen from the other end of time, and the latter deforms to
the turn which does nothing.

## Main definitions

* `Canon.Bordism.PlanarTurn.flip`: a turn seen from the other end of time.

## Main results

* `Canon.Bordism.PlanarTurn.IsTurnOn.flip`: it is a turn over the same grid.
* `Canon.Bordism.exists_flipped_cell`: the cell at the rising step.
-/

open CategoryTheory Opposite Set Real Simplicial

noncomputable section

namespace Canon.Bordism

/-- The weight of the middle is symmetric. -/
theorem middleWeight_one_sub (t : ℝ) : middleWeight (1 - t) = middleWeight t := by
  rw [middleWeight, middleWeight, min_comm (1 - t - 5 / 16)]
  ring_nf

namespace PlanarProfile

variable {a b l : ℕ} {I : IntervalFamily a l} {J : IntervalFamily b l} (P : PlanarProfile I J)

/-- The new times of the two orientations add up to one. -/
theorem time_neg (ε : ℝ) (y : (ℝ × ℝ) × TopologicalSimplex l) :
    P.time (-ε) y = 1 - P.time ε y := by
  have h : P.across (-ε) y = 1 - P.across ε y := by
    simp only [across]
    ring
  simp only [time, h]
  rcases le_or_gt (P.across ε y) 0 with h₀ | h₀
  · rw [smoothTransition.zero_of_nonpos h₀, smoothTransition.one_of_one_le (by linarith)]
    norm_num
  rcases le_or_gt 1 (P.across ε y) with h₁ | h₁
  · rw [smoothTransition.one_of_one_le h₁, smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have h₂ := smoothTransition.pos_denom (P.across ε y)
  have h₃ : expNegInvGlue (1 - P.across ε y) + expNegInvGlue (P.across ε y) ≠ 0 :=
    ne_of_gt (by linarith)
  simp only [smoothTransition, sub_sub_cancel]
  field_simp
  ring

end PlanarProfile

namespace PlanarTurn

variable {j r l : ℕ} {k : Fin (r + 2 + j) → ℕ}

/-- A turn seen from the other end of time: the new time runs backwards and the plane is turned
half a turn further. -/
def flip (T : PlanarTurn j r l) : PlanarTurn j r l where
  time y := 1 - T.time y
  angle x := T.angle x + π
  weight := T.weight
  smooth := by
    have h := IsSmoothAlongFibres.comp
      (IsSmoothAlongFibres.of_contDiff (g := fun t : ℝ ↦ 1 - t)
        (contDiff_const.sub contDiff_id)) T.smooth isOpen_univ isOpen_univ (mapsTo_univ _ _)
    exact h
  mem_Ioo y := ⟨by linarith [(T.mem_Ioo y).2], by linarith [(T.mem_Ioo y).1]⟩
  continuous_angle := T.continuous_angle.add continuous_const
  continuous_weight := T.continuous_weight

variable (T : PlanarTurn j r l) (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l)

theorem slopes_flip : T.flip.slopeFst x = -T.slopeFst x ∧ T.flip.slopeSnd x = -T.slopeSnd x := by
  have h : fibreDeriv T.flip.time (planarPair x) = -fibreDeriv T.time (planarPair x) :=
    fderiv_const_sub 1
  simp [slopeFst, slopeSnd, h]

theorem det_flip : T.flip.det x = T.det x := by
  rw [det_eq, det_eq, (T.slopes_flip x).1, (T.slopes_flip x).2]
  show 1 - T.weight x + T.weight x * (cos (T.angle x + π) * _ + sin (T.angle x + π) * _) = _
  rw [cos_add_pi, sin_add_pi]
  ring

theorem isMiddle_flip : T.flip.IsMiddle x ↔ T.IsMiddle x := by
  refine and_congr_right fun _ ↦ ?_
  show 1 - T.time (planarPair x) ∈ Ioo (1 / 3 : ℝ) (2 / 3) ↔ _
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith

variable {T x} in
/-- A turn seen from the other end of time is a turn over the same grid. -/
theorem IsTurnOn.flip {J : IntervalGrid k l} (h : T.IsTurnOn J) : T.flip.IsTurnOn J where
  lower := h.lower
  fst x hx p hp hM := h.fst x hx p hp ((T.isMiddle_flip x).1 hM)
  snd x hx p hp hM := by
    rw [(T.slopes_flip x).1, neg_ne_zero]
    exact h.snd x hx p hp ((T.isMiddle_flip x).1 hM)
  weight_eq_one x hx hM := h.weight_eq_one x hx ((T.isMiddle_flip x).1 hM)
  det_pos x hx := by rw [T.det_flip x]; exact h.det_pos x hx

end PlanarTurn

variable {r : ℕ}

/-- The planar map of a normal `1`-cell sends the rising step to the cell with its time reversed,
up to a path. -/
theorem exists_flipped_cell {v : MultiSimplex (r + 2 + 0)}
    {σ : StructuredFamily (framingStructure (r + 2 + 0)) 1 (fun i ↦ (v i).len) ⦋0⦌}
    (hσ : IsNormalCell 1 σ) (hk : ∀ i : Fin (r + 2 + 0), (i : ℕ) ≤ 0 → (v i).len ≠ 0) :
    ∃ σ' : StructuredFamily (framingStructure (r + 2 + 0)) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr (r + 2 + 0)).level 1).obj (op v))
          (((planarCell (j := 0) 1 (mul_one 1) hσ).app (op v)).app (op ⦋0⦌)
            (bandStep 0 r (k := fun i ↦ (v i).len) hk 1 (Or.inl rfl))) =
        SSet.π₀.mk (X := ((PBordFr (r + 2 + 0)).level 1).obj (op v)) σ' ∧
      σ'.family.intervals = bandGrid (fun i ↦ (v i).len) 0 ∧
      (∀ p : Point (r + 2 + 0) 0, p ∈ σ'.family.total ↔
        (((p.1.1, Function.update p.1.2 (planarFst 0 r) (1 - p.1.2 (planarFst 0 r))), p.2) :
          Point (r + 2 + 0) 0) ∈ σ.family.total) ∧
      ∀ (p : σ'.family.total) (q : σ.family.total), q.1.1.1 = p.1.1.1 →
        q.1.1.2 = Function.update p.1.1.2 (planarFst 0 r) (1 - p.1.1.2 (planarFst 0 r)) →
        ∀ i, (σ'.str : Framing _).vec p i = (((σ.str : Framing _).vec q i).1,
          fun m ↦ if m = planarFst 0 r ∨ m = planarSnd 0 r then -((σ.str : Framing _).vec q i).2 m
            else ((σ.str : Framing _).vec q i).2 m) := by
  let P := bandStep 0 r (k := fun i ↦ (v i).len) hk 1 (Or.inl rfl)
  have hmeet : MeetsBothBands P.grid := meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0
  let q : PlanarProfile (bandIntervals (v (planarFst 0 r)).len 0)
      (bandIntervals (v (planarSnd 0 r)).len 0) := P.profile hmeet
  have hq : q.IsCrossing (-1) := by
    refine ⟨fun s t _ ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · show -1 * deriv (steepLine 1) t ≤ 0
      rw [deriv_steepLine]
      norm_num
    · show 0 < -1 * (steepLine 1 0 - 1 / 2)
      norm_num [steepLine]
    · show -1 * (steepLine 1 1 - 1 / 2) < 0
      norm_num [steepLine]
  let c : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.const _ ⦋0⦌ 0
  let φ : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, unitInterval) :=
    ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩
  let q₁ : PlanarProfile (bandIntervals (v (planarFst 0 r)).len 1)
      (bandIntervals (v (planarSnd 0 r)).len 1) := q.reindex OrderHom.id OrderHom.id c
  have hq₁ : q₁.IsCrossing (-1) := hq.reindex _ _ c
  have hT := (q₁.isTurnOn_blend (j := 0) (r := r) (k := fun i ↦ (v i).len)
    (by norm_num : (-1 : ℝ) * -1 = 1) hq₁ φ hk).flip
  let T := (q₁.blend (-1) φ 0 r).flip
  let τ := (hσ.reindex c).turned T (bandGrid _ 1) hT
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      (φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) : ℝ) =
        if i = 0 then 1 else 0 := map_δ_apply_one
  have hc : ∀ i : Fin 2, (σ.reindex some (fun _ ↦ OrderHom.id) c).reindex some
      (fun _ ↦ OrderHom.id) (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) = σ := fun i ↦ by
    rw [StructuredFamily.reindex_reindex, Subsingleton.elim (SimplexCategory.δ i ≫ c) (𝟙 _)]
    exact σ.reindex_id
  have hT₀ : (T.comap (SimplexCategory.δ (0 : Fin 2))).IsTurnOn
      (bandGrid (fun i ↦ (v i).len) 0) :=
    hT.comap (fun _ ↦ OrderHom.id) _
  -- the turn at the far end: the time is the mirrored clamp, the angle a half turn
  have key : ∀ x : (Fin (r + 2 + 0) → ℝ) × TopologicalSimplex 0,
      (T.comap (SimplexCategory.δ (0 : Fin 2))).time (planarPair x) =
        1 - bandClamp (x.1 (planarFst 0 r)) := fun x ↦ by
    simp [T, PlanarTurn.flip, PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime, hv,
      planarPair]
  have hrel : ∀ x ∈ (bandGrid (fun i ↦ (v i).len) 0).box,
      NormalRel 1 ((T.comap (SimplexCategory.δ (0 : Fin 2))).timeMap x)
        (Function.update x.1 (planarFst 0 r) (1 - x.1 (planarFst 0 r))) := fun x hx ↦ by
    have hbox := mem_box_bandGrid_iff.1 hx
    refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, ?_⟩, fun i hi ↦ ?_⟩
    · rcases eq_or_ne i (planarFst 0 r) with rfl | hi
      · rw [Function.update_self]
        exact ⟨by linarith [(hbox (planarFst 0 r)).2], by linarith [(hbox (planarFst 0 r)).1]⟩
      · rw [Function.update_of_ne hi]
        exact hbox i
    · obtain rfl : i = planarFst 0 r := Fin.ext (Nat.lt_one_iff.1 hi)
      by_cases hm : x.1 (planarFst 0 r) ∈ Ioo (1 / 3 : ℝ) (2 / 3)
      · left
        rw [PlanarTurn.timeMap_planarFst, key, Function.update_self,
          bandClamp_of_mem (by linarith [hm.1]) (by linarith [hm.2])]
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
        refine Or.inr ⟨planarFst 0 r, le_rfl, ?_⟩
        rw [PlanarTurn.timeMap_planarFst, key, Function.update_self]
        rcases hm with h | h
        · exact Or.inr ⟨by linarith [bandClamp_le h], by linarith⟩
        · exact Or.inl ⟨by linarith [le_bandClamp h], by linarith⟩
  refine ⟨hσ.turned _ _ hT₀, SSet.π₀.sound (X := ((PBordFr (r + 2 + 0)).level 1).obj (op v))
    (SSet.Edge.mk τ ?_ ?_), rfl, fun p ↦ ?_, fun p p' hp₁ hp₂ i ↦ ?_⟩
  · change τ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = _
    rw [← IsNormalCell.turned_reindex (hσ.reindex c) hT (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 1)]
    have e : (σ.reindex some (fun _ ↦ OrderHom.id) c).reindex some (fun _ ↦ OrderHom.id)
        (SimplexCategory.δ (1 : Fin 2)) =
        σ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.const _ ⦋0⦌ 0) := by
      rw [hc, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      exact σ.reindex_id.symm
    rw [IsNormalCell.turned_cast e _ (hσ.reindex _)]
    have hturn : T.comap (SimplexCategory.δ (1 : Fin 2)) = P.turn 1 := by
      have hpt : ∀ s : TopologicalSimplex 0,
          TopologicalSimplex.map c (TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) s) = s :=
        fun s ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
      rw [PlanarGrid.turn, dif_pos hmeet]
      have ht : ∀ a s, q₁.time (-1) (a, TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) s)
          = 1 - q.time 1 (a, s) := fun a s ↦ by
        rw [q₁.time_neg 1]
        simp [q₁, PlanarProfile.time, PlanarProfile.across, PlanarProfile.reindex, hpt]
      refine PlanarTurn.ext (funext fun y ↦ ?_) (funext fun x ↦ ?_) (funext fun x ↦ ?_)
      · simp [T, PlanarTurn.flip, PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime,
          hv, ht, q, PlanarProfile.turn]
        rfl
      · simp [T, PlanarTurn.flip, PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.turn, hv,
          lowerWeight]
        ring
      · simp [T, PlanarTurn.flip, PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime,
          PlanarProfile.turn, hv, lowerWeight, planarPair, ht, q, middleWeight_one_sub]
        exact Or.inl rfl
    refine (hσ.reindex _).turned_congr (hT.comap _ _) (P.isTurnOn_turn (mul_one 1))
      (fun x _ ↦ ?_) fun x _ v ↦ by rw [hturn]
    rw [hturn]
    exact ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, PlanarTurn.timeMap_mem_Ioo i⟩,
      fun i _ ↦ Or.inl rfl⟩
  · change τ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) = _
    rw [← IsNormalCell.turned_reindex (hσ.reindex c) hT (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 0), IsNormalCell.turned_cast (hc 0) _ hσ]
    rfl
  · rw [← IsNormalCell.mem_part_iff (j := 0) _ (0 : Fin 1)]
    show timeParam p ∈ _ ∧ timePoint _ p ∈ _ ↔ _
    rw [IsNormalCell.mem_part_iff (j := 0)]
    constructor
    · exact fun ⟨hb, h⟩ ↦ hσ.mem_of_rel _ _ _ _ (hrel _ hb) h
    · intro h
      have hb : timeParam p ∈ (bandGrid (fun i ↦ (v i).len) 0).box := by
        refine mem_box_bandGrid_iff.2 fun i ↦ ?_
        have hi := hσ.mem_Ioo h i
        rcases eq_or_ne i (planarFst 0 r) with rfl | hne
        · simp only [Function.update_self] at hi
          show p.1.2 (planarFst 0 r) ∈ Ioo (0 : ℝ) 1
          exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
        · simpa [timeParam, Function.update_of_ne hne] using hi
      exact ⟨hb, hσ.mem_of_rel _ _ _ _ (hrel _ hb).symm h⟩
  · have hb : timeParam p.1 ∈ (bandGrid (fun i ↦ (v i).len) 0).box :=
      ((σ.family.total_timePullback (hσ.isTimeChange hT₀)).le p.2).1
    set x := timeParam p.1
    set U := T.comap (SimplexCategory.δ (0 : Fin 2))
    rw [IsNormalCell.vec_turned hσ hT₀ p i,
      congrFun (hσ.vec_eq_of_rel ⟨_, hσ.timePoint_mem hT₀ p.2⟩ p' hp₁.symm
        (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _) (by rw [hp₂]; exact hrel _ hb)) i]
    set y := (x.1, TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) x.2)
    have hang : U.angle x = π := by
      simp [U, T, PlanarTurn.flip, PlanarTurn.comap, PlanarProfile.blend, hv]
    have hu : (φ y.2 : ℝ) = 1 := by simp [y, hv]
    obtain ⟨h₁, h₂⟩ := q₁.slopes_blend (-1) φ (j := 0) (r := r) y
    have hs : U.slopeFst x = -deriv bandClamp (x.1 (planarFst 0 r)) ∧ U.slopeSnd x = 0 :=
      ⟨(show U.slopeFst x = T.slopeFst y from rfl).trans
          (((q₁.blend (-1) φ 0 r).slopes_flip y).1.trans (by rw [h₁]; simp [hu, y])),
        (show U.slopeSnd x = T.slopeSnd y from rfl).trans
          (((q₁.blend (-1) φ 0 r).slopes_flip y).2.trans (by rw [h₂]; simp [hu]))⟩
    have hw : U.weight x * deriv bandClamp (x.1 (planarFst 0 r)) = U.weight x := by
      rcases eq_or_ne (U.weight x) 0 with h0 | h0
      · simp [h0]
      · have h1 : middleWeight (q₁.blendTime (-1) φ (planarPair y)) ≠ 0 := left_ne_zero_of_mul h0
        have h2 := mem_Ioo_of_middleWeight_ne_zero h1
        rw [PlanarProfile.blendTime] at h2
        simp only [planarPair, hu, sub_self, zero_mul, one_mul, zero_add] at h2
        obtain ⟨h₃, h₄⟩ := mem_middle_of_bandClamp_mem h2
        rw [deriv_bandClamp_of_mem h₃ h₄, mul_one]
    have hF : U.entryFst x = -1 := by
      simp only [PlanarTurn.entryFst, hang, hs.1, cos_pi]
      linear_combination -1 * hw
    have hS : U.entrySnd x = 0 := by simp [PlanarTurn.entrySnd, hang, hs.2]
    refine Prod.ext rfl (funext fun m ↦ ?_)
    simp only [PlanarTurn.unturn, PlanarTurn.det, show U.angle (timeParam p.1) = π from hang,
      show U.entryFst (timeParam p.1) = -1 from hF, show U.entrySnd (timeParam p.1) = 0 from hS,
      cos_pi, sin_pi]
    split_ifs with h₃ h₄ h₅ h₆ h₇ <;> simp_all

end Canon.Bordism
