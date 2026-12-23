import Canon.HigherFusion.Ribbon.Proofs.Bead.ModelValues
import Canon.HigherFusion.Ribbon.Proofs.BeadAssembly

/-!
# The configurations of the identity picture

The member of the identity picture in the model of tangles with beads consists of vertical lines
over the centres of the gaps, coloured by their gaps, with the height a quarter of the last time
and a half, so at the `j`-th interval of the last direction in the zone `j`.  So it is a vertical
vertex, and at each pair of edges its configuration is one point, the centre of that gap, with
that colour and the identity chain.

## Main results

* `HigherFusion.mem_union_identityMember`, `HigherFusion.label_identityMember`: the lines.
* `HigherFusion.exists_vertical_identityBeads`: the vertex and its configurations.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Set Canon.Bordism
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Local (Sub)

noncomputable section

namespace HigherFusion

variable {len : Fin 3 → ℕ}

variable (len) in
/-- The family of members of the identity picture. -/
abbrev identityMember : ExtSimplex 0 → TangMember (Bead.beadPlane (GapColour len)) len :=
  beadMembers (k := len) (identityBeads len).beadLabel

variable (s : ExtSimplex 0)

/-- Its points are the lines over the centres of the gaps. -/
theorem mem_union_identityMember {e : Canon.Bordism.Ambient (2 + 1)} :
    e ∈ (identityMember len s).base.union ↔ e.1 = 0 ∧ ∃ σ : GapColour len,
      e.2 0 = gapCentre σ 0 ∧ e.2 1 = gapCentre σ 1 ∧ -3 < e.2 2 ∧
        e.2 2 < 4 * (len 2 : ℝ) - 1 := by
  constructor
  · intro he
    obtain ⟨x, hx, -, rfl, -⟩ :=
      exists_timesPoint_eq _ (label_simplexMembers_of_mem (toPlanes _) he)
    exact ⟨funext fun j => by simp [timesPoint, inclLinear],
      (IntoSimplex.mem_beadTangle_identity OrderHom.id).1 hx⟩
  · rintro ⟨h0, h⟩
    have hx := (IntoSimplex.mem_beadTangle_identity (p := 0) (len := len) OrderHom.id
      (x := (e.2, s))).2 h
    rw [← (Prod.ext (funext fun j => by simp [timesPoint, inclLinear, h0]) rfl :
      timesPoint ((e.2, s) : SpacePoint 0) = e)]
    exact (isTangFamily_simplexMembers _).mem_union
      (label_simplexMembers_timesPoint (toPlanes (identityBeads len).beadLabel) hx)

/-- **The lines are vertical, with their gaps as colours and their heights.** -/
theorem label_identityMember {e : Canon.Bordism.Ambient (2 + 1)} {σ : GapColour len}
    (he : e ∈ (identityMember len s).base.union) (h₀ : e.2 0 = gapCentre σ 0)
    (h₁ : e.2 1 = gapCentre σ 1) :
    (identityMember len s).label e = some (Bead.verticalLabel (σ, e.2 2 / 4 + 1 / 2)) := by
  obtain ⟨x, hx, rfl, rfl, -⟩ :=
    exists_timesPoint_eq _ (label_simplexMembers_of_mem (toPlanes _) he)
  exact label_beadMembers_identity OrderHom.id hx h₀ h₁

/-- It is vertical. -/
theorem isVerticalMember_identityMember : Bead.IsVerticalMember (identityMember len s) := by
  intro e z hz
  have he := (isTangFamily_simplexMembers _).mem_union hz
  obtain ⟨-, σ, h₀, h₁, -⟩ := (mem_union_identityMember s).1 he
  obtain rfl := Option.some_injective _ (hz.symm.trans (label_identityMember s he h₀ h₁))
  rfl

/-- Its intervals are the standard ones. -/
theorem lo_identityMember (i : Fin 3) (j : Fin (len i + 1)) :
    (identityMember len s).base.lo i j = 4 * ((j : ℕ) : ℝ) - 3 := by
  rfl

/-- Its intervals end at the standard ends. -/
theorem hi_identityMember (i : Fin 3) (j : Fin (len i + 1)) :
    (identityMember len s).base.hi i j = 4 * ((j : ℕ) : ℝ) - 1 := by
  rfl

/-- The middle of the times. -/
theorem lastMiddle_identityMember :
    Bead.lastMiddle (identityMember len s) = 2 * (len 2 : ℝ) - 2 := by
  rw [Bead.lastMiddle, lo_identityMember, hi_identityMember]
  simp
  ring

/-- The points of its configuration are the centres of the gaps. -/
theorem mem_union_chainMember_identityMember {e : Canon.Bordism.Ambient (2 + 0)} :
    e ∈ (Bead.chainMember (len 2) (identityMember len s)).base.union ↔
      e.1 = 0 ∧ ∃ σ : GapColour len, e.2 = gapCentre σ := by
  rw [Bead.mem_union_chainMember, mem_union_identityMember, lastMiddle_identityMember]
  refine and_congr Iff.rfl (exists_congr fun σ => ?_)
  rw [Bead.linePoint_last]
  constructor
  · rintro ⟨h₀, h₁, -⟩
    funext i
    fin_cases i
    · exact (Bead.linePoint_castSucc e _ 0).symm.trans h₀
    · exact (Bead.linePoint_castSucc e _ 1).symm.trans h₁
  · intro h
    have hn : (0 : ℝ) ≤ len 2 := Nat.cast_nonneg _
    exact ⟨(Bead.linePoint_castSucc e _ 0).trans (congrFun h 0),
      (Bead.linePoint_castSucc e _ 1).trans (congrFun h 1), by linarith, by linarith⟩

/-- **At the centre of a gap its configuration has that colour and the identity chain.** -/
theorem label_chainMember_identityMember (σ : GapColour len) :
    (Bead.chainMember (len 2) (identityMember len s)).label (0, gapCentre σ) =
      some (Bead.strandLabel (GapColour len) (len 2) ⦋len 2⦌ (σ, Bead.chainOf (𝟙 _))) := by
  have hmem : ∀ {t : ℝ}, -3 < t → t < 4 * (len 2 : ℝ) - 1 →
      Bead.linePoint (0, gapCentre σ) t ∈ (identityMember len s).base.union := fun {t} h h' =>
    (mem_union_identityMember s).2 ⟨rfl, σ, Bead.linePoint_castSucc _ t 0,
      Bead.linePoint_castSucc _ t 1, (Bead.linePoint_last _ t).symm ▸ h,
      (Bead.linePoint_last _ t).symm ▸ h'⟩
  have hlab : ∀ {t : ℝ}, -3 < t → t < 4 * (len 2 : ℝ) - 1 →
      (identityMember len s).label (Bead.linePoint (0, gapCentre σ) t) =
        some (Bead.verticalLabel (σ, t / 4 + 1 / 2)) := fun {t} h h' => by
    rw [label_identityMember s (hmem h h') (Bead.linePoint_castSucc _ t 0)
      (Bead.linePoint_castSucc _ t 1), Bead.linePoint_last]
  have hn : (0 : ℝ) ≤ len 2 := Nat.cast_nonneg _
  have hz : Bead.lineZones (len 2) (identityMember len s) (0, gapCentre σ) = id := funext fun j =>
    by
    have hj : ((j : ℕ) : ℝ) ≤ len 2 := Nat.cast_le.2 (Nat.lt_succ_iff.1 j.isLt)
    rw [Bead.lineZones, Bead.lineHeight, lo_identityMember, hi_identityMember,
      hlab (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]) (by linarith)]
    refine Bead.zoneOf_of_mem_beadZone ?_
    change ((4 * ((j : ℕ) : ℝ) - 3 + (4 * ((j : ℕ) : ℝ) - 1)) / 2) / 4 + 1 / 2 ∈ _
    rw [show ((4 * ((j : ℕ) : ℝ) - 3 + (4 * ((j : ℕ) : ℝ) - 1)) / 2) / 4 + 1 / 2 = (j : ℕ) by
      ring]
    exact Bead.natCast_mem_beadZone (len 2) j
  have hm := lastMiddle_identityMember (len := len) s
  have hmono : Monotone (Bead.lineZones (len 2) (identityMember len s) (0, gapCentre σ)) :=
    hz ▸ monotone_id
  refine (if_pos (hm ▸ hmem (t := 2 * (len 2 : ℝ) - 2) (by linarith) (by linarith))).trans ?_
  simp only [hm, hlab (t := 2 * (len 2 : ℝ) - 2) (by linarith) (by linarith),
    Option.bind_some, dif_pos hmono]
  refine congrArg some (Bead.chainPlane_label_ext (Prod.ext rfl (Subtype.ext ?_)))
  exact hz

variable (len)

/-- **The identity picture gives a vertical vertex whose configurations at pairs of edges are the
centres of the gaps with their colours and the identity chain.** -/
theorem exists_vertical_identityBeads :
    ∃ x : ((Bead.verticalSub (GapColour len) (len 2)).toDiagram.obj
        (op fun i => ⦋len i⦌)) _⦋0⦌,
      ((Bead.verticalInBeadModel _ (len 2)).app _).app _ x =
        ((beadTangToModel (GapColour len) (len 2)).app _).app _ (identityBeads len) ∧
      ∀ σ a,
        let y := ((Bead.chainColoured _ (len 2)).map (colourEdge (fun i => ⦋len i⦌) σ).op).app _
          (((Bead.toChains _ (len 2)).app _).app _ x)
        (∀ i j, (y.1 a).base.lo i j = 4 * ((j : ℕ) : ℝ) - 3 + gapCentre σ i) ∧
        (∀ i j, (y.1 a).base.hi i j = 4 * ((j : ℕ) : ℝ) - 1 + gapCentre σ i) ∧
        (∀ e, e ∈ (y.1 a).base.union ↔ e = (0, gapCentre σ)) ∧
        (y.1 a).label (0, gapCentre σ) =
          some (Bead.strandLabel (GapColour len) (len 2) ⦋len 2⦌ (σ, Bead.chainOf (𝟙 _))) := by
  let v := ((beadTangToModel (GapColour len) (len 2)).app _).app (op ⦋0⦌) (identityBeads len)
  have hv : ∀ a, Bead.IsVerticalMember (v.1 a) := fun a =>
    isVerticalMember_identityMember (len := len) (stdToExt a)
  refine ⟨⟨⟨v.1, v.2, fun a e z hz _ => (hv a).isUprightMember e z hz⟩, hv⟩, rfl, fun σ a => ?_⟩
  set s := stdToExt a
  let μ := Bead.chainMember (len 2) (identityMember len s)
  let g := fun i : Fin (2 + 0) =>
    ⇑((colourEdge (fun i => ⦋len i⦌) σ) i.castSucc).toOrderHom
  have hg : ∀ (i : Fin (2 + 0)) j, 4 * (((g i j : Fin _) : ℕ) : ℝ) =
      4 * ((j : ℕ) : ℝ) + gapCentre σ i := fun i => by
    fin_cases i
    · intro (j : Fin 2)
      change 4 * ((((SimplexCategory.mkOfSucc (n := len 0) σ.1).toOrderHom j : Fin _) : ℕ) : ℝ) =
        4 * ((j : ℕ) : ℝ) + 4 * ((σ.1 : ℕ) : ℝ)
      fin_cases j
      · change 4 * ((σ.1.castSucc : ℕ) : ℝ) = _
        simp
      · change 4 * ((σ.1.succ : ℕ) : ℝ) = _
        simp
        ring
    · intro (j : Fin 2)
      change 4 * ((((SimplexCategory.mkOfSucc (n := len 1) σ.2).toOrderHom j : Fin _) : ℕ) : ℝ) =
        4 * ((j : ℕ) : ℝ) + 4 * ((σ.2 : ℕ) : ℝ)
      fin_cases j
      · change 4 * ((σ.2.castSucc : ℕ) : ℝ) = _
        simp
      · change 4 * ((σ.2.succ : ℕ) : ℝ) = _
        simp
        ring
  have hlo : ∀ i j, (μ.base.lo i (g i j)) = 4 * ((j : ℕ) : ℝ) - 3 + gapCentre σ i := fun i j => by
    have := hg i j
    have h' : μ.base.lo i (g i j) = 4 * (((g i j : Fin _) : ℕ) : ℝ) - 3 :=
      lo_identityMember s i.castSucc (g i j)
    linarith
  have hhi : ∀ i j, (μ.base.hi i (g i j)) = 4 * ((j : ℕ) : ℝ) - 1 + gapCentre σ i := fun i j => by
    have := hg i j
    have h' : μ.base.hi i (g i j) = 4 * (((g i j : Fin _) : ℕ) : ℝ) - 1 :=
      hi_identityMember s i.castSucc (g i j)
    linarith
  let lo := fun i j => μ.base.lo i (g i j)
  let hi := fun i j => μ.base.hi i (g i j)
  have hin : ∀ e : Canon.Bordism.Ambient (2 + 0), e ∈ timesInside lo hi ↔
      ∀ i, gapCentre σ i - 3 < e.2 i ∧ e.2 i < gapCentre σ i + 3 := fun e => forall_congr' fun i =>
    by
      fin_cases i
      all_goals
        simp only [lo, hi, hlo, hhi, Set.mem_Ioo, Fin.val_zero, Fin.val_last]
        constructor <;> intro h <;> constructor <;>
          norm_num [colourIndex, Bead.baseLengths] at h ⊢ <;> linarith [h.1, h.2]
  intro y
  refine ⟨hlo, hhi, fun e => ?_, ?_⟩
  · change e ∈ (regridMember lo hi μ.base).union ↔ _
    rw [TangleGeneral.Labels.union_regridMember, Set.mem_inter_iff, hin,
      mem_union_chainMember_identityMember]
    constructor
    · rintro ⟨⟨h0, τ, hτ⟩, h⟩
      refine Prod.ext h0 (hτ.trans (congrArg gapCentre ?_))
      have key : ∀ {a b : ℕ}, 4 * (b : ℝ) - 3 < 4 * (a : ℝ) → 4 * (a : ℝ) < 4 * (b : ℝ) + 3 →
          a = b := fun {a b} h h' => by
        rcases lt_trichotomy a b with hl | he | hl
        · have := (Nat.cast_le (α := ℝ)).2 (show a + 1 ≤ b from hl)
          push_cast at this
          linarith
        · exact he
        · have := (Nat.cast_le (α := ℝ)).2 (show b + 1 ≤ a from hl)
          push_cast at this
          linarith
      have h₀ := h 0
      have h₁ := h 1
      rw [hτ] at h₀ h₁
      exact Prod.ext (Fin.ext (key h₀.1 h₀.2)) (Fin.ext (key h₁.1 h₁.2))
    · rintro rfl
      exact ⟨⟨rfl, σ, rfl⟩, fun i => ⟨sub_lt_self _ three_pos, lt_add_of_pos_right _ three_pos⟩⟩
  · change ((TangleGeneral.Labels.regridLabels lo hi μ).label (0, gapCentre σ)).map _ = _
    rw [TangleGeneral.Labels.label_regridLabels_of_mem μ
      ((hin _).2 fun i => ⟨sub_lt_self _ three_pos, lt_add_of_pos_right _ three_pos⟩),
      label_chainMember_identityMember]
    rfl

end HigherFusion

end
