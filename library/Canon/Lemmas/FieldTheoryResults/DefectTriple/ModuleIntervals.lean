/-
Families of left module colours as families of intervals.
-/
import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.FieldTheoryResults.DefectTriple.HalfIntervalClasses

/-!
# Left modules as intervals

The colours of left modules are intervals, half open at the right end for the module: an
operation is a morphism that puts the points of a fibre next to each other in their order.  This
gives a map from the envelope of the left module operad to the operadic nerve of intervals, over
finite pointed sets.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HalfIntervals.intervals`: the intervals of a family of colours.
* `FieldTheoryResults.DefectTriple.HalfIntervals.intervalClasses`: operations as classes of morphisms.
* `FieldTheoryResults.DefectTriple.HalfIntervals.exists_moduleIntervals`: the map of nerves.
-/

open CategoryTheory Simplicial Opposite Topology FactorizationHomology InfinityCat
open ChainFactorization SSet

noncomputable section

namespace FieldTheoryResults.DefectTriple.HalfIntervals

open leftModuleOperad

variable {X Y Z : ModuleFamily.{1}}

/-- The number of points of a member. -/
def memberCard (X : ModuleFamily.{1}) (i : Fin X.card) : ℕ :=
  Nat.card {p : Fin X.points.1 // X.index p = i}

/-- The points of a member, numbered. -/
def memberEquiv (X : ModuleFamily.{1}) (i : Fin X.card) :
    {p : Fin X.points.1 // X.index p = i} ≃ Fin (memberCard X i) :=
  Finite.equivFin _

open Classical in
/-- The intervals of a family of colours: one for each point, half open for the module. -/
def intervals (X : ModuleFamily.{1}) : Families :=
  ⟨X.card, fun i => ⟨memberCard X i, fun c => decide (((memberEquiv X i).symm c).1 ∈ X.points.2)⟩⟩

/-- The intervals are the points. -/
def ptsEquiv (X : ModuleFamily.{1}) : Pts (intervals X) ≃ Fin X.points.1 :=
  (Equiv.sigmaCongrRight fun i => (memberEquiv X i).symm).trans
    (Equiv.sigmaFiberEquiv X.index)

open Classical in
/-- The half open intervals are those of the modules. -/
theorem marked_iff (p : Pts (intervals X)) :
    ((intervals X).2 p.1).marked p.2 = true ↔ ptsEquiv X p ∈ X.points.2 :=
  decide_eq_true_iff

/-- A point is in its member. -/
theorem index_ptsEquiv (p : Pts (intervals X)) : X.index (ptsEquiv X p) = p.1 :=
  ((memberEquiv X p.1).symm p.2).2

/-- The member of the interval of a point. -/
theorem fst_ptsEquiv_symm (a : Fin X.points.1) : ((ptsEquiv X).symm a).1 = X.index a := by
  conv_rhs => rw [← (ptsEquiv X).apply_symm_apply a]
  exact (index_ptsEquiv _).symm

/-- The `r`th of `m` intervals of equal length, from left to right; the last one for larger
`r`. -/
def slot (m r : ℕ) : RectMap 1 :=
  if h : r < m then
    ⟨(fun _ => (1 : ℝ) / m, fun _ => ((2 * r + 1 : ℝ) / m - 1)), fun _ => by
      have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
      have hr : (r : ℝ) + 1 ≤ m := by exact_mod_cast h
      refine ⟨by positivity, ?_⟩
      have ha : 1 / (m : ℝ) ≤ (2 * r + 1) / m := div_le_div_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) r]) hm.le
      have hb : (2 * (r : ℝ) + 1) / m + 1 / m ≤ 2 := by
        rw [← add_div, div_le_iff₀ hm]
        linarith
      show abs ((2 * (r : ℝ) + 1) / m - 1) + 1 / m ≤ 1
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith⟩
  else RectMap.one

/-- The right end of a slot. -/
theorem hi_slot {m r : ℕ} (h : r < m) : hi (slot m r) = 2 * (r + 1) / m - 1 := by
  refine (congrArg hi (dif_pos h)).trans ?_
  show (2 * r + 1 : ℝ) / m - 1 + 1 / m = _
  ring

/-- The left end of a slot. -/
theorem lo_slot {m r : ℕ} (h : r < m) : lo (slot m r) = 2 * r / m - 1 := by
  refine (congrArg lo (dif_pos h)).trans ?_
  show (2 * r + 1 : ℝ) / m - 1 - 1 / m = _
  ring

/-- Slots follow each other. -/
theorem hi_slot_le_lo_slot {m r r' : ℕ} (h : r < r') (h' : r' < m) :
    hi (slot m r) ≤ lo (slot m r') := by
  rw [hi_slot (h.trans h'), lo_slot h']
  have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h
  gcongr

/-- The last slot keeps the right end. -/
theorem slot_end {m r : ℕ} (h : r + 1 = m) : (slot m r).scale 0 + (slot m r).shift 0 = 1 := by
  have h₁ := hi_slot (show r < m by omega)
  rw [← h] at h₁ ⊢
  unfold hi at h₁
  rw [add_comm, h₁]
  push_cast
  field_simp
  ring

/-- A rectilinear map ends before the right end of a map after it. -/
theorem lo_comp_lt_hi (ρ τ' : RectMap 1) : lo (ρ.comp τ') < hi ρ := by
  have h := τ'.2 0
  have hs := ρ.scale_pos 0
  have h2 : lo τ' < 1 := by
    unfold lo
    linarith [le_abs_self (τ'.shift 0), τ'.scale_pos 0,
      show |τ'.shift 0| + τ'.scale 0 ≤ 1 from h.2]
  have h3 := mul_lt_mul_of_pos_left h2 hs
  simp only [lo, hi, RectMap.scale_comp, RectMap.shift_comp] at h3 ⊢
  linarith

/-- A composite starts right of the left end of its last map. -/
theorem lo_le_lo_comp (ρ τ' : RectMap 1) : lo ρ ≤ lo (ρ.comp τ') := by
  have h := τ'.2 0
  have hs := ρ.scale_pos 0
  have h2 : -1 ≤ lo τ' := by
    unfold lo
    linarith [neg_abs_le (τ'.shift 0), show |τ'.shift 0| + τ'.scale 0 ≤ 1 from h.2]
  have h3 := mul_le_mul_of_nonneg_left h2 hs.le
  simp only [lo, RectMap.scale_comp, RectMap.shift_comp] at h3 ⊢
  linarith

variable (f : X ⟶ Y)

/-- The coefficients of a point: its place in the ordered fibre. -/
def pointSlot (p : Pts (intervals X)) : RectMap 1 :=
  match f.1.1.map (ptsEquiv X p) with
  | none => RectMap.one
  | some q => slot (f.1.1.fibre q).length ((f.1.1.fibre q).idxOf (ptsEquiv X p))

/-- The coefficients of a point with a given target. -/
theorem pointSlot_eq {p : Pts (intervals X)} {q : Fin Y.points.1}
    (h : f.1.1.map (ptsEquiv X p) = some q) :
    pointSlot f p = slot (f.1.1.fibre q).length ((f.1.1.fibre q).idxOf (ptsEquiv X p)) := by
  simp [pointSlot, h]

/-- The target of the interval of a point in a member that is sent into a member. -/
theorem exists_map_eq_some {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (c : Fin (memberCard X i)) :
    ∃ q, f.1.1.map (ptsEquiv X ⟨i, c⟩) = some q ∧ Y.index q = j := by
  have h₁ := f.2 (ptsEquiv X ⟨i, c⟩)
  rw [index_ptsEquiv, h] at h₁
  exact Option.map_eq_some_iff.1 h₁.symm

/-- The target interval of the interval of a point in a member that is sent into a member. -/
def slotTarget {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (c : Fin (memberCard X i)) : Fin (memberCard Y j) :=
  memberEquiv Y j ⟨_, (exists_map_eq_some f h c).choose_spec.2⟩

/-- The target interval is that of the target point. -/
theorem ptsEquiv_slotTarget {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (c : Fin (memberCard X i)) :
    f.1.1.map (ptsEquiv X ⟨i, c⟩) = some (ptsEquiv Y ⟨j, slotTarget f h c⟩) := by
  refine (exists_map_eq_some f h c).choose_spec.1.trans (congrArg some ?_)
  change _ = ((memberEquiv Y j).symm (slotTarget f h c)).1
  rw [slotTarget, Equiv.symm_apply_apply]

/-- Two points with one target get intervals one after the other. -/
theorem apart_pointSlot {p p' : Pts (intervals X)} (hne : p ≠ p') {q : Fin Y.points.1}
    (h : f.1.1.map (ptsEquiv X p) = some q) (h' : f.1.1.map (ptsEquiv X p') = some q) :
    Apart (pointSlot f p) (pointSlot f p') := by
  rw [pointSlot_eq f h, pointSlot_eq f h']
  have hp := (f.1.1.mem_fibre _ q).2 h
  have hp' := (f.1.1.mem_fibre _ q).2 h'
  rcases lt_trichotomy ((f.1.1.fibre q).idxOf (ptsEquiv X p))
    ((f.1.1.fibre q).idxOf (ptsEquiv X p')) with hl | hl | hl
  · exact Or.inl (hi_slot_le_lo_slot hl (List.idxOf_lt_length_iff.2 hp'))
  · exact absurd ((ptsEquiv X).injective ((List.idxOf_inj hp).1 hl)) hne
  · exact Or.inr (hi_slot_le_lo_slot hl (List.idxOf_lt_length_iff.2 hp))

/-- The interval of a module goes to the last place of a module. -/
theorem marked_slotTarget {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (c : Fin (memberCard X i)) (hc : ((intervals X).2 i).marked c = true) :
    ((intervals Y).2 j).marked (slotTarget f h c) = true ∧
      (pointSlot f ⟨i, c⟩).scale 0 + (pointSlot f ⟨i, c⟩).shift 0 = 1 := by
  have hp := (marked_iff (X := X) ⟨i, c⟩).1 hc
  have hmap := ptsEquiv_slotTarget f h c
  have hq := f.1.1.mem_of_map_eq hp hmap
  refine ⟨(marked_iff (X := Y) ⟨j, slotTarget f h c⟩).2 hq, ?_⟩
  rw [pointSlot_eq f hmap]
  obtain ⟨l, s, hl, -, hls⟩ := f.1.1.exists_fibre_eq hq
  have hmem := (f.1.1.mem_fibre _ _).2 hmap
  rw [hl] at hmem
  rcases List.mem_append.1 hmem with hm | hm
  · exact absurd hp (hls _ hm)
  · have hs : ptsEquiv X ⟨i, c⟩ = s := List.mem_singleton.1 hm
    refine slot_end ?_
    rw [hl, hs, List.idxOf_append_of_notMem fun hm' => hls s hm' (hs ▸ hp)]
    simp

/-- The images of the slots of two intervals with one target are disjoint. -/
theorem disjoint_slot {i i' : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (h' : f.1.2 i' = some j) {c : Fin (memberCard X i)} {c' : Fin (memberCard X i')}
    (hne : (⟨i, c⟩ : Pts (intervals X)) ≠ ⟨i', c'⟩) (ht : slotTarget f h c = slotTarget f h' c')
    (y y' : Cube 1) : (pointSlot f ⟨i, c⟩).apply y ≠ (pointSlot f ⟨i', c'⟩).apply y' := fun he =>
  Set.disjoint_left.1 (disjoint_of_apart (apart_pointSlot f hne (ptsEquiv_slotTarget f h c)
    (ht ▸ ptsEquiv_slotTarget f h' c'))) ⟨y, rfl⟩ ⟨y', he.symm⟩

/-- The embedding of one member. -/
def memberSlots {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j) :
    (intervals X).2 i ⟶ (intervals Y).2 j :=
  HalfCubes.ofData _ _ (slotTarget f h) (fun c => pointSlot f ⟨i, c⟩)
    (fun ⟨c, y⟩ ⟨c', y'⟩ he => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      by_cases hc : c = c'
      · subst hc
        exact Prod.ext rfl (RectMap.apply_injective _ h₂)
      · exact absurd h₂ (disjoint_slot f h h (fun e => hc (eq_of_heq (Sigma.mk.inj e).2)) h₁ y y'))
    (marked_slotTarget f h)

/-- The targets of the embedding of one member. -/
theorem target_memberSlots {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (c : Fin (memberCard X i)) : HalfCubes.target (memberSlots f h) c = slotTarget f h c :=
  HalfCubes.target_ofData ((intervals X).2 i) ((intervals Y).2 j) _ _ _ _ c

/-- The parts of the embedding of one member. -/
theorem part_memberSlots {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j)
    (c : Fin (memberCard X i)) : HalfCubes.part (memberSlots f h) c = pointSlot f ⟨i, c⟩ :=
  HalfCubes.part_ofData ((intervals X).2 i) ((intervals Y).2 j) _ _ _ _ c

/-- The component of a member. -/
def slotsComponent (i : Fin X.card) :
    OperadicNerve.Fam.Component (intervals X) (intervals Y) i :=
  if h : ∃ j, f.1.2 i = some j then Sum.inr ⟨h.choose, memberSlots f h.choose_spec⟩
  else Sum.inl PUnit.unit

/-- The component of a member that is sent into a member. -/
theorem slotsComponent_eq {i : Fin X.card} {j : Fin Y.card} (h : f.1.2 i = some j) :
    slotsComponent f i = Sum.inr ⟨j, memberSlots f h⟩ := by
  have hex : ∃ j, f.1.2 i = some j := ⟨j, h⟩
  obtain rfl : hex.choose = j := Option.some.inj (hex.choose_spec.symm.trans h)
  exact dif_pos hex

/-- The targets and indices of the slots. -/
theorem slotsComponent_eq_inr {i : Fin X.card} {j : Fin Y.card}
    {g : (intervals X).2 i ⟶ (intervals Y).2 j} (h : slotsComponent f i = Sum.inr ⟨j, g⟩) :
    ∃ hj : f.1.2 i = some j, g = memberSlots f hj := by
  by_cases hex : ∃ j, f.1.2 i = some j
  · obtain ⟨j', hj'⟩ := hex
    rw [slotsComponent_eq f hj'] at h
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨hj', (eq_of_heq hg).symm⟩
  · rw [slotsComponent, dif_neg hex] at h
    exact absurd h Sum.inl_ne_inr

/-- An operation as a morphism of families of intervals. -/
def slots : intervals X ⟶ intervals Y :=
  ⟨slotsComponent f, fun i j g _ => g.1.injective_map, fun i i' j g g' hii' hg hg' => by
    obtain ⟨hj, rfl⟩ := slotsComponent_eq_inr f hg
    obtain ⟨hj', rfl⟩ := slotsComponent_eq_inr f hg'
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, he⟩
    have he' : (slotTarget f hj' c', (pointSlot f ⟨i', c'⟩).apply y') =
        (slotTarget f hj c, (pointSlot f ⟨i, c⟩).apply y) := he
    exact disjoint_slot f hj hj' (fun e => hii' (congrArg Sigma.fst e))
      (congrArg Prod.fst he').symm y y' (congrArg Prod.snd he').symm⟩

/-- A morphism of families of intervals *represents* an operation: it has its indices and targets
and puts every fibre in its order. -/
def Represents (F : intervals X ⟶ intervals Y) : Prop :=
  OperadicNerve.Fam.Hom.index F = f.1.2 ∧
    (∀ p, (pointTarget F p).map (ptsEquiv Y) = f.1.1.map (ptsEquiv X p)) ∧
      ∀ q, (f.1.1.fibre q).Pairwise fun a b =>
        lo (pointPart F ((ptsEquiv X).symm a)) < lo (pointPart F ((ptsEquiv X).symm b))

/-- The slots represent the operation. -/
theorem represents_slots : Represents f (slots f) := by
  have hnone : ∀ i, f.1.2 i = none → slotsComponent f i = Sum.inl PUnit.unit := fun i hi =>
    dif_neg fun ⟨j, hj⟩ => Option.some_ne_none j (hj.symm.trans hi)
  refine ⟨funext fun i => ?_, fun ⟨i, c⟩ => ?_, fun q => ?_⟩
  · rcases hi : f.1.2 i with _ | j
    · exact OperadicNerve.Fam.Hom.index_of_eq_inl _ (hnone i hi)
    · exact OperadicNerve.Fam.Hom.index_of_eq_inr _ (slotsComponent_eq f hi)
  · rcases hi : f.1.2 i with _ | j
    · have h₁ := f.2 (ptsEquiv X ⟨i, c⟩)
      rw [index_ptsEquiv, hi] at h₁
      rw [Option.map_eq_none_iff.1 h₁.symm,
        show pointTarget (slots f) ⟨i, c⟩ = none by simp [pointTarget, slots, hnone i hi],
        Option.map_none]
    · rw [(pointTarget_of_eq (F := slots f) (slotsComponent_eq f hi) c).1, Option.map_some]
      exact (congrArg (fun t => some (ptsEquiv Y ⟨j, t⟩)) (target_memberSlots f hi c)).trans
        (ptsEquiv_slotTarget f hi c).symm
  · have hval : ∀ a, a ∈ f.1.1.fibre q → pointPart (slots f) ((ptsEquiv X).symm a) =
        slot (f.1.1.fibre q).length ((f.1.1.fibre q).idxOf a) := fun a ha => by
      have hm := (f.1.1.mem_fibre a q).1 ha
      have hi : f.1.2 ((ptsEquiv X).symm a).1 = some (Y.index q) := by
        rw [fst_ptsEquiv_symm, f.2 a, hm, Option.map_some]
      refine ((pointTarget_of_eq (F := slots f) (slotsComponent_eq f hi) _).2.trans
        (part_memberSlots f hi _)).trans ?_
      have he : ptsEquiv X ⟨((ptsEquiv X).symm a).1, ((ptsEquiv X).symm a).2⟩ = a :=
        (ptsEquiv X).apply_symm_apply a
      exact (pointSlot_eq f (q := q) ((congrArg f.1.1.map he).trans hm)).trans
        (congrArg (fun b => slot (f.1.1.fibre q).length ((f.1.1.fibre q).idxOf b)) he)
    rw [List.pairwise_iff_getElem]
    intro r r' hr hr' hlt
    rw [hval _ (List.getElem_mem hr), hval _ (List.getElem_mem hr'),
      (f.1.1.nodup_fibre q).idxOf_getElem r hr, (f.1.1.nodup_fibre q).idxOf_getElem r' hr']
    exact (lo_lt_hi _).trans_le (hi_slot_le_lo_slot hlt hr')

variable {f}

/-- A point of a fibre is sent to that target. -/
theorem pointTarget_eq_of_mem {F : intervals X ⟶ intervals Y} (hF : Represents f F)
    {q : Fin Y.points.1} {a : Fin X.points.1} (ha : a ∈ f.1.1.fibre q) :
    pointTarget F ((ptsEquiv X).symm a) = some ((ptsEquiv Y).symm q) := by
  have h := hF.2.1 ((ptsEquiv X).symm a)
  rw [Equiv.apply_symm_apply, (f.1.1.mem_fibre a q).1 ha] at h
  obtain ⟨t, ht, htq⟩ := Option.map_eq_some_iff.1 h
  rw [ht, ← htq, Equiv.symm_apply_apply]

/-- Representing morphisms are in one class. -/
theorem Represents.sameOrder {F G : intervals X ⟶ intervals Y} (hF : Represents f F)
    (hG : Represents f G) : SameOrder F G := by
  refine ⟨hF.1.trans hG.1.symm, funext fun p => Option.map_injective (ptsEquiv Y).injective
    ((hF.2.1 p).trans (hG.2.1 p).symm), fun p p' r hne hp hp' => ?_⟩
  have hmem : ∀ p, pointTarget F p = some r → ptsEquiv X p ∈ f.1.1.fibre (ptsEquiv Y r) :=
    fun p hp => (f.1.1.mem_fibre _ _).2 (by rw [← hF.2.1 p, hp, Option.map_some])
  have key : (f.1.1.fibre (ptsEquiv Y r)).Pairwise fun a b =>
      (lo (pointPart F ((ptsEquiv X).symm a)) < lo (pointPart F ((ptsEquiv X).symm b)) ↔
        lo (pointPart G ((ptsEquiv X).symm a)) < lo (pointPart G ((ptsEquiv X).symm b))) ∧
      (lo (pointPart F ((ptsEquiv X).symm b)) < lo (pointPart F ((ptsEquiv X).symm a)) ↔
        lo (pointPart G ((ptsEquiv X).symm b)) < lo (pointPart G ((ptsEquiv X).symm a))) :=
    ((hF.2.2 _).and (hG.2.2 _)).imp fun h =>
      ⟨iff_of_true h.1 h.2, iff_of_false (not_lt.2 h.1.le) (not_lt.2 h.2.le)⟩
  have := (@List.Pairwise.forall _ _ _ ⟨fun _ _ h => ⟨h.2, h.1⟩⟩ key _ (hmem p hp) _
    (hmem p' hp') fun e => hne ((ptsEquiv X).injective e)).1
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

/-- The identity represents the identity. -/
theorem represents_id (X : ModuleFamily.{1}) : Represents (𝟙 X) (𝟙 (intervals X)) :=
  ⟨rfl, fun _ => rfl, fun _ => List.pairwise_singleton _ _⟩

/-- A composite of representing morphisms represents the composite. -/
theorem Represents.comp {g : Y ⟶ Z} {F : intervals X ⟶ intervals Y}
    {G : intervals Y ⟶ intervals Z} (hF : Represents f F) (hG : Represents g G) :
    Represents (f ≫ g) (F ≫ G) := by
  refine ⟨funext fun i => ?_, fun p => ?_, fun r => List.pairwise_flatMap.2 ⟨fun q hq => ?_, ?_⟩⟩
  · rw [OperadicNerve.Fam.Hom.index_comp, hF.1, hG.1]
    rfl
  · rw [pointTarget_comp]
    change _ = (f.1.1.map (ptsEquiv X p)).bind g.1.1.map
    rw [← hF.2.1 p]
    cases pointTarget F p with
    | none => rfl
    | some t => exact hG.2.1 t
  · refine (hF.2.2 q).imp_of_mem fun {a b} ha hb hlt => ?_
    have hGq := pointTarget_eq_of_mem hG hq
    rw [pointPart_comp F G (pointTarget_eq_of_mem hF ha) hGq,
      pointPart_comp F G (pointTarget_eq_of_mem hF hb) hGq]
    have := mul_lt_mul_of_pos_left hlt
      ((pointPart G ((ptsEquiv Y).symm q)).scale_pos 0)
    simp only [lo, RectMap.scale_comp, RectMap.shift_comp] at this ⊢
    linarith
  · refine (List.Pairwise.imp_of_mem ?_ ((hG.2.2 r).and (g.1.1.nodup_fibre r)))
    intro q q' hq hq' h a ha b hb
    have h₁ := pointTarget_eq_of_mem hG hq
    have h₂ := pointTarget_eq_of_mem hG hq'
    rw [pointPart_comp F G (pointTarget_eq_of_mem hF ha) h₁,
      pointPart_comp F G (pointTarget_eq_of_mem hF hb) h₂]
    have hap := apart_of_pointTarget_eq G (fun e => h.2 ((ptsEquiv Y).symm.injective e)) h₁ h₂
    exact ((lo_comp_lt_hi _ _).trans_le (hap.lo_lt_iff.1 h.1)).trans_le (lo_le_lo_comp _ _)

/-- Operations as classes of morphisms of families of intervals. -/
def intervalClasses : ModuleFamily.{1} ⥤ Classes where
  obj X := classOf.obj (intervals X)
  map f := classOf.map (slots f)
  map_id X := ((classOf_map_eq_iff _ _).2 ((represents_slots _).sameOrder (represents_id X))).trans
    (classOf.map_id _)
  map_comp f g := ((classOf_map_eq_iff _ _).2
    ((represents_slots _).sameOrder ((represents_slots f).comp (represents_slots g)))).trans
      (classOf.map_comp _ _)

/-- The classes of operations lie over their index maps. -/
theorem intervalClasses_classIndex : intervalClasses ⋙ classIndex = ModuleFamily.indexFunctor :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (represents_slots f).1

/-- **The envelope of left modules maps to the operadic nerve of intervals**, over finite pointed
sets, by the classes of the operations. -/
theorem exists_moduleIntervals :
    ∃ Λ : nerve ModuleFamily.{1} ⟶
        OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)),
      Λ ≫ toClasses = nerveMap intervalClasses ∧
        Λ ≫ OperadicNerve.proj _ _ = moduleEnvelope.{1} := by
  obtain ⟨s, hs, hs'⟩ := exists_section_toClasses
  refine ⟨nerveMap intervalClasses ≫ s, by rw [Category.assoc, hs, Category.comp_id], ?_⟩
  rw [Category.assoc, hs']
  ext d x
  exact congrArg (fun F : ModuleFamily.{1} ⥤ FinPtd.{1} =>
    (x : ComposableArrows ModuleFamily.{1} d.unop.len) ⋙ F) intervalClasses_classIndex

end FieldTheoryResults.DefectTriple.HalfIntervals
