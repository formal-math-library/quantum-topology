/-
Configurations of some of the points of a set of indices.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointPushing
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Configurations of some of the points of a set of indices

An anchor configuration gives each index either nothing or a point of an open set, different
indices getting different points.  Reindexing along a partial injection is a Serre fibration:
the indices with points stay the same along a homotopy, and forgetting points is a Serre
fibration.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Anchors`, `FieldTheoryResults.DefectTriple.reindexAnchors`
* `FieldTheoryResults.DefectTriple.isSerreFibration_reindexAnchors`

See more: Fadell and Neuwirth, *Configuration spaces*.
-/

noncomputable section

open Set unitInterval Topology

namespace FieldTheoryResults.DefectTriple

variable {E : Type*} [NormedAddCommGroup E] {ι κ : Type*}

/-- Points in a set at some of the indices, different at different indices. -/
abbrev Anchors (ι : Type*) (V : Set E) : Type _ :=
  {c : ι → PUnit.{1} ⊕ E // (∀ i y, c i = Sum.inr y → y ∈ V) ∧
    ∀ i i' y, c i = Sum.inr y → c i' = Sum.inr y → i = i'}

/-- The value at an index, the origin where there is none. -/
def anchorValue : PUnit.{1} ⊕ E → E := Sum.elim (fun _ => 0) id

theorem continuous_anchorValue : Continuous (anchorValue : PUnit.{1} ⊕ E → E) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_id⟩

theorem isLocallyConstant_isRight :
    IsLocallyConstant (Sum.isRight : PUnit.{1} ⊕ E → Bool) :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩)

/-- The anchors read along a partial injection. -/
def reindexAnchors (φ : ι → Option κ) (hφ : ∀ i i' a, φ i = some a → φ i' = some a → i = i')
    (V : Set E) : C(Anchors κ V, Anchors ι V) :=
  ⟨fun c => ⟨fun i => (φ i).elim (Sum.inl PUnit.unit) c.1, fun i y h => by
      rcases hi : φ i with _ | a
      · simp [hi] at h
      · exact c.2.1 a y (by simpa [hi] using h),
    fun i i' y h h' => by
      rcases hi : φ i with _ | a
      · simp [hi] at h
      rcases hi' : φ i' with _ | a'
      · simp [hi'] at h'
      obtain rfl : a = a' := c.2.2 a a' y (by simpa [hi] using h) (by simpa [hi'] using h')
      exact hφ i i' a hi hi'⟩,
    (continuous_pi fun i => by
      cases φ i
      · exact continuous_const
      · exact (continuous_apply _).comp continuous_subtype_val).subtype_mk _⟩

variable [NormedSpace ℝ E] [Fintype ι]

/-- Reindexing anchors along a partial injection is a Serre fibration. -/
theorem isSerreFibration_reindexAnchors (φ : ι → Option κ)
    (hφ : ∀ i i' a, φ i = some a → φ i' = some a → i = i') {V : Set E} (hV : IsOpen V) :
    DeltaGeneratedQuillen.IsSerreFibration (reindexAnchors φ hφ V) := by
  classical
  intro n g H hgH
  let c₀ : I^(Fin n) := fun _ => 0
  -- the indices with points
  let S : κ → Prop := fun a => ((g c₀).1 a).isRight = true
  have hg : ∀ c a, ((g c).1 a).isRight = ((g c₀).1 a).isRight := fun c a =>
    (isLocallyConstant_isRight.comp_continuous
      (((continuous_apply a).comp continuous_subtype_val).comp g.continuous)).apply_eq_of_preconnectedSpace
        c c₀
  have hH : ∀ z i, ((H z).1 i).isRight = ((φ i).elim false fun a => ((g c₀).1 a).isRight) :=
    fun z i => by
      have h : ((H z).1 i).isRight = ((H (c₀, 0)).1 i).isRight :=
        (isLocallyConstant_isRight.comp_continuous (((continuous_apply i).comp
          continuous_subtype_val).comp H.continuous)).apply_eq_of_preconnectedSpace z (c₀, 0)
      rw [h, hgH c₀]
      show ((φ i).elim (Sum.inl PUnit.unit) (g c₀).1).isRight = _
      cases φ i <;> rfl
  have hval : ∀ {w : PUnit.{1} ⊕ E}, w.isRight = true → w = Sum.inr (anchorValue w) :=
      fun {w} h => by
    cases w
    · simp at h
    · rfl
  let M := {i : ι // ∃ a, φ i = some a ∧ S a}
  let j : M ↪ Subtype S :=
    ⟨fun i => ⟨i.2.choose, i.2.choose_spec.2⟩, fun i i' h => Subtype.ext (hφ _ _ i'.2.choose
      (i.2.choose_spec.1.trans (congrArg (fun a : Subtype S => some a.1) h))
      i'.2.choose_spec.1)⟩
  have hgS : ∀ c (a : Subtype S), (g c).1 a.1 = Sum.inr (anchorValue ((g c).1 a.1)) := fun c a =>
    hval ((hg c a.1).trans a.2)
  have hHM : ∀ z (i : M), (H z).1 i.1 = Sum.inr (anchorValue ((H z).1 i.1)) := fun z i => by
    obtain ⟨a, ha, hS⟩ := i.2
    exact hval (by rw [hH, ha]; exact hS)
  let g' : C(I^(Fin n), PointConfigurations (Subtype S) V) :=
    ⟨fun c => ⟨fun a : Subtype S => anchorValue ((g c).1 a.1), fun a a' h => Subtype.ext
        ((g c).2.2 _ _ _ (hgS c a) ((hgS c a').trans (congrArg Sum.inr h.symm))),
      fun a => (g c).2.1 _ _ (hgS c a)⟩,
      (continuous_pi fun a : Subtype S => continuous_anchorValue.comp (((continuous_apply a.1).comp
        continuous_subtype_val).comp g.continuous)).subtype_mk _⟩
  let H' : C((I^(Fin n)) × I, PointConfigurations M V) :=
    ⟨fun z => ⟨fun i : M => anchorValue ((H z).1 i.1), fun i i' h => Subtype.ext
        ((H z).2.2 _ _ _ (hHM z i) ((hHM z i').trans (congrArg Sum.inr h.symm))),
      fun i => (H z).2.1 _ _ (hHM z i)⟩,
      (continuous_pi fun i : M => continuous_anchorValue.comp (((continuous_apply i.1).comp
        continuous_subtype_val).comp H.continuous)).subtype_mk _⟩
  obtain ⟨G', hG'₀, hG'⟩ := isSerreFibration_forgetPoints j hV n g' H' fun c =>
    Subtype.ext (funext fun i => by
      show anchorValue ((H (c, 0)).1 i.1) = anchorValue ((g c).1 i.2.choose)
      rw [hgH c]
      have e : φ i.1 = some i.2.choose := i.2.choose_spec.1
      show anchorValue ((φ i.1).elim (Sum.inl PUnit.unit) (g c).1) = _
      exact congrArg (fun o : Option κ => anchorValue (o.elim (Sum.inl PUnit.unit) (g c).1)) e)
  let G : (I^(Fin n)) × I → Anchors κ V := fun z =>
    ⟨fun a => if h : S a then Sum.inr ((G' z).1 ⟨a, h⟩) else Sum.inl PUnit.unit, fun a y h => by
        dsimp only at h
        split at h
        · exact Sum.inr.inj h ▸ (G' z).2.2 _
        · simp at h,
      fun a a' y h h' => by
        dsimp only at h h'
        split at h
        · split at h'
          · exact congrArg Subtype.val ((G' z).2.1 ((Sum.inr.inj h).trans (Sum.inr.inj h').symm))
          · simp at h'
        · simp at h⟩
  have hG : Continuous G := (continuous_pi fun a => by
    split
    · exact continuous_inr.comp (((continuous_apply _).comp continuous_subtype_val).comp
        G'.continuous)
    · exact continuous_const).subtype_mk _
  refine ⟨⟨G, hG⟩, fun c => Subtype.ext (funext fun a => ?_),
    ContinuousMap.ext fun z => Subtype.ext (funext fun i => ?_)⟩
  · show dite _ _ _ = (g c).1 a
    split
    · rename_i h
      rw [hG'₀ c]
      exact (hgS c ⟨a, h⟩).symm
    · rename_i h
      have h' : ((g c).1 a).isRight = false := (hg c a).trans (Bool.eq_false_iff.2 h)
      cases hw : (g c).1 a with
      | inl => rfl
      | inr y => simp [hw] at h'
  · show (φ i).elim (Sum.inl PUnit.unit) (G z).1 = (H z).1 i
    by_cases hi : ∃ a, φ i = some a ∧ S a
    · have e : ((G' z).1 (j ⟨i, hi⟩)) = anchorValue ((H z).1 i) :=
        congrFun (congrArg Subtype.val (DFunLike.congr_fun hG' z)) ⟨i, hi⟩
      rw [show φ i = some (j ⟨i, hi⟩).1 from hi.choose_spec.1]
      show dite _ _ _ = _
      rw [dif_pos (j ⟨i, hi⟩).2, hHM z ⟨i, hi⟩]
      exact congrArg Sum.inr e
    · have h : ((H z).1 i).isRight = false := by
        rw [hH]
        rcases ha : φ i with _ | a
        · rfl
        · exact Bool.eq_false_iff.2 fun h => hi ⟨a, ha, h⟩
      cases hw : (H z).1 i with
      | inr y => simp [hw] at h
      | inl =>
        rcases ha : φ i with _ | a
        · rfl
        · show dite _ _ _ = _
          rw [dif_neg fun h => hi ⟨a, ha, h⟩]

end FieldTheoryResults.DefectTriple
