/-
Rounding arcs of a curve diagram, up to homotopy away from the marked points.
-/
import Canon.Skein.Diagram.KChain
import Canon.Lemmas.CurveDiagram.LoopPieces

/-!
# Rounding arcs up to homotopy away from the marked points

The arcs which round off a corner of a chain of a curve diagram are compared in the fundamental
groupoid of the surface with the marked points taken out: two arcs at one corner which represent
the same turn, or any two arcs at a corner which is not marked, differ by stretches of the two
weak segments that meet at the corner.

## Main results

* `CurveDiagram.convex_setOf_curve_notMem`: the parameters at which a component misses the
  marked points form an interval.
* `CurveDiagram.mk_strandPath_trans`, `CurveDiagram.mk_strandPath_self`: the stretches of a
  component away from the marked points compose, up to homotopy away from the marked points.
* `CurveDiagram.WeakSegment.TurnArc.mk_arc_eq_of_eqvGen`: two arcs which represent the same turn
  differ by stretches of the two weak segments.
* `CurveDiagram.WeakSegment.TurnArc.mk_arc_eq_of_notMem`: so do any two arcs at a point which is
  not marked.
* `CurveDiagram.WeakSegment.TurnArc.encard_range_arc_inter_support_le`: an arc which meets the
  curves of the diagram at its two ends only meets the diagram in as few points as possible.
-/

open Set Topology

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- On its interval of parameters a component of a curve diagram, as a map of the line, is the
parametrisation of the diagram. -/
theorem curve_of_mem_dom (D : CurveDiagram I S P) {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ}
    (hs : s ∈ dom c) : D.curve c s = D.path c s := by
  rcases c with i | j
  · change D.path (.inl i) (projIcc 0 1 zero_le_one s) = _
    rw [projIcc_of_mem _ hs]
  · rfl

/-- Every point of a component of a curve diagram, as a map of the line, lies on the image of
the diagram. -/
theorem curve_apply_mem_support (D : CurveDiagram I S P) (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) :
    D.curve c s ∈ D.support := by
  rcases c with i | j
  · exact mem_iUnion.2 ⟨.inl i, projIcc 0 1 zero_le_one s, (projIcc 0 1 zero_le_one s).2, rfl⟩
  · exact mem_iUnion.2 ⟨.inr j, s, mem_univ s, rfl⟩

/-- The parameters at which a component of a curve diagram misses the marked points form an
interval: all of the line for a circle, the open unit interval for an arc. -/
theorem convex_setOf_curve_notMem (D : CurveDiagram I S P) (c : Fin D.nA ⊕ Fin D.nL) :
    Convex ℝ {r : ℝ | D.curve c r ∉ P} := by
  rcases c with i | j
  · have h : {r : ℝ | D.curve (.inl i) r ∉ P} = Ioo 0 1 := by
      ext r
      constructor
      · intro h
        by_contra hr
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
        rcases hr with hr | hr
        · refine h ?_
          show D.path (.inl i) (projIcc 0 1 zero_le_one r) ∈ P
          rw [projIcc_of_le_left _ hr]
          exact (D.end_mem i).1
        · refine h ?_
          show D.path (.inl i) (projIcc 0 1 zero_le_one r) ∈ P
          rw [projIcc_of_right_le _ hr]
          exact (D.end_mem i).2
      · intro hr h
        have h' : D.path (.inl i) (projIcc 0 1 zero_le_one r) ∈ P := h
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr)] at h'
        exact D.notMem (.inl i) r hr (Or.inr h')
    rw [h]
    exact convex_Ioo 0 1
  · have h : {r : ℝ | D.curve (.inr j) r ∉ P} = univ := by
      refine eq_univ_of_forall fun r ↦ ?_
      obtain ⟨y, hy, hry⟩ := (D.periodic j).exists_mem_Ico₀ one_pos r
      show D.path (.inr j) r ∉ P
      rw [hry]
      exact fun h ↦ D.notMem (.inr j) y hy (Or.inr h)
    rw [h]
    exact convex_univ

/-- The points between two parameters at which a component misses the marked points are
parameters at which it misses them. -/
theorem add_mul_sub_mem_setOf_curve_notMem {c : Fin D.nA ⊕ Fin D.nL} {r₁ r₂ : ℝ}
    (h₁ : D.curve c r₁ ∉ P) (h₂ : D.curve c r₂ ∉ P) (t : unitInterval) :
    r₁ + t * (r₂ - r₁) ∈ {r : ℝ | D.curve c r ∉ P} := by
  have h := convex_setOf_curve_notMem D c h₁ h₂ (sub_nonneg.2 t.2.2) t.2.1
    (sub_add_cancel 1 (t : ℝ))
  have e : (1 - (t : ℝ)) • r₁ + (t : ℝ) • r₂ = r₁ + t * (r₂ - r₁) := by
    simp only [smul_eq_mul]
    ring
  rwa [e] at h

/-- The stretch of a component between two parameters at which it misses the marked points
misses the marked points. -/
theorem strandPath_mem_compl {c : Fin D.nA ⊕ Fin D.nL} {r₁ r₂ : ℝ} (h₁ : D.curve c r₁ ∉ P)
    (h₂ : D.curve c r₂ ∉ P) (t : unitInterval) : D.strandPath c r₁ r₂ t ∈ (↑P : Set S)ᶜ :=
  add_mul_sub_mem_setOf_curve_notMem h₁ h₂ t

/-- Two consecutive stretches of a component, away from the marked points, make up the stretch
from the first parameter to the last, up to homotopy in the surface with the marked points
taken out. -/
theorem mk_strandPath_trans {c : Fin D.nA ⊕ Fin D.nL} {r₁ r₂ r₃ : ℝ}
    (h₁₂ : ∀ t, D.strandPath c r₁ r₂ t ∈ (↑P : Set S)ᶜ)
    (h₂₃ : ∀ t, D.strandPath c r₂ r₃ t ∈ (↑P : Set S)ᶜ)
    (h₁₃ : ∀ t, D.strandPath c r₁ r₃ t ∈ (↑P : Set S)ᶜ) :
    (Path.Homotopic.Quotient.mk ((D.strandPath c r₁ r₂).subtypeMk h₁₂)).trans
        (Path.Homotopic.Quotient.mk ((D.strandPath c r₂ r₃).subtypeMk h₂₃)) =
      Path.Homotopic.Quotient.mk ((D.strandPath c r₁ r₃).subtypeMk h₁₃) := by
  have h₁ : D.curve c r₁ ∉ P := by
    have h := h₁₂ 0
    rwa [Path.source] at h
  have h₂ : D.curve c r₂ ∉ P := by
    have h := h₂₃ 0
    rwa [Path.source] at h
  have h₃ : D.curve c r₃ ∉ P := by
    have h := h₂₃ 1
    rwa [Path.target] at h
  have hmem : ∀ t, ((D.strandPath c r₁ r₂).trans (D.strandPath c r₂ r₃)) t ∈ (↑P : Set S)ᶜ :=
    Path.trans_mem h₁₂ h₂₃
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq,
    ← Path.subtypeMk_trans _ _ _ _ hmem, ← Path.exists_homotopy_forall_mem_iff]
  let l : ∀ a b : ℝ, Path a b := fun a b ↦
    ⟨⟨fun t : unitInterval ↦ a + t * (b - a), by fun_prop⟩, by simp, by simp⟩
  obtain ⟨F, hF⟩ := Path.exists_homotopy_of_eq_comp (D.curve c).continuous
    (convex_setOf_curve_notMem D c) ((l r₁ r₂).trans (l r₂ r₃)) (l r₁ r₃)
    (Path.trans_mem (add_mul_sub_mem_setOf_curve_notMem h₁ h₂)
      (add_mul_sub_mem_setOf_curve_notMem h₂ h₃)) (add_mul_sub_mem_setOf_curve_notMem h₁ h₃)
    ((D.strandPath c r₁ r₂).trans (D.strandPath c r₂ r₃)) (D.strandPath c r₁ r₃)
    (fun t ↦ by
      show _ = ((l r₁ r₂).trans (l r₂ r₃)).map (D.curve c).continuous t
      rw [Path.map_trans, Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl) fun t ↦ rfl
  refine ⟨F, fun z ↦ ?_⟩
  obtain ⟨r, hr, e⟩ := hF z
  rw [← e]
  exact hr

/-- The stretch of a component from a parameter to itself is null-homotopic. -/
theorem mk_strandPath_self {c : Fin D.nA ⊕ Fin D.nL} {r : ℝ}
    (h : ∀ t, D.strandPath c r r t ∈ (↑P : Set S)ᶜ) :
    Path.Homotopic.Quotient.mk ((D.strandPath c r r).subtypeMk h) =
      Path.Homotopic.Quotient.refl _ := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  congr 1
  ext t
  show D.curve c (r + t * (r - r)) = D.curve c r
  rw [sub_self, mul_zero, add_zero]

namespace WeakSegment.TurnArc

variable {σ τ : D.WeakSegment} {e₁ e₂ : Bool}

/-- A rounding arc misses the marked points. -/
theorem arc_mem_compl (T : σ.TurnArc τ e₁ e₂) (t : unitInterval) : T.arc t ∈ (↑P : Set S)ᶜ :=
  (T.range_arc ⟨t, rfl⟩).2

/-- A rounding arc leaves the first weak segment at a point which is not marked. -/
theorem curve_fst_notMem (T : σ.TurnArc τ e₁ e₂) : D.curve σ.comp T.fst ∉ P := by
  have h := T.arc_mem_compl 0
  rwa [Path.source] at h

/-- A rounding arc joins the second weak segment at a point which is not marked. -/
theorem curve_snd_notMem (T : σ.TurnArc τ e₁ e₂) : D.curve τ.comp T.snd ∉ P := by
  have h := T.arc_mem_compl 1
  rwa [Path.target] at h

/-- Two arcs which represent the same turn differ, up to homotopy in the surface with the marked
points taken out, by stretches of the two weak segments: the first arc is homotopic to the
path which follows the first segment to the start of the second arc, then the second arc, then
the second segment back to the end of the first arc. -/
theorem mk_arc_eq_of_eqvGen {T T' : σ.TurnArc τ e₁ e₂}
    (h : Relation.EqvGen Slides T T') :
    Path.Homotopic.Quotient.mk (T.arc.subtypeMk T.arc_mem_compl) =
      (Path.Homotopic.Quotient.mk ((D.strandPath σ.comp T.fst T'.fst).subtypeMk
        (strandPath_mem_compl T.curve_fst_notMem T'.curve_fst_notMem))).trans
      ((Path.Homotopic.Quotient.mk (T'.arc.subtypeMk T'.arc_mem_compl)).trans
        (Path.Homotopic.Quotient.mk ((D.strandPath τ.comp T'.snd T.snd).subtypeMk
          (strandPath_mem_compl T'.curve_snd_notMem T.curve_snd_notMem)))) := by
  induction h with
  | rel T T' h =>
    obtain ⟨-, F, hF⟩ := h
    have hmem' : ∀ t, (T'.arc.trans (D.strandPath τ.comp T'.snd T.snd)) t ∈ (↑P : Set S)ᶜ :=
      Path.trans_mem T'.arc_mem_compl
        (strandPath_mem_compl T'.curve_snd_notMem T.curve_snd_notMem)
    have hmem : ∀ t, ((D.strandPath σ.comp T.fst T'.fst).trans
        (T'.arc.trans (D.strandPath τ.comp T'.snd T.snd))) t ∈ (↑P : Set S)ᶜ :=
      Path.trans_mem (strandPath_mem_compl T.curve_fst_notMem T'.curve_fst_notMem) hmem'
    have h1 := (Path.exists_homotopy_forall_mem_iff T.arc _ T.arc_mem_compl hmem).1
      ⟨F, fun z ↦ (hF z).2⟩
    rw [Path.subtypeMk_trans _ _
      (strandPath_mem_compl T.curve_fst_notMem T'.curve_fst_notMem) hmem' hmem,
      Path.subtypeMk_trans _ _ T'.arc_mem_compl
        (strandPath_mem_compl T'.curve_snd_notMem T.curve_snd_notMem) hmem'] at h1
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 h1
  | refl T =>
    rw [mk_strandPath_self, mk_strandPath_self, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.refl_trans]
  | symm T T' _ ih =>
    rw [ih, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      mk_strandPath_trans _ _
        (strandPath_mem_compl T'.curve_snd_notMem T'.curve_snd_notMem),
      mk_strandPath_self, Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc,
      mk_strandPath_trans _ _
        (strandPath_mem_compl T'.curve_fst_notMem T'.curve_fst_notMem),
      mk_strandPath_self, Path.Homotopic.Quotient.refl_trans]
  | trans T T' T'' _ _ ih₁ ih₂ =>
    rw [ih₁, ih₂, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      mk_strandPath_trans _ _
        (strandPath_mem_compl T''.curve_snd_notMem T.curve_snd_notMem),
      ← Path.Homotopic.Quotient.trans_assoc,
      mk_strandPath_trans _ _
        (strandPath_mem_compl T.curve_fst_notMem T''.curve_fst_notMem)]

/-- At a point which is not marked, any two arcs from the first weak segment to the second
differ, up to homotopy in the surface with the marked points taken out, by stretches of the two
weak segments: each of them is homotopic inside its disc to the corner itself. -/
theorem mk_arc_eq_of_notMem (T T' : σ.TurnArc τ e₁ e₂)
    (hp : D.curve σ.comp (σ.endpoint e₁) ∉ P) :
    Path.Homotopic.Quotient.mk (T.arc.subtypeMk T.arc_mem_compl) =
      (Path.Homotopic.Quotient.mk ((D.strandPath σ.comp T.fst T'.fst).subtypeMk
        (strandPath_mem_compl T.curve_fst_notMem T'.curve_fst_notMem))).trans
      ((Path.Homotopic.Quotient.mk (T'.arc.subtypeMk T'.arc_mem_compl)).trans
        (Path.Homotopic.Quotient.mk ((D.strandPath τ.comp T'.snd T.snd).subtypeMk
          (strandPath_mem_compl T'.curve_snd_notMem T.curve_snd_notMem)))) := by
  have hq : D.curve τ.comp (τ.endpoint e₂) ∉ P := by
    rw [T.endpoint_eq]
    exact hp
  have hcast : ∀ (T₀ : σ.TurnArc τ e₁ e₂) (t : unitInterval),
      ((D.strandPath τ.comp (τ.endpoint e₂) T₀.snd).cast T₀.endpoint_eq.symm rfl) t ∈
        (↑P : Set S)ᶜ :=
    fun T₀ t ↦ strandPath_mem_compl hq T₀.curve_snd_notMem t
  -- each arc is homotopic, inside its disc, to the corner
  have key : ∀ T₀ : σ.TurnArc τ e₁ e₂,
      Path.Homotopic.Quotient.mk (T₀.arc.subtypeMk T₀.arc_mem_compl) =
        (Path.Homotopic.Quotient.mk ((D.strandPath σ.comp T₀.fst (σ.endpoint e₁)).subtypeMk
          (strandPath_mem_compl T₀.curve_fst_notMem hp))).trans
        (Path.Homotopic.Quotient.mk (((D.strandPath τ.comp (τ.endpoint e₂) T₀.snd).cast
          T₀.endpoint_eq.symm rfl).subtypeMk (hcast T₀))) := by
    intro T₀
    have hJ : ∀ t, ((D.strandPath σ.comp T₀.fst (σ.endpoint e₁)).trans
        ((D.strandPath τ.comp (τ.endpoint e₂) T₀.snd).cast T₀.endpoint_eq.symm rfl)) t ∈
          T₀.nhd :=
      Path.trans_mem (fun t ↦ T₀.tail_fst ⟨_, add_mul_sub_mem_uIcc _ _ t, rfl⟩)
        fun t ↦ T₀.tail_snd ⟨_, add_mul_sub_mem_uIcc _ _ t, rfl⟩
    obtain ⟨F, hF⟩ := T₀.isClosedDisc.exists_homotopy T₀.arc _
      (fun t ↦ (T₀.range_arc ⟨t, rfl⟩).1) hJ
    have hFP : ∀ z, F z ∈ (↑P : Set S)ᶜ := fun z hz ↦ by
      have e : F z = D.curve σ.comp (σ.endpoint e₁) := T₀.inter_marks ⟨hz, hF z⟩
      rw [e] at hz
      exact hp hz
    have hmem := Path.trans_mem (strandPath_mem_compl T₀.curve_fst_notMem hp) (hcast T₀)
    have h1 := (Path.exists_homotopy_forall_mem_iff T₀.arc _ T₀.arc_mem_compl hmem).1
      ⟨F, hFP⟩
    rw [Path.subtypeMk_trans _ _ (strandPath_mem_compl T₀.curve_fst_notMem hp) (hcast T₀)
      hmem] at h1
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 h1
  -- the corner of the first arc is the corner of the second followed by a stretch
  have hm : (Path.Homotopic.Quotient.mk (((D.strandPath τ.comp (τ.endpoint e₂) T'.snd).cast
      T'.endpoint_eq.symm rfl).subtypeMk (hcast T'))).trans
        (Path.Homotopic.Quotient.mk ((D.strandPath τ.comp T'.snd T.snd).subtypeMk
          (strandPath_mem_compl T'.curve_snd_notMem T.curve_snd_notMem))) =
      Path.Homotopic.Quotient.mk (((D.strandPath τ.comp (τ.endpoint e₂) T.snd).cast
        T.endpoint_eq.symm rfl).subtypeMk (hcast T)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    refine Path.Homotopic.of_forall_eq ?_ ?_ (Path.Homotopic.Quotient.eq.1
      ((Path.Homotopic.Quotient.mk_trans _ _).trans
        (mk_strandPath_trans (strandPath_mem_compl hq T'.curve_snd_notMem)
          (strandPath_mem_compl T'.curve_snd_notMem T.curve_snd_notMem)
          (strandPath_mem_compl hq T.curve_snd_notMem))))
    · intro t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    · exact fun _ ↦ rfl
  rw [key T, key T', Path.Homotopic.Quotient.trans_assoc, hm,
    ← Path.Homotopic.Quotient.trans_assoc,
    mk_strandPath_trans _ _ (strandPath_mem_compl T.curve_fst_notMem hp)]

/-- An arc which meets a set of the surface at its two ends only meets it in as few points as
any arc between the same two points does, when the set contains these two points. -/
theorem encard_range_arc_inter_le (T T' : σ.TurnArc τ e₁ e₂) {X : Set S} (hf : T'.fst = T.fst)
    (hs : T'.snd = T.snd) (h0 : D.curve σ.comp T.fst ∈ X) (h1 : D.curve τ.comp T.snd ∈ X)
    (h : range T.arc ∩ X ⊆ {D.curve σ.comp T.fst, D.curve τ.comp T.snd}) :
    (range T.arc ∩ X).encard ≤ (range T'.arc ∩ X).encard := by
  refine encard_le_encard (h.trans ?_)
  rintro z (rfl | rfl)
  · exact ⟨⟨0, by rw [T'.arc.source, hf]⟩, h0⟩
  · exact ⟨⟨1, by rw [T'.arc.target, hs]⟩, h1⟩

end WeakSegment.TurnArc

/-- An arc which meets the curves of the diagram at its two ends only meets the diagram in as
few points as any arc between the same two points does. -/
theorem WeakSegment.TurnArc.encard_range_arc_inter_support_le {σ τ : D.WeakSegment}
    {e₁ e₂ : Bool} (T T' : σ.TurnArc τ e₁ e₂) (hf : T'.fst = T.fst) (hs : T'.snd = T.snd)
    (h : ∀ c, ∀ s ∈ dom c, D.curve c s ∈ range T.arc →
      D.curve c s = D.curve σ.comp T.fst ∨ D.curve c s = D.curve τ.comp T.snd) :
    (range T.arc ∩ D.support).encard ≤ (range T'.arc ∩ D.support).encard :=
  T.encard_range_arc_inter_le T' hf hs (curve_apply_mem_support D _ _) (curve_apply_mem_support D _ _)
    fun z hz ↦ by
      obtain ⟨c, s, hs', rfl⟩ := mem_iUnion.1 hz.2
      rw [← curve_of_mem_dom D hs'] at hz ⊢
      exact h c s hs' hz.1

end CurveDiagram
