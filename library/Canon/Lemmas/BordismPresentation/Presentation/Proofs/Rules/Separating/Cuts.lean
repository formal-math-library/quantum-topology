/-
Cuts of a standard component across a handle and at a neck.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.RightLevel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Neck

/-!
# Cuts across bordisms

A cut of a bordism is a covering by two closed parts, the first off the incoming and the second
off the outgoing end, which meet in a given set.  The two tubes of a handle cut it, and so does
a seam; cuts are carried into gluings.  So the two tubes of one handle cut a standard component
into the handles before and after it, and so does the neck between two handles.

## Main definitions

* `BordismPresentation.Separating.IsCut X L F G`: the parts `F` and `G` cut `X` along `L`.

## Main results

* `BordismPresentation.Separating.isCut_tubes`: the two tubes of a handle.
* `BordismPresentation.Separating.exists_isCut_component`: a cut of a handle in a component.
* `BordismPresentation.Separating.exists_isCut_componentNeck`: the cut at the neck.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Separating

open BordismB BordismPresentation.Generation BordismPresentation.StandardPiece
open BordismPresentation.Model

variable {M N P : ClosedOrientedManifold 1}

/-- The closed parts `F` and `G` cover `X` and meet in `L`; the incoming end is off `F` and the
outgoing end off `G`. -/
structure IsCut (X : BordismB M N) (L F G : Set X.carrier) : Prop where
  /-- The upper part is closed. -/
  isClosed_upper : IsClosed F
  /-- The lower part is closed. -/
  isClosed_lower : IsClosed G
  /-- The parts cover. -/
  union_eq : F ∪ G = univ
  /-- The parts meet in the set cut along. -/
  inter_eq : F ∩ G = L
  /-- The incoming end is below. -/
  inEnd_notMem : ∀ y, X.inCollar (halfLineMk 0, y) ∉ F
  /-- The outgoing end is above. -/
  outEnd_notMem : ∀ y, X.outCollar (halfLineMk 0, y) ∉ G

/-- The incoming end of a gluing is that of the first piece. -/
theorem glueL_inCollar (S : BordismB M N) (T : BordismB N P) (y : M.carrier) :
    glueL S T (S.inCollar (halfLineMk 0, y)) = (glue S T).inCollar (halfLineMk 0, y) := by
  obtain ⟨ε, hε, hc⟩ := (isGluing_glueL_glueR S T).exists_inCollar
  exact hc _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)

/-- The outgoing end of a gluing is that of the second piece. -/
theorem glueR_outCollar (S : BordismB M N) (T : BordismB N P) (y : P.carrier) :
    glueR S T (T.outCollar (halfLineMk 0, y)) = (glue S T).outCollar (halfLineMk 0, y) := by
  obtain ⟨ε, hε, hc⟩ := (isGluing_glueL_glueR S T).exists_outCollar
  exact hc _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)

/-- A cut of the first piece of a gluing is one of the gluing. -/
theorem IsCut.image_glueL {S : BordismB M N} {L F G : Set S.carrier} (h : IsCut S L F G)
    (T : BordismB N P) :
    IsCut (glue S T) (glueL S T '' L) (glueL S T '' F ∪ range (glueR S T)) (glueL S T '' G) := by
  have hg := isGluing_glueL_glueR S T
  have hno : ∀ x ∈ G, ∀ y, glueR S T y ≠ glueL S T x := fun x hx y e => by
    obtain ⟨z, hz, -⟩ := (hg.eq_iff _ _).1 e.symm
    exact h.outEnd_notMem z (hz ▸ hx)
  refine ⟨(h.isClosed_upper.isCompact.image hg.continuous_left).isClosed.union
      (isCompact_range hg.continuous_right).isClosed,
    (h.isClosed_lower.isCompact.image hg.continuous_left).isClosed, ?_, ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    rcases glue_cases S T w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rcases h.union_eq.symm ▸ mem_univ x with hx | hx
      exacts [.inl (.inl ⟨x, hx, rfl⟩), .inr ⟨x, hx, rfl⟩]
    · exact .inl (.inr ⟨x, rfl⟩)
  · rw [union_inter_distrib_right, ← image_inter hg.injective_left, h.inter_eq,
      union_eq_left]
    rintro _ ⟨⟨y, hy⟩, x, hx, rfl⟩
    exact absurd hy (hno x hx y)
  · rw [← glueL_inCollar] at hy
    rcases hy with ⟨x, hx, e⟩ | ⟨x, e⟩
    · exact h.inEnd_notMem y (hg.injective_left e ▸ hx)
    · obtain ⟨z, hz, -⟩ := (hg.eq_iff _ _).1 e.symm
      exact Set.disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, hz.symm⟩
  · rw [← glueR_outCollar] at hy
    obtain ⟨x, hx, e⟩ := hy
    exact hno x hx _ e.symm

/-- A cut of the second piece of a gluing is one of the gluing. -/
theorem IsCut.image_glueR {T : BordismB N P} {L F G : Set T.carrier} (h : IsCut T L F G)
    (S : BordismB M N) :
    IsCut (glue S T) (glueR S T '' L) (glueR S T '' F) (range (glueL S T) ∪ glueR S T '' G) := by
  have hg := isGluing_glueL_glueR S T
  have hno : ∀ x ∈ F, ∀ y, glueL S T y ≠ glueR S T x := fun x hx y e => by
    obtain ⟨z, -, hz⟩ := (hg.eq_iff _ _).1 e
    exact h.inEnd_notMem z (hz ▸ hx)
  refine ⟨(h.isClosed_upper.isCompact.image hg.continuous_right).isClosed,
    (isCompact_range hg.continuous_left).isClosed.union
      (h.isClosed_lower.isCompact.image hg.continuous_right).isClosed, ?_, ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    rcases glue_cases S T w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact .inr (.inl ⟨x, rfl⟩)
    · rcases h.union_eq.symm ▸ mem_univ x with hx | hx
      exacts [.inl ⟨x, hx, rfl⟩, .inr (.inr ⟨x, hx, rfl⟩)]
  · rw [inter_union_distrib_left, ← image_inter hg.injective_right, h.inter_eq,
      union_eq_right]
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy⟩
    exact absurd hy (hno x hx y)
  · rw [← glueL_inCollar] at hy
    obtain ⟨x, hx, e⟩ := hy
    exact hno x hx _ e.symm
  · rw [← glueR_outCollar] at hy
    rcases hy with ⟨x, e⟩ | ⟨x, hx, e⟩
    · obtain ⟨z, -, hz⟩ := (hg.eq_iff _ _).1 e
      exact Set.disjoint_left.1 T.disjoint_range ⟨_, hz.symm⟩ ⟨_, rfl⟩
    · exact h.outEnd_notMem y (hg.injective_right e ▸ hx)

/-- A seam cuts the gluing. -/
theorem isCut_seam (S : BordismB M N) (T : BordismB N P) :
    IsCut (glue S T) (range fun y => glueR S T (T.inCollar (halfLineMk 0, y)))
      (range (glueR S T)) (range (glueL S T)) := by
  have hg := isGluing_glueL_glueR S T
  refine ⟨(isCompact_range hg.continuous_right).isClosed,
    (isCompact_range hg.continuous_left).isClosed, ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    rcases glue_cases S T w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [.inr ⟨x, rfl⟩, .inl ⟨x, rfl⟩]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, u, e⟩
      obtain ⟨z, -, hz⟩ := (hg.eq_iff _ _).1 e
      exact ⟨z, congrArg (glueR S T) hz.symm⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨⟨_, rfl⟩, _, (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩
  · rw [← glueL_inCollar] at hy
    obtain ⟨x, e⟩ := hy
    obtain ⟨z, hz, -⟩ := (hg.eq_iff _ _).1 e.symm
    exact Set.disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, hz.symm⟩
  · rw [← glueR_outCollar] at hy
    obtain ⟨x, e⟩ := hy
    obtain ⟨z, -, hz⟩ := (hg.eq_iff _ _).1 e
    exact Set.disjoint_left.1 T.disjoint_range ⟨_, hz.symm⟩ ⟨_, rfl⟩

section Handle

variable (W : BordismB (circle.sum circle) circle) {t : ℝ}

/-- The legs up to a positive level and the rest cut the reversed pants. -/
theorem isCut_reverse (ht : 0 < t) :
    IsCut W.reverse (range fun y => W.inCollar (halfLineMk t, y))
      ((fun q : ℝ × (circle.sum circle).carrier => W.inCollar (halfLineMk q.1, q.2)) ''
        Icc 0 t ×ˢ univ)
      (W.inCollar '' {q | halfLineCoord q.1 < t})ᶜ := by
  refine ⟨((isCompact_Icc.prod isCompact_univ).image (W.isOpenEmbedding_inCollar.continuous.comp
      ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))).isClosed,
    (W.isOpenEmbedding_inCollar.isOpenMap _ (isOpen_lt
      (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)).isClosed_compl,
    ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ W.inCollar '' {q | halfLineCoord q.1 < t}
    · obtain ⟨⟨s, y⟩, hs, rfl⟩ := hw
      rw [← Manifold.halfLineMk_coord s]
      exact .inl ⟨(halfLineCoord s, y), ⟨⟨s.2, le_of_lt hs⟩, trivial⟩, rfl⟩
    · exact .inr hw
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩, hw⟩
      refine ⟨y, congrArg (fun s => W.inCollar (halfLineMk s, y)) (hs.2.eq_or_lt.elim Eq.symm
        fun hlt => absurd ⟨_, ?_, rfl⟩ hw)⟩
      show halfLineCoord (halfLineMk s) < t
      rwa [Manifold.halfLineCoord_mk_of_nonneg hs.1]
    · rintro _ ⟨y, rfl⟩
      refine ⟨⟨(t, y), ⟨⟨ht.le, le_rfl⟩, trivial⟩, rfl⟩, ?_⟩
      rintro ⟨q, hq, e⟩
      rw [W.injective_inCollar e] at hq
      exact lt_irrefl t ((Manifold.halfLineCoord_mk_of_nonneg ht.le).symm.trans_lt hq)
  · obtain ⟨q, -, e⟩ := hy
    exact Set.disjoint_left.1 W.disjoint_range ⟨_, e⟩ ⟨_, rfl⟩
  · exact hy ⟨(halfLineMk 0, y), show halfLineCoord (halfLineMk 0) < t from
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt ht, rfl⟩

/-- The upper part at the two tubes of a handle. -/
def tubesUpper (t : ℝ) : Set (glue W.reverse W).carrier :=
  glueL W.reverse W '' ((fun q : ℝ × (circle.sum circle).carrier =>
    W.inCollar (halfLineMk q.1, q.2)) '' Icc 0 t ×ˢ univ) ∪ range (glueR W.reverse W)

/-- The lower part at the two tubes of a handle. -/
def tubesLower (t : ℝ) : Set (glue W.reverse W).carrier :=
  glueL W.reverse W '' (W.inCollar '' {q | halfLineCoord q.1 < t})ᶜ

/-- **The two tubes cut their handle.** -/
theorem isCut_tubes (ht : 0 < t) :
    IsCut (glue W.reverse W) (handleMeridian W t ∪ rightLevel W t) (tubesUpper W t)
      (tubesLower W t) := by
  refine (congrArg (fun L => IsCut (glue W.reverse W) L _ _) ?_).mpr
    ((isCut_reverse W ht).image_glueL W)
  refine subset_antisymm ?_ ?_
  · rintro _ (⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨z, rfl⟩)
    exacts [⟨_, ⟨.inl z, rfl⟩, rfl⟩, ⟨_, ⟨.inr z, rfl⟩, rfl⟩]
  · rintro _ ⟨_, ⟨z | z, rfl⟩, rfl⟩
    exacts [.inl ⟨_, ⟨z, rfl⟩, rfl⟩, .inr ⟨z, rfl⟩]

end Handle

variable {J : BuildInput}

/-- A later handle of a row is a handle of the rest of it. -/
theorem image_handlesPiece_succ (g : ℕ) (i : Fin g) (s : Set (handleBordism J).carrier) :
    handlesPiece J (g + 1) i.succ '' s =
      glueR (handleBordism J) (handlesValue J g) '' (handlesPiece J g i '' s) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The range of a later handle of a row. -/
theorem range_handlesPiece_succ (g : ℕ) (i : Fin g) :
    range (handlesPiece J (g + 1) i.succ) =
      glueR (handleBordism J) (handlesValue J g) '' range (handlesPiece J g i) := by
  rw [← image_univ, ← image_univ, image_handlesPiece_succ]

/-- A handle of the component is a handle of the row. -/
theorem image_componentHandle (g : ℕ) (i : Fin g) (s : Set (handleBordism J).carrier) :
    componentHandle J g i '' s = glueR J.unit _ ''
      (glueL (handlesValue J g) (BordismB.reverse J.unit) '' (handlesPiece J g i '' s)) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- **A cut of one handle cuts the value of the row.** -/
theorem exists_isCut_handlesValue {L F G : Set (handleBordism J).carrier}
    (h : IsCut (handleBordism J) L F G) : ∀ (g : ℕ) (i : Fin g),
    ∃ F' G', IsCut (handlesValue J g) (handlesPiece J g i '' L) F' G' ∧
      handlesPiece J g i '' F ⊆ F' ∧ handlesPiece J g i '' G ⊆ G' ∧
      (∀ j, i < j → range (handlesPiece J g j) ⊆ F') ∧
      ∀ j, j < i → range (handlesPiece J g j) ⊆ G'
  | g + 1, i => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨_, _, h.image_glueL (handlesValue J g), subset_union_left, subset_rfl, fun j hj => ?_,
        fun j hj => absurd hj (by simp)⟩
      induction j using Fin.cases with
      | zero => exact absurd hj (lt_irrefl _)
      | succ k =>
        rw [range_handlesPiece_succ]
        exact (image_subset_range _ _).trans subset_union_right
    | succ i =>
      obtain ⟨F', G', hc, hF, hG, hup, hdown⟩ := exists_isCut_handlesValue h g i
      refine ⟨glueR (handleBordism J) (handlesValue J g) '' F',
        range (glueL (handleBordism J) (handlesValue J g)) ∪
          glueR (handleBordism J) (handlesValue J g) '' G', ?_, ?_, ?_, fun j hj => ?_,
        fun j hj => ?_⟩
      · rw [image_handlesPiece_succ]
        exact hc.image_glueR (handleBordism J)
      · rw [image_handlesPiece_succ]
        exact image_mono hF
      · rw [image_handlesPiece_succ]
        exact (image_mono hG).trans subset_union_right
      · induction j using Fin.cases with
        | zero => exact absurd hj (by simp)
        | succ k =>
          rw [range_handlesPiece_succ]
          exact image_mono (hup k (by simpa using hj))
      · induction j using Fin.cases with
        | zero => exact subset_union_left
        | succ k =>
          rw [range_handlesPiece_succ]
          exact (image_mono (hdown k (by simpa using hj))).trans subset_union_right

/-- **The seams cut the value of the row.** -/
theorem exists_isCut_seamValue : ∀ (g i : ℕ) (hi : i + 1 < g),
    ∃ F G, IsCut (handlesValue J g) (handlesPiece J g ⟨i + 1, hi⟩ ''
        range fun w => (handleBordism J).inCollar (halfLineMk 0, w)) F G ∧
      (∀ j : Fin g, i < j → range (handlesPiece J g j) ⊆ F) ∧
      ∀ j : Fin g, (j : ℕ) ≤ i → range (handlesPiece J g j) ⊆ G
  | g + 2, 0, hi => by
    refine ⟨range (glueR (handleBordism J) (handlesValue J (g + 1))),
      range (glueL (handleBordism J) (handlesValue J (g + 1))), ?_, fun j hj => ?_, fun j hj => ?_⟩
    · refine (congrArg (fun L => IsCut (glue (handleBordism J) (handlesValue J (g + 1))) L _ _)
        ?_).mpr (isCut_seam (handleBordism J) (handlesValue J (g + 1)))
      refine ((range_comp _ _).symm.trans (congrArg range (funext fun w => ?_)))
      exact congrArg (glueR (handleBordism J) (handlesValue J (g + 1)))
        (glueL_inCollar (handleBordism J) (handlesValue J g) w)
    · induction j using Fin.cases with
      | zero => exact absurd hj (lt_irrefl _)
      | succ k =>
        rw [range_handlesPiece_succ]
        exact image_subset_range _ _
    · induction j using Fin.cases with
      | zero => exact subset_rfl
      | succ k => exact absurd hj (by simp)
  | g + 1, i + 1, hi => by
    obtain ⟨F, G, hc, hup, hdown⟩ := exists_isCut_seamValue g i (by omega)
    refine ⟨glueR (handleBordism J) (handlesValue J g) '' F,
      range (glueL (handleBordism J) (handlesValue J g)) ∪
        glueR (handleBordism J) (handlesValue J g) '' G, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [show (⟨i + 1 + 1, hi⟩ : Fin (g + 1)) = Fin.succ ⟨i + 1, by omega⟩ from rfl,
        image_handlesPiece_succ]
      exact hc.image_glueR (handleBordism J)
    · induction j using Fin.cases with
      | zero => exact absurd hj (by simp)
      | succ k =>
        rw [range_handlesPiece_succ]
        exact image_mono (hup k (by simpa using hj))
    · induction j using Fin.cases with
      | zero => exact subset_union_left
      | succ k =>
        rw [range_handlesPiece_succ]
        exact (image_mono (hdown k (by simpa using hj))).trans subset_union_right

/-- The two parts of a cut of a row in the closed component. -/
theorem IsCut.component {g : ℕ} {L F G : Set (handlesValue J g).carrier}
    (h : IsCut (handlesValue J g) L F G) :
    ∃ F' G', IsCut (valueBordism (fun _ => J.data.obj) (dataHom J.data)
        (closedComponentSentence.{0} g))
      (glueR J.unit _ '' (glueL (handlesValue J g) (BordismB.reverse J.unit) '' L)) F' G' ∧
      glueR J.unit _ '' (glueL (handlesValue J g) (BordismB.reverse J.unit) '' F) ⊆ F' ∧
      glueR J.unit _ '' (glueL (handlesValue J g) (BordismB.reverse J.unit) '' G) ⊆ G' :=
  ⟨_, _, (h.image_glueL _).image_glueR J.unit, image_mono subset_union_left, subset_union_right⟩

/-- **A cut of one handle cuts the component.** -/
theorem exists_isCut_component {L F G : Set (handleBordism J).carrier}
    (h : IsCut (handleBordism J) L F G) (g : ℕ) (i : Fin g) :
    ∃ F' G', IsCut (valueBordism (fun _ => J.data.obj) (dataHom J.data)
        (closedComponentSentence.{0} g)) (componentHandle J g i '' L) F' G' ∧
      componentHandle J g i '' F ⊆ F' ∧ componentHandle J g i '' G ⊆ G' ∧
      (∀ j, i < j → range (componentHandle J g j) ⊆ F') ∧
      ∀ j, j < i → range (componentHandle J g j) ⊆ G' := by
  obtain ⟨F₁, G₁, h₁, hF, hG, hup, hdown⟩ := exists_isCut_handlesValue h g i
  obtain ⟨F', G', h', hF', hG'⟩ := h₁.component
  refine ⟨F', G', (image_componentHandle g i L).symm ▸ h', ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact (image_componentHandle g i F).subset.trans ((image_mono (image_mono hF)).trans hF')
  · exact (image_componentHandle g i G).subset.trans ((image_mono (image_mono hG)).trans hG')
  · rw [← image_univ, image_componentHandle, image_univ]
    exact (image_mono (image_mono (hup j hj))).trans hF'
  · rw [← image_univ, image_componentHandle, image_univ]
    exact (image_mono (image_mono (hdown j hj))).trans hG'

/-- **The neck cuts the component** into the handles before and after it. -/
theorem exists_isCut_componentNeck (J : BuildInput) (a b : ℕ) :
    ∃ F G, IsCut (valueBordism (fun _ => J.data.obj) (dataHom J.data)
        (closedComponentSentence.{0} (b + 1 + (a + 1)))) (componentNeck J (a + 1) (b + 1)) F G ∧
      (∀ j : Fin (b + 1 + (a + 1)), a < j → range (componentHandle J _ j) ⊆ F) ∧
      ∀ j : Fin (b + 1 + (a + 1)), (j : ℕ) ≤ a → range (componentHandle J _ j) ⊆ G := by
  obtain ⟨F₁, G₁, h₁, hup, hdown⟩ :=
    exists_isCut_seamValue (J := J) (b + 1 + (a + 1)) a (by omega)
  obtain ⟨F', G', h', hF', hG'⟩ := h₁.component
  refine ⟨F', G', ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [componentNeck_eq, image_componentHandle]
    exact h'
  · rw [← image_univ, image_componentHandle, image_univ]
    exact (image_mono (image_mono (hup j hj))).trans hF'
  · rw [← image_univ, image_componentHandle, image_univ]
    exact (image_mono (image_mono (hdown j hj))).trans hG'

end BordismPresentation.Separating
