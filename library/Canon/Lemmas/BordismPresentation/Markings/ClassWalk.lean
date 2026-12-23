/-
The map from the literal complex of a piece to the complex of markings up to isotopy.
-/
import Canon.Lemmas.BordismPresentation.Markings.RelComplex
import Canon.Lemmas.BordismPresentation.Markings.StandardCount
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces

/-!
# Classes of walks of markings

Taking classes sends a step of markings to an edge of the complex of markings up to isotopy, or
to nothing, and the cells of the literal complex of a piece to null-homotopic paths: a square
some of whose sides become trivial is cut into squares whose sides change the number of standard
pairs of pants and triangles in one piece.  Every path of classes is the image of a literal one,
so the complex of classes has no more relations than the literal one.

## Main results

* `BordismPresentation.Markings.classWalk`: the map on walks.
* `BordismPresentation.Markings.square_homotopic`
* `BordismPresentation.Markings.classWalk_homotopic`: it respects homotopy.
* `BordismPresentation.Markings.exists_lift`: walks of classes lift.
* `BordismPresentation.Markings.walkHomotopic_nil_of_relGraph`: reduction to literal markings.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X}

/-- A step inside a piece is a step. -/
theorem IsStepIn.isStep {U : Set S} (h : IsStepIn U M N) : IsStep M N :=
  h.imp fun _ hV => ⟨hV.2.1, hV.2.2⟩

/-- A step gives different classes an edge. -/
theorem adj_toClass (h : IsStep M N) (hne : M.toClass ≠ N.toClass) :
    (moveGraph X).Adj M.toClass N.toClass := by
  obtain ⟨U, hU, hag⟩ := h
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨M, N, U, rfl, rfl, hU, hag⟩⟩

/-- The image of a step: an edge, or nothing. -/
def link (h : IsStep M N) : (moveGraph X).Walk M.toClass N.toClass :=
  open Classical in
  if e : M.toClass = N.toClass then Walk.nil.copy rfl e else Walk.cons (adj_toClass h e) .nil

/-- The image of a step has the two classes only. -/
theorem mem_support_link {h : IsStep M N} {a : MarkingClass X} (ha : a ∈ (link h).support) :
    a = M.toClass ∨ a = N.toClass := by
  unfold link at ha
  split at ha
  · simp at ha
    exact Or.inl ha
  · simp at ha
    exact ha

/-- The image of a step between different classes is an edge. -/
theorem link_eq_cons (h : IsStep M N) (e : M.toClass ≠ N.toClass) :
    link h = Walk.cons (adj_toClass h e) .nil := by
  unfold link
  rw [dif_neg e]

/-- The image of a walk of literal steps. -/
def classWalk {U : Set S} {M₀ : Marking X} {P Q : Rel U M₀} (p : (relGraph U M₀).Walk P Q) :
    (moveGraph X).Walk P.1.toClass Q.1.toClass :=
  mapWalk (fun A : Rel U M₀ => A.1.toClass)
    (fun A B (h : (relGraph U M₀).Adj A B) => link h.2.isStep) p

/-- The image of a walk passes through classes of its markings. -/
theorem mem_support_classWalk {U : Set S} {M₀ : Marking X} {P Q : Rel U M₀}
    {p : (relGraph U M₀).Walk P Q} {a : MarkingClass X} (ha : a ∈ (classWalk p).support) :
    ∃ A ∈ p.support, A.1.toClass = a := by
  induction p with
  | nil =>
    simp only [classWalk, mapWalk, Walk.support_nil, List.mem_singleton] at ha
    exact ⟨_, List.mem_singleton_self _, ha.symm⟩
  | cons h q ih =>
    rw [classWalk, mapWalk, Walk.mem_support_append_iff] at ha
    rcases ha with ha | ha
    · rcases mem_support_link ha with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ q.start_mem_support, rfl⟩
    · obtain ⟨A, hA, e⟩ := ih ha
      exact ⟨A, List.mem_cons_of_mem _ hA, e⟩

/-- Walks through classes of markings which pairwise agree outside one place of relations are
homotopic. -/
theorem homotopic_of_agreeOutside {U : Set S} (hU : Marking.IsRelationPiece U)
    {L : Set (Marking X)} (hL : ∀ A ∈ L, ∀ B ∈ L, Marking.AgreeOutside U A B)
    {a b : MarkingClass X} {p q : (moveGraph X).Walk a b}
    (hp : ∀ x ∈ p.support, x ∈ Marking.toClass '' L)
    (hq : ∀ x ∈ q.support, x ∈ Marking.toClass '' L) :
    WalkHomotopic (moveCells X) p q := by
  classical
  refine .of_append_reverse_nil (.of_mem ?_)
  let R : MarkingClass X → Marking X := fun x =>
    if h : x ∈ Marking.toClass '' L then h.choose else x.out
  have hmem : ∀ x ∈ (p.append q.reverse).support, x ∈ Marking.toClass '' L := by
    intro x hx
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    exact hx.elim (hp x) (hq x)
  have hR : ∀ x ∈ (p.append q.reverse).support, R x ∈ L ∧ (R x).toClass = x := fun x hx => by
    simp only [R, dif_pos (hmem x hx)]
    exact (hmem x hx).choose_spec
  exact mem_moveCells_of_agreeOutside hU R (fun x hx => (hR x hx).2)
    fun x hx y hy => hL _ (hR x hx).1 _ (hR y hy).1

/-- The three images of steps in one piece close up. -/
theorem link_append_link {A B C : Marking X} {U : Set S} (hU : Marking.IsMovePiece U)
    (hAB : Marking.AgreeOutside U A B) (hBC : Marking.AgreeOutside U B C) (h₁ : IsStep A B)
    (h₂ : IsStep B C) (h₃ : IsStep A C) :
    WalkHomotopic (moveCells X) ((link h₁).append (link h₂)) (link h₃) := by
  have hAC := agreeOutside_trans hAB hBC
  refine homotopic_of_agreeOutside (isRelationPiece_of_isMovePiece hU) (L := {A, B, C}) ?_ ?_ ?_
  · rintro P (rfl | rfl | rfl) Q (rfl | rfl | rfl) <;>
      first
        | assumption
        | exact agreeOutside_symm ‹_›
        | exact agreeOutside_refl hAB.1
        | exact agreeOutside_refl hBC.1
        | exact agreeOutside_refl hBC.2.1
  · intro x hx
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx <;> rcases mem_support_link hx with rfl | rfl <;>
      exact mem_image_of_mem _ (by simp)
  · intro x hx
    rcases mem_support_link hx with rfl | rfl <;> exact mem_image_of_mem _ (by simp)

/-- A change of seams in one piece spreads to a marking which differs in a disjoint piece. -/
theorem compatible_of_disjoint {U U' : Set S} {M' : Marking X} (hd : Disjoint U U')
    (hU : M.IsAdapted U) (hM : Marking.AgreeOutside U' M M') (hc : N.curves = M.curves)
    (hp : N.points = M.points) : Compatible {c ∈ outer M U | ¬ c ⊆ U'} U M' N := by
  have hfar : ∀ x ∈ closure U, x ∉ U' := fun x hx hxU => by
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hx U'
      ((isOpen_of_isAdapted hM.1).mem_nhds hxU)
    exact disjoint_left.1 hd hz' hz
  refine ⟨isCutComponent_of_subset (M := M) (fun c hc => hc.1) (fun c hc => hc.1)
    (isCutComponent_outer hU) fun c hc hc' => disjoint_left.2 fun x hxc hx =>
      hfar x hx (not_not.1 (fun h => hc' ⟨hc, h⟩) hxc),
    fun c hc' => ((Set.ext_iff.1 hM.2.2.1 c).1 ⟨hc'.1.1, hc'.2⟩).1,
    fun c hc' => hc ▸ hc'.1.1, fun c hc' => ?_⟩
  have hdis : Disjoint c U' := (curve_subset_or_disjoint hM.1 hc'.1.1).resolve_left hc'.2
  have key : ∀ T : Set S, c ∩ T = c ∩ (T \ U') := fun T => by
    rw [← inter_sdiff_assoc]
    exact (hdis.mono_left inter_subset_left).sdiff_eq_left.symm
  rw [hp, key M'.points, key M.points, hM.2.2.2.1]

variable {g n : ℕ} (hS : IsOfType S g n 0) [FiniteDimensional ℝ E]
include hS

/-- A square of steps in disjoint pieces which changes both counts is the boundary of a cell. -/
theorem square_homotopic_of_ne {M₁ M₁₂ M₂ : Marking X} {U₁ U₂ : Set S}
    (hU₁ : Marking.IsMovePiece U₁) (hU₂ : Marking.IsMovePiece U₂) (hd : Disjoint U₁ U₂)
    (h₁ : Marking.AgreeOutside U₁ M M₁) (h₁' : Marking.AgreeOutside U₁ M₂ M₁₂)
    (h₂ : Marking.AgreeOutside U₂ M M₂) (h₂' : Marking.AgreeOutside U₂ M₁ M₁₂)
    (ne₁ : standardIn U₁ M ≠ standardIn U₁ M₁) (ne₂ : standardIn U₂ M ≠ standardIn U₂ M₂)
    (s₁ : IsStep M M₁) (s₁' : IsStep M₂ M₁₂) (s₂ : IsStep M M₂) (s₂' : IsStep M₁ M₁₂) :
    WalkHomotopic (moveCells X) ((link s₁).append (link s₂')) ((link s₂).append (link s₁')) := by
  have e₁ := toClass_ne_of_standardIn_ne hS h₁ ne₁
  have e₂ := toClass_ne_of_standardIn_ne hS h₂ ne₂
  have e₁' : M₂.toClass ≠ M₁₂.toClass := toClass_ne_of_standardIn_ne hS h₁' <| by
    rwa [← standardIn_eq_of_agreeOutside hd h₂, ← standardIn_eq_of_agreeOutside hd h₂']
  have e₂' : M₁.toClass ≠ M₁₂.toClass := toClass_ne_of_standardIn_ne hS h₂' <| by
    rwa [← standardIn_eq_of_agreeOutside hd.symm h₁, ← standardIn_eq_of_agreeOutside hd.symm h₁']
  rw [link_eq_cons s₁ e₁, link_eq_cons s₂ e₂, link_eq_cons s₁' e₁', link_eq_cons s₂' e₂']
  refine .of_append_reverse_nil (.of_mem (Or.inl ⟨M, M₁, M₁₂, M₂, U₁, U₂, hU₁, hU₂, hd, h₁, h₁',
    h₂, h₂', ?_⟩))
  simp

/-- A square of steps in disjoint pieces which changes the count in the first is null. -/
theorem square_homotopic_of_ne_left {M₁ M₁₂ M₂ : Marking X} {U₁ U₂ : Set S}
    (hU₁ : Marking.IsMovePiece U₁) (hU₂ : Marking.IsMovePiece U₂) (hd : Disjoint U₁ U₂)
    (h₁ : Marking.AgreeOutside U₁ M M₁) (h₁' : Marking.AgreeOutside U₁ M₂ M₁₂)
    (h₂ : Marking.AgreeOutside U₂ M M₂) (h₂' : Marking.AgreeOutside U₂ M₁ M₁₂)
    (ne₁ : standardIn U₁ M ≠ standardIn U₁ M₁)
    (s₁ : IsStep M M₁) (s₁' : IsStep M₂ M₁₂) (s₂ : IsStep M M₂) (s₂' : IsStep M₁ M₁₂) :
    WalkHomotopic (moveCells X) ((link s₁).append (link s₂')) ((link s₂).append (link s₁')) := by
  by_cases ne₂ : standardIn U₂ M = standardIn U₂ M₂
  swap
  · exact square_homotopic_of_ne hS hU₁ hU₂ hd h₁ h₁' h₂ h₂' ne₁ ne₂ s₁ s₁' s₂ s₂'
  obtain ⟨N, hc, hp, hN⟩ := exists_standardIn_ne hS h₂.1 (standardIn U₂ M)
  -- the middle row
  have hcm : Compatible (outer M U₂) U₂ M N := compatible_of_eq h₂.1 hc hp
  have hcn : Compatible {c ∈ outer M U₂ | ¬ c ⊆ U₁} U₂ M₁ N :=
    compatible_of_disjoint hd.symm h₂.1 h₁ hc hp
  set A := splice hcm with hA
  set B := splice hcn with hB
  have hMA : Marking.AgreeOutside U₂ M A := agreeOutside_splice hcm
  have hM₁B : Marking.AgreeOutside U₂ M₁ B := agreeOutside_splice hcn
  have hAM₂ : Marking.AgreeOutside U₂ A M₂ := agreeOutside_trans (agreeOutside_symm hMA) h₂
  have hBM₁₂ : Marking.AgreeOutside U₂ B M₁₂ :=
    agreeOutside_trans (agreeOutside_symm hM₁B) h₂'
  have hAB : Marking.AgreeOutside U₁ A B :=
    agreeOutside_splice_splice hd.symm hcm hcn h₁
  have sA : IsStep M A := ⟨U₂, hU₂, hMA⟩
  have sB : IsStep M₁ B := ⟨U₂, hU₂, hM₁B⟩
  have sAB : IsStep A B := ⟨U₁, hU₁, hAB⟩
  have sA' : IsStep A M₂ := ⟨U₂, hU₂, hAM₂⟩
  have sB' : IsStep B M₁₂ := ⟨U₂, hU₂, hBM₁₂⟩
  have hA₂ : standardIn U₂ A = standardIn U₂ N := standardIn_splice hcm
  have first := square_homotopic_of_ne hS hU₁ hU₂ hd h₁ hAB hMA hM₁B ne₁
    (by rw [hA₂]; exact hN.symm) s₁ sAB sA sB
  have second := square_homotopic_of_ne hS hU₁ hU₂ hd hAB h₁' hAM₂ hBM₁₂
    (by
      rw [← standardIn_eq_of_agreeOutside hd hMA, ← standardIn_eq_of_agreeOutside hd hM₁B]
      exact ne₁)
    (by rw [hA₂, ← ne₂]; exact hN) sAB s₁' sA' sB'
  refine (WalkHomotopic.append_left _ (link_append_link hU₂ hM₁B hBM₁₂ sB sB' s₂').symm).trans ?_
  rw [Walk.append_assoc]
  refine (first.append_right _).trans ?_
  rw [← Walk.append_assoc]
  refine (WalkHomotopic.append_left _ second).trans ?_
  rw [Walk.append_assoc]
  exact (link_append_link hU₂ hMA hAM₂ sA sA' s₂).append_right _

/-- **Squares of steps in disjoint pieces are null**, also when sides degenerate. -/
theorem square_homotopic {M₁ M₁₂ M₂ : Marking X} {U₁ U₂ : Set S}
    (hU₁ : Marking.IsMovePiece U₁) (hU₂ : Marking.IsMovePiece U₂) (hd : Disjoint U₁ U₂)
    (h₁ : Marking.AgreeOutside U₁ M M₁) (h₁' : Marking.AgreeOutside U₁ M₂ M₁₂)
    (h₂ : Marking.AgreeOutside U₂ M M₂) (h₂' : Marking.AgreeOutside U₂ M₁ M₁₂)
    (s₁ : IsStep M M₁) (s₁' : IsStep M₂ M₁₂) (s₂ : IsStep M M₂) (s₂' : IsStep M₁ M₁₂) :
    WalkHomotopic (moveCells X) ((link s₁).append (link s₂')) ((link s₂).append (link s₁')) := by
  by_cases ne₁ : standardIn U₁ M = standardIn U₁ M₁
  swap
  · exact square_homotopic_of_ne_left hS hU₁ hU₂ hd h₁ h₁' h₂ h₂' ne₁ s₁ s₁' s₂ s₂'
  obtain ⟨N, hc, hp, hN⟩ := exists_standardIn_ne hS h₁.1 (standardIn U₁ M)
  -- the middle column
  have hcm : Compatible (outer M U₁) U₁ M N := compatible_of_eq h₁.1 hc hp
  have hcn : Compatible {c ∈ outer M U₁ | ¬ c ⊆ U₂} U₁ M₂ N :=
    compatible_of_disjoint hd h₁.1 h₂ hc hp
  set A := splice hcm with hA
  set B := splice hcn with hB
  have hMA : Marking.AgreeOutside U₁ M A := agreeOutside_splice hcm
  have hM₂B : Marking.AgreeOutside U₁ M₂ B := agreeOutside_splice hcn
  have hAM₁ : Marking.AgreeOutside U₁ A M₁ := agreeOutside_trans (agreeOutside_symm hMA) h₁
  have hBM₁₂ : Marking.AgreeOutside U₁ B M₁₂ :=
    agreeOutside_trans (agreeOutside_symm hM₂B) h₁'
  have hAB : Marking.AgreeOutside U₂ A B := agreeOutside_splice_splice hd hcm hcn h₂
  have sA : IsStep M A := ⟨U₁, hU₁, hMA⟩
  have sB : IsStep M₂ B := ⟨U₁, hU₁, hM₂B⟩
  have sAB : IsStep A B := ⟨U₂, hU₂, hAB⟩
  have sA' : IsStep A M₁ := ⟨U₁, hU₁, hAM₁⟩
  have sB' : IsStep B M₁₂ := ⟨U₁, hU₁, hBM₁₂⟩
  have hA₁ : standardIn U₁ A = standardIn U₁ N := standardIn_splice hcm
  have first := square_homotopic_of_ne_left hS hU₁ hU₂ hd hMA hM₂B h₂ hAB
    (by rw [hA₁]; exact hN.symm) sA sB s₂ sAB
  have second := square_homotopic_of_ne_left hS hU₁ hU₂ hd hAM₁ hBM₁₂ hAB h₂'
    (by rw [hA₁, ← ne₁]; exact hN) sA' sB' sAB s₂'
  refine ((link_append_link hU₁ hMA hAM₁ sA sA' s₁).symm.append_right _).trans ?_
  rw [← Walk.append_assoc]
  refine (WalkHomotopic.append_left _ second).trans ?_
  rw [Walk.append_assoc]
  refine (first.append_right _).trans ?_
  rw [← Walk.append_assoc]
  exact WalkHomotopic.append_left _ (link_append_link hU₁ hM₂B hBM₁₂ sB sB' s₁')

/-- Taking classes respects homotopy in the literal complex. -/
theorem classWalk_homotopic {U : Set S} {M₀ : Marking X} {P Q : Rel U M₀}
    {p q : (relGraph U M₀).Walk P Q} (h : WalkHomotopic (relCells U M₀) p q) :
    WalkHomotopic (moveCells X) (classWalk p) (classWalk q) := by
  refine WalkHomotopic.mapWalk (fun A : Rel U M₀ => A.1.toClass)
    (fun A B (h : (relGraph U M₀).Adj A B) => link h.2.isStep) (fun A B hAB => ?_)
    (fun A c hc => ?_) h
  · obtain ⟨V, hV, hag⟩ := hAB.2.isStep
    refine homotopic_of_agreeOutside (isRelationPiece_of_isMovePiece hV) (L := {A.1, B.1}) ?_ ?_ ?_
    · rintro M (rfl | rfl) N (rfl | rfl)
      exacts [agreeOutside_refl hag.1, hag, agreeOutside_symm hag, agreeOutside_refl hag.2.1]
    · intro x hx
      rw [Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx <;> rcases mem_support_link hx with rfl | rfl <;>
        exact mem_image_of_mem _ (by simp)
    · intro x hx
      rw [Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ mem_image_of_mem _ (by simp)
  · rcases hc with ⟨M, M₁, M₁₂, M₂, U₁, U₂, -, -, hU₁, hU₂, hd, h₁, h₁', h₂, h₂', hs⟩ |
      ⟨V, -, hV, hag⟩
    swap
    · refine homotopic_of_agreeOutside hV (L := {B | B ∈ c.support.map Subtype.val}) hag ?_ ?_
      · intro x hx
        obtain ⟨B, hB, e⟩ := mem_support_classWalk (p := c) hx
        exact ⟨B.1, List.mem_map_of_mem hB, e⟩
      · intro x hx
        rw [Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ mem_image_of_mem _ (List.mem_map_of_mem c.start_mem_support)
    · cases c with | nil => simp at hs | cons a₁ c => ?_
      cases c with | nil => simp at hs | cons a₂ c => ?_
      cases c with | nil => simp at hs | cons a₃ c => ?_
      cases c with | nil => simp at hs | cons a₄ c => ?_
      cases c with | nil => ?_ | cons a₅ c => cases c <;> simp at hs
      simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at hs
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hs
      simp only [mapWalk, Walk.append_nil]
      have t₁ : IsStep _ _ := ⟨U₁, hU₁, h₁'⟩
      have t₂ : IsStep _ _ := ⟨U₂, hU₂, h₂⟩
      have hsq := square_homotopic hS hU₁ hU₂ hd h₁ h₁' h₂ h₂' a₁.2.isStep t₁ t₂ a₂.2.isStep
      have key : ∀ {P Q : Marking X} {U : Set S}, Marking.IsMovePiece U →
          Marking.AgreeOutside U P Q → ∀ (s : IsStep P Q) (t : IsStep Q P),
          WalkHomotopic (moveCells X) ((link s).append (link t)) .nil := by
        intro P Q U hU hag s t
        have r : IsStep P P := ⟨U, hU, agreeOutside_refl hag.1⟩
        refine (link_append_link hU hag (agreeOutside_symm hag) s t r).trans ?_
        unfold link
        rw [dif_pos rfl]
        exact .refl _
      rw [Walk.append_assoc]
      refine (hsq.append_right _).trans ?_
      rw [← Walk.append_assoc, Walk.append_assoc (link t₁) (link a₃.2.isStep)]
      refine (WalkHomotopic.append_left _ ((key hU₁ h₁' _ _).append_right _)).trans ?_
      rw [Walk.nil_append]
      exact key hU₂ h₂ _ _

omit hS in
/-- A walk of classes lifts to a walk of literal steps. -/
theorem exists_lift {a b : MarkingClass X} (p : (moveGraph X).Walk a b) {U : Set S}
    {M₀ : Marking X} (hall : ∀ N : Marking X, Marking.AgreeOutside U M₀ N)
    (hsub : ∀ (N : Marking X) (V : Set S), N.IsAdapted V → V ⊆ U) {P : Rel U M₀}
    (hP : P.1.toClass = a) :
    ∃ (Q : Rel U M₀) (hQ : Q.1.toClass = b) (q : (relGraph U M₀).Walk P Q),
      (classWalk q).copy hP hQ = p := by
  induction p generalizing P with
  | nil => exact ⟨P, hP, .nil, by subst hP; rfl⟩
  | cons h p ih =>
    obtain ⟨N, V, hN, hV, hag⟩ := exists_agreeOutside_of_adj h hP
    obtain ⟨Q, hQ, q, hq⟩ := ih (P := ⟨N, hall N⟩) hN
    subst hP hN hQ
    have hne : P.1.toClass ≠ N.toClass := h.ne
    have hstep : (relGraph U M₀).Adj P ⟨N, hall N⟩ :=
      ⟨fun e => hne (by rw [e]), V, hsub _ _ hag.1, hV, hag⟩
    refine ⟨Q, rfl, .cons hstep q, ?_⟩
    have e : classWalk q = p := hq
    change (link _).append (classWalk q) = _
    rw [link_eq_cons _ hne, Walk.cons_append, Walk.nil_append, e]

omit hS [FiniteDimensional ℝ E] in
/-- A walk whose vertices are one is trivial. -/
theorem walk_eq_nil_of_forall {V : Type*} {G : SimpleGraph V} {a : V} (p : G.Walk a a)
    (h : ∀ x ∈ p.support, x = a) : p = .nil := by
  cases p with
  | nil => rfl
  | cons e q => exact absurd (h _ (List.mem_cons_of_mem _ q.start_mem_support)) e.ne.symm

/-- **The reduction to literal markings**: if the literal complexes of the whole interior have
null closed walks and isotopic markings are joined by steps in their class, every closed walk of
classes is null. -/
theorem walkHomotopic_nil_of_relGraph
    (hmain : ∀ (M₀ : Marking X) (P : Rel (I.interior S) M₀)
      (p : (relGraph (I.interior S) M₀).Walk P P),
      WalkHomotopic (relCells (I.interior S) M₀) p .nil)
    (hiso : ∀ M N : Marking X, M.toClass = N.toClass →
      Relation.ReflTransGen (fun A B => IsStep A B ∧ A.toClass = B.toClass) M N)
    (a : MarkingClass X) (p : (moveGraph X).Walk a a) : WalkHomotopic (moveCells X) p .nil := by
  obtain ⟨M, hM⟩ := exists_toClass_eq a
  have hall : ∀ N : Marking X, Marking.AgreeOutside (I.interior S) M N := fun N =>
    agreeOutside_interior (isConnected_interior X hS) M N
  have hsub : ∀ (N : Marking X) (V : Set S), N.IsAdapted V → V ⊆ I.interior S := by
    rintro N V hV x hx
    rw [← ModelWithCorners.compl_boundary]
    exact notMem_boundary_of_isAdapted hV hx
  have join : ∀ {A B : Marking X},
      Relation.ReflTransGen (fun C D => IsStep C D ∧ C.toClass = D.toClass) A B →
      ∃ r : (relGraph (I.interior S) M).Walk ⟨A, hall A⟩ ⟨B, hall B⟩,
        ∀ C ∈ r.support, C.1.toClass = A.toClass := by
    intro A B h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, by simp⟩
    | @head C D hCD _ ih =>
      obtain ⟨r, hr⟩ := ih
      rcases eq_or_ne C D with rfl | hne
      · exact ⟨r, hr⟩
      obtain ⟨⟨V, hV, hag⟩, e⟩ := hCD
      refine ⟨.cons ⟨fun h => hne (congrArg Subtype.val h), V, hsub _ _ hag.1, hV, hag⟩ r, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact (hr x hx).trans e.symm
  obtain ⟨Q, hQ, q, rfl⟩ := exists_lift p hall hsub (P := ⟨M, hall M⟩) hM
  obtain ⟨r, hr⟩ := join (hiso Q.1 M (hQ.trans hM.symm))
  have hr' : (classWalk r).copy hQ hM = .nil := walk_eq_nil_of_forall _ fun x hx => by
    rw [Walk.support_copy] at hx
    obtain ⟨A, hA, rfl⟩ := mem_support_classWalk hx
    exact (hr A hA).trans hQ
  have key := classWalk_homotopic hS (hmain _ _ (q.append r))
  rw [classWalk, mapWalk_append] at key
  have close : ∀ {b c : MarkingClass X} (hb : b = a) (hc : c = a) (u : (moveGraph X).Walk b c)
      (w : (moveGraph X).Walk c b), w.copy hc hb = .nil →
        WalkHomotopic (moveCells X) (u.append w) .nil →
          WalkHomotopic (moveCells X) (u.copy hb hc) .nil := by
    intro b c hb hc u w hw h
    subst hb hc
    rw [Walk.copy_rfl_rfl] at hw ⊢
    rwa [hw, Walk.append_nil] at h
  exact close hM hQ _ _ hr' key

end BordismPresentation.Markings
