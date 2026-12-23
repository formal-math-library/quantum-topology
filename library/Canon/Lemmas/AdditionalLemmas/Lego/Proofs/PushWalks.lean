/-
Walks of moves of a model of a piece carried to the surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.FlagWalks
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Push

/-!
# Walks of moves inside a piece

A model of a piece carries standard markings to standard markings and moves to moves, hence walks in
the graph of moves to walks.  Squares and relators go to squares and relators, so homotopic walks go
to homotopic walks.

## Main definitions

* `AdditionalLemmas.Lego.pushStd`, `AdditionalLemmas.Lego.pushWalk`: standard markings and walks of a model,
  carried to the surface.

## Main results

* `AdditionalLemmas.Lego.pushWalk_homotopic`: homotopic walks go to homotopic walks.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation.Markings BordismPresentation.FlagWalks

noncomputable section

namespace AdditionalLemmas.Lego

section Graph

variable {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W} {F : ∀ x, Set (G.Walk x x)}

/-- A short walk. -/
theorem length_stepWalk_le {a b : V} (h : Near G a b) : (stepWalk h).length ≤ 1 := by
  by_cases e : a = b
  · subst e
    simp
  · rw [stepWalk_of_adj (h.resolve_left e)]
    simp

/-- A step and the step back give a null walk. -/
theorem stepWalk_append_homotopic {a b : V} (h : Near G a b) (h' : Near G b a) :
    WalkHomotopic F ((stepWalk h).append (stepWalk h')) .nil := by
  by_cases e : a = b
  · subst e
    rw [stepWalk_self]
    exact .refl _
  · have hab := h.resolve_left e
    rw [stepWalk_of_adj hab, stepWalk_of_adj hab.symm]
    exact .step_back hab

/-- A map which sends edges to short walks keeps the vertices through which a walk runs. -/
theorem RunsThrough.mapWalk {f : W → V} {e : ∀ a b, K.Adj a b → G.Walk (f a) (f b)}
    (he : ∀ a b h, (e a b h).length ≤ 1) {a b : W} {L : List W} {p : K.Walk a b}
    (h : RunsThrough L p) : RunsThrough (L.map f) (SimpleGraph.mapWalk f e p) := by
  induction h with
  | nil a => exact .nil _
  | @cons a b c L p q hp _ ih =>
    rw [mapWalk_append]
    refine .cons ?_ ih
    cases p with
    | nil => simp [SimpleGraph.mapWalk]
    | cons h p =>
      cases p with
      | nil => simpa [SimpleGraph.mapWalk] using he _ _ h
      | cons _ _ => simp at hp

/-- The list of vertices of a walk is not empty. -/
theorem RunsThrough.ne_nil {a b : V} {L : List V} {p : G.Walk a b} (h : RunsThrough L p) :
    L ≠ [] := by
  cases h <;> simp

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y} {M : Marking X} {U : Set S} {π : Y → S}
  (hπ : IsInnerModel Z M U π) (hM : M.IsStandard)

/-- The standard marking of the surface which is the given one outside the piece and a standard
marking of the model inside. -/
def pushStd (R : StandardMarking Z) : StandardMarking X :=
  ⟨hπ.push R.1, hπ.isStandard_push hM R.2⟩

/-- The class of the marking carried to the surface. -/
def pushClass (a : StandardMarkingClass Z) : StandardMarkingClass X :=
  ⟨Quotient.lift (fun R : Marking Z => (hπ.push R).toClass)
    (fun _ _ h => hπ.toClass_push (Quotient.sound h)) a.1, by
    obtain ⟨_, R, rfl, hR⟩ := a
    exact ⟨hπ.push R, rfl, hπ.isStandard_push hM hR⟩⟩

variable [T2Space S] [T2Space Y]

/-- Moves of the model lead between the carried classes. -/
theorem leads_push {l : Letter} {a b : StandardMarkingClass Z} (h : l.Leads a b) :
    l.Leads (pushClass hπ hM a) (pushClass hπ hM b) := by
  obtain ⟨_, A, rfl, hA⟩ := a
  obtain ⟨_, B, rfl, hB⟩ := b
  obtain ⟨R, R', hR, hR', h⟩ := h
  have e₁ := hπ.toClass_push hR
  have e₂ := hπ.toClass_push hR'
  cases l with
  | fwd k =>
    obtain ⟨N, N', hN, hN', hk⟩ := exists_rel_push hπ h
    exact ⟨N, N', hN.trans e₁, hN'.trans e₂, hk⟩
  | bwd k =>
    obtain ⟨N, N', hN, hN', hk⟩ := exists_rel_push hπ h
    exact ⟨N', N, hN'.trans e₁, hN.trans e₂, hk⟩

/-- Neighbours are joined by a move in one of the directions. -/
theorem exists_leads_of_adj {a b : StandardMarkingClass X} (h : (Surface.legoGraph X).Adj a b) :
    ∃ l : Letter, l.Leads a b := by
  rcases h.2 with ⟨N, N', hN, hN', h⟩ | ⟨N, N', hN, hN', h⟩
  · rcases h with h | h | h | h
    exacts [⟨.fwd .twist, N, N', hN, hN', h⟩, ⟨.fwd .braiding, N, N', hN, hN', h⟩,
      ⟨.fwd .fusion, N, N', hN, hN', h⟩, ⟨.fwd .sMove, N, N', hN, hN', h⟩]
  · rcases h with h | h | h | h
    exacts [⟨.bwd .twist, N', N, hN', hN, h⟩, ⟨.bwd .braiding, N', N, hN', hN, h⟩,
      ⟨.bwd .fusion, N', N, hN', hN, h⟩, ⟨.bwd .sMove, N', N, hN', hN, h⟩]

/-- A move joins equal or neighbouring classes. -/
theorem near_of_leads {l : Letter} {a b : StandardMarkingClass X} (h : l.Leads a b) :
    Near (Surface.legoGraph X) a b := by
  rcases eq_or_ne a b with e | e
  · exact .inl e
  refine .inr ⟨e, ?_⟩
  obtain ⟨N, N', hN, hN', h⟩ := h
  cases l with
  | fwd k => exact .inl ⟨N, N', hN, hN', by cases k <;> simp_all [Letter.Rel, MoveKind.Rel]⟩
  | bwd k => exact .inr ⟨N', N, hN', hN, by cases k <;> simp_all [Letter.Rel, MoveKind.Rel]⟩

/-- Neighbours go to equal or neighbouring classes. -/
theorem near_push {a b : StandardMarkingClass Z} (h : (Surface.legoGraph Z).Adj a b) :
    Near (Surface.legoGraph X) (pushClass hπ hM a) (pushClass hπ hM b) := by
  obtain ⟨l, hl⟩ := exists_leads_of_adj h
  exact near_of_leads (leads_push hπ hM hl)

/-- The walk of the surface of a walk of the model. -/
def pushWalk {a b : StandardMarkingClass Z} (p : (Surface.legoGraph Z).Walk a b) :
    (Surface.legoGraph X).Walk (pushClass hπ hM a) (pushClass hπ hM b) :=
  mapWalk (pushClass hπ hM) (fun _ _ h => stepWalk (near_push hπ hM h)) p

/-- Words spelt in the model are spelt in the surface. -/
theorem spells_push {w : List Letter} {L : List (StandardMarking Z)} (h : Spells w (L.map cls)) :
    Spells w ((L.map (pushStd hπ hM)).map cls) := by
  induction w generalizing L with
  | nil =>
    match L, h with
    | [_], _ => trivial
  | cons l w ih =>
    match L, h with
    | _ :: b :: L, ⟨h₁, h₂⟩ => exact ⟨leads_push hπ hM h₁, ih (L := b :: L) h₂⟩

/-- Cells of the model go to cells. -/
theorem pushWalk_mem {a : StandardMarkingClass Z} {p : (Surface.legoGraph Z).Walk a a}
    (hp : p ∈ relatorCells Z a) : pushWalk hπ hM p ∈ relatorCells X (pushClass hπ hM a) := by
  have hrun : ∀ {L : List (StandardMarking Z)}, RunsThrough (L.map cls) p →
      RunsThrough ((L.map (pushStd hπ hM)).map cls) (pushWalk hπ hM p) := fun {L} h => by
    have := h.mapWalk (e := fun _ _ h => stepWalk (near_push hπ hM h))
      (fun _ _ _ => length_stepWalk_le _)
    rw [List.map_map] at this ⊢
    exact this
  rcases hp with ⟨N, N₁, N₁₂, N₂, U₁, U₂, hd, h₁, h₁', h₂, h₂', hp⟩ | ⟨V, g, b, w, L, hV, hw, hL, hs, hp⟩
  · refine .inl ⟨pushStd hπ hM N, pushStd hπ hM N₁, pushStd hπ hM N₁₂, pushStd hπ hM N₂,
      π '' U₁, π '' U₂, disjoint_left.2 ?_, agreeOutside_push hπ h₁, agreeOutside_push hπ h₁',
      agreeOutside_push hπ h₂, agreeOutside_push hπ h₂', hrun (L := [N, N₁, N₁₂, N₂, N]) hp⟩
    rintro _ ⟨y, hy, rfl⟩ h
    exact disjoint_left.1 hd hy ((hπ.apply_mem_image_iff
      fun y hy => notMem_boundary_of_isAdapted h₂.1 hy).1 h)
  · obtain ⟨N, hN⟩ := List.exists_mem_of_ne_nil L (by simpa using hp.ne_nil)
    refine .inr ⟨π '' V, g, b, w, L.map (pushStd hπ hM), isOfType_push hπ (hL N hN N hN).1 hV, hw,
      ?_, spells_push hπ hM hs, hrun hp⟩
    simp only [List.mem_map]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact agreeOutside_push hπ (hL A hA B hB)

/-- **Homotopic walks of the model go to homotopic walks.** -/
theorem pushWalk_homotopic {a b : StandardMarkingClass Z} {p q : (Surface.legoGraph Z).Walk a b}
    (h : WalkHomotopic (relatorCells Z) p q) :
    WalkHomotopic (relatorCells X) (pushWalk hπ hM p) (pushWalk hπ hM q) :=
  h.mapWalk _ _ (fun _ _ _ => stepWalk_append_homotopic _ _)
    fun _ _ hc => .of_mem (pushWalk_mem hπ hM hc)

end AdditionalLemmas.Lego
