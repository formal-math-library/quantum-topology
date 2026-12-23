/-
Cluster variables of tagged arcs on a Farey set.
-/
import Canon.Lemmas.Cluster.Farey.CuspModel
import Canon.Lemmas.FareySet.ArcSquare

/-!
# Cluster variables of tagged arcs

A set of punctures tags the cusps of a Farey set: a cusp is notched when it lies over one of
them.  The variable of a pair of cusps so tagged depends on the arc below it only, and this gives
a variable to every tagged arc.

* `Cluster.Farey.mark`: a cusp with the tag given by a set of points.
* `Cluster.Farey.CuspModel.pairVar`, `arcVar`, `taggedVar`: the variables of pairs, arcs and
  tagged arcs.
* `Cluster.Farey.CuspModel.ExchangeRules`: the rules at punctures and at the boundary on which
  tagged flips rest, `arcVar_mul_arcVar`.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey

section Mark

variable {C G : Type*} [Group G] [MulAction G C]

open Classical in
/-- A cusp, notched when it lies over a puncture in `N`. -/
noncomputable def mark (N : Set (CuspOrbit C G)) (c : C) : C × Bool :=
  (c, decide (CuspOrbit.mk c ∈ N ∧ IsPunctureCusp G c))

/-- Marking keeps the cusp. -/
@[simp]
theorem mark_fst (N : Set (CuspOrbit C G)) (c : C) : (mark N c).1 = c :=
  rfl

/-- The tag of a cusp is invariant under the group. -/
theorem mark_smul (N : Set (CuspOrbit C G)) (g : G) (c : C) :
    mark N (g • c) = (g • c, (mark N c).2) := by
  have h : IsPunctureCusp G (g • c) ↔ IsPunctureCusp G c :=
    ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩
  simp [mark, CuspOrbit.mk_eq_mk_iff.2 ⟨g, rfl⟩, h]

/-- The tag depends only on whether the point under the cusp is in the set. -/
theorem mark_congr {N N' : Set (CuspOrbit C G)} {c : C}
    (h : IsPunctureCusp G c → (CuspOrbit.mk c ∈ N ↔ CuspOrbit.mk c ∈ N')) :
    mark N c = mark N' c := by
  simp only [mark, Prod.mk.injEq, decide_eq_decide, true_and]
  exact ⟨fun e => ⟨(h e.2).1 e.1, e.2⟩, fun e => ⟨(h e.2).2 e.1, e.2⟩⟩

/-- A cusp that is not over a puncture is plain. -/
theorem mark_of_not_isPunctureCusp (N : Set (CuspOrbit C G)) {c : C}
    (h : ¬ IsPunctureCusp G c) : mark N c = (c, false) := by
  simp [mark, h]

/-- Changing the set at the puncture under a cusp changes its tag. -/
theorem mark_symmDiff_singleton (N : Set (CuspOrbit C G)) {c : C} (h : IsPunctureCusp G c) :
    mark (symmDiff N {CuspOrbit.mk c}) c = (c, !(mark N c).2) := by
  by_cases hc : CuspOrbit.mk c ∈ N <;> simp [mark, Set.mem_symmDiff, h, hc]

end Mark

namespace CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ₀ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option κ₀} {π : C × C × C → D} (M : CuspModel H G label π)
  [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F] (E : H.Evaluation P F)

/-- The variable of a pair of cusps tagged by a set of points. -/
noncomputable def pairVar (N : Set (CuspOrbit C G)) : Sym2 C → F :=
  Sym2.lift ⟨fun x y => M.clusterVar E (mark N x) (mark N y),
    fun _ _ => M.clusterVar_comm E _ _⟩

omit [Finite D] in
/-- The variable of a pair of cusps is that of the two marked cusps. -/
theorem pairVar_mk (N : Set (CuspOrbit C G)) (x y : C) :
    M.pairVar E N s(x, y) = M.clusterVar E (mark N x) (mark N y) :=
  rfl

/-- Translated pairs have the same variable. -/
theorem pairVar_eq_of_mk_eq (N : Set (CuspOrbit C G)) {s t : Sym2 C} (hs : ¬ s.IsDiag)
    (h : Quotient.mk (pairSetoid C G) s = Quotient.mk _ t) :
    M.pairVar E N s = M.pairVar E N t := by
  obtain ⟨g, rfl⟩ := Quotient.exact h
  induction s using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, pairVar_mk, pairVar_mk, mark_smul, mark_smul]
    exact (M.clusterVar_smul E g (p := mark N x) (q := mark N y) (by simpa using hs)).symm

/-- The variable of an arc, its ends tagged by a set of points. -/
noncomputable def arcVar (N : Set (CuspOrbit C G)) (a : ArcOrbit C G) : F :=
  M.pairVar E N a.exists_mk.choose

/-- The variable of an arc is that of each of its pairs. -/
theorem arcVar_eq (N : Set (CuspOrbit C G)) {a : ArcOrbit C G} {s : Sym2 C}
    (h : Quotient.mk _ s = a.1) : M.arcVar E N a = M.pairVar E N s := by
  obtain ⟨hi, hs, ha⟩ := a.exists_mk.choose_spec
  exact M.pairVar_eq_of_mk_eq E N hs.1 ((congrArg Subtype.val ha).trans h.symm)

/-- The variable of an arc depends only on the tags at its ends. -/
theorem arcVar_congr {N N' : Set (CuspOrbit C G)} {a : ArcOrbit C G}
    (h : ∀ q ∈ a.ends, q.IsPuncture → (q ∈ N ↔ q ∈ N')) : M.arcVar E N a = M.arcVar E N' a := by
  obtain ⟨s, hi, hs, rfl⟩ := a.exists_mk
  induction s using Sym2.ind with
  | _ x y =>
    rw [ArcOrbit.ends_mk] at h
    rw [M.arcVar_eq E N (s := s(x, y)) rfl, M.arcVar_eq E N' (s := s(x, y)) rfl, pairVar_mk,
      pairVar_mk, mark_congr fun hp => h _ (mem_insert _ _) ⟨x, rfl, hp⟩,
      mark_congr fun hp => h _ (mem_insert_of_mem _ rfl) ⟨y, rfl, hp⟩]

/-- The rules at punctures and at the boundary on which the exchange relations of tagged flips
rest. -/
structure ExchangeRules : Prop where
  /-- The variables to the plain and to the notched puncture multiply to that of the loop. -/
  clusterVar_loop : ∀ {g : G} {b u : C}, TurnsOnce g b u → ∀ i : Bool,
    M.clusterVar E (b, false) (u, i) * M.clusterVar E (b, true) (u, i) =
      M.clusterVar E (u, i) (g • u, i)
  /-- The coefficient at a loop, with the tag changed at the enclosed puncture, is that at the
  enclosed edge after the loop is exchanged. -/
  coefficient_loop : ∀ {g : G} {b u t : C}, TurnsOnce g b u → sbtw u t (g • u) →
    sbtw (g • u) b u → ∀ i j s : Bool,
      M.coefficient E (u, i) (t, j) (g • u, i) (b, !s) =
        M.coefficient E (b, s) (g⁻¹ • t, j) (u, i) (t, j)
  /-- A pair on the boundary has the variable one. -/
  clusterVar_boundary : ∀ {a c : C}, a ≠ c → ¬ IsInnerPair s(a, c) →
    M.clusterVar E (a, false) (c, false) = 1

variable {M E}

omit [Finite D] in
/-- A pair on the boundary has the variable one, whatever the tags at punctures. -/
theorem ExchangeRules.pairVar_boundary [IsFareyAction G C] (hR : M.ExchangeRules E)
    (N : Set (CuspOrbit C G)) {s : Sym2 C} (hd : ¬ s.IsDiag) (h : ¬ IsInnerPair s) :
    M.pairVar E N s = 1 := by
  induction s using Sym2.ind with
  | _ a c =>
    rw [Sym2.mk_isDiag_iff] at hd
    rw [pairVar_mk, mark_of_not_isPunctureCusp N fun hp => h (hp.isInnerPair hd),
      mark_of_not_isPunctureCusp N fun hp => h (by
        rw [Sym2.eq_swap]
        exact hp.isInnerPair (Ne.symm hd))]
    exact hR.clusterVar_boundary hd h

/-- An enclosed arc plain and notched at the enclosed puncture: the product of the variables is
that of the loop. -/
theorem ExchangeRules.arcVar_mul_arcVar [IsFareyAction G C] (hR : M.ExchangeRules E)
    (N : Set (CuspOrbit C G)) {l a : ArcOrbit C G} {q : CuspOrbit C G}
    (h : IsLoopAround l a q) :
    M.arcVar E N a * M.arcVar E (symmDiff N {q}) a = M.arcVar E N l := by
  obtain ⟨b, u, g, rfl, hg, horb, ha, hl⟩ := h
  have hu : CuspOrbit.mk u ≠ (CuspOrbit.mk b : CuspOrbit C G) := fun e => by
    obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 e
    exact horb k hk
  rw [M.arcVar_eq E N ha.symm, M.arcVar_eq E (symmDiff N _) ha.symm, M.arcVar_eq E N hl.symm,
    pairVar_mk, pairVar_mk, pairVar_mk, mark_smul, mark_symmDiff_singleton N hg.isPunctureCusp,
    mark_congr (N := symmDiff N {CuspOrbit.mk b}) (N' := N) (c := u) fun _ => by
      simp [Set.mem_symmDiff, hu]]
  obtain ⟨i, hi⟩ : ∃ i, mark N u = (u, i) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, mark N b = (b, j) := ⟨_, rfl⟩
  rw [hi, hj, ← hR.clusterVar_loop hg i]
  cases j
  · rfl
  · exact mul_comm _ _

section Tagged

variable [IsFareyAction G C] {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [MulAction G X] [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {T : FareySet.IdealTriangulation G p cusp ι} {hι : T.HasEnoughEdges}

variable (M E) in
/-- The variable of a tagged arc. -/
noncomputable def taggedVar (α : (T.arcSystem hι).Tagged) : F :=
  M.arcVar E α.notched α.arc

/-- The variable of the tagged arc of an arc, with the tags changed at a set. -/
theorem taggedVar_tag_toggle (c : ArcOrbit C G) (σ : Set (CuspOrbit C G)) :
    M.taggedVar E (((T.arcSystem hι).tag c).toggle σ) =
      M.arcVar E (symmDiff ((T.arcSystem hι).tag c).notched σ) ((T.arcSystem hι).tag c).arc :=
  M.arcVar_congr E fun q hq hp => by
    rw [ArcSystem.Tagged.mem_notched_toggle, Set.mem_symmDiff]
    have : q ∈ (T.arcSystem hι).ends ((T.arcSystem hι).tag c).arc ∧
        (T.arcSystem hι).puncture q := ⟨hq, hp⟩
    simp only [this, true_and]
    tauto

/-- The variable of an arc that is no enclosing loop. -/
theorem taggedVar_of_not_isEnclosing {c : ArcOrbit C G}
    (h : ¬ (T.arcSystem hι).IsEnclosing c) (σ : Set (CuspOrbit C G)) :
    M.taggedVar E (((T.arcSystem hι).tag c).toggle σ) = M.arcVar E σ c := by
  obtain ⟨e1, e2⟩ := ArcSystem.tag_of_not_isEnclosing h
  rw [taggedVar_tag_toggle, e1, e2, ← Set.bot_eq_empty, bot_symmDiff]

/-- The variable of an enclosing loop: the enclosed arc with the other tag at the puncture. -/
theorem taggedVar_of_isLoopAround {l a : ArcOrbit C G} {q : CuspOrbit C G}
    (h : IsLoopAround l a q) (σ : Set (CuspOrbit C G)) :
    M.taggedVar E (((T.arcSystem hι).tag l).toggle σ) = M.arcVar E (symmDiff σ {q}) a := by
  obtain ⟨e1, e2⟩ := ArcSystem.tag_of_isLoop (S := T.arcSystem hι) h
  rw [taggedVar_tag_toggle, e1, e2, symmDiff_comm]

end Tagged

end CuspModel

end Cluster.Farey
