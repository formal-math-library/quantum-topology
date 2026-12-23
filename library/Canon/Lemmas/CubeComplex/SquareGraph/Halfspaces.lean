/-
The halfspace system of a developed square graph.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Basic
import Canon.Lemmas.CubeComplex.SquareGraph.Development

/-!
# Halfspaces of a developed square graph

In a developed square graph an edge points down towards a vertex `w` when it can begin the
reduced path to `w`. Of an edge and its reverse exactly one points down, and parallel edges do so
together. Hence every hyperplane is two-sided and separates, and the sides of the hyperplanes
form a halfspace system. At a common vertex two hyperplanes cross exactly when their edges there
are adjacent.

## Main results

* `CubeComplex.SquareGraph.IsDeveloped.halfspaceSystem`
* `CubeComplex.SquareGraph.IsDeveloped.step_iff`
* `CubeComplex.SquareGraph.IsDeveloped.crosses_iff_adj`
-/

universe u v

namespace CubeComplex.SquareGraph

variable {V : Type u} {E : Type v} (S : SquareGraph V E)

/-- The edge `a` points down towards `w`: it begins a reduced path to `w`, up to swaps. -/
def Down (w : V) (a : E) : Prop :=
  ∃ p, S.IsPath (S.origin a) p w ∧ S.Reduced p ∧ S.First p a

/-- Two edges are dual to one hyperplane. -/
@[reducible]
def hyperplaneSetoid : Setoid E where
  r a b := S.Parallel a b ∨ S.Parallel a (S.rev b)
  iseqv := by
    refine ⟨fun a => Or.inl (Parallel.refl a), ?_, ?_⟩
    · rintro a b (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by simpa only [S.rev_rev] using h.rev.symm)
    · rintro a b c (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inr (h.trans h'.rev)
      · exact Or.inl (h.trans (by simpa only [S.rev_rev] using h'.rev))

/-- The hyperplanes of a square graph. -/
def Hyperplane : Type v :=
  Quotient S.hyperplaneSetoid

/-- The hyperplane of an edge. -/
def hyperplane (a : E) : S.Hyperplane :=
  Quotient.mk _ a

theorem hyperplane_eq_iff {a b : E} :
    S.hyperplane a = S.hyperplane b ↔ S.Parallel a b ∨ S.Parallel a (S.rev b) :=
  Quotient.eq

theorem hyperplane_rev (a : E) : S.hyperplane (S.rev a) = S.hyperplane a :=
  S.hyperplane_eq_iff.2 (Or.inr (Parallel.refl _))

theorem hyperplane_slide {a b : E} (h : S.Adj b a) :
    S.hyperplane (S.slide b a) = S.hyperplane a :=
  (S.hyperplane_eq_iff.2 (Or.inl (parallel_slide h))).symm

variable {S}

namespace IsDeveloped

variable (h : S.IsDeveloped)

include h

/-- Downwards is read off any reduced path. -/
theorem down_iff {w : V} {a : E} {p : List E} (hp : S.IsPath (S.origin a) p w)
    (hp' : S.Reduced p) : S.Down w a ↔ S.First p a :=
  ⟨fun ⟨_, hq, hq', hf⟩ => hf.of_swaps (h.unique hq hq' hp hp'), fun hf => ⟨p, hp, hp', hf⟩⟩

/-- No edge points down towards its own start. -/
theorem not_down_origin (a : E) : ¬S.Down (S.origin a) a :=
  fun hd => not_first_nil a ((h.down_iff (IsPath.nil _) trivial).1 hd)

omit h in
/-- Every edge points down towards its end. -/
theorem down_target (a : E) : S.Down (S.target a) a :=
  ⟨[a], IsPath.cons (IsPath.nil _), reduced_singleton a, [], Swaps.refl _⟩

/-- Exactly one of an edge and its reverse points down. -/
theorem down_rev_iff (w : V) (a : E) : S.Down w (S.rev a) ↔ ¬S.Down w a := by
  obtain ⟨p, hp, hp'⟩ := h.exists_reduced (S.origin a) w
  constructor
  · rintro ⟨r, hr, hr', hf⟩ hd
    obtain ⟨q, hq⟩ := (h.down_iff hp hp').1 hd
    exact (hp'.swaps hq).2 (hf.of_swaps (h.unique hr hr' (hp.swaps hq).tail.2 (hp'.swaps hq).tail))
  · intro hd
    obtain ⟨r, hr, hr'⟩ := h.exists_reduced (S.target a) w
    refine (h.down_iff (a := S.rev a) hr hr').2 (not_not.1 fun hf => hd ?_)
    exact ⟨a :: r, IsPath.cons hr, ⟨hr', hf⟩, r, Swaps.refl _⟩

omit h in
/-- An edge that points down passes this on to the opposite sides of its squares. -/
theorem down_slide_of_down {w : V} {a b : E} (hba : S.Adj b a) (hd : S.Down w a) :
    S.Down w (S.slide b a) := by
  obtain ⟨p, hp, hp', hf⟩ := hd
  have horigin : S.origin (S.slide b a) = S.target b := S.slide_origin hba
  obtain ⟨q, hq⟩ := hf
  by_cases hb : S.First p b
  · obtain ⟨q', hq'⟩ := hb
    rcases (hq.symm.trans hq').cancel with ⟨e, -⟩ | ⟨-, z, -, hz⟩
    · exact absurd e (S.adj_ne hba).symm
    · exact ⟨q', horigin ▸ (hp.swaps hq').tail.2, (hp'.swaps hq').tail, z, hz⟩
  · have hpath : S.IsPath (S.target b) (S.rev b :: p) w := by
      refine IsPath.cons (a := S.rev b) ?_
      rw [S.target_rev, S.adj_origin hba]
      exact hp
    refine ⟨S.rev b :: p, horigin ▸ hpath, ⟨hp', by rwa [S.rev_rev]⟩, ?_⟩
    have hsq := Swaps.of_square (S.adj_rev_slide hba) q
    rw [S.slide_rev_slide hba] at hsq
    exact ⟨_, (Swaps.cons _ hq).trans hsq⟩

omit h in
/-- Parallel edges point down together. -/
theorem down_iff_of_parallel (w : V) {a b : E} (hab : S.Parallel a b) :
    S.Down w a ↔ S.Down w b := by
  induction hab with
  | rel a a' ha =>
    obtain ⟨b, hba, rfl⟩ := ha
    refine ⟨down_slide_of_down hba, fun hd => ?_⟩
    have := down_slide_of_down (S.adj_rev_slide hba) hd
    rwa [S.slide_rev_slide hba] at this
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- No edge is parallel to its reverse. -/
theorem not_parallel_rev (a : E) : ¬S.Parallel a (S.rev a) := fun hp => by
  have h₁ := down_iff_of_parallel (S.origin a) hp
  rw [h.down_rev_iff] at h₁
  have := h.not_down_origin a
  tauto

/-- An edge not dual to the hyperplane of `a` changes nothing for `a`. -/
theorem down_origin_iff_target {a e : E} (hne : S.hyperplane a ≠ S.hyperplane e) :
    S.Down (S.origin e) a ↔ S.Down (S.target e) a := by
  rw [ne_eq, S.hyperplane_eq_iff, not_or] at hne
  obtain ⟨p, hp, hp'⟩ := h.exists_reduced (S.origin a) (S.origin e)
  rcases reduced_concat_or hp' e with hr | ⟨s, hs⟩
  · have hpr : S.IsPath (S.origin a) (p ++ [e]) (S.target e) :=
      hp.append (IsPath.cons (IsPath.nil _))
    rw [h.down_iff hp hp', h.down_iff hpr hr]
    exact ⟨fun hf => hf.append _, fun hf => hf.of_concat.resolve_right fun hc => hne.1 hc.1⟩
  · obtain ⟨m, hs₁, hs₂⟩ := (hp.swaps hs).split
    obtain ⟨hm, -⟩ := hs₂.tail
    have hs₁ : S.IsPath (S.origin a) s (S.target e) := by
      rwa [← hm] at hs₁
    have hred := hp'.swaps hs
    rw [h.down_iff (hp.swaps hs) hred, h.down_iff hs₁ hred.of_append]
    exact ⟨fun hf => hf.of_concat.resolve_right fun hc => hne.2 hc.1, fun hf => hf.append _⟩

/-- Two edges from one vertex dual to one hyperplane are equal. -/
theorem eq_of_origin_eq {a b : E} (ho : S.origin a = S.origin b)
    (hab : S.hyperplane a = S.hyperplane b) : a = b := by
  have ha : ¬S.Down (S.origin b) a := ho ▸ h.not_down_origin a
  rcases S.hyperplane_eq_iff.1 hab with hp | hp
  · have hd := (down_iff_of_parallel (S.target b) hp).2 (down_target b)
    have hpath : S.IsPath (S.origin a) [b] (S.target b) :=
      ho ▸ IsPath.cons (IsPath.nil _)
    obtain ⟨q, hq⟩ := (h.down_iff hpath (reduced_singleton b)).1 hd
    rcases hq.cancel with ⟨e, -⟩ | ⟨-, z, hz, -⟩
    · exact e.symm
    · simpa using hz.length_eq
  · exact absurd ((down_iff_of_parallel _ hp).2 ((h.down_rev_iff _ _).2 (h.not_down_origin b))) ha

open Classical in
omit h in
/-- The side of a hyperplane on which a vertex lies. -/
noncomputable def side (P : S.Hyperplane) (v : V) : Bool :=
  decide (S.Down v (Quotient.out P))

/-- Two vertices are separated by the hyperplane of `a` when `a` points down towards one of them
only. -/
theorem side_ne_iff (a : E) (v w : V) :
    side (S.hyperplane a) v ≠ side (S.hyperplane a) w ↔ ¬(S.Down v a ↔ S.Down w a) := by
  have key : S.Parallel (Quotient.out (S.hyperplane a)) a ∨
      S.Parallel (Quotient.out (S.hyperplane a)) (S.rev a) :=
    S.hyperplane_eq_iff.1 (Quotient.out_eq _)
  simp only [side, ne_eq, decide_eq_decide]
  rcases key with hp | hp <;> simp only [down_iff_of_parallel _ hp, h.down_rev_iff]
  exact not_congr not_iff_not

/-- Exactly the hyperplane of an edge separates its two ends. -/
theorem side_origin_ne_target_iff (e : E) (P : S.Hyperplane) :
    side P (S.origin e) ≠ side P (S.target e) ↔ P = S.hyperplane e := by
  induction P using Quotient.ind with
  | _ a =>
  change side (S.hyperplane a) _ ≠ side (S.hyperplane a) _ ↔ S.hyperplane a = _
  refine ⟨fun hne => by_contra fun hP => (h.side_ne_iff a _ _).1 hne
    (h.down_origin_iff_target hP), fun hP => ?_⟩
  rw [hP, h.side_ne_iff e]
  exact fun hiff => h.not_down_origin e (hiff.2 (down_target e))

/-- The first edge of a reduced path separates its two ends. -/
theorem exists_edge_separating {v w : V} (hvw : v ≠ w) :
    ∃ a, S.origin a = v ∧ side (S.hyperplane a) v ≠ side (S.hyperplane a) w := by
  obtain ⟨p, hp, hp'⟩ := h.exists_reduced v w
  cases hp with
  | nil => exact absurd rfl hvw
  | @cons _ p _ hp =>
    refine ⟨_, rfl, (h.side_ne_iff _ _ _).2 fun hiff => ?_⟩
    exact h.not_down_origin _ (hiff.2 ⟨_, IsPath.cons hp, hp', p, Swaps.refl _⟩)

/-- A separating hyperplane is crossed by every path. -/
theorem exists_mem_of_side_ne {v w : V} {p : List E} (hp : S.IsPath v p w) {P : S.Hyperplane}
    (hP : side P v ≠ side P w) : ∃ a ∈ p, S.hyperplane a = P := by
  induction hp with
  | nil => exact absurd rfl hP
  | @cons a p w hp ih =>
    by_cases ha : S.hyperplane a = P
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have he : side P (S.origin a) = side P (S.target a) :=
        not_not.1 fun hne => ha ((h.side_origin_ne_target_iff a P).1 hne).symm
      obtain ⟨b, hb, hb'⟩ := ih (he ▸ hP)
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- The sides at two ends of edges from one vertex with crossing hyperplanes make them
adjacent. -/
theorem adj_of_quadrant {a b : E} (ho : S.origin a = S.origin b)
    (hne : S.hyperplane a ≠ S.hyperplane b) {x : V}
    (ha : side (S.hyperplane a) x ≠ side (S.hyperplane a) (S.origin a))
    (hb : side (S.hyperplane b) x ≠ side (S.hyperplane b) (S.origin b)) : S.Adj a b := by
  have hda : S.Down x a := by
    have := (h.side_ne_iff a _ _).1 ha
    have := h.not_down_origin a
    tauto
  have hdb : S.Down x b := by
    have := (h.side_ne_iff b _ _).1 hb
    have := h.not_down_origin b
    tauto
  obtain ⟨p, hp, hp'⟩ := h.exists_reduced (S.origin a) x
  obtain ⟨q, hq⟩ := (h.down_iff hp hp').1 hda
  obtain ⟨q', hq'⟩ := (h.down_iff (ho ▸ hp) hp').1 hdb
  rcases (hq.symm.trans hq').cancel with ⟨e, -⟩ | ⟨hadj, -⟩
  · exact absurd (congrArg S.hyperplane e) hne
  · exact hadj

/-- Vertices with equal sides are equal. -/
theorem eq_of_side_eq {v w : V} (hs : ∀ P : S.Hyperplane, side P v = side P w) : v = w :=
  by_contra fun hvw => (h.exists_edge_separating hvw).elim fun _ ha => ha.2 (hs _)

/-- **The halfspace system of a developed square graph.** -/
noncomputable def halfspaceSystem : HalfspaceSystem V S.Hyperplane where
  side := side
  ext_side _ _ := h.eq_of_side_eq
  finite_separating v w := by
    obtain ⟨p, hp, -⟩ := h.exists_reduced v w
    refine (List.finite_toSet (p.map S.hyperplane)).subset fun P hP => ?_
    obtain ⟨a, ha, rfl⟩ := h.exists_mem_of_side_ne hp hP
    exact List.mem_map_of_mem ha
  exists_step v w hvw := by
    obtain ⟨a, ha, hs⟩ := h.exists_edge_separating hvw
    exact ⟨S.target a, S.hyperplane a, hs, fun q => ha ▸ h.side_origin_ne_target_iff a q⟩
  exists_square u v w p q hu hw hpq := by
    have edge : ∀ {x y P}, (∀ r, side r x ≠ side r y ↔ r = P) →
        ∃ a, S.origin a = x ∧ S.target a = y ∧ S.hyperplane a = P := by
      intro x y P hxy
      obtain ⟨a, ha, hs⟩ := h.exists_edge_separating fun e : x = y =>
        (hxy P).2 rfl (by rw [e])
      obtain rfl := (hxy _).1 hs
      refine ⟨a, ha, h.eq_of_side_eq fun r => ?_, rfl⟩
      have h₁ := hxy r
      have h₂ := h.side_origin_ne_target_iff a r
      rw [ha] at h₂
      revert h₁ h₂
      by_cases hr : r = S.hyperplane a <;>
        cases side r x <;> cases side r y <;> cases side r (S.target a) <;> simp [hr]
    obtain ⟨a, ha, hat, hap⟩ := edge fun r => ne_comm.trans (hu r)
    obtain ⟨b, hb, -, hbq⟩ := edge hw
    subst hap hbq
    have hne : S.hyperplane a ≠ S.hyperplane b := fun e => by
      obtain ⟨x, h₁, h₂⟩ := hpq true false
      rw [e] at h₁
      exact Bool.noConfusion (h₁.symm.trans h₂)
    obtain ⟨x, h₁, h₂⟩ := hpq (!side (S.hyperplane a) v) (!side (S.hyperplane b) v)
    have hadj : S.Adj a b := h.adj_of_quadrant (ha.trans hb.symm) hne
      (by rw [h₁, ha]; simp) (by rw [h₂, hb]; simp)
    refine ⟨S.target (S.slide a b), fun r => ?_⟩
    rw [← hat, target, ← S.slide_origin hadj, ← S.hyperplane_slide hadj]
    exact h.side_origin_ne_target_iff _ r

/-- The steps are the edges. -/
theorem step_iff {v w : V} {P : S.Hyperplane} :
    h.halfspaceSystem.Step v P w ↔
      ∃ a, S.origin a = v ∧ S.target a = w ∧ S.hyperplane a = P := by
  constructor
  · intro hs
    obtain ⟨a, ha, hne⟩ := h.exists_edge_separating hs.ne
    obtain rfl := (hs _).1 hne
    refine ⟨a, ha, ?_, rfl⟩
    refine HalfspaceSystem.Step.right_unique (X := h.halfspaceSystem) ?_ hs
    intro r
    rw [← ha]
    exact h.side_origin_ne_target_iff a r
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact h.side_origin_ne_target_iff a

/-- At a common vertex, hyperplanes cross exactly when the edges are adjacent. -/
theorem crosses_iff_adj {a b : E} (ho : S.origin a = S.origin b) :
    h.halfspaceSystem.Crosses (S.hyperplane a) (S.hyperplane b) ↔ S.Adj a b := by
  have hstep : ∀ e : E, h.halfspaceSystem.Step (S.origin e) (S.hyperplane e) (S.target e) :=
    fun e => h.step_iff.2 ⟨e, rfl, rfl, rfl⟩
  constructor
  · intro hc
    obtain ⟨x, h₁, h₂⟩ := hc (!side (S.hyperplane a) (S.origin a))
      (!side (S.hyperplane b) (S.origin b))
    refine h.adj_of_quadrant ho hc.ne (x := x) ?_ ?_
    · rw [show side (S.hyperplane a) x = _ from h₁]
      simp
    · rw [show side (S.hyperplane b) x = _ from h₂]
      simp
  · intro hab
    have hba := S.adj_symm hab
    have hne : S.hyperplane a ≠ S.hyperplane b := fun e => S.adj_ne hab (h.eq_of_origin_eq ho e)
    have hA := hstep a
    have hB : h.halfspaceSystem.Step (S.origin a) (S.hyperplane b) (S.target b) := ho ▸ hstep b
    have hC : h.halfspaceSystem.Step (S.target a) (S.hyperplane b) (S.target (S.slide a b)) := by
      have := hstep (S.slide a b)
      rwa [S.hyperplane_slide hab, S.slide_origin hab] at this
    exact HalfspaceSystem.crosses_of_quadrants hA.side_ne (hA.side_eq hne.symm)
      (hB.side_eq hne) hB.side_ne (hC.side_eq hne) hC.side_ne

end IsDeveloped

end CubeComplex.SquareGraph
