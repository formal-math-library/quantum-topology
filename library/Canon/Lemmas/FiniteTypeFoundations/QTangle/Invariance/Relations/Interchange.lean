/-
Two diagrams side by side, slid past one another.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.CurlBlock
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Sliding diagrams side by side past one another

A diagram beside another one has the value of the second beside straight strands, above the first
beside straight strands: straight strands have the value `1`, and in the stack every component of
either part only gains such strands at its ends.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.sameValue_interchange`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Kontsevich
open StrandChord.CompletedChordAlgebra (pull glue)

namespace QTangleDecomposition

variable {X Y U V W T : Type}

/-! ### Straight strands at the boundary of a diagram -/

/-- The last cut carries the signs of the bottom word. -/
theorem getD_dirs_length (C : QTangleDecomposition X) :
    (QTangle.dirs C.top C.levels).getD C.levels.length [] = Level.signList C.bottom := by
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_cuts_length,
    Option.map_some, Option.getD_some]

/-- The direction at a boundary point is its sign in the boundary word. -/
theorem isUp_boundary (C : QTangleDecomposition X) (side : Bool) (i : ℕ) :
    C.isUp (if side then 0 else C.levels.length, i) =
      (Level.signList (if side then C.top else C.bottom)).getD i false := by
  cases side
  · simp only [QTangleDecomposition.isUp, QTangle.isUp, Bool.false_eq_true, if_false, getD_dirs_length]
  · simp [QTangleDecomposition.isUp, QTangle.isUp, QTangle.dirs]

/-- A number below the width of a boundary word is a boundary point. -/
theorem boundary_mem_points_iff (C : QTangleDecomposition X) (side : Bool) (i : ℕ) :
    (if side then 0 else C.levels.length, i) ∈ QTangle.points C.top C.levels ↔
      i < (Level.signList (if side then C.top else C.bottom)).length := by
  cases side
  · simp only [mem_points_iff, Bool.false_eq_true, if_false, getD_dirs_length, le_refl, true_and]
  · simp [mem_points_iff, QTangle.dirs]

/-- Without levels the two boundary words agree. -/
theorem bottom_eq_top (P : QTangleDecomposition U) (h : P.levels = []) : P.bottom = P.top := by
  have e := P.joins
  rw [h] at e
  simpa using e

/-- A straight strand enters and leaves at one number, on opposite lines. -/
theorem exitPlace_of_levels_eq_nil (P : QTangleDecomposition U) (h : P.levels = []) (u : U) :
    P.exitPlace u = (!(P.entryPlace u).1, (P.entryPlace u).2) := by
  obtain ⟨-, hw⟩ := eq_singleton_of_levels_eq_nil P h u
  generalize (P.entryPlace u).2 = i at hw
  simp [exitPlace, entryPlace, hw]

variable (P : QTangleDecomposition U) (hP : P.levels = []) (C : QTangleDecomposition X) (side : Bool)
  (hw : (if side then C.top else C.bottom) = P.top)
include hP hw

/-- An arc that enters on a line goes on, backwards, by a straight strand on that word. -/
theorem exists_entryStrand {x : X} (hx : C.closed x = false) (hs : (C.entryPlace x).1 = side) :
    ∃ u, P.entryPlace u = C.entryPlace x := by
  obtain ⟨i, hi⟩ : ∃ i, C.entryPlace x = (side, i) := ⟨_, Prod.ext hs rfl⟩
  have he := C.head_eq_of_entryPlace hx
  rw [hi] at he
  have hm : (if side then 0 else C.levels.length, i) ∈ C.walk x := he ▸ C.walk_head_mem x
  have hu : C.isUp (if side then 0 else C.levels.length, i) = !side := by
    rw [← he, C.isUp_head, hi]
  have hlt := (boundary_mem_points_iff C side i).mp ((C.walk_nodup x).2 _ hm)
  rw [isUp_boundary, hw] at hu
  rw [hw] at hlt
  obtain ⟨u, hu', -⟩ := P.covers _ (show ((0, i) : ℕ × ℕ) ∈ QTangle.points P.top P.levels from
    (boundary_mem_points_iff P true i).mpr hlt)
  refine ⟨u, ?_⟩
  have hwalk := (eq_singleton_of_levels_eq_nil P hP u).2
  rw [hwalk, List.mem_singleton, Prod.mk.injEq] at hu'
  have hup := isUp_boundary P true i
  simp only [if_true] at hup
  rw [hu] at hup
  rw [hi]
  rw [← hu'.2] at hwalk
  simp [entryPlace, hwalk, hup]

/-- An arc that leaves on a line goes on by a straight strand on that word. -/
theorem exists_exitStrand {x : X} (hx : C.closed x = false) (hs : (C.exitPlace x).1 = side) :
    ∃ u, P.exitPlace u = C.exitPlace x := by
  obtain ⟨i, hi⟩ : ∃ i, C.exitPlace x = (side, i) := ⟨_, Prod.ext hs rfl⟩
  have he := C.last_eq_of_exitPlace hx
  rw [hi] at he
  have hm : (if side then 0 else C.levels.length, i) ∈ C.walk x := he ▸ C.walk_last_mem x
  have hu : C.isUp (if side then 0 else C.levels.length, i) = side := by
    rw [← he, C.isUp_last, hi]
  have hlt := (boundary_mem_points_iff C side i).mp ((C.walk_nodup x).2 _ hm)
  rw [isUp_boundary, hw] at hu
  rw [hw] at hlt
  obtain ⟨u, hu', -⟩ := P.covers _ (show ((0, i) : ℕ × ℕ) ∈ QTangle.points P.top P.levels from
    (boundary_mem_points_iff P true i).mpr hlt)
  refine ⟨u, ?_⟩
  have hwalk := (eq_singleton_of_levels_eq_nil P hP u).2
  rw [hwalk, List.mem_singleton, Prod.mk.injEq] at hu'
  have hup := isUp_boundary P true i
  simp only [if_true] at hup
  rw [hu] at hup
  rw [hi]
  rw [← hu'.2] at hwalk
  simp [exitPlace, hwalk, hup]

/-- Every straight strand on a boundary word goes on from, or into, an arc. -/
theorem exists_arc_of_strand (u : U) : ∃ x, C.closed x = false ∧
    ((C.entryPlace x).1 = side ∧ P.entryPlace u = C.entryPlace x ∨
      (C.exitPlace x).1 = side ∧ P.exitPlace u = C.exitPlace x) := by
  obtain ⟨hc, hwalk⟩ := eq_singleton_of_levels_eq_nil P hP u
  generalize hi : (P.entryPlace u).2 = i at hwalk
  have hpu : P.entryPlace u = (!P.isUp (0, i), i) ∧ P.exitPlace u = (P.isUp (0, i), i) := by
    simp [entryPlace, exitPlace, hwalk]
  have hlt := (boundary_mem_points_iff P true i).mp ((P.walk_nodup u).2 _ (by simp [hwalk]))
  have hup := isUp_boundary P true i
  simp only [if_true] at hlt hup
  rw [← hw] at hlt hup
  rw [← isUp_boundary] at hup
  obtain ⟨x, hx, -⟩ := C.covers _ ((boundary_mem_points_iff C side i).mpr hlt)
  have hxc : C.closed x = false := by
    cases side
    · exact (C.bottom_mem_walk (by simpa using hx)).1
    · exact (C.top_mem_walk (by simpa using hx)).1
  refine ⟨x, hxc, ?_⟩
  by_cases h : C.isUp (if side then 0 else C.levels.length, i) = side
  · refine Or.inr ?_
    rw [C.exitPlace_of_mem hx h, hpu.2, hup, h]
    exact ⟨rfl, rfl⟩
  · refine Or.inl ?_
    have h' : C.isUp (if side then 0 else C.levels.length, i) = !side :=
      Bool.eq_not.mpr h
    rw [C.entryPlace_of_mem hx h', hpu.1, hup, h', Bool.not_not]
    exact ⟨rfl, rfl⟩

omit hP hw

/-- The straight strand before an arc that enters on the given line. -/
def entryStrand (x : X) : Option U := by
  classical exact if h : C.closed x = false ∧ (C.entryPlace x).1 = side ∧
    ∃ u, P.entryPlace u = C.entryPlace x then some h.2.2.choose else none

/-- The straight strand after an arc that leaves on the given line. -/
def exitStrand (x : X) : Option U := by
  classical exact if h : C.closed x = false ∧ (C.exitPlace x).1 = side ∧
    ∃ u, P.exitPlace u = C.exitPlace x then some h.2.2.choose else none

include hP in
theorem entryStrand_eq_some {x : X} {u : U} : entryStrand P C side x = some u ↔
    C.closed x = false ∧ (C.entryPlace x).1 = side ∧ P.entryPlace u = C.entryPlace x := by
  have hc : ∀ u, P.closed u = false := fun u => (eq_singleton_of_levels_eq_nil P hP u).1
  unfold entryStrand
  split_ifs with h
  · refine ⟨fun e => ?_, fun ⟨_, _, e⟩ => congrArg some
      (P.eq_of_entryPlace_eq (hc _) (hc u) (h.2.2.choose_spec.trans e.symm))⟩
    cases e
    exact ⟨h.1, h.2.1, h.2.2.choose_spec⟩
  · simp only [false_iff]
    exact fun ⟨h1, h2, e⟩ => h ⟨h1, h2, u, e⟩

include hP in
theorem exitStrand_eq_some {x : X} {u : U} : exitStrand P C side x = some u ↔
    C.closed x = false ∧ (C.exitPlace x).1 = side ∧ P.exitPlace u = C.exitPlace x := by
  have hc : ∀ u, P.closed u = false := fun u => (eq_singleton_of_levels_eq_nil P hP u).1
  unfold exitStrand
  split_ifs with h
  · refine ⟨fun e => ?_, fun ⟨_, _, e⟩ => congrArg some
      (P.eq_of_exitPlace_eq (hc _) (hc u) (h.2.2.choose_spec.trans e.symm))⟩
    cases e
    exact ⟨h.1, h.2.1, h.2.2.choose_spec⟩
  · simp only [false_iff]
    exact fun ⟨h1, h2, e⟩ => h ⟨h1, h2, u, e⟩

/-- A component of a diagram with the straight strands before and after it. -/
def extendedArc (f : U → T) (g : X → T) (x : X) : List T :=
  (entryStrand P C side x).toList.map f ++ g x :: (exitStrand P C side x).toList.map f

variable (f : U → T) (g : X → T)

theorem extendedArc_ne_nil (x : X) : extendedArc P C side f g x ≠ [] := by simp [extendedArc]

theorem mem_extendedArc {x : X} {t : T} : t ∈ extendedArc P C side f g x ↔
    (∃ u, entryStrand P C side x = some u ∧ f u = t) ∨ t = g x ∨
      ∃ u, exitStrand P C side x = some u ∧ f u = t := by
  simp [extendedArc]

theorem self_mem_extendedArc (x : X) : g x ∈ extendedArc P C side f g x :=
  (mem_extendedArc P C side f g).mpr (Or.inr (Or.inl rfl))

include hP hw in
theorem exists_mem_extendedArc (u : U) : ∃ x, f u ∈ extendedArc P C side f g x := by
  obtain ⟨x, hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_arc_of_strand P hP C side hw u
  · exact ⟨x, (mem_extendedArc P C side f g).mpr
      (Or.inl ⟨u, (entryStrand_eq_some P hP C side).mpr ⟨hx, h1, h2⟩, rfl⟩)⟩
  · exact ⟨x, (mem_extendedArc P C side f g).mpr
      (Or.inr (Or.inr ⟨u, (exitStrand_eq_some P hP C side).mpr ⟨hx, h1, h2⟩, rfl⟩))⟩

variable {f g}

include hP in
/-- The strands before and after arcs are all different. -/
theorem entryStrand_ne_exitStrand {x x' : X} {u u' : U} (h : entryStrand P C side x = some u)
    (h' : exitStrand P C side x' = some u') : u ≠ u' := by
  rintro rfl
  rw [entryStrand_eq_some P hP] at h
  rw [exitStrand_eq_some P hP, exitPlace_of_levels_eq_nil P hP u, h.2.2] at h'
  obtain ⟨-, hs, e⟩ := h'
  rw [← e, h.2.1] at hs
  simp at hs

include hP in
theorem nodup_extendedArc (hf : Function.Injective f) (hfg : ∀ u x, f u ≠ g x) (x : X) :
    (extendedArc P C side f g x).Nodup := by
  have hne := fun {u u'} => entryStrand_ne_exitStrand P hP C side (x := x) (x' := x) (u := u)
    (u' := u')
  unfold extendedArc
  generalize entryStrand P C side x = a at hne
  generalize exitStrand P C side x = b at hne
  rcases a with _ | u <;> rcases b with _ | u'
  · simp
  · simpa using (hfg u' x).symm
  · simpa using hfg u x
  · simp [hfg u x, (hfg u' x).symm, hf.eq_iff, hne rfl rfl]

include hP in
theorem disjoint_extendedArc (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ u x, f u ≠ g x) {x x' : X} (hxx : x ≠ x') :
    (extendedArc P C side f g x).Disjoint (extendedArc P C side f g x') := by
  intro t ht ht'
  rw [mem_extendedArc] at ht ht'
  rcases ht with ⟨u, hu, rfl⟩ | rfl | ⟨u, hu, rfl⟩ <;>
    rcases ht' with ⟨u', hu', e⟩ | e | ⟨u', hu', e⟩
  · obtain rfl := hf e
    rw [entryStrand_eq_some P hP] at hu hu'
    exact hxx (C.eq_of_entryPlace_eq hu.1 hu'.1 (hu.2.2.symm.trans hu'.2.2))
  · exact hfg _ _ e
  · exact entryStrand_ne_exitStrand P hP C side hu hu' (hf e).symm
  · exact hfg _ _ e
  · exact hxx (hg e)
  · exact hfg _ _ e
  · exact entryStrand_ne_exitStrand P hP C side hu' hu (hf e)
  · exact hfg _ _ e
  · obtain rfl := hf e
    rw [exitStrand_eq_some P hP] at hu hu'
    exact hxx (C.eq_of_exitPlace_eq hu.1 hu'.1 (hu.2.2.symm.trans hu'.2.2))

theorem isChain_extendedArc {R : T → T → Prop}
    (h₁ : ∀ x u, entryStrand P C side x = some u → R (f u) (g x))
    (h₂ : ∀ x u, exitStrand P C side x = some u → R (g x) (f u)) (x : X) :
    (extendedArc P C side f g x).IsChain R := by
  have e₁ := h₁ x
  have e₂ := h₂ x
  unfold extendedArc
  generalize entryStrand P C side x = a at e₁
  generalize exitStrand P C side x = b at e₂
  rcases a with _ | u <;> rcases b with _ | u' <;> simp [e₁, e₂]

include hP hw in
theorem head_extendedArc {Q : T → Prop} {x : X} (hx : C.closed x = false)
    (h₁ : ∀ u, P.entryPlace u = C.entryPlace x → (C.entryPlace x).1 = side → Q (f u))
    (h₂ : (C.entryPlace x).1 = !side → Q (g x)) :
    Q ((extendedArc P C side f g x).head (extendedArc_ne_nil P C side f g x)) := by
  by_cases hs : (C.entryPlace x).1 = side
  · obtain ⟨u, hu⟩ := exists_entryStrand P hP C side hw hx hs
    simp [extendedArc, (entryStrand_eq_some P hP C side).mpr ⟨hx, hs, hu⟩, h₁ u hu hs]
  · have : entryStrand P C side x = none := Option.eq_none_iff_forall_ne_some.mpr
      fun u hu => hs ((entryStrand_eq_some P hP C side).mp hu).2.1
    simp [extendedArc, this, h₂ (Bool.eq_not.mpr hs)]

include hP hw in
theorem getLast_extendedArc {Q : T → Prop} {x : X} (hx : C.closed x = false)
    (h₁ : ∀ u, P.exitPlace u = C.exitPlace x → (C.exitPlace x).1 = side → Q (f u))
    (h₂ : (C.exitPlace x).1 = !side → Q (g x)) :
    Q ((extendedArc P C side f g x).getLast (extendedArc_ne_nil P C side f g x)) := by
  by_cases hs : (C.exitPlace x).1 = side
  · obtain ⟨u, hu⟩ := exists_exitStrand P hP C side hw hx hs
    simp [extendedArc, (exitStrand_eq_some P hP C side).mpr ⟨hx, hs, hu⟩, h₁ u hu hs]
  · have : exitStrand P C side x = none := Option.eq_none_iff_forall_ne_some.mpr
      fun u hu => hs ((exitStrand_eq_some P hP C side).mp hu).2.1
    simp [extendedArc, this, h₂ (Bool.eq_not.mpr hs)]

theorem extendedArc_of_closed {x : X} (hx : C.closed x = true) :
    extendedArc P C side f g x = [g x] := by
  simp [extendedArc, entryStrand, exitStrand, hx]

/-! ### Interchange -/

variable {P C} {A : QTangleDecomposition X} {B : QTangleDecomposition Y} {D : QTangleDecomposition (X ⊕ Y)}
  {Ut : QTangleDecomposition U} {Ub : QTangleDecomposition V} {S₁ : QTangleDecomposition (U ⊕ Y)}
  {S₂ : QTangleDecomposition (X ⊕ V)}

/-- The pieces of a component of two diagrams side by side in the stack of the two parts, each
beside straight strands. -/
def interchangePieces (A : QTangleDecomposition X) (B : QTangleDecomposition Y) (Ut : QTangleDecomposition U)
    (Ub : QTangleDecomposition V) : X ⊕ Y → List ((U ⊕ Y) ⊕ (X ⊕ V)) :=
  Sum.elim (extendedArc Ut A true (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (extendedArc Ub B false (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr))

variable (hUt : Ut.levels = []) (htop : Ut.top = A.top) (hUb : Ub.levels = [])
  (hbot : Ub.top = B.bottom) (h₁ : S₁.IsBeside Ut B) (h₂ : S₂.IsBeside A Ub)
include hUt htop hUb hbot h₁ h₂

/-- These pieces follow the links of the stack. -/
theorem linkage_interchangePieces :
    Linkage S₁ S₂ (Sum.elim A.closed B.closed) (interchangePieces A B Ut Ub) := by
  have hwA : (if true = true then A.top else A.bottom) = Ut.top := htop.symm
  have hwB : (if false = true then B.top else B.bottom) = Ub.top := hbot.symm
  have hUc : ∀ u, Ut.closed u = false := fun u => (eq_singleton_of_levels_eq_nil Ut hUt u).1
  have hVc : ∀ v, Ub.closed v = false := fun v => (eq_singleton_of_levels_eq_nil Ub hUb v).1
  have hUtb : Ut.bottom = A.top := (bottom_eq_top Ut hUt).trans htop
  have hl : Function.Injective (Sum.inl ∘ Sum.inl : U → (U ⊕ Y) ⊕ (X ⊕ V)) :=
    Sum.inl_injective.comp Sum.inl_injective
  have hr : Function.Injective (Sum.inr ∘ Sum.inr : V → (U ⊕ Y) ⊕ (X ⊕ V)) :=
    Sum.inr_injective.comp Sum.inr_injective
  have hsplit : ∀ {t} {x : X} {y : Y},
      t ∈ interchangePieces A B Ut Ub (.inl x) → t ∉ interchangePieces A B Ut Ub (.inr y) := by
    intro t x y ht ht'
    simp only [interchangePieces, Sum.elim_inl, Sum.elim_inr, mem_extendedArc] at ht ht'
    rcases ht with ⟨u, -, rfl⟩ | rfl | ⟨u, -, rfl⟩ <;> simp at ht'
  refine
    { joining := ⟨⟨?_, ?_, ?_⟩, ?_⟩
      ne_nil := ?_
      chain := ?_
      arc := ?_
      circle := ?_ }
  · rintro (x | y)
    · exact nodup_extendedArc Ut hUt A true hl (fun u x => by simp) x
    · exact nodup_extendedArc Ub hUb B false hr (fun v y => by simp) y
  · rintro (x | y) (x' | y') hne
    · exact disjoint_extendedArc Ut hUt A true hl (Sum.inr_injective.comp Sum.inl_injective)
        (fun u x => by simp) fun e => hne (congrArg _ e)
    · exact fun t ht ht' => hsplit ht ht'
    · exact fun t ht ht' => hsplit ht' ht
    · exact disjoint_extendedArc Ub hUb B false hr (Sum.inl_injective.comp Sum.inr_injective)
        (fun v y => by simp) fun e => hne (congrArg _ e)
  · rintro ((u | y) | (x | v))
    · obtain ⟨x, hx⟩ := exists_mem_extendedArc Ut hUt A true hwA _ _ u
      exact ⟨.inl x, hx⟩
    · exact ⟨.inr y, self_mem_extendedArc ..⟩
    · exact ⟨.inl x, self_mem_extendedArc ..⟩
    · obtain ⟨y, hy⟩ := exists_mem_extendedArc Ub hUb B false hwB _ _ v
      exact ⟨.inr y, hy⟩
  · rintro (x | y)
    · cases hx : A.closed x
      · refine Or.inr ⟨fun t ht => ?_, skeletonKinds_interval_or_circle _ _⟩
        simp only [interchangePieces, Sum.elim_inl, mem_extendedArc] at ht
        rcases ht with ⟨u, -, rfl⟩ | rfl | ⟨u, -, rfl⟩ <;>
          simp [skeletonKinds, h₁.closed, h₂.closed, hUc, hx]
      · exact Or.inl ⟨.inr (.inl x), extendedArc_of_closed Ut A true hx,
          by simp [skeletonKinds, h₂.closed, hx], by simp [skeletonKinds, hx]⟩
    · cases hy : B.closed y
      · refine Or.inr ⟨fun t ht => ?_, skeletonKinds_interval_or_circle _ _⟩
        simp only [interchangePieces, Sum.elim_inr, mem_extendedArc] at ht
        rcases ht with ⟨v, -, rfl⟩ | rfl | ⟨v, -, rfl⟩ <;>
          simp [skeletonKinds, h₁.closed, h₂.closed, hVc, hy]
      · exact Or.inl ⟨.inl (.inr y), extendedArc_of_closed Ub B false hy,
          by simp [skeletonKinds, h₁.closed, hy], by simp [skeletonKinds, hy]⟩
  · rintro (x | y) <;> simp [interchangePieces, extendedArc]
  · rintro (x | y)
    · refine isChain_extendedArc Ut A true (fun x u hu => ?_) (fun x u hu => ?_) x
      · obtain ⟨hx, hs, e⟩ := (entryStrand_eq_some Ut hUt A true).mp hu
        refine ⟨by simp [h₁.closed, hUc], by simp [h₂.closed, hx], (A.entryPlace x).2, ?_, ?_⟩
        · rw [h₁.exitPlace_left (hUc u), exitPlace_of_levels_eq_nil Ut hUt, e, hs]
          rfl
        · rw [h₂.entryPlace_left hx]
          exact Prod.ext hs rfl
      · obtain ⟨hx, hs, e⟩ := (exitStrand_eq_some Ut hUt A true).mp hu
        refine ⟨by simp [h₁.closed, hUc], by simp [h₂.closed, hx], (A.exitPlace x).2, ?_, ?_⟩
        · rw [h₂.exitPlace_left hx]
          exact Prod.ext hs rfl
        · rw [h₁.entryPlace_left (hUc u)]
          rw [exitPlace_of_levels_eq_nil Ut hUt, Prod.ext_iff] at e
          refine Prod.ext ?_ e.2
          simpa [hs] using e.1
    · refine isChain_extendedArc Ub B false (fun y v hv => ?_) (fun y v hv => ?_) y
      · obtain ⟨hy, hs, e⟩ := (entryStrand_eq_some Ub hUb B false).mp hv
        refine ⟨by simp [h₁.closed, hy], by simp [h₂.closed, hVc],
          (Level.signList A.top).length + (B.entryPlace y).2, ?_, ?_⟩
        · rw [h₂.exitPlace_right (hVc v), exitPlace_of_levels_eq_nil Ub hUb, e, hs]
          simp [shiftPlace]
        · rw [h₁.entryPlace_right hy]
          simp [shiftPlace, hs, hUtb]
      · obtain ⟨hy, hs, e⟩ := (exitStrand_eq_some Ub hUb B false).mp hv
        refine ⟨by simp [h₁.closed, hy], by simp [h₂.closed, hVc],
          (Level.signList A.top).length + (B.exitPlace y).2, ?_, ?_⟩
        · rw [h₁.exitPlace_right hy]
          simp [shiftPlace, hs, hUtb]
        · rw [h₂.entryPlace_right (hVc v)]
          rw [exitPlace_of_levels_eq_nil Ub hUb, Prod.ext_iff] at e
          have e1 : (Ub.entryPlace v).1 = true := by simpa [hs] using e.1
          simp [shiftPlace, e1, show (Ub.entryPlace v).2 = (B.exitPlace y).2 from e.2]
  · rintro (x | y) hv <;> simp only [Sum.elim_inl, Sum.elim_inr] at hv
    · refine ⟨head_extendedArc Ut hUt A true hwA hv (fun u e hs => ?_) (fun hs => ?_),
        getLast_extendedArc Ut hUt A true hwA hv (fun u e hs => ?_) (fun hs => ?_)⟩
      · exact ⟨by simp [h₁.closed, hUc],
          by rw [h₁.entryPlace_left (hUc u), e]; exact hs⟩
      · exact ⟨by simp [h₂.closed, hv], by rw [h₂.entryPlace_left hv]; exact hs⟩
      · exact ⟨by simp [h₁.closed, hUc], by rw [h₁.exitPlace_left (hUc u), e]; exact hs⟩
      · exact ⟨by simp [h₂.closed, hv], by rw [h₂.exitPlace_left hv]; exact hs⟩
    · refine ⟨head_extendedArc Ub hUb B false hwB hv (fun v e hs => ?_) (fun hs => ?_),
        getLast_extendedArc Ub hUb B false hwB hv (fun v e hs => ?_) (fun hs => ?_)⟩
      · exact ⟨by simp [h₂.closed, hVc],
          by rw [h₂.entryPlace_right (hVc v), e]; exact hs⟩
      · exact ⟨by simp [h₁.closed, hv], by rw [h₁.entryPlace_right hv]; exact hs⟩
      · exact ⟨by simp [h₂.closed, hVc], by rw [h₂.exitPlace_right (hVc v), e]; exact hs⟩
      · exact ⟨by simp [h₁.closed, hv], by rw [h₁.exitPlace_right hv]; exact hs⟩
  · rintro (x | y) hv <;> simp only [Sum.elim_inl, Sum.elim_inr] at hv
    · exact Or.inl ⟨.inr (.inl x), extendedArc_of_closed Ut A true hv,
        by simp [h₂.closed, hv]⟩
    · exact Or.inl ⟨.inl (.inr y), extendedArc_of_closed Ub B false hv,
        by simp [h₁.closed, hv]⟩

variable {W : Type} {E : QTangleDecomposition W} {c : W → List ((U ⊕ Y) ⊕ (X ⊕ V))}
  (hD : D.IsBeside A B) (hE : E.IsLinkedStack S₁ S₂ c)
include hD hE

/-- The stack of the parts beside straight strands has the components of the diagram. -/
theorem exists_isMatching_interchange : ∃ π : X ⊕ Y ≃ W, E.IsMatching D π ∧
    ∀ v, (skeletonKinds D.closed v).SameLegs (c (π v)) (interchangePieces A B Ut Ub v) := by
  have hwA : (if true = true then A.top else A.bottom) = Ut.top := htop.symm
  have hwB : (if false = true then B.top else B.bottom) = Ub.top := hbot.symm
  have hL := linkage_interchangePieces hUt htop hUb hbot h₁ h₂
  obtain ⟨π, hπ⟩ := hE.linkage.exists_equiv hL
  refine ⟨π, ⟨fun v => (hπ v).1.trans (congrFun hD.closed v).symm, fun v hv => ?_,
    fun v hv => ?_⟩, fun v => by simpa [hD.closed] using (hπ v).2⟩
  all_goals
    rw [hD.closed] at hv
    have hc : c (π v) = interchangePieces A B Ut Ub v := by
      simpa [skeletonKinds, hv, SiteKind.SameLegs] using (hπ v).2
  · rw [hE.entry _ ((hπ v).1.trans hv)]
    simp only [hc]
    rcases v with x | y <;> simp only [Sum.elim_inl, Sum.elim_inr] at hv
    · rw [hD.entryPlace_left hv]
      refine head_extendedArc Ut hUt A true hwA (Q := fun t =>
        Sum.elim S₁.entryPlace S₂.entryPlace t = A.entryPlace x) hv (fun u e _ => ?_) fun _ => ?_
      · simpa [h₁.entryPlace_left (eq_singleton_of_levels_eq_nil Ut hUt u).1] using e
      · simpa using h₂.entryPlace_left hv
    · rw [hD.entryPlace_right hv]
      refine head_extendedArc Ub hUb B false hwB (Q := fun t =>
        Sum.elim S₁.entryPlace S₂.entryPlace t = shiftPlace A (B.entryPlace y)) hv
        (fun v e _ => ?_) fun hs => ?_
      · simp [h₂.entryPlace_right (eq_singleton_of_levels_eq_nil Ub hUb v).1, e]
      · simp [h₁.entryPlace_right hv, shiftPlace, hs, htop]
  · rw [hE.exit _ ((hπ v).1.trans hv)]
    simp only [hc]
    rcases v with x | y <;> simp only [Sum.elim_inl, Sum.elim_inr] at hv
    · rw [hD.exitPlace_left hv]
      refine getLast_extendedArc Ut hUt A true hwA (Q := fun t =>
        Sum.elim S₁.exitPlace S₂.exitPlace t = A.exitPlace x) hv (fun u e _ => ?_) fun _ => ?_
      · simpa [h₁.exitPlace_left (eq_singleton_of_levels_eq_nil Ut hUt u).1] using e
      · simpa using h₂.exitPlace_left hv
    · rw [hD.exitPlace_right hv]
      refine getLast_extendedArc Ub hUb B false hwB (Q := fun t =>
        Sum.elim S₁.exitPlace S₂.exitPlace t = shiftPlace A (B.exitPlace y)) hv
        (fun v e _ => ?_) fun hs => ?_
      · simp [h₂.exitPlace_right (eq_singleton_of_levels_eq_nil Ub hUb v).1, e]
      · simp [h₁.exitPlace_right hv, shiftPlace, hs, htop]

variable [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **Sliding past one another**: a diagram beside another has the value of the second beside
straight strands, above the first beside straight strands. -/
theorem IsBeside.sameValue_interchange : SameValue Φ E D := by
  classical
  let : BEq ((U ⊕ Y) ⊕ (X ⊕ V)) := instBEqOfDecidableEq
  obtain ⟨π, hm, hlegs⟩ := exists_isMatching_interchange hUt htop hUb hbot h₁ h₂ hD hE
  have ht : E.top = D.top := by rw [hE.top, h₁.top, htop, hD.top]
  have hb : E.bottom = D.bottom := by
    rw [hE.bottom, h₂.bottom, bottom_eq_top Ub hUb, hbot, hD.bottom]
  refine ⟨ht, hb, π, hm, fun d => ?_⟩
  set c₀ := interchangePieces A B Ut Ub with hc₀
  have hL := linkage_interchangePieces hUt htop hUb hbot h₁ h₂
  have hj : IsJoining (skeletonKinds fun _ : (U ⊕ Y) ⊕ (X ⊕ V) => false)
      (skeletonKinds D.closed) c₀ :=
    ⟨hL.joining.toIsCutting, fun v => Or.inr ⟨fun _ _ => rfl,
      skeletonKinds_interval_or_circle D.closed v⟩⟩
  have hj' : IsJoining (skeletonKinds fun _ : (U ⊕ Y) ⊕ (X ⊕ V) => false)
      (skeletonKinds D.closed) fun v => c (π v) := by
    refine ⟨⟨fun v => hE.joining.toIsCutting.nodup _, fun v w hne =>
      hE.joining.toIsCutting.disjoint _ _ (π.injective.ne hne), fun t => ?_⟩,
      fun v => Or.inr ⟨fun _ _ => rfl, skeletonKinds_interval_or_circle D.closed v⟩⟩
    obtain ⟨w, hw⟩ := hE.joining.toIsCutting.cover t
    exact ⟨π.symm w, by simpa using hw⟩
  choose own hown using hj.toIsCutting.cover
  have hown' : ∀ {v t}, t ∈ c₀ v → own t = v := fun {v t} ht => by
    by_contra hne
    exact hj.toIsCutting.disjoint _ _ hne (hown t) ht
  let p : (U ⊕ Y) ⊕ (X ⊕ V) → (X ⊕ Y) × ℕ := fun t => (own t, (c₀ (own t)).idxOf t)
  have hp : Function.Injective p := by
    intro s t hst
    simp only [p, Prod.mk.injEq] at hst
    rw [← hst.1] at hst
    exact (List.idxOf_inj (hown s)).mp hst.2
  have hord : ∀ v, ∃ l, (skeletonKinds D.closed v).SameLegs (c₀ v) l ∧
      l.Pairwise fun s t => (p s).2 < (p t).2 := fun v => by
    refine ⟨c₀ v, SiteKind.SameLegs.refl _ _,
      List.pairwise_iff_getElem.mpr fun i k hi hk hik => ?_⟩
    simp only [p, hown' (List.getElem_mem hi), hown' (List.getElem_mem hk),
      (hj.toIsCutting.nodup v).idxOf_getElem]
    exact hik
  let e : X ⊕ Y → (U ⊕ Y) ⊕ (X ⊕ V) := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
  let e' : (U ⊕ Y) ⊕ (X ⊕ V) → Option (X ⊕ Y) :=
    Sum.elim (Sum.elim (fun _ => none) (some ∘ Sum.inr)) (Sum.elim (some ∘ Sum.inl) fun _ => none)
  have he : ∀ t v, e' t = some v ↔ e v = t := by
    rintro ((u | y) | (x | v)) (x' | y') <;> simp [e, e', eq_comm]
  have hp_e : (fun v => p (e v)) = fun v => (v, (c₀ v).idxOf (e v)) := funext fun v => by
    have : own (e v) = v := hown' (by rcases v with x | y <;> exact self_mem_extendedArc ..)
    simp [p, this]
  have hvalue : pull R (Sum.elim some fun _ => none) (S₁.withNu Φ S₁.numMinima) *
      pull R (Sum.elim (fun _ => none) some) (S₂.withNu Φ S₂.numMinima) =
        pull R e' (D.withNu Φ D.numMinima) := by
    rw [h₁.numMinima_eq, h₂.numMinima_eq, hD.numMinima_eq, h₁.withNu_eq, h₂.withNu_eq,
      hD.withNu_eq, withNu_of_levels_eq_nil Ut hUt, withNu_of_levels_eq_nil Ub hUb, map_one,
      map_one, one_mul, mul_one, map_mul, CompletedChordAlgebra.pull_pull,
      CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull,
      CompletedChordAlgebra.pull_pull]
    refine (CompletedChordAlgebra.commute_pull_pull_of_disjoint R _ _ ?_ _ _).eq.trans ?_
    · rintro ((u | y) | (x | v)) <;> simp
    · refine congrArg₂ (· * ·) ?_ ?_ <;>
        refine DFunLike.congr_fun (congrArg (pull R) (funext ?_)) _ <;>
        rintro ((u | y) | (x | v)) <;> rfl
  rw [integral, integral,
    hE.toIsStack.completedChordsToJacobi_withNu Φ S₁.numMinima S₂.numMinima E.numMinima
      hE.toIsStack.numMinima_eq d,
    TangleSpace.join_join R hE.toIsStack.isJoining hm.isJoining hj' (fun v => by simp),
    joinSpace_congr hj' hj (fun v => (hlegs v).symm), hvalue,
    ← completedChordsToJacobi_glue hp hj (fun v t ht => hown' ht) hord,
    CompletedChordAlgebra.glue_pull_of_injective he hp, hp_e,
    CompletedChordAlgebra.glue_self]

end QTangleDecomposition

end FiniteTypeFoundations

end
