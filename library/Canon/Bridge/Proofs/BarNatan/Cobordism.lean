/-
The cobordisms between smoothings without ends, in the two parts of the library.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.CompId
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Amalgamation
import Canon.Other.Proofs.LinkHomology.BarNatan.StateSum
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted

/-!
# Cobordisms between smoothings without ends, in both forms

An abstract cobordism between smoothings without ends is recorded in `BarNatan.Cobordism` by the
partition of its boundary circles, the genus of every class and the genera of the closed
components, and in `Canon.BarNatan.Cobordism` by the multiset of its components, each a set of
boundary circles with its Euler characteristic and its dots.  This file reads a cobordism of the
first kind as one of the second kind without dots.

## Main results

* `BarNatan.otherCob_injective`, `BarNatan.exists_otherCob_eq`: this is a bijection onto the
  cobordisms without dots.
* `BarNatan.otherCob_id`, `BarNatan.otherCob_comp`: it respects products and stacking.
-/

namespace BarNatan

open Canon.BarNatan (ComponentData Atom amalgamate IsSeparated)

/-- A smoothing without ends, as the smoothing with the same closed circles. -/
abbrev otherSmoothing (O : Smoothing 0) : Canon.BarNatan.Smoothing 0 :=
  Canon.BarNatan.Smoothing.ofCircles O.Loop

variable {O O' O'' : Smoothing 0}

/-- The ports of a cobordism between smoothings without ends, as the circles of its boundary. -/
def portAtom (O O' : Smoothing 0) :
    Port O O' ≃ Atom (otherSmoothing O) (otherSmoothing O') where
  toFun := Sum.elim (fun i => i.elim0) (Sum.elim Sum.inl fun l => Sum.inr (Sum.inl l))
  invFun := Sum.elim (fun l => Sum.inr (Sum.inl l))
    (Sum.elim (fun l => Sum.inr (Sum.inr l)) fun i => i.elim0)
  left_inv := by
    rintro (i | l | l)
    · exact i.elim0
    · rfl
    · rfl
  right_inv := by
    rintro (l | l | i)
    · rfl
    · rfl
    · exact i.elim0

/-- A connected surface without dots of genus `g` whose boundary circles are the labels in
`s`. -/
def surfacePiece {A : Type} (s : Finset A) (g : ℕ) : ComponentData A :=
  ⟨s, 2 - 2 * (g : ℤ) - s.card, 0⟩

theorem genus_surfacePiece {A : Type} (s : Finset A) (g : ℕ) :
    (surfacePiece s g).genus = g :=
  ComponentData.genus_eq rfl

/-- Without ends the circles on a set of ports are the ports in it. -/
theorem circleCount_eq_card (O O' : Smoothing 0) (K : Finset (Port O O')) :
    circleCount O O' K = K.card := by
  unfold circleCount
  rw [show (Finset.univ.filter fun i : Fin 0 => Sum.inl i ∈ K) = ∅ from Subsingleton.elim _ _,
    Finset.image_empty, Finset.card_empty, zero_add]
  refine Finset.card_bij (fun l _ => Sum.inr l) (fun l hl => (Finset.mem_filter.1 hl).2)
    (fun _ _ _ _ h => Sum.inr_injective h) ?_
  rintro (i | l) h
  · exact i.elim0
  · exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- Without ends no port is a boundary point. -/
theorem pointCount_eq_zero {α : Type} [DecidableEq α] (K : Finset (Fin 0 ⊕ α)) :
    pointCount K = 0 := by
  unfold pointCount
  rw [Finset.card_eq_zero]
  exact Subsingleton.elim _ _

namespace Cobordism

variable (C : Cobordism O O')

/-- The component of a cobordism through a class of ports, in the other form. -/
def otherPiece (K : Finset (Port O O')) :
    ComponentData (Atom (otherSmoothing O) (otherSmoothing O')) :=
  surfacePiece (K.image (portAtom O O')) (K.sup C.genus)

/-- The components with boundary, in the other form. -/
def otherOpen : Multiset (ComponentData (Atom (otherSmoothing O) (otherSmoothing O'))) :=
  (Finset.univ.image C.cls).val.map C.otherPiece

/-- The components without boundary, in the other form. -/
def otherClosed : Multiset (ComponentData (Atom (otherSmoothing O) (otherSmoothing O'))) :=
  C.closed.map (surfacePiece ∅)

theorem mem_otherOpen {p : ComponentData (Atom (otherSmoothing O) (otherSmoothing O'))} :
    p ∈ C.otherOpen ↔ ∃ x, p = C.otherPiece (C.cls x) := by
  simp only [otherOpen, Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨K, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩

theorem mem_otherPiece_cls (x : Port O O')
    (a : Atom (otherSmoothing O) (otherSmoothing O')) :
    a ∈ (C.otherPiece (C.cls x)).boundary ↔ C.rel.r x ((portAtom O O').symm a) := by
  rw [show (C.otherPiece (C.cls x)).boundary = (C.cls x).image (portAtom O O') from rfl,
    Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact C.mem_cls.1 hy
  · intro h
    exact ⟨_, C.mem_cls.2 h, Equiv.apply_symm_apply _ _⟩

theorem countP_otherOpen (a : Atom (otherSmoothing O) (otherSmoothing O')) :
    C.otherOpen.countP (fun p => a ∈ p.boundary) = 1 := by
  classical
  rw [otherOpen, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one]
  refine ⟨C.cls ((portAtom O O').symm a), Finset.ext fun K => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact C.cls_eq_of_rel ((C.mem_otherPiece_cls x a).1 h)
  · rintro rfl
    exact ⟨⟨_, rfl⟩, (C.mem_otherPiece_cls _ a).2 (C.rel.refl _)⟩

theorem otherOpen_nonempty : ∀ p ∈ C.otherOpen, p.boundary.Nonempty := by
  intro p hp
  obtain ⟨x, rfl⟩ := C.mem_otherOpen.1 hp
  exact ⟨portAtom O O' x, (C.mem_otherPiece_cls _ _).2 (by
    rw [Equiv.symm_apply_apply])⟩

theorem countP_otherClosed (a : Atom (otherSmoothing O) (otherSmoothing O')) :
    C.otherClosed.countP (fun p => a ∈ p.boundary) = 0 := by
  rw [Multiset.countP_eq_zero]
  intro p hp
  obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hp
  exact Finset.notMem_empty a

theorem degree_otherPiece_cls (x : Port O O') :
    (C.otherPiece (C.cls x)).degree = C.weight x := by
  simp only [otherPiece, surfacePiece, weight, partWeight, circleCount_eq_card, pointCount_eq_zero,
    Finset.card_image_of_injective _ (portAtom O O').injective, sup_genus_cls]
  simp

end Cobordism

open Cobordism in
/-- A cobordism between smoothings without ends as a multiset of components without dots. -/
def otherCob (C : Cobordism O O') :
    Canon.BarNatan.Cobordism (otherSmoothing O) (otherSmoothing O') where
  components := C.otherOpen + C.otherClosed
  countP_eq_one a := by
    rw [Multiset.countP_add, C.countP_otherOpen a, C.countP_otherClosed a]
  isSurface p hp := by
    rw [Canon.BarNatan.ComponentData.isSurface_zero_iff]
    rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 h
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

theorem otherCob_components (C : Cobordism O O') :
    (otherCob C).components = C.otherOpen + C.otherClosed :=
  rfl

theorem isUndotted_otherCob (C : Cobordism O O') : (otherCob C).IsUndotted := by
  intro p hp
  rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 h <;> rfl

theorem filter_nonempty_otherCob (C : Cobordism O O') :
    (otherCob C).components.filter (fun p => p.boundary.Nonempty) = C.otherOpen := by
  rw [otherCob_components, Multiset.filter_add,
    Multiset.filter_eq_self.2 C.otherOpen_nonempty, Multiset.filter_eq_nil.2, add_zero]
  intro p hp
  obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hp
  exact Finset.not_nonempty_empty

theorem filter_empty_otherCob (C : Cobordism O O') :
    (otherCob C).components.filter (fun p => ¬p.boundary.Nonempty) = C.otherClosed := by
  rw [otherCob_components, Multiset.filter_add, Multiset.filter_eq_nil.2, zero_add,
    Multiset.filter_eq_self.2]
  · intro p hp
    obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hp
    exact Finset.not_nonempty_empty
  · exact fun p hp => not_not.2 (C.otherOpen_nonempty p hp)

/-- Different cobordisms have different components. -/
theorem otherCob_injective : Function.Injective (otherCob (O := O) (O' := O')) := by
  intro C D h
  have ho : C.otherOpen = D.otherOpen := by
    rw [← filter_nonempty_otherCob, ← filter_nonempty_otherCob, h]
  have hp : ∀ x, C.otherPiece (C.cls x) = D.otherPiece (D.cls x) := by
    intro x
    obtain ⟨y, hy⟩ := D.mem_otherOpen.1 (ho ▸ C.mem_otherOpen.2 ⟨x, rfl⟩)
    have hx : portAtom O O' x ∈ (D.otherPiece (D.cls y)).boundary := by
      rw [← hy, C.mem_otherPiece_cls, Equiv.symm_apply_apply]
    rw [D.mem_otherPiece_cls, Equiv.symm_apply_apply] at hx
    rw [hy, D.cls_eq_of_rel hx]
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
  · have := congrArg (fun p => portAtom O O' y ∈ p.boundary) (hp x)
    simpa only [Cobordism.mem_otherPiece_cls, Equiv.symm_apply_apply, eq_iff_iff] using this
  · have := congrArg ComponentData.genus (hp x)
    simpa only [Cobordism.otherPiece, genus_surfacePiece, Cobordism.sup_genus_cls] using this
  · have hc : C.otherClosed = D.otherClosed := by
      rw [← filter_empty_otherCob, ← filter_empty_otherCob, h]
    refine Multiset.map_injective (fun g g' e => ?_) hc
    have := congrArg ComponentData.genus e
    rwa [genus_surfacePiece, genus_surfacePiece] at this

/-- Every cobordism without dots between smoothings without ends comes from a cobordism. -/
theorem exists_otherCob_eq (f : Canon.BarNatan.Cobordism (otherSmoothing O) (otherSmoothing O'))
    (hf : f.IsUndotted) : ∃ C : Cobordism O O', otherCob C = f := by
  classical
  have hex : ∀ x : Port O O', ∃ p ∈ f.components, portAtom O O' x ∈ p.boundary := fun x =>
    Multiset.countP_pos.1 (by rw [f.countP_eq_one]; exact Nat.one_pos)
  choose c hc hxc using hex
  let C : Cobordism O O' :=
    { rel := Setoid.ker c
      decRel := Classical.decRel _
      rel_pair := fun i => i.elim0
      rel_pair' := fun i => i.elim0
      genus := fun x => (c x).genus
      genus_congr := fun x y h => congrArg ComponentData.genus (show c x = c y from h)
      closed := (f.components.filter fun p => ¬p.boundary.Nonempty).map ComponentData.genus }
  have hp : ∀ p ∈ f.components, surfacePiece p.boundary p.genus = p := by
    intro p h
    obtain ⟨g, hg⟩ := (Canon.BarNatan.ComponentData.isSurface_zero_iff p).1 (f.isSurface p h)
    refine ComponentData.ext rfl ?_ (hf p h).symm
    rw [ComponentData.genus_eq hg]
    exact hg.symm
  have hbd : ∀ x, (C.cls x).image (portAtom O O') = (c x).boundary := by
    intro x
    ext a
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show c x = c y from C.mem_cls.1 hy]
      exact hxc y
    · intro ha
      refine ⟨(portAtom O O').symm a, C.mem_cls.2 ?_, Equiv.apply_symm_apply _ _⟩
      change c x = c ((portAtom O O').symm a)
      exact f.isSeparated.eq_of_mem (hc x) (hc _) ha (by simpa using hxc ((portAtom O O').symm a))
  have hopen : C.otherOpen = f.components.filter fun p => p.boundary.Nonempty := by
    refine Canon.BarNatan.eq_of_forall_mem C.countP_otherOpen (fun a => ?_) C.otherOpen_nonempty
      (fun p h => (Multiset.mem_filter.1 h).2) fun p h => ?_
    · rw [Multiset.countP_filter, ← f.countP_eq_one a]
      exact Multiset.countP_congr rfl fun p _ => by
        simpa using fun ha : a ∈ p.boundary => ⟨a, ha⟩
    · obtain ⟨x, rfl⟩ := C.mem_otherOpen.1 h
      have hg : (C.cls x).sup C.genus = (c x).genus := C.sup_genus_cls x
      have he : C.otherPiece (C.cls x) = c x := by
        rw [← hp _ (hc x), Cobordism.otherPiece, hbd, hg]
      rw [he]
      exact Multiset.mem_filter.2 ⟨hc x, _, hxc x⟩
  refine ⟨C, Canon.BarNatan.Cobordism.ext ?_⟩
  rw [otherCob_components, hopen, Cobordism.otherClosed]
  conv_rhs => rw [← Multiset.filter_add_not (fun p => p.boundary.Nonempty) f.components]
  congr 1
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (f.components.filter fun p => ¬p.boundary.Nonempty)]
  refine Multiset.map_congr rfl fun p h => ?_
  obtain ⟨h₁, h₂⟩ := Multiset.mem_filter.1 h
  rw [Function.comp_apply, ← Finset.not_nonempty_iff_eq_empty.1 h₂]
  exact hp p h₁

/-- The product cobordism keeps its components. -/
theorem otherCob_id (O : Smoothing 0) :
    otherCob (Cobordism.id O) = Canon.BarNatan.Cobordism.id (otherSmoothing O) := by
  refine Canon.BarNatan.Cobordism.ext ?_
  rw [otherCob_components, Canon.BarNatan.Cobordism.id_components, Cobordism.otherClosed,
    show (Cobordism.id O).closed = 0 from rfl, Multiset.map_zero, add_zero]
  refine Canon.BarNatan.eq_of_forall_mem (Cobordism.countP_otherOpen _)
    Canon.BarNatan.Cobordism.countP_idComponents (Cobordism.otherOpen_nonempty _) ?_ ?_
  · intro p hp
    rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact x.elim0
  intro p hp
  obtain ⟨x, rfl⟩ := (Cobordism.id O).mem_otherOpen.1 hp
  obtain ⟨l, hl⟩ : ∃ l : O.Loop, (Cobordism.id O).cls x =
      {Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} := by
    rcases x with i | l | l
    · exact i.elim0
    all_goals
      refine ⟨l, Finset.ext fun y => ?_⟩
      rw [Cobordism.mem_cls]
      change Cobordism.idLabel O _ = Cobordism.idLabel O y ↔ _
      rcases y with i | m | m
      · exact i.elim0
      all_goals simp [Cobordism.idLabel, eq_comm]
  refine Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨l, Finset.mem_univ _, ?_⟩))
  refine ComponentData.ext ?_ ?_ rfl
  · rw [show ((Cobordism.id O).otherPiece ((Cobordism.id O).cls x)).boundary =
      ((Cobordism.id O).cls x).image (portAtom O O) from rfl, hl]
    simp [Canon.BarNatan.Cobordism.cylinder, portAtom]
  · rw [Cobordism.degree_otherPiece_cls, Cobordism.weight_id]
    rfl

section Gluing

variable {A : Type*} [DecidableEq A]

/-- A piece without boundary stays a component of its own. -/
theorem amalgamate_add_of_empty {E : Multiset (ComponentData A)}
    (X : Multiset (ComponentData A)) (hE : ∀ p ∈ E, ¬p.boundary.Nonempty) :
    amalgamate (E + X) = E + amalgamate X := by
  induction E using Multiset.induction with
  | empty => rw [zero_add, zero_add]
  | cons p E ih =>
    have hm : ∀ q, ¬Canon.BarNatan.ComponentData.Meets p q := fun q h =>
      let ⟨a, ha, _⟩ := Canon.BarNatan.ComponentData.meets_iff.1 h
      hE p (Multiset.mem_cons_self _ _) ⟨a, ha⟩
    rw [Multiset.cons_add, Multiset.cons_add, amalgamate, Multiset.foldr_cons, ← amalgamate,
      ih fun q hq => hE q (Multiset.mem_cons_of_mem hq), Canon.BarNatan.insertComponent,
      Multiset.filter_eq_nil.2 fun q _ => hm q, Multiset.filter_eq_self.2 fun q _ => hm q,
      Multiset.sum_zero, add_zero]

end Gluing

namespace Cobordism

/-- The ports of a stack, as the circles of the stack. -/
def midAtom (O O' O'' : Smoothing 0) :
    Mid O O' O'' ≃ O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)) where
  toFun := Sum.elim (fun i => i.elim0) (Sum.elim Sum.inl
    (Sum.elim (fun l => Sum.inr (Sum.inl l)) fun l => Sum.inr (Sum.inr (Sum.inl l))))
  invFun := Sum.elim (fun l => Sum.inr (Sum.inl l))
    (Sum.elim (fun l => Sum.inr (Sum.inr (Sum.inl l)))
      (Sum.elim (fun l => Sum.inr (Sum.inr (Sum.inr l))) fun i => i.elim0))
  left_inv := by
    rintro (i | l | l | l)
    · exact i.elim0
    all_goals rfl
  right_inv := by
    rintro (l | l | l | i)
    iterate 3 rfl
    exact i.elim0

/-- The circles of a lower cobordism among the circles of a stack. -/
abbrev lowAtom (O O' O'' : Smoothing 0) :
    Atom (otherSmoothing O) (otherSmoothing O') → O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)) :=
  Canon.BarNatan.Cobordism.lowerIncl (S := otherSmoothing O) (T := otherSmoothing O')
    (U := otherSmoothing O'')

/-- The circles of an upper cobordism among the circles of a stack. -/
abbrev upAtom (O O' O'' : Smoothing 0) :
    Atom (otherSmoothing O') (otherSmoothing O'') → O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)) :=
  Canon.BarNatan.Cobordism.upperIncl (S := otherSmoothing O) (T := otherSmoothing O')
    (U := otherSmoothing O'')

/-- The outer circles among the circles of a stack. -/
abbrev outAtom (O O' O'' : Smoothing 0) :
    Atom (otherSmoothing O) (otherSmoothing O'') → O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)) :=
  Canon.BarNatan.Cobordism.outerIncl (S := otherSmoothing O) (T := otherSmoothing O')
    (U := otherSmoothing O'')

theorem lowerIncl_portAtom (p : Port O O') :
    lowAtom O O' O'' (portAtom O O' p) =
      midAtom O O' O'' (lowPort O'' p) := by
  rcases p with i | l | l
  · exact i.elim0
  all_goals rfl

theorem upperIncl_portAtom (p : Port O' O'') :
    upAtom O O' O'' (portAtom O' O'' p) =
      midAtom O O' O'' (upPort O p) := by
  rcases p with i | l | l
  · exact i.elim0
  all_goals rfl

theorem outerIncl_portAtom (p : Port O O'') :
    outAtom O O' O'' (portAtom O O'' p) =
      midAtom O O' O'' (keepPort O' p) := by
  rcases p with i | l | l
  · exact i.elim0
  all_goals rfl

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The pieces with boundary of two stacked cobordisms. -/
def stackPieces : Multiset (ComponentData (O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)))) :=
  C.otherOpen.map (ComponentData.map (lowAtom O O' O'')) +
    C'.otherOpen.map (ComponentData.map (upAtom O O' O''))

/-- The glued component on a class of ports of the stack, with its weight as degree. -/
def gluedPiece (K : Finset (Mid O O' O'')) :
    ComponentData (O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0))) :=
  ⟨K.image (midAtom O O' O''), C.glueWeight C' K, 0⟩

theorem mem_stackPieces
    {p : ComponentData (O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)))} :
    p ∈ stackPieces C C' ↔
      (∃ x, p = (C.otherPiece (C.cls x)).map (lowAtom O O' O'')) ∨
        ∃ x, p = (C'.otherPiece (C'.cls x)).map (upAtom O O' O'') := by
  rw [stackPieces, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := C.mem_otherOpen.1 hq
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, C.mem_otherOpen.2 ⟨x, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := C'.mem_otherOpen.1 hq
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, C'.mem_otherOpen.2 ⟨x, rfl⟩, rfl⟩

theorem mem_map_lowerIncl_iff {x : Port O O'} {z : Mid O O' O''} :
    midAtom O O' O'' z ∈
        ((C.otherPiece (C.cls x)).map (lowAtom O O' O'')).boundary ↔
      ∃ p, C.rel.r x p ∧ lowPort O'' p = z := by
  simp only [otherPiece, surfacePiece, Canon.BarNatan.ComponentData.map_boundary,
    Finset.image_image, Finset.mem_image, Function.comp_apply, mem_cls, lowerIncl_portAtom,
    EmbeddingLike.apply_eq_iff_eq]

theorem mem_map_upperIncl_iff {x : Port O' O''} {z : Mid O O' O''} :
    midAtom O O' O'' z ∈
        ((C'.otherPiece (C'.cls x)).map (upAtom O O' O'')).boundary ↔
      ∃ p, C'.rel.r x p ∧ upPort O p = z := by
  simp only [otherPiece, surfacePiece, Canon.BarNatan.ComponentData.map_boundary,
    Finset.image_image, Finset.mem_image, Function.comp_apply, mem_cls, upperIncl_portAtom,
    EmbeddingLike.apply_eq_iff_eq]

theorem stackPieces_nonempty : ∀ p ∈ stackPieces C C', p.boundary.Nonempty := by
  intro p hp
  rcases (mem_stackPieces C C').1 hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨_, (mem_map_lowerIncl_iff C (z := lowPort O'' x)).2 ⟨x, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_map_upperIncl_iff C' (z := upPort O x)).2 ⟨x, C'.rel.refl _, rfl⟩⟩

theorem exists_stackPiece_mem (z : Mid O O' O'') :
    ∃ p ∈ stackPieces C C', midAtom O O' O'' z ∈ p.boundary := by
  rcases z with i | l | l | l
  · exact i.elim0
  · exact ⟨_, (mem_stackPieces C C').2 (.inl ⟨Sum.inr (Sum.inl l), rfl⟩),
      (mem_map_lowerIncl_iff C).2 ⟨_, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_stackPieces C C').2 (.inl ⟨Sum.inr (Sum.inr l), rfl⟩),
      (mem_map_lowerIncl_iff C).2 ⟨_, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_stackPieces C C').2 (.inr ⟨Sum.inr (Sum.inr l), rfl⟩),
      (mem_map_upperIncl_iff C').2 ⟨_, C'.rel.refl _, rfl⟩⟩

/-- The pieces of a stack lie in one class of ports each. -/
theorem glue_of_mem_stackPiece {p : ComponentData (O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)))}
    (hp : p ∈ stackPieces C C') {z w : Mid O O' O''}
    (hz : midAtom O O' O'' z ∈ p.boundary) (hw : midAtom O O' O'' w ∈ p.boundary) :
    (C.glue C').r z w := by
  rcases (mem_stackPieces C C').1 hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_map_lowerIncl_iff C).1 hz
    obtain ⟨b, hb, rfl⟩ := (mem_map_lowerIncl_iff C).1 hw
    exact glue_lowPort C C' (C.rel.trans (C.rel.symm ha) hb)
  · obtain ⟨a, ha, rfl⟩ := (mem_map_upperIncl_iff C').1 hz
    obtain ⟨b, hb, rfl⟩ := (mem_map_upperIncl_iff C').1 hw
    exact glue_upPort C C' (C'.rel.trans (C'.rel.symm ha) hb)

/-- A glued component contains the whole class of each of its ports. -/
theorem mem_of_glue {Q : ComponentData (O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0)))}
    (hQ : Q ∈ amalgamate (stackPieces C C')) {z w : Mid O O' O''} (h : (C.glue C').r z w) :
    midAtom O O' O'' z ∈ Q.boundary ↔ midAtom O O' O'' w ∈ Q.boundary := by
  induction h with
  | rel z w h =>
    rcases h with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · obtain rfl := eq_lowPort_of_mem_asLow hp
      obtain rfl := eq_lowPort_of_mem_asLow hq
      have hm := (mem_stackPieces C C').2 (.inl ⟨p, rfl⟩)
      have hp' := (mem_map_lowerIncl_iff C (z := lowPort O'' p)).2 ⟨p, C.rel.refl _, rfl⟩
      have hq' := (mem_map_lowerIncl_iff C (x := p) (z := lowPort O'' q)).2 ⟨q, hpq, rfl⟩
      exact ⟨fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hp' hq' h,
        fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hq' hp' h⟩
    · obtain rfl := eq_upPort_of_mem_asUp hp
      obtain rfl := eq_upPort_of_mem_asUp hq
      have hm := (mem_stackPieces C C').2 (.inr ⟨p, rfl⟩)
      have hp' := (mem_map_upperIncl_iff C' (z := upPort O p)).2 ⟨p, C'.rel.refl _, rfl⟩
      have hq' := (mem_map_upperIncl_iff C' (x := p) (z := upPort O q)).2 ⟨q, hpq, rfl⟩
      exact ⟨fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hp' hq' h,
        fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hq' hp' h⟩
  | refl z => exact Iff.rfl
  | symm z w _ ih => exact ih.symm
  | trans z w v _ _ ih ih' => exact ih.trans ih'

/-- The glued components of two stacked cobordisms are the classes of ports of the stack, with
their weights. -/
theorem amalgamate_stackPieces :
    amalgamate (stackPieces C C') =
      (Finset.univ.image (C.glueCls C')).val.map (gluedPiece C C') := by
  classical
  refine Canon.BarNatan.eq_of_forall_mem (fun a => ?_) (fun a => ?_)
    (fun p hp => Canon.BarNatan.nonempty_of_mem_amalgamate (stackPieces_nonempty C C') hp) ?_ ?_
  · obtain ⟨z, rfl⟩ := (midAtom O O' O'').surjective a
    exact Canon.BarNatan.countP_amalgamate (exists_stackPiece_mem C C' z)
  · obtain ⟨z, rfl⟩ := (midAtom O O' O'').surjective a
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
    refine ⟨C.glueCls C' z, Finset.ext fun K => ?_⟩
    simp only [gluedPiece, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      exact (C.glueCls_eq_iff C').2 ((C.mem_glueCls C').1 h)
    · rintro rfl
      exact ⟨⟨z, rfl⟩, (C.mem_glueCls C').2 ((C.glue C').refl _)⟩
  · intro p hp
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨_, Finset.mem_image_of_mem _ ((C.mem_glueCls C').2 ((C.glue C').refl z))⟩
  intro Q hQ
  obtain ⟨a, ha⟩ := Canon.BarNatan.nonempty_of_mem_amalgamate (stackPieces_nonempty C C') hQ
  obtain ⟨z, rfl⟩ := (midAtom O O' O'').surjective a
  set K := C.glueCls C' z with hK
  have hmem : ∀ w, midAtom O O' O'' w ∈ Q.boundary ↔ w ∈ K := by
    intro w
    rw [hK, mem_glueCls]
    refine ⟨fun hw => ?_, fun hw => (mem_of_glue C C' hQ hw).1 ha⟩
    refine (C.glueCls_eq_iff C').1 (Finset.ext fun v => ?_)
    have := Canon.BarNatan.label_eq_of_mem_amalgamate
      (fun b => decide (v ∈ C.glueCls C' ((midAtom O O' O'').symm b))) (fun p hp b hb b' hb' => ?_)
      hQ ha hw
    · simpa using this
    · obtain ⟨u, rfl⟩ := (midAtom O O' O'').surjective b
      obtain ⟨u', rfl⟩ := (midAtom O O' O'').surjective b'
      simp only [Equiv.symm_apply_apply,
        (C.glueCls_eq_iff C').2 (glue_of_mem_stackPiece C C' hp hb hb')]
  have hlow : ∀ x : Port O O', ComponentData.Meets
      ((C.otherPiece (C.cls x)).map (lowAtom O O' O'')) Q ↔
      lowPort O'' x ∈ K := by
    intro x
    rw [Canon.BarNatan.ComponentData.meets_iff]
    constructor
    · rintro ⟨b, hb, hbQ⟩
      obtain ⟨w, rfl⟩ := (midAtom O O' O'').surjective b
      obtain ⟨p, hp, rfl⟩ := (mem_map_lowerIncl_iff C).1 hb
      have h := (hmem _).1 hbQ
      rw [hK] at h ⊢
      exact lowPort_mem_glueCls C C' z h (C.rel.symm hp)
    · intro h
      exact ⟨_, (mem_map_lowerIncl_iff C).2 ⟨x, C.rel.refl _, rfl⟩, (hmem _).2 h⟩
  have hup : ∀ x : Port O' O'', ComponentData.Meets
      ((C'.otherPiece (C'.cls x)).map (upAtom O O' O'')) Q ↔
      upPort O x ∈ K := by
    intro x
    rw [Canon.BarNatan.ComponentData.meets_iff]
    constructor
    · rintro ⟨b, hb, hbQ⟩
      obtain ⟨w, rfl⟩ := (midAtom O O' O'').surjective b
      obtain ⟨p, hp, rfl⟩ := (mem_map_upperIncl_iff C').1 hb
      have h := (hmem _).1 hbQ
      rw [hK] at h ⊢
      exact upPort_mem_glueCls C C' z h (C'.rel.symm hp)
    · intro h
      exact ⟨_, (mem_map_upperIncl_iff C').2 ⟨x, C'.rel.refl _, rfl⟩, (hmem _).2 h⟩
  have hset : ∀ {α : Type} [DecidableEq α] [Fintype α] (cls : α → Finset α) (P : Finset α → Prop)
      [DecidablePred P] (R : α → Prop) [DecidablePred R], (∀ x, P (cls x) ↔ R x) →
      (Finset.univ.image cls).filter P = (Finset.univ.filter R).image cls := by
    intro α _ _ cls P _ R _ h
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨x, hx⟩, hs⟩ => ⟨x, (h x).1 (hx ▸ hs), hx⟩,
      fun ⟨x, hR, hx⟩ => ⟨⟨x, hx⟩, hx ▸ (h x).2 hR⟩⟩
  refine Multiset.mem_map.2 ⟨K, Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩, ?_⟩
  have hQeq := Canon.BarNatan.eq_sum_filter_meets (stackPieces_nonempty C C') hQ
  refine ComponentData.ext (Finset.ext fun b => ?_) ?_ ?_
  · obtain ⟨w, rfl⟩ := (midAtom O O' O'').surjective b
    rw [gluedPiece]
    simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, hmem]
  · conv_rhs => rw [hQeq]
    simp only [gluedPiece, glueWeight, stackPieces, otherOpen, Multiset.map_map,
      Multiset.filter_add, Multiset.filter_map, Multiset.sum_add,
      Canon.BarNatan.Cobordism.degree_sum, Canon.BarNatan.ComponentData.add_degree,
      Function.comp_def, ← Finset.filter_val]
    rw [hset C.cls _ (fun p => lowPort O'' p ∈ K) hlow,
      hset C'.cls _ (fun p => upPort O p ∈ K) hup]
    simp only [Canon.BarNatan.ComponentData.map_degree, Finset.sum_map_val, otherPiece,
      surfacePiece, partWeight, circleCount_eq_card, pointCount_eq_zero,
      Finset.card_image_of_injective _ (portAtom _ _).injective, Nat.zero_div, Nat.cast_zero,
      sub_zero]
  · conv_rhs => rw [hQeq]
    rw [Canon.BarNatan.Cobordism.dots_sum, show (gluedPiece C C' K).dots = 0 from rfl]
    refine (Multiset.sum_eq_zero fun d hd => ?_).symm
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hd
    rcases (mem_stackPieces C C').1 (Multiset.mem_of_mem_filter hq) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rfl

/-- A glued component, seen on the outer circles. -/
theorem comap_gluedPiece (z : Mid O O' O'') :
    (gluedPiece C C' (C.glueCls C' z)).comap (outAtom O O' O'') =
      (surfacePiece ((keptPorts O' (C.glueCls C' z)).image (portAtom O O''))
          (C.glueGenus C' (C.glueCls C' z)) :
        ComponentData (Atom (otherSmoothing O) (otherSmoothing O''))) := by
  refine ComponentData.ext (Finset.ext fun a => ?_) ?_ rfl
  · obtain ⟨x, rfl⟩ := (portAtom O O'').surjective a
    simp only [Canon.BarNatan.ComponentData.mem_comap_boundary, gluedPiece, surfacePiece,
      outerIncl_portAtom, Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
      keptPorts, Finset.mem_filter, Finset.mem_univ, true_and]
  · have h := C.two_mul_glueGenus C' z
    simp only [circleCount_eq_card, pointCount_eq_zero, Nat.zero_div, Nat.cast_zero,
      sub_zero] at h
    simp only [Canon.BarNatan.ComponentData.comap_degree, gluedPiece, surfacePiece,
      Finset.card_image_of_injective _ (portAtom O O'').injective, keptPorts]
    omega

end Cobordism

open Cobordism in
/-- Stacking commutes with passing to the components. -/
theorem otherCob_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    otherCob (C.comp C') = (otherCob C).comp (otherCob C') := by
  classical
  refine Canon.BarNatan.Cobordism.ext ?_
  rw [Canon.BarNatan.Cobordism.comp_components, Canon.BarNatan.Cobordism.compComponents,
    otherCob_components, otherCob_components, otherCob_components, Multiset.map_add,
    Multiset.map_add, add_add_add_comm, ← stackPieces, add_comm (stackPieces C C'),
    amalgamate_add_of_empty, Multiset.map_add, amalgamate_stackPieces, Multiset.map_map]
  swap
  · intro p hp
    rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 h <;>
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hq <;>
      simp [Canon.BarNatan.ComponentData.map, surfacePiece]
  set G := Finset.univ.image (C.glueCls C') with hG
  have e : ∀ K ∈ G, ∀ y ∈ keptPorts O' K,
      C.glueGenus C' K = (keptPorts O' K).sup (C.comp C').genus := by
    intro K hK y hy
    rw [hG, Finset.mem_image] at hK
    obtain ⟨z, -, rfl⟩ := hK
    exact (sup_genus_keptPorts C C' (Finset.mem_filter.1 hy).2).symm
  have hsplit : G.val.map
        ((fun p => p.comap (outAtom O O' O'')) ∘ gluedPiece C C') =
      (G.filter fun K => ¬∀ x, keepPort O' x ∉ K).val.map
          (fun K => (C.comp C').otherPiece (keptPorts O' K)) +
        (G.filter fun K => ∀ x, keepPort O' x ∉ K).val.map
          (fun K => surfacePiece ∅ (C.glueGenus C' K)) := by
    conv_lhs => rw [← Multiset.filter_add_not (fun K => ¬∀ x, keepPort O' x ∉ K) G.val]
    rw [Multiset.map_add]
    simp only [not_not, ← Finset.filter_val]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun K hK => ?_)
      (Multiset.map_congr rfl fun K hK => ?_)
    · obtain ⟨hKG, hne⟩ := Finset.mem_filter.1 hK
      obtain ⟨y, hy⟩ := not_forall_not.1 hne
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hKG
      rw [Function.comp_apply, comap_gluedPiece, otherPiece,
        e _ hKG y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)]
    · obtain ⟨hKG, he⟩ := Finset.mem_filter.1 hK
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hKG
      rw [Function.comp_apply, comap_gluedPiece,
        show keptPorts O' (C.glueCls C' z) = ∅ from
          Finset.filter_eq_empty_iff.2 fun y _ => he y, Finset.image_empty]
  have hclosed : ∀ {P P' : Smoothing 0} (D : Cobordism P P')
      (f : Atom (otherSmoothing P) (otherSmoothing P') →
        O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin 0))),
      (D.otherClosed.map (ComponentData.map f)).map
          (fun p => p.comap (outAtom O O' O'')) =
        D.closed.map (surfacePiece
          (∅ : Finset (Atom (otherSmoothing O) (otherSmoothing O'')))) := by
    intro P P' D f
    rw [otherClosed, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun g _ => ?_
    ext1
    · ext a; simp [Canon.BarNatan.ComponentData.map, surfacePiece]
    · simp [Canon.BarNatan.ComponentData.map, surfacePiece]
    · rfl
  rw [Multiset.map_add, hclosed C _, hclosed C' _, hsplit, otherOpen, image_cls_comp,
    Finset.image_val_of_injOn fun K₁ h₁ K₂ h₂ => keptPorts_injOn C C' h₁ h₂, Multiset.map_map,
    otherClosed,
    show (C.comp C').closed = C.closed + C'.closed +
      ((G.filter fun K => ∀ x, keepPort O' x ∉ K).val.map (C.glueGenus C')) from rfl,
    Multiset.map_add, Multiset.map_add, Multiset.map_map]
  simp only [Function.comp_def]
  abel

end BarNatan
