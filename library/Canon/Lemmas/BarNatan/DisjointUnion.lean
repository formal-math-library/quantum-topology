/-
The laws of the disjoint union of cobordisms.
-/
import Canon.BarNatan.DisjointUnion
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.LoopIso
import Canon.BarNatan.ElementaryCobordism

/-!
# Laws of the disjoint union of cobordisms

The disjoint union `C ⊔ D` of cobordisms commutes with composition, preserves product cobordisms
and renamings, and is associative and unital up to renaming.

## Main results

* `BarNatan.Cobordism.disjointUnion_comp`: `(C ⊔ D) ∘ (C' ⊔ D') = (C ∘ C') ⊔ (D ∘ D')`.
* `BarNatan.Cobordism.disjointUnion_id`: a disjoint union of products is a product.
-/

namespace BarNatan

variable {k : ℕ}

/-! ### Renamings of disjoint unions -/

namespace Smoothing

/-- A renaming of each part gives a renaming of a disjoint union. -/
def Iso.union {A A' : Smoothing 0} {B B' : Smoothing k} (a : A.Iso A') (b : B.Iso B') :
    (A.union B).Iso (A'.union B') :=
  ⟨b.pair_eq, Equiv.sumCongr a.loop b.loop⟩

/-- The renaming that regroups a disjoint union of three parts. -/
def unionAssoc (A B : Smoothing 0) (X : Smoothing k) :
    ((A.union B).union X).Iso (A.union (B.union X)) :=
  ⟨fun _ => rfl, Equiv.sumAssoc _ _ _⟩

/-- The renaming that forgets an empty first part. -/
def emptyUnion (X : Smoothing k) : ((circles 0).union X).Iso X :=
  ⟨fun _ => rfl, @Equiv.emptySum (Fin 0) X.Loop inferInstance⟩

/-- The renaming that forgets an empty second part. -/
def unionEmpty (A : Smoothing 0) : (A.union (circles 0)).Iso A :=
  ⟨fun q => q.elim0, @Equiv.sumEmpty A.Loop (Fin 0) inferInstance⟩

end Smoothing

/-! ### Sums of equivalence relations -/

section Sum

variable {α β : Type} (r : Setoid α) (s : Setoid β) (a a' : α) (b b' : β)

@[simp] theorem sumSetoid_inl_inl :
    (sumSetoid r s).r (Sum.inl a) (Sum.inl a') ↔ r.r a a' := Iff.rfl

@[simp] theorem sumSetoid_inr_inr :
    (sumSetoid r s).r (Sum.inr b) (Sum.inr b') ↔ s.r b b' := Iff.rfl

@[simp] theorem sumSetoid_inl_inr : ¬ (sumSetoid r s).r (Sum.inl a) (Sum.inr b) := id

@[simp] theorem sumSetoid_inr_inl : ¬ (sumSetoid r s).r (Sum.inr b) (Sum.inl a) := id

end Sum

namespace Cobordism

section Stack

variable {A A' A'' : Smoothing 0} {B B' B'' : Smoothing k}
  (C : Cobordism A A') (D : Cobordism B B') (C' : Cobordism A' A'') (D' : Cobordism B' B'')

/-- Two ports lie on one component of a disjoint union exactly when they are ports of the same
part, on one component of it. -/
theorem disjointUnion_rel {x y : Port (A.union B) (A'.union B')} :
    (C.disjointUnion D).rel.r x y ↔
      (sumSetoid C.rel D.rel).r (unionSide A A' B B' x) (unionSide A A' B B' y) :=
  Iff.rfl

theorem disjointUnion_genus (x : Port (A.union B) (A'.union B')) :
    (C.disjointUnion D).genus x = Sum.elim C.genus D.genus (unionSide A A' B B' x) := rfl

theorem disjointUnion_closed : (C.disjointUnion D).closed = C.closed + D.closed := rfl

/-- The places in the stack of two disjoint unions are those in either stack. -/
def unionMid (A A' A'' : Smoothing 0) (B B' B'' : Smoothing k) :
    Mid (A.union B) (A'.union B') (A''.union B'') ≃ Mid A A' A'' ⊕ Mid B B' B'' where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl (Sum.inl l)) => Sum.inl (Sum.inr (Sum.inl l))
    | Sum.inr (Sum.inl (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inl l))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl l))) => Sum.inl (Sum.inr (Sum.inr (Sum.inl l)))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr l))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => Sum.inl (Sum.inr (Sum.inr (Sum.inr l)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))
  invFun
    | Sum.inl (Sum.inl i) => i.elim0
    | Sum.inl (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl (Sum.inl l))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl l))) => Sum.inr (Sum.inr (Sum.inl (Sum.inl l)))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr l))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl (Sum.inr l))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => Sum.inr (Sum.inr (Sum.inl (Sum.inr l)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))
  left_inv x := by rcases x with i | (l | l) | (l | l) | (l | l) <;> rfl
  right_inv x := by
    rcases x with (i | l | l | l) | i | l | l | l
    · exact i.elim0
    all_goals rfl

/-- A port of the first part as a port of the disjoint union. -/
def leftPort (A A' : Smoothing 0) (B B' : Smoothing k) :
    Port A A' ↪ Port (A.union B) (A'.union B') :=
  ⟨fun p => (unionSide A A' B B').symm (Sum.inl p),
    (unionSide A A' B B').symm.injective.comp Sum.inl_injective⟩

/-- A port of the second part as a port of the disjoint union. -/
def rightPort (A A' : Smoothing 0) (B B' : Smoothing k) :
    Port B B' ↪ Port (A.union B) (A'.union B') :=
  ⟨fun p => (unionSide A A' B B').symm (Sum.inr p),
    (unionSide A A' B B').symm.injective.comp Sum.inr_injective⟩

/-- A place in the stack of the first parts as one in the stack of the disjoint unions. -/
def leftMid (A A' A'' : Smoothing 0) (B B' B'' : Smoothing k) :
    Mid A A' A'' ↪ Mid (A.union B) (A'.union B') (A''.union B'') :=
  ⟨fun p => (unionMid A A' A'' B B' B'').symm (Sum.inl p),
    (unionMid A A' A'' B B' B'').symm.injective.comp Sum.inl_injective⟩

/-- A place in the stack of the second parts as one in the stack of the disjoint unions. -/
def rightMid (A A' A'' : Smoothing 0) (B B' B'' : Smoothing k) :
    Mid B B' B'' ↪ Mid (A.union B) (A'.union B') (A''.union B'') :=
  ⟨fun p => (unionMid A A' A'' B B' B'').symm (Sum.inr p),
    (unionMid A A' A'' B B' B'').symm.injective.comp Sum.inr_injective⟩

/-- Every port of a disjoint union comes from one of the two parts. -/
theorem exists_leftPort_or_rightPort (x : Port (A.union B) (A'.union B')) :
    (∃ p, x = leftPort A A' B B' p) ∨ ∃ p, x = rightPort A A' B B' p := by
  rcases h : unionSide A A' B B' x with p | p
  · exact Or.inl ⟨p, ((unionSide A A' B B').symm_apply_eq.2 h.symm).symm⟩
  · exact Or.inr ⟨p, ((unionSide A A' B B').symm_apply_eq.2 h.symm).symm⟩

/-- Every place in a stack of disjoint unions comes from one of the two stacks. -/
theorem exists_leftMid_or_rightMid (x : Mid (A.union B) (A'.union B') (A''.union B'')) :
    (∃ p, x = leftMid A A' A'' B B' B'' p) ∨ ∃ p, x = rightMid A A' A'' B B' B'' p := by
  rcases h : unionMid A A' A'' B B' B'' x with p | p
  · exact Or.inl ⟨p, ((unionMid A A' A'' B B' B'').symm_apply_eq.2 h.symm).symm⟩
  · exact Or.inr ⟨p, ((unionMid A A' A'' B B' B'').symm_apply_eq.2 h.symm).symm⟩

theorem unionSide_leftPort (p : Port A A') :
    unionSide A A' B B' (leftPort A A' B B' p) = Sum.inl p :=
  (unionSide A A' B B').apply_symm_apply _

theorem unionSide_rightPort (p : Port B B') :
    unionSide A A' B B' (rightPort A A' B B' p) = Sum.inr p :=
  (unionSide A A' B B').apply_symm_apply _

/-- The component through a port of the first part. -/
theorem cls_leftPort (p : Port A A') :
    (C.disjointUnion D).cls (leftPort A A' B B' p) = (C.cls p).map (leftPort A A' B B') := by
  ext x
  rw [mem_cls, disjointUnion_rel, unionSide_leftPort]
  rcases exists_leftPort_or_rightPort x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [unionSide_leftPort, Finset.mem_map', mem_cls]
    exact Iff.rfl
  · rw [unionSide_rightPort]
    refine iff_of_false id fun h => ?_
    obtain ⟨r, -, hr⟩ := Finset.mem_map.1 h
    simpa [unionSide_leftPort, unionSide_rightPort] using congrArg (unionSide A A' B B') hr

/-- The component through a port of the second part. -/
theorem cls_rightPort (p : Port B B') :
    (C.disjointUnion D).cls (rightPort A A' B B' p) = (D.cls p).map (rightPort A A' B B') := by
  ext x
  rw [mem_cls, disjointUnion_rel, unionSide_rightPort]
  rcases exists_leftPort_or_rightPort x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [unionSide_leftPort]
    refine iff_of_false id fun h => ?_
    obtain ⟨r, -, hr⟩ := Finset.mem_map.1 h
    simpa [unionSide_leftPort, unionSide_rightPort] using congrArg (unionSide A A' B B') hr
  · rw [unionSide_rightPort, Finset.mem_map', mem_cls]
    exact Iff.rfl

/-- The circles among some ports of the first part. -/
theorem circleCount_leftPort (K : Finset (Port A A')) :
    circleCount (A.union B) (A'.union B') (K.map (leftPort A A' B B')) =
      circleCount A A' K := by
  unfold circleCount
  have h : (Finset.univ.filter fun i : Fin k =>
      (Sum.inl i : Port (A.union B) (A'.union B')) ∈ K.map (leftPort A A' B B')) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun i _ h => ?_
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 h
    rcases p with j | p | p
    · exact j.elim0
    all_goals exact nomatch hp
  rw [h, Finset.image_empty, Finset.card_empty]
  simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.image_empty, Finset.card_empty]
  congr 1
  refine (Finset.card_bij
    (fun l _ => (Sum.map Sum.inl Sum.inl l : (A.union B).Loop ⊕ (A'.union B').Loop)) ?_ ?_ ?_).symm
  · intro l hl
    refine Finset.mem_filter.2
      ⟨Finset.mem_univ _, Finset.mem_map.2 ⟨_, (Finset.mem_filter.1 hl).2, ?_⟩⟩
    rcases l with l | l <;> rfl
  · intro l _ m _ h
    rcases l with l | l <;> rcases m with m | m
    · exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective h))
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (Sum.inl_injective (Sum.inr_injective h))
  · intro l hl
    obtain ⟨p, hp, hpl⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hl).2
    rcases p with j | p | p
    · exact j.elim0
    · exact ⟨Sum.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, Sum.inr_injective hpl⟩
    · exact ⟨Sum.inr p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, Sum.inr_injective hpl⟩

/-- The boundary points among some ports of the second part. -/
theorem filter_inl_mem_map_rightPort (K : Finset (Port B B')) :
    (Finset.univ.filter fun i : Fin k =>
      (Sum.inl i : Port (A.union B) (A'.union B')) ∈ K.map (rightPort A A' B B')) =
      Finset.univ.filter fun i : Fin k => (Sum.inl i : Port B B') ∈ K := by
  refine Finset.filter_congr fun i _ => ?_
  exact Finset.mem_map' (rightPort A A' B B') (a := Sum.inl i)

/-- The circles among some ports of the second part. -/
theorem circleCount_rightPort (K : Finset (Port B B')) :
    circleCount (A.union B) (A'.union B') (K.map (rightPort A A' B B')) =
      circleCount B B' K := by
  unfold circleCount
  rw [filter_inl_mem_map_rightPort]
  congr 1
  refine (Finset.card_bij
    (fun l _ => (Sum.map Sum.inr Sum.inr l : (A.union B).Loop ⊕ (A'.union B').Loop)) ?_ ?_ ?_).symm
  · intro l hl
    refine Finset.mem_filter.2
      ⟨Finset.mem_univ _, Finset.mem_map.2 ⟨_, (Finset.mem_filter.1 hl).2, ?_⟩⟩
    rcases l with l | l <;> rfl
  · intro l _ m _ h
    rcases l with l | l <;> rcases m with m | m
    · exact congrArg Sum.inl (Sum.inr_injective (Sum.inl_injective h))
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))
  · intro l hl
    obtain ⟨p, hp, hpl⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hl).2
    rcases p with j | p | p
    · exact nomatch hpl
    · exact ⟨Sum.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, Sum.inr_injective hpl⟩
    · exact ⟨Sum.inr p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, Sum.inr_injective hpl⟩

theorem partWeight_leftPort (g : ℕ) (K : Finset (Port A A')) :
    partWeight (A.union B) (A'.union B') g (K.map (leftPort A A' B B')) =
      partWeight A A' g K := by
  unfold partWeight
  have h : pointCount (K.map (leftPort A A' B B')) = pointCount K := by
    unfold pointCount
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => ?_)
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 h
    rcases p with j | p | p
    · exact j.elim0
    all_goals exact nomatch hp
  rw [circleCount_leftPort, h]

theorem partWeight_rightPort (g : ℕ) (K : Finset (Port B B')) :
    partWeight (A.union B) (A'.union B') g (K.map (rightPort A A' B B')) =
      partWeight B B' g K := by
  unfold partWeight pointCount
  rw [circleCount_rightPort, filter_inl_mem_map_rightPort]

/-- The weight at a port of the first part. -/
theorem weight_leftPort (p : Port A A') :
    (C.disjointUnion D).weight (leftPort A A' B B' p) = C.weight p := by
  unfold weight
  rw [cls_leftPort, partWeight_leftPort, disjointUnion_genus, unionSide_leftPort, Sum.elim_inl]

/-- The weight at a port of the second part. -/
theorem weight_rightPort (p : Port B B') :
    (C.disjointUnion D).weight (rightPort A A' B B' p) = D.weight p := by
  unfold weight
  rw [cls_rightPort, partWeight_rightPort, disjointUnion_genus, unionSide_rightPort, Sum.elim_inr]

/-! ### The glued components of a stack of disjoint unions -/

/-- Adjacency in a stack of disjoint unions is adjacency in one of the two stacks. -/
theorem glueAdj_disjointUnion (x y : Mid (A.union B) (A'.union B') (A''.union B'')) :
    (C.disjointUnion D).glueAdj (C'.disjointUnion D') x y ↔
      Sum.LiftRel (C.glueAdj C') (D.glueAdj D') (unionMid A A' A'' B B' B'' x)
        (unionMid A A' A'' B B' B'' y) := by
  rcases exists_leftMid_or_rightMid x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases exists_leftMid_or_rightMid y with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [leftMid, rightMid, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
      Sum.liftRel_inl_inl, Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr,
      Sum.not_liftRel_inr_inl] <;>
    rcases p with i | l | l | l <;> rcases q with j | m | m | m <;>
    first
    | exact i.elim0
    | exact j.elim0
    | simp [unionMid, glueAdj, asLow, asUp, disjointUnion_rel, unionSide]

/-- The components of a stack of disjoint unions are those of the two stacks. -/
theorem glue_disjointUnion (x y : Mid (A.union B) (A'.union B') (A''.union B'')) :
    ((C.disjointUnion D).glue (C'.disjointUnion D')).r x y ↔
      (sumSetoid (C.glue C') (D.glue D')).r (unionMid A A' A'' B B' B'' x)
        (unionMid A A' A'' B B' B'' y) := by
  constructor
  · intro h
    have key : (C.disjointUnion D).glue (C'.disjointUnion D') ≤
        Setoid.comap (unionMid A A' A'' B B' B'') (sumSetoid (C.glue C') (D.glue D')) := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      have h := (glueAdj_disjointUnion C D C' D' a b).1 hab
      change (sumSetoid (C.glue C') (D.glue D')).r _ _
      generalize unionMid A A' A'' B B' B'' a = u at h ⊢
      generalize unionMid A A' A'' B B' B'' b = v at h ⊢
      rcases h with h | h
      · exact Relation.EqvGen.rel _ _ h
      · exact Relation.EqvGen.rel _ _ h
    exact key h
  · intro h
    rw [← (unionMid A A' A'' B B' B'').symm_apply_apply x,
      ← (unionMid A A' A'' B B' B'').symm_apply_apply y]
    generalize unionMid A A' A'' B B' B'' x = u at h
    generalize unionMid A A' A'' B B' B'' y = v at h
    rcases u with u | u <;> rcases v with v | v
    · change Relation.EqvGen _ u v at h
      induction h with
      | rel a b hab =>
        refine Relation.EqvGen.rel _ _ ((glueAdj_disjointUnion C D C' D' _ _).2 ?_)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Sum.LiftRel.inl hab
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    · exact h.elim
    · exact h.elim
    · change Relation.EqvGen _ u v at h
      induction h with
      | rel a b hab =>
        refine Relation.EqvGen.rel _ _ ((glueAdj_disjointUnion C D C' D' _ _).2 ?_)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Sum.LiftRel.inr hab
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The glued component through a place in the stack of the first parts. -/
theorem glueCls_leftMid (z : Mid A A' A'') :
    (C.disjointUnion D).glueCls (C'.disjointUnion D') (leftMid A A' A'' B B' B'' z) =
      (C.glueCls C' z).map (leftMid A A' A'' B B' B'') := by
  ext x
  rw [mem_glueCls, glue_disjointUnion]
  rcases exists_leftMid_or_rightMid x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [Finset.mem_map', mem_glueCls]
    simp only [leftMid, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply]
    exact Iff.rfl
  · simp only [leftMid, rightMid, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
      Finset.mem_map]
    refine iff_of_false id ?_
    rintro ⟨r, -, hr⟩
    exact nomatch ((unionMid A A' A'' B B' B'').symm.injective hr)

/-- The glued component through a place in the stack of the second parts. -/
theorem glueCls_rightMid (z : Mid B B' B'') :
    (C.disjointUnion D).glueCls (C'.disjointUnion D') (rightMid A A' A'' B B' B'' z) =
      (D.glueCls D' z).map (rightMid A A' A'' B B' B'') := by
  ext x
  rw [mem_glueCls, glue_disjointUnion]
  rcases exists_leftMid_or_rightMid x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simp only [leftMid, rightMid, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
      Finset.mem_map]
    refine iff_of_false id ?_
    rintro ⟨r, -, hr⟩
    exact nomatch ((unionMid A A' A'' B B' B'').symm.injective hr)
  · rw [Finset.mem_map', mem_glueCls]
    simp only [rightMid, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply]
    exact Iff.rfl

theorem lowPort_leftPort (p : Port A A') :
    lowPort (A''.union B'') (leftPort A A' B B' p) =
      leftMid A A' A'' B B' B'' (lowPort A'' p) := by
  rcases p with i | l | l
  · exact i.elim0
  all_goals rfl

theorem lowPort_rightPort (p : Port B B') :
    lowPort (A''.union B'') (rightPort A A' B B' p) =
      rightMid A A' A'' B B' B'' (lowPort B'' p) := by
  rcases p with i | l | l <;> rfl

theorem upPort_leftPort (p : Port A' A'') :
    upPort (A.union B) (leftPort A' A'' B' B'' p) =
      leftMid A A' A'' B B' B'' (upPort A p) := by
  rcases p with i | l | l
  · exact i.elim0
  all_goals rfl

theorem upPort_rightPort (p : Port B' B'') :
    upPort (A.union B) (rightPort A' A'' B' B'' p) =
      rightMid A A' A'' B B' B'' (upPort B p) := by
  rcases p with i | l | l <;> rfl

theorem keepPort_leftPort (p : Port A A'') :
    keepPort (A'.union B') (leftPort A A'' B B'' p) =
      leftMid A A' A'' B B' B'' (keepPort A' p) := by
  rcases p with i | l | l
  · exact i.elim0
  all_goals rfl

theorem keepPort_rightPort (p : Port B B'') :
    keepPort (A'.union B') (rightPort A A'' B B'' p) =
      rightMid A A' A'' B B' B'' (keepPort B' p) := by
  rcases p with i | l | l <;> rfl

theorem leftMid_ne_rightMid (p : Mid A A' A'') (q : Mid B B' B'') :
    leftMid A A' A'' B B' B'' p ≠ rightMid A A' A'' B B' B'' q := fun h => by
  simp [leftMid, rightMid] at h

/-- The ports whose places lie in a set of places of the first stack, for a map of ports that
respects the two parts. -/
theorem filter_mem_map_leftMid {P : Smoothing 0} {Q : Smoothing 0} {R : Smoothing k}
    {S : Smoothing k} (f : Port P Q → Mid A A' A'') (g : Port R S → Mid B B' B'')
    (F : Port (P.union R) (Q.union S) → Mid (A.union B) (A'.union B') (A''.union B''))
    (hf : ∀ p, F (leftPort P Q R S p) = leftMid A A' A'' B B' B'' (f p))
    (hg : ∀ p, F (rightPort P Q R S p) = rightMid A A' A'' B B' B'' (g p))
    (K : Finset (Mid A A' A'')) :
    (Finset.univ.filter fun x => F x ∈ K.map (leftMid A A' A'' B B' B'')) =
      (Finset.univ.filter fun p => f p ∈ K).map (leftPort P Q R S) := by
  ext x
  rw [Finset.mem_filter]
  rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp [hf]
  · simp only [hg, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨u, -, hu⟩
      exact absurd hu (leftMid_ne_rightMid u _)
    · rintro ⟨u, -, hu⟩
      simpa [unionSide_leftPort, unionSide_rightPort] using congrArg (unionSide P Q R S) hu

/-- The ports whose places lie in a set of places of the second stack, for a map of ports that
respects the two parts. -/
theorem filter_mem_map_rightMid {P : Smoothing 0} {Q : Smoothing 0} {R : Smoothing k}
    {S : Smoothing k} (f : Port P Q → Mid A A' A'') (g : Port R S → Mid B B' B'')
    (F : Port (P.union R) (Q.union S) → Mid (A.union B) (A'.union B') (A''.union B''))
    (hf : ∀ p, F (leftPort P Q R S p) = leftMid A A' A'' B B' B'' (f p))
    (hg : ∀ p, F (rightPort P Q R S p) = rightMid A A' A'' B B' B'' (g p))
    (K : Finset (Mid B B' B'')) :
    (Finset.univ.filter fun x => F x ∈ K.map (rightMid A A' A'' B B' B'')) =
      (Finset.univ.filter fun p => g p ∈ K).map (rightPort P Q R S) := by
  ext x
  rw [Finset.mem_filter]
  rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [hf, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨u, -, hu⟩
      exact absurd hu.symm (leftMid_ne_rightMid _ u)
    · rintro ⟨u, -, hu⟩
      simpa [unionSide_leftPort, unionSide_rightPort] using congrArg (unionSide P Q R S) hu
  · simp [hg]

/-- The weights of the components of a disjoint union inside a set of ports of the first part. -/
theorem sum_partWeight_leftPort (S : Finset (Port A A')) :
    ∑ r ∈ (S.map (leftPort A A' B B')).image (C.disjointUnion D).cls,
        partWeight (A.union B) (A'.union B') (r.sup (C.disjointUnion D).genus) r =
      ∑ r ∈ S.image C.cls, partWeight A A' (r.sup C.genus) r := by
  have h : (S.map (leftPort A A' B B')).image (C.disjointUnion D).cls =
      (S.image C.cls).map ⟨Finset.map (leftPort A A' B B'), Finset.map_injective _⟩ := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => cls_leftPort C D x
  rw [h, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [partWeight_leftPort, Finset.sup_map]
  congr 1
  refine Finset.sup_congr rfl fun p _ => ?_
  rw [Function.comp_apply, disjointUnion_genus, unionSide_leftPort, Sum.elim_inl]

/-- The weights of the components of a disjoint union inside a set of ports of the second
part. -/
theorem sum_partWeight_rightPort (S : Finset (Port B B')) :
    ∑ r ∈ (S.map (rightPort A A' B B')).image (C.disjointUnion D).cls,
        partWeight (A.union B) (A'.union B') (r.sup (C.disjointUnion D).genus) r =
      ∑ r ∈ S.image D.cls, partWeight B B' (r.sup D.genus) r := by
  have h : (S.map (rightPort A A' B B')).image (C.disjointUnion D).cls =
      (S.image D.cls).map ⟨Finset.map (rightPort A A' B B'), Finset.map_injective _⟩ := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => cls_rightPort C D x
  rw [h, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [partWeight_rightPort, Finset.sup_map]
  congr 1
  refine Finset.sup_congr rfl fun p _ => ?_
  rw [Function.comp_apply, disjointUnion_genus, unionSide_rightPort, Sum.elim_inr]

/-- The genus of a glued component of the first stack. -/
theorem glueGenus_leftMid (K : Finset (Mid A A' A'')) :
    (C.disjointUnion D).glueGenus (C'.disjointUnion D') (K.map (leftMid A A' A'' B B' B'')) =
      C.glueGenus C' K := by
  have hp : pointCount (K.map (leftMid A A' A'' B B' B'')) = pointCount K := by
    unfold pointCount
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => ?_)
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 h
    rcases p with j | p | p | p
    · exact j.elim0
    all_goals exact nomatch hp
  unfold glueGenus glueWeight
  rw [hp, filter_mem_map_leftMid (lowPort A'') (lowPort B'') _ lowPort_leftPort lowPort_rightPort,
    filter_mem_map_leftMid (upPort A) (upPort B) _ upPort_leftPort upPort_rightPort,
    filter_mem_map_leftMid (keepPort A') (keepPort B') _ keepPort_leftPort keepPort_rightPort,
    sum_partWeight_leftPort, sum_partWeight_leftPort, circleCount_leftPort]

/-- The genus of a glued component of the second stack. -/
theorem glueGenus_rightMid (K : Finset (Mid B B' B'')) :
    (C.disjointUnion D).glueGenus (C'.disjointUnion D') (K.map (rightMid A A' A'' B B' B'')) =
      D.glueGenus D' K := by
  have hp : pointCount (K.map (rightMid A A' A'' B B' B'')) = pointCount K := by
    unfold pointCount
    exact congrArg Finset.card (Finset.filter_congr fun i _ =>
      Finset.mem_map' (rightMid A A' A'' B B' B'') (a := Sum.inl i))
  unfold glueGenus glueWeight
  rw [hp, filter_mem_map_rightMid (lowPort A'') (lowPort B'') _ lowPort_leftPort lowPort_rightPort,
    filter_mem_map_rightMid (upPort A) (upPort B) _ upPort_leftPort upPort_rightPort,
    filter_mem_map_rightMid (keepPort A') (keepPort B') _ keepPort_leftPort keepPort_rightPort,
    sum_partWeight_rightPort, sum_partWeight_rightPort, circleCount_rightPort]

/-- **Disjoint union commutes with composition.** -/
theorem disjointUnion_comp :
    (C.disjointUnion D).comp (C'.disjointUnion D') =
      (C.comp C').disjointUnion (D.comp D') := by
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · change ((C.disjointUnion D).glue (C'.disjointUnion D')).r (keepPort _ x) (keepPort _ y) ↔ _
    rw [glue_disjointUnion, disjointUnion_rel]
    rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases exists_leftPort_or_rightPort y with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      simp only [keepPort_leftPort, keepPort_rightPort, unionSide_leftPort, unionSide_rightPort,
        leftMid, rightMid, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply] <;>
      exact Iff.rfl
  · change (C.disjointUnion D).glueGenus (C'.disjointUnion D')
      ((C.disjointUnion D).glueCls (C'.disjointUnion D') (keepPort _ x)) =
        ((C.comp C').disjointUnion (D.comp D')).genus x
    rw [disjointUnion_genus]
    rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [keepPort_leftPort, glueCls_leftMid, glueGenus_leftMid, unionSide_leftPort, Sum.elim_inl]
      rfl
    · rw [keepPort_rightPort, glueCls_rightMid, glueGenus_rightMid, unionSide_rightPort,
        Sum.elim_inr]
      rfl
  · have hall : (Finset.univ.image
        ((C.disjointUnion D).glueCls (C'.disjointUnion D'))).filter
          (fun K => ∀ x, keepPort (A'.union B') x ∉ K) =
        (((Finset.univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort A' x ∉ K).map
            ⟨Finset.map (leftMid A A' A'' B B' B''), Finset.map_injective _⟩) ∪
          (((Finset.univ.image (D.glueCls D')).filter fun K => ∀ x, keepPort B' x ∉ K).map
            ⟨Finset.map (rightMid A A' A'' B B' B''), Finset.map_injective _⟩) := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        rcases exists_leftMid_or_rightMid z with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · refine Or.inl ⟨_, ⟨⟨u, rfl⟩, fun x hx => hz (leftPort A A'' B B'' x) ?_⟩,
            (glueCls_leftMid C D C' D' u).symm⟩
          rw [keepPort_leftPort, glueCls_leftMid]
          exact Finset.mem_map_of_mem _ hx
        · refine Or.inr ⟨_, ⟨⟨u, rfl⟩, fun x hx => hz (rightPort A A'' B B'' x) ?_⟩,
            (glueCls_rightMid C D C' D' u).symm⟩
          rw [keepPort_rightPort, glueCls_rightMid]
          exact Finset.mem_map_of_mem _ hx
      · rintro (⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩ | ⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩)
        · refine ⟨⟨_, glueCls_leftMid C D C' D' u⟩, fun x hx => ?_⟩
          rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · rw [keepPort_leftPort, Finset.mem_map'] at hx
            exact hu p hx
          · rw [keepPort_rightPort] at hx
            obtain ⟨v, -, hv⟩ := Finset.mem_map.1 hx
            exact leftMid_ne_rightMid _ _ hv
        · refine ⟨⟨_, glueCls_rightMid C D C' D' u⟩, fun x hx => ?_⟩
          rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · rw [keepPort_leftPort] at hx
            obtain ⟨v, -, hv⟩ := Finset.mem_map.1 hx
            exact leftMid_ne_rightMid _ _ hv.symm
          · rw [keepPort_rightPort, Finset.mem_map'] at hx
            exact hu p hx
    have hdisj : Disjoint
        (((Finset.univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort A' x ∉ K).map
            ⟨Finset.map (leftMid A A' A'' B B' B''), Finset.map_injective _⟩)
        (((Finset.univ.image (D.glueCls D')).filter fun K => ∀ x, keepPort B' x ∉ K).map
            ⟨Finset.map (rightMid A A' A'' B B' B''), Finset.map_injective _⟩) := by
      rw [Finset.disjoint_left]
      intro K hK hK'
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hK hK'
      obtain ⟨_, ⟨⟨u, rfl⟩, -⟩, rfl⟩ := hK
      obtain ⟨_, ⟨⟨v, rfl⟩, -⟩, hv⟩ := hK'
      have h : leftMid A A' A'' B B' B'' u ∈
          (D.glueCls D' v).map (rightMid A A' A'' B B' B'') := by
        rw [hv]
        exact Finset.mem_map_of_mem _ ((mem_glueCls C C').2 ((C.glue C').refl u))
      obtain ⟨w, -, hw⟩ := Finset.mem_map.1 h
      exact leftMid_ne_rightMid _ _ hw.symm
    change C.closed + D.closed + (C'.closed + D'.closed) + _ =
      (C.closed + C'.closed + _) + (D.closed + D'.closed + _)
    rw [hall, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Finset.map_val,
      Finset.map_val, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, Function.Embedding.coeFn_mk, glueGenus_leftMid,
      glueGenus_rightMid]
    rw [add_add_add_comm C.closed D.closed, add_add_add_comm (C.closed + C'.closed)]

end Stack

/-- **A disjoint union of products is a product.** -/
theorem disjointUnion_id (A : Smoothing 0) (B : Smoothing k) :
    (Cobordism.id A).disjointUnion (Cobordism.id B) = Cobordism.id (A.union B) := by
  have hl : ∀ x, unionSide A A B B (idLabel (A.union B) x) =
      Sum.map (idLabel A) (idLabel B) (unionSide A A B B x) := by
    intro x
    rcases x with i | (l | l) | (l | l) <;> rfl
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [disjointUnion_rel]
    change _ ↔ idLabel (A.union B) x = idLabel (A.union B) y
    rw [← (unionSide A A B B).apply_eq_iff_eq, hl, hl]
    generalize unionSide A A B B x = u
    generalize unionSide A A B B y = v
    rcases u with u | u <;> rcases v with v | v
    · exact (Sum.inl.injEq _ _).symm ▸ Iff.rfl
    · exact iff_of_false id (fun h => nomatch h)
    · exact iff_of_false id (fun h => nomatch h)
    · exact (Sum.inr.injEq _ _).symm ▸ Iff.rfl
  · rw [disjointUnion_genus]
    rcases unionSide A A B B x with p | p <;> rfl

/-- Renaming the parts of a disjoint union. -/
theorem transport_disjointUnion {A₁ A₂ A₁' A₂' : Smoothing 0} {B₁ B₂ B₁' B₂' : Smoothing k}
    (a₁ : A₁.Iso A₁') (a₂ : A₂.Iso A₂') (b₁ : B₁.Iso B₁') (b₂ : B₂.Iso B₂')
    (C : Cobordism A₁ A₂) (D : Cobordism B₁ B₂) :
    (C.disjointUnion D).transport (a₁.union b₁) (a₂.union b₂) =
      (C.transport a₁ a₂).disjointUnion (D.transport b₁ b₂) := by
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rcases x with i | (l | l) | (l | l) <;> rcases y with j | (m | m) | (m | m) <;> exact Iff.rfl
  · rcases x with i | (l | l) | (l | l) <;> rfl

/-- The disjoint union is associative up to renaming. -/
theorem transport_unionAssoc {A A' B B' : Smoothing 0} {X X' : Smoothing k}
    (C : Cobordism A A') (D : Cobordism B B') (E : Cobordism X X') :
    ((C.disjointUnion D).disjointUnion E).transport (Smoothing.unionAssoc A B X)
        (Smoothing.unionAssoc A' B' X') = C.disjointUnion (D.disjointUnion E) := by
  refine ext' (fun x y => ?_) (fun x => ?_) (add_assoc _ _ _)
  · rcases x with i | (l | l | l) | (l | l | l) <;>
      rcases y with j | (m | m | m) | (m | m | m) <;> exact Iff.rfl
  · rcases x with i | (l | l | l) | (l | l | l) <;> rfl

/-- An empty product beside a cobordism is the cobordism, up to renaming. -/
theorem transport_emptyUnion {X X' : Smoothing k} (D : Cobordism X X') :
    ((Cobordism.id (Smoothing.circles 0)).disjointUnion D).transport (Smoothing.emptyUnion X)
        (Smoothing.emptyUnion X') = D := by
  refine ext' (fun x y => ?_) (fun x => ?_) (zero_add _)
  · rcases x with i | l | l <;> rcases y with j | m | m <;> exact Iff.rfl
  · rcases x with i | l | l <;> rfl

/-- A cobordism beside an empty product is the cobordism, up to renaming. -/
theorem transport_unionEmpty {A A' : Smoothing 0} (C : Cobordism A A') :
    (C.disjointUnion (Cobordism.id (Smoothing.circles 0))).transport (Smoothing.unionEmpty A)
        (Smoothing.unionEmpty A') = C := by
  refine ext' (fun x y => ?_) (fun x => ?_) (add_zero _)
  · rcases x with i | l | l <;> rcases y with j | m | m <;>
      first
      | exact i.elim0
      | exact j.elim0
      | exact Iff.rfl
  · rcases x with i | l | l
    · exact i.elim0
    all_goals rfl

/-- The product cobordisms to renamed copies, side by side. -/
theorem ofIso_disjointUnion {A A' : Smoothing 0} {B B' : Smoothing k} (a : A.Iso A')
    (b : B.Iso B') : (ofIso a).disjointUnion (ofIso b) = ofIso (a.union b) := by
  unfold ofIso
  rw [← transport_disjointUnion, disjointUnion_id,
    show (Smoothing.Iso.refl A).union (Smoothing.Iso.refl B) = Smoothing.Iso.refl (A.union B) from
      Smoothing.Iso.ext Equiv.sumCongr_refl]

end Cobordism

end BarNatan
