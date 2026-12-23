/-
Stacked surfaces, piece by piece.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Pieces

/-!
# Stacked surfaces, piece by piece

Let a surface with pieces `P` lie below a surface with pieces `Q`.  A piece of the first touches a
piece of the second when both contain an arc or a loop of the smoothing between them, and the pieces
of the stack are the unions of the pieces that are connected through such contacts.  The weight of a
piece, which is its Euler characteristic minus half the number of its boundary points, and the
number of its dots add up.  `ComparisonTheorems.WehrliEmbedded.Pieces.record_comp` says that these facts
make the record of the stack the composite of the two records.
-/

open BarNatan BarNatan.Cobordism

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded.Pieces

variable {k : ℕ} {O O' O'' : Smoothing k} {I J L : Type*}

/-- The weight of a piece: its Euler characteristic minus half the number of its boundary
points. -/
def weight (P : Pieces O O' I) (i : I) : ℤ :=
  partWeight O O' (P.genus i) (P.ports i)

/-- A piece of the lower surface and a piece of the upper surface touch along an arc or a loop of
the smoothing between them. -/
def Touch (P : Pieces O O' I) (Q : Pieces O' O'' J) (x y : I ⊕ J) : Prop :=
  ∃ p q, lowPort O'' p = upPort O q ∧ x = Sum.inl (P.piece p) ∧ y = Sum.inr (Q.piece q)

/-- A port of the stack lies on a piece of one of the two surfaces. -/
def LiesOn (P : Pieces O O' I) (Q : Pieces O' O'' J) (z : Mid O O' O'') (x : I ⊕ J) : Prop :=
  (∃ p, z = lowPort O'' p ∧ x = Sum.inl (P.piece p)) ∨
    ∃ q, z = upPort O q ∧ x = Sum.inr (Q.piece q)

variable {P : Pieces O O' I} {Q : Pieces O' O'' J}

/-- Every port of the stack lies on a piece of one of the two surfaces. -/
theorem exists_liesOn (P : Pieces O O' I) (Q : Pieces O' O'' J) (z : Mid O O' O'') :
    ∃ x, P.LiesOn Q z x := by
  rcases z with i | l | l | l
  · exact ⟨_, Or.inl ⟨Sum.inl i, rfl, rfl⟩⟩
  · exact ⟨_, Or.inl ⟨Sum.inr (Sum.inl l), rfl, rfl⟩⟩
  · exact ⟨_, Or.inl ⟨Sum.inr (Sum.inr l), rfl, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨Sum.inr (Sum.inr l), rfl, rfl⟩⟩

/-- No port of the stack lies on a piece of the lower surface without ports. -/
theorem notMem_range_inl {i : I} :
    (∀ z, ¬ P.LiesOn Q z (Sum.inl i)) ↔ i ∉ Set.range P.piece := by
  constructor
  · rintro h ⟨p, rfl⟩
    exact h _ (Or.inl ⟨p, rfl, rfl⟩)
  · rintro h z (⟨p, -, hp⟩ | ⟨q, -, hq⟩)
    exacts [h ⟨p, (Sum.inl.inj hp).symm⟩, Sum.inl_ne_inr hq]

/-- No port of the stack lies on a piece of the upper surface without ports. -/
theorem notMem_range_inr {j : J} :
    (∀ z, ¬ P.LiesOn Q z (Sum.inr j)) ↔ j ∉ Set.range Q.piece := by
  constructor
  · rintro h ⟨q, rfl⟩
    exact h _ (Or.inr ⟨q, rfl, rfl⟩)
  · rintro h z (⟨p, -, hp⟩ | ⟨q, -, hq⟩)
    exacts [Sum.inr_ne_inl hp, h ⟨q, (Sum.inr.inj hq).symm⟩]

/-- A port that lies on two pieces connects them. -/
theorem eqvGen_touch_of_liesOn {z : Mid O O' O''} {x y : I ⊕ J} (hx : P.LiesOn Q z x)
    (hy : P.LiesOn Q z y) : Relation.EqvGen (P.Touch Q) x y := by
  rcases hx with ⟨p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;> rcases hy with ⟨p', h, rfl⟩ | ⟨q', h, rfl⟩
  · have h' := congrArg asLow h
    rw [asLow_lowPort, asLow_lowPort, Option.some.injEq] at h'
    exact h' ▸ .refl _
  · exact .rel _ _ ⟨p, q', h, rfl, rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨p', q, h.symm, rfl, rfl⟩)
  · have h' := congrArg asUp h
    rw [asUp_upPort, asUp_upPort, Option.some.injEq] at h'
    exact h' ▸ .refl _

/-- A piece without ports is connected to no other piece. -/
theorem eq_of_eqvGen_touch {x y : I ⊕ J} (h : Relation.EqvGen (P.Touch Q) x y)
    (hx : ∀ z, ¬ P.LiesOn Q z x) : x = y := by
  classical
  have h1 := Relation.EqvGen.eq_of_forall_eq
    (fun x => if ∃ z, P.LiesOn Q z x then none else some x) (fun x y hxy => ?_) h
  · rw [if_neg (not_exists.2 hx)] at h1
    split_ifs at h1
    exact Option.some.inj h1
  · obtain ⟨p, q, hpq, rfl, rfl⟩ := hxy
    rw [if_pos ⟨_, Or.inl ⟨p, rfl, rfl⟩⟩, if_pos ⟨_, Or.inr ⟨q, rfl, rfl⟩⟩]

variable [Fintype I] [Fintype J]

/-- Ports of the stack on one piece are glued. -/
theorem glue_of_liesOn {z w : Mid O O' O''} {x : I ⊕ J} (hz : P.LiesOn Q z x)
    (hw : P.LiesOn Q w x) : (P.record.toCobordism.glue Q.record.toCobordism).r z w := by
  rcases hz with ⟨p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;> rcases hw with ⟨p', rfl, h⟩ | ⟨q', rfl, h⟩
  · exact glue_lowPort _ _ (Sum.inl.inj h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact glue_upPort _ _ (Sum.inr.inj h)

/-- Two ports of the stack are glued exactly when the pieces they lie on are connected. -/
theorem glue_record_iff {z w : Mid O O' O''} {x y : I ⊕ J} (hz : P.LiesOn Q z x)
    (hw : P.LiesOn Q w y) : (P.record.toCobordism.glue Q.record.toCobordism).r z w ↔
      Relation.EqvGen (P.Touch Q) x y := by
  constructor
  · intro h
    induction h generalizing x y with
    | rel z w h =>
      rcases h with ⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩
      · rw [eq_lowPort_of_mem_asLow hp] at hz
        rw [eq_lowPort_of_mem_asLow hq] at hw
        exact .trans _ _ _ (eqvGen_touch_of_liesOn hz (Or.inl ⟨p, rfl, rfl⟩))
          (eqvGen_touch_of_liesOn (Or.inl ⟨q, rfl, congrArg Sum.inl h⟩) hw)
      · rw [eq_upPort_of_mem_asUp hp] at hz
        rw [eq_upPort_of_mem_asUp hq] at hw
        exact .trans _ _ _ (eqvGen_touch_of_liesOn hz (Or.inr ⟨p, rfl, rfl⟩))
          (eqvGen_touch_of_liesOn (Or.inr ⟨q, rfl, congrArg Sum.inr h⟩) hw)
    | refl z => exact eqvGen_touch_of_liesOn hz hw
    | symm z w _ ih => exact .symm _ _ (ih hw hz)
    | trans z w v _ _ ih₁ ih₂ =>
      obtain ⟨u, hu⟩ := P.exists_liesOn Q w
      exact .trans _ _ _ (ih₁ hz hu) (ih₂ hu hw)
  · intro h
    have h1 := Relation.EqvGen.eq_of_forall_eq (fun x => {v | ∃ u, P.LiesOn Q u x ∧
      (P.record.toCobordism.glue Q.record.toCobordism).r u v}) (fun x y hxy => ?_) h
    · have h2 : z ∈ {v | ∃ u, P.LiesOn Q u x ∧
          (P.record.toCobordism.glue Q.record.toCobordism).r u v} := ⟨z, hz, .refl z⟩
      rw [h1] at h2
      obtain ⟨u, hu, huz⟩ := h2
      exact .trans _ _ _ (.symm _ _ huz) (glue_of_liesOn hu hw)
    · obtain ⟨p, q, hpq, rfl, rfl⟩ := hxy
      ext v
      constructor
      · rintro ⟨u, hu, huv⟩
        exact ⟨_, Or.inr ⟨q, rfl, rfl⟩, .trans _ _ _
          (hpq ▸ glue_of_liesOn (Or.inl ⟨p, rfl, rfl⟩) hu) huv⟩
      · rintro ⟨u, hu, huv⟩
        exact ⟨_, Or.inl ⟨p, rfl, rfl⟩, .trans _ _ _
          (hpq ▸ glue_of_liesOn (Or.inr ⟨q, rfl, rfl⟩) hu) huv⟩

/-- The highest genus of the record on the ports of a piece is the genus of the piece. -/
theorem sup_genus_ports (P : Pieces O O' I) (x : Port O O') :
    (P.ports (P.piece x)).sup P.record.toCobordism.genus = P.genus (P.piece x) := by
  rw [← cls_record]
  exact P.record.toCobordism.sup_genus_cls x

open Classical in
/-- The pieces `R` are those of the stack of `P` and `Q`, and `f` sends a piece of one of the two
surfaces to the piece of the stack that contains it. -/
structure IsStack (P : Pieces O O' I) (Q : Pieces O' O'' J) (R : Pieces O O'' L)
    (f : I ⊕ J → L) : Prop where
  surjective : Function.Surjective f
  eq_iff : ∀ x y, f x = f y ↔ Relation.EqvGen (P.Touch Q) x y
  piece_eq : ∀ x y, P.LiesOn Q (keepPort O' x) y → R.piece x = f y
  weight_eq : ∀ l, R.weight l = ∑ x with f x = l, Sum.elim P.weight Q.weight x

variable {R : Pieces O O'' L} {f : I ⊕ J → L}

/-- A piece connected to a piece with a port has a port. -/
theorem IsStack.exists_liesOn_of_eq (h : P.IsStack Q R f) {z : Mid O O' O''} {x y : I ⊕ J}
    (hz : P.LiesOn Q z y) (hxy : f x = f y) : ∃ w, P.LiesOn Q w x := by
  by_contra hx
  have hx' := not_exists.1 hx
  exact hx' z (eq_of_eqvGen_touch ((h.eq_iff _ _).1 hxy) hx' ▸ hz)

open Classical in
/-- The weight of a glued component is the sum of the weights of its pieces. -/
theorem IsStack.glueWeight_eq (h : P.IsStack Q R f) {z : Mid O O' O''} {y : I ⊕ J}
    (hz : P.LiesOn Q z y) :
    P.record.toCobordism.glueWeight Q.record.toCobordism
      (P.record.toCobordism.glueCls Q.record.toCobordism z) = R.weight (f y) := by
  rw [h.weight_eq, Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter,
    ← Finset.sum_filter]
  unfold glueWeight
  rw [sum_image_cls, sum_image_cls]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_glueCls]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ((h.eq_iff _ _).2 ((glue_record_iff hz (Or.inl ⟨p, rfl, rfl⟩)).1 hp)).symm
      · intro hi
        obtain ⟨w, hw⟩ := h.exists_liesOn_of_eq hz hi
        rcases hw with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
        · exact ⟨p, (glue_record_iff hz (Or.inl ⟨p, rfl, hp⟩)).2 ((h.eq_iff _ _).1 hi.symm),
            (Sum.inl.inj hp).symm⟩
        · exact absurd hq Sum.inl_ne_inr
    · obtain ⟨w, hw⟩ := h.exists_liesOn_of_eq hz (Finset.mem_filter.1 hi).2
      rcases hw with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
      · rw [Sum.inl.inj hp]
        exact congrArg (partWeight O O' · _) (P.sup_genus_ports p)
      · exact absurd hq Sum.inl_ne_inr
  · refine Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_glueCls]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ((h.eq_iff _ _).2 ((glue_record_iff hz (Or.inr ⟨q, rfl, rfl⟩)).1 hq)).symm
      · intro hi
        obtain ⟨w, hw⟩ := h.exists_liesOn_of_eq hz hi
        rcases hw with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
        · exact absurd hp Sum.inr_ne_inl
        · exact ⟨q, (glue_record_iff hz (Or.inr ⟨q, rfl, hq⟩)).2 ((h.eq_iff _ _).1 hi.symm),
            (Sum.inr.inj hq).symm⟩
    · obtain ⟨w, hw⟩ := h.exists_liesOn_of_eq hz (Finset.mem_filter.1 hi).2
      rcases hw with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
      · exact absurd hp Sum.inr_ne_inl
      · rw [Sum.inr.inj hq]
        exact congrArg (partWeight O' O'' · _) (Q.sup_genus_ports q)

omit [Fintype I] in
/-- The genus of a piece without ports, in terms of its weight. -/
theorem weight_of_notMem_range (P : Pieces O O' I) {i : I} (hi : i ∉ Set.range P.piece) :
    P.weight i = 2 - 2 * (P.genus i : ℤ) := by
  have h : P.ports i = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hi ⟨x, P.mem_ports.1 hx⟩
  unfold weight partWeight circleCount pointCount
  rw [h]
  simp

/-- The closed components of the record without dots are the pieces without ports. -/
theorem closed_toCobordism_record (P : Pieces O O' I) [DecidablePred (· ∉ Set.range P.piece)] :
    P.record.toCobordism.closed = ∑ i with i ∉ Set.range P.piece, {P.genus i} := by
  change P.record.closed.map Prod.fst = _
  rw [closed_record]
  exact map_sum (Multiset.mapAddMonoidHom Prod.fst) _ _

variable [Fintype L]

/-- The record of the stack, without dots, is the composite of the two records. -/
theorem IsStack.toCobordism_comp (h : P.IsStack Q R f) :
    P.record.toCobordism.comp Q.record.toCobordism = R.record.toCobordism := by
  classical
  have hkeep : ∀ x : Port O O'', ∃ y, P.LiesOn Q (keepPort O' x) y ∧ R.piece x = f y := fun x => by
    obtain ⟨y, hy⟩ := P.exists_liesOn Q (keepPort O' x)
    exact ⟨y, hy, h.piece_eq x y hy⟩
  refine ext_of_weight (fun x x' => ?_) (fun x => ?_) ?_
  · obtain ⟨y, hy, hxy⟩ := hkeep x
    obtain ⟨y', hy', hxy'⟩ := hkeep x'
    change (P.record.toCobordism.glue Q.record.toCobordism).r _ _ ↔ R.piece x = R.piece x'
    rw [glue_record_iff hy hy', hxy, hxy', h.eq_iff]
  · obtain ⟨y, hy, hxy⟩ := hkeep x
    rw [weight_comp, h.glueWeight_eq hy, ← hxy]
    change _ = partWeight O O'' (R.genus (R.piece x)) (R.record.toCobordism.cls x)
    rw [cls_record]
    rfl
  · change P.record.toCobordism.closed + Q.record.toCobordism.closed + Multiset.map _ _ = _
    rw [closed_toCobordism_record, closed_toCobordism_record, closed_toCobordism_record,
      Finset.map_val_eq_sum_singleton, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun l => l ∉ Set.range R.piece)
      fun l => ¬ ∃ z y, P.LiesOn Q z y ∧ f y = l, Finset.filter_filter, Finset.filter_filter]
    congr 1
    · have hport : ∀ x, f x ∉ Set.range R.piece ∧ (¬ ∃ z y, P.LiesOn Q z y ∧ f y = f x) ↔
          ∀ z, ¬ P.LiesOn Q z x := by
        intro x
        constructor
        · exact fun hx z hz => hx.2 ⟨z, x, hz, rfl⟩
        · intro hx
          have hx' : ¬ ∃ z y, P.LiesOn Q z y ∧ f y = f x := by
            rintro ⟨z, y, hz, hy⟩
            obtain ⟨w, hw⟩ := h.exists_liesOn_of_eq hz hy.symm
            exact hx w hw
          refine ⟨?_, hx'⟩
          rintro ⟨w, hw⟩
          obtain ⟨y, hy, hwy⟩ := hkeep w
          exact hx' ⟨_, y, hy, hwy.symm.trans hw⟩
      have hbij : ∑ x with ∀ z, ¬ P.LiesOn Q z x, ({Sum.elim P.genus Q.genus x} : Multiset ℕ) =
          ∑ l with l ∉ Set.range R.piece ∧ ¬ ∃ z y, P.LiesOn Q z y ∧ f y = l, {R.genus l} := by
        refine Finset.sum_bij (fun x _ => f x) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
          (fun l hl => ?_) fun x hx => ?_
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hport x).2 (Finset.mem_filter.1 hx).2⟩
        · exact eq_of_eqvGen_touch ((h.eq_iff _ _).1 hxy) (Finset.mem_filter.1 hx).2
        · obtain ⟨x, rfl⟩ := h.surjective l
          exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hport x).1 (Finset.mem_filter.1 hl).2⟩,
            rfl⟩
        · have hx1 := (Finset.mem_filter.1 hx).2
          have hx2 := h.weight_eq (f x)
          have hx3 : (Finset.univ.filter fun y => f y = f x) = {x} := by
            ext y
            rw [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hy => (eq_of_eqvGen_touch ((h.eq_iff _ _).1 hy.2.symm) hx1).symm,
              fun hy => ⟨Finset.mem_univ _, congrArg f hy⟩⟩
          rw [hx3, Finset.sum_singleton, weight_of_notMem_range R ((hport x).2 hx1).1] at hx2
          rcases x with i | j
          · rw [Sum.elim_inl, weight_of_notMem_range P (notMem_range_inl.1 hx1)] at hx2
            rw [Sum.elim_inl, show P.genus i = R.genus (f (Sum.inl i)) by omega]
          · rw [Sum.elim_inr, weight_of_notMem_range Q (notMem_range_inr.1 hx1)] at hx2
            rw [Sum.elim_inr, show Q.genus j = R.genus (f (Sum.inr j)) by omega]
      rw [← hbij]
      symm
      rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [notMem_range_inl, notMem_range_inr]
      rfl
    · have hmem : ∀ (x : Port O O'') {z : Mid O O' O''} {y : I ⊕ J}, P.LiesOn Q z y →
          (keepPort O' x ∈ P.record.toCobordism.glueCls Q.record.toCobordism z ↔
            R.piece x = f y) := by
        intro x z y hz
        obtain ⟨y', hy', hx⟩ := hkeep x
        rw [mem_glueCls, glue_record_iff hz hy', hx, ← h.eq_iff]
        exact eq_comm
      have hcls : ∀ {z : Mid O O' O''} {y : I ⊕ J}, P.LiesOn Q z y →
          (Finset.univ.filter fun w => ∃ y', P.LiesOn Q w y' ∧ f y' = f y) =
            P.record.toCobordism.glueCls Q.record.toCobordism z := by
        intro z y hz
        ext w
        rw [Finset.mem_filter, mem_glueCls]
        constructor
        · rintro ⟨-, y', hy', hyy⟩
          exact (glue_record_iff hz hy').2 ((h.eq_iff _ _).1 hyy.symm)
        · intro hw
          obtain ⟨y', hy'⟩ := P.exists_liesOn Q w
          exact ⟨Finset.mem_univ w, y', hy',
            ((h.eq_iff _ _).2 ((glue_record_iff hz hy').1 hw)).symm⟩
      symm
      refine Finset.sum_bij (fun l _ => Finset.univ.filter fun w => ∃ y, P.LiesOn Q w y ∧ f y = l)
        (fun l hl => ?_) (fun l hl l' hl' hll => ?_) (fun K hK => ?_) fun l hl => ?_
      · obtain ⟨hl, hl'⟩ := (Finset.mem_filter.1 hl).2
        obtain ⟨z, y, hz, rfl⟩ := not_not.1 hl'
        rw [hcls hz]
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z),
          fun x hx => hl ⟨x, (hmem x hz).1 hx⟩⟩
      · obtain ⟨z, y, hz, rfl⟩ := not_not.1 (Finset.mem_filter.1 hl).2.2
        have hz' : z ∈ Finset.univ.filter fun w => ∃ y, P.LiesOn Q w y ∧ f y = l' :=
          hll ▸ Finset.mem_filter.2 ⟨Finset.mem_univ z, y, hz, rfl⟩
        obtain ⟨-, y', hy', rfl⟩ := Finset.mem_filter.1 hz'
        exact (h.eq_iff _ _).2 (eqvGen_touch_of_liesOn hz hy')
      · obtain ⟨hK, hK'⟩ := Finset.mem_filter.1 hK
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨y, hz⟩ := P.exists_liesOn Q z
        refine ⟨f y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, not_not.2 ⟨z, y, hz, rfl⟩⟩,
          hcls hz⟩
        rintro ⟨x, hx⟩
        exact hK' x ((hmem x hz).2 hx)
      · obtain ⟨hl, hl'⟩ := (Finset.mem_filter.1 hl).2
        obtain ⟨z, y, hz, rfl⟩ := not_not.1 hl'
        rw [hcls hz, glueGenus_of_forall_keepPort_notMem _ _ _ fun x hx => hl ⟨x, (hmem x hz).1 hx⟩,
          h.glueWeight_eq hz, weight_of_notMem_range R hl]
        congr
        omega

/-- The surface in which every dot is replaced by `N` handles, so that no dots are left. -/
def solid (N : ℕ) (P : Pieces O O' I) : Pieces O O' I :=
  { P with
    genus := fun i => P.genus i + N * P.dots i
    dots := fun _ => 0 }

omit [Fintype I] in
/-- A handle lowers the weight of a piece by two. -/
theorem weight_solid (N : ℕ) (P : Pieces O O' I) (i : I) :
    (P.solid N).weight i = P.weight i - 2 * N * P.dots i := by
  refine (DottedCobordism.partWeight_add (P.genus i) (N * P.dots i) (P.ports i)).trans ?_
  unfold weight
  push_cast
  ring

/-- Replacing the dots of the record by handles. -/
theorem weigh_record (N : ℕ) (P : Pieces O O' I) :
    P.record.weigh N = (P.solid N).record.toCobordism := by
  classical
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_
  rw [closed_toCobordism_record]
  change P.record.closed.map _ = _
  rw [closed_record]
  exact map_sum (Multiset.mapAddMonoidHom fun c : ℕ × ℕ => c.1 + N * c.2) _ _

open Classical in
/-- **The record of the stack of two surfaces is the composite of their records.** -/
theorem IsStack.record_comp (h : P.IsStack Q R f)
    (hdots : ∀ l, R.dots l = ∑ x with f x = l, Sum.elim P.dots Q.dots x) :
    P.record.comp Q.record = R.record := by
  refine DottedCobordism.eq_of_weigh_eq fun N => ?_
  rw [DottedCobordism.weigh_comp, weigh_record, weigh_record, weigh_record]
  refine IsStack.toCobordism_comp (f := f) ⟨h.surjective, h.eq_iff, h.piece_eq, fun l => ?_⟩
  rw [weight_solid, h.weight_eq, hdots, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with i | j
  · exact (P.weight_solid N i).symm
  · exact (Q.weight_solid N j).symm

omit [Fintype J] [Fintype L] in
/-- The degree of the record is the sum of the weights of the pieces, minus twice the number of
dots. -/
theorem deg_record (P : Pieces O O' I) :
    P.record.deg = ∑ i, (P.weight i - 2 * (P.dots i : ℤ)) := by
  classical
  have h : ∀ i, P.weight i - 2 * (P.dots i : ℤ) = (P.solid 1).weight i := fun i => by
    rw [weight_solid]
    push_cast
    ring
  rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree, weigh_record,
    Finset.sum_congr rfl fun i _ => h i]
  unfold Cobordism.degree
  rw [closed_toCobordism_record, sum_image_cls, ← Finset.map_val_eq_sum_singleton, Multiset.map_map,
    ← Finset.sum_filter_not_add_sum_filter Finset.univ fun i => i ∉ Set.range (P.solid 1).piece]
  refine congrArg₂ (· + ·) (Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_)
    (Finset.sum_congr rfl fun i hi => ?_)
  · rw [Finset.mem_image, Finset.mem_filter, not_not]
    exact ⟨fun ⟨x, _, hx⟩ => ⟨Finset.mem_univ i, x, hx⟩,
      fun ⟨_, x, hx⟩ => ⟨x, Finset.mem_univ x, hx⟩⟩
  · obtain ⟨x, rfl⟩ := not_not.1 (Finset.mem_filter.1 hi).2
    exact congrArg (partWeight O O' · _) ((P.solid 1).sup_genus_ports x)
  · exact ((P.solid 1).weight_of_notMem_range (Finset.mem_filter.1 hi).2).symm

end ComparisonTheorems.WehrliEmbedded.Pieces
