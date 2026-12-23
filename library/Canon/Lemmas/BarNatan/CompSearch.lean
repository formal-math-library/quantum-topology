import Canon.Lemmas.BarNatan.Degree

/-!
# Composites of cobordisms by a partition of the ports

The components of a composite of two cobordisms are the classes of a generated equivalence
relation on the ports of the stack, decided in `BarNatan.decEqvGen` by a search that runs for as
many rounds as there are ports.  This file gives a second way to evaluate the same composite:
the ports are taken one at a time and each is merged with the parts found so far that hold a
port related to it (`BarNatan.searchParts`), so that every pair of ports is compared at most
twice and one list of parts serves all ports.  The cobordism `BarNatan.Cobordism.compSearch` is
the composite `BarNatan.Cobordism.comp` with its components, genera and closed components
computed in this way (`BarNatan.Cobordism.comp_eq_compSearch`); identities between explicit
composites are decided much faster on it.  The genera are skipped when
`BarNatan.Cobordism.gluesPlanar` finds, by counting components and circles (the degree is
additive), that they all vanish.
-/

namespace BarNatan

section Search

variable {X : Type*}

/-- The parts of a list into which a relation joins its members: the first member is merged
with the parts of the rest that hold a point it is related to. -/
def searchParts (R : X → X → Prop) [DecidableRel R] : List X → List (List X)
  | [] => []
  | x :: xs =>
    (x :: ((searchParts R xs).filter fun K => K.any fun y => decide (R x y)).flatten) ::
      (searchParts R xs).filter fun K => !K.any fun y => decide (R x y)

/-- Every member of the list lies in one of the parts. -/
theorem exists_mem_searchParts (R : X → X → Prop) [DecidableRel R] :
    ∀ (L : List X), ∀ a ∈ L, ∃ K ∈ searchParts R L, a ∈ K
  | [], a, ha => absurd ha List.not_mem_nil
  | x :: xs, a, ha => by
    rw [searchParts]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
    obtain ⟨K, hK, haK⟩ := exists_mem_searchParts R xs a ha
    by_cases h : (K.any fun y => decide (R x y)) = true
    · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _
        (List.mem_flatten.2 ⟨K, List.mem_filter.2 ⟨hK, h⟩, haK⟩)⟩
    · exact ⟨K, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hK, by simp [h]⟩), haK⟩

/-- Two points of one part are related by the generated equivalence relation. -/
theorem eqvGen_of_mem_searchParts (R : X → X → Prop) [DecidableRel R] :
    ∀ (L : List X), ∀ K ∈ searchParts R L, ∀ a ∈ K, ∀ b ∈ K, Relation.EqvGen R a b
  | [], _, hK, _, _, _, _ => absurd hK List.not_mem_nil
  | x :: xs, K, hK, a, ha, b, hb => by
    rw [searchParts, List.mem_cons] at hK
    rcases hK with rfl | hK
    · have h : ∀ c ∈ (x :: ((searchParts R xs).filter
          fun K => K.any fun y => decide (R x y)).flatten), Relation.EqvGen R x c := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact Relation.EqvGen.refl c
        obtain ⟨K', hK', hcK⟩ := List.mem_flatten.1 hc
        obtain ⟨hK₁, hK₂⟩ := List.mem_filter.1 hK'
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hK₂
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (of_decide_eq_true hxy))
          (eqvGen_of_mem_searchParts R xs K' hK₁ y hy c hcK)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h a ha)) (h b hb)
    · exact eqvGen_of_mem_searchParts R xs K (List.mem_filter.1 hK).1 a ha b hb

/-- For a symmetric relation a part holds every member of the list related to one of its
points. -/
theorem mem_of_mem_searchParts (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x) :
    ∀ (L : List X), ∀ K ∈ searchParts R L, ∀ a ∈ K, ∀ b ∈ L, R a b → b ∈ K
  | [], _, hK, _, _, _, _, _ => absurd hK List.not_mem_nil
  | x :: xs, K, hK, a, ha, b, hb, hab => by
    rw [searchParts, List.mem_cons] at hK
    rcases hK with rfl | hK
    · rcases List.mem_cons.1 hb with hbx | hbs
      · exact hbx ▸ List.mem_cons_self
      refine List.mem_cons_of_mem _ ?_
      rcases List.mem_cons.1 ha with rfl | ha
      · obtain ⟨K', hK', hbK⟩ := exists_mem_searchParts R xs b hbs
        exact List.mem_flatten.2 ⟨K', List.mem_filter.2
          ⟨hK', List.any_eq_true.2 ⟨b, hbK, decide_eq_true hab⟩⟩, hbK⟩
      · obtain ⟨K', hK', haK⟩ := List.mem_flatten.1 ha
        exact List.mem_flatten.2 ⟨K', hK',
          mem_of_mem_searchParts R hR xs K' (List.mem_filter.1 hK').1 a haK b hbs hab⟩
    · obtain ⟨hK₁, hK₂⟩ := List.mem_filter.1 hK
      rcases List.mem_cons.1 hb with rfl | hb
      · have h : (K.any fun y => decide (R b y)) = true :=
          List.any_eq_true.2 ⟨a, ha, decide_eq_true (hR a b hab)⟩
        simp [h] at hK₂
      · exact mem_of_mem_searchParts R hR xs K hK₁ a ha b hb hab

/-- For a symmetric relation and a list of all points, a part holds a point exactly when it
holds the points equivalent to it. -/
theorem mem_iff_of_eqvGen (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x)
    {L : List X} (hL : ∀ a, a ∈ L) {u v : X} (huv : Relation.EqvGen R u v) :
    ∀ K ∈ searchParts R L, u ∈ K ↔ v ∈ K := by
  intro K hK
  induction huv with
  | rel u v huv =>
    exact ⟨fun hu => mem_of_mem_searchParts R hR L K hK u hu v (hL v) huv,
      fun hv => mem_of_mem_searchParts R hR L K hK v hv u (hL u) (hR u v huv)⟩
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For a symmetric relation and a list of all points, the parts through a point make up its
class for the generated equivalence relation. -/
theorem mem_searchParts_iff (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x)
    {L : List X} (hL : ∀ a, a ∈ L) (x y : X) :
    (∃ K ∈ searchParts R L, x ∈ K ∧ y ∈ K) ↔ Relation.EqvGen R x y := by
  refine ⟨fun ⟨K, hK, hx, hy⟩ => eqvGen_of_mem_searchParts R L K hK x hx y hy, fun h => ?_⟩
  obtain ⟨K, hK, hx⟩ := exists_mem_searchParts R L x (hL x)
  exact ⟨K, hK, hx, (mem_iff_of_eqvGen R hR hL h K hK).1 hx⟩

variable [DecidableEq X] {β : Type*}

/-- The value of `f` at the part of a point, taken at that part itself so that all its points
share one evaluation. -/
def searchAt (R : X → X → Prop) [DecidableRel R] (f : Finset X → β) (L : List X) (x : X) : β :=
  match (searchParts R L).find? fun K => decide (x ∈ K) with
  | some K => f K.toFinset
  | none => f ∅

variable [Fintype X]

/-- For a symmetric relation and a list of all points, `searchAt` takes the value at the class
of the generated equivalence relation. -/
theorem searchAt_eq (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x)
    (f : Finset X → β) {L : List X} (hL : ∀ a, a ∈ L) (x : X)
    [DecidablePred (Relation.EqvGen R x)] :
    searchAt R f L x = f (Finset.univ.filter (Relation.EqvGen R x)) := by
  unfold searchAt
  split
  · next K h =>
    have hxK : x ∈ K := by simpa using List.find?_some h
    refine congrArg f (Finset.ext fun y => ?_)
    rw [List.mem_toFinset, Finset.mem_filter, ← mem_searchParts_iff R hR hL x y]
    refine ⟨fun hy => ⟨Finset.mem_univ y, K, List.mem_of_find?_eq_some h, hxK, hy⟩, fun hy => ?_⟩
    have hxy := (mem_searchParts_iff R hR hL x y).1 hy.2
    exact (mem_iff_of_eqvGen R hR hL hxy K (List.mem_of_find?_eq_some h)).1 hxK
  · next h =>
    obtain ⟨K, hK, hx⟩ := exists_mem_searchParts R L x (hL x)
    simpa [hx] using List.find?_eq_none.1 h K hK

/-- The value of `f` at the class of a point for the equivalence relation generated by a
symmetric relation, found with the parts; it does not depend on the order in which the points
are taken. -/
def searchValue (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x)
    (f : Finset X → β) (x : X) : β :=
  Quotient.hrecOn (motive := fun (s : Multiset X) => (∀ a, a ∈ s) → β)
    (Finset.univ : Finset X).val (fun L _ => searchAt R f L x)
    (fun L L' h => Function.hfunext (by rw [Quotient.sound h]) fun hL hL' _ => heq_of_eq
      (by classical rw [searchAt_eq R hR f hL x, searchAt_eq R hR f hL' x]))
    Finset.mem_univ

/-- The value found with the parts is that at the set of equivalent points. -/
theorem searchValue_eq (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x)
    (f : Finset X → β) (x : X) [DecidablePred (Relation.EqvGen R x)] :
    searchValue R hR f x = f (Finset.univ.filter (Relation.EqvGen R x)) := by
  unfold searchValue
  generalize (Finset.mem_univ : ∀ a : X, a ∈ (Finset.univ : Finset X)) = h0
  revert h0
  exact Quotient.inductionOn (motive := fun (s : Multiset X) => ∀ hs : ∀ a, a ∈ s,
    Quotient.hrecOn (motive := fun (s : Multiset X) => (∀ a, a ∈ s) → β) s
      (fun L _ => searchAt R f L x)
      (fun L L' h => Function.hfunext (by rw [Quotient.sound h]) fun hL hL' _ => heq_of_eq
        (by classical rw [searchAt_eq R hR f hL x, searchAt_eq R hR f hL' x])) hs =
      f (Finset.univ.filter (Relation.EqvGen R x))) (Finset.univ : Finset X).val
    fun L hL => searchAt_eq R hR f hL x

end Search

section Circles

variable {k : ℕ}

/-- The number of distinct values of a function on a set is that of the points at which it takes
a value not taken at an earlier point. -/
theorem card_image_eq_card_firsts {α β : Type*} [LinearOrder α] [DecidableEq β] (S : Finset α)
    (f : α → β) :
    (S.image f).card = (S.filter fun i => ∀ j ∈ S, j < i → f j ≠ f i).card := by
  rw [← Finset.card_image_of_injOn
    (s := S.filter fun i => ∀ j ∈ S, j < i → f j ≠ f i) (f := f) ?_]
  · refine congrArg Finset.card (Finset.Subset.antisymm (fun b hb => ?_)
      (Finset.image_subset_image (Finset.filter_subset _ _)))
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hne : (S.filter fun j => f j = f a).Nonempty := ⟨a, by simp [ha]⟩
    obtain ⟨hm, hf⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    refine Finset.mem_image.2
      ⟨(S.filter fun j => f j = f a).min' hne, Finset.mem_filter.2 ⟨hm, fun j hj hlt he => ?_⟩, hf⟩
    exact absurd (Finset.min'_le (S.filter fun j => f j = f a) j (by simp [hj, he, hf]))
      (not_le.2 hlt)
  · intro i hi j hj h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact absurd h (hj.2 i hi.1 hl)
    · rfl
    · exact absurd h.symm (hi.2 j hj.1 hl)

/-- The number of circles among the ports in a set, each circle through boundary points being
counted at the first of them. -/
def circleCountSearch (O O' : Smoothing k) (K : Finset (Port O O')) : ℕ :=
  (Finset.univ.filter fun i : Fin k =>
      Sum.inl i ∈ K ∧ ∀ j, j < i → Sum.inl j ∈ K → ¬ O.SameCircle O' j i).card +
    (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ K).card

/-- Counting the circles at their first points gives their number. -/
theorem circleCountSearch_eq (O O' : Smoothing k) (K : Finset (Port O O')) :
    circleCountSearch O O' K = circleCount O O' K := by
  unfold circleCountSearch circleCount
  refine congrArg (· + _) ?_
  rw [card_image_eq_card_firsts]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  refine ⟨fun h hj hlt he => h hlt hj ?_, fun h hlt hj hs => h hj hlt ?_⟩
  · have hi : i ∈ Finset.univ.filter (O.SameCircle O' i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, (Smoothing.sameCircle_equivalence O O').refl i⟩
    rw [← he] at hi
    exact (Finset.mem_filter.1 hi).2
  · exact Finset.filter_congr fun _ _ =>
      ⟨fun hx => (Smoothing.sameCircle_equivalence O O').trans
          ((Smoothing.sameCircle_equivalence O O').symm hs) hx,
        fun hx => (Smoothing.sameCircle_equivalence O O').trans hs hx⟩

/-- The weight of a surface with the circles counted at their first points. -/
def partWeightSearch (O O' : Smoothing k) (g : ℕ) (K : Finset (Port O O')) : ℤ :=
  2 - 2 * g - circleCountSearch O O' K - (pointCount K / 2 : ℕ)

/-- Counting the circles at their first points does not change the weight. -/
theorem partWeightSearch_eq (O O' : Smoothing k) (g : ℕ) (K : Finset (Port O O')) :
    partWeightSearch O O' g K = partWeight O O' g K := by
  rw [partWeightSearch, circleCountSearch_eq, partWeight]

end Circles

namespace Cobordism

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The adjacency of the ports of a stack of two cobordisms is symmetric. -/
theorem glueAdj_symm (C : Cobordism O O') (C' : Cobordism O' O'') (x y : Mid O O' O'')
    (h : C.glueAdj C' x y) : C.glueAdj C' y x :=
  h.imp (fun ⟨p, hp, q, hq, h⟩ => ⟨q, hq, p, hp, C.rel.symm h⟩)
    fun ⟨p, hp, q, hq, h⟩ => ⟨q, hq, p, hp, C'.rel.symm h⟩

/-- The ports of the stack on the component of the glued surface through `z`, found with the
parts. -/
def searchCls (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'') :
    Finset (Mid O O' O'') :=
  searchValue (C.glueAdj C') (C.glueAdj_symm C') id z

/-- The parts give the components of the glued surface. -/
theorem searchCls_eq_glueCls (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'') :
    C.searchCls C' z = C.glueCls C' z := by
  classical
  rw [searchCls, searchValue_eq]
  exact Finset.filter_congr fun _ _ => Iff.rfl

/-- The ports found from `z` are those on the component of the glued surface through `z`. -/
theorem mem_searchCls (C : Cobordism O O') (C' : Cobordism O' O'') (z y : Mid O O' O'') :
    y ∈ C.searchCls C' z ↔ (C.glue C').r z y := by
  rw [searchCls_eq_glueCls, glueCls, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

/-- The genus of a component of the glued surface, with the circles counted at their first
points. -/
def glueGenusSearch (C : Cobordism O O') (C' : Cobordism O' O'') (K : Finset (Mid O O' O'')) : ℕ :=
  (1 - ((pointCount K / 2 : ℕ) +
      ((((Finset.univ.filter fun p => lowPort O'' p ∈ K).image C.cls).sum
          fun r => partWeightSearch O O' (r.sup C.genus) r) +
        (((Finset.univ.filter fun p => upPort O p ∈ K).image C'.cls).sum
          fun r => partWeightSearch O' O'' (r.sup C'.genus) r)) +
      circleCountSearch O O'' (Finset.univ.filter fun x => keepPort O' x ∈ K)) / 2).toNat

/-- The genus found with the circles counted at their first points is that of the component. -/
theorem glueGenusSearch_eq (C : Cobordism O O') (C' : Cobordism O' O'')
    (K : Finset (Mid O O' O'')) : C.glueGenusSearch C' K = C.glueGenus C' K := by
  simp only [glueGenusSearch, glueGenus, glueWeight, partWeightSearch_eq, circleCountSearch_eq]

/-- The genus of the component of the glued surface through `z`, computed once for each part. -/
def searchGenus (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'') : ℕ :=
  searchValue (C.glueAdj C') (C.glueAdj_symm C') (C.glueGenusSearch C') z

/-- The genus found with the parts is that of the component of the glued surface. -/
theorem searchGenus_eq (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'') :
    C.searchGenus C' z = C.glueGenus C' (C.glueCls C' z) := by
  classical
  rw [searchGenus, searchValue_eq, glueGenusSearch_eq]
  exact congrArg (C.glueGenus C') (Finset.filter_congr fun _ _ => Iff.rfl)

/-- Whether `i` is the least of the boundary points met in `n` double steps from `j` along the
arcs of two smoothings. -/
def circleLeast (O O' : Smoothing k) (i : Fin k) : ℕ → Fin k → Bool
  | 0, _ => true
  | n + 1, j => Nat.ble i j && (Nat.ble i (O.pair j) && circleLeast O O' i n (O.turn O' j))

/-- The number of circles through the boundary points, counted by their least points. -/
def circleNum (O O' : Smoothing k) : ℕ :=
  (Finset.univ.filter fun i => circleLeast O O' i k i = true).card

/-- A walk sees exactly the first points of the two iterates. -/
theorem circleLeast_iff (O O' : Smoothing k) (i : Fin k) :
    ∀ (n : ℕ) (j : Fin k), circleLeast O O' i n j = true ↔
      ∀ m < n, i ≤ (O.turn O')^[m] j ∧ i ≤ O.pair ((O.turn O')^[m] j)
  | 0, j => by simp [circleLeast]
  | n + 1, j => by
    simp only [circleLeast, Bool.and_eq_true, circleLeast_iff O O' i n, Nat.ble_eq,
      Fin.val_fin_le]
    constructor
    · rintro ⟨h₁, h₂, h⟩ (_ | m) hm
      · exact ⟨h₁, h₂⟩
      · exact h m (Nat.lt_of_succ_lt_succ hm)
    · exact fun h => ⟨(h 0 n.succ_pos).1, (h 0 n.succ_pos).2,
        fun m hm => h (m + 1) (Nat.succ_lt_succ hm)⟩

/-- The least points count the circles. -/
theorem circleNum_eq (O O' : Smoothing k) :
    circleNum O O' = (Finset.univ.image fun i => Finset.univ.filter (O.SameCircle O' i)).card := by
  have heq := Smoothing.sameCircle_equivalence O O'
  have hmin : ∀ i, circleLeast O O' i k i = true ↔ ∀ j, O.SameCircle O' i j → i ≤ j := by
    intro i
    rw [circleLeast_iff]
    exact ⟨fun h j ⟨n, hn⟩ => hn.elim (fun e => e ▸ (h n n.isLt).1) fun e => e ▸ (h n n.isLt).2,
      fun h m hm => ⟨h _ ⟨⟨m, hm⟩, Or.inl rfl⟩, h _ ⟨⟨m, hm⟩, Or.inr rfl⟩⟩⟩
  rw [card_image_eq_card_firsts, circleNum]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies, hmin]
  refine ⟨fun h j hj he => absurd (h j ?_) (not_le.2 hj),
    fun h j hij => not_lt.1 fun hj => h j hj ?_⟩
  · have hi : i ∈ Finset.univ.filter (O.SameCircle O' i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, heq.refl i⟩
    rw [← he] at hi
    exact heq.symm (Finset.mem_filter.1 hi).2
  · exact Finset.filter_congr fun _ _ => ⟨heq.trans hij, heq.trans (heq.symm hij)⟩

/-- Whether two cobordisms of genus `0` glue to components of genus `0`, none of them closed:
the middle loops reach the ports of the composite, and the numbers of components and circles
are those of such a composite. -/
def gluesPlanar (C : Cobordism O O') (C' : Cobordism O' O'') : Bool :=
  decide ((∀ x, C.genus x = 0) ∧ (∀ y, C'.genus y = 0) ∧
    (∀ l : O'.Loop, ∃ x, keepPort O' x ∈ C.searchCls C' (Sum.inr (Sum.inr (Sum.inl l)))) ∧
    2 * ((Finset.univ.image C.cls).card + (Finset.univ.image C'.cls).card) + circleNum O O'' =
      2 * (Finset.univ.image fun x => C.searchCls C' (keepPort O' x)).card +
        (circleNum O O' + circleNum O' O'' + 2 * Fintype.card O'.Loop +
          (Finset.univ.filter fun i : Fin k => Even (i : ℕ)).card))

/-- The sum of the weights of the components of a cobordism, by numbers of components, circles
and loops. -/
theorem sum_partWeight_eq_circleNum (C : Cobordism O O') :
    ∑ r ∈ Finset.univ.image C.cls, partWeight O O' (r.sup C.genus) r =
      2 * ((Finset.univ.image C.cls).card : ℤ) -
        2 * ((∑ r ∈ Finset.univ.image C.cls, r.sup C.genus : ℕ) : ℤ) - (circleNum O O' : ℤ) -
        (Fintype.card O.Loop + Fintype.card O'.Loop : ℕ) -
        ((Finset.univ.filter fun i : Fin k => Even (i : ℕ)).card : ℤ) := by
  rw [sum_partWeight C Finset.univ fun _ _ y _ => Finset.mem_univ y, circleNum_eq]
  simp only [Finset.mem_univ, Finset.filter_true_of_mem, and_true, implies_true,
    Finset.card_univ, Fintype.card_sum]

/-- The degree of a cobordism, evaluated by the numbers of components, circles and loops. -/
def degreeNum (C : Cobordism O O') : ℤ :=
  2 * ((Finset.univ.image C.cls).card : ℤ) -
      2 * ((∑ r ∈ Finset.univ.image C.cls, r.sup C.genus : ℕ) : ℤ) - (circleNum O O' : ℤ) -
      (Fintype.card O.Loop + Fintype.card O'.Loop : ℕ) -
      ((Finset.univ.filter fun i : Fin k => Even (i : ℕ)).card : ℤ) +
    (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum

/-- The degree found from these numbers is the degree. -/
theorem degreeNum_eq (C : Cobordism O O') : C.degreeNum = C.degree := by
  rw [degreeNum, degree, sum_partWeight_eq_circleNum]

/-- Cobordisms that pass the test glue to components of genus `0`, none of them closed. -/
theorem genus_comp_of_gluesPlanar {C : Cobordism O O'} {C' : Cobordism O' O''}
    (h : C.gluesPlanar C' = true) :
    (∀ x, (C.comp C').genus x = 0) ∧ (C.comp C').closed = C.closed + C'.closed := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := of_decide_eq_true h
  have hclosed : (C.comp C').closed = C.closed + C'.closed := by
    have hempty : ((Finset.univ.image (C.glueCls C')).filter
        fun K => ∀ x, keepPort O' x ∉ K) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
      rcases z with i | l | l | l
      · exact hx (Sum.inl i) ((mem_glueCls C C').2 ((C.glue C').refl _))
      · exact hx (Sum.inr (Sum.inl l)) ((mem_glueCls C C').2 ((C.glue C').refl _))
      · obtain ⟨x, hl⟩ := h₃ l
        rw [searchCls_eq_glueCls] at hl
        exact hx x hl
      · exact hx (Sum.inr (Sum.inr l)) ((mem_glueCls C C').2 ((C.glue C').refl _))
    change C.closed + C'.closed + _ = _
    rw [hempty]
    simp
  refine ⟨?_, hclosed⟩
  have hP : (Finset.univ.image fun x => C.searchCls C' (keepPort O' x)).card =
      (Finset.univ.image (C.comp C').cls).card := by
    simp only [C.searchCls_eq_glueCls C']
    rw [show (C.comp C').cls = keptPorts O' ∘ fun x => C.glueCls C' (keepPort O' x) from
        funext (C.cls_comp C'), ← Finset.image_image,
      Finset.card_image_of_injOn (f := keptPorts O')]
    intro K₁ h₁' K₂ h₂' hK
    have hkept : ∀ {K}, K ∈ Finset.univ.image (fun x => C.glueCls C' (keepPort O' x)) →
        K ∈ (Finset.univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K := by
      intro K hK'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK'
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun hn => hn x ((mem_glueCls C C').2 ((C.glue C').refl _))⟩
    exact C.keptPorts_injOn C' (hkept (Finset.mem_coe.1 h₁')) (hkept (Finset.mem_coe.1 h₂')) hK
  have hd := C.degree_comp C'
  unfold degree at hd
  rw [hclosed, Multiset.map_add, Multiset.sum_add, sum_partWeight_eq_circleNum,
    sum_partWeight_eq_circleNum, sum_partWeight_eq_circleNum,
    Finset.sum_eq_zero fun r _ => Finset.sup_eq_bot_iff _ _ |>.2 fun p _ => h₁ p,
    Finset.sum_eq_zero fun r _ => Finset.sup_eq_bot_iff _ _ |>.2 fun p _ => h₂ p] at hd
  rw [hP] at h₄
  simp only [Nat.cast_add, Nat.cast_zero] at hd
  have hz : (∑ r ∈ Finset.univ.image (C.comp C').cls, r.sup (C.comp C').genus) = 0 := by omega
  intro x
  have hx := Finset.sum_eq_zero_iff.1 hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  exact Finset.sup_eq_bot_iff _ _ |>.1 hx x ((mem_cls _).2 ((C.comp C').rel.refl x))

/-- The composite of two cobordisms, with its components, genera and closed components computed
with the parts; the genera are not evaluated when the test `BarNatan.Cobordism.gluesPlanar`
shows that they vanish. -/
def compSearch (C : Cobordism O O') (C' : Cobordism O' O'') : Cobordism O O'' where
  rel := Setoid.comap (keepPort O') (C.glue C')
  decRel := fun x y => decidable_of_iff (keepPort O' y ∈ C.searchCls C' (keepPort O' x))
    (C.mem_searchCls C' (keepPort O' x) (keepPort O' y))
  rel_pair := (C.comp C').rel_pair
  rel_pair' := (C.comp C').rel_pair'
  genus := fun x => bif C.gluesPlanar C' then 0 else C.searchGenus C' (keepPort O' x)
  genus_congr := fun x y h => by
    cases C.gluesPlanar C'
    · exact ((C.searchGenus_eq C' _).trans
        ((C.comp C').genus_congr _ _ h)).trans (C.searchGenus_eq C' _).symm
    · rfl
  closed := bif C.gluesPlanar C' then C.closed + C'.closed else C.closed + C'.closed +
    (((Finset.univ.image (C.searchCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
      (C.glueGenus C'))

/-- The composite computed with the parts is the composite. -/
theorem comp_eq_compSearch (C : Cobordism O O') (C' : Cobordism O' O'') :
    C.comp C' = C.compSearch C' := by
  cases hg : C.gluesPlanar C' with
  | true =>
    refine ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
    · simp only [compSearch, hg, cond_true]
      exact (genus_comp_of_gluesPlanar hg).1 x
    · simp only [compSearch, hg, cond_true]
      exact (genus_comp_of_gluesPlanar hg).2
  | false =>
    have h : C.searchCls C' = C.glueCls C' := funext (C.searchCls_eq_glueCls C')
    refine ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
    · simp only [compSearch, hg, cond_false]
      exact (C.searchGenus_eq C' (keepPort O' x)).symm
    · simp only [compSearch, hg, cond_false, h]
      rfl

end Cobordism

end BarNatan
