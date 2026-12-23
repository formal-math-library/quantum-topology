/-
Tests for the ∞-operad AssocRL.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Interval
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.Classification
import Canon.InfinityCat.InfinityOperad.Sanity
import Canon.InfinityCat.LeftModuleOperad
import Canon.Lemmas.FactorizationHomology.AssocRL.ListedOrders

/-!
# Tests for the ∞-operad `AssocRL`

* Multimorphisms.  Over `⟨n⟩` lie `3 ^ n` vertices: there are three colours.  The multimorphisms to
  `M`, `L` and `R` are the linear orders with the conditions of the source.  There is one for each
  linear order of the elements coloured `M` if at most one element is a module, of the colour of the
  target, and none otherwise.
* Examples of edges.  Two algebras have two products, an algebra acts on a module from one side
  only, two modules have no product, and every colour has a unit.
* Composition.  The fibres of a composite are ordered lexicographically.
* Other operads of the library.  The associative ∞-operad is the full suboperad on the colour `M`.
  The ∞-operad of left modules consists of the edges between the colours `M` and `R` that use no
  unit of a module.  The multimorphisms are those of the multicategory `_root_.AssocRL`.
* The ∞-operad.  The map to the nerve of pointed finite sets is an ∞-operad.  It is unital, and it
  is no symmetric monoidal ∞-category.
* Algebras in sets.  They are the monoids with a pointed set at each side, up to isomorphism.
-/

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

universe w

open CategoryTheory InfinityCat Operators

/-! ### Edges and multimorphisms -/

/-- The edges of `assocRL` from `X` to `Y`. -/
abbrev OperadEdge (X Y : Operators.{w}) : Type w :=
  SSet.Edge (X := assocRL.{w}.1) (nerveEquiv.symm X) (nerveEquiv.symm Y)

/-- The edges of `assocRL` are the morphisms of the category of operators. -/
def edgeEquiv (X Y : Operators.{w}) : OperadEdge X Y ≃ (X ⟶ Y) :=
  nerve.homEquiv

/-- The edge made from a morphism corresponds to that morphism. -/
theorem edgeEquiv_edgeMk {X Y : Operators.{w}} (f : X ⟶ Y) : edgeEquiv X Y (nerve.edgeMk f) = f :=
  nerve.homEquiv_edgeMk f

/-- The points over `j`, in the order that an edge gives. -/
abbrev orderedFibre {X Y : Operators.{w}} (e : OperadEdge X Y) (j : Fin Y.card) :
    List (Fin X.card) :=
  (edgeEquiv X Y e).fibre j

/-- For the edge made from a morphism, the ordered points over `j` are those of the morphism. -/
theorem orderedFibre_edgeMk {X Y : Operators.{w}} (f : X ⟶ Y) (j : Fin Y.card) :
    orderedFibre (nerve.edgeMk f) j = f.fibre j :=
  congrArg (fun g : X ⟶ Y => g.fibre j) (edgeEquiv_edgeMk f)

/-- The multimorphisms of `assocRL` from a colouring `σ` of `{1, …, n}` to the colour `c`: the edges
over the map from `⟨n⟩` to `⟨1⟩` that sends only the base point to the base point. -/
abbrev Multimorphism {n : ℕ} (σ : Fin n → Colour) (c : Colour) : Type w :=
  {e : OperadEdge.{w} (of σ) (of ![c]) // assocRL.2.app _ e.edge = (NFin.fold n).edge}

/-- A multimorphism is the list of its inputs in their order. -/
def multimorphismEquiv {n : ℕ} (σ : Fin n → Colour) (c : Colour) :
    Multimorphism.{w} σ c ≃ {l : Listing (Fin n) // IsMultimorphism σ l.1 c} :=
  ((edgeEquiv _ _).subtypeEquiv fun e => by
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    rw [edgeEquiv_edgeMk]
    refine (Eq.congr_left (nerveMap_app_mk₁ forget f)).trans (Iff.trans ?_ funext_iff)
    exact ⟨fun h => mk₁_injective h, fun h => congrArg ComposableArrows.mk₁ h⟩).trans
      (activeEquiv σ c)

/-- The multimorphisms to `M` are the linear orders for which no element is related to an element
coloured `L` or `R`. -/
theorem exists_equiv_linearOrder_M {n : ℕ} (σ : Fin n → Colour) :
    ∃ Φ : Multimorphism.{w} σ .M ≃
        {o : LinearOrder (Fin n) // ∀ i j, σ i = .L ∨ σ i = .R → ¬ o.le j i},
      ∀ f i j, (Φ f).1.le i j ↔ (orderedFibre f.1 0).idxOf i ≤ (orderedFibre f.1 0).idxOf j := by
  refine ⟨(multimorphismEquiv σ _).trans ((Listing.equiv (Fin n)).subtypeEquiv fun l => ?_),
    fun _ _ _ => Iff.rfl⟩
  refine l.isMultimorphism_iff.trans ⟨fun h i j hi _ => ?_, fun h i => ?_⟩
  · rcases hi with hi | hi <;> exact absurd (h i).1 (by rw [hi]; decide)
  · have hL : σ i ≠ .L := fun hi => h i i (.inl hi) (l.order.le_refl i)
    have hR : σ i ≠ .R := fun hi => h i i (.inr hi) (l.order.le_refl i)
    exact ⟨(σ i).trichotomy.elim (absurd · hL) fun hi => hi.elim .inl (absurd · hR), (absurd · hL),
      (absurd · hR)⟩

/-- The multimorphisms to `L` are the linear orders for which each element coloured `L` is a minimum
and there is no element related to an element coloured `R`. -/
theorem exists_equiv_linearOrder_L {n : ℕ} (σ : Fin n → Colour) :
    ∃ Φ : Multimorphism.{w} σ .L ≃ {o : LinearOrder (Fin n) //
        (∀ i j, σ i = .L → o.le i j) ∧ ∀ i j, σ i = .R → ¬ o.le j i},
      ∀ f i j, (Φ f).1.le i j ↔ (orderedFibre f.1 0).idxOf i ≤ (orderedFibre f.1 0).idxOf j := by
  refine ⟨(multimorphismEquiv σ _).trans ((Listing.equiv (Fin n)).subtypeEquiv fun l => ?_),
    fun _ _ _ => Iff.rfl⟩
  refine l.isMultimorphism_iff.trans ⟨fun h => ⟨fun i j hi => (h i).2.1 hi j, fun i j hi _ => ?_⟩,
    fun ⟨h, h'⟩ i => ?_⟩
  · exact absurd (h i).1 (by rw [hi]; decide)
  · have hR : σ i ≠ .R := fun hi => h' i i hi (l.order.le_refl i)
    exact ⟨(σ i).trichotomy.elim .inr fun hi => hi.elim .inl (absurd · hR), fun hi j => h i j hi,
      (absurd · hR)⟩

/-- The multimorphisms to `R` are the linear orders for which each element coloured `R` is a maximum
and there is no element related to an element coloured `L`. -/
theorem exists_equiv_linearOrder_R {n : ℕ} (σ : Fin n → Colour) :
    ∃ Φ : Multimorphism.{w} σ .R ≃ {o : LinearOrder (Fin n) //
        (∀ i j, σ i = .R → o.le j i) ∧ ∀ i j, σ i = .L → ¬ o.le j i},
      ∀ f i j, (Φ f).1.le i j ↔ (orderedFibre f.1 0).idxOf i ≤ (orderedFibre f.1 0).idxOf j := by
  refine ⟨(multimorphismEquiv σ _).trans ((Listing.equiv (Fin n)).subtypeEquiv fun l => ?_),
    fun _ _ _ => Iff.rfl⟩
  refine l.isMultimorphism_iff.trans ⟨fun h => ⟨fun i j hi => (h i).2.2 hi j, fun i j hi _ => ?_⟩,
    fun ⟨h, h'⟩ i => ?_⟩
  · exact absurd (h i).1 (by rw [hi]; decide)
  · have hL : σ i ≠ .L := fun hi => h' i i hi (l.order.le_refl i)
    exact ⟨(σ i).trichotomy.elim (absurd · hL) id, (absurd · hL), fun hi j => h i j hi⟩

/-- There are `n!` multimorphisms from `n` elements coloured `M` to `M`. -/
theorem natCard_multimorphism_M (n : ℕ) :
    Nat.card (Multimorphism.{w} (fun _ : Fin n => .M) .M) = n.factorial := by
  classical
  refine (Nat.card_congr ((multimorphismEquiv _ _).trans (Equiv.subtypeUnivEquiv fun l i _ =>
    ⟨.inl rfl, fun h : Colour.M = .L => absurd h (by decide),
      fun h : Colour.M = .R => absurd h (by decide)⟩))).trans ?_
  refine (Nat.subtype_card (List.finRange n).permutations.toFinset fun l => ?_).trans ?_
  · rw [List.mem_toFinset, List.mem_permutations]
    exact ⟨fun h => ⟨h.nodup_iff.2 (List.nodup_finRange n),
      fun i => h.mem_iff.2 (List.mem_finRange i)⟩, fun h => (List.perm_ext_iff_of_nodup h.1
        (List.nodup_finRange n)).2 fun i => iff_of_true (h.2 i) (List.mem_finRange i)⟩
  · rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
      List.length_permutations, List.length_finRange]

/-- If no element is coloured `R` and at most one is coloured `L`, there is one multimorphism to `L`
for each linear order of the elements coloured `M`. -/
theorem existsUnique_multimorphism_L {n : ℕ} {σ : Fin n → Colour} (hR : ∀ i, σ i ≠ .R)
    (hL : {i | σ i = .L}.Subsingleton) (o : LinearOrder {i // σ i = .M}) :
    ∃! f : Multimorphism.{w} σ .L, ∀ i j : {i // σ i = .M},
      (orderedFibre f.1 0).idxOf i.1 ≤ (orderedFibre f.1 0).idxOf j.1 ↔ o.le i j := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_linearOrder_L.{w} σ
  have hσ : ∀ i, i ∉ Set.range (Subtype.val : {i // σ i = .M} → Fin n) ↔ σ i = .L := fun i => by
    rw [Subtype.range_coe_subtype]
    exact ⟨fun h => (σ i).trichotomy.elim id fun h' => h'.elim (absurd · h) (absurd · (hR i)),
      fun h h' => absurd (h.symm.trans h') (by decide)⟩
  obtain ⟨o', ⟨h₁, h₂⟩, h₃⟩ := @existsUnique_linearOrder_least _ _ o _ Subtype.val_injective
    fun i hi j hj => hL ((hσ i).1 hi) ((hσ j).1 hj)
  refine ⟨Φ.symm ⟨o', fun i j hi => h₁ i ((hσ i).2 hi) j, fun i _ hi => absurd hi (hR i)⟩,
    fun i j => ?_, fun f hf => (Equiv.eq_symm_apply _).2 (Subtype.ext (h₃ _ ⟨fun i hi j =>
      (Φ f).2.1 i j ((hσ i).1 hi), fun i j => (hΦ f _ _).trans (hf i j)⟩))⟩
  rw [← hΦ, Equiv.apply_symm_apply]
  exact h₂ i j

/-- If no element is coloured `L` and at most one is coloured `R`, there is one multimorphism to `R`
for each linear order of the elements coloured `M`. -/
theorem existsUnique_multimorphism_R {n : ℕ} {σ : Fin n → Colour} (hL : ∀ i, σ i ≠ .L)
    (hR : {i | σ i = .R}.Subsingleton) (o : LinearOrder {i // σ i = .M}) :
    ∃! f : Multimorphism.{w} σ .R, ∀ i j : {i // σ i = .M},
      (orderedFibre f.1 0).idxOf i.1 ≤ (orderedFibre f.1 0).idxOf j.1 ↔ o.le i j := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_linearOrder_R.{w} σ
  have hσ : ∀ i, i ∉ Set.range (Subtype.val : {i // σ i = .M} → Fin n) ↔ σ i = .R := fun i => by
    rw [Subtype.range_coe_subtype]
    exact ⟨fun h => (σ i).trichotomy.elim (absurd · (hL i)) fun h' => h'.elim (absurd · h) id,
      fun h h' => absurd (h.symm.trans h') (by decide)⟩
  obtain ⟨o', ⟨h₁, h₂⟩, h₃⟩ := @existsUnique_linearOrder_greatest _ _ o _ Subtype.val_injective
    fun i hi j hj => hR ((hσ i).1 hi) ((hσ j).1 hj)
  refine ⟨Φ.symm ⟨o', fun i j hi => h₁ i ((hσ i).2 hi) j, fun i _ hi => absurd hi (hL i)⟩,
    fun i j => ?_, fun f hf => (Equiv.eq_symm_apply _).2 (Subtype.ext (h₃ _ ⟨fun i hi j =>
      (Φ f).2.1 i j ((hσ i).1 hi), fun i j => (hΦ f _ _).trans (hf i j)⟩))⟩
  rw [← hΦ, Equiv.apply_symm_apply]
  exact h₂ i j

/-- There is no multimorphism to `M` if an element is not coloured `M`. -/
theorem isEmpty_multimorphism_M {n : ℕ} {σ : Fin n → Colour} (h : ∃ i, σ i ≠ .M) :
    IsEmpty (Multimorphism.{w} σ .M) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨l, hl⟩ := multimorphismEquiv σ _ f
  exact h.elim fun i hi => hi ((hl i (l.2.2 i)).1.elim id id)

/-- There is no multimorphism to `L` if an element is coloured `R` or two are coloured `L`. -/
theorem isEmpty_multimorphism_L {n : ℕ} {σ : Fin n → Colour}
    (h : (∃ i, σ i = .R) ∨ ∃ i j, i ≠ j ∧ σ i = .L ∧ σ j = .L) :
    IsEmpty (Multimorphism.{w} σ .L) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨l, hl⟩ := multimorphismEquiv σ _ f
  have key := fun i => hl i (l.2.2 i)
  obtain ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩ := h
  · exact absurd (key i).1 (by rw [hi]; decide)
  · exact hij (Option.some.inj (((key i).2.1 hi).symm.trans ((key j).2.1 hj)))

/-- There is no multimorphism to `R` if an element is coloured `L` or two are coloured `R`. -/
theorem isEmpty_multimorphism_R {n : ℕ} {σ : Fin n → Colour}
    (h : (∃ i, σ i = .L) ∨ ∃ i j, i ≠ j ∧ σ i = .R ∧ σ j = .R) :
    IsEmpty (Multimorphism.{w} σ .R) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨l, hl⟩ := multimorphismEquiv σ _ f
  have key := fun i => hl i (l.2.2 i)
  obtain ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩ := h
  · exact absurd (key i).1 (by rw [hi]; decide)
  · exact hij (Option.some.inj (((key i).2.2 hi).symm.trans ((key j).2.2 hj)))

/-- A multimorphism lists every input once. -/
theorem count_multimorphism {n : ℕ} {σ : Fin n → Colour} {c : Colour} (f : Multimorphism.{w} σ c)
    (i : Fin n) : (orderedFibre f.1 0).count i = 1 :=
  List.count_eq_one_of_mem (multimorphismEquiv σ c f).1.2.1 ((multimorphismEquiv σ c f).1.2.2 i)

/-! ### Examples of edges -/

/-- Two algebras have two products. -/
theorem exists_edge_mul : ∃ e e' : OperadEdge.{w} (of ![.M, .M]) (of ![.M]),
    orderedFibre e 0 = [0, 1] ∧ orderedFibre e' 0 = [1, 0] :=
  ⟨nerve.edgeMk ⟨(fun _ => some 0, fun _ => [0, 1]), by unfold IsHom IsMultimorphism; decide⟩,
    nerve.edgeMk ⟨(fun _ => some 0, fun _ => [1, 0]), by unfold IsHom IsMultimorphism; decide⟩,
    orderedFibre_edgeMk _ 0, orderedFibre_edgeMk _ 0⟩

/-- An algebra acts on a module of the colour `L`, which stands first. -/
theorem exists_edge_act_L :
    ∃ e : OperadEdge.{w} (of ![.L, .M]) (of ![.L]), orderedFibre e 0 = [0, 1] :=
  ⟨nerve.edgeMk ⟨(fun _ => some 0, fun _ => [0, 1]), by unfold IsHom IsMultimorphism; decide⟩,
    orderedFibre_edgeMk _ 0⟩

/-- No algebra stands before a module of the colour `L`. -/
theorem not_exists_edge_act_L :
    ¬ ∃ e : OperadEdge.{w} (of ![.L, .M]) (of ![.L]), orderedFibre e 0 = [1, 0] := fun ⟨e, he⟩ =>
  (show ¬ IsMultimorphism ![.L, .M] [1, 0] .L by unfold IsMultimorphism; decide)
    (he ▸ (edgeEquiv _ _ e).isMultimorphism 0)

/-- An algebra acts on a module of the colour `R`, which stands last. -/
theorem exists_edge_act_R :
    ∃ e : OperadEdge.{w} (of ![.M, .R]) (of ![.R]), orderedFibre e 0 = [0, 1] :=
  ⟨nerve.edgeMk ⟨(fun _ => some 0, fun _ => [0, 1]), by unfold IsHom IsMultimorphism; decide⟩,
    orderedFibre_edgeMk _ 0⟩

/-- No algebra stands after a module of the colour `R`. -/
theorem not_exists_edge_act_R :
    ¬ ∃ e : OperadEdge.{w} (of ![.M, .R]) (of ![.R]), orderedFibre e 0 = [1, 0] := fun ⟨e, he⟩ =>
  (show ¬ IsMultimorphism ![.M, .R] [1, 0] .R by unfold IsMultimorphism; decide)
    (he ▸ (edgeEquiv _ _ e).isMultimorphism 0)

/-- Two modules have no product, whatever their colours and the colour of the target are. -/
theorem not_exists_edge_modules (c₀ c₁ c : Colour) (h₀ : c₀ ≠ .M) (h₁ : c₁ ≠ .M) :
    ¬ ∃ e : OperadEdge.{w} (of ![c₀, c₁]) (of ![c]), orderedFibre e 0 = [0, 1] := fun ⟨e, he⟩ => by
  have h : IsMultimorphism ![c₀, c₁] (orderedFibre e 0) c := (edgeEquiv _ _ e).isMultimorphism 0
  have key : ∀ c₀ c₁ c : Colour, c₀ ≠ .M → c₁ ≠ .M → ¬ IsMultimorphism ![c₀, c₁] [0, 1] c := by
    unfold IsMultimorphism
    decide
  exact key c₀ c₁ c h₀ h₁ (he ▸ h)

/-- An algebra acts on the base point of a module. -/
theorem exists_edge_M (c : Colour) :
    ∃ e : OperadEdge.{w} (of ![.M]) (of ![c]), orderedFibre e 0 = [0] :=
  ⟨nerve.edgeMk ⟨(fun _ => some 0, fun _ => [0]), by
    revert c; unfold IsHom IsMultimorphism; decide⟩, orderedFibre_edgeMk _ 0⟩

/-- The ∞-operad is unital: an object has exactly one edge from the object over `⟨0⟩`, so that every
colour has exactly one multimorphism from the empty set.  It also has exactly one edge to it. -/
theorem natCard_edge_nil (X : Operators.{w}) :
    Nat.card (OperadEdge (of ![]) X) = 1 ∧ Nat.card (OperadEdge X (of ![])) = 1 := by
  have h₁ : Unique (of.{w} ![] ⟶ X) := ⟨⟨⟨(fun i => i.elim0, fun _ => []), fun _ =>
      ⟨List.nodup_nil, fun i => i.elim0, fun i => i.elim0⟩⟩⟩,
    fun _ => hom_ext_fibre (funext fun _ => List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0)⟩
  have h₂ : Unique (X ⟶ of.{w} ![]) := ⟨⟨⟨(fun _ => none, fun j => j.elim0), fun j => j.elim0⟩⟩,
    fun _ => hom_ext_fibre (funext fun j => j.elim0)⟩
  exact ⟨(Nat.card_congr (edgeEquiv _ _)).trans Nat.card_unique,
    (Nat.card_congr (edgeEquiv _ _)).trans Nat.card_unique⟩

/-! ### Composition -/

section Composition

variable {X Y Z : Operators.{w}} {f : OperadEdge X Y} {g : OperadEdge Y Z} {h : OperadEdge X Z}

/-- The fibre of a composite consists of the elements whose image is sent to the point. -/
theorem mem_orderedFibre_comp_iff (s : SSet.Edge.CompStruct f g h) (i : Fin X.card)
    (k : Fin Z.card) : i ∈ orderedFibre h k ↔ ∃ j ∈ orderedFibre g k, i ∈ orderedFibre f j :=
  (congrArg (fun φ : X ⟶ Z => i ∈ φ.fibre k) (nerve.homEquiv_comp s)).symm.to_iff.trans
    List.mem_flatMap

/-- Multimorphisms are composed by concatenating linear orders: in a fibre of a composite, one
element comes before another if its image comes before the image of the other, or if the images are
equal and it comes before the other in the fibre over this image. -/
theorem idxOf_orderedFibre_comp_lt_iff (s : SSet.Edge.CompStruct f g h) {i i' : Fin X.card}
    {j j' : Fin Y.card} {k : Fin Z.card} (hi : i ∈ orderedFibre f j) (hi' : i' ∈ orderedFibre f j')
    (hj : j ∈ orderedFibre g k) (hj' : j' ∈ orderedFibre g k) :
    (orderedFibre h k).idxOf i < (orderedFibre h k).idxOf i' ↔
      (orderedFibre g k).idxOf j < (orderedFibre g k).idxOf j' ∨
        j = j' ∧ (orderedFibre f j).idxOf i < (orderedFibre f j).idxOf i' :=
  (congrArg (fun φ : X ⟶ Z => (φ.fibre k).idxOf i < (φ.fibre k).idxOf i')
    (nerve.homEquiv_comp s)).symm.to_iff.trans
      (Operators.idxOf_fibre_comp_lt_iff (edgeEquiv X Y f)
        (edgeEquiv Y Z g) hi hi' hj hj')

end Composition

/-- The linear orders of the fibres are put in the order of their images: for `f` with the fibres
`3 < 1` and `2`, and `g` with the fibre `2 < 1`, the composite has the fibre `2 < 3 < 1`. -/
theorem exists_comp_mul :
    ∃ (f : OperadEdge.{w} (of ![.M, .M, .M]) (of ![.M, .M]))
      (g : OperadEdge.{w} (of ![.M, .M]) (of ![.M]))
      (h : OperadEdge.{w} (of ![.M, .M, .M]) (of ![.M])), Nonempty (SSet.Edge.CompStruct f g h) ∧
      orderedFibre f 0 = [2, 0] ∧ orderedFibre f 1 = [1] ∧ orderedFibre g 0 = [1, 0] ∧
        orderedFibre h 0 = [1, 2, 0] := by
  let f : of.{w} ![.M, .M, .M] ⟶ of ![.M, .M] :=
    ⟨(![some 0, some 1, some 0], ![[2, 0], [1]]), by unfold IsHom IsMultimorphism; decide⟩
  let g : of.{w} ![.M, .M] ⟶ of ![.M] :=
    ⟨(fun _ => some 0, fun _ => [1, 0]), by unfold IsHom IsMultimorphism; decide⟩
  exact ⟨nerve.edgeMk f, nerve.edgeMk g, nerve.edgeMk (f ≫ g),
    (nerve.nonempty_compStruct_iff f g _).2 rfl, orderedFibre_edgeMk f 0,
    orderedFibre_edgeMk f 1, orderedFibre_edgeMk g 0,
    orderedFibre_edgeMk (f ≫ g) 0⟩

/-! ### Other operads of the library -/

/-- The functor from the category of operators of the associative ∞-operad that colours all points
`M`. -/
def ofAssoc : Assoc ⥤ Operators.{0} where
  obj n := of fun _ : Fin n => .M
  map {m n} f := ⟨(fun i => (Ass.Hom.toFinPointed f).hom.toFun (some i), Ass.Hom.fibre f), fun j =>
    ⟨Ass.Hom.nodup f j, fun i => Ass.Hom.mem_fibre f i j, fun _ _ => ⟨.inl rfl,
      fun h : Colour.M = .L => absurd h (by decide),
      fun h : Colour.M = .R => absurd h (by decide)⟩⟩⟩
  map_id _ := hom_ext_fibre rfl
  map_comp _ _ := hom_ext_fibre rfl

/-- The associative ∞-operad is the full suboperad of `AssocRL` on the colour `M`. -/
theorem bijective_ofAssoc (m n : Assoc) :
    Function.Bijective fun f : m ⟶ n => (edgeEquiv _ _).symm (ofAssoc.map f) := by
  refine (edgeEquiv _ _).symm.bijective.comp (f := fun f : m ⟶ n => ofAssoc.map f)
    ⟨fun f g h => ?_, fun φ => ?_⟩
  · refine Ass.Hom.ext ?_ (congrArg Hom.fibre h)
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    cases o with
    | none =>
      exact (Ass.Hom.toFinPointed f).hom.map_point.trans
        (Ass.Hom.toFinPointed g).hom.map_point.symm
    | some i => exact congrFun (congrArg Hom.map h) i
  · exact ⟨⟨FinPointed.ofPartial φ.map, φ.fibre, φ.nodup_fibre, fun _ _ => φ.mem_fibre⟩,
      hom_ext_fibre rfl⟩

open leftModuleOperad in
/-- The functor from the category of operators of the ∞-operad of left modules that colours the
algebras `M` and the modules `R`. -/
noncomputable def ofPair : Pair ⥤ Operators.{0} where
  obj x := of (x.2.indicator fun _ => .R)
  map {x y} f := ⟨(Pair.Hom.map f, Pair.Hom.fibre f), fun j => ⟨Pair.Hom.nodup_fibre f j,
    fun i => Pair.Hom.mem_fibre f i j, fun i hi => by
      by_cases hS : i ∈ x.2
      · have hT := Pair.Hom.mem_of_map_eq f hS ((Pair.Hom.mem_fibre f i j).1 hi)
        have hR : x.2.indicator (fun _ => Colour.R) i = .R := Set.indicator_of_mem hS _
        have hR' : y.2.indicator (fun _ => Colour.R) j = .R := Set.indicator_of_mem hT _
        refine ⟨.inr (hR.trans hR'.symm), fun h => absurd (hR.symm.trans h) (by decide),
          fun _ => ?_⟩
        obtain ⟨l, s, hl, -, hs⟩ := Pair.Hom.exists_fibre_eq f hT
        refine (congrArg List.getLast? hl).trans (List.getLast?_concat.trans (congrArg some ?_))
        exact (List.mem_singleton.1 ((List.mem_append.1 (hl ▸ hi)).resolve_left
          fun h => hs i h hS)).symm
      · have hM : x.2.indicator (fun _ => Colour.R) i = .M := Set.indicator_of_notMem hS _
        exact ⟨.inl hM, fun h => absurd (hM.symm.trans h) (by decide),
          fun h => absurd (hM.symm.trans h) (by decide)⟩⟩⟩
  map_id _ := hom_ext_fibre rfl
  map_comp _ _ := hom_ext_fibre rfl

/-- The edges that come from the ∞-operad of left modules are those that use no unit of a module:
the left modules of `AssocRL` are those of the library with a base point. -/
theorem exists_ofPair_map_eq_iff {x y : leftModuleOperad.Pair}
    (e : OperadEdge (ofPair.obj x) (ofPair.obj y)) : (∃ f : x ⟶ y, ofPair.map f = edgeEquiv _ _ e) ↔
      ∀ j ∈ y.2, ∃ i ∈ x.2, i ∈ orderedFibre e j := by
  unfold orderedFibre
  generalize edgeEquiv _ _ e = φ
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨f, rfl⟩ j hj
    obtain ⟨l, s, hl, hs, -⟩ := leftModuleOperad.Pair.Hom.exists_fibre_eq f hj
    exact ⟨s, hs, (hl ▸ List.mem_append_right l (List.mem_singleton_self s) :
      s ∈ leftModuleOperad.Pair.Hom.fibre f j)⟩
  · have hR : ∀ i ∈ x.2, (ofPair.obj x).colour i = .R := fun i hi =>
      Set.indicator_of_mem hi fun _ => Colour.R
    refine ⟨⟨(φ.map, φ.fibre), φ.nodup_fibre, fun _ _ => φ.mem_fibre, fun i hi j hij => ?_,
      fun j hj => ?_⟩, hom_ext_fibre rfl⟩
    · by_contra hj
      have hM : (ofPair.obj y).colour j = .M := Set.indicator_of_notMem hj fun _ => Colour.R
      have := (φ.isMultimorphism j i (φ.mem_fibre.2 hij)).1
      rw [hR i hi, hM] at this
      exact absurd this (by decide)
    · obtain ⟨s, hs, hsj⟩ := h j hj
      have key : ∀ i ∈ φ.fibre j, i ∈ x.2 → (φ.fibre j).getLast? = some i := fun i hi hi' =>
        (φ.isMultimorphism j i hi).2.2 (hR i hi')
      have hl := List.dropLast_append_getLast? s (key s hsj hs)
      refine ⟨_, s, hl.symm, hs, fun i hi hi' => ?_⟩
      obtain rfl : s = i := Option.some.inj ((key s hsj hs).symm.trans
        (key i (List.mem_of_mem_dropLast hi) hi'))
      have hnd := φ.nodup_fibre j
      rw [← hl] at hnd
      exact List.disjoint_of_nodup_append hnd hi (List.mem_singleton_self s)

/-- The letters of the multicategory `_root_.AssocRL` of the library.  There `R` stands for the
right module, which comes first in a product. -/
def letter : Colour → _root_.AssocRL.Color
  | .zero => .M
  | .neg => .R
  | .pos => .L

/-- The multimorphisms are those of the multicategory `_root_.AssocRL` of the library, with the same
linear orders. -/
theorem exists_equiv_multimorphism {n : ℕ} (σ : Fin n → Colour) (c : Colour) :
    ∃ Φ : Multimorphism.{w} σ c ≃ _root_.AssocRL.Multimorphism (letter ∘ σ) (letter c),
      ∀ f i j, (Φ f).1.le i j ↔ (orderedFibre f.1 0).idxOf i ≤ (orderedFibre f.1 0).idxOf j := by
  refine ⟨(multimorphismEquiv σ c).trans ((Listing.equiv (Fin n)).subtypeEquiv fun l =>
    l.isMultimorphism_iff.trans ?_), fun _ _ _ => Iff.rfl⟩
  cases c <;> refine forall_congr' fun i => ?_ <;> cases h : σ i <;> simp [h, letter] <;> rfl

/-! ### The ∞-operad -/

open SSet Simplicial

/-- There are three colours: over `⟨n⟩` lie `3 ^ n` vertices. -/
theorem natCard_vertex (n : ℕ) :
    Nat.card {x : assocRL.{w}.1 _⦋0⦌ // assocRL.2.app _ x = NFin.pt n} = 3 ^ n := by
  let v (σ : Fin n → Colour) : {x : assocRL.{w}.1 _⦋0⦌ // assocRL.2.app _ x = NFin.pt n} :=
    ⟨nerveEquiv.symm (of σ), rfl⟩
  have hv : Function.Bijective v := by
    refine ⟨fun σ τ h => ?_, fun ⟨x, h⟩ => ?_⟩
    · have h' : of.{w} σ = of τ := nerveEquiv.symm.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj (congrArg ULift.down h')).2
    · obtain ⟨⟨⟨m, σ⟩⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
      obtain rfl : m = n := congrArg (fun s : ComposableArrows FinPtd.{w} 0 => (s.obj 0).card) h
      exact ⟨σ, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective v hv), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]
  rfl

/-- The map to the nerve of pointed finite sets sends an object over `⟨n⟩` to the vertex `⟨n⟩`. -/
theorem assocRL_app_vertex (X : Operators.{w}) : assocRL.2.app (Opposite.op ⦋0⦌)
    (nerveEquiv.symm X : (nerve Operators.{w}) _⦋0⦌) = NFin.pt X.card :=
  rfl

/-- The map to the nerve of pointed finite sets sends a morphism to the edge of its map of pointed
finite sets. -/
theorem assocRL_app_edge {X Y : Operators.{w}} (f : X ⟶ Y) : assocRL.2.app (Opposite.op ⦋1⦌)
    (ComposableArrows.mk₁ f : (nerve Operators.{w}) _⦋1⦌) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.card) (X₁ := FinPtd.of Y.card) f.map :=
  nerveMap_app_mk₁ forget f

/-- **The category of operators of `AssocRL` is an ∞-operad.** -/
theorem isInfinityOperad_assocRL : IsInfinityOperad assocRL.{0}.2 := by
  refine ⟨inferInstanceAs (Quasicategory (nerve Operators.{0})), fun x g hi hg => ?_,
    fun n x e hx he => ?_, fun n c hc => ?_⟩
  · obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPtd.of X.card :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hg
    obtain ⟨b⟩ := b
    choose s hs hs' using (show FinPtd.IsInert α from hi)
    have hsα : ∀ i j, α i = some j ↔ i = s j := fun i j => ⟨hs' j i, fun h => h ▸ hs j⟩
    exact ⟨ComposableArrows.mk₁ (inertLift X α s hsα), ComposableArrows.ext₀ rfl,
      (nerveMap_app_mk₁ forget _).trans rfl, isCoCartesianEdge_inertLift X α s hsα⟩
  · obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : X.card = n := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) hx
    have key : ∀ i, e i = ComposableArrows.mk₁ (leg X i) := fun i => by
      obtain ⟨h₁, h₂, h₃⟩ := he i
      obtain ⟨X', Y, f, hf⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hf] at h₁ h₂ h₃ ⊢
      obtain rfl : X' = X := congrArg (fun s : ComposableArrows Operators 0 => s.obj 0) h₁
      have h₂' := (nerveMap_app_mk₁ forget f).symm.trans h₂
      obtain ⟨⟨m, τ⟩⟩ := Y
      obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 1).card) h₂'
      exact mk₁_eq_mk₁_leg f
        (eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) h₂')) h₃
    obtain rfl : e = fun i => ComposableArrows.mk₁ (leg X i) := funext key
    exact isRelativeProduct_nerveMap forget (leg X) (existsUnique_comp_leg X)
  · have key : ∀ i, ∃ τ : Fin 1 → Colour, c i = ComposableArrows.mk₀ (of τ) := fun i => by
      obtain ⟨⟨⟨m, τ⟩⟩, hy⟩ := ComposableArrows.mk₀_surjective (c i)
      have h := hc i
      rw [hy] at h
      obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) h
      exact ⟨τ, hy⟩
    choose τ hτ using key
    let X : Operators.{0} := of fun i => τ i 0
    have hX : ∀ i, of (fun _ : Fin 1 => X.colour i) = of (τ i) := fun i =>
      congrArg of (funext fun j => congrArg (τ i) (Subsingleton.elim 0 j))
    exact ⟨ComposableArrows.mk₀ X, fun i => ComposableArrows.mk₁ (leg X i),
      ComposableArrows.ext₀ rfl, fun i => ⟨ComposableArrows.ext₀ rfl,
        (ComposableArrows.ext₀ (hX i)).trans (hτ i).symm, (nerveMap_app_mk₁ forget _).trans rfl,
        isCoCartesianEdge_inertLift X _ _ _⟩⟩

/-- Two algebras have no tensor product: a multiplication is not coCartesian, as the other
multiplication is no composite of it with a morphism over an identity. -/
theorem not_isCoCartesianEdge_mul {σ : Fin 1 → Colour} (f : of.{w} ![.M, .M] ⟶ of σ)
    (hf : ∀ i, f.map i = some 0) : ¬ IsCoCartesianEdge assocRL.2
      (ComposableArrows.mk₁ f : (nerve Operators.{w}) _⦋1⦌) := fun h => by
  have hM : ∀ i, (![.M, .M] : Fin 2 → Colour) i = .M := by decide
  obtain ⟨k, ⟨hk, hfk⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff forget f).1 h
    (⟨(f.map, fun j => (f.fibre j).reverse), fun j => ⟨List.nodup_reverse.2 (f.nodup_fibre j),
      fun i => List.mem_reverse.trans f.mem_fibre, fun i _ => ⟨.inl (hM i),
        fun h => absurd ((hM i).symm.trans h) (by decide),
        fun h => absurd ((hM i).symm.trans h) (by decide)⟩⟩⟩ : of.{w} ![.M, .M] ⟶ of σ) (𝟙 _)
    (Category.comp_id _)
  have hk' : k.map = some := hk
  have hl : f.fibre 0 = (f.fibre 0).reverse := by
    refine Eq.trans ?_ (congrArg (fun g : of.{w} ![.M, .M] ⟶ of σ => g.fibre 0) hfk)
    change _ = (k.fibre 0).flatMap f.fibre
    rw [fibre_eq_singleton (f := k) (by rw [hk']; exact fun j => ⟨j, rfl, fun _ => Option.some.inj⟩)
      (congrFun hk' 0), List.flatMap_singleton]
  have hp := pairwise_idxOf_lt (f.nodup_fibre 0)
  have hp' := List.pairwise_reverse.1 ((congrArg (List.Pairwise _) hl).mp hp)
  have hm : ∀ i, i ∈ f.fibre 0 := fun i => f.mem_fibre.2 (hf i)
  rcases lt_or_gt_of_ne (mt (List.idxOf_inj (hm 0)).1 (show (0 : Fin 2) ≠ 1 by decide)) with h' | h'
  · exact h'.not_gt (rel_of_idxOf_lt hp' (hm 1) h')
  · exact h'.not_gt (rel_of_idxOf_lt hp' (hm 0) h')

/-- The ∞-operad is no symmetric monoidal ∞-category. -/
theorem not_isSymmetricMonoidal : ¬ IsSymmetricMonoidal assocRL.{w}.2 := fun h => by
  obtain ⟨e, h₁, h₂, h₃⟩ := h.isCoCartesianFibration.2 (ComposableArrows.mk₀ (of ![.M, .M]))
    (ComposableArrows.mk₁ (FinPtd.fold.{w} 2)) (ComposableArrows.ext₀ rfl)
  obtain ⟨X, ⟨⟨m, σ⟩⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : X = of ![.M, .M] := congrArg (fun s : ComposableArrows Operators 0 => s.obj 0) h₁
  have h₂' := (nerveMap_app_mk₁ forget f).symm.trans h₂
  obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{w} 1 => (s.obj 1).card) h₂'
  exact not_isCoCartesianEdge_mul f (congrFun (eq_of_heq
    (congr_arg_heq (fun s : ComposableArrows FinPtd.{w} 1 => s.hom) h₂'))) h₃

/-! ### Algebras in sets -/

/-- **A monoid `A` with a pointed right `A`-set `P` and a pointed left `A`-set `Q` is an algebra**
over `AssocRL` in sets with the cartesian product. -/
theorem isOperadMap_triple {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] (p₀ : P)
    (q₀ : Q) : IsOperadMap assocRL.2 TypeProd.proj (nerveMap (Triples.functor (A := A) p₀ q₀)) :=
  Triples.isOperadMap_functor p₀ q₀

/-- An augmented algebra: a monoid `A` with a module of one element at each side. -/
theorem isOperadMap_augmented (A : Type) [Monoid A] : IsOperadMap assocRL.2 TypeProd.proj
    (nerveMap (Triples.functor (A := A) PUnit.unit PUnit.unit)) :=
  isOperadMap_triple PUnit.unit PUnit.unit

/-- **Every algebra over `AssocRL` in sets comes from a monoid with a pointed set at each side.** -/
theorem exists_triple {S : assocRL.{1}.1 ⟶ nerve TypeProd}
    (hS : IsOperadMap assocRL.2 TypeProd.proj S) :
    ∃ (A P Q : Type) (_ : Monoid A) (_ : MulAction Aᵐᵒᵖ P) (_ : MulAction A Q) (p₀ : P) (q₀ : Q),
      AreNaturallyEquivalentOver TypeProd.proj S (nerveMap (Triples.functor (A := A) p₀ q₀)) :=
  exists_areNaturallyEquivalentOver_functor hS

/-- Two such algebras are equivalent exactly if the monoids and the sets are isomorphic, with the
actions and the points. -/
theorem areNaturallyEquivalentOver_triple_iff {A P Q A' P' Q' : Type} [Monoid A] [MulAction Aᵐᵒᵖ P]
    [MulAction A Q] [Monoid A'] [MulAction A'ᵐᵒᵖ P'] [MulAction A' Q'] {p₀ : P} {q₀ : Q} {p₀' : P'}
    {q₀' : Q'} : AreNaturallyEquivalentOver (C := assocRL.1) TypeProd.proj
        (nerveMap (Triples.functor (A := A) p₀ q₀)) (nerveMap (Triples.functor (A := A') p₀' q₀')) ↔
      ∃ (e : A ≃* A') (p : P ≃ P') (q : Q ≃ Q'), p p₀ = p₀' ∧ q q₀ = q₀' ∧
        (∀ a x, p (MulOpposite.op a • x) = MulOpposite.op (e a) • p x) ∧
          ∀ (a : A) y, q (a • y) = e a • q y :=
  Triples.areNaturallyEquivalentOver_functor_iff

end ComparisonTheorems.IntervalAlgebra.AssocRL
