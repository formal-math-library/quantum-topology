/-
Contraction and deletion for the Bollobás–Riordan polynomial.
-/
import Canon.Lemmas.CombinatorialMap.QuotientCount
import Canon.Lemmas.Perm.DeletePoint
import Canon.Lemmas.Perm.FirstReturnMul
import Canon.Lemmas.RibbonGraph.BoundaryBound

/-!
# Contraction and deletion for the Bollobás–Riordan polynomial

Dasbach, Futer, Kalfagianni, Lin and Stoltzfus, *The Jones polynomial and graphs on surfaces*,
define the Bollobás–Riordan polynomial `C` of a ribbon graph by rules: a sum for one vertex,
`C(G) = C(G - e) + C(G / e)` for an edge `e` that is neither a bridge nor a loop, and
`C(G) = X C(G / e)` for a bridge.  The library defines it as a sum over all spanning subgraphs.
Here this sum is shown to obey the rules, and the rules to determine it on connected ribbon graphs.

## Main definitions

* `Checks.BollobasRiordan.delete`, `Checks.BollobasRiordan.contract`: the ribbon graphs `G - e` and
  `G / e`, for the edge `e` of a half-edge `a`.

## Main results

* `Checks.BollobasRiordan.bollobasRiordan_eq_add`: contraction and deletion.
* `Checks.BollobasRiordan.bollobasRiordan_eq_mul`: contraction of a bridge.
* `Checks.BollobasRiordan.bollobasRiordan_eq_of_card_eq_one`: ribbon graphs with one vertex.
* `Checks.BollobasRiordan.eq_bollobasRiordan`: nothing else has these three properties.
-/

namespace Checks.BollobasRiordan

open Combinatorics Combinatorics.RibbonGraph Equiv.Perm Function

universe u v

variable {V H W : Type*} [Finite V] [Finite H] [Finite W] (G : RibbonGraph V H) (a : H)

variable {G} in
/-- Which half-edges are the ends of one edge. -/
theorem edgeOf_eq_iff (h h' : H) : G.edgeOf h = G.edgeOf h' ↔ h = h' ∨ h = G.flip h' :=
  Quotient.eq.trans <| or_congr eq_comm
    ⟨fun e => e ▸ (G.flip_flip h).symm, fun e => e ▸ (G.flip_flip h').symm⟩

variable {G} in
/-- Two vertices are the ends of an edge in the set `E`. -/
def Linked (E : Set G.Edge) (u v : V) : Prop :=
  ∃ h, G.edgeOf h ∈ E ∧ G.vert h = u ∧ G.vert (G.flip h) = v

/-- The components of a spanning subgraph are the classes of linked vertices. -/
theorem numComponentsOn_eq (E : Set G.Edge) :
    G.numComponentsOn E = Nat.card (Quotient (Relation.EqvGen.setoid (Linked E))) :=
  G.numComponentsOn_eq_card E

/-- The half-edges other than the two ends of the edge of `a`. -/
abbrev Rest : Type _ := {h : H // h ≠ a ∧ h ≠ G.flip a}

open Classical in
/-- A permutation of the half-edges with the two ends of an edge left out: a half-edge goes to the
next one that is not left out. -/
noncomputable def skip (τ : Equiv.Perm H) : Equiv.Perm (Rest G a) :=
  ((τ.deletePoint a).deletePoint (G.flip a)).subtypePerm fun h => by
    have hb := deletePoint_apply_self (τ.deletePoint a) (G.flip a)
    have ha : (τ.deletePoint a).deletePoint (G.flip a) a = a := by
      rw [deletePoint_apply_of_ne _ (G.flip_ne a).symm, deletePoint_apply_self,
        if_neg (G.flip_ne a).symm]
    have key : ∀ c, (τ.deletePoint a).deletePoint (G.flip a) c = c →
        ((τ.deletePoint a).deletePoint (G.flip a) h ≠ c ↔ h ≠ c) := fun c hc =>
      not_congr ⟨fun e => Equiv.injective _ (e.trans hc.symm), fun e => by rw [e, hc]⟩
    exact and_congr (key _ ha) (key _ hb)

/-- The half-edge to which one goes is the first on the cycle that is not left out. -/
theorem exists_pow_skip (τ : Equiv.Perm H) (h : Rest G a) :
    ∃ n : ℕ, 0 < n ∧ (τ ^ n) h = skip G a τ h ∧
      ∀ i : ℕ, 0 < i → i < n → (τ ^ i) h ∉ Set.range (Subtype.val : Rest G a → H) := by
  classical
  have hr : Set.range (Subtype.val : Rest G a → H) = {h | h ≠ a ∧ h ≠ G.flip a} :=
    Subtype.range_coe
  have hs : (skip G a τ h : H) = (τ.deletePoint a).deletePoint (G.flip a) h := rfl
  rw [hr, hs, deletePoint_apply_of_ne _ h.2.2, deletePoint_apply_of_ne _ h.2.1,
    deletePoint_apply_of_ne _ (G.flip_ne a)]
  by_cases h1 : τ h = a
  · rw [if_pos h1]
    by_cases h2 : τ a = G.flip a
    · have h3 : τ (G.flip a) ≠ a := fun e => h.2.2 (τ.injective (h1.trans e.symm))
      rw [if_pos h2, if_neg h3]
      refine ⟨3, by omega, by simp [pow_succ, h1, h2], fun i hi hi' => ?_⟩
      interval_cases i
      · simp [h1]
      · simp [pow_succ, h1, h2]
    · rw [if_neg h2]
      refine ⟨2, by omega, by simp [pow_succ, h1], fun i hi hi' => ?_⟩
      interval_cases i
      simp [h1]
  · rw [if_neg h1]
    by_cases h2 : τ h = G.flip a
    · rw [if_pos h2]
      by_cases h3 : τ (G.flip a) = a
      · rw [if_pos h3]
        refine ⟨3, by omega, by simp [pow_succ, h2, h3], fun i hi hi' => ?_⟩
        interval_cases i
        · simp [h2]
        · simp [pow_succ, h2, h3]
      · rw [if_neg h3]
        refine ⟨2, by omega, by simp [pow_succ, h2], fun i hi hi' => ?_⟩
        interval_cases i
        simp [h2]
    · rw [if_neg h2]
      exact ⟨1, by omega, by simp, fun i hi hi' => by omega⟩

/-- The half-edges that are left, in cycles that are those of a permutation of all half-edges, with
a vertex for each cycle. -/
noncomputable def minor (π : V → W) (τ : Equiv.Perm H)
    (hτ : ∀ h h', τ.SameCycle h h' ↔ π (G.vert h) = π (G.vert h')) : RibbonGraph W (Rest G a) where
  vert h := π (G.vert h)
  flip h := ⟨G.flip h, fun e => h.2.2 ((G.flip_flip h).symm.trans (congrArg G.flip e)), fun e =>
    h.2.1 ((G.flip_flip h).symm.trans ((congrArg G.flip e).trans (G.flip_flip a)))⟩
  flip_flip h := Subtype.ext (G.flip_flip h)
  flip_ne h e := G.flip_ne h (congrArg Subtype.val e)
  next := skip G a τ
  vert_next h := by
    obtain ⟨n, -, hn, -⟩ := exists_pow_skip G a τ h
    rw [← hn]
    exact ((hτ _ _).1 (sameCycle_pow_right.2 (SameCycle.refl _ _))).symm
  exists_pow_next_eq h h' e :=
    (sameCycle_of_first_return _ τ _ Subtype.val_injective (exists_pow_skip G a τ) h h'
      ((hτ _ _).2 e)).exists_nat_pow_eq

section Minor

variable {G} {π : V → W} {τ : Equiv.Perm H}
  (hτ : ∀ h h', τ.SameCycle h h' ↔ π (G.vert h) = π (G.vert h'))

/-- The edges that are left are edges of the ribbon graph. -/
noncomputable def oldEdge : (minor G a π τ hτ).Edge → G.Edge :=
  Quotient.map' Subtype.val fun _ _ h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- Different edges that are left are different edges of the ribbon graph. -/
theorem oldEdge_injective : Injective (oldEdge a hτ) := by
  intro e e'
  induction e using Quotient.inductionOn with
  | h h =>
  induction e' using Quotient.inductionOn with
  | h h' =>
  intro e
  exact Quotient.sound ((Quotient.exact e : _ ∨ _).imp Subtype.ext Subtype.ext)

/-- The edges that are left are all but the edge of `a`. -/
theorem range_oldEdge : Set.range (oldEdge a hτ) = {G.edgeOf a}ᶜ := by
  ext e
  obtain ⟨h, rfl⟩ : ∃ h, G.edgeOf h = e := Quotient.exists_rep e
  constructor
  · rintro ⟨e, he⟩ e'
    obtain ⟨h', rfl⟩ : ∃ h, (minor G a π τ hτ).edgeOf h = e := Quotient.exists_rep e
    exact ((edgeOf_eq_iff h'.1 a).1 (he.trans e')).elim h'.2.1 h'.2.2
  · intro e
    exact ⟨(minor G a π τ hτ).edgeOf ⟨h, fun e' => e (congrArg G.edgeOf e'), fun e' =>
      e ((congrArg G.edgeOf e').trans (G.edgeOf_flip a))⟩, rfl⟩

/-- A half-edge that is left lies on an edge in a set if its new edge does. -/
theorem edgeOf_mem_image_iff (F : Set (minor G a π τ hτ).Edge) (h : Rest G a) :
    G.edgeOf h ∈ oldEdge a hτ '' F ↔ (minor G a π τ hτ).edgeOf h ∈ F :=
  (oldEdge_injective a hτ).mem_set_image (a := (minor G a π τ hτ).edgeOf h)

/-- The ends of the edge of `a` lie on none of the edges that are left. -/
theorem edgeOf_notMem_image (F : Set (minor G a π τ hτ).Edge) {h : H}
    (hh : h ∉ Set.range (Subtype.val : Rest G a → H)) : G.edgeOf h ∉ oldEdge a hτ '' F := by
  rintro ⟨e, -, he⟩
  have h1 : G.edgeOf h ∈ Set.range (oldEdge a hτ) := ⟨e, he⟩
  rw [range_oldEdge] at h1
  exact hh ⟨⟨h, fun e => h1 (congrArg G.edgeOf e), fun e =>
    h1 ((congrArg G.edgeOf e).trans (G.edgeOf_flip a))⟩, rfl⟩

/-- The edge of `a` is not one of those that are left. -/
theorem edgeOf_self_notMem_image (F : Set (minor G a π τ hτ).Edge) :
    G.edgeOf a ∉ oldEdge a hτ '' F ∧ G.edgeOf (G.flip a) ∉ oldEdge a hτ '' F :=
  ⟨edgeOf_notMem_image a hτ F fun ⟨y, hy⟩ => y.2.1 hy,
    edgeOf_notMem_image a hτ F fun ⟨y, hy⟩ => y.2.2 hy⟩

open Classical in
/-- With the band of the edge of `a`, its two ends are exchanged as well. -/
theorem flipOn_insert_image (F : Set (minor G a π τ hτ).Edge) :
    G.flipOn (insert (G.edgeOf a) (oldEdge a hτ '' F)) =
      G.flipOn (oldEdge a hτ '' F) * Equiv.swap a (G.flip a) := by
  have h := G.flipOn_insert (F := (Set.toFinite (oldEdge a hτ '' F)).toFinset) (h₀ := a)
    (by simpa using (edgeOf_self_notMem_image a hτ F).1)
  rwa [Finset.coe_insert, Set.Finite.coe_toFinset] at h

open Classical in
/-- The same, with the exchange of the two ends after the others. -/
theorem flipOn_insert_image' (F : Set (minor G a π τ hτ).Edge) :
    G.flipOn (insert (G.edgeOf a) (oldEdge a hτ '' F)) =
      Equiv.swap a (G.flip a) * G.flipOn (oldEdge a hτ '' F) := by
  rw [flipOn_insert_image, Equiv.mul_swap_eq_swap_mul, flipOn_apply, flipOn_apply,
    if_neg (edgeOf_self_notMem_image a _ F).1, if_neg (edgeOf_self_notMem_image a _ F).2]

/-- The boundary circles of a spanning subgraph without the edge of `a`. -/
theorem numBoundary_minor (F : Set (minor G a π τ hτ).Edge) :
    (minor G a π τ hτ).numBoundary F =
      Nat.card (Quotient (SameCycle.setoid (τ * G.flipOn (oldEdge a hτ '' F)))) +
        (Set.range fun h => π (G.vert h))ᶜ.ncard := by
  have hcard := card_cycles_mul_of_first_return τ (G.flipOn (oldEdge a hτ '' F)) (skip G a τ)
    ((minor G a π τ hτ).flipOn F) Subtype.val Subtype.val_injective
    (fun h hh => by rw [flipOn_apply, if_neg (edgeOf_notMem_image a hτ F hh)])
    (fun h => by
      rw [flipOn_apply, flipOn_apply, edgeOf_mem_image_iff]
      split_ifs <;> rfl) (exists_pow_skip G a τ)
  obtain ⟨v, hv⟩ : ∃ v : Quotient (SameCycle.setoid τ) → W,
      ∀ h, v (Quotient.mk _ h) = π (G.vert h) :=
    ⟨Quotient.lift _ fun h h' => (hτ h h').1, fun _ => rfl⟩
  have hinj : Injective v := by
    intro p q e
    induction p using Quotient.inductionOn with
    | h h =>
    induction q using Quotient.inductionOn with
    | h h' => exact Quotient.sound ((hτ h h').2 (by rwa [hv, hv] at e))
  have hset : (Set.range (minor G a π τ hτ).vert)ᶜ = (Set.range fun h => π (G.vert h))ᶜ ∪
      v '' {q | ∀ y : Rest G a, q ≠ Quotient.mk (SameCycle.setoid τ) y} := by
    ext w
    constructor
    · intro hw
      by_cases h : w ∈ Set.range fun h => π (G.vert h)
      · obtain ⟨h, rfl⟩ := h
        exact Or.inr ⟨Quotient.mk _ h, fun y e =>
          hw ⟨y, ((hv y).symm.trans (congrArg v e.symm)).trans (hv h)⟩, hv h⟩
      · exact Or.inl h
    · rintro (hw | ⟨q, hq, rfl⟩) ⟨y, hy⟩
      · exact hw ⟨y, hy⟩
      · exact hq y (hinj ((hv _).trans hy).symm)
  rw [numBoundary, hcard, hset, Set.ncard_union_eq, Set.ncard_image_of_injective _ hinj,
    ← Nat.card_coe_set_eq {q | _}]
  · rw [add_right_comm]
    exact (add_assoc _ _ _).symm
  · rw [Set.disjoint_left]
    rintro _ hw ⟨q, -, rfl⟩
    induction q using Quotient.inductionOn with
    | h h => exact hw ⟨h, (hv h).symm⟩

omit [Finite V] in
/-- The classes of the equivalence relation that a relation generates. -/
theorem natCard_eqvGen (r : V → V → Prop) :
    Nat.card (Quotient (Relation.EqvGen.setoid r)) = Nat.card (Quot r) :=
  Nat.card_congr
    { toFun := Quotient.lift (Quot.mk r) fun _ _ h => Quot.eqvGen_sound h
      invFun := Quot.lift (Quotient.mk _) fun _ _ h => Quotient.sound (Relation.EqvGen.rel _ _ h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quot.inductionOn q fun _ => rfl }

/-- The components of a spanning subgraph, when vertices that are put together are connected in
it. -/
theorem numComponentsOn_minor (F : Set (minor G a π τ hτ).Edge) (E : Set G.Edge)
    (hπ : Surjective π) (hE : oldEdge a hτ '' F ⊆ E)
    (hE' : ∀ h, G.edgeOf h ∈ E → G.edgeOf h ∈ oldEdge a hτ '' F ∨
      π (G.vert h) = π (G.vert (G.flip h)))
    (hker : ∀ x y, π x = π y → Relation.EqvGen (Linked E) x y) :
    (minor G a π τ hτ).numComponentsOn F = G.numComponentsOn E := by
  rw [numComponentsOn_eq, numComponentsOn_eq, natCard_eqvGen, natCard_eqvGen]
  refine (CombinatorialMapB.natCard_quot_eq_of_surjective π hπ ?_ hker ?_).symm
  · rintro _ _ ⟨h, hh, rfl, rfl⟩
    rcases hE' h hh with h1 | h1
    · by_cases hr : h ∈ Set.range (Subtype.val : Rest G a → H)
      · obtain ⟨h, rfl⟩ := hr
        exact Relation.EqvGen.rel _ _ ⟨h, (edgeOf_mem_image_iff a hτ F h).1 h1, rfl, rfl⟩
      · exact absurd h1 (edgeOf_notMem_image a hτ F hr)
    · rw [h1]
      exact Relation.EqvGen.refl _
  · rintro _ _ ⟨h, hh, rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, Relation.EqvGen.rel _ _
      ⟨h, hE ((edgeOf_mem_image_iff a hτ F h).2 hh), rfl, rfl⟩⟩

/-- A sum over the sets of edges without the edge of `a`. -/
theorem finsum_mem_compl {M : Type*} [AddCommMonoid M] (f : Set G.Edge → M) :
    ∑ᶠ F ∈ 𝒫 {G.edgeOf a}ᶜ, f F =
      ∑ᶠ F : Set (minor G a π τ hτ).Edge, f (oldEdge a hτ '' F) := by
  rw [← range_oldEdge a hτ, ← Set.range_image,
    finsum_mem_range (Set.image_injective.2 (oldEdge_injective a hτ))]

end Minor

/-- The cycles of the successor are the cyclic orders at the vertices. -/
theorem sameCycle_next_iff (h h' : H) : G.next.SameCycle h h' ↔ G.vert h = G.vert h' :=
  ⟨SameCycle.rel_of_forall_rel_apply (r := fun x y => G.vert x = G.vert y)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ fun x => (G.vert_next x).symm, fun e =>
    (G.exists_pow_next_eq h h' e).elim fun n hn => ⟨n, by rw [zpow_natCast, hn]⟩⟩

/-- Deletion of the edge of `a`: its two half-edges are omitted from the cyclic orders. -/
noncomputable abbrev delete : RibbonGraph V (Rest G a) := minor G a id G.next (sameCycle_next_iff G)

/-- The vertices after the two ends of the edge of `a` have become one vertex. -/
abbrev Merged : Type _ := Quotient (Setoid.ofPair (G.vert a) (G.vert (G.flip a)))

/-- Which vertices become one. -/
theorem merged_mk_eq_iff (x y : V) :
    (Quotient.mk _ x : Merged G a) = Quotient.mk _ y ↔
      x = y ∨ (x = G.vert a ∧ G.vert (G.flip a) = y) ∨ (x = G.vert (G.flip a) ∧ G.vert a = y) := by
  have key := Setoid.sup_ofPair_rel ⊥ (G.vert a) (G.vert (G.flip a)) x y
  rw [bot_sup_eq] at key
  exact Quotient.eq.trans key

open Classical in
/-- Exchanging the successors of the two ends of an edge amalgamates the cyclic orders at its
vertices. -/
theorem sameCycle_amalgam_iff (ha : G.vert a ≠ G.vert (G.flip a)) (h h' : H) :
    (G.next * Equiv.swap a (G.flip a)).SameCycle h h' ↔
      (Quotient.mk _ (G.vert h) : Merged G a) = Quotient.mk _ (G.vert h') := by
  rw [sameCycle_mul_swap_iff_of_not_sameCycle fun h => ha ((sameCycle_next_iff G _ _).1 h),
    merged_mk_eq_iff]
  simp only [sameCycle_next_iff]

open Classical in
/-- Contraction of the edge of `a`, which is not a loop: its two ends become one vertex, at which
the two cyclic orders are amalgamated.  The half-edge before `a` is followed by the one after
`flip a`, and the one before `flip a` by the one after `a`. -/
noncomputable abbrev contract (ha : G.vert a ≠ G.vert (G.flip a)) :
    RibbonGraph (Merged G a) (Rest G a) :=
  minor G a (Quotient.mk _) (G.next * Equiv.swap a (G.flip a)) (sameCycle_amalgam_iff G a ha)

variable {G}

/-- Boundary circles after deletion. -/
theorem numBoundary_delete (F : Set (delete G a).Edge) :
    (delete G a).numBoundary F = G.numBoundary (oldEdge a (sameCycle_next_iff G) '' F) :=
  numBoundary_minor a (sameCycle_next_iff G) F

/-- Components after deletion. -/
theorem numComponentsOn_delete (F : Set (delete G a).Edge) :
    (delete G a).numComponentsOn F = G.numComponentsOn (oldEdge a (sameCycle_next_iff G) '' F) :=
  numComponentsOn_minor a (sameCycle_next_iff G) F _ surjective_id subset_rfl
    (fun _ => Or.inl) fun x y (h : x = y) => h ▸ Relation.EqvGen.refl _

variable {a}

/-- Components after contraction: those of the spanning subgraph with the contracted edge. -/
theorem numComponentsOn_contract (ha : G.vert a ≠ G.vert (G.flip a))
    (F : Set (contract G a ha).Edge) :
    (contract G a ha).numComponentsOn F =
      G.numComponentsOn (insert (G.edgeOf a) (oldEdge a (sameCycle_amalgam_iff G a ha) '' F)) := by
  refine numComponentsOn_minor a (sameCycle_amalgam_iff G a ha) F _ Quotient.mk_surjective
    (Set.subset_insert _ _) (fun h hh => ?_) fun x y h => ?_
  · refine hh.symm.imp id fun e => ?_
    have h1 := Quotient.sound (Setoid.ofPair_rel (G.vert a) (G.vert (G.flip a)))
    rcases (edgeOf_eq_iff h a).1 e with rfl | rfl
    · exact h1
    · rw [G.flip_flip]
      exact h1.symm
  · refine Setoid.eqvGen_le (s := Relation.EqvGen.setoid _) ?_ (Quotient.exact h)
    rintro _ _ ⟨rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨a, Set.mem_insert _ _, rfl, rfl⟩

/-- Boundary circles after contraction: those of the spanning subgraph with the contracted edge. -/
theorem numBoundary_contract (ha : G.vert a ≠ G.vert (G.flip a))
    (F : Set (contract G a ha).Edge) :
    (contract G a ha).numBoundary F =
      G.numBoundary (insert (G.edgeOf a) (oldEdge a (sameCycle_amalgam_iff G a ha) '' F)) := by
  refine (numBoundary_minor a (sameCycle_amalgam_iff G a ha) F).trans ?_
  rw [numBoundary, flipOn_insert_image', ← mul_assoc]
  congr 1
  have key : ∀ x y, y ∈ (Set.range G.vert)ᶜ →
      (Quotient.mk _ x : Merged G a) = Quotient.mk _ y → x = y := fun x y hy h => by
    rcases (merged_mk_eq_iff G a x y).1 h with h2 | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2
    · exact absurd ⟨_, h2⟩ hy
    · exact absurd ⟨_, h2⟩ hy
  have himage : (Set.range fun h => (Quotient.mk _ (G.vert h) : Merged G a))ᶜ =
      Quotient.mk _ '' (Set.range G.vert)ᶜ := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, rfl⟩ := Quotient.exists_rep w
      exact ⟨v, fun ⟨h, hh⟩ => hw ⟨h, congrArg _ hh⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩ ⟨h, hh⟩
      exact hv ⟨h, key _ _ hv hh⟩
  rw [himage]
  exact Set.InjOn.ncard_image fun x _ y hy => key x y hy

/-- The components when the edge of `a` is added: if its ends were not connected, two become one. -/
theorem numComponentsOn_insert (E : Set G.Edge) :
    (Relation.EqvGen (Linked E) (G.vert a) (G.vert (G.flip a)) →
      G.numComponentsOn (insert (G.edgeOf a) E) = G.numComponentsOn E) ∧
    (¬ Relation.EqvGen (Linked E) (G.vert a) (G.vert (G.flip a)) →
      G.numComponentsOn (insert (G.edgeOf a) E) + 1 = G.numComponentsOn E) := by
  have hsup : Relation.EqvGen.setoid (Linked (insert (G.edgeOf a) E)) =
      Relation.EqvGen.setoid (Linked E) ⊔ Setoid.ofPair (G.vert a) (G.vert (G.flip a)) := by
    refine le_antisymm (Setoid.eqvGen_le ?_) (sup_le (Setoid.eqvGen_mono ?_) (Setoid.eqvGen_le ?_))
    · rintro _ _ ⟨h, hh | hh, rfl, rfl⟩
      · have h1 := Setoid.ofPair_rel (G.vert a) (G.vert (G.flip a))
        refine (le_sup_right : Setoid.ofPair (G.vert a) (G.vert (G.flip a)) ≤ _) ?_
        rcases (edgeOf_eq_iff h a).1 hh with rfl | rfl
        · exact h1
        · rw [G.flip_flip]
          exact Setoid.symm' _ h1
      · exact (le_sup_left : Relation.EqvGen.setoid _ ≤ _)
          (Relation.EqvGen.rel _ _ ⟨h, hh, rfl, rfl⟩)
    · exact fun u v ⟨h, hh, h1⟩ => ⟨h, Or.inr hh, h1⟩
    · rintro _ _ ⟨rfl, rfl⟩
      exact Relation.EqvGen.rel _ _ ⟨a, Or.inl rfl, rfl, rfl⟩
  rw [numComponentsOn_eq, numComponentsOn_eq, hsup]
  exact ⟨fun h => Setoid.card_quotient_sup_ofPair_of_rel (Relation.EqvGen.setoid (Linked E)) h,
    fun h => Setoid.card_quotient_sup_ofPair_of_not_rel (Relation.EqvGen.setoid (Linked E)) h⟩

/-- The summand of the Bollobás–Riordan polynomial for a spanning subgraph with `e` edges, `k`
components and `f` boundary circles, in a ribbon graph with `v` vertices and `k₀` components:
`(x - 1) ^ (k - k₀) * y ^ n * z ^ g` for the nullity `n = e - v + k` and the genus `g`, where
`2 g = 2 k - v + e - f`. -/
noncomputable def summand (k₀ v e k f : ℕ) : MvPolynomial (Fin 3) ℤ :=
  (MvPolynomial.X 0 - 1) ^ (k - k₀) * MvPolynomial.X 1 ^ (e + k - v) *
    MvPolynomial.X 2 ^ ((2 * k + e - (v + f)) / 2)

/-- Contraction lowers the numbers of vertices and edges and keeps the summand. -/
theorem summand_succ (k₀ v e k f : ℕ) : summand k₀ (v + 1) (e + 1) k f = summand k₀ v e k f := by
  rw [summand, summand, show e + 1 + k - (v + 1) = e + k - v by omega,
    show 2 * k + (e + 1) - (v + 1 + f) = 2 * k + e - (v + f) by omega]

/-- Taking a bridge away multiplies the summand with `x - 1`. -/
theorem summand_bridge {k₀ k : ℕ} (h : k₀ ≤ k) (v e f : ℕ) :
    summand k₀ v e (k + 1) (f + 1) = (MvPolynomial.X 0 - 1) * summand k₀ v (e + 1) k f := by
  rw [summand, summand, show k + 1 - k₀ = k - k₀ + 1 by omega,
    show e + (k + 1) - v = e + 1 + k - v by omega,
    show 2 * (k + 1) + e - (v + (f + 1)) = 2 * k + (e + 1) - (v + f) by omega]
  ring

variable (G) in
/-- The Bollobás–Riordan polynomial in terms of the numbers of the source. -/
theorem bollobasRiordan_eq_finsum : G.bollobasRiordan =
    ∑ᶠ F : Set G.Edge, summand (G.numComponentsOn Set.univ) (Nat.card V) F.ncard
      (G.numComponentsOn F) (G.numBoundary F) := by
  classical
  let := Fintype.ofFinite G.Edge
  rw [finsum_eq_sum_of_fintype, ← Fintype.finsetEquivSet.sum_comp, bollobasRiordan]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h1 := G.rank_add_numComponentsOn ↑F
  have h2 := G.rank_add_numComponentsOn Set.univ
  have h3 := G.nullity_add_rank ↑F
  have h4 := Graph.rank_le_rank_of_subset (G := G.underlyingGraph) (Set.toFinite _)
    (Set.subset_univ (F : Set G.Edge))
  rw [summand, Fintype.finsetEquivSet_apply]
  congr 3 <;> omega

/-- The spanning subgraphs without and with the edge of `a`. -/
theorem finsum_edges {M : Type*} [AddCommMonoid M] (f : Set G.Edge → M) :
    ∑ᶠ F, f F =
      ∑ᶠ F ∈ 𝒫 {G.edgeOf a}ᶜ, f F + ∑ᶠ F ∈ 𝒫 {G.edgeOf a}ᶜ, f (insert (G.edgeOf a) F) := by
  have h : G.edgeOf a ∉ ({G.edgeOf a}ᶜ : Set G.Edge) := Set.notMem_compl_iff.2 rfl
  rw [← finsum_mem_powerset_insert (Set.toFinite _) h, Set.insert_eq, Set.union_compl_self,
    Set.powerset_univ, finsum_mem_univ]

/-- Every edge is that of `a` or one of those that are left. -/
theorem insert_image_univ {π : V → W} {τ : Equiv.Perm H}
    (hτ : ∀ h h', τ.SameCycle h h' ↔ π (G.vert h) = π (G.vert h')) :
    insert (G.edgeOf a) (oldEdge a hτ '' Set.univ) = Set.univ := by
  rw [Set.image_univ, range_oldEdge, Set.insert_eq, Set.union_compl_self]

/-- Contraction takes one vertex away. -/
theorem card_merged (ha : G.vert a ≠ G.vert (G.flip a)) :
    Nat.card (Merged G a) + 1 = Nat.card V := by
  have h := Setoid.card_quotient_sup_ofPair_of_not_rel (⊥ : Setoid V) ha
  rw [bot_sup_eq] at h
  exact h.trans (Nat.card_congr (Setoid.quotientBotEquiv (α := V)))

/-- Contraction keeps the number of components. -/
theorem numComponentsOn_contract_univ (ha : G.vert a ≠ G.vert (G.flip a)) :
    (contract G a ha).numComponentsOn Set.univ = G.numComponentsOn Set.univ := by
  rw [numComponentsOn_contract, insert_image_univ]

/-- Deletion of an edge that is not a bridge keeps the number of components. -/
theorem numComponentsOn_delete_univ
    (hb : (delete G a).numComponentsOn Set.univ ≠ G.numComponentsOn Set.univ + 1) :
    (delete G a).numComponentsOn Set.univ = G.numComponentsOn Set.univ := by
  have h1 := numComponentsOn_insert (a := a)
    (oldEdge (π := id) a (sameCycle_next_iff G) '' Set.univ)
  rw [insert_image_univ, ← numComponentsOn_delete] at h1
  exact (em _).elim (fun h => (h1.1 h).symm) fun h => absurd (h1.2 h).symm hb

/-- **Contraction and deletion.** -/
theorem bollobasRiordan_eq_add (ha : G.vert a ≠ G.vert (G.flip a))
    (hb : (delete G a).numComponentsOn Set.univ ≠ G.numComponentsOn Set.univ + 1) :
    G.bollobasRiordan = (delete G a).bollobasRiordan + (contract G a ha).bollobasRiordan := by
  rw [bollobasRiordan_eq_finsum, bollobasRiordan_eq_finsum, bollobasRiordan_eq_finsum,
    finsum_edges (a := a), finsum_mem_compl a (π := id) (sameCycle_next_iff G),
    finsum_mem_compl a (sameCycle_amalgam_iff G a ha)]
  congr 1
  · refine finsum_congr fun F => ?_
    rw [numComponentsOn_delete_univ hb, numComponentsOn_delete, numBoundary_delete,
      Set.ncard_image_of_injective _ (oldEdge_injective a _)]
  · refine finsum_congr fun F => ?_
    rw [numComponentsOn_contract_univ, numComponentsOn_contract, numBoundary_contract,
      Set.ncard_insert_of_notMem (edgeOf_self_notMem_image a _ F).1,
      Set.ncard_image_of_injective _ (oldEdge_injective a _), ← card_merged ha, summand_succ]

/-- The ends of a bridge are not connected without it. -/
theorem not_eqvGen_of_bridge
    (hb : (delete G a).numComponentsOn Set.univ = G.numComponentsOn Set.univ + 1) {E : Set G.Edge}
    (hE : G.edgeOf a ∉ E) : ¬ Relation.EqvGen (Linked E) (G.vert a) (G.vert (G.flip a)) := by
  intro h
  have h1 := (numComponentsOn_insert (a := a)
    (oldEdge (π := id) a (sameCycle_next_iff G) '' Set.univ)).1 <| by
      refine h.mono fun u v ⟨x, hx, hx'⟩ => ⟨x, ?_, hx'⟩
      rw [Set.image_univ, range_oldEdge]
      exact fun e => hE ((show G.edgeOf x = G.edgeOf a from e) ▸ hx)
  rw [insert_image_univ, ← numComponentsOn_delete, hb] at h1
  omega

/-- **Contraction of a bridge.** -/
theorem bollobasRiordan_eq_mul (ha : G.vert a ≠ G.vert (G.flip a))
    (hb : (delete G a).numComponentsOn Set.univ = G.numComponentsOn Set.univ + 1) :
    G.bollobasRiordan = MvPolynomial.X 0 * (contract G a ha).bollobasRiordan := by
  classical
  rw [bollobasRiordan_eq_finsum, bollobasRiordan_eq_finsum, finsum_edges (a := a),
    finsum_mem_compl a (sameCycle_amalgam_iff G a ha),
    finsum_mem_compl a (sameCycle_amalgam_iff G a ha),
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _), mul_finsum]
  refine finsum_congr fun F => ?_
  have he := (edgeOf_self_notMem_image a (sameCycle_amalgam_iff G a ha) F).1
  have h3 := (numComponentsOn_insert _).2 (not_eqvGen_of_bridge hb he)
  have h4 : G.numBoundary (oldEdge a (sameCycle_amalgam_iff G a ha) '' F) = G.numBoundary
      (insert (G.edgeOf a) (oldEdge a (sameCycle_amalgam_iff G a ha) '' F)) + 1 := by
    have h5 := card_cycles_mul_swap_of_not_sameCycle
      (G.next * G.flipOn (oldEdge a (sameCycle_amalgam_iff G a ha) '' F)) (x := a) (y := G.flip a)
      fun h => not_eqvGen_of_bridge hb he (G.eqvGen_vert_of_sameCycle _ h)
    rw [numBoundary, numBoundary, flipOn_insert_image, ← mul_assoc, ← h5]
    exact (add_right_comm _ _ _).symm
  have h6 : G.numComponentsOn Set.univ ≤
      G.numComponentsOn (insert (G.edgeOf a) (oldEdge a (sameCycle_amalgam_iff G a ha) '' F)) := by
    rw [numComponentsOn_eq, numComponentsOn_eq]
    exact Setoid.card_quotient_le_of_le
      (Setoid.eqvGen_mono fun u v ⟨x, _, hx⟩ => ⟨x, Set.mem_univ _, hx⟩)
  rw [numComponentsOn_contract_univ, numComponentsOn_contract, numBoundary_contract, ← h3, h4,
    summand_bridge h6, Set.ncard_insert_of_notMem he,
    Set.ncard_image_of_injective _ (oldEdge_injective a _), ← card_merged ha, summand_succ]
  ring

variable (G) in
/-- **One vertex.**  Every spanning subgraph is connected, and its nullity is its number of
edges. -/
theorem bollobasRiordan_eq_of_card_eq_one (hV : Nat.card V = 1) :
    G.bollobasRiordan = ∑ᶠ F : Set G.Edge,
      MvPolynomial.X 1 ^ F.ncard * MvPolynomial.X 2 ^ ((F.ncard + 1 - G.numBoundary F) / 2) := by
  have hk : ∀ F, G.numComponentsOn F = 1 := fun F => by
    have : Subsingleton V := (Nat.card_eq_one_iff_unique.1 hV).1
    have : Nonempty V := (Nat.card_eq_one_iff_unique.1 hV).2
    rw [numComponentsOn_eq, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, Nonempty.map (Quotient.mk _) this⟩
  rw [bollobasRiordan_eq_finsum]
  refine finsum_congr fun F => ?_
  rw [summand, hk, hk, hV, show 2 * 1 + F.ncard - (1 + G.numBoundary F) =
    F.ncard + 1 - G.numBoundary F by omega]
  simp

/-- **The rules determine the polynomial of a connected ribbon graph.** -/
theorem eq_bollobasRiordan
    (P : ∀ {V : Type u} {H : Type v} [Finite V] [Finite H],
      RibbonGraph V H → MvPolynomial (Fin 3) ℤ)
    (hadd : ∀ {V : Type u} {H : Type v} [Finite V] [Finite H] (G : RibbonGraph V H) (a : H)
      (ha : G.vert a ≠ G.vert (G.flip a)),
      (delete G a).numComponentsOn Set.univ ≠ G.numComponentsOn Set.univ + 1 →
        P G = P (delete G a) + P (contract G a ha))
    (hmul : ∀ {V : Type u} {H : Type v} [Finite V] [Finite H] (G : RibbonGraph V H) (a : H)
      (ha : G.vert a ≠ G.vert (G.flip a)),
      (delete G a).numComponentsOn Set.univ = G.numComponentsOn Set.univ + 1 →
        P G = MvPolynomial.X 0 * P (contract G a ha))
    (hone : ∀ {V : Type u} {H : Type v} [Finite V] [Finite H] (G : RibbonGraph V H),
      Nat.card V = 1 → P G = ∑ᶠ F : Set G.Edge,
        MvPolynomial.X 1 ^ F.ncard * MvPolynomial.X 2 ^ ((F.ncard + 1 - G.numBoundary F) / 2))
    {V : Type u} {H : Type v} [Finite V] [Finite H] (G : RibbonGraph V H)
    (hG : G.numComponentsOn Set.univ = 1) : P G = G.bollobasRiordan := by
  induction hn : Nat.card H using Nat.strong_induction_on generalizing V H with
  | _ n ih =>
    by_cases h : ∃ a, G.vert a ≠ G.vert (G.flip a)
    · obtain ⟨a, ha⟩ := h
      have hlt : Nat.card (Rest G a) < n := hn ▸ Finite.card_subtype_lt (x := a) fun h => h.1 rfl
      have hc := ih _ hlt (contract G a ha) ((numComponentsOn_contract_univ ha).trans hG) rfl
      by_cases hb : (delete G a).numComponentsOn Set.univ = G.numComponentsOn Set.univ + 1
      · rw [hmul G a ha hb, bollobasRiordan_eq_mul ha hb, hc]
      · rw [hadd G a ha hb, bollobasRiordan_eq_add ha hb, hc,
          ih _ hlt (delete G a) ((numComponentsOn_delete_univ hb).trans hG) rfl]
    · have hV : Nat.card V = 1 := by
        have hbot : Relation.EqvGen.setoid (Linked (G := G) Set.univ) = ⊥ :=
          le_bot_iff.1 (Setoid.eqvGen_le fun u v ⟨x, _, hu, hv⟩ =>
            hu.symm.trans ((not_not.1 fun e => h ⟨x, e⟩).trans hv))
        rw [← hG, numComponentsOn_eq, hbot]
        exact (Nat.card_congr (Setoid.quotientBotEquiv (α := V))).symm
      rw [hone G hV, bollobasRiordan_eq_of_card_eq_one G hV]

end Checks.BollobasRiordan
