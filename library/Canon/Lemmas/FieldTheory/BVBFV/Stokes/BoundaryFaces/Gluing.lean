/-
Graphs taken apart along a cluster of bulk and boundary vertices.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.ListSplit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Split
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder

/-!
# Taking a graph apart along a cluster with boundary vertices

For a splitting of the bulk vertices and of the variables, the variables of the cluster all
composite, a graph is the same as the joins inside the cluster and a graph on the others and on
the external insertions of the cluster, these numbered in their order.

## Main definitions

* `BVBFV.externalEquiv`: the external insertions numbered in their order.
* `BVBFV.ListSplit.innerJoins`, `BVBFV.ListSplit.outerJoins`, `BVBFV.ListSplit.glue`: the parts of
  a graph and the graph of parts.

## Main results

* `BVBFV.ListSplit.sum_graphs`: a sum over graphs is a sum over the parts.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

section External

variable {a : ℕ} {τ : Fin a → V.Monomial} {S : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external insertions are the unjoined ones. -/
theorem mem_externalInsertions {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}
    (g : HalfEdge V G τ S) : g ∈ externalInsertions V G τ S Q ↔ Q g = none := by
  simp [externalInsertions, mem_insertionList]

/-- The number of external insertions. -/
abbrev externalCount (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : ℕ :=
  (externalInsertions V G τ S Q).length

open Classical in
/-- The external insertions numbered in their order. -/
def externalEquiv (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    Fin (externalCount Q) ≃ {g : HalfEdge V G τ S // Q g = none} :=
  (List.Nodup.getEquiv (externalInsertions V G τ S Q)
    (nodup_insertionList.filter _)).trans (Equiv.subtypeEquivRight mem_externalInsertions)

/-- The fields of the external insertions. -/
def externalFields (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    Fin (externalCount Q) → ι ⊕ ι :=
  fun i => ((externalInsertions V G τ S Q).get i).field

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertion with a number. -/
@[simp]
theorem coe_externalEquiv (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S))
    (i : Fin (externalCount Q)) :
    (externalEquiv Q i).1 = (externalInsertions V G τ S Q).get i :=
  rfl

end External

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

/-- The insertions of the cluster, with their monomials. -/
abbrev InnerEdge (_L : ListSplit S R l) (e : Fin a ⊕ Fin o ≃ Fin K) (τ : Fin K → V.Monomial) :
    Type :=
  HalfEdge V G (fun i => τ ((e ∘ Sum.inl) i)) S

/-- The insertions outside the cluster, with their monomials. -/
abbrev OuterEdge (_L : ListSplit S R l) (e : Fin a ⊕ Fin o ≃ Fin K) (τ : Fin K → V.Monomial) :
    Type :=
  HalfEdge V G (fun i => τ ((e ∘ Sum.inr) i)) R

/-- An insertion of the cluster, among all. -/
abbrev innerInsertion : L.InnerEdge e τ → HalfEdge V G τ l :=
  L.inner.insertion (e ∘ Sum.inl)

/-- An insertion outside the cluster, among all. -/
abbrev outerInsertion : L.OuterEdge e τ → HalfEdge V G τ l :=
  L.outer.insertion (e ∘ Sum.inr)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Sorting an insertion of the cluster. -/
@[simp]
theorem symm_innerInsertion (g : L.InnerEdge e τ) :
    (L.insertionEquiv e).symm (L.innerInsertion e g) = Sum.inl g :=
  (L.insertionEquiv e).symm_apply_apply (Sum.inl g)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Sorting another insertion. -/
@[simp]
theorem symm_outerInsertion (g : L.OuterEdge e τ) :
    (L.insertionEquiv e).symm (L.outerInsertion e g) = Sum.inr g :=
  (L.insertionEquiv e).symm_apply_apply (Sum.inr g)

/-- The joins inside the cluster of a graph. -/
def innerJoins (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    L.InnerEdge e τ → Option (L.InnerEdge e τ) :=
  fun g => (P (L.innerInsertion e g)).getLeft?.bind fun h =>
    ((L.insertionEquiv e).symm h).getLeft?

variable (Q : L.InnerEdge e τ → Option (L.InnerEdge e τ))

/-- A numbered external insertion or one outside the cluster, among all. -/
def slotInsertion : Fin (externalCount Q) ⊕ L.OuterEdge e τ → HalfEdge V G τ l :=
  Sum.elim (fun i => L.innerInsertion e (externalEquiv Q i).1) (L.outerInsertion e)

open Classical in
/-- The graph of joins inside the cluster and a graph outside. -/
def glue (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
      (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length) :
    HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length :=
  fun h => match (L.insertionEquiv e).symm h with
    | Sum.inl g =>
        if hg : Q g = none then
          (P' (Sum.inl ((externalEquiv Q).symm ⟨g, hg⟩))).map (L.slotInsertion e Q) L.outer.position
        else Sum.inl (L.innerInsertion e ((Q g).getD g))
    | Sum.inr g => (P' (Sum.inr g)).map (L.slotInsertion e Q) L.outer.position

open Classical in
/-- The slot of an insertion that is external to the cluster. -/
def toSlot (h : HalfEdge V G τ l) (b : Fin (externalCount Q) ⊕ L.OuterEdge e τ) :
    Fin (externalCount Q) ⊕ L.OuterEdge e τ :=
  match (L.insertionEquiv e).symm h with
    | Sum.inl g => if hg : Q g = none then Sum.inl ((externalEquiv Q).symm ⟨g, hg⟩) else b
    | Sum.inr g => Sum.inr g

/-- The graph outside the cluster. -/
def outerJoins (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    Fin (externalCount Q) ⊕ L.OuterEdge e τ →
      (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length :=
  fun b => match P (L.slotInsertion e Q b) with
    | Sum.inl h => Sum.inl (L.toSlot e Q h b)
    | Sum.inr c => match (Equiv.ofBijective _ L.bijective).symm c with
        | Sum.inl _ => Sum.inl b
        | Sum.inr c' => Sum.inr c'

variable {Q} {P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field at a slot. -/
theorem field_slotInsertion (b : Fin (externalCount Q) ⊕ L.OuterEdge e τ) :
    (L.slotInsertion e Q b).field = slotField (externalFields Q) b := by
  rcases b with i | g <;> simp [slotInsertion, slotField, externalFields]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The glued graph at a slot. -/
@[simp]
theorem glue_slotInsertion (b : Fin (externalCount Q) ⊕ L.OuterEdge e τ) :
    L.glue e Q P' (L.slotInsertion e Q b) =
      (P' b).map (L.slotInsertion e Q) L.outer.position := by
  rcases b with i | g
  · simp only [glue, slotInsertion, Sum.elim_inl, symm_innerInsertion]
    rw [dif_pos (externalEquiv Q i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  · simp [glue, slotInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The glued graph at an internal insertion. -/
theorem glue_internal {g g' : L.InnerEdge e τ} (hg : Q g = some g') :
    L.glue e Q P' (L.innerInsertion e g) = Sum.inl (L.innerInsertion e g') := by
  simp [glue, hg]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion is at a slot or internal to the cluster. -/
theorem slot_or_internal (Q : L.InnerEdge e τ → Option (L.InnerEdge e τ))
    (h : HalfEdge V G τ l) :
    (∃ b, h = L.slotInsertion e Q b) ∨ ∃ g g', h = L.innerInsertion e g ∧ Q g = some g' := by
  obtain ⟨g | g, rfl⟩ := (L.insertionEquiv e).surjective h
  · cases hg : Q g with
    | none =>
      refine Or.inl ⟨Sum.inl ((externalEquiv Q).symm ⟨g, hg⟩), ?_⟩
      simp only [slotInsertion, Sum.elim_inl, Equiv.apply_symm_apply]
      rfl
    | some g' => exact Or.inr ⟨g, g', rfl, hg⟩
  · exact Or.inl ⟨Sum.inr g, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slot of an insertion at a slot. -/
@[simp]
theorem toSlot_slotInsertion (b c : Fin (externalCount Q) ⊕ L.OuterEdge e τ) :
    L.toSlot e Q (L.slotInsertion e Q b) c = b := by
  rcases b with i | g
  · simp only [toSlot, slotInsertion, Sum.elim_inl, symm_innerInsertion]
    rw [dif_pos (externalEquiv Q i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  · simp [toSlot, slotInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Different slots are different insertions. -/
theorem injective_slotInsertion : Function.Injective (L.slotInsertion e Q) := fun b c h => by
  have := congrArg (fun z => L.toSlot e Q z b) h
  simpa using this

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion at a slot is not internal. -/
theorem slotInsertion_ne_internal {b : Fin (externalCount Q) ⊕ L.OuterEdge e τ}
    {g g' : L.InnerEdge e τ} (hg : Q g = some g') :
    L.slotInsertion e Q b ≠ L.innerInsertion e g := by
  intro h
  rcases b with i | g''
  · have := L.inner.injective_insertion (e.injective.comp Sum.inl_injective) h
    rw [← this, (externalEquiv Q i).2] at hg
    simp at hg
  · have h2 := congrArg (L.insertionEquiv e).symm h
    rw [show L.slotInsertion e Q (Sum.inr g'') = L.outerInsertion e g'' from rfl,
      symm_outerInsertion, symm_innerInsertion] at h2
    simp at h2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Slots may be joined as their fields and vertices allow. -/
theorem canJoin_slotInsertion {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
    {b b' : Fin (externalCount Q) ⊕ L.OuterEdge e τ}
    (hf : (∃ i, slotField (externalFields Q) b = Sum.inl i ∧
        slotField (externalFields Q) b' = Sum.inr i) ∨
      ∃ i, slotField (externalFields Q) b = Sum.inr i ∧
        slotField (externalFields Q) b' = Sum.inl i)
    (hne : ∀ i i', b = Sum.inl i → b' = Sum.inl i' → False)
    (hv : ∀ g g', b = Sum.inr (Sum.inl g) → b' = Sum.inr (Sum.inl g') → g.1 ≠ g'.1) :
    (L.slotInsertion e Q b).CanJoin (L.slotInsertion e Q b') := by
  rcases b with i | g <;> rcases b' with i' | g'
  · exact (hne i i' rfl rfl).elim
  · refine (L.canJoin_cross e _ g').2 ?_
    simpa [slotField, externalFields] using hf
  · have hf' : (∃ j, (externalEquiv Q i').1.field = Sum.inl j ∧ g.field = Sum.inr j) ∨
        ∃ j, (externalEquiv Q i').1.field = Sum.inr j ∧ g.field = Sum.inl j := by
      rcases hf with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
      · exact Or.inr ⟨j, h2, h1⟩
      · exact Or.inl ⟨j, h2, h1⟩
    have h := (L.canJoin_cross e (externalEquiv Q i').1 g).2 hf'
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, fun u u' hu hu' he => h2 u' u hu' hu he.symm⟩
    rcases h1 with ⟨j, hj, hj'⟩ | ⟨j, hj, hj'⟩
    · exact Or.inr ⟨j, hj', hj⟩
    · exact Or.inl ⟨j, hj', hj⟩
  · refine (L.outer.canJoin_insertion (e.injective.comp Sum.inr_injective) g g').2 ⟨?_, ?_⟩
    · simpa [slotField] using hf
    · intro u u' hu hu'
      subst hu hu'
      exact hv u u' rfl rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Residual variables lie outside a cluster whose variables are composite. -/
theorem exists_outer_position (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    {c : Fin l.length} (hc : CompositeIndex.block? (l.get c).1 = none) :
    ∃ c', L.outer.position c' = c ∧ CompositeIndex.block? (R.get c').1 = none := by
  obtain ⟨c' | c', rfl⟩ := L.bijective.2 c
  · rw [Sum.elim_inl, L.inner.get_position] at hc
    have h := hS c'
    rw [hc] at h
    simp at h
  · exact ⟨c', rfl, by rw [← L.outer.get_position]; exact hc⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The glued graph is a graph.** -/
theorem isGraph_glue (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P') :
    IsGraph V G τ l (L.glue e Q P') := by
  refine ⟨fun h h' hh => ?_, fun h c hh => ?_, fun c hc => ?_⟩
  · rcases L.slot_or_internal e Q h with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [glue_slotInsertion] at hh
      rcases hPb : P' b with b' | c <;> rw [hPb] at hh <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at hh
      subst hh
      obtain ⟨e', hf, hne, hv⟩ := hP'.1 b b' hPb
      exact ⟨by simp [e'], L.canJoin_slotInsertion e hf hne hv⟩
    · rw [glue_internal L e hg] at hh
      obtain rfl := Sum.inl.inj hh
      obtain ⟨e', hj⟩ := hQ g g' hg
      exact ⟨glue_internal L e e',
        (L.inner.canJoin_insertion (e.injective.comp Sum.inl_injective) g g').2 hj⟩
  · rcases L.slot_or_internal e Q h with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [glue_slotInsertion] at hh
      rcases hPb : P' b with b' | c' <;> rw [hPb] at hh <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at hh
      subst hh
      obtain ⟨i, t, ht⟩ := hP'.2.1 b c' hPb
      exact ⟨i, t, by rw [L.outer.get_position, field_slotInsertion]; exact ht⟩
    · rw [glue_internal L e hg] at hh
      simp at hh
  · obtain ⟨c', rfl, hc'⟩ := L.exists_outer_position hS hc
    obtain ⟨b, hb, huniq⟩ := hP'.2.2 c' hc'
    refine ⟨L.slotInsertion e Q b, by simp [hb], fun h hh => ?_⟩
    rcases L.slot_or_internal e Q h with ⟨b', rfl⟩ | ⟨g, g', rfl, hg⟩
    · simp only [glue_slotInsertion] at hh
      rcases hPb : P' b' with b'' | c'' <;> rw [hPb] at hh <;> simp at hh
      rw [huniq b' (L.outer.strictMono.injective hh ▸ hPb)]
    · simp [glue_internal L e hg] at hh

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The inner joins of the glued graph. -/
theorem innerJoins_glue (hP' : IsOuterGraph (externalFields Q) P') :
    L.innerJoins e (L.glue e Q P') = Q := by
  funext g
  cases hg : Q g with
  | some g' => simp [innerJoins, glue_internal L e hg]
  | none =>
    have hs : L.innerInsertion e g =
        L.slotInsertion e Q (Sum.inl ((externalEquiv Q).symm ⟨g, hg⟩)) := by
      simp only [slotInsertion, Sum.elim_inl, Equiv.apply_symm_apply]
    rw [innerJoins, hs, glue_slotInsertion]
    rcases hP : P' (Sum.inl ((externalEquiv Q).symm ⟨g, hg⟩)) with (i | g') | c
    · exact ((hP'.1 _ _ hP).2.2.1 _ _ rfl rfl).elim
    · simp [slotInsertion]
    · simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The outer joins of the glued graph. -/
theorem outerJoins_glue : L.outerJoins e Q (L.glue e Q P') = P' := by
  funext b
  rw [outerJoins, glue_slotInsertion]
  rcases hb : P' b with b' | c
  · simp
  · simp only [Sum.map_inr]
    rw [show (Equiv.ofBijective _ L.bijective).symm (L.outer.position c) = Sum.inr c from
      (Equiv.ofBijective _ L.bijective).symm_apply_apply (Sum.inr c)]

variable {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The inner joins of a graph. -/
theorem innerJoins_eq_some {g g' : L.InnerEdge e τ} :
    L.innerJoins e P g = some g' ↔
      P (L.innerInsertion e g) = Sum.inl (L.innerInsertion e g') := by
  constructor
  · intro h
    rcases hP : P (L.innerInsertion e g) with h' | c
    · simp only [innerJoins, hP, Sum.getLeft?_inl, Option.bind_some,
        Sum.getLeft?_eq_some_iff] at h
      rw [(L.insertionEquiv e).symm_apply_eq.1 h]
      rfl
    · simp [innerJoins, hP] at h
  · intro h
    simp [innerJoins, h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The inner joins of a graph join. -/
theorem isJoining_innerJoins (hP : IsGraph V G τ l P) :
    IsJoining V G _ S (L.innerJoins e P) := fun g g' h => by
  obtain ⟨e', hj⟩ := hP.1 _ _ ((L.innerJoins_eq_some e).1 h)
  exact ⟨(L.innerJoins_eq_some e).2 e',
    (L.inner.canJoin_insertion (e.injective.comp Sum.inl_injective) g g').1 hj⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An external insertion of the cluster is joined to none of it. -/
theorem ne_internal_of_slot (hP : IsGraph V G τ l P) (hPQ : L.innerJoins e P = Q)
    {b : Fin (externalCount Q) ⊕ L.OuterEdge e τ} {g g' : L.InnerEdge e τ}
    (hg : Q g = some g') : P (L.slotInsertion e Q b) ≠ Sum.inl (L.innerInsertion e g) := by
  intro hP1
  have h2 := (L.innerJoins_eq_some e).1 ((congrFun hPQ g).trans hg)
  rw [(hP.1 _ _ hP1).1, Sum.inl.injEq] at h2
  have hg' : Q g' = some g := by
    rw [← hPQ]
    exact (L.isJoining_innerJoins e hP g g' ((congrFun hPQ g).trans hg)).1
  exact L.slotInsertion_ne_internal e hg' h2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A slot joined in a graph is joined to a slot. -/
theorem exists_slot_of_isGraph (hP : IsGraph V G τ l P) (hPQ : L.innerJoins e P = Q)
    {b : Fin (externalCount Q) ⊕ L.OuterEdge e τ} {h' : HalfEdge V G τ l}
    (hb : P (L.slotInsertion e Q b) = Sum.inl h') :
    ∃ b', h' = L.slotInsertion e Q b' ∧ L.outerJoins e Q P b = Sum.inl b' := by
  rcases L.slot_or_internal e Q h' with ⟨b', rfl⟩ | ⟨g, g', rfl, hg⟩
  · exact ⟨b', rfl, by simp [outerJoins, hb]⟩
  · exact absurd hb (L.ne_internal_of_slot e hP hPQ hg)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A slot carrying a variable in a graph carries one outside the cluster. -/
theorem exists_leaf_of_isGraph (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hP : IsGraph V G τ l P) {b : Fin (externalCount Q) ⊕ L.OuterEdge e τ} {c : Fin l.length}
    (hb : P (L.slotInsertion e Q b) = Sum.inr c) :
    ∃ c', L.outer.position c' = c ∧ L.outerJoins e Q P b = Sum.inr c' := by
  obtain ⟨c', rfl, -⟩ := L.exists_outer_position hS (block_eq_none_of_isGraph hP _ c hb)
  refine ⟨c', rfl, ?_⟩
  simp only [outerJoins, hb]
  rw [show (Equiv.ofBijective _ L.bijective).symm (L.outer.position c') = Sum.inr c' from
    (Equiv.ofBijective _ L.bijective).symm_apply_apply (Sum.inr c')]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Gluing the parts of a graph gives it back. -/
theorem glue_outerJoins (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hP : IsGraph V G τ l P) (hPQ : L.innerJoins e P = Q) :
    L.glue e Q (L.outerJoins e Q P) = P := by
  funext h
  rcases L.slot_or_internal e Q h with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
  · rw [glue_slotInsertion]
    rcases hPb : P (L.slotInsertion e Q b) with h' | c
    · obtain ⟨b', rfl, hb'⟩ := L.exists_slot_of_isGraph e hP hPQ hPb
      simp [hb']
    · obtain ⟨c', rfl, hc'⟩ := L.exists_leaf_of_isGraph e hS hP hPb
      simp [hc']
  · rw [glue_internal L e hg]
    exact ((L.innerJoins_eq_some e).1 ((congrFun hPQ g).trans hg)).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The outer joins of a graph are an outer graph. -/
theorem isOuterGraph_outerJoins (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hP : IsGraph V G τ l P) (hPQ : L.innerJoins e P = Q) :
    IsOuterGraph (externalFields Q) (L.outerJoins e Q P) := by
  refine ⟨fun b b' h => ?_, fun b c h => ?_, fun c hc => ?_⟩
  · rcases hPb : P (L.slotInsertion e Q b) with h' | c'
    · obtain ⟨b'', rfl, hb''⟩ := L.exists_slot_of_isGraph e hP hPQ hPb
      obtain rfl := Sum.inl.inj (h.symm.trans hb'')
      obtain ⟨e', hj⟩ := hP.1 _ _ hPb
      obtain ⟨_, h1, h2⟩ := L.exists_slot_of_isGraph e hP hPQ e'
      refine ⟨by rwa [← L.injective_slotInsertion e h1] at h2, ?_, ?_, ?_⟩
      · simpa [field_slotInsertion] using hj.1
      · rintro i i' rfl rfl
        have := (L.innerJoins_eq_some e).2 hPb
        rw [hPQ, (externalEquiv Q i).2] at this
        simp at this
      · rintro g g' rfl rfl he
        exact hj.2 _ _ rfl rfl (congrArg (e ∘ Sum.inr) he)
    · obtain ⟨c'', -, hc''⟩ := L.exists_leaf_of_isGraph e hS hP hPb
      exact absurd (h.symm.trans hc'') (by simp)
  · rcases hPb : P (L.slotInsertion e Q b) with h' | c'
    · obtain ⟨_, -, hb'⟩ := L.exists_slot_of_isGraph e hP hPQ hPb
      exact absurd (h.symm.trans hb') (by simp)
    · obtain ⟨c'', rfl, hc''⟩ := L.exists_leaf_of_isGraph e hS hP hPb
      obtain rfl := Sum.inr.inj (h.symm.trans hc'')
      obtain ⟨i, t, ht⟩ := hP.2.1 _ _ hPb
      exact ⟨i, t, by rwa [← L.outer.get_position, ← field_slotInsertion]⟩
  · have hc' : CompositeIndex.block? (l.get (L.outer.position c)).1 = none := by
      rwa [L.outer.get_position]
    obtain ⟨h, hh, huniq⟩ := hP.2.2 _ hc'
    rcases L.slot_or_internal e Q h with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
    · obtain ⟨c', h1, h2⟩ := L.exists_leaf_of_isGraph e hS hP hh
      obtain rfl := L.outer.strictMono.injective h1
      refine ⟨b, h2, fun b' hb' => L.injective_slotInsertion e (huniq _ ?_)⟩
      rcases hPb : P (L.slotInsertion e Q b') with h' | c''
      · obtain ⟨_, -, h3⟩ := L.exists_slot_of_isGraph e hP hPQ hPb
        exact absurd (hb'.symm.trans h3) (by simp)
      · obtain ⟨c₁, rfl, h3⟩ := L.exists_leaf_of_isGraph e hS hP hPb
        obtain rfl := Sum.inr.inj (hb'.symm.trans h3)
        exact hPb
    · rw [(L.innerJoins_eq_some e).1 ((congrFun hPQ g).trans hg)] at hh
      simp at hh

variable {A : Type*} [AddCommMonoid A]

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A sum over graphs as a sum over their parts.** -/
theorem sum_graphs (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (F : (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → A) :
    ∑ P ∈ Finset.univ.filter (IsGraph V G τ l), F P =
      ∑ Q ∈ Finset.univ.filter (IsJoining V G (fun i => τ ((e ∘ Sum.inl) i)) S),
        ∑ P' ∈ Finset.univ.filter (IsOuterGraph (τ' := fun i => τ ((e ∘ Sum.inr) i)) (l := R)
            (externalFields Q)),
          F (L.glue e Q P') := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := L.innerJoins e) (t := Finset.univ.filter
    (IsJoining V G (fun i => τ ((e ∘ Sum.inl) i)) S))
    (fun P hP => by simpa using L.isJoining_innerJoins e (Finset.mem_filter.1 hP).2)]
  refine Finset.sum_congr rfl fun Q hQ => (Finset.sum_bij' (fun P' _ => L.glue e Q P')
    (fun P _ => L.outerJoins e Q P) (fun P' hP' => ?_) (fun P hP => ?_)
    (fun P' _ => L.outerJoins_glue e) (fun P hP => ?_) fun _ _ => rfl).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP' hQ ⊢
    exact ⟨L.isGraph_glue e hS hQ hP', L.innerJoins_glue e hP'⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact L.isOuterGraph_outerJoins e hS hP.1 hP.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    exact L.glue_outerJoins e hS hP.1 hP.2

end ListSplit

end BVBFV
