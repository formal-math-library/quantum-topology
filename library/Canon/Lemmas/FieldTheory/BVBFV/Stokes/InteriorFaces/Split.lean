/-
Graphs taken apart along a cluster of bulk vertices.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Module.BigOperators

/-!
# Taking a graph apart along a cluster

A graph on vertices split into a cluster and the others is the same as a way of joining the
insertions of the cluster among themselves, a numbering of those left external, and a graph on the
other vertices and one more with these external insertions as its fields.

## Main definitions

* `BVBFV.clusterInsertion`, `BVBFV.outerInsertion`: the insertions of the two groups of vertices.
* `BVBFV.IsOuterGraph`: graphs on the outer vertices and the numbered external insertions.
* `BVBFV.innerJoins`, `BVBFV.outerJoins`: the two parts of a graph.
* `BVBFV.glueGraph`: the graph of two parts.

## Main results

* `BVBFV.sum_graphs_eq_sum_parts`: sums over graphs as sums over the parts.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

/-- The insertions of the vertices of a cluster, among all. -/
def clusterInsertion :
    HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      HalfEdge V G τ l
  | Sum.inl h => Sum.inl ⟨e (Sum.inl h.1), h.2⟩
  | Sum.inr h => h.1.elim0

/-- The insertions of the other vertices, among all. -/
def outerInsertion : HalfEdge V G (fun i => τ (e (Sum.inr i))) l → HalfEdge V G τ l
  | Sum.inl h => Sum.inl ⟨e (Sum.inr h.1), h.2⟩
  | Sum.inr h => Sum.inr h

/-- Every insertion lies on one side of the split, and in one way. -/
theorem bijective_elim_insertion :
    Function.Bijective (Sum.elim (clusterInsertion e (G := G) (l := l) (τ := τ))
      (outerInsertion e (G := G) (l := l) (τ := τ))) := by
  refine ⟨Function.Injective.sumElim ?_ ?_ ?_, fun h => ?_⟩
  · rintro (⟨i, p⟩ | ⟨b, _⟩) (⟨i', p'⟩ | ⟨b', _⟩) he
    · simp only [clusterInsertion, Sum.inl.injEq, Sigma.mk.injEq] at he
      obtain rfl : i = i' := Sum.inl.inj (e.injective he.1)
      simp [eq_of_heq he.2]
    · exact b'.elim0
    · exact b.elim0
    · exact b.elim0
  · rintro (⟨i, p⟩ | h) (⟨i', p'⟩ | h') he
    · simp only [outerInsertion, Sum.inl.injEq, Sigma.mk.injEq] at he
      obtain rfl : i = i' := Sum.inr.inj (e.injective he.1)
      simp [eq_of_heq he.2]
    · simp [outerInsertion] at he
    · simp [outerInsertion] at he
    · simpa [outerInsertion] using he
  · rintro (⟨i, p⟩ | ⟨b, _⟩) (⟨i', p'⟩ | h') he
    · simp only [clusterInsertion, outerInsertion, Sum.inl.injEq, Sigma.mk.injEq] at he
      exact absurd (e.injective he.1) (by simp)
    · simp [clusterInsertion, outerInsertion] at he
    · exact b.elim0
    · exact b.elim0
  · rcases h with ⟨v, p⟩ | h
    · obtain ⟨s, rfl⟩ := e.surjective v
      rcases s with i | i
      · exact ⟨Sum.inl (Sum.inl ⟨i, p⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨i, p⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr h), rfl⟩

/-- The insertions as those of the cluster and the others. -/
def insertionSplit :
    HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) ⊕
      HalfEdge V G (fun i => τ (e (Sum.inr i))) l ≃ HalfEdge V G τ l :=
  Equiv.ofBijective _ (bijective_elim_insertion e)

/-- The field of an insertion of the cluster. -/
@[simp]
theorem field_clusterInsertion
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    (clusterInsertion e (l := l) g).field = g.field := by
  rcases g with g | g
  · rfl
  · exact g.1.elim0

/-- The field of another insertion. -/
@[simp]
theorem field_outerInsertion (g : HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    (outerInsertion e g).field = g.field := by
  rcases g with g | g <;> rfl

/-- Sorting an insertion of the cluster. -/
@[simp]
theorem insertionSplit_symm_cluster
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    (insertionSplit e (l := l)).symm (clusterInsertion e g) = Sum.inl g :=
  (insertionSplit e).symm_apply_apply (Sum.inl g)

/-- Sorting another insertion. -/
@[simp]
theorem insertionSplit_symm_outer (g : HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    (insertionSplit e).symm (outerInsertion e g) = Sum.inr g :=
  (insertionSplit e).symm_apply_apply (Sum.inr g)

variable {τ' : Fin o → V.Monomial}

/-- The field at a numbered external insertion or at one of an outer vertex. -/
def slotField (w : Fin r → ι ⊕ ι) : Fin r ⊕ HalfEdge V G τ' l → ι ⊕ ι :=
  Sum.elim w HalfEdge.field

/-- A graph on the outer vertices and `r` external insertions of a cluster with fields `w`: these
are not joined to each other. -/
def IsOuterGraph (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) : Prop :=
  (∀ a a', P a = Sum.inl a' → P a' = Sum.inl a ∧
      ((∃ i, slotField w a = Sum.inl i ∧ slotField w a' = Sum.inr i) ∨
        ∃ i, slotField w a = Sum.inr i ∧ slotField w a' = Sum.inl i) ∧
      (∀ s s', a = Sum.inl s → a' = Sum.inl s' → False) ∧
      ∀ g g', a = Sum.inr (Sum.inl g) → a' = Sum.inr (Sum.inl g') → g.1 ≠ g'.1) ∧
    (∀ a c, P a = Sum.inr c → ∃ (i : ι) (t : G.Res),
      (slotField w a = Sum.inl i ∧ (l.get c).1 = Sum.inl (true, i, t)) ∨
      (slotField w a = Sum.inr i ∧ (l.get c).1 = Sum.inl (false, i, t))) ∧
    ∀ c : Fin l.length, CompositeIndex.block? (l.get c).1 = none → ∃! a, P a = Sum.inr c

/-- The joins inside the cluster of a graph. -/
def innerJoins (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :=
  fun g => (P (clusterInsertion e g)).getLeft?.bind fun h => ((insertionSplit e).symm h).getLeft?

variable {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r)

/-- A numbered external insertion or an outer one, among all. -/
def slotInsertion : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l → HalfEdge V G τ l :=
  Sum.elim (fun i => clusterInsertion e (s.symm i).1) (outerInsertion e)

/-- The field at a slot is that of its insertion. -/
theorem field_slotInsertion {w : Fin r → ι ⊕ ι} (hw : ∀ g, w (s g) = g.1.field)
    (a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    (slotInsertion e s a).field = slotField w a := by
  rcases a with i | g
  · have := hw (s.symm i)
    simp only [Equiv.apply_symm_apply] at this
    simp [slotInsertion, slotField, this]
  · simp [slotInsertion, slotField]

/-- Different slots are different insertions. -/
theorem injective_slotInsertion : Function.Injective (slotInsertion e s (l := l)) := by
  have h : slotInsertion e s (l := l) =
      insertionSplit e ∘ Sum.map (fun i => (s.symm i).1) id := by
    funext a; rcases a with i | g <;> rfl
  rw [h]
  exact (insertionSplit e).injective.comp
    ((Subtype.val_injective.comp s.symm.injective).sumMap Function.injective_id)

open Classical in
/-- The graph of joins inside the cluster and a graph outside. -/
def glueGraph (P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length) :
    HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length :=
  fun h => match (insertionSplit e).symm h with
    | Sum.inl g =>
        if hg : Q g = none then (P' (Sum.inl (s ⟨g, hg⟩))).map (slotInsertion e s) id
        else Sum.inl (clusterInsertion e ((Q g).getD g))
    | Sum.inr g => (P' (Sum.inr g)).map (slotInsertion e s) id

open Classical in
/-- The slot of an insertion that is external to the cluster. -/
def toSlot (h : HalfEdge V G τ l) (a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l :=
  match (insertionSplit e).symm h with
    | Sum.inl g => if hg : Q g = none then Sum.inl (s ⟨g, hg⟩) else a
    | Sum.inr g => Sum.inr g

/-- The graph outside the cluster. -/
def outerJoins (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length :=
  fun a => (P (slotInsertion e s a)).map (fun h => toSlot e s h a) id

variable {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

/-- The glued graph at a slot. -/
@[simp]
theorem glueGraph_slotInsertion (a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    glueGraph e s P' (slotInsertion e s a) = (P' a).map (slotInsertion e s) id := by
  rcases a with i | g
  · simp [glueGraph, slotInsertion, (s.symm i).2]
  · simp [glueGraph, slotInsertion]

/-- The glued graph at an internal insertion. -/
theorem glueGraph_internal
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') :
    glueGraph e s P' (clusterInsertion e g) = Sum.inl (clusterInsertion e g') := by
  simp [glueGraph, hg]

/-- An insertion is at a slot or internal to the cluster. -/
theorem slot_or_internal (h : HalfEdge V G τ l) :
    (∃ a, h = slotInsertion e s a) ∨ ∃ g g', h = clusterInsertion e g ∧ Q g = some g' := by
  obtain ⟨g | g, rfl⟩ := (insertionSplit e).surjective h
  · cases hg : Q g with
    | none => exact Or.inl ⟨Sum.inl (s ⟨g, hg⟩), by simp [slotInsertion, insertionSplit]⟩
    | some g' => exact Or.inr ⟨g, g', rfl, hg⟩
  · exact Or.inl ⟨Sum.inr g, rfl⟩

/-- The slot of an insertion at a slot. -/
@[simp]
theorem toSlot_slotInsertion (a b : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    toSlot e s (slotInsertion e s a) b = a := by
  rcases a with i | g
  · simp [toSlot, slotInsertion, (s.symm i).2]
  · simp [toSlot, slotInsertion]

/-- An insertion at a slot is not internal. -/
theorem slotInsertion_ne_internal {a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l}
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') : slotInsertion e s a ≠ clusterInsertion e g := by
  intro h
  have := congrArg (insertionSplit e).symm h
  rcases a with i | g'' <;> simp [slotInsertion] at this
  rw [← this, (s.symm i).2] at hg
  simp at hg

/-- **The glued graph is a graph.** -/
theorem isGraph_glueGraph (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    {w : Fin r → ι ⊕ ι} (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P') :
    IsGraph V G τ l (glueGraph e s P') := by
  refine ⟨fun h h' hh => ?_, fun h c hh => ?_, fun c hc => ?_⟩
  · rcases slot_or_internal e s h with ⟨a, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [glueGraph_slotInsertion] at hh
      rcases hPa : P' a with a' | c <;> rw [hPa] at hh <;> simp only [Sum.map_inl, Sum.map_inr,
        Sum.inl.injEq, reduceCtorEq] at hh
      obtain rfl := hh
      obtain ⟨e', hf, hne, hv⟩ := hP'.1 a a' hPa
      refine ⟨by simp [e'], ⟨by simpa [field_slotInsertion e s hw] using hf, fun u u' hu hu' hv' => ?_⟩⟩
      rcases a with i | (g | g) <;> rcases a' with i' | (g' | g') <;>
        try (first | exact hne _ _ rfl rfl | simp [slotInsertion, outerInsertion] at hu hu')
      · rcases hsi : (s.symm i).1 with g₁ | g₁
        · rw [hsi] at hu
          simp only [clusterInsertion, Sum.inl.injEq] at hu
          subst hu hu'
          simp at hv'
        · exact g₁.1.elim0
      · rcases hsi : (s.symm i').1 with g₁ | g₁
        · rw [hsi] at hu'
          simp only [clusterInsertion, Sum.inl.injEq] at hu'
          subst hu hu'
          simp at hv'
        · exact g₁.1.elim0
      · subst hu hu'
        exact hv g g' rfl rfl (Sum.inr.inj (e.injective hv'))
    · rw [glueGraph_internal e s hg] at hh
      obtain rfl := Sum.inl.inj hh
      obtain ⟨e', hf, hv⟩ := hQ g g' hg
      refine ⟨glueGraph_internal e s e', by simpa using hf, fun u u' hu hu' hv' => ?_⟩
      rcases g with g | g
      · rcases g' with g' | g'
        · simp only [clusterInsertion, Sum.inl.injEq] at hu hu'
          subst hu hu'
          exact hv g g' rfl rfl (Sum.inl.inj (e.injective hv'))
        · exact g'.1.elim0
      · exact g.1.elim0
  · rcases slot_or_internal e s h with ⟨a, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [glueGraph_slotInsertion] at hh
      rcases hPa : P' a with a' | c' <;> rw [hPa] at hh <;> simp only [Sum.map_inl, Sum.map_inr,
        Sum.inr.injEq, reduceCtorEq, id_eq] at hh
      subst hh
      simpa [HalfEdge.CanBeLeaf, field_slotInsertion e s hw] using hP'.2.1 a c' hPa
    · rw [glueGraph_internal e s hg] at hh
      simp at hh
  · obtain ⟨a, ha, huniq⟩ := hP'.2.2 c hc
    refine ⟨slotInsertion e s a, by simp [ha], fun h hh => ?_⟩
    rcases slot_or_internal e s h with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
    · simp only [glueGraph_slotInsertion] at hh
      rcases hPb : P' b with a' | c' <;> rw [hPb] at hh <;> simp at hh
      rw [huniq b (hh ▸ hPb)]
    · simp [glueGraph_internal e s hg] at hh

/-- The inner joins of the glued graph. -/
theorem innerJoins_glueGraph {w : Fin r → ι ⊕ ι} (hP' : IsOuterGraph w P') :
    innerJoins e (glueGraph e s P') = Q := by
  funext g
  cases hg : Q g with
  | some g' => simp [innerJoins, glueGraph_internal e s hg]
  | none =>
    rw [innerJoins, show clusterInsertion e g = slotInsertion e s (Sum.inl (s ⟨g, hg⟩)) by
      simp [slotInsertion], glueGraph_slotInsertion]
    rcases hP : P' (Sum.inl (s ⟨g, hg⟩)) with (i | g') | c
    · exact ((hP'.1 _ _ hP).2.2.1 _ _ rfl rfl).elim
    · simp [slotInsertion]
    · simp

/-- The outer joins of the glued graph. -/
theorem outerJoins_glueGraph : outerJoins e s (glueGraph e s P') = P' := by
  funext a
  rw [outerJoins, glueGraph_slotInsertion]
  rcases P' a with a' | c <;> simp

variable {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- The inner joins of a graph. -/
theorem innerJoins_eq_some
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)} :
    innerJoins e P g = some g' ↔ P (clusterInsertion e g) = Sum.inl (clusterInsertion e g') := by
  constructor
  · intro h
    rcases hP : P (clusterInsertion e g) with h' | c
    · simp only [innerJoins, hP, Sum.getLeft?_inl, Option.bind_some, Sum.getLeft?_eq_some_iff] at h
      rw [(insertionSplit e).symm_apply_eq.1 h]
      rfl
    · simp [innerJoins, hP] at h
  · intro h
    simp [innerJoins, h]

/-- The inner joins of a graph join. -/
theorem isJoining_innerJoins (hP : IsGraph V G τ l P) :
    IsJoining V G _ ([] : List (G.variables ι).Point) (innerJoins e P) := by
  intro g g' h
  obtain ⟨e', hf, hv⟩ := hP.1 _ _ ((innerJoins_eq_some e).1 h)
  refine ⟨(innerJoins_eq_some e).2 e', by simpa using hf, fun u u' hu hu' huv => ?_⟩
  subst hu hu'
  exact hv _ _ rfl rfl (congrArg (fun i => e (Sum.inl i)) huv)

/-- An external insertion of the cluster is joined to none of it. -/
theorem ne_internal_of_slot (hP : IsGraph V G τ l P) (hPQ : innerJoins e P = Q)
    {a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l}
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') : P (slotInsertion e s a) ≠ Sum.inl (clusterInsertion e g) := by
  intro hP1
  subst hPQ
  have h2 := (innerJoins_eq_some e).1 hg
  rw [(hP.1 _ _ hP1).1, Sum.inl.injEq] at h2
  rcases a with i | a
  · have h3 := (innerJoins_eq_some e).2 (show P (clusterInsertion e (s.symm i).1) =
      Sum.inl (clusterInsertion e g) from hP1)
    rw [(s.symm i).2] at h3
    simp at h3
  · have := congrArg (insertionSplit e).symm h2
    simp [slotInsertion] at this

/-- Gluing the parts of a graph gives it back. -/
theorem glueGraph_outerJoins (hP : IsGraph V G τ l P) (hPQ : innerJoins e P = Q) :
    glueGraph e s (outerJoins e s P) = P := by
  funext h
  rcases slot_or_internal e s h with ⟨a, rfl⟩ | ⟨g, g', rfl, hg⟩
  · rw [glueGraph_slotInsertion, outerJoins]
    rcases hPa : P (slotInsertion e s a) with h' | c
    · rcases slot_or_internal e s h' with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
      · simp
      · exact absurd hPa (ne_internal_of_slot e s hP hPQ hg)
    · simp
  · rw [glueGraph_internal e s hg]
    subst hPQ
    exact ((innerJoins_eq_some e).1 hg).symm

/-- The outer joins of a graph are an outer graph. -/
theorem isOuterGraph_outerJoins (hP : IsGraph V G τ l P) (hPQ : innerJoins e P = Q) :
    IsOuterGraph (fun i => (s.symm i).1.field) (outerJoins e s P) := by
  have hw : ∀ g, (fun i => (s.symm i).1.field) (s g) = g.1.field := fun g => by simp
  refine ⟨fun a a' h => ?_, fun a c h => ?_, fun c hc => ?_⟩
  · have hb : P (slotInsertion e s a) = Sum.inl (slotInsertion e s a') := by
      rcases hPa : P (slotInsertion e s a) with h' | c
      · rcases slot_or_internal e s h' with ⟨b, rfl⟩ | ⟨g, g', rfl, hg⟩
        · simp only [outerJoins, hPa, Sum.map_inl, toSlot_slotInsertion, Sum.inl.injEq] at h
          rw [h]
        · exact absurd hPa (ne_internal_of_slot e s hP hPQ hg)
      · simp [outerJoins, hPa] at h
    obtain ⟨e', hf, hv⟩ := hP.1 _ _ hb
    refine ⟨by simp [outerJoins, e'], by simpa [field_slotInsertion e s (w := fun i => (s.symm i).1.field) hw] using hf, ?_, ?_⟩
    · rintro i i' rfl rfl
      have := (innerJoins_eq_some e).2 hb
      rw [hPQ, (s.symm i).2] at this
      simp at this
    · rintro g g' rfl rfl hgg
      exact hv _ _ rfl rfl (congrArg (fun i => e (Sum.inr i)) hgg)
  · rcases hPa : P (slotInsertion e s a) with h' | c'
    · simp [outerJoins, hPa] at h
    · simp only [outerJoins, hPa, Sum.map_inr, id_eq, Sum.inr.injEq] at h
      subst h
      simpa [HalfEdge.CanBeLeaf, field_slotInsertion e s (w := fun i => (s.symm i).1.field) hw] using
        hP.2.1 _ _ hPa
  · obtain ⟨h, hh, huniq⟩ := hP.2.2 c hc
    rcases slot_or_internal e s h with ⟨a, rfl⟩ | ⟨g, g', rfl, hg⟩
    · refine ⟨a, by simp [outerJoins, hh], fun b hb => injective_slotInsertion e s (huniq _ ?_)⟩
      rcases hPb : P (slotInsertion e s b) with h' | c'
      · simp [outerJoins, hPb] at hb
      · simp only [outerJoins, hPb, Sum.map_inr, id_eq, Sum.inr.injEq] at hb
        show P (slotInsertion e s b) = _
        rw [hPb, hb]
    · subst hPQ
      rw [(innerJoins_eq_some e).1 hg] at hh
      simp at hh

variable [Fintype ι] [DecidableEq ι] {R : Type*} [AddCommMonoid R] [Module ℂ R]

open Classical in
/-- **Sums over graphs as sums over their parts**, each external numbering with the same weight. -/
theorem sum_graphs_eq_sum_parts
    (F : (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → R) :
    ∑ P ∈ Finset.univ.filter (IsGraph V G τ l), F P =
      ∑ r ∈ Finset.range (Fintype.card
          (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) + 1),
        (r.factorial : ℂ)⁻¹ • ∑ w : Fin r → ι ⊕ ι,
          ∑ P' ∈ Finset.univ.filter (IsOuterGraph (τ' := fun i => τ (e (Sum.inr i))) (l := l) w),
            ∑ Q ∈ Finset.univ.filter
                (IsJoining V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)),
              ∑ s : {g // Q g = none} ≃ Fin r,
                if ∀ g, w (s g) = g.1.field then F (glueGraph e s P') else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := innerJoins e) (t := Finset.univ.filter
    (IsJoining V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)))
    (fun P hP => by simpa using isJoining_innerJoins e (Finset.mem_filter.1 hP).2)]
  set X := fun Q => ∑ P ∈ (Finset.univ.filter (IsGraph V G τ l)).filter
    (fun P => innerJoins e P = Q), F P with hX
  have hfib : ∀ (r : ℕ), ∀ Q ∈ Finset.univ.filter
      (IsJoining V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)),
      ∀ s : {g // Q g = none} ≃ Fin r,
      (∑ w : Fin r → ι ⊕ ι, ∑ P' ∈ Finset.univ.filter
          (IsOuterGraph (τ' := fun i => τ (e (Sum.inr i))) (l := l) w),
        if ∀ g, w (s g) = g.1.field then F (glueGraph e s P') else 0) = X Q := by
    intro r Q hQ s
    rw [Fintype.sum_eq_single (fun i => (s.symm i).1.field) fun w hw =>
      Finset.sum_eq_zero fun P' _ => if_neg fun h => hw (funext fun i => by simpa using h (s.symm i))]
    rw [Finset.sum_congr rfl fun P' _ => if_pos fun g => by simp]
    refine Finset.sum_bij' (fun P' _ => glueGraph e s P') (fun P _ => outerJoins e s P)
      (fun P' hP' => ?_) (fun P hP => ?_) (fun P' _ => outerJoins_glueGraph e s) (fun P hP => ?_)
      fun _ _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP' hQ ⊢
      exact ⟨isGraph_glueGraph e s hQ (fun g => by simp) hP', innerJoins_glueGraph e s hP'⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact isOuterGraph_outerJoins e s hP.1 hP.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact glueGraph_outerJoins e s hP.1 hP.2
  symm
  calc _ = ∑ r ∈ Finset.range _, (r.factorial : ℂ)⁻¹ • ∑ Q ∈ _, ∑ s : {g // Q g = none} ≃ Fin r,
        X Q := Finset.sum_congr rfl fun r _ => by
          congr 1
          rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun Q hQ => ?_
          rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => hfib r Q hQ s
    _ = ∑ Q ∈ _, ∑ r ∈ Finset.range _, (r.factorial : ℂ)⁻¹ •
        ∑ _s : {g // Q g = none} ≃ Fin r, X Q := by
          simp_rw [Finset.smul_sum]
          exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun Q _ => by
          rw [Finset.sum_eq_single (Fintype.card {g // Q g = none})]
          · rw [Finset.sum_const, Finset.card_univ,
              Fintype.card_equiv (Fintype.equivFin {g // Q g = none}), ← Nat.cast_smul_eq_nsmul ℂ,
              smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
          · intro r _ hr
            have : IsEmpty ({g // Q g = none} ≃ Fin r) :=
              ⟨fun s => hr (by simpa using (Fintype.card_congr s).symm)⟩
            simp
          · intro h
            exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Fintype.card_subtype_le _))) h

end BVBFV
