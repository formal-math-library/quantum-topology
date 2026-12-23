/-
The sign of a graph split along a cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitOrder

/-!
# The sign of a split graph

With the factors of the outer graph first, the sign of the integrand of a glued graph is a sign
of the outer graph times the sign of sorting the action of the cluster into internal factors and
external insertions in the numbered order.

## Main definitions

* `BVBFV.clusterSign s`: the sign of the cluster, as in `BVBFV.hiddenFaceTotal`.
* `BVBFV.outerSign`: the sign that depends on the outer graph alone.

## Main results

* `BVBFV.sortingSign_flatMap_perm`: rearranging blocks.
* `BVBFV.signedProduct_glueGraph`: the integrand of a glued graph.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

section Generic

variable {α : Type*} [LinearOrder α] {U J : Type*}

omit [LinearOrder α] in
/-- The places in a list without repetition increase along it. -/
theorem pairwise_idxOf [DecidableEq U] {R : List U} (hR : R.Nodup) :
    R.Pairwise fun a b => R.idxOf a < R.idxOf b :=
  List.pairwise_iff_getElem.2 fun i k hi hk hik => by rwa [hR.idxOf_getElem, hR.idxOf_getElem]

/-- **Rearranging blocks**: the sign of sorting items listed by blocks changes by that of
rearranging the blocks as factors of their total degree. -/
theorem sortingSign_flatMap_perm [DecidableEq J] {β : Type*} [LinearOrder β] (deg : J → ℤ)
    (f : J → α) (g : U → β) (B : U → List J) {L L' : List U} (h : L.Perm L')
    (hU : L'.Pairwise fun a b => g a < g b)
    (hB : (L'.flatMap B).Nodup) (hf : ((L'.flatMap B).map f).Nodup) :
    sortingSign (keyed deg f (L.flatMap B)) =
      sortingSign (keyed (fun u => ((B u).map deg).sum) g L) *
        sortingSign (keyed deg f (L'.flatMap B)) := by
  set A := L'.flatMap B
  have hs := pairwise_idxOf hB
  have hperm := h.flatMap_right B
  rw [sortingSign_perm deg (g := fun a => A.idxOf a) hperm ((hperm.map f).nodup_iff.2 hf)
    ((hperm.map _).nodup_iff.2 (List.pairwise_map.2 (hs.imp ne_of_lt)))
    (hs.imp fun h => h.le)]
  congr 1
  obtain ⟨hin, hout⟩ := List.pairwise_flatMap.1 hs
  rw [keyed, List.map_flatMap, sortingSign_flatMap (fun u => (B u).map fun a => (deg a, A.idxOf a))
    g L ((h.map _).nodup_iff.2 (List.pairwise_map.2 (hU.imp ne_of_lt)))
    (fun a ha b hb hlt x hx y hy => ?_), List.prod_eq_one fun z hz => ?_, mul_one]
  · simp [keyed, degreeTotal, Function.comp_def]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    exact sortingSign_eq_one (List.pairwise_map.2 ((hin u (h.mem_iff.1 hu)).imp fun h => h.le))
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    let S : U → U → Prop := fun p q =>
      g p < g q → ∀ x ∈ B p, ∀ y ∈ B q, A.idxOf x < A.idxOf y
    have hpw : L'.Pairwise fun p q => S p q ∧ S q p :=
      (hU.and hout).imp fun {p q} hpq => ⟨fun _ => hpq.2, fun hh => absurd hh hpq.1.not_gt⟩
    have : Std.Symm fun p q => S p q ∧ S q p := ⟨fun _ _ h => h.symm⟩
    exact (hpw.forall (h.mem_iff.1 ha) (h.mem_iff.1 hb) fun he => hlt.ne (by rw [he])).1 hlt
      x' hx' y' hy'

/-- A sorted middle block with keys above those of the outer ones, moved behind them. -/
theorem sortingSign_middle {a b c : List (ℤ × α)} (hb : b.Pairwise fun x y => x.2 ≤ y.2)
    (hab : ∀ x ∈ a, ∀ y ∈ b, x.2 ≤ y.2) (hcb : ∀ x ∈ b, ∀ y ∈ c, y.2 < x.2) :
    sortingSign (a ++ (b ++ c)) =
      sortingSign (a ++ c) * (degreeTotal b * degreeTotal c).negOnePow := by
  rw [sortingSign_append, sortingSign_append a c, sortingSign_append b c, sortingSign_eq_one hb,
    crossParity_append_right, crossParity_eq_zero hab, crossParity_eq_mul hcb, one_mul, zero_add]
  ac_rfl

end Generic

/-- The sign of the parameters depends on the degrees and variables alone. -/
theorem parameterSign_congr {n k k' m : ℕ} {W : GradedSpace} {l : List W.Point}
    {fs : List (Factor n k m l.length)} {gs : List (Factor n k' m l.length)}
    (h : fs.map (fun f => (f.1.1, f.2)) = gs.map fun f => (f.1.1, f.2)) (dim : ℕ) :
    parameterSign fs dim = parameterSign gs dim := by
  induction fs generalizing gs with
  | nil =>
    obtain rfl : gs = [] := by simpa using h.symm
    rfl
  | cons f fs ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hi : parameterItems fs = parameterItems gs := by
        have e := congrArg (List.filterMap fun p : ℕ × Option (Fin l.length) =>
          p.2.map fun a => (parameterDegree l (some a), a.1)) h3
        simpa [parameterItems, List.filterMap_map, Function.comp_def] using e
      rw [parameterSign_cons, parameterSign_cons, ih h3, hi, h1, h2,
        show parameterItem f = parameterItem g by simp [parameterItem, h2]]

/-- Factors without parameters behind cost nothing. -/
theorem parameterSign_append_right {n k m : ℕ} {W : GradedSpace} {l : List W.Point}
    (fs as : List (Factor n k m l.length)) (ha : ∀ f ∈ as, f.2 = none) (dim : ℕ) :
    parameterSign (fs ++ as) dim = parameterSign fs dim := by
  have hn : parameterItems as = [] := List.filterMap_eq_nil_iff.2 fun g hg => by simp [ha g hg]
  induction fs with
  | nil =>
    have h1 := parameterSign_append_left as [] dim ha
    simpa using h1
  | cons f fs ih =>
    have e : parameterItems (fs ++ as) = parameterItems fs := by
      simp [parameterItems] at hn ⊢
      simpa [List.filterMap_append] using hn
    rw [List.cons_append, parameterSign_cons, parameterSign_cons, ih, e]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point}

section Units

variable {τ : Fin K → V.Monomial}

/-- The items of a vertex: the vertex and its insertions. -/
def unitBlock (u : Fin K ⊕ Fin (boundaryCount G l)) : List (GraphSlot V G τ l) :=
  match u with
  | Sum.inl v => Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr
  | Sum.inr b => Sum.inl (Sum.inr b) :: (boundaryInsertions V G τ l b).map Sum.inr

/-- The total degree of a vertex with its fields. -/
def unitDegree (u : Fin K ⊕ Fin (boundaryCount G l)) : ℤ :=
  match u with
  | Sum.inl _ => (n : ℤ) + 1
  | Sum.inr b => compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length +
      (blockAt G l b).2.length * if (blockAt G l b).1 then (n : ℤ) - 1 else 1

/-- The degrees of the items of a vertex add up to its total degree. -/
theorem sum_unitBlock (u : Fin K ⊕ Fin (boundaryCount G l)) :
    ((unitBlock (τ := τ) u).map slotItemDegree).sum = unitDegree u := by
  rcases u with v | b
  · simp only [unitBlock, unitDegree, bulkInsertions, List.map_cons, List.map_map,
      Function.comp_def, List.sum_cons, slotItemDegree, HalfEdge.field]
    rw [← V.degree_eq (τ v)]
    congr 1
  · simp only [unitBlock, unitDegree, boundaryInsertions, List.map_cons, List.map_map,
      Function.comp_def, List.sum_cons, slotItemDegree, HalfEdge.field]
    congr 1
    cases (blockAt G l b).1 <;> simp [fieldDegree, List.map_const']

variable (K G l) in
/-- The vertices in the order of the action. -/
def actionUnits : List (Fin K ⊕ Fin (boundaryCount G l)) :=
  (List.finRange K).map Sum.inl ++ (List.finRange (boundaryCount G l)).map Sum.inr

/-- The action by vertices. -/
theorem actionSlots_eq_flatMap :
    actionSlots V G τ l = (actionUnits G K l).flatMap unitBlock := by
  simp [actionSlots, actionUnits, List.flatMap_append, List.flatMap_map, unitBlock]

/-- The action lists no item twice. -/
theorem nodup_actionSlots : (actionSlots V G τ l).Nodup := by
  refine actionSlots_perm.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
  · refine (List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective, fun a ha b hb => ?_⟩).map Sum.inl_injective
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    simp
  · exact nodup_insertionList.map Sum.inr_injective
  · intro a ha b hb
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    simp

/-- The action lists every item. -/
theorem mem_actionSlots (z : GraphSlot V G τ l) : z ∈ actionSlots V G τ l :=
  actionSlots_perm.mem_iff.2 (by rcases z with (v | b) | h <;> simp [mem_insertionList])

end Units

variable {τ' : Fin o → V.Monomial}

/-- The degree of an item of an outer graph. -/
def outerItemDegree (w : Fin r → ι ⊕ ι) : OuterSlot V G r τ' l → ℤ
  | Sum.inl (Sum.inl i) => (V.coeffDegree (τ' i) : ℤ)
  | Sum.inl (Sum.inr b) => compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length
  | Sum.inr a => fieldDegree n (slotField w a)

/-- The items of an outer graph: its action, then the numbered insertions. -/
def outerActionSlots : List (OuterSlot V G r τ' l) :=
  (actionSlots V G τ' l).map (Sum.map id Sum.inr) ++
    (List.finRange r).map fun i => Sum.inr (Sum.inl i)

/-- The form degree of a factor of an outer graph. -/
def outerDegree (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) :
    OuterSlot V G r τ' l → ℕ
  | Sum.inl (Sum.inl i) => V.coeffDegree (τ' i)
  | Sum.inl (Sum.inr b) => variableFormDegree G (l.get ((boundaryPositions G l).get b)).1
  | Sum.inr a => (P a).elim (fun _ => n) fun c => variableFormDegree G (l.get c).1

/-- The variable of a factor of an outer graph. -/
def outerVariable (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) :
    OuterSlot V G r τ' l → Option (Fin l.length)
  | Sum.inl (Sum.inl _) => none
  | Sum.inl (Sum.inr b) => some ((boundaryPositions G l).get b)
  | Sum.inr a => (P a).getRight?

variable (e : Fin (j + 2) ⊕ Fin o ≃ Fin K)

variable (G l) in
/-- The vertices with those outside the cluster first. -/
def splitUnits : List (Fin K ⊕ Fin (boundaryCount G l)) :=
  ((List.finRange o).map fun i => Sum.inl (e (Sum.inr i))) ++
    (List.finRange (boundaryCount G l)).map Sum.inr ++
      (List.finRange (j + 2)).map fun i => Sum.inl (e (Sum.inl i))

variable (G l) in
/-- The place of a vertex with those outside the cluster first. -/
def unitPlace : Fin K ⊕ Fin (boundaryCount G l) → ℕ
  | Sum.inl v => (e.symm v).elim (fun i => o + boundaryCount G l + i.1) Fin.val
  | Sum.inr b => o + b.1

/-- The places increase along the vertices with those outside the cluster first. -/
theorem pairwise_unitPlace :
    (splitUnits G l e).Pairwise fun u u' => unitPlace G l e u < unitPlace G l e u' := by
  simp only [splitUnits, List.pairwise_append, List.pairwise_map, List.mem_append]
  refine ⟨⟨(List.pairwise_lt_finRange o).imp fun {a b} h => by simpa [unitPlace] using h,
    (List.pairwise_lt_finRange _).imp fun {a b} h => by simpa [unitPlace] using h,
    fun a ha b hb => ?_⟩,
    (List.pairwise_lt_finRange _).imp fun {a b} h => by simpa [unitPlace] using h,
    fun a ha b hb => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    simp only [unitPlace, Equiv.symm_apply_apply, Sum.elim_inr]
    omega
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    rcases ha with ha | ha <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha <;>
      · simp only [unitPlace, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        omega

/-- The sign of a glued graph that depends on the outer graph alone. -/
def outerSign (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) (dim : ℕ) : ℤˣ :=
  sortingSign (keyed unitDegree (unitPlace G l e) (actionUnits G K l)) *
    sortingSign (keyed (outerItemDegree w) (outerItemKey w P) outerActionSlots) *
    ((((j : ℤ) + 2) * ((n : ℤ) + 1) - ((List.finRange r).map fun i => fieldDegree n (w i)).sum) *
      ((List.finRange r).map fun i => fieldDegree n (w i)).sum).negOnePow *
    parameterSign ((outerFactorSlots w P).map fun a =>
      ((⟨outerDegree P a, 0⟩, outerVariable P a) :
        Factor n (o + 1) (boundaryCount G l) l.length)) dim

variable {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r)

open Classical in
/-- The sign of sorting the action of a cluster into its internal factors and its external
insertions in the numbered order. -/
def clusterSign : ℤˣ :=
  sortingSign (actionOrder V G _ ([] : List (G.variables ι).Point)
    (collapsedRank V G _ [] Q fun h => if hh : Q h = none then (s ⟨h, hh⟩).1 else 0))

variable {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

/-- The vertices in the two orders are the same. -/
theorem actionUnits_perm_splitUnits : (actionUnits G K l).Perm (splitUnits G l e) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun u => iff_of_true ?_ ?_
  · refine List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective, fun a ha b hb => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    simp
  · simp only [splitUnits, List.nodup_append, List.mem_append]
    refine ⟨⟨(List.nodup_finRange _).map (Sum.inl_injective.comp (e.injective.comp Sum.inr_injective)),
      (List.nodup_finRange _).map Sum.inr_injective, fun a ha b hb => ?_⟩,
      (List.nodup_finRange _).map (Sum.inl_injective.comp (e.injective.comp Sum.inl_injective)),
      fun a ha b hb => ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      simp
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      rcases ha with ha | ha <;> obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha <;> simp
  · rcases u with v | b <;> simp [actionUnits]
  · rcases u with v | b
    · obtain ⟨z, rfl⟩ := e.surjective v
      rcases z with i | i <;> simp [splitUnits]
    · simp [splitUnits]

/-- The action of the outer vertices, in the whole graph. -/
def outsideAction : List (GraphSlot V G τ l) :=
  (actionSlots V G (fun i => τ (e (Sum.inr i))) l).map fun z => outerSlot e s (Sum.map id Sum.inr z)

/-- The action of the cluster, in the whole graph. -/
def clusterAction : List (GraphSlot V G τ l) :=
  (actionSlots V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)).map (innerSlot e)

variable (P') in
/-- The items of the internal factors of the cluster. -/
def internalItems : List (GraphSlot V G τ l) :=
  ((innerFactorSlots e Q).map (innerSlot e)).flatMap (slotBlock (glueGraph e s P'))

/-- The external insertions of the cluster in their numbering. -/
def numberedItems : List (GraphSlot V G τ l) :=
  (List.finRange r).map fun i => outerSlot e s (Sum.inr (Sum.inl i))

/-- The action by vertices with the outer ones first. -/
theorem flatMap_splitUnits :
    (splitUnits G l e).flatMap (unitBlock (τ := τ)) = outsideAction e s ++ clusterAction e := by
  simp only [splitUnits, outsideAction, clusterAction, actionSlots, List.flatMap_append,
    List.map_append, List.flatMap_map, List.map_flatMap, List.map_cons, List.map_map]
  rw [show (List.finRange (boundaryCount G ([] : List (G.variables ι).Point))) = [] from rfl,
    List.flatMap_nil, List.append_nil]
  congr 1
  congr 1
  · refine List.flatMap_congr fun b _ => ?_
    simp only [unitBlock, bulkInsertions, List.map_map]
    rfl
  · refine List.flatMap_congr fun b _ => ?_
    simp only [unitBlock, boundaryInsertions, List.map_map]
    rfl
  refine List.flatMap_congr fun b _ => ?_
  simp only [unitBlock, bulkInsertions, List.map_map]
  rfl

open Classical in
/-- The action with the outer vertices first, the keys of the second step. -/
def clusterKey : GraphSlot V G τ l → ℕ ⊕ₗ ℕ := fun z =>
  if z ∈ outsideAction e s then
    toLex (Sum.inl (@List.idxOf _ instBEqOfDecidableEq z (outsideAction e s)))
  else match z with
    | Sum.inl (Sum.inl v) => (e.symm v).elim (fun i => toLex (Sum.inr i.1)) fun i =>
        toLex (Sum.inl i.1)
    | Sum.inl (Sum.inr b) => toLex (Sum.inl b.1)
    | Sum.inr h => ((insertionSplit e).symm h).elim (fun g => toLex (Sum.inr
        (collapsedRank V G _ [] Q (fun g' => if hh : Q g' = none then (s ⟨g', hh⟩).1 else 0) g)))
        fun g => toLex (Sum.inl g.position)

open Classical in
/-- The second key in the action of the outer vertices. -/
theorem clusterKey_of_mem {z : GraphSlot V G τ l} (hz : z ∈ outsideAction e s) :
    clusterKey e s z =
      toLex (Sum.inl (@List.idxOf _ instBEqOfDecidableEq z (outsideAction e s))) := by
  unfold clusterKey
  exact if_pos hz

/-- A place in the cluster is not in the action of the outer vertices. -/
theorem innerSlot_notMem_outsideAction
    (a : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    innerSlot e a ∉ outsideAction e s (l := l) := by
  intro h
  obtain ⟨z, -, hz⟩ := List.mem_map.1 h
  rcases a with (i | b) | g
  · rcases z with (i' | b') | g' <;> simp [outerSlot, innerSlot] at hz
  · exact b.elim0
  · rcases z with (i' | b') | g' <;> simp [outerSlot, innerSlot] at hz
    have := congrArg (insertionSplit e).symm hz
    simp [slotInsertion] at this

/-- The second key inside the cluster. -/
theorem clusterKey_innerSlot
    (a : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    clusterKey e s (innerSlot e (l := l) a) = toLex (Sum.inr (slotKey
      (collapsedRank V G _ [] Q fun g' => if hh : Q g' = none then (s ⟨g', hh⟩).1 else 0) a)) := by
  rw [clusterKey.eq_def, if_neg (innerSlot_notMem_outsideAction e s a)]
  rcases a with (i | b) | h
  · simp [innerSlot, slotKey]
  · exact b.elim0
  · simp [innerSlot, slotKey]

/-- The second key at an internal item is that of the split. -/
theorem clusterKey_of_mem_internalItems (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    {z : GraphSlot V G τ l} (hz : z ∈ internalItems e s P') :
    clusterKey e s z = splitKey e s w P' z ∧ ∃ c, clusterKey e s z = toLex (Sum.inr c) ∧
      c < j + 2 + boundaryCount G ([] : List (G.variables ι).Point) +
        2 * (∑ v, V.arity (τ (e (Sum.inl v)))) := by
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
  rcases a with (i | b) | h
  · simp only [innerSlot, slotBlock, List.mem_singleton] at hz
    subst hz
    have h1 := clusterKey_innerSlot e s (l := l)
      (Sum.inl (Sum.inl i) : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))
    simp only [innerSlot, slotKey] at h1
    exact ⟨by rw [h1]; simp [splitKey], i.1, h1, by omega⟩
  · exact b.elim0
  · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
      and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha'
    obtain ⟨h', hh⟩ := Option.isSome_iff_exists.1 ha'.2.1
    have hrint : ∀ {h h'}, Q h = some h' →
        collapsedRank V G _ [] Q (fun g' => if hh : Q g' = none then (s ⟨g', hh⟩).1 else 0) h =
          collapsedRank V G _ [] Q (fun _ => 0) h := fun {h h'} he => by
      rcases hf : h.field with i | i <;> simp [collapsedRank, he, hf]
    obtain ⟨e1, e2⟩ := collapsedRank_block e hQ
      (fun g' => if hh : Q g' = none then (s ⟨g', hh⟩).1 else 0) hh ha'.2.2
    have hpos := position_lt_arity e h
    have h1 := clusterKey_innerSlot e s (l := l) (Sum.inr h)
    have h2 := clusterKey_innerSlot e s (l := l) (Sum.inr h')
    simp only [innerSlot, slotKey] at h1 h2
    rw [innerSlot, slotBlock_clusterInsertion e s hh] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨by rw [h1, splitKey_cluster e s hh, hrint hh], _, h1, by omega⟩
    · exact ⟨by rw [h2, splitKey_cluster e s (hQ h h' hh).1, hrint (hQ h h' hh).1], _, h2, by omega⟩

/-- The second key at a numbered insertion. -/
theorem clusterKey_numbered (i : Fin r) :
    clusterKey e s (outerSlot e s (l := l) (Sum.inr (Sum.inl i))) =
      toLex (Sum.inr (j + 2 + boundaryCount G ([] : List (G.variables ι).Point) +
        (2 * (∑ v, V.arity (τ (e (Sum.inl v)))) + i.1))) := by
  rw [show outerSlot e s (Sum.inr (Sum.inl i)) = innerSlot e (l := l) (Sum.inr (s.symm i).1) from rfl,
    clusterKey_innerSlot]
  simp only [slotKey, collapsedRank, (s.symm i).2]
  simp
  exact fun b => b.elim0

/-- In the second order the action is sorted into the outer action, the internal items and the
numbered insertions. -/
theorem pairwise_clusterKey (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hP' : IsOuterGraph w P') :
    (outsideAction e s ++ (internalItems e s P' ++ numberedItems e s)).Pairwise
      fun z z' => clusterKey e s z < clusterKey e s z' := by
  classical
  have hmid : (internalItems e s P').Pairwise
      fun z z' => splitKey e s w P' z < splitKey e s w P' z' :=
    (List.pairwise_append.1 (List.flatMap_append ▸ pairwise_splitKey e s hQ hP')).2.1
  refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · have hn : (outsideAction e s (l := l)).Nodup := by
      refine nodup_actionSlots.map fun a a' h => ?_
      rcases a with (i | b) | g <;> rcases a' with (i' | b') | g' <;>
        simp [outerSlot, slotInsertion] at h ⊢ <;> try exact h
      exact Sum.inr.inj ((insertionSplit e).injective (show insertionSplit e (Sum.inr g) =
        insertionSplit e (Sum.inr g') from h))
    refine (pairwise_idxOf hn).imp_of_mem fun {a a'} ha ha' h => ?_
    rw [clusterKey_of_mem e s ha, clusterKey_of_mem e s ha', Sum.Lex.inl_lt_inl_iff]
    exact h
  · exact hmid.imp_of_mem fun {a a'} ha ha' h => by
      rwa [(clusterKey_of_mem_internalItems e s hQ ha).1, (clusterKey_of_mem_internalItems e s hQ ha').1]
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange r).imp fun {i i'} h => ?_)
    rw [clusterKey_numbered, clusterKey_numbered, Sum.Lex.inr_lt_inr_iff]
    have : i.1 < i'.1 := h
    omega
  · intro z hz z' hz'
    obtain ⟨-, c, hc, hlt⟩ := clusterKey_of_mem_internalItems (w := w) e s hQ hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz'
    rw [hc, clusterKey_numbered, Sum.Lex.inr_lt_inr_iff]
    omega
  · intro z hz z' hz'
    rw [clusterKey_of_mem e s hz]
    rcases List.mem_append.1 hz' with hz' | hz'
    · obtain ⟨-, c, hc, -⟩ := clusterKey_of_mem_internalItems (w := w) e s hQ hz'
      rw [hc]; exact Sum.Lex.inl_lt_inr _ _
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz'
      rw [clusterKey_numbered]; exact Sum.Lex.inl_lt_inr _ _

/-- The action is made up of the outer action, the internal items and the numbered insertions. -/
theorem splitAction_perm (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hP' : IsOuterGraph w P') :
    (outsideAction e s ++ clusterAction e).Perm
      (outsideAction e s ++ (internalItems e s P' ++ numberedItems e s (l := l))) := by
  classical
  have hperm : (actionSlots V G τ l).Perm (outsideAction e s ++ clusterAction e) := by
    rw [actionSlots_eq_flatMap, ← flatMap_splitUnits e s]
    exact (actionUnits_perm_splitUnits e).flatMap_right _
  refine (List.perm_ext_iff_of_nodup (hperm.nodup_iff.1 nodup_actionSlots)
    (List.Nodup.of_map (clusterKey e s)
      (List.pairwise_map.2 ((pairwise_clusterKey e s hQ hP').imp ne_of_lt)))).2
    fun z => iff_of_true (hperm.mem_iff.1 (mem_actionSlots z)) ?_
  simp only [List.mem_append]
  rcases z with (v | b) | h
  · obtain ⟨u, rfl⟩ := e.surjective v
    rcases u with i | i
    · refine Or.inr (Or.inl (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))), ?_⟩))
      simp [innerSlot, slotBlock]
    · exact Or.inl (List.mem_map.2 ⟨Sum.inl (Sum.inl i), mem_actionSlots _, rfl⟩)
  · exact Or.inl (List.mem_map.2 ⟨Sum.inl (Sum.inr b), mem_actionSlots _, rfl⟩)
  · rcases slot_or_internal e s h with ⟨a | a, rfl⟩ | ⟨h₁, h₂, rfl, hh⟩
    · exact Or.inr (Or.inr (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩))
    · exact Or.inl (List.mem_map.2 ⟨Sum.inr a, mem_actionSlots _, rfl⟩)
    · refine Or.inr (Or.inl ?_)
      have hblock : ∀ {h₁ h₂}, Q h₁ = some h₂ → h₁.field.isLeft = true →
          ∀ z, z = Sum.inr (clusterInsertion e h₁) ∨ z = Sum.inr (clusterInsertion e h₂) →
            z ∈ internalItems e s P' := fun {h₁ h₂} hh hf z hz =>
        List.mem_flatMap.2 ⟨innerSlot e (Sum.inr h₁), List.mem_map_of_mem
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2
            ⟨mem_insertionList _, by simp [hh, hf]⟩))), by
          rw [innerSlot, slotBlock_clusterInsertion e s hh]; simpa using hz⟩
      obtain ⟨e', hf, -⟩ := hQ h₁ h₂ hh
      rcases hf with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact hblock hh (by simp [h1]) _ (Or.inl rfl)
      · exact hblock e' (by simp [h2]) _ (Or.inr rfl)

/-- The first step gives the sign of the cluster. -/
theorem sortingSign_clusterKey :
    sortingSign (keyed slotItemDegree (clusterKey e s) (outsideAction e s ++ clusterAction e (l := l))) =
      clusterSign e s := by
  classical
  have hn : (outsideAction e s (l := l) ++ clusterAction e).Nodup := by
    rw [← flatMap_splitUnits e s]
    exact ((actionUnits_perm_splitUnits e).flatMap_right _).nodup_iff.1
      (actionSlots_eq_flatMap (V := V) (G := G) (l := l) (τ := τ) ▸ nodup_actionSlots)
  have h1 : (outsideAction e s (l := l)).Pairwise fun z z' => clusterKey e s z ≤ clusterKey e s z' := by
    refine (pairwise_idxOf (List.nodup_append.1 hn).1).imp_of_mem fun {a a'} ha ha' h => ?_
    rw [clusterKey_of_mem e s ha, clusterKey_of_mem e s ha']
    exact (Sum.Lex.inl_lt_inl_iff.2 h).le
  rw [keyed, List.map_append, sortingSign_append, sortingSign_eq_one (List.pairwise_map.2 h1),
    one_mul, crossParity_eq_zero (fun x hx y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz'
      show clusterKey e s z ≤ clusterKey e s (innerSlot e a)
      rw [clusterKey_innerSlot, clusterKey_of_mem e s hz]
      exact (Sum.Lex.inl_lt_inr _ _).le), Int.negOnePow_zero, mul_one]
  rw [clusterSign, actionOrder_eq_keyed, clusterAction, List.map_map]
  refine (sortingSign_congr_key (fun z => slotItemDegree (innerSlot e (l := l) z))
    (f := fun z => clusterKey e s (innerSlot e (l := l) z))
    (g := slotKey (collapsedRank V G _ [] Q fun g' => if hh : Q g' = none then (s ⟨g', hh⟩).1 else 0))
    _ fun a _ b _ => ?_).trans (congrArg sortingSign (List.map_congr_left fun z _ => ?_))
  · rw [clusterKey_innerSlot, clusterKey_innerSlot, Sum.Lex.inr_lt_inr_iff]
  · rcases z with (i | b) | h
    · rfl
    · exact b.elim0
    · simp [innerSlot, slotItemDegree]

/-- The degree of the numbered insertions. -/
theorem sum_numberedItems (hw : ∀ g, w (s g) = g.1.field) :
    ((numberedItems e s (l := l)).map slotItemDegree).sum =
      ((List.finRange r).map fun i => fieldDegree n (w i)).sum := by
  rw [numberedItems, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  show fieldDegree n (slotInsertion e s (Sum.inl i)).field = _
  rw [field_slotInsertion e s hw]
  rfl

/-- The degree of the action of the cluster. -/
theorem sum_clusterAction :
    ((clusterAction e (τ := τ) (l := l)).map slotItemDegree).sum =
      ((j : ℤ) + 2) * ((n : ℤ) + 1) := by
  have h3 : ((((List.finRange (j + 2)).map fun i => (Sum.inl (e (Sum.inl i)) :
      Fin K ⊕ Fin (boundaryCount G l))).flatMap (unitBlock (τ := τ))).map slotItemDegree).sum =
      ((j : ℤ) + 2) * ((n : ℤ) + 1) := by
    simp only [List.map_flatMap, List.flatMap_map]
    rw [List.flatMap, List.sum_flatten, List.map_map]
    simp only [Function.comp_def, sum_unitBlock, unitDegree]
    simp
  rw [← h3]
  congr 2
  simp only [clusterAction, actionSlots, List.map_append, List.map_flatMap, List.flatMap_map]
  rw [show (List.finRange (boundaryCount G ([] : List (G.variables ι).Point))) = [] from rfl,
    List.flatMap_nil, List.append_nil]
  refine List.flatMap_congr fun i _ => ?_
  simp only [unitBlock, bulkInsertions, List.map_cons, List.map_map]
  rfl

/-- The second step gives the sign of the outer graph. -/
theorem sortingSign_splitSorted (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P') :
    sortingSign (keyed slotItemDegree (splitKey e s w P')
        (outsideAction e s ++ (internalItems e s P' ++ numberedItems e s))) =
      sortingSign (keyed (outerItemDegree w) (outerItemKey w P')
          (outerActionSlots (τ' := fun i => τ (e (Sum.inr i))))) *
        ((((j : ℤ) + 2) * ((n : ℤ) + 1) - ((List.finRange r).map fun i => fieldDegree n (w i)).sum) *
          ((List.finRange r).map fun i => fieldDegree n (w i)).sum).negOnePow := by
  have hlow : ∀ z ∈ outsideAction e s (l := l) ++ numberedItems e s,
      ∃ c, splitKey e s w P' z = toLex (Sum.inl c) := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz <;> obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz <;>
      exact ⟨_, splitKey_outerSlot e s _⟩
  have hhigh : ∀ z ∈ internalItems e s P', ∃ c, splitKey e s w P' z = toLex (Sum.inr c) := by
    intro z hz
    obtain ⟨h', d, hd, -⟩ := clusterKey_of_mem_internalItems (w := w) e s hQ hz
    exact ⟨d, h' ▸ hd⟩
  have hdeg : ((internalItems e s P').map slotItemDegree).sum =
      ((j : ℤ) + 2) * ((n : ℤ) + 1) - ((List.finRange r).map fun i => fieldDegree n (w i)).sum := by
    have h1 := (((List.perm_append_left_iff _).1 (splitAction_perm e s hQ hP')).map
      slotItemDegree).sum_eq
    rw [List.map_append, List.sum_append, sum_numberedItems e s hw, sum_clusterAction] at h1
    linarith
  rw [keyed, List.map_append, List.map_append, sortingSign_middle
    (List.pairwise_map.2 ((List.pairwise_append.1
      (List.flatMap_append ▸ pairwise_splitKey e s hQ hP')).2.1.imp fun h => h.le))
    (fun x hx y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc⟩ := hlow z (List.mem_append_left _ hz)
      obtain ⟨d, hd⟩ := hhigh z' hz'
      simp only [hc, hd]
      exact (Sum.Lex.inl_lt_inr _ _).le)
    (fun x hx y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc⟩ := hlow z' (List.mem_append_right _ hz')
      obtain ⟨d, hd⟩ := hhigh z hz
      simp only [hc, hd]
      exact Sum.Lex.inl_lt_inr _ _)]
  congr 1
  · rw [← List.map_append, show outsideAction e s ++ numberedItems e s =
        (outerActionSlots (τ' := fun i => τ (e (Sum.inr i)))).map (outerSlot e s (l := l)) by
      simp [outerActionSlots, outsideAction, numberedItems, Function.comp_def], List.map_map]
    refine ((sortingSign_congr_key (fun z => slotItemDegree (outerSlot e s z))
      (f := fun z => splitKey e s w P' (outerSlot e s z)) (g := outerItemKey w P') _
      fun a _ b _ => ?_).trans (congrArg sortingSign (List.map_congr_left fun z _ => ?_)))
    · rw [splitKey_outerSlot, splitKey_outerSlot, Sum.Lex.inl_lt_inl_iff]
    · rcases z with (i | b) | a
      · rfl
      · rfl
      · show (fieldDegree n (slotInsertion e s a).field, _) = _
        rw [field_slotInsertion e s hw]
        rfl
  · simp only [degreeTotal, List.map_map, Function.comp_def]
    rw [hdeg, sum_numberedItems e s hw]

/-- The sign of sorting the action of a glued graph into the order of the split. -/
theorem sortingSign_splitKey (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P') :
    sortingSign (keyed slotItemDegree (splitKey e s w P') (actionSlots V G τ l)) =
      sortingSign (keyed unitDegree (unitPlace G l e) (actionUnits G K l)) *
        (sortingSign (keyed (outerItemDegree w) (outerItemKey w P')
          (outerActionSlots (τ' := fun i => τ (e (Sum.inr i))))) *
        ((((j : ℤ) + 2) * ((n : ℤ) + 1) - ((List.finRange r).map fun i => fieldDegree n (w i)).sum) *
          ((List.finRange r).map fun i => fieldDegree n (w i)).sum).negOnePow) *
        clusterSign e s := by
  classical
  have hU := actionUnits_perm_splitUnits e (G := G) (l := l)
  have hperm : (actionSlots V G τ l).Perm (outsideAction e s ++ clusterAction e) := by
    rw [actionSlots_eq_flatMap, ← flatMap_splitUnits e s]
    exact hU.flatMap_right _
  have hkeys : ((outsideAction e s ++ clusterAction e).map (splitKey e s w P')).Nodup :=
    (((((splitFactorSlots_perm e s hQ hw hP').flatMap_right _).trans
      (flatMap_slotBlock_perm (isGraph_glueGraph e s hQ hw hP'))).trans hperm).map _).nodup_iff.1
        (List.pairwise_map.2 ((pairwise_splitKey e s hQ hP').imp ne_of_lt))
  have hsorted := pairwise_clusterKey e s hQ hP'
  have hcperm := splitAction_perm e s hQ hP'
  rw [actionSlots_eq_flatMap, sortingSign_flatMap_perm slotItemDegree (splitKey e s w P')
    (unitPlace G l e) unitBlock hU (pairwise_unitPlace e)
    (by rw [flatMap_splitUnits e s]; exact hperm.nodup_iff.1 nodup_actionSlots)
    (by rw [flatMap_splitUnits e s]; exact hkeys), flatMap_splitUnits e s]
  rw [sortingSign_perm slotItemDegree (f := splitKey e s w P') (g := clusterKey e s) hcperm hkeys
    ((hcperm.map _).nodup_iff.2 (List.pairwise_map.2 (hsorted.imp ne_of_lt)))
    (hsorted.imp fun h => h.le), sortingSign_clusterKey, sortingSign_splitSorted e s hQ hw hP',
    show (fun u : Fin K ⊕ Fin (boundaryCount G l) =>
      ((unitBlock (τ := τ) u).map slotItemDegree).sum) = unitDegree from funext sum_unitBlock]
  rw [mul_comm (clusterSign e s), ← mul_assoc]

/-- **The integrand of a glued graph**: the sign of the outer graph times that of the cluster times
the product of the outer factors and the internal ones. -/
theorem signedProduct_glueGraph (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P') (hdeg : ∀ t, G.deg t ≤ n + 1)
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    (x : Fin K → M) (y : Fin (boundaryCount G l) → N) {D : ℕ}
    (v : Fin D → ConfigurationVector n K (boundaryCount G l)) (dim : ℕ) :
    signValue (sortingSign (actionOrder V G τ l (HalfEdge.rank (glueGraph e s P')))) *
        signedProduct (graphFactors V G τ l (glueGraph e s P') x y) dim v =
      signValue (outerSign e w P' dim * clusterSign e s) *
        wedgeValue (((outerFactorSlots w P').map fun a =>
            (slotFactor (glueGraph e s P') x y (outerSlot e s a)).1) ++
          (innerFactorSlots e Q).map fun a =>
            (slotFactor (glueGraph e s P') x y (innerSlot e a)).1) v := by
  rw [graphIntegrand_eq_signedProduct (isGraph_glueGraph e s hQ hw hP') hdeg (splitKey e s w P')
    (splitFactorSlots_perm e s hQ hw hP') (pairwise_splitKey e s hQ hP') x y v dim,
    sortingSign_splitKey e s hQ hw hP', signedProduct, List.map_append, List.map_map, List.map_map,
    List.map_append, List.map_map, List.map_map]
  rw [parameterSign_append_right _ _ (fun f hf => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    rcases a with (i | b) | h
    · rfl
    · exact b.elim0
    · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
      obtain ⟨h', hh⟩ := Option.isSome_iff_exists.1 ha.2.1
      simp [slotFactor, innerSlot, slotPosition, glueGraph_internal e s hh]),
    parameterSign_congr (gs := (outerFactorSlots w P').map fun a =>
      ((⟨outerDegree P' a, 0⟩, outerVariable P' a) :
        Factor n (o + 1) (boundaryCount G l) l.length)) (by
      simp only [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      rcases a with (i | b) | a
      · rfl
      · rfl
      · have h := glueGraph_slotInsertion e s (P' := P') a
        rcases hPa : P' a with a' | c <;> rw [hPa] at h <;>
          simp [slotFactor, outerSlot, slotPosition, slotDegree, insertionDegree, h, outerDegree,
            outerVariable, hPa])]
  rw [outerSign, ← mul_assoc, ← signValue_mul]
  congr 2
  ac_rfl

end BVBFV
