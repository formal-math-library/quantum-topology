/-
The parameters of a graph glued along a boundary cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic

/-!
# The parameters of a glued graph

The parameters of a glued graph are those of the variables of the cluster and those of the other
variables.  The sign of moving them out of the product is that of each group, that of passing the
parameters of the cluster through the outer forms and that of the order of the two groups of
variables.

## Main definitions

* `BVBFV.outerData`, `BVBFV.subgraphData`: degrees and parameters of the factors of the two parts.
* `BVBFV.ListSplit.orderSign`: the sign of the variables of the cluster before the others.

## Main results

* `BVBFV.dataSign_append`: the sign of two groups.
* `BVBFV.ListSplit.dataSign_glueSlots`: **the parameters of a glued graph.**
* `BVBFV.ListSplit.even_group`: the balance of degrees.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- **The sign of the parameters of two groups of factors.** -/
theorem dataSign_append (dim : ℤ) (A B : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (A ++ B) = dataSign dim A * dataSign dim B *
      ((A.map Prod.fst).sum * degreeTotal (dataItems B) +
        crossParity (dataItems A) (dataItems B)).negOnePow := by
  induction A with
  | nil => simp [dataSign, dataItems, crossParity]
  | cons d A ih =>
    simp only [List.cons_append, dataSign, ih, dataItems_append, dataItems_cons,
      degreeTotal_append, crossParity_append_right, crossParity_append_left, List.map_cons,
      List.sum_cons, mul_add, add_mul, Int.negOnePow_add]
    ac_rfl

/-- Exchanging two groups with different keys. -/
theorem crossParity_add_swap {α : Type*} [LinearOrder α] {x y : List (ℤ × α)}
    (h : ∀ a ∈ x, ∀ b ∈ y, a.2 ≠ b.2) :
    crossParity x y + crossParity y x = degreeTotal x * degreeTotal y := by
  induction x with
  | nil => simp [crossParity, degreeTotal]
  | cons a x ih =>
    have ih := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have key : ∀ z : List (ℤ × α), (∀ b ∈ z, a.2 ≠ b.2) →
        crossParity [a] z + crossParity z [a] = a.1 * degreeTotal z := by
      intro z hz
      induction z with
      | nil => simp [crossParity, degreeTotal]
      | cons b z ihz =>
        have ihz := ihz fun c hc => hz c (List.mem_cons_of_mem _ hc)
        have h1 : crossParity [a] [b] + crossParity [b] [a] = a.1 * b.1 := by
          rcases lt_or_gt_of_ne (hz b List.mem_cons_self) with hlt | hlt <;>
            simp [crossParity, hlt, hlt.not_gt, mul_comm]
        have e1 := crossParity_append_right [a] [b] z
        have e2 := crossParity_append_left [b] z [a]
        have e3 : degreeTotal (b :: z) = b.1 + degreeTotal z := by simp [degreeTotal]
        simp only [List.singleton_append] at e1 e2
        rw [e1, e2, e3]
        linear_combination h1 + ihz
    have e1 := crossParity_append_left [a] x y
    have e2 := crossParity_append_right y [a] x
    have e3 : degreeTotal (a :: x) = a.1 + degreeTotal x := by simp [degreeTotal]
    simp only [List.singleton_append] at e1 e2
    rw [e1, e2, e3]
    linear_combination ih + key y (h a List.mem_cons_self)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The degree and position of the variable at a position. -/
abbrev variableItem (l : List (G.variables ι).Point) (c : Fin l.length) : ℤ × ℕ :=
  (parameterDegree l (some c), c.1)

/-- The degree and parameter at a place of an outer graph. -/
def outerData {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length)
    (z : OuterSlot V G r τ' R) : ℤ × Option (ℤ × ℕ) :=
  ((outerDegree P z : ℤ), (outerVariable P z).map (variableItem R))

/-- The degree and parameter at a place of a collapsing subgraph. -/
def subgraphData {a : ℕ} {τ : Fin a → V.Monomial} {S : List (G.variables ι).Point} :
    GraphSlot V G τ S → ℤ × Option (ℤ × ℕ)
  | Sum.inl (Sum.inl v) => ((V.coeffDegree (τ v) : ℤ), none)
  | Sum.inl (Sum.inr b) => ((variableFormDegree G (S.get ((boundaryPositions G S).get b)).1 : ℤ),
      some (variableItem S ((boundaryPositions G S).get b)))
  | Sum.inr _ => ((n : ℤ), none)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameters of a collapsing subgraph. -/
theorem dataItems_subgraph {a : ℕ} {τ : Fin a → V.Monomial} {S : List (G.variables ι).Point}
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    dataItems ((subgraphFactorSlots Q).map subgraphData) =
      (List.finRange S.length).map (variableItem S) := by
  have hb : boundaryPositions G S = List.finRange S.length :=
    List.filter_eq_self.2 fun c _ => hS c
  have h1 : ∀ L : List (HalfEdge V G τ S),
      List.filterMap Prod.snd ((L.map Sum.inr).map (subgraphData (τ := τ) (S := S))) = [] :=
    fun L => List.filterMap_eq_nil_iff.2 fun z hz => by
      simp only [List.map_map, List.mem_map] at hz
      obtain ⟨g, -, rfl⟩ := hz
      rfl
  have h2 : List.filterMap Prod.snd (((List.finRange a).map fun v =>
      (Sum.inl (Sum.inl v) : GraphSlot V G τ S)).map subgraphData) = [] :=
    List.filterMap_eq_nil_iff.2 fun z hz => by
      simp only [List.map_map, List.mem_map] at hz
      obtain ⟨v, -, rfl⟩ := hz
      rfl
  have h3 : List.filterMap Prod.snd (((List.finRange (boundaryCount G S)).map fun b =>
      (Sum.inl (Sum.inr b) : GraphSlot V G τ S)).map subgraphData) =
      (List.finRange S.length).map (variableItem S) := by
    rw [← hb, ← List.map_get_finRange (boundaryPositions G S)]
    simp only [List.map_map, List.filterMap_map]
    exact congrFun List.filterMap_eq_map _
  simp only [dataItems, subgraphFactorSlots, List.map_append, List.filterMap_append, h1, h2, h3,
    List.nil_append, List.append_nil]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameters of an outer graph are those of all its variables, once each. -/
theorem dataItems_outer_perm {o r : ℕ} {τ' : Fin o → V.Monomial}
    {R : List (G.variables ι).Point} {w : Fin r → ι ⊕ ι}
    {P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length}
    (hP : IsOuterGraph w P) :
    (dataItems ((outerFactorSlots w P).map (outerData P))).Perm
      ((List.finRange R.length).map (variableItem R)) := by
  have hitems : dataItems ((outerFactorSlots w P).map (outerData P)) =
      ((outerFactorSlots w P).filterMap (outerVariable P)).map (variableItem R) := by
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  rw [hitems]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun c =>
    ⟨fun _ => List.mem_finRange c, fun _ => List.mem_filterMap.2 ?_⟩)
  · have hnd : (outerFactorSlots w P).Nodup := by
      refine List.Nodup.of_map (outerItemKey w P) (List.pairwise_map.2 ?_)
      exact (List.pairwise_flatMap.1 (pairwise_outerItemKey hP)).2.imp fun {z z'} h =>
        (h z (by rcases z with v | c <;> simp [outerBlock]) z'
          (by rcases z' with v | c <;> simp [outerBlock])).ne
    refine hnd.filterMap fun z z' c hz hz' => ?_
    have hsplit : ∀ {z c}, c ∈ outerVariable P z →
        (∃ b, z = Sum.inl (Sum.inr b) ∧ (boundaryPositions G R).get b = c) ∨
          ∃ a, z = Sum.inr a ∧ P a = Sum.inr c ∧ CompositeIndex.block? (R.get c).1 = none := by
      intro z c hz
      rcases z with (i | b) | a
      · simp [outerVariable] at hz
      · exact Or.inl ⟨b, rfl, by simpa [outerVariable] using hz⟩
      · have hc : P a = Sum.inr c := by simpa [outerVariable] using hz
        refine Or.inr ⟨a, rfl, hc, ?_⟩
        obtain ⟨i, t, ⟨-, h⟩ | ⟨-, h⟩⟩ := hP.2.1 a c hc <;> rw [h] <;> rfl
    rcases hsplit hz with ⟨b, rfl, hb⟩ | ⟨g, rfl, hg, hnone⟩ <;>
      rcases hsplit hz' with ⟨b', rfl, hb'⟩ | ⟨g', rfl, hg', hnone'⟩
    · rw [List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _) (hb.trans hb'.symm)]
    · have h := isSome_block_boundaryPositions (G := G) (l := R) b
      rw [hb, hnone'] at h
      simp at h
    · have h := isSome_block_boundaryPositions (G := G) (l := R) b'
      rw [hb', hnone] at h
      simp at h
    · rw [(hP.2.2 c hnone).unique hg hg']
  · cases hb : CompositeIndex.block? (R.get c).1 with
    | none =>
      obtain ⟨a, ha, -⟩ := hP.2.2 c hb
      exact ⟨Sum.inr a, inr_mem_outerFactorSlots.2 (by simp [outerHasFactor, ha]),
        by simp [outerVariable, ha]⟩
    | some z =>
      obtain ⟨b, hb'⟩ := List.get_of_mem (show c ∈ boundaryPositions G R from
        List.mem_filter.2 ⟨List.mem_finRange c, by rw [hb]; rfl⟩)
      exact ⟨Sum.inl (Sum.inr b), inl_mem_outerFactorSlots _, congrArg some hb'⟩

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

/-- The sign of the variables of the first part standing before the others. -/
def orderSign : ℤˣ :=
  sortingSign (((List.finRange S.length).map fun c => variableItem l (L.inner.position c)) ++
    (List.finRange R.length).map fun c => variableItem l (L.outer.position c))

/-- The position of a variable of the second part, continued increasingly. -/
def outerShift (i : ℕ) : ℕ :=
  if h : i < R.length then (L.outer.position ⟨i, h⟩).1 else l.length + i

/-- The position of a variable of the first part, continued increasingly. -/
def innerShift (i : ℕ) : ℕ :=
  if h : i < S.length then (L.inner.position ⟨i, h⟩).1 else l.length + i

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The continuation increases. -/
theorem strictMono_outerShift : StrictMono L.outerShift := by
  intro i i' h
  simp only [outerShift]
  split_ifs with h1 h2 h3
  · exact L.outer.strictMono (show (⟨i, h1⟩ : Fin R.length) < ⟨i', h2⟩ from h)
  · exact (L.outer.position ⟨i, h1⟩).2.trans_le (Nat.le_add_right _ _)
  · omega
  · omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The continuation increases. -/
theorem strictMono_innerShift : StrictMono L.innerShift := by
  intro i i' h
  simp only [innerShift]
  split_ifs with h1 h2 h3
  · exact L.inner.strictMono (show (⟨i, h1⟩ : Fin S.length) < ⟨i', h2⟩ from h)
  · exact (L.inner.position ⟨i, h1⟩).2.trans_le (Nat.le_add_right _ _)
  · omega
  · omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A variable of the second part among all. -/
theorem variableItem_outer (c : Fin R.length) :
    variableItem l (L.outer.position c) =
      ((variableItem R c).1, L.outerShift (variableItem R c).2) := by
  simp only [variableItem, parameterDegree, outerShift, dif_pos c.2, L.outer.get_position]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A variable of the first part among all. -/
theorem variableItem_inner (c : Fin S.length) :
    variableItem l (L.inner.position c) =
      ((variableItem S c).1, L.innerShift (variableItem S c).2) := by
  simp only [variableItem, parameterDegree, innerShift, dif_pos c.2, L.inner.get_position]

variable {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Degree and parameter at an outer place of the glued graph. -/
theorem slotData_outerPlaceMap
    (z : OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R) :
    slotData (L.glue e Q P') (L.outerPlaceMap e Q z) =
      ((outerData P' z).1, (outerData P' z).2.map fun p => (p.1, L.outerShift p.2)) := by
  rcases z with (i | b) | c
  · rfl
  · simp only [slotData, outerPlaceMap, slotDegree, slotPosition, L.outer.get_vertex,
      L.outer.get_position, outerData, outerDegree, outerVariable, Option.map_some,
      ← L.variableItem_outer]
  · rcases hP : P' c with c' | d
    · simp [slotData, outerPlaceMap, slotDegree, slotPosition, insertionDegree, glue_slotInsertion,
        outerData, outerDegree, outerVariable, hP]
    · simp only [slotData, outerPlaceMap, slotDegree, slotPosition, insertionDegree,
        glue_slotInsertion, outerData, outerDegree, outerVariable, hP, Sum.map_inr, Sum.elim_inr,
        Sum.getRight?_inr, Option.map_some, L.outer.get_position, ← L.variableItem_outer]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Degree and parameter at an inner place of the glued graph. -/
theorem slotData_innerPlaceMap {z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S}
    (hz : z ∈ subgraphFactorSlots Q) :
    slotData (L.glue e Q P') (L.innerPlaceMap e z) =
      ((subgraphData z).1, (subgraphData z).2.map fun p => (p.1, L.innerShift p.2)) := by
  rcases z with (i | b) | g
  · rfl
  · simp only [slotData, innerPlaceMap, slotDegree, slotPosition, L.inner.get_vertex,
      L.inner.get_position, subgraphData, Option.map_some, ← L.variableItem_inner]
  · have hh : isInternalHead Q g = true := inr_mem_subgraphFactorSlots.1 hz
    simp only [isInternalHead, Bool.and_eq_true] at hh
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hh.1
    simp [slotData, innerPlaceMap, slotDegree, slotPosition, insertionDegree,
      glue_internal L e hg, subgraphData]

/-- The form degree of the outer factors. -/
abbrev outerTotal : ℤ :=
  (((outerFactorSlots (externalFields Q) P').map (outerData P')).map Prod.fst).sum

variable (Q) in
/-- The form degree of the internal factors. -/
abbrev innerTotal : ℤ :=
  (((subgraphFactorSlots Q).map subgraphData).map Prod.fst).sum

/-- The sum of the parameters of a part. -/
abbrev parameterTotal (T : List (G.variables ι).Point) : ℤ :=
  degreeTotal ((List.finRange T.length).map (variableItem T))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sum of the parameters of a renamed list. -/
theorem degreeTotal_map_key (φ : ℕ → ℕ) (u : List (ℤ × ℕ)) :
    degreeTotal (u.map fun p => (p.1, φ p.2)) = degreeTotal u := by
  simp [degreeTotal, Function.comp_def]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The parameters of a glued graph.** -/
theorem dataSign_glueSlots (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hP' : IsOuterGraph (externalFields Q) P') (dim : ℤ) :
    dataSign dim ((L.glueSlots e P').map (slotData (L.glue e Q P'))) =
      dataSign dim ((outerFactorSlots (externalFields Q) P').map (outerData P')) *
        dataSign dim ((subgraphFactorSlots Q).map subgraphData) * L.orderSign *
        (L.outerTotal e P' * parameterTotal S + parameterTotal R * parameterTotal S).negOnePow := by
  set A := (outerFactorSlots (externalFields Q) P').map (outerData P')
  set B := (subgraphFactorSlots Q).map subgraphData
  set φ := L.outerShift
  set ψ := L.innerShift
  have hlist : (L.glueSlots e P').map (slotData (L.glue e Q P')) =
      (A.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) ++
        B.map fun d => (d.1, d.2.map fun p => (p.1, ψ p.2)) := by
    simp only [glueSlots, List.map_append, List.map_map, A, B]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun z _ => L.slotData_outerPlaceMap e P' z)
      (List.map_congr_left fun z hz => L.slotData_innerPlaceMap e P' hz)
  have hitems : ∀ (χ : ℕ → ℕ) (ds : List (ℤ × Option (ℤ × ℕ))),
      dataItems (ds.map fun d => (d.1, d.2.map fun p => (p.1, χ p.2))) =
        (dataItems ds).map fun p => (p.1, χ p.2) := fun χ ds => by
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  have hA := dataItems_outer_perm hP'
  have hB : dataItems B = (List.finRange S.length).map (variableItem S) :=
    dataItems_subgraph hS Q
  rw [hlist, dataSign_append, dataSign_map_key dim φ L.strictMono_outerShift,
    dataSign_map_key dim ψ L.strictMono_innerShift, hitems, hitems, degreeTotal_map_key, hB,
    crossParity_perm_left (hA.map _), List.map_map,
    show A.map (Prod.fst ∘ fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) = A.map Prod.fst from
      rfl]
  set In := ((List.finRange S.length).map (variableItem S)).map fun p => (p.1, ψ p.2)
  set Out := ((List.finRange R.length).map (variableItem R)).map fun p => (p.1, φ p.2)
  have hne : ∀ x ∈ Out, ∀ y ∈ In, x.2 ≠ y.2 := by
    intro x hx y hy he
    simp only [Out, In, List.map_map, List.mem_map, Function.comp_apply] at hx hy
    obtain ⟨c, -, rfl⟩ := hx
    obtain ⟨c', -, rfl⟩ := hy
    simp only [φ, ψ, outerShift, innerShift, dif_pos c.2, dif_pos c'.2] at he
    exact Sum.inr_ne_inl (L.bijective.1 (a₁ := Sum.inr c) (a₂ := Sum.inl c') (Fin.ext he))
  have horder : L.orderSign = (crossParity In Out).negOnePow := by
    rw [orderSign, sortingSign_append, sortingSign_eq_one, sortingSign_eq_one, one_mul, one_mul,
      show (List.finRange S.length).map (fun c => variableItem l (L.inner.position c)) = In by
        simp only [In, List.map_map]
        exact List.map_congr_left fun c _ => L.variableItem_inner c,
      show (List.finRange R.length).map (fun c => variableItem l (L.outer.position c)) = Out by
        simp only [Out, List.map_map]
        exact List.map_congr_left fun c _ => L.variableItem_outer c]
    · exact List.pairwise_map.2
        ((List.pairwise_lt_finRange _).imp fun h => (L.outer.strictMono h).le)
    · exact List.pairwise_map.2
        ((List.pairwise_lt_finRange _).imp fun h => (L.inner.strictMono h).le)
  have hswap := crossParity_add_swap hne
  simp only [In, Out, degreeTotal_map_key] at hswap
  rw [horder, mul_assoc _ (crossParity In Out).negOnePow, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  refine ⟨-crossParity In Out, ?_⟩
  simp only [In, Out, List.map_map] at hswap ⊢
  simp only [outerTotal, parameterTotal, A]
  linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the items and factors of a group agree in parity. -/
theorem even_group {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ t, G.deg t ≤ n + 1) (x : Fin K → M)
    (y : Fin (boundaryCount G l) → N) (Ls : List (GraphSlot V G τ l))
    (hL : ∀ s ∈ Ls, s ∈ graphSlots V G τ l P) :
    Even (((Ls.flatMap (slotBlock P)).map slotItemDegree).sum -
      (((Ls.map (slotData P)).map Prod.fst).sum +
        degreeTotal (dataItems (Ls.map (slotData P))))) := by
  induction Ls with
  | nil => simp [dataItems, degreeTotal]
  | cons s Ls ih =>
    have ih := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
    have hblock : Even (((slotBlock P s).map slotItemDegree).sum -
        ((slotData P s).1 + degreeTotal (slotData P s).2.toList)) := by
      have h := degreeTotal_slotBlock hP hdeg x y (hL s List.mem_cons_self) (fun _ => (0 : ℕ))
      have e1 : degreeTotal (keyed slotItemDegree (fun _ => (0 : ℕ)) (slotBlock P s)) =
          ((slotBlock P s).map slotItemDegree).sum := by
        simp [degreeTotal, Function.comp_def]
      have e2 : factorDegree (slotFactor P x y s) =
          (slotData P s).1 + degreeTotal (slotData P s).2.toList := by
        cases hp : slotPosition P s <;>
          simp [factorDegree, slotFactor, slotData, hp, degreeTotal, parameterDegree]
      rwa [e1, e2] at h
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      dataItems_cons, degreeTotal_append]
    obtain ⟨u, hu⟩ := hblock
    obtain ⟨v, hv⟩ := ih
    exact ⟨u + v, by linarith⟩

end ListSplit

end BVBFV
