/-
The signs of the seam fields of two graphs with the sign of their contraction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphFront
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree

/-!
# Seam fields of two graphs

The signs that the two integrands get from their seam fields, times the sign of Wick's rule along
the seam, do not depend on the form degrees of these fields, so the sum over the degrees can be
taken under one integral.

## Main definitions

* `BVBFV.IsFront.exponent`: the exponent of the sign of the fields in front.

## Main results

* `BVBFV.slotDegree_add_listDegree`: form and parameter degrees of a graph.
* `BVBFV.IsFront.signs_mul`: **the signs of the seam fields of both pieces.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameters at the slots are those of the list. -/
theorem degreeTotal_graphSlots (hP : IsGraph V G τ l P) :
    degreeTotal (dataItems ((graphSlots V G τ l P).map (slotData P))) =
      (G.variables ι).listDegree l := by
  rw [degreeTotal_perm (perm_dataItems_graphSlots hP)]
  simp only [degreeTotal, GradedSpace.listDegree, parameterDegree, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_get_finRange l, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Forms and parameters of a graph together have the parity of the dimension**: the action has
the degree of the integral. -/
theorem slotDegree_add_listDegree (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1) :
    (((((graphSlots V G τ l P).map fun s => (slotDegree P s : ℤ)).sum +
        (G.variables ι).listDegree l : ℤ)) : ZMod 2) =
      ((configurationDimension n k (boundaryCount G l) : ℕ) : ℤ) := by
  have hunit : ∀ b, degreeTotal (keyed slotItemDegree (fun _ => (0 : ℕ))
      ((Sum.inl (Sum.inr b) : GraphSlot V G τ l) :: (boundaryInsertions V G τ l b).map Sum.inr)) =
        (n : ℤ) := fun b => by
    conv_rhs => rw [← compositeDegree_add_sum_fieldDegree (V := V) (τ := τ) b]
    simp [degreeTotal, keyed, slotItemDegree, boundaryInsertions, Function.comp_def,
      Fin.sum_univ_def]
  have hact : degreeTotal (keyed slotItemDegree (fun _ => (0 : ℕ)) (actionSlots V G τ l)) =
      ((configurationDimension n k (boundaryCount G l) : ℕ) : ℤ) := by
    have hb := fun v => degreeTotal_bulkItems (V := V) (G := G) (l := l) (τ := τ) (fun _ => (0 : ℕ)) v
    simp only [degreeTotal, keyed, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def] at hb hunit
    simp only [actionSlots, keyed, degreeTotal, List.flatMap_def, List.map_append,
      List.map_flatten, List.sum_append, List.sum_flatten, List.map_map]
    simp [Function.comp_def, hb, hunit, configurationDimension]
  have hblocks : ∀ L : List (GraphSlot V G τ l), (∀ s ∈ L, s ∈ graphSlots V G τ l P) →
      ((degreeTotal (keyed slotItemDegree (fun _ => (0 : ℕ)) (L.flatMap (slotBlock P))) : ℤ) :
        ZMod 2) = (((L.map fun s => (slotDegree P s : ℤ)).sum +
          degreeTotal (dataItems (L.map (slotData P))) : ℤ)) := by
    intro L hL
    induction L with
    | nil => simp [degreeTotal, dataItems]
    | cons s L ih =>
      have hs : Even (degreeTotal (keyed slotItemDegree (fun _ => (0 : ℕ)) (slotBlock P s)) -
          ((slotDegree P s : ℤ) + parameterDegree l (slotPosition P s))) := by
        rcases s with (v | b) | g
        · simp [slotBlock, degreeTotal, keyed, slotItemDegree, slotDegree, slotPosition,
            parameterDegree]
        · have hsome := isSome_block_boundaryPositions (G := G) (l := l) b
          have hb : blockAt G l b = ((CompositeIndex.block?
            (l.get ((boundaryPositions G l).get b)).1).getD (true, [])) := rfl
          simp only [slotBlock, keyed, List.map_cons, List.map_nil, degreeTotal, List.sum_cons,
            List.sum_nil, slotItemDegree, slotDegree, slotPosition, parameterDegree, hb]
          revert hsome
          rcases l.get ((boundaryPositions G l).get b) with ⟨(⟨_, _, _⟩ | ⟨inA, I, q⟩), v⟩ <;>
            intro hsome
          · simp [CompositeIndex.block?] at hsome
          · refine ⟨0, ?_⟩
            simp only [CompositeIndex.block?, Option.getD_some, variableFormDegree]
            rw [show (G.variables ι).degree (Sum.inr (inA, I, q)) =
              compositeDegree n inA I.1.length - (q : ℤ) from rfl]
            ring
        · have hg := hL _ List.mem_cons_self
          have hf : HalfEdge.hasFactor P g := by
            simp only [graphSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
              and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at hg
            exact hg.2
          rcases hPg : P g with g' | a
          · obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP.1 g g' hPg
            · refine ⟨0, ?_⟩
              simp [slotBlock, hPg, keyed, degreeTotal, slotItemDegree, slotDegree,
                insertionDegree, slotPosition, parameterDegree, fieldDegree, h1, h2]
            · simp [HalfEdge.hasFactor, hPg, h1] at hf
          · obtain ⟨i, r, hl⟩ := hP.2.1 g a hPg
            simp only [slotBlock, hPg, Sum.getLeft?_inr, Option.map_none, Option.toList_none,
              keyed, List.map_cons, List.map_nil, degreeTotal, List.sum_cons, List.sum_nil,
              slotItemDegree, slotDegree, insertionDegree, slotPosition, parameterDegree]
            rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨0, ?_⟩
              simp only [variableFormDegree, h1, h2, fieldDegree]
              rw [show (G.variables ι).degree (Sum.inl (true, i, r)) = 1 - (G.deg r : ℤ) from rfl]
              ring
            · refine ⟨0, ?_⟩
              simp only [variableFormDegree, h1, h2, fieldDegree, Nat.cast_sub (hdeg r)]
              rw [show (G.variables ι).degree (Sum.inl (false, i, r)) = (G.deg r : ℤ) - 2 from rfl]
              push_cast
              ring
      rw [List.flatMap_cons, show keyed slotItemDegree (fun _ => (0 : ℕ))
          (slotBlock P s ++ L.flatMap (slotBlock P)) = keyed slotItemDegree (fun _ => (0 : ℕ))
          (slotBlock P s) ++ keyed slotItemDegree (fun _ => (0 : ℕ)) (L.flatMap (slotBlock P)) from
        List.map_append, degreeTotal_append, Int.cast_add,
        ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
      obtain ⟨u, hu⟩ := hs
      have hu := congrArg (fun z : ℤ => (z : ZMod 2)) hu
      have hp : degreeTotal (slotData P s).2.toList = parameterDegree l (slotPosition P s) := by
        cases e : slotPosition P s <;> simp [slotData, e, degreeTotal, parameterDegree]
      push_cast [List.map_cons, List.sum_cons, dataItems_cons, degreeTotal_append, hp] at hu ⊢
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      linear_combination hu + h2 (u : ZMod 2)
  rw [← degreeTotal_graphSlots hP, ← hblocks _ fun s hs => hs,
    degreeTotal_perm ((flatMap_slotBlock_perm hP).map _), hact]

variable {s : ℕ} {inA : Bool}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameter at a slot in front. -/
theorem IsFront.parameterDegree_slot (h : IsFront l s inA) (r : Fin s) :
    parameterDegree l (slotPosition P (h.slot (τ := τ) r)) =
      compositeDegree n inA 1 - (slotDegree P (h.slot (τ := τ) r) : ℤ) := by
  obtain ⟨i, hi⟩ := h.block (Fin.castLE h.le r) r.2
  have key : ∀ x : CompositeIndex ι G.Res, (CompositeIndex.block? x).isSome →
      (CompositeIndex.block? x).getD (true, []) = (inA, [i]) →
      (G.variables ι).degree x = compositeDegree n inA 1 - (variableFormDegree G x : ℤ) := by
    rintro (⟨_, _, _⟩ | ⟨a, I, q⟩) hsome hb
    · simp [CompositeIndex.block?] at hsome
    · simp only [CompositeIndex.block?, Option.getD_some, Prod.mk.injEq] at hb
      rw [show (G.variables ι).degree (Sum.inr (a, I, q)) =
        compositeDegree n a I.1.length - (q : ℤ) from rfl, hb.1, hb.2]
      rfl
  exact key _ (isSome_block_boundaryPositions (G := G) (l := l) (Fin.castLE h.le r)) hi

/-- The exponent of the sign of the fields in front, without the part from the order of the
action. -/
def IsFront.exponent (h : IsFront l s inA)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℤ :=
  (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (slotDegree P (h.slot (τ := τ) i) : ℤ) *
        parameterDegree l (slotPosition P (h.slot (τ := τ) j))) +
    (∑ i, (slotDegree P (h.slot (τ := τ) i) : ℤ)) *
        degreeTotal (dataItems ((frontRest V G τ l s P).map (slotData P))) +
    (configurationDimension n k (boundaryCount G l) : ℤ) *
        ∑ i, parameterDegree l (slotPosition P (h.slot (τ := τ) i))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- When the forms have the degree of the integral, the parameters of the fields in front have the
parity of the others. -/
theorem IsFront.degreeTotal_frontRest (h : IsFront l s inA) (hP : IsGraph V G τ l P)
    (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hsum : (((graphSlots V G τ l P).map fun z => (slotDegree P z : ℤ)).sum : ℤ) =
      ((configurationDimension n k (boundaryCount G l) : ℕ) : ℤ)) :
    ((degreeTotal (dataItems ((frontRest V G τ l s P).map (slotData P))) : ℤ) : ZMod 2) =
      ((∑ i, parameterDegree l (slotPosition P (h.slot (τ := τ) i)) : ℤ) : ZMod 2) := by
  have h0 := slotDegree_add_listDegree hP hdeg
  rw [hsum, Int.cast_add, add_eq_left] at h0
  have hL : ((List.finRange s).map (h.slot (τ := τ)) ++ frontRest V G τ l s P).Perm
      (graphSlots V G τ l P) := by
    simp only [frontRest, graphSlots, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    conv_rhs => rw [finRange_eq_castLE_append h.le, List.map_append, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    rw [List.map_map]
    exact List.perm_append_comm
  have hperm := degreeTotal_perm ((hL.map (slotData P)).filterMap Prod.snd)
  rw [← degreeTotal_graphSlots hP, show dataItems ((graphSlots V G τ l P).map
      (slotData P)) = ((graphSlots V G τ l P).map (slotData P)).filterMap Prod.snd from rfl,
    ← hperm, List.map_append, ← dataItems, dataItems_append, degreeTotal_append,
    Int.cast_add] at h0
  have hfront : degreeTotal (dataItems
      (((List.finRange s).map (h.slot (τ := τ))).map (slotData P))) =
        ∑ i, parameterDegree l (slotPosition P (h.slot (τ := τ) i)) := by
    simp [dataItems, degreeTotal, List.filterMap_map, Fin.sum_univ_def,
      Function.comp_def, slotData, IsFront.slot, slotPosition]
  rw [hfront] at h0
  have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact h2 _ _ h0

variable {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {V₂ : Interaction n M₂ ι} {G₂ : GaugeData n M₂ N₂}
  {k₂ : ℕ} {τ₂ : Fin k₂ → V₂.Monomial} {l₂ : List (G₂.variables ι).Point}
  {P₂ : HalfEdge V₂ G₂ τ₂ l₂ → HalfEdge V₂ G₂ τ₂ l₂ ⊕ Fin l₂.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The signs of the seam fields**, of degrees `q` in the first and complementary ones in the
second piece, times the sign of Wick's rule for outer variables of total degree `e`, do not depend
on `q`. -/
theorem IsFront.signs_mul (h₁ : IsFront l s false) (h₂ : IsFront l₂ s true)
    (q : Fin s → Fin (n + 1)) (e : ℤ)
    (hq₁ : ∀ r, slotDegree P (h₁.slot (τ := τ) r) = (q r : ℕ))
    (hq₂ : ∀ r, slotDegree P₂ (h₂.slot (τ := τ₂) r) = n - (q r : ℕ))
    (he : ((∑ i, ((n : ℤ) - 1 - (q i : ℕ)) : ℤ) : ZMod 2) = e)
    (hT₁ : ((degreeTotal (dataItems ((frontRest V G τ l s P).map (slotData P))) : ℤ) : ZMod 2) = e)
    (hT₂ : ((degreeTotal (dataItems ((frontRest V₂ G₂ τ₂ l₂ s P₂).map (slotData P₂))) : ℤ) :
      ZMod 2) = e) :
    contractionSign n q e * interleavingSign n q *
        (((h₁.exponent P + h₂.exponent P₂).negOnePow : ℤˣ) : ℤ) =
      ((((n + 1) * (s.choose 2 : ℤ) + e * ((configurationDimension n k (boundaryCount G l) : ℤ) +
        (configurationDimension n k₂ (boundaryCount G₂ l₂) : ℤ) + s + 1)).negOnePow : ℤˣ) : ℤ) := by
  rw [← contractionSign_mul_interleavingSign n q e _ _ he]
  refine congrArg (fun u : ℤˣ => contractionSign n q e * interleavingSign n q * ((u : ℤ) : ℂ)) ?_
  refine negOnePow_congr_cast ?_
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  have hle : ∀ r, (q r : ℕ) ≤ n := fun r => Nat.le_of_lt_succ (q r).2
  simp only [IsFront.exponent, h₁.parameterDegree_slot, h₂.parameterDegree_slot, hq₁, hq₂,
    Nat.cast_sub (hle _)]
  have c₁ : compositeDegree n false 1 = (n : ℤ) - 1 := by simp [compositeDegree]
  have c₂ : compositeDegree n true 1 = 1 := by simp [compositeDegree]
  push_cast at he hT₁ hT₂
  push_cast [c₁, c₂, hT₁, hT₂]
  simp only [hsub] at he ⊢
  have hf : ∀ i, (1 : ZMod 2) + ((n : ZMod 2) + (q i : ℕ)) = (n : ZMod 2) + 1 + (q i : ℕ) :=
    fun i => by ring
  simp only [hf, he]

end BVBFV
