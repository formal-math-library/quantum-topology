/-
Sums over labelled bipartite graphs with legs, split along the component of a leg.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Sums over labelled bipartite graphs

A graph has vertices of two sides, edges between the sides, each carrying a datum in `D`, and legs
at vertices of the first side, each carrying a value.  The weight is a product over the vertices,
of a function of the values met there, and over the edges.

The component of a chosen leg and the rest are again such graphs, so with every number of edges
and vertices divided by its factorial the sum over all graphs is the convolution of the sums over
connected graphs with those over all graphs.  This is the exponential formula, with the component
marked by a leg.

## Main definitions

* `BipartiteGraphSum.allSeries`, `BipartiteGraphSum.connectedSeries`: the two sums, as series in
  a variable that counts the edges.

## Main results

* `BipartiteGraphSum.allSeries_eq_sum`: the recursion.
-/

noncomputable section

open Finset

namespace BipartiteGraphSum

/-- A graph with legs `L`, edges `E`, vertices `A` and `B` and edge data in `D`. -/
structure Graph (L E A B D : Type*) where
  /-- The vertex of a leg. -/
  leg : L → A
  /-- The end of an edge on the first side. -/
  src : E → A
  /-- The end of an edge on the second side. -/
  tgt : E → B
  /-- The datum of an edge. -/
  deg : E → D

variable {L E A B D : Type*}

/-- A graph as a tuple of maps. -/
def graphEquivProd : Graph L E A B D ≃ (L → A) × (E → A) × (E → B) × (E → D) where
  toFun G := (G.leg, G.src, G.tgt, G.deg)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype L] [Fintype E] [Fintype A] [Fintype B] [Fintype D] :
    Fintype (Graph L E A B D) :=
  letI := Classical.decEq L
  letI := Classical.decEq E
  Fintype.ofEquiv _ graphEquivProd.symm

namespace Graph

variable (G : Graph L E A B D) (i : L)

/-- A set of vertices of each side is closed when no edge leaves it. -/
def IsClosed (S : Set A) (T : Set B) : Prop := ∀ e, G.src e ∈ S ↔ G.tgt e ∈ T

/-- The vertices of the first side in the component of a leg. -/
def componentA : Set A := {v | ∀ S T, G.IsClosed S T → G.leg i ∈ S → v ∈ S}

/-- The vertices of the second side in the component of a leg. -/
def componentB : Set B := {u | ∀ S T, G.IsClosed S T → G.leg i ∈ S → u ∈ T}

/-- The graph is connected: the component of the leg `i` is everything. -/
def IsConnectedFrom : Prop :=
  ∀ S T, G.IsClosed S T → G.leg i ∈ S → S = Set.univ ∧ T = Set.univ

/-- The component is closed. -/
theorem isClosed_component : G.IsClosed (G.componentA i) (G.componentB i) := fun e =>
  ⟨fun h S T hc hi => (hc e).1 (h S T hc hi), fun h S T hc hi => (hc e).2 (h S T hc hi)⟩

/-- A leg is in its component. -/
theorem leg_mem_componentA : G.leg i ∈ G.componentA i := fun _ _ _ hi => hi

end Graph

/-! ### Relabelling and restriction -/

section Relabel

variable {L' E' A' B' : Type*}

/-- Relabelling a graph. -/
def relabel (l : L ≃ L') (e : E ≃ E') (a : A ≃ A') (b : B ≃ B') :
    Graph L E A B D ≃ Graph L' E' A' B' D :=
  graphEquivProd.trans <| (Equiv.prodCongr (l.arrowCongr a) <|
    Equiv.prodCongr (e.arrowCongr a) <| Equiv.prodCongr (e.arrowCongr b)
      (e.arrowCongr (Equiv.refl D))).trans graphEquivProd.symm

variable (l : L ≃ L') (e : E ≃ E') (a : A ≃ A') (b : B ≃ B') (G : Graph L E A B D)

@[simp] theorem relabel_leg (x : L') : (relabel l e a b G).leg x = a (G.leg (l.symm x)) := rfl
@[simp] theorem relabel_src (x : E') : (relabel l e a b G).src x = a (G.src (e.symm x)) := rfl
@[simp] theorem relabel_tgt (x : E') : (relabel l e a b G).tgt x = b (G.tgt (e.symm x)) := rfl
@[simp] theorem relabel_deg (x : E') : (relabel l e a b G).deg x = G.deg (e.symm x) := rfl

/-- Connectedness does not depend on the labels. -/
theorem isConnectedFrom_relabel (i : L) :
    (relabel l e a b G).IsConnectedFrom (l i) ↔ G.IsConnectedFrom i := by
  constructor <;> intro h S T hc hi
  · obtain ⟨hS, hT⟩ := h (a.symm ⁻¹' S) (b.symm ⁻¹' T) (fun x => by simpa using hc (e.symm x))
      (by simpa using hi)
    exact ⟨Set.eq_univ_of_forall fun x => by simpa using Set.eq_univ_iff_forall.1 hS (a x),
      Set.eq_univ_of_forall fun x => by simpa using Set.eq_univ_iff_forall.1 hT (b x)⟩
  · obtain ⟨hS, hT⟩ := h (a ⁻¹' S) (b ⁻¹' T) (fun x => by simpa using hc (e x))
      (by simpa using hi)
    exact ⟨by simpa using hS, by simpa using hT⟩

end Relabel

section Glue

variable [Fintype L] [Fintype E] [Fintype A] [Fintype B]
variable [DecidableEq L] [DecidableEq E] [DecidableEq A] [DecidableEq B]

/-- A choice of legs, edges and vertices. -/
abbrev Selection (L E A B : Type*) := Finset L × Finset E × Finset A × Finset B

/-- The graph on a selection glued with the graph on the complement. -/
def glue (s : Selection L E A B) (G₁ : Graph ↥s.1 ↥s.2.1 ↥s.2.2.1 ↥s.2.2.2 D)
    (G₂ : Graph ↥s.1ᶜ ↥s.2.1ᶜ ↥s.2.2.1ᶜ ↥s.2.2.2ᶜ D) : Graph L E A B D where
  leg x := if h : x ∈ s.1 then (G₁.leg ⟨x, h⟩ : A) else (G₂.leg ⟨x, mem_compl.2 h⟩ : A)
  src x := if h : x ∈ s.2.1 then (G₁.src ⟨x, h⟩ : A) else (G₂.src ⟨x, mem_compl.2 h⟩ : A)
  tgt x := if h : x ∈ s.2.1 then (G₁.tgt ⟨x, h⟩ : B) else (G₂.tgt ⟨x, mem_compl.2 h⟩ : B)
  deg x := if h : x ∈ s.2.1 then G₁.deg ⟨x, h⟩ else G₂.deg ⟨x, mem_compl.2 h⟩

/-- A selection that no leg and no edge leaves, and the graphs on it and on the complement. -/
structure IsSplitAt (G : Graph L E A B D) (s : Selection L E A B) : Prop where
  /-- The legs of the selection. -/
  leg_mem : ∀ x, x ∈ s.1 ↔ G.leg x ∈ s.2.2.1
  /-- The edges of the selection on the first side. -/
  src_mem : ∀ x, x ∈ s.2.1 ↔ G.src x ∈ s.2.2.1
  /-- The edges of the selection on the second side. -/
  tgt_mem : ∀ x, x ∈ s.2.1 ↔ G.tgt x ∈ s.2.2.2

variable (s : Selection L E A B) (G₁ : Graph ↥s.1 ↥s.2.1 ↥s.2.2.1 ↥s.2.2.2 D)
  (G₂ : Graph ↥s.1ᶜ ↥s.2.1ᶜ ↥s.2.2.1ᶜ ↥s.2.2.2ᶜ D)

/-- A glued graph splits. -/
theorem isSplitAt_glue : IsSplitAt (glue s G₁ G₂) s := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> simp only [glue] <;> split_ifs with h
  · exact iff_of_true h (G₁.leg _).2
  · exact iff_of_false h (mem_compl.1 (G₂.leg _).2)
  · exact iff_of_true h (G₁.src _).2
  · exact iff_of_false h (mem_compl.1 (G₂.src _).2)
  · exact iff_of_true h (G₁.tgt _).2
  · exact iff_of_false h (mem_compl.1 (G₂.tgt _).2)

/-- The component of a leg of the selection lies in it, and is all of it exactly when the graph on
the selection is connected from that leg. -/
theorem component_glue_eq_iff {i : L} (hi : i ∈ s.1) :
    ((glue s G₁ G₂).componentA i = s.2.2.1 ∧ (glue s G₁ G₂).componentB i = s.2.2.2) ↔
      G₁.IsConnectedFrom ⟨i, hi⟩ := by
  have hs := isSplitAt_glue s G₁ G₂
  have hclosed : (glue s G₁ G₂).IsClosed (s.2.2.1 : Set A) (s.2.2.2 : Set B) := fun x => by
    simp only [mem_coe, ← hs.src_mem, ← hs.tgt_mem]
  have hleg : (glue s G₁ G₂).leg i = G₁.leg ⟨i, hi⟩ := by simp [glue, hi]
  constructor
  · rintro ⟨hA, hB⟩ S T hc hm
    have hc' : (glue s G₁ G₂).IsClosed {v | ∃ h : v ∈ s.2.2.1, ⟨v, h⟩ ∈ S}
        {u | ∃ h : u ∈ s.2.2.2, ⟨u, h⟩ ∈ T} := fun x => by
      simp only [Set.mem_ofPred_eq]
      by_cases hx : x ∈ s.2.1
      · simp only [glue, dif_pos hx, Subtype.coe_eta, coe_mem, exists_true_left]
        exact hc ⟨x, hx⟩
      · simp only [glue, dif_neg hx]
        exact iff_of_false (fun h => mem_compl.1 (G₂.src _).2 h.1)
          (fun h => mem_compl.1 (G₂.tgt _).2 h.1)
    have hm' : (glue s G₁ G₂).leg i ∈ {v | ∃ h : v ∈ s.2.2.1, ⟨v, h⟩ ∈ S} :=
      ⟨(hs.leg_mem i).1 hi, by simpa [hleg] using hm⟩
    refine ⟨Set.eq_univ_of_forall fun v => ?_, Set.eq_univ_of_forall fun u => ?_⟩
    · have : (v : A) ∈ (glue s G₁ G₂).componentA i := by rw [hA]; exact v.2
      exact (this _ _ hc' hm').2
    · have : (u : B) ∈ (glue s G₁ G₂).componentB i := by rw [hB]; exact u.2
      exact (this _ _ hc' hm').2
  · intro h
    have hmem : (glue s G₁ G₂).leg i ∈ (s.2.2.1 : Set A) := (hs.leg_mem i).1 hi
    obtain ⟨hS, hT⟩ := h {v | (v : A) ∈ (glue s G₁ G₂).componentA i}
      {u | (u : B) ∈ (glue s G₁ G₂).componentB i}
      (fun x => by
        have := (glue s G₁ G₂).isClosed_component i x.1
        simpa [glue, x.2] using this)
      (by simpa [← hleg] using (glue s G₁ G₂).leg_mem_componentA i)
    exact ⟨Set.Subset.antisymm (fun v hv => hv _ _ hclosed hmem)
        fun v hv => Set.eq_univ_iff_forall.1 hS ⟨v, hv⟩,
      Set.Subset.antisymm (fun u hu => hu _ _ hclosed hmem)
        fun u hu => Set.eq_univ_iff_forall.1 hT ⟨u, hu⟩⟩

/-- The gluing is injective for a fixed selection. -/
theorem glue_injective : Function.Injective fun p : Graph ↥s.1 ↥s.2.1 ↥s.2.2.1 ↥s.2.2.2 D ×
    Graph ↥s.1ᶜ ↥s.2.1ᶜ ↥s.2.2.1ᶜ ↥s.2.2.2ᶜ D => glue s p.1 p.2 := by
  rintro ⟨G, H⟩ ⟨G', H'⟩ h
  have h₁ := congrArg Graph.leg h
  have h₂ := congrArg Graph.src h
  have h₃ := congrArg Graph.tgt h
  have h₄ := congrArg Graph.deg h
  simp only [glue] at h₁ h₂ h₃ h₄
  refine Prod.ext (graphEquivProd.injective ?_) (graphEquivProd.injective ?_) <;>
    simp only [graphEquivProd, Equiv.coe_fn_mk, Prod.mk.injEq] <;>
    refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · exact Subtype.ext (by simpa [x.2] using congrFun h₁ x)
  · exact Subtype.ext (by simpa [x.2] using congrFun h₂ x)
  · exact Subtype.ext (by simpa [x.2] using congrFun h₃ x)
  · simpa [x.2] using congrFun h₄ x
  · exact Subtype.ext (by simpa [mem_compl.1 x.2] using congrFun h₁ x)
  · exact Subtype.ext (by simpa [mem_compl.1 x.2] using congrFun h₂ x)
  · exact Subtype.ext (by simpa [mem_compl.1 x.2] using congrFun h₃ x)
  · simpa [mem_compl.1 x.2] using congrFun h₄ x

/-- A graph that splits is glued. -/
theorem exists_glue_eq {G : Graph L E A B D} (h : IsSplitAt G s) :
    ∃ G₁ G₂, glue s G₁ G₂ = G := by
  refine ⟨⟨fun x => ⟨G.leg x, (h.leg_mem x).1 x.2⟩, fun x => ⟨G.src x, (h.src_mem x).1 x.2⟩,
      fun x => ⟨G.tgt x, (h.tgt_mem x).1 x.2⟩, fun x => G.deg x⟩,
    ⟨fun x => ⟨G.leg x, mem_compl.2 (mt (h.leg_mem x).2 (mem_compl.1 x.2))⟩,
      fun x => ⟨G.src x, mem_compl.2 (mt (h.src_mem x).2 (mem_compl.1 x.2))⟩,
      fun x => ⟨G.tgt x, mem_compl.2 (mt (h.tgt_mem x).2 (mem_compl.1 x.2))⟩,
      fun x => G.deg x⟩, graphEquivProd.injective ?_⟩
  simp only [graphEquivProd, glue, Equiv.coe_fn_mk, Prod.mk.injEq]
  exact ⟨funext fun x => by split_ifs <;> rfl, funext fun x => by split_ifs <;> rfl,
    funext fun x => by split_ifs <;> rfl, funext fun x => by split_ifs <;> rfl⟩

end Glue

/-! ### Weights -/

variable {R : Type*} [CommRing R] {α : Type*}

/-- The values of the legs at a vertex. -/
def legsAt [Fintype L] (w : L → α) (leg : L → A) (v : A) : Multiset α :=
  letI := Classical.decEq A
  (univ.filter fun x => leg x = v).val.map w

variable (φ : Multiset α → Multiset D → R) (ψ : Multiset D → R) (ε : D → R)

/-- The weight of a graph: the vertices see the values of their legs and edges. -/
def weight [Fintype L] [Fintype E] [Fintype A] [Fintype B] (w : L → α) (G : Graph L E A B D) : R :=
  (∏ v : A, φ (legsAt w G.leg v) (legsAt G.deg G.src v)) *
    (∏ u : B, ψ (legsAt G.deg G.tgt u)) * ∏ x : E, ε (G.deg x)

variable [Fintype D]

/-- The sum over all graphs on given labels. -/
def labelledSum [Fintype L] [Fintype E] [Fintype A] [Fintype B] (w : L → α) : R :=
  ∑ G : Graph L E A B D, weight φ ψ ε w G

open Classical in
/-- The sum over the connected graphs on given labels. -/
def connectedSum [Fintype L] [Fintype E] [Fintype A] [Fintype B] (i : L) (w : L → α) : R :=
  ∑ G : Graph L E A B D with G.IsConnectedFrom i, weight φ ψ ε w G


section Split

variable [Fintype L] [Fintype E] [Fintype A] [Fintype B]
variable [DecidableEq L] [DecidableEq E] [DecidableEq A] [DecidableEq B]

/-- The values at a vertex of a selection are those of the selection. -/
theorem legsAt_glue {X : Type*} [Fintype X] {γ V : Type*} [DecidableEq X] [Fintype V]
    [DecidableEq V]
    (s : Finset X) (t : Finset V) (w : X → γ) (f₁ : ↥s → ↥t) (f₂ : ↥sᶜ → ↥tᶜ) :
    (∀ v : ↥t, legsAt w (fun x => if h : x ∈ s then (f₁ ⟨x, h⟩ : V)
        else (f₂ ⟨x, mem_compl.2 h⟩ : V)) v = legsAt (fun x : ↥s => w x) f₁ v) ∧
      ∀ v : ↥tᶜ, legsAt w (fun x => if h : x ∈ s then (f₁ ⟨x, h⟩ : V)
        else (f₂ ⟨x, mem_compl.2 h⟩ : V)) v = legsAt (fun x : ↥sᶜ => w x) f₂ v := by
  constructor <;> intro v <;> simp only [legsAt]
  · rw [show (fun x : ↥s => w x) = w ∘ (Function.Embedding.subtype (· ∈ s)) from rfl,
      ← Multiset.map_map, ← Finset.map_val]
    refine congrArg _ (congrArg _ (Finset.ext fun x => ?_))
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.subtype_apply]
    constructor
    · intro h
      split_ifs at h with hx
      · exact ⟨⟨x, hx⟩, Subtype.ext h, rfl⟩
      · exact absurd v.2 (mem_compl.1 (h ▸ (f₂ _).2))
    · rintro ⟨y, hy, rfl⟩
      rw [dif_pos y.2]
      exact congrArg Subtype.val hy
  · rw [show (fun x : ↥sᶜ => w x) = w ∘ (Function.Embedding.subtype (· ∈ sᶜ)) from rfl,
      ← Multiset.map_map, ← Finset.map_val]
    refine congrArg _ (congrArg _ (Finset.ext fun x => ?_))
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.subtype_apply]
    constructor
    · intro h
      split_ifs at h with hx
      · exact absurd (h ▸ (f₁ _).2) (mem_compl.1 v.2)
      · exact ⟨⟨x, mem_compl.2 hx⟩, Subtype.ext h, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [dif_neg (mem_compl.1 y.2)]
      exact congrArg Subtype.val hy

omit [Fintype D] in
/-- The weight of a glued graph is the product. -/
theorem weight_glue (s : Selection L E A B) (G₁ : Graph ↥s.1 ↥s.2.1 ↥s.2.2.1 ↥s.2.2.2 D)
    (G₂ : Graph ↥s.1ᶜ ↥s.2.1ᶜ ↥s.2.2.1ᶜ ↥s.2.2.2ᶜ D) (w : L → α) :
    weight φ ψ ε w (glue s G₁ G₂) =
      weight φ ψ ε (fun x => w x.1) G₁ * weight φ ψ ε (fun x => w x.1) G₂ := by
  set G := glue s G₁ G₂
  have hl := legsAt_glue s.1 s.2.2.1 w G₁.leg G₂.leg
  have hs := legsAt_glue s.2.1 s.2.2.1 G.deg G₁.src G₂.src
  have ht := legsAt_glue s.2.1 s.2.2.2 G.deg G₁.tgt G₂.tgt
  have hd₁ : (fun x : ↥s.2.1 => G.deg x) = G₁.deg := funext fun x => by simp [G, glue, x.2]
  have hd₂ : (fun x : ↥s.2.1ᶜ => G.deg x) = G₂.deg :=
    funext fun x => by simp [G, glue, mem_compl.1 x.2]
  rw [hd₁, hd₂] at hs ht
  simp only [weight]
  rw [← prod_mul_prod_compl s.2.2.1, ← prod_mul_prod_compl s.2.2.2, ← prod_mul_prod_compl s.2.1,
    ← prod_coe_sort s.2.2.1, ← prod_coe_sort s.2.2.1ᶜ, ← prod_coe_sort s.2.2.2,
    ← prod_coe_sort s.2.2.2ᶜ, ← prod_coe_sort s.2.1, ← prod_coe_sort s.2.1ᶜ]
  have h1 : ∀ v : ↥s.2.2.1, φ (legsAt w G.leg v) (legsAt G.deg G.src v) =
      φ (legsAt (fun x : ↥s.1 => w x.1) G₁.leg v) (legsAt G₁.deg G₁.src v) := fun v => by
    rw [← hl.1 v, ← hs.1 v]; rfl
  have h2 : ∀ v : ↥s.2.2.1ᶜ, φ (legsAt w G.leg v) (legsAt G.deg G.src v) =
      φ (legsAt (fun x : ↥s.1ᶜ => w x.1) G₂.leg v) (legsAt G₂.deg G₂.src v) := fun v => by
    rw [← hl.2 v, ← hs.2 v]; rfl
  have h3 : ∀ u : ↥s.2.2.2, ψ (legsAt G.deg G.tgt u) = ψ (legsAt G₁.deg G₁.tgt u) := fun u => by
    rw [← ht.1 u]; rfl
  have h4 : ∀ u : ↥s.2.2.2ᶜ, ψ (legsAt G.deg G.tgt u) = ψ (legsAt G₂.deg G₂.tgt u) := fun u => by
    rw [← ht.2 u]; rfl
  have h5 : ∀ x : ↥s.2.1, ε (G.deg x) = ε (G₁.deg x) := fun x => by rw [← hd₁]
  have h6 : ∀ x : ↥s.2.1ᶜ, ε (G.deg x) = ε (G₂.deg x) := fun x => by rw [← hd₂]
  simp only [h1, h2, h3, h4, h5, h6]
  ring

open Classical in
/-- The selection of the component of a leg. -/
def componentSelection (G : Graph L E A B D) (i : L) : Selection L E A B :=
  (univ.filter fun x => G.leg x ∈ G.componentA i, univ.filter fun x => G.src x ∈ G.componentA i,
    univ.filter (· ∈ G.componentA i), univ.filter (· ∈ G.componentB i))

omit [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq L] [DecidableEq E] in
/-- The component splits. -/
theorem isSplitAt_componentSelection (G : Graph L E A B D) (i : L) :
    IsSplitAt G (componentSelection G i) :=
  ⟨fun x => by simp [componentSelection], fun x => by simp [componentSelection],
    fun x => by simpa [componentSelection] using G.isClosed_component i x⟩

omit [Fintype D] in
/-- The glued graphs with a given component. -/
theorem componentSelection_glue (s : Selection L E A B)
    (G₁ : Graph ↥s.1 ↥s.2.1 ↥s.2.2.1 ↥s.2.2.2 D)
    (G₂ : Graph ↥s.1ᶜ ↥s.2.1ᶜ ↥s.2.2.1ᶜ ↥s.2.2.2ᶜ D) {i : L} (hi : i ∈ s.1) :
    componentSelection (glue s G₁ G₂) i = s ↔ G₁.IsConnectedFrom ⟨i, hi⟩ := by
  rw [← component_glue_eq_iff s G₁ G₂ hi]
  have hs := isSplitAt_glue s G₁ G₂
  constructor
  · intro h
    have hA : (componentSelection (glue s G₁ G₂) i).2.2.1 = s.2.2.1 := by rw [h]
    have hB : (componentSelection (glue s G₁ G₂) i).2.2.2 = s.2.2.2 := by rw [h]
    exact ⟨by rw [← hA]; ext; simp [componentSelection],
      by rw [← hB]; ext; simp [componentSelection]⟩
  · rintro ⟨hA, hB⟩
    refine Prod.ext (Finset.ext fun x => ?_) (Prod.ext (Finset.ext fun x => ?_)
      (Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_))) <;>
      simp [componentSelection, hA, hB, ← hs.leg_mem, ← hs.src_mem]

open Classical in
/-- **The exponential formula on given labels**: the component of a leg and the rest. -/
theorem labelledSum_eq_sum (i : L) (w : L → α) :
    labelledSum φ ψ ε (E := E) (A := A) (B := B) w =
      ∑ s : Selection L E A B,
        if hi : i ∈ s.1 then
          connectedSum φ ψ ε (E := ↥s.2.1) (A := ↥s.2.2.1) (B := ↥s.2.2.2) (⟨i, hi⟩ : ↥s.1)
              (fun x => w x.1) *
            labelledSum φ ψ ε (L := ↥s.1ᶜ) (E := ↥s.2.1ᶜ) (A := ↥s.2.2.1ᶜ) (B := ↥s.2.2.2ᶜ)
              (fun x => w x.1)
        else 0 := by
  rw [labelledSum]
  refine (Fintype.sum_fiberwise (fun G => componentSelection G i) _).symm.trans ?_
  refine Fintype.sum_congr _ _ fun s => ?_
  split_ifs with hi
  · rw [connectedSum, labelledSum, sum_mul_sum, ← sum_product']
    refine (sum_bij (fun p hp => ⟨glue s p.1 p.2,
        (componentSelection_glue s p.1 p.2 hi).2 (mem_filter.1 (mem_product.1 hp).1).2⟩)
      (fun p _ => mem_univ _) (fun p _ q _ h => glue_injective s (congrArg Subtype.val h))
      (fun G _ => ?_) fun p _ => (weight_glue φ ψ ε s p.1 p.2 w).symm).symm
    have hsplit := isSplitAt_componentSelection G.1 i
    rw [G.2] at hsplit
    obtain ⟨G₁, G₂, hG⟩ := exists_glue_eq s hsplit
    have hc := G.2
    rw [← hG, componentSelection_glue s G₁ G₂ hi] at hc
    exact ⟨(G₁, G₂), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hc⟩, mem_univ _⟩, Subtype.ext hG⟩
  · refine sum_eq_zero fun G _ => absurd ?_ hi
    rw [← G.2]
    simp [componentSelection, G.1.leg_mem_componentA i]

end Split

section Invariance

variable [Fintype L] [Fintype E] [Fintype A] [Fintype B]
variable {L' E' A' B' : Type*} [Fintype L'] [Fintype E'] [Fintype A'] [Fintype B']

omit [Fintype D] in
/-- The values at a vertex do not depend on the labels. -/
theorem legsAt_comp {X X' V V' γ : Type*} [Fintype X] [Fintype X'] (x : X ≃ X') (v : V ≃ V')
    (w : X → γ) (f : X → V) (p : V) :
    legsAt (fun y => w (x.symm y)) (fun y => v (f (x.symm y))) (v p) = legsAt w f p := by
  simp only [legsAt]
  rw [show (fun y => w (x.symm y)) = w ∘ x.symm from rfl, ← Multiset.map_map]
  refine congrArg _ ?_
  rw [show (x.symm : X' → X) = x.symm.toEmbedding from rfl, ← Finset.map_val]
  refine congrArg _ (Finset.ext fun y => ?_)
  simp

omit [Fintype D] in
/-- The weight does not depend on the labels. -/
theorem weight_relabel (l : L ≃ L') (e : E ≃ E') (a : A ≃ A') (b : B ≃ B') (w : L → α)
    (G : Graph L E A B D) :
    weight φ ψ ε (fun x => w (l.symm x)) (relabel l e a b G) = weight φ ψ ε w G := by
  simp only [weight]
  rw [← a.prod_comp, ← b.prod_comp, ← e.prod_comp]
  have hdeg : (relabel l e a b G).deg = fun y => G.deg (e.symm y) := rfl
  have hleg : (relabel l e a b G).leg = fun y => a (G.leg (l.symm y)) := rfl
  have hsrc : (relabel l e a b G).src = fun y => a (G.src (e.symm y)) := rfl
  have htgt : (relabel l e a b G).tgt = fun y => b (G.tgt (e.symm y)) := rfl
  simp only [hdeg, hleg, hsrc, htgt, legsAt_comp, Equiv.symm_apply_apply]

/-- The sum over graphs does not depend on the labels. -/
theorem labelledSum_relabel (l : L ≃ L') (e : E ≃ E') (a : A ≃ A') (b : B ≃ B') (w : L' → α) :
    labelledSum φ ψ ε (E := E') (A := A') (B := B') w =
      labelledSum φ ψ ε (E := E) (A := A) (B := B) fun x => w (l x) := by
  refine (Fintype.sum_equiv (relabel l e a b) _ _ fun G => ?_).symm
  rw [← weight_relabel φ ψ ε l e a b _ G]
  simp

/-- The sum over connected graphs does not depend on the labels. -/
theorem connectedSum_relabel (l : L ≃ L') (e : E ≃ E') (a : A ≃ A') (b : B ≃ B') (i : L)
    (w : L' → α) :
    connectedSum φ ψ ε (E := E') (A := A') (B := B') (l i) w =
      connectedSum φ ψ ε (E := E) (A := A) (B := B) i fun x => w (l x) := by
  classical
  refine (sum_equiv (relabel l e a b) (fun G => ?_) fun G _ => ?_).symm
  · simp [isConnectedFrom_relabel]
  · rw [← weight_relabel φ ψ ε l e a b _ G]
    simp

end Invariance

/-! ### Division by the factorials -/

variable [Algebra ℚ R] [Fintype L]

/-- The inverse of `e! a! b!`. -/
def symFactor (e a b : ℕ) : R :=
  algebraMap ℚ R ((e.factorial : ℚ) * a.factorial * b.factorial)⁻¹

/-- The sum over graphs with given numbers of edges and vertices, divided by the factorials. -/
def allCoeff (w : L → α) (e a b : ℕ) : R :=
  symFactor e a b * labelledSum φ ψ ε (E := Fin e) (A := Fin a) (B := Fin b) w

/-- The same over connected graphs. -/
def connectedCoeff (i : L) (w : L → α) (e a b : ℕ) : R :=
  symFactor e a b * connectedSum φ ψ ε (E := Fin e) (A := Fin a) (B := Fin b) i w

/-- The sum over all graphs, the variable counting the edges. -/
def allSeries (w : L → α) : PowerSeries R :=
  PowerSeries.mk fun e => ∑ a ∈ range (Fintype.card L + e + 1), ∑ b ∈ range (e + 1),
    allCoeff φ ψ ε w e a b

/-- The sum over connected graphs, the variable counting the edges. -/
def connectedSeries (i : L) (w : L → α) : PowerSeries R :=
  PowerSeries.mk fun e => ∑ a ∈ range (Fintype.card L + e + 1), ∑ b ∈ range (e + 1),
    connectedCoeff φ ψ ε i w e a b

/-- A sum over finite sets as a sum over their sizes, with the factorial taken out. -/
theorem sum_finset_eq_sum_antidiagonal (n : ℕ) (F : ℕ → ℕ → R) :
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ∑ s : Finset (Fin n), F s.card sᶜ.card =
      ∑ p ∈ antidiagonal n, algebraMap ℚ R ((p.1.factorial : ℚ) * p.2.factorial)⁻¹ * F p.1 p.2 := by
  simp only [card_compl, Fintype.card_fin]
  rw [← powerset_univ, sum_powerset_apply_card (fun k => F k (n - k)), card_univ, Fintype.card_fin,
    mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => algebraMap ℚ R ((j.factorial : ℚ) * k.factorial)⁻¹ * F j k)]
  refine sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    Nat.cast_choose ℚ (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  congr 2
  field_simp

/-- The product of two such inverses. -/
theorem symFactor_mul (e e' a a' b b' : ℕ) :
    symFactor e a b * symFactor e' a' b' =
      (algebraMap ℚ R ((e.factorial : ℚ) * e'.factorial)⁻¹) *
        (algebraMap ℚ R ((a.factorial : ℚ) * a'.factorial)⁻¹) *
          (algebraMap ℚ R ((b.factorial : ℚ) * b'.factorial)⁻¹ : R) := by
  simp only [symFactor, ← map_mul]
  congr 1
  simp only [mul_inv]
  ring

open Classical in
/-- **The exponential formula with the factorials divided out.** -/
theorem allCoeff_eq_sum (i : L) (w : L → α) (e a b : ℕ) :
    allCoeff φ ψ ε w e a b =
      ∑ U : Finset L, if hi : i ∈ U then
        ∑ p ∈ antidiagonal e, ∑ q ∈ antidiagonal a, ∑ r ∈ antidiagonal b,
          connectedCoeff φ ψ ε (⟨i, hi⟩ : ↥U) (fun x => w x.1) p.1 q.1 r.1 *
            allCoeff φ ψ ε (fun x : ↥Uᶜ => w x.1) p.2 q.2 r.2
      else 0 := by
  rw [allCoeff, labelledSum_eq_sum φ ψ ε i w, Fintype.sum_prod_type, mul_sum]
  refine Fintype.sum_congr _ _ fun U => ?_
  by_cases hi : i ∈ U
  swap
  · simp [hi]
  simp only [dif_pos hi]
  let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R := fun e e' a a' b b' =>
    connectedSum φ ψ ε (E := Fin e) (A := Fin a) (B := Fin b) (⟨i, hi⟩ : ↥U) (fun x => w x.1) *
      labelledSum φ ψ ε (E := Fin e') (A := Fin a') (B := Fin b') (fun x : ↥Uᶜ => w x.1)
  have key : ∀ (sE : Finset (Fin e)) (sA : Finset (Fin a)) (sB : Finset (Fin b)),
      connectedSum φ ψ ε (E := ↥sE) (A := ↥sA) (B := ↥sB) (⟨i, hi⟩ : ↥U) (fun x => w x.1) *
        labelledSum φ ψ ε (E := ↥sEᶜ) (A := ↥sAᶜ) (B := ↥sBᶜ) (fun x : ↥Uᶜ => w x.1) =
      F sE.card sEᶜ.card sA.card sAᶜ.card sB.card sBᶜ.card := fun sE sA sB => by
    have h1 := connectedSum_relabel φ ψ ε (Equiv.refl ↥U) sE.equivFin sA.equivFin sB.equivFin
      ⟨i, hi⟩ fun x : ↥U => w x.1
    have h2 := labelledSum_relabel φ ψ ε (Equiv.refl ↥Uᶜ) sEᶜ.equivFin sAᶜ.equivFin
      sBᶜ.equivFin fun x : ↥Uᶜ => w x.1
    simp only [Equiv.refl_apply] at h1 h2
    simp only [F, h1, h2]
  calc symFactor e a b * ∑ t : Finset (Fin e) × Finset (Fin a) × Finset (Fin b), _
      = algebraMap ℚ R (e.factorial : ℚ)⁻¹ * ∑ sE : Finset (Fin e),
          algebraMap ℚ R (a.factorial : ℚ)⁻¹ * ∑ sA : Finset (Fin a),
            algebraMap ℚ R (b.factorial : ℚ)⁻¹ * ∑ sB : Finset (Fin b),
              F sE.card sEᶜ.card sA.card sAᶜ.card sB.card sBᶜ.card := by
        simp only [Fintype.sum_prod_type, mul_sum, key, symFactor, mul_inv, map_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = algebraMap ℚ R (e.factorial : ℚ)⁻¹ * ∑ sE : Finset (Fin e),
          ∑ q ∈ antidiagonal a, algebraMap ℚ R ((q.1.factorial : ℚ) * q.2.factorial)⁻¹ *
            ∑ r ∈ antidiagonal b, algebraMap ℚ R ((r.1.factorial : ℚ) * r.2.factorial)⁻¹ *
              F sE.card sEᶜ.card q.1 q.2 r.1 r.2 := by
        refine congrArg _ (sum_congr rfl fun sE _ => ?_)
        simp only [fun j k => sum_finset_eq_sum_antidiagonal (R := R) b (F sE.card sEᶜ.card j k)]
        exact sum_finset_eq_sum_antidiagonal (R := R) a fun j k => ∑ r ∈ antidiagonal b,
          algebraMap ℚ R ((r.1.factorial : ℚ) * r.2.factorial)⁻¹ *
            F sE.card sEᶜ.card j k r.1 r.2
    _ = _ := by
        refine (sum_finset_eq_sum_antidiagonal e (fun j k => ∑ q ∈ antidiagonal a,
          algebraMap ℚ R ((q.1.factorial : ℚ) * q.2.factorial)⁻¹ * ∑ r ∈ antidiagonal b,
            algebraMap ℚ R ((r.1.factorial : ℚ) * r.2.factorial)⁻¹ * F j k q.1 q.2 r.1 r.2)).trans ?_
        simp only [mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
        simp only [connectedCoeff, allCoeff, F]
        rw [mul_mul_mul_comm, symFactor_mul]
        ring

section Vanishing

variable {φ ψ} (hφ : φ 0 0 = 0) (hψ : ψ 0 = 0)

include hφ hψ in
omit [Fintype D] [Algebra ℚ R] in
/-- A graph with more vertices than legs and edges has a bare vertex, so no weight. -/
theorem weight_eq_zero [Fintype E] [Fintype A] [Fintype B] (w : L → α) (G : Graph L E A B D)
    (h : Fintype.card L + Fintype.card E < Fintype.card A ∨ Fintype.card E < Fintype.card B) :
    weight φ ψ ε w G = 0 := by
  classical
  rcases h with h | h
  · obtain ⟨v, hv⟩ : ∃ v, ∀ x, Sum.elim G.leg G.src x ≠ v := by
      by_contra hne
      push Not at hne
      exact absurd (Fintype.card_le_of_surjective _ hne) (by rw [Fintype.card_sum]; omega)
    rw [weight, prod_eq_zero (mem_univ v), zero_mul, zero_mul]
    convert hφ using 2 <;> simp only [legsAt, Multiset.map_eq_zero, val_eq_zero,
      filter_eq_empty_iff]
    · exact fun x _ => hv (.inl x)
    · exact fun x _ => hv (.inr x)
  · obtain ⟨u, hu⟩ : ∃ u, ∀ x, G.tgt x ≠ u := by
      by_contra hne
      push Not at hne
      exact absurd (Fintype.card_le_of_surjective _ hne) (by omega)
    rw [weight, prod_eq_zero (f := fun u => ψ (legsAt G.deg G.tgt u)) (mem_univ u), mul_zero,
      zero_mul]
    convert hψ using 2
    simp only [legsAt, Multiset.map_eq_zero, val_eq_zero, filter_eq_empty_iff]
    exact fun x _ => hu x

include hφ hψ in
/-- Beyond the bounds the coefficients vanish. -/
theorem allCoeff_eq_zero (w : L → α) {e a b : ℕ} (h : Fintype.card L + e < a ∨ e < b) :
    allCoeff φ ψ ε w e a b = 0 := by
  rw [allCoeff, labelledSum, sum_eq_zero fun G _ => weight_eq_zero ε hφ hψ w G (by simpa using h),
    mul_zero]

include hφ hψ in
/-- Beyond the bounds the connected coefficients vanish. -/
theorem connectedCoeff_eq_zero (i : L) (w : L → α) {e a b : ℕ}
    (h : Fintype.card L + e < a ∨ e < b) : connectedCoeff φ ψ ε i w e a b = 0 := by
  rw [connectedCoeff, connectedSum,
    sum_eq_zero fun G _ => weight_eq_zero ε hφ hψ w G (by simpa using h), mul_zero]

omit [Fintype L] [Fintype D] [Algebra ℚ R] in
/-- A sum over antidiagonals of bounded terms is a sum over a rectangle. -/
theorem sum_antidiagonal_eq {m n N : ℕ} (hN : m + n = N) (F : ℕ → ℕ → R)
    (hm : ∀ j k, m < j → F j k = 0) (hn : ∀ j k, n < k → F j k = 0) :
    ∑ a ∈ range (N + 1), ∑ p ∈ antidiagonal a, F p.1 p.2 =
      ∑ j ∈ range (m + 1), ∑ k ∈ range (n + 1), F j k := by
  rw [← sum_product', sum_sigma']
  refine (sum_subset_zero_on_sdiff (s₁ := (range (m + 1) ×ˢ range (n + 1)).image
    fun p => (⟨p.1 + p.2, p⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ fun _ _ => rfl).symm.trans
    (sum_image fun p _ q _ h => by simpa using congrArg Sigma.snd h)
  · intro x hx
    simp only [mem_image, mem_product, mem_range] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [mem_sigma, mem_range, mem_antidiagonal, and_true]
    omega
  · intro x hx
    simp only [mem_sdiff, mem_sigma, mem_range, mem_antidiagonal, mem_image, mem_product,
      not_exists, not_and] at hx
    obtain ⟨⟨-, h2⟩, h3⟩ := hx
    by_cases hj : m < x.2.1
    · exact hm _ _ hj
    · by_cases hk : n < x.2.2
      · exact hn _ _ hk
      · exact (h3 x.2 ⟨by omega, by omega⟩ (Sigma.ext h2 HEq.rfl)).elim

open Classical in
include hφ hψ in
/-- **The recursion**: the sum over all graphs is the sum over the sets of legs in the component of
a chosen leg of the connected sum times the sum for the other legs. -/
theorem allSeries_eq_sum (i : L) (w : L → α) :
    allSeries φ ψ ε w = ∑ U : Finset L, if hi : i ∈ U then
      connectedSeries φ ψ ε (⟨i, hi⟩ : ↥U) (fun x => w x.1) *
        allSeries φ ψ ε (fun x : ↥Uᶜ => w x.1) else 0 := by
  ext e
  simp only [allSeries, PowerSeries.coeff_mk, allCoeff_eq_sum φ ψ ε i w, map_sum]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun U _ => ?_
  by_cases hi : i ∈ U
  swap
  · simp [hi]
  simp only [dif_pos hi, PowerSeries.coeff_mul, connectedSeries, PowerSeries.coeff_mk]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun p hp => ?_
  have hU : Fintype.card ↥U + Fintype.card ↥Uᶜ = Fintype.card L := by
    simp only [Fintype.card_coe, card_add_card_compl]
  rw [mem_antidiagonal] at hp
  refine (sum_congr rfl fun a _ => sum_comm).trans ?_
  rw [sum_antidiagonal_eq (m := Fintype.card ↥U + p.1) (n := Fintype.card ↥Uᶜ + p.2) (by omega)
    (fun j k => ∑ b ∈ range (e + 1), ∑ r ∈ antidiagonal b,
      connectedCoeff φ ψ ε (⟨i, hi⟩ : ↥U) (fun x => w x.1) p.1 j r.1 *
        allCoeff φ ψ ε (fun x : ↥Uᶜ => w x.1) p.2 k r.2)
    (fun j k h => sum_eq_zero fun b _ => sum_eq_zero fun r _ => by
      rw [connectedCoeff_eq_zero ε hφ hψ _ _ (.inl h), zero_mul])
    (fun j k h => sum_eq_zero fun b _ => sum_eq_zero fun r _ => by
      rw [allCoeff_eq_zero ε hφ hψ _ (.inl h), mul_zero]), sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [sum_antidiagonal_eq hp
    (fun r r' => connectedCoeff φ ψ ε (⟨i, hi⟩ : ↥U) (fun x => w x.1) p.1 j r *
      allCoeff φ ψ ε (fun x : ↥Uᶜ => w x.1) p.2 k r')
    (fun r r' h => by rw [connectedCoeff_eq_zero ε hφ hψ _ _ (.inr h), zero_mul])
    (fun r r' h => by rw [allCoeff_eq_zero ε hφ hψ _ (.inr h), mul_zero]), sum_mul_sum]

end Vanishing

end BipartiteGraphSum
