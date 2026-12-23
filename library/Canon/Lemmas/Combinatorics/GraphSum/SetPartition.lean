/-
Sums over the ways of gathering labelled flags into unordered vertices.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sums over gatherings of flags into vertices

Flags carry values in a type `A` and a vertex has a weight `φ`, a function of the multiset of the
values of its flags.  The sum over all ways of gathering the flags into unordered vertices, which
is the sum over maps to `a` numbered vertices divided by `a!`, is the disconnected amplitude
whose connected one is `φ`.

When the flags are grouped into edges, a gathering is a graph, and the component of an edge and
the rest are again graphs: this is the exponential formula marked at an edge.

## Main definitions

* `GraphSum.setPartitionSum`: the sum over all gatherings.
* `GraphSum.connectedSum`: the sum over those that are connected graphs.

## Main results

* `GraphSum.setPartitionSum_eq_sum_connectedSum`: the recursion at an edge.
* `GraphSum.setPartitionSum_eq_sum`: the recursion at a flag.
-/

noncomputable section

open Finset

namespace GraphSum

variable {R : Type*} [CommRing R] {A : Type*}

/-- The values of the flags at a vertex. -/
def valuesAt {H V : Type*} [Fintype H] (w : H → A) (f : H → V) (v : V) : Multiset A :=
  letI := Classical.decEq V
  (univ.filter fun h => f h = v).val.map w

/-- The product of the weights of the vertices. -/
def weight {H V : Type*} [Fintype H] [Fintype V] (φ : Multiset A → R) (w : H → A) (f : H → V) : R :=
  ∏ v, φ (valuesAt w f v)

/-- The sum of the weights over the maps of flags to vertices. -/
def labelledSum (H V : Type*) [Fintype H] [Fintype V] (φ : Multiset A → R) (w : H → A) : R :=
  letI := Classical.decEq H
  ∑ f : H → V, weight φ w f

variable [Algebra ℚ R]

/-- The inverse of a factorial. -/
def invFactorial (a : ℕ) : R :=
  algebraMap ℚ R (a.factorial : ℚ)⁻¹

/-- **The sum over all gatherings of flags into unordered vertices.** -/
def setPartitionSum {H : Type*} [Fintype H] (φ : Multiset A → R) (w : H → A) : R :=
  ∑ a ∈ range (Fintype.card H + 1), invFactorial a * labelledSum H (Fin a) φ w

section Connected

variable {E B : Type*}

/-- A set of vertices is closed when every edge has all or none of its flags there. -/
def IsClosedSet {V : Type*} (f : E → B → V) (S : Set V) : Prop :=
  ∀ e b c, f e b ∈ S → f e c ∈ S

/-- The graph is connected and all its vertices are in the component of the edge `i`. -/
def IsConnectedFrom {V : Type*} (f : E → B → V) (i : E) : Prop :=
  ∀ S, IsClosedSet f S → (∀ b, f i b ∈ S) → S = Set.univ

/-- The vertices of the component of the edge `i`. -/
def component {V : Type*} (f : E → B → V) (i : E) : Set V :=
  {v | ∀ S, IsClosedSet f S → (∀ b, f i b ∈ S) → v ∈ S}

variable [Fintype E] [Fintype B]

open Classical in
/-- The sum of the weights over connected graphs on given labels. -/
def labelledConnectedSum (V : Type*) [Fintype V] (φ : Multiset A → R) (i : E) (w : E → B → A) : R :=
  ∑ f : E → B → V with IsConnectedFrom f i,
    weight φ (fun h : E × B => w h.1 h.2) fun h => f h.1 h.2

/-- **The sum over connected graphs**, with unordered vertices. -/
def connectedSum (φ : Multiset A → R) (i : E) (w : E → B → A) : R :=
  ∑ a ∈ range (Fintype.card (E × B) + 1), invFactorial a * labelledConnectedSum (Fin a) φ i w

end Connected

/-! ### Relabelling -/

section Relabel

variable {H H' V V' : Type*} [Fintype H] [Fintype H'] [Fintype V] [Fintype V']

omit [Fintype V] [Fintype V'] in
/-- The values at a vertex do not depend on the labels. -/
theorem valuesAt_comp (x : H ≃ H') (v : V ≃ V') (w : H → A) (f : H → V) (p : V) :
    valuesAt (fun y => w (x.symm y)) (fun y => v (f (x.symm y))) (v p) = valuesAt w f p := by
  simp only [valuesAt]
  rw [show (fun y => w (x.symm y)) = w ∘ x.symm from rfl, ← Multiset.map_map,
    show (x.symm : H' → H) = x.symm.toEmbedding from rfl, ← Finset.map_val]
  exact congrArg _ (congrArg _ (Finset.ext fun y => by simp))

omit [Algebra ℚ R] in
/-- The weight does not depend on the labels. -/
theorem weight_comp (φ : Multiset A → R) (x : H ≃ H') (v : V ≃ V') (w : H → A) (f : H → V) :
    weight φ (fun y => w (x.symm y)) (fun y => v (f (x.symm y))) = weight φ w f := by
  simp only [weight]
  rw [← v.prod_comp]
  simp only [valuesAt_comp]

omit [Algebra ℚ R] in
/-- The sum over maps does not depend on the labels. -/
theorem labelledSum_congr (φ : Multiset A → R) (x : H ≃ H') (v : V ≃ V') (w : H' → A) :
    labelledSum H' V' φ w = labelledSum H V φ fun h => w (x h) := by
  classical
  rw [labelledSum, labelledSum]
  refine (Fintype.sum_equiv (x.arrowCongr v) _ _ fun f => ?_).symm
  rw [← weight_comp φ x v (fun h => w (x h)) f]
  simp [Equiv.arrowCongr, Function.comp_def]

/-- The sum over gatherings does not depend on the labels. -/
theorem setPartitionSum_congr (φ : Multiset A → R) (x : H ≃ H') (w : H' → A) :
    setPartitionSum φ w = setPartitionSum φ fun h => w (x h) := by
  simp only [setPartitionSum, Fintype.card_congr x, labelledSum_congr φ x (Equiv.refl _) w]

variable {E E' B : Type*} [Fintype E] [Fintype E'] [Fintype B]

omit [Algebra ℚ R] in
/-- The sum over connected graphs on given labels does not depend on the labels. -/
theorem labelledConnectedSum_congr (φ : Multiset A → R) (x : E ≃ E') (v : V ≃ V') (i : E)
    (w : E' → B → A) :
    labelledConnectedSum V' φ (x i) w = labelledConnectedSum V φ i fun e => w (x e) := by
  classical
  rw [labelledConnectedSum, labelledConnectedSum]
  refine (sum_equiv (x.arrowCongr ((Equiv.refl B).arrowCongr v)) (fun f => ?_) fun f _ => ?_).symm
  · rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, IsConnectedFrom, IsClosedSet]
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_def, id_eq,
      Equiv.symm_apply_apply]
    constructor <;> intro h S hc hi
    · exact Set.eq_univ_of_forall fun p => by
        simpa using Set.eq_univ_iff_forall.1 (h (v ⁻¹' S)
          (fun e b c hb => by simpa using hc (x e) b c (by simpa using hb)) hi) (v.symm p)
    · exact Set.eq_univ_of_forall fun p => by
        simpa using Set.eq_univ_iff_forall.1 (h (v.symm ⁻¹' S)
          (fun e b c hb => by simpa using hc (x.symm e) b c (by simpa using hb))
          (fun b => by simpa using hi b)) (v p)
  · rw [← weight_comp φ (x.prodCongr (Equiv.refl B)) v (fun h : E × B => w (x h.1) h.2)
      fun h => f h.1 h.2]
    simp [Equiv.arrowCongr, Function.comp_def]

/-- The sum over connected graphs does not depend on the labels. -/
theorem connectedSum_congr (φ : Multiset A → R) (x : E ≃ E') (i : E) (w : E' → B → A) :
    connectedSum φ (x i) w = connectedSum φ i fun e => w (x e) := by
  simp only [connectedSum, Fintype.card_congr (x.prodCongr (Equiv.refl B)),
    labelledConnectedSum_congr φ x (Equiv.refl _) i w]

end Relabel

/-! ### Vanishing -/

section Vanishing

variable {φ : Multiset A → R} (hφ : φ 0 = 0)
include hφ

omit [Algebra ℚ R] in
/-- With more vertices than flags some vertex is bare and the weight vanishes. -/
theorem weight_eq_zero {H V : Type*} [Fintype H] [Fintype V] (w : H → A) (f : H → V)
    (h : Fintype.card H < Fintype.card V) : weight φ w f = 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ∀ x, f x ≠ v := by
    by_contra hne
    push Not at hne
    exact absurd (Fintype.card_le_of_surjective _ hne) (by omega)
  refine prod_eq_zero (mem_univ v) ?_
  have he : valuesAt w f v = 0 := by
    simp only [valuesAt, Multiset.map_eq_zero, val_eq_zero, filter_eq_empty_iff]
    exact fun x _ => hv x
  rw [he, hφ]

/-- Any bound from the number of flags on gives the sum over gatherings. -/
theorem setPartitionSum_eq_sum_range {H : Type*} [Fintype H] (w : H → A) {N : ℕ}
    (hN : Fintype.card H ≤ N) :
    setPartitionSum φ w = ∑ a ∈ range (N + 1), invFactorial a * labelledSum H (Fin a) φ w := by
  classical
  refine sum_subset (range_mono (by omega)) fun a _ ha => ?_
  rw [mem_range, not_lt] at ha
  rw [labelledSum, sum_eq_zero fun f _ => weight_eq_zero hφ w f (by rw [Fintype.card_fin]; omega),
    mul_zero]

/-- Any bound from the number of flags on gives the sum over connected graphs. -/
theorem connectedSum_eq_sum_range {E B : Type*} [Fintype E] [Fintype B] (i : E) (w : E → B → A)
    {N : ℕ} (hN : Fintype.card (E × B) ≤ N) :
    connectedSum φ i w =
      ∑ a ∈ range (N + 1), invFactorial a * labelledConnectedSum (Fin a) φ i w := by
  classical
  refine sum_subset (range_mono (by omega)) fun a _ ha => ?_
  rw [mem_range, not_lt] at ha
  rw [labelledConnectedSum, sum_eq_zero fun f _ =>
    weight_eq_zero hφ _ _ (by rw [Fintype.card_fin]; omega), mul_zero]

end Vanishing

/-- No flags, one gathering. -/
theorem setPartitionSum_empty (φ : Multiset A → R) {H : Type*} [Fintype H] [IsEmpty H]
    (w : H → A) : setPartitionSum φ w = 1 := by
  simp [setPartitionSum, invFactorial, labelledSum, weight, Fintype.card_eq_zero]

/-! ### The component of an edge -/

section Split

variable {E B V : Type*} [Fintype E] [Fintype B] [Fintype V]
variable [DecidableEq E] [DecidableEq B] [DecidableEq V]

/-- Edges and vertices that no edge leaves, as a condition on a graph. -/
def IsSplitAt (f : E → B → V) (s : Finset E × Finset V) : Prop :=
  ∀ e b, e ∈ s.1 ↔ f e b ∈ s.2

/-- The graph on a selection glued with the graph on the complement. -/
def glue (s : Finset E × Finset V) (f₁ : ↥s.1 → B → ↥s.2) (f₂ : ↥s.1ᶜ → B → ↥s.2ᶜ) : E → B → V :=
  fun e b => if h : e ∈ s.1 then (f₁ ⟨e, h⟩ b : V) else (f₂ ⟨e, mem_compl.2 h⟩ b : V)

variable (s : Finset E × Finset V) (f₁ : ↥s.1 → B → ↥s.2) (f₂ : ↥s.1ᶜ → B → ↥s.2ᶜ)

omit [Fintype B] [DecidableEq B] in
/-- A glued graph splits. -/
theorem isSplitAt_glue : IsSplitAt (glue s f₁ f₂) s := fun e b => by
  simp only [glue]
  split_ifs with h
  · exact iff_of_true h (f₁ _ b).2
  · exact iff_of_false h (mem_compl.1 (f₂ _ b).2)

omit [Fintype B] [DecidableEq B] in
/-- Gluing is injective. -/
theorem glue_injective :
    Function.Injective fun p : (↥s.1 → B → ↥s.2) × (↥s.1ᶜ → B → ↥s.2ᶜ) => glue s p.1 p.2 := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  refine Prod.ext (funext₂ fun e b => Subtype.ext ?_) (funext₂ fun e b => Subtype.ext ?_)
  · simpa [glue, e.2] using congrFun₂ h e b
  · simpa [glue, mem_compl.1 e.2] using congrFun₂ h e b

omit [Fintype B] [DecidableEq B] in
/-- A graph that splits is glued. -/
theorem exists_glue_eq {f : E → B → V} (h : IsSplitAt f s) : ∃ f₁ f₂, glue s f₁ f₂ = f :=
  ⟨fun e b => ⟨f e b, (h e b).1 e.2⟩,
    fun e b => ⟨f e b, mem_compl.2 (mt (h e b).2 (mem_compl.1 e.2))⟩,
    funext₂ fun e b => by simp only [glue]; split_ifs <;> rfl⟩

omit [Fintype B] [DecidableEq B] in
/-- The component of a glued graph is the selection exactly when that part is connected. -/
theorem component_glue_eq_iff {i : E} (hi : i ∈ s.1) :
    component (glue s f₁ f₂) i = s.2 ↔ IsConnectedFrom f₁ ⟨i, hi⟩ := by
  have hs := isSplitAt_glue s f₁ f₂
  have hleg : ∀ b, glue s f₁ f₂ i b = f₁ ⟨i, hi⟩ b := fun b => by simp [glue, hi]
  constructor
  · intro hA S hc hm
    refine Set.eq_univ_of_forall fun v => ?_
    have hv : (v : V) ∈ component (glue s f₁ f₂) i := by rw [hA]; exact v.2
    refine (hv {p | ∃ h : p ∈ s.2, ⟨p, h⟩ ∈ S} (fun e b c hb => ?_)
      fun b => ⟨(hs i b).1 hi, by simpa [hleg] using hm b⟩).2
    obtain ⟨hb', hbS⟩ := hb
    have he : e ∈ s.1 := (hs e b).2 hb'
    refine ⟨(hs e c).1 he, ?_⟩
    simpa [glue, he] using hc ⟨e, he⟩ b c (by simpa [glue, he] using hbS)
  · intro h
    refine Set.Subset.antisymm
      (fun v hv => hv _ (fun e b c hb => (hs e c).1 ((hs e b).2 hb)) fun b => (hs i b).1 hi)
      fun v hv S hc hm => ?_
    have hu := h {p | (p : V) ∈ S} (fun e b c hb => by
        simpa [glue, e.2] using hc e.1 b c (by simpa [glue, e.2] using hb))
      (fun b => by simpa [hleg] using hm b)
    exact Set.eq_univ_iff_forall.1 hu ⟨v, hv⟩

omit [Algebra ℚ R] [DecidableEq B] in
/-- The weight of a glued graph is the product. -/
theorem weight_glue (φ : Multiset A → R) (w : E → B → A) :
    weight φ (fun h : E × B => w h.1 h.2) (fun h => glue s f₁ f₂ h.1 h.2) =
      weight φ (fun h : ↥s.1 × B => w h.1 h.2) (fun h => f₁ h.1 h.2) *
        weight φ (fun h : ↥s.1ᶜ × B => w h.1 h.2) (fun h => f₂ h.1 h.2) := by
  have key : ∀ (t : Finset E) (T : Finset V) (g : ↥t → B → ↥T),
      (∀ e b, glue s f₁ f₂ e b ∈ T → e ∈ t) →
      (∀ (e : ↥t) b, glue s f₁ f₂ e b = g e b) → ∀ v : ↥T,
      valuesAt (fun h : E × B => w h.1 h.2) (fun h => glue s f₁ f₂ h.1 h.2) v =
        valuesAt (fun h : ↥t × B => w h.1 h.2) (fun h => g h.1 h.2) v := by
    intro t T g hmem hval v
    simp only [valuesAt]
    let j : ↥t × B ↪ E × B := (Function.Embedding.subtype (· ∈ t)).prodMap (.refl B)
    rw [show (fun h : ↥t × B => w h.1 h.2) = (fun h : E × B => w h.1 h.2) ∘ j from rfl,
      ← Multiset.map_map, ← Finset.map_val]
    refine congrArg _ (congrArg _ (Finset.ext fun h => ?_))
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro e
      have hm := hmem h.1 h.2 (e ▸ v.2)
      exact ⟨(⟨h.1, hm⟩, h.2), Subtype.ext ((hval ⟨h.1, hm⟩ h.2).symm.trans e), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hval y.1 y.2).trans (congrArg Subtype.val hy)
  have hs := isSplitAt_glue s f₁ f₂
  rw [weight, weight, weight, ← prod_mul_prod_compl s.2, ← prod_coe_sort s.2,
    ← prod_coe_sort s.2ᶜ]
  refine congrArg₂ _ (prod_congr rfl fun v _ => congrArg φ ?_)
    (prod_congr rfl fun v _ => congrArg φ ?_)
  · exact key s.1 s.2 f₁ (fun e b => (hs e b).2) (fun e b => by simp [glue, e.2]) v
  · exact key s.1ᶜ s.2ᶜ f₂ (fun e b hb => mem_compl.2 fun he => mem_compl.1 hb ((hs e b).1 he))
      (fun e b => by simp [glue, mem_compl.1 e.2]) v

open Classical in
/-- The component of an edge, as a selection. -/
def componentSelection (f : E → B → V) (i : E) : Finset E × Finset V :=
  (univ.filter fun e => ∀ b, f e b ∈ component f i, univ.filter (· ∈ component f i))

omit [DecidableEq E] [DecidableEq B] [DecidableEq V] in
/-- The component splits. -/
theorem isSplitAt_componentSelection (f : E → B → V) (i : E) :
    IsSplitAt f (componentSelection f i) := fun e b => by
  simp only [componentSelection, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h b, fun h c S hc hi => hc e b c (h S hc hi)⟩

omit [DecidableEq B] in
/-- The glued graphs with a given component. -/
theorem componentSelection_glue [Nonempty B] {i : E} (hi : i ∈ s.1) :
    componentSelection (glue s f₁ f₂) i = s ↔ IsConnectedFrom f₁ ⟨i, hi⟩ := by
  rw [← component_glue_eq_iff s f₁ f₂ hi]
  have hs := isSplitAt_glue s f₁ f₂
  constructor
  · intro h
    have hA : (componentSelection (glue s f₁ f₂) i).2 = s.2 := by rw [h]
    rw [← hA]
    ext
    simp [componentSelection]
  · intro hA
    refine Prod.ext (Finset.ext fun e => ?_) (Finset.ext fun v => ?_)
    · obtain ⟨b⟩ := ‹Nonempty B›
      simp only [componentSelection, mem_filter, mem_univ, true_and, hA, mem_coe]
      exact ⟨fun h => (hs e b).2 (h b), fun h c => (hs e c).1 h⟩
    · simp [componentSelection, hA]

omit [Algebra ℚ R] in
open Classical in
/-- The decomposition at the component of an edge, on given labels. -/
theorem sum_weight_eq_sum_split [Nonempty B] (φ : Multiset A → R) (i : E) (w : E → B → A) :
    labelledSum (E × B) V φ (fun h => w h.1 h.2) =
      ∑ s : Finset E × Finset V, if hi : i ∈ s.1 then
        labelledConnectedSum ↥s.2 φ (⟨i, hi⟩ : ↥s.1) (fun e => w e.1) *
          labelledSum (↥s.1ᶜ × B) ↥s.2ᶜ φ (fun h => w h.1 h.2)
      else 0 := by
  rw [labelledSum]
  let := Classical.decEq (E × B)
  refine (Fintype.sum_equiv (Equiv.curry E B V) _
    (fun f => weight φ (fun h : E × B => w h.1 h.2) fun h => f h.1 h.2) fun f => rfl).trans ?_
  refine (Fintype.sum_fiberwise (fun f => componentSelection f i) _).symm.trans ?_
  refine Fintype.sum_congr _ _ fun s => ?_
  split_ifs with hi
  · rw [labelledConnectedSum, labelledSum]
    let := Classical.decEq (↥s.1ᶜ × B)
    refine Eq.trans ?_ (congrArg _ (Fintype.sum_equiv (Equiv.curry ↥s.1ᶜ B ↥s.2ᶜ) _
      (fun f => weight φ (fun h : ↥s.1ᶜ × B => w h.1 h.2) fun h => f h.1 h.2) fun f => rfl).symm)
    rw [sum_mul_sum, ← sum_product']
    refine (sum_bij (fun p hp => ⟨glue s p.1 p.2,
        (componentSelection_glue s p.1 p.2 hi).2 (mem_filter.1 (mem_product.1 hp).1).2⟩)
      (fun p _ => mem_univ _) (fun p _ q _ h => glue_injective s (congrArg Subtype.val h))
      (fun f _ => ?_) fun p _ => (weight_glue s p.1 p.2 φ w).symm).symm
    have hsplit := isSplitAt_componentSelection f.1 i
    rw [f.2] at hsplit
    obtain ⟨f₁, f₂, hf⟩ := exists_glue_eq s hsplit
    have hc := f.2
    rw [← hf, componentSelection_glue s f₁ f₂ hi] at hc
    exact ⟨(f₁, f₂), mem_product.2 ⟨mem_filter.2 ⟨@mem_univ _ (_) _, hc⟩, @mem_univ _ (_) _⟩,
      Subtype.ext hf⟩
  · refine sum_eq_zero fun f _ => absurd ?_ hi
    rw [← f.2]
    simp only [componentSelection, mem_filter, mem_univ, true_and]
    exact fun b S _ hm => hm b

end Split

/-! ### The recursions -/

/-- A sum over finite sets as a sum over their sizes, with the factorial taken out. -/
theorem sum_finset_eq_sum_antidiagonal (n : ℕ) (F : ℕ → ℕ → R) :
    invFactorial n * ∑ s : Finset (Fin n), F s.card sᶜ.card =
      ∑ p ∈ antidiagonal n, invFactorial p.1 * invFactorial p.2 * F p.1 p.2 := by
  simp only [card_compl, Fintype.card_fin, invFactorial]
  rw [← powerset_univ, sum_powerset_apply_card (fun k => F k (n - k)), card_univ, Fintype.card_fin,
    mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => algebraMap ℚ R (j.factorial : ℚ)⁻¹ * algebraMap ℚ R (k.factorial : ℚ)⁻¹ * F j k)]
  refine sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul,
    Nat.cast_choose ℚ (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  congr 2
  field_simp

open Classical in
/-- **The exponential formula at an edge**: all graphs are a component and all graphs on the other
edges. -/
theorem setPartitionSum_eq_sum_connectedSum {E B : Type*} [Fintype E] [Fintype B] [Nonempty B]
    {φ : Multiset A → R} (hφ : φ 0 = 0) (i : E) (w : E → B → A) :
    setPartitionSum φ (fun h : E × B => w h.1 h.2) =
      ∑ U : Finset E, if hi : i ∈ U then
        connectedSum φ (⟨i, hi⟩ : ↥U) (fun e => w e.1) *
          setPartitionSum φ (fun h : ↥Uᶜ × B => w h.1 h.2)
      else 0 := by
  set N := Fintype.card (E × B) with hN
  have hU : ∀ U : Finset E, Fintype.card (↥U × B) + Fintype.card (↥Uᶜ × B) = N := fun U => by
    simp only [hN, Fintype.card_prod, Fintype.card_coe, ← add_mul, card_add_card_compl]
  have step : ∀ a, invFactorial a * labelledSum (E × B) (Fin a) φ (fun h => w h.1 h.2) =
      ∑ U : Finset E, if hi : i ∈ U then ∑ p ∈ antidiagonal a,
        (invFactorial p.1 * labelledConnectedSum (Fin p.1) φ (⟨i, hi⟩ : ↥U) (fun e => w e.1)) *
          (invFactorial p.2 * labelledSum (↥Uᶜ × B) (Fin p.2) φ (fun h => w h.1 h.2))
      else 0 := fun a => by
    rw [sum_weight_eq_sum_split φ i w, Fintype.sum_prod_type, mul_sum]
    refine Fintype.sum_congr _ _ fun U => ?_
    by_cases hi : i ∈ U
    swap
    · simp [hi]
    simp only [dif_pos hi]
    have key : ∀ sV : Finset (Fin a),
        labelledConnectedSum ↥sV φ (⟨i, hi⟩ : ↥U) (fun e => w e.1) *
            labelledSum (↥Uᶜ × B) ↥sVᶜ φ (fun h => w h.1 h.2) =
          labelledConnectedSum (Fin sV.card) φ (⟨i, hi⟩ : ↥U) (fun e => w e.1) *
            labelledSum (↥Uᶜ × B) (Fin sVᶜ.card) φ (fun h => w h.1 h.2) := fun sV => by
      have h1 := labelledConnectedSum_congr φ (Equiv.refl ↥U) sV.equivFin.symm ⟨i, hi⟩
        fun e : ↥U => w e.1
      have h2 := labelledSum_congr φ (Equiv.refl (↥Uᶜ × B)) sVᶜ.equivFin.symm
        fun h : ↥Uᶜ × B => w h.1 h.2
      simp only [Equiv.refl_apply] at h1 h2
      rw [h1, h2]
    rw [sum_congr rfl fun sV _ => key sV]
    refine (sum_finset_eq_sum_antidiagonal a fun j k =>
      labelledConnectedSum (Fin j) φ (⟨i, hi⟩ : ↥U) (fun e => w e.1) *
        labelledSum (↥Uᶜ × B) (Fin k) φ (fun h => w h.1 h.2)).trans ?_
    exact sum_congr rfl fun p _ => by ring
  rw [setPartitionSum_eq_sum_range hφ _ le_rfl, sum_congr rfl fun a _ => step a, sum_comm]
  refine Fintype.sum_congr _ _ fun U => ?_
  by_cases hi : i ∈ U
  swap
  · simp [hi]
  simp only [dif_pos hi, connectedSum, setPartitionSum]
  rw [sum_mul_sum, ← sum_product', sum_sigma']
  refine (sum_subset_zero_on_sdiff (s₁ := ((range (Fintype.card (↥U × B) + 1)) ×ˢ
    range (Fintype.card (↥Uᶜ × B) + 1)).image fun p => (⟨p.1 + p.2, p⟩ : Σ _ : ℕ, ℕ × ℕ))
    ?_ ?_ fun _ _ => rfl).symm.trans
    (sum_image fun p _ q _ h => by simpa using congrArg Sigma.snd h)
  · intro x hx
    simp only [mem_image, mem_product, mem_range] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have := hU U
    simp only [mem_sigma, mem_range, mem_antidiagonal, and_true]
    omega
  · intro x hx
    simp only [mem_sdiff, mem_sigma, mem_range, mem_antidiagonal, mem_image, mem_product,
      not_exists, not_and] at hx
    obtain ⟨⟨-, h2⟩, h3⟩ := hx
    by_cases hj : Fintype.card (↥U × B) < x.2.1
    · rw [labelledConnectedSum, sum_eq_zero fun f _ => weight_eq_zero hφ _ _
        (by rwa [Fintype.card_fin]), mul_zero, zero_mul]
    · by_cases hk : Fintype.card (↥Uᶜ × B) < x.2.2
      · rw [labelledSum, sum_eq_zero fun f _ => weight_eq_zero hφ _ _
          (by rwa [Fintype.card_fin]), mul_zero, mul_zero]
      · exact (h3 x.2 ⟨by omega, by omega⟩ (Sigma.ext h2 HEq.rfl)).elim

/-- With one flag an edge, a connected graph has one vertex. -/
theorem connectedSum_unit {H : Type*} [Fintype H] (φ : Multiset A → R) (i : H) (w : H → A) :
    connectedSum φ i (fun h (_ : Unit) => w h) = φ (univ.val.map w) := by
  classical
  have hcard : 1 ∈ range (Fintype.card (H × Unit) + 1) := by
    have := Fintype.card_pos (α := H × Unit) (h := ⟨(i, ())⟩)
    rw [mem_range]
    omega
  have honly : ∀ (a : ℕ) (f : H → Unit → Fin a), IsConnectedFrom f i → ∀ v, v = f i () :=
    fun a f hf v => by
      have := hf {f i ()} (fun _ _ _ h => h) (fun _ => rfl)
      exact (Set.eq_univ_iff_forall.1 this v : v ∈ ({f i ()} : Set (Fin a)))
  rw [connectedSum, sum_eq_single_of_mem 1 hcard]
  · have huniv : ∀ f : H → Unit → Fin 1, IsConnectedFrom f i := fun f S _ hS =>
      Set.eq_univ_of_forall fun v => by rw [Subsingleton.elim v (f i ())]; exact hS ()
    rw [invFactorial, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
      labelledConnectedSum, sum_eq_single_of_mem (fun _ _ => (0 : Fin 1))
        (mem_filter.2 ⟨@mem_univ _ (_) _, huniv _⟩)
        fun f _ hf => absurd (funext₂ fun _ _ => Subsingleton.elim _ _) hf]
    simp only [weight, Fin.prod_univ_one, valuesAt, filter_true]
    refine congrArg φ ?_
    rw [show (fun h : H × Unit => w h.1) = w ∘ (Equiv.prodPUnit H) from rfl, ← Multiset.map_map,
      show (Equiv.prodPUnit H : H × Unit → H) = (Equiv.prodPUnit H).toEmbedding from rfl,
      ← Finset.map_val, Finset.map_univ_equiv]
  · intro a _ ha
    rw [labelledConnectedSum, sum_eq_zero fun f hf => ?_, mul_zero]
    exfalso
    have hf := honly a f (mem_filter.1 hf).2
    refine ha (le_antisymm ?_ (Nat.pos_of_ne_zero fun h0 => ?_))
    · simpa using Fintype.card_le_one_iff.2 fun p q => (hf p).trans (hf q).symm
    · exact (h0 ▸ f i () : Fin 0).elim0

open Classical in
/-- **The recursion at a flag**: all gatherings are the vertex of a flag and the gatherings of the
other flags. -/
theorem setPartitionSum_eq_sum {H : Type*} [Fintype H] {φ : Multiset A → R} (hφ : φ 0 = 0) (i : H)
    (w : H → A) :
    setPartitionSum φ w = ∑ U : Finset H, if i ∈ U then
      φ (U.val.map w) * setPartitionSum φ (fun h : ↥Uᶜ => w h) else 0 := by
  rw [setPartitionSum_congr φ (Equiv.prodPUnit H) w]
  refine (setPartitionSum_eq_sum_connectedSum hφ i fun h (_ : Unit) => w h).trans ?_
  refine Fintype.sum_congr _ _ fun U => ?_
  by_cases hi : i ∈ U
  · rw [dif_pos hi, if_pos hi, connectedSum_unit φ (⟨i, hi⟩ : ↥U) fun h => w h.1,
      setPartitionSum_congr φ (Equiv.prodPUnit ↥Uᶜ) fun h => w h.1]
    refine congrArg₂ (· * ·) (congrArg φ ?_) rfl
    rw [univ_eq_attach, attach_val]
    exact Multiset.attach_map_val' U.val w
  · rw [dif_neg hi, if_neg hi]

end GraphSum
