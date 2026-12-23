/-
The matrices of the deformed topological field theory of circles.
-/
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Mathlib.Tactic.LinearCombination

/-!
# The matrices of the deformed field theory

Fix a commutative ring `R` and an element `c`.  On `A = R[X]/(X²)` with counit `1 ↦ -c`,
`X ↦ 1`, the handle is multiplication by `2X`, and a connected surface of genus `g` with `b`
outgoing circles has, between two states with `m` marked circles, the coefficient `2 ^ g` when
`g + m = 1`, `(b - 1) c` when `g + m = 0`, and `0` otherwise.  These factors are multiplicative
under gluing: the number `g + b - 1` is additive over the pieces of a glued component.

## Main definitions and results

* `BarNatan.Cobordism.deformedEntry`: the matrix entry of a surface between collections of
  circles.
* `BarNatan.Cobordism.deformedEntry_comp`, `BarNatan.Cobordism.deformedEntry_id`: functoriality.
-/

namespace BarNatan

open Finset

/-- A sum over the subsets of a disjoint union is a double sum. -/
theorem sum_powerset_union_of_disjoint {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {s t : Finset α} (h : Disjoint s t) (f : Finset α → M) :
    ∑ Z ∈ (s ∪ t).powerset, f Z = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, f (a ∪ b) := by
  induction t using Finset.induction_on generalizing f with
  | empty => simp
  | insert e t he ih =>
    rw [disjoint_insert_right] at h
    rw [union_insert, sum_powerset_insert (by simp [he, h.1]), ih h.2, ih h.2, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_powerset_insert he]
    congr 1
    exact sum_congr rfl fun b _ => by rw [union_insert]

/-- A sum over subsets of a product over fibres is a product over fibres of sums. -/
theorem sum_powerset_prod_fiber {V Λ R : Type*} [DecidableEq V] [DecidableEq Λ] [CommRing R]
    (κ : V → Λ) (f : Λ → Finset V → R) (L : Finset Λ) :
    ∀ 𝒱 : Finset V, (∀ x ∈ 𝒱, κ x ∈ L) →
      ∑ Z ∈ 𝒱.powerset, ∏ l ∈ L, f l (Z.filter fun x => κ x = l) =
        ∏ l ∈ L, ∑ Z ∈ (𝒱.filter fun x => κ x = l).powerset, f l Z := by
  induction L using Finset.induction_on with
  | empty =>
    intro 𝒱 h
    have : 𝒱 = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using h x hx
    simp [this]
  | insert l L hl ih =>
    intro 𝒱 h
    have hd : Disjoint (𝒱.filter fun x => κ x = l) (𝒱.filter fun x => ¬ κ x = l) :=
      disjoint_filter_filter_not _ _ _
    have hin : ∀ x ∈ 𝒱.filter (fun x => ¬ κ x = l), κ x ∈ L := fun x hx => by
      rw [mem_filter] at hx
      exact (mem_insert.1 (h x hx.1)).resolve_left hx.2
    conv_lhs => rw [← filter_union_filter_not_eq (fun x => κ x = l) 𝒱]
    rw [sum_powerset_union_of_disjoint hd, prod_insert hl, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_powerset] at ha
    have key : ∀ b ∈ (𝒱.filter fun x => ¬ κ x = l).powerset,
        ∏ i ∈ insert l L, f i ((a ∪ b).filter fun x => κ x = i) =
          f l a * ∏ i ∈ L, f i (b.filter fun x => κ x = i) := by
      intro b hb
      rw [mem_powerset] at hb
      rw [prod_insert hl]
      congr 1
      · rw [filter_union, filter_true_of_mem fun x hx => (mem_filter.1 (ha hx)).2,
          filter_false_of_mem fun x hx => (mem_filter.1 (hb hx)).2, union_empty]
      · refine prod_congr rfl fun i hi => ?_
        have hil : i ≠ l := fun e => hl (e ▸ hi)
        rw [filter_union, filter_false_of_mem (s := a) fun x hx e =>
          hil (e.symm.trans (mem_filter.1 (ha hx)).2), empty_union]
    rw [sum_congr rfl key, ← mul_sum, ih _ hin]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hil : i ≠ l := fun e => hl (e ▸ hi)
    rw [filter_filter]
    congr 2
    exact filter_congr fun x _ => ⟨fun e => e.2, fun e => ⟨fun e' => hil (e.symm.trans e'), e⟩⟩

section Weighted

variable {V ι Λ R : Type*} [DecidableEq V] [DecidableEq ι] [DecidableEq Λ] [CommRing R]

/-- The value of a vertex that carries the number `N` and receives a given load: `1` for one
mark, `N` for none and `0` for more. -/
def loadValue (N : R) (load : ℕ) : R :=
  if load = 1 then 1 else if load = 0 then N else 0

omit [DecidableEq V] in
/-- A sum, over the subsets of a set of vertices, of the products of their numbers, restricted to
those subsets that complete `w` marks to exactly one. -/
theorem sum_powerset_loadValue (K : Finset V) (N : V → R) (w γ : ℕ) :
    ∑ Z ∈ K.powerset, (∏ x ∈ Z, N x) * (if w + Z.card + γ = 1 then (2 : R) ^ γ else 0) =
      if w + γ = 1 then (2 : R) ^ γ else if w + γ = 0 then ∑ x ∈ K, N x else 0 := by
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  by_cases h1 : w + γ = 1
  · have h : (K.powerset.filter fun Z => w + Z.card + γ = 1) = {∅} := by
      ext Z
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        exact card_eq_zero.1 (by omega)
      · rintro rfl
        exact ⟨empty_subset _, by simpa using h1⟩
    rw [if_pos h1, h, sum_singleton, prod_empty, one_mul]
  · by_cases h0 : w + γ = 0
    · have hγ : γ = 0 := by omega
      have h : (K.powerset.filter fun Z => w + Z.card + γ = 1) = K.powersetCard 1 := by
        ext Z
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
      rw [if_neg h1, if_pos h0, h, powersetCard_one, sum_map, hγ]
      simp
    · have h : (K.powerset.filter fun Z => w + Z.card + γ = 1) = ∅ :=
        filter_eq_empty_iff.2 fun Z _ => by omega
      rw [if_neg h1, if_neg h0, h, sum_empty]

/-- **Counting marked orientations with numbers at the vertices.**  The sum over the orientations
of the products of the values of the vertices is a product over the components: a component with
first Betti number `γ` and `W` marks gives `2 ^ γ` if `W + γ = 1`, the sum of the numbers of its
vertices if `W + γ = 0`, and `0` otherwise. -/
theorem sum_loadValue_eq (κ : V → Λ) (E : Finset ι) (𝒱 : Finset V) (a b : ι → V) (γ : Λ → ℕ)
    (hW : ∀ W : V → ℕ, markSum 𝒱 a b W E =
      ∏ l ∈ 𝒱.image κ, if (∑ x ∈ 𝒱 with κ x = l, W x) + γ l = 1 then 2 ^ γ l else 0)
    (W : V → ℕ) (N : V → R) :
    ∑ S ∈ E.powerset, ∏ x ∈ 𝒱, loadValue (N x) (markLoad a b W E S x) =
      ∏ l ∈ 𝒱.image κ,
        if (∑ x ∈ 𝒱 with κ x = l, W x) + γ l = 1 then (2 : R) ^ γ l
        else if (∑ x ∈ 𝒱 with κ x = l, W x) + γ l = 0 then ∑ x ∈ 𝒱 with κ x = l, N x else 0 := by
  have expand : ∀ S, ∏ x ∈ 𝒱, loadValue (N x) (markLoad a b W E S x) =
      ∑ Z ∈ 𝒱.powerset, (∏ x ∈ Z, N x) * ((∏ x ∈ 𝒱,
        if markLoad a b (fun x => W x + if x ∈ Z then 1 else 0) E S x = 1 then 1 else 0 : ℕ) :
          R) := by
    intro S
    have hp : ∀ x, loadValue (N x) (markLoad a b W E S x) =
        (if markLoad a b W E S x = 0 then N x else 0) +
          (if markLoad a b W E S x = 1 then 1 else 0) := by
      intro x
      unfold loadValue
      split_ifs with h h' <;> simp_all
    simp only [hp]
    rw [prod_add]
    refine sum_congr rfl fun Z hZ => ?_
    rw [mem_powerset] at hZ
    rw [Nat.cast_prod, ← prod_sdiff (f := fun x => ((if markLoad a b
      (fun x => W x + if x ∈ Z then 1 else 0) E S x = 1 then 1 else 0 : ℕ) : R)) hZ,
      mul_comm (∏ x ∈ 𝒱 \ Z, _), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun x hx => ?_
      rw [markLoad_add, if_pos hx]
      by_cases h : markLoad a b W E S x = 0 <;> simp [h]
    · refine prod_congr rfl fun x hx => ?_
      rw [markLoad_add, if_neg (mem_sdiff.1 hx).2, add_zero, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
  rw [sum_congr rfl fun S _ => expand S, sum_comm]
  simp only [← mul_sum, ← Nat.cast_sum]
  have hmark : ∀ Z : Finset V, Z ∈ 𝒱.powerset →
      (∏ x ∈ Z, N x) * ((∑ S ∈ E.powerset, ∏ x ∈ 𝒱,
        if markLoad a b (fun x => W x + if x ∈ Z then 1 else 0) E S x = 1 then 1 else 0 : ℕ) : R) =
      ∏ l ∈ 𝒱.image κ, ((∏ x ∈ Z.filter (fun x => κ x = l), N x) *
        (if (∑ x ∈ 𝒱 with κ x = l, W x) + (Z.filter fun x => κ x = l).card + γ l = 1
          then (2 : R) ^ γ l else 0)) := by
    intro Z hZ
    rw [mem_powerset] at hZ
    have hW' := hW (fun x => W x + if x ∈ Z then 1 else 0)
    rw [markSum] at hW'
    rw [hW', Nat.cast_prod, prod_mul_distrib,
      prod_fiberwise_of_maps_to (fun x hx => mem_image_of_mem κ (hZ hx))]
    congr 1
    refine prod_congr rfl fun l _ => ?_
    have hc : ∑ x ∈ 𝒱 with κ x = l, (W x + if x ∈ Z then 1 else 0) =
        (∑ x ∈ 𝒱 with κ x = l, W x) + (Z.filter fun x => κ x = l).card := by
      rw [sum_add_distrib, sum_boole, Nat.cast_id]
      congr 2
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZ h.1, h.2⟩, h.1⟩⟩
    rw [hc, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero]
    norm_num
  rw [sum_congr rfl hmark, sum_powerset_prod_fiber κ
    (fun l Z => (∏ x ∈ Z, N x) * if (∑ x ∈ 𝒱 with κ x = l, W x) + Z.card + γ l = 1
      then (2 : R) ^ γ l else 0) (𝒱.image κ) 𝒱 fun x hx => mem_image_of_mem κ hx]
  exact prod_congr rfl fun l _ => sum_powerset_loadValue _ N _ _

end Weighted

namespace Cobordism

variable {R : Type*} [CommRing R] (c : R) {O O' O'' : Smoothing 0}

/-- The factor of a component of genus `g` with `m` marked circles and `b` outgoing circles. -/
def deformedFactor (g m b : ℕ) : R :=
  if g + m = 1 then 2 ^ g else if g + m = 0 then ((b : R) - 1) * c else 0

/-- The number of top loops among some ports. -/
def topCount (r : Finset (Port O O')) : ℕ := #{l : O'.Loop | Sum.inr (Sum.inr l) ∈ r}

/-- The matrix entry of the deformed field theory on a cobordism between collections of circles.
A state of a collection is the set of its circles that carry `X`, the others carrying `1`. -/
def deformedEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : R :=
  (∏ r ∈ univ.image C.cls,
      deformedFactor c (r.sup C.genus) (markCount S S' r) (topCount r)) *
    (C.closed.map fun g => deformedFactor c g 0 0).prod

section Glue

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The number of outgoing circles of a piece of a stack. -/
def pieceTops : Piece O O' O'' → ℕ
  | Sum.inl r => topCount r
  | Sum.inr r => topCount r

/-- The number `(g + b - 1) c` of a piece. -/
def pieceValue (x : Piece O O' O'') : R :=
  (((C.pieceGenus C' x + pieceTops x : ℕ) : R) - 1) * c

theorem deformedFactor_eq (g m b : ℕ) :
    deformedFactor c g m b = 2 ^ g * loadValue ((((g + b : ℕ) : R) - 1) * c) (g + m) := by
  unfold deformedFactor loadValue
  split_ifs with h h'
  · rw [mul_one]
  · obtain rfl : g = 0 := by omega
    rw [pow_zero, one_mul, zero_add]
  · rw [mul_zero]

/-- The product of two matrix entries, in terms of the loads of the pieces. -/
theorem deformedEntry_mul (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop) :
    deformedEntry c C S S' * deformedEntry c C' S' S'' =
      (C.closed.map fun g => deformedFactor c g 0 0).prod *
        (C'.closed.map fun g => deformedFactor c g 0 0).prod *
        (∏ x ∈ C.pieces C', (2 : R) ^ C.pieceGenus C' x) *
        ∏ x ∈ C.pieces C', loadValue (pieceValue c C C' x) (markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' x) := by
  have e1 : ∏ r ∈ univ.image C.cls,
      deformedFactor c (r.sup C.genus) (markCount S S' r) (topCount r) =
      (∏ r ∈ univ.image C.cls, (2 : R) ^ C.pieceGenus C' (Sum.inl r)) *
        ∏ r ∈ univ.image C.cls, loadValue (pieceValue c C C' (Sum.inl r))
          (markLoad (C.lowEnd O'') (C'.upEnd O)
            (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inl r)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [C.markLoad_inl C' S S' S'' hr, deformedFactor_eq]
    rfl
  have e2 : ∏ r ∈ univ.image C'.cls,
      deformedFactor c (r.sup C'.genus) (markCount S' S'' r) (topCount r) =
      (∏ r ∈ univ.image C'.cls, (2 : R) ^ C.pieceGenus C' (Sum.inr r)) *
        ∏ r ∈ univ.image C'.cls, loadValue (pieceValue c C C' (Sum.inr r))
          (markLoad (C.lowEnd O'') (C'.upEnd O)
            (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inr r)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [C.markLoad_inr C' S S' S'' hr, deformedFactor_eq]
    rfl
  rw [deformedEntry, deformedEntry, e1, e2, pieces, prod_disjSum, prod_disjSum]
  ring

/-- The number of top loops among the ports of a stack in a set. -/
def stackTops (K : Finset (Mid O O' O'')) : ℕ :=
  #{l : O''.Loop | Sum.inr (Sum.inr (Sum.inr l)) ∈ K}

/-- The outgoing circles of the pieces of a glued component. -/
theorem sum_pieceTops (z : Mid O O' O'') :
    ∑ x ∈ C.pieces C' with C.pieceLabel C' x = C.glueCls C' z, pieceTops x =
      #{l : O'.Loop | (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z} +
        stackTops (C.glueCls C' z) := by
  rw [filter_pieces, sum_disjSum]
  congr 1
  · have h := sum_card_image_filter_cls C.rel
      (univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z)
      (fun x hx y hxy => by
        rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, C.lowPort_mem_glueCls C' z hx.2 hxy⟩)
      (univ : Finset O'.Loop) (fun l => Sum.inr (Sum.inr l)) id (fun b b' h => by
        rw [id, id] at h
        rw [h])
    simp only [image_id] at h
    refine h.trans ?_
    congr 1
    refine filter_congr fun l _ => ?_
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  · have h := sum_card_image_filter_cls C'.rel
      (univ.filter fun p => upPort O p ∈ C.glueCls C' z)
      (fun x hx y hxy => by
        rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, C.upPort_mem_glueCls C' z hx.2 hxy⟩)
      (univ : Finset O''.Loop) (fun l => Sum.inr (Sum.inr l)) id (fun b b' h => by
        rw [id, id] at h
        rw [h])
    simp only [image_id] at h
    refine h.trans ?_
    rw [stackTops]
    congr 1
    refine filter_congr fun l _ => ?_
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The sum over the middle states of the products of two matrix entries, by glued component. -/
theorem sum_deformedEntry_mul (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, deformedEntry c C S S' * deformedEntry c C' S' S'' =
      (C.closed.map fun g => deformedFactor c g 0 0).prod *
        (C'.closed.map fun g => deformedFactor c g 0 0).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          deformedFactor c (C.glueGenus C' K) (stackMarks O' S S'' K) (stackTops K) := by
  obtain ⟨γ, hγ, hW⟩ := C.exists_markSum_pieces C'
  rw [sum_congr rfl fun S' _ => C.deformedEntry_mul c C' S S' S'', ← mul_sum, ← powerset_univ,
    sum_loadValue_eq (C.pieceLabel C') univ (C.pieces C') (C.lowEnd O'') (C'.upEnd O) γ hW,
    ← prod_fiberwise_of_maps_to (g := C.pieceLabel C') (t := (C.pieces C').image (C.pieceLabel C'))
      (fun x hx => mem_image_of_mem _ hx) (fun x => (2 : R) ^ C.pieceGenus C' x),
    mul_assoc, ← prod_mul_distrib]
  rw [image_pieceLabel] at hγ ⊢
  congr 1
  refine prod_congr rfl fun K hK => ?_
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  have hg := C.glueGenus_eq_sum_add C' z (γ _) (hγ _ hK)
  have hb := C.sum_pieceTops C' z
  have hγ' := hγ _ hK
  rw [card_lowEnd_fiber] at hγ'
  have hN : ∑ x ∈ C.pieces C' with C.pieceLabel C' x = C.glueCls C' z, pieceValue c C C' x =
      (((C.glueGenus C' (C.glueCls C' z) + stackTops (C.glueCls C' z) : ℕ) : R) - 1) * c := by
    unfold pieceValue
    rw [← sum_mul, sum_sub_distrib, ← Nat.cast_sum, sum_add_distrib, sum_const, nsmul_one, hb]
    congr 1
    have h2 := congrArg (Nat.cast (R := R)) hγ'
    push_cast at h2 ⊢
    rw [hg]
    push_cast
    linear_combination -h2
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_pieceMarks, hN, deformedFactor_eq, hg, pow_add,
    loadValue]
  split_ifs with h1 h2 h2 h3 <;> first
    | omega
    | ring1
    | (have h : γ (C.glueCls C' z) = 0 := by omega
       rw [h, pow_zero, mul_one])

/-- A matrix entry of a composite, as a product over the glued components. -/
theorem deformedEntry_comp_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    deformedEntry c (C.comp C') S S'' =
      (C.closed.map fun g => deformedFactor c g 0 0).prod *
        (C'.closed.map fun g => deformedFactor c g 0 0).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          deformedFactor c (C.glueGenus C' K) (stackMarks O' S S'' K) (stackTops K) := by
  have hcl : ((C.comp C').closed.map fun g => deformedFactor c g 0 0).prod =
      (C.closed.map fun g => deformedFactor c g 0 0).prod *
        (C'.closed.map fun g => deformedFactor c g 0 0).prod *
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K,
          deformedFactor c (C.glueGenus C' K) (stackMarks O' S S'' K) (stackTops K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
        (C.glueGenus C')).map fun g => deformedFactor c g 0 0).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    have ht : stackTops K = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ => (mem_filter.1 hK).2 (Sum.inr (Sum.inr l)))
    rw [Function.comp_apply, stackMarks_eq_zero S S'' (mem_filter.1 hK).2, ht]
  have hop : ∏ r ∈ univ.image (C.comp C').cls,
      deformedFactor c (r.sup (C.comp C').genus) (markCount S S'' r) (topCount r) =
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K,
          deformedFactor c (C.glueGenus C' K) (stackMarks O' S S'' K) (stackTops K) := by
    rw [image_cls_comp, prod_image fun K₁ h₁ K₂ h₂ h => C.keptPorts_injOn C' h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    have ht : topCount (keptPorts O' (C.glueCls C' z)) = stackTops (C.glueCls C' z) := by
      rw [topCount, stackTops]
      refine congrArg Finset.card (filter_congr fun l _ => ?_)
      rw [keptPorts, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [C.sup_genus_keptPorts C' hx, markCount_keptPorts, ht]
  rw [deformedEntry, hcl, hop, ← prod_filter_mul_prod_filter_not (univ.image (C.glueCls C'))
    (fun K => ∀ x, keepPort O' x ∉ K)]
  ring

/-- The matrix of a composite is the product of the matrices. -/
theorem deformedEntry_comp (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    deformedEntry c (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, deformedEntry c C S S' * deformedEntry c C' S' S'' := by
  rw [deformedEntry_comp_eq, sum_deformedEntry_mul]

end Glue

/-- With no deformation the matrices are Khovanov's. -/
theorem deformedEntry_zero (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    deformedEntry (0 : R) C S S' = (C.khovanovEntry S S' : R) := by
  have h : ∀ g m b, deformedFactor (0 : R) g m b = (markFactor g m : R) := by
    intro g m b
    unfold deformedFactor markFactor
    split_ifs <;> simp
  rw [deformedEntry, khovanovEntry, Int.cast_mul, Int.cast_prod, Int.cast_multiset_prod,
    Multiset.map_map]
  simp only [h, Function.comp_def]

/-- The matrix of a product is the identity. -/
theorem deformedEntry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    deformedEntry c (Cobordism.id O) S S' = if S = S' then 1 else 0 := by
  have hz := (deformedEntry_zero (R := R) (Cobordism.id O) S S').trans
    (by rw [khovanovEntry_id]; split_ifs <;> simp : _ = if S = S' then (1 : R) else 0)
  rw [← hz, deformedEntry, deformedEntry]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  rw [image_cls_id] at hr
  obtain ⟨l, -, rfl⟩ := mem_image.1 hr
  have ht : topCount ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)) = 1 := by
    rw [topCount]
    have : (univ.filter fun m : O.Loop => (Sum.inr (Sum.inr m) : Port O O) ∈
        ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O))) = {l} := by
      ext m
      simp
    rw [this, card_singleton]
  rw [ht]
  unfold deformedFactor
  split_ifs <;> simp

end Cobordism

end BarNatan
