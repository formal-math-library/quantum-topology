/-
The matrix entries of Khovanov's topological field theory on abstract cobordisms.
-/
import Canon.BarNatan.KhovanovEntry
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.MarkSum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The matrices of Khovanov's topological field theory

Khovanov's topological field theory sends a collection of loops to a tensor power of the free
module on two vectors `v₊` and `v₋`, one factor for each loop, and a cobordism between two
collections of loops to a linear map (Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, Definition 7.1).  In the basis of the states, a state being a choice of `v₊` or
`v₋` on each loop, the matrix of a cobordism is a product over its components: a component of
genus `g` with `m` marked boundary loops contributes `2 ^ g` if `g + m = 1` and `0` otherwise,
where a bottom loop is marked when it carries `v₋` and a top loop when it carries `v₊`.

The entries are defined in `Canon.BarNatan.KhovanovEntry`; this file proves that they are
functorial.

## Main results

* `BarNatan.Cobordism.khovanovEntry_comp`: the matrix of a composite is the product of the
  matrices.
* `BarNatan.Cobordism.khovanovEntry_id`: the matrix of a product cobordism is the identity.
* `BarNatan.Cobordism.khovanovEntry_eq_prod_label`: the matrix entries of a cobordism whose
  components are the fibres of a labelling of its ports.
* `BarNatan.Cobordism.khovanovEntry_eq_zero_of_zero_mem_closed`,
  `BarNatan.Cobordism.khovanovEntry_cons_closed`, `BarNatan.Cobordism.khovanovEntry_fourTu`: the
  matrices satisfy the local relations `S`, `T` and `4Tu`.

## Implementation notes

A state of a smoothing `O` is the finite set of its loops that carry `v₋`.  The gluing law is
reduced to `BarNatan.exists_markSum_eq`: a state of the middle smoothing directs each middle
loop, as an edge of the graph of the components of the two cobordisms, towards the component on
which it is marked.
-/

namespace BarNatan

namespace Cobordism

open Finset

variable {O O' O'' : Smoothing 0}

section Glue

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The pieces of a stack of two cobordisms: the components of the lower and of the upper
one. -/
abbrev Piece (O O' O'' : Smoothing 0) : Type := Finset (Port O O') ⊕ Finset (Port O' O'')

/-- The pieces of the stack of `C` and `C'`. -/
def pieces : Finset (Piece O O' O'') := (univ.image C.cls).disjSum (univ.image C'.cls)

/-- The glued component that contains a piece. -/
def pieceLabel : Piece O O' O'' → Finset (Mid O O' O'')
  | Sum.inl r => univ.filter fun z => ∃ p ∈ r, (C.glue C').r (lowPort O'' p) z
  | Sum.inr r => univ.filter fun z => ∃ p ∈ r, (C.glue C').r (upPort O p) z

/-- The piece of the lower cobordism through a middle loop. -/
def lowEnd (O'' : Smoothing 0) (l : O'.Loop) : Piece O O' O'' :=
  Sum.inl (C.cls (Sum.inr (Sum.inr l)))

/-- The piece of the upper cobordism through a middle loop. -/
def upEnd (O : Smoothing 0) (l : O'.Loop) : Piece O O' O'' :=
  Sum.inr (C'.cls (Sum.inr (Sum.inl l)))

/-- A piece through a port of the stack. -/
def pieceOf : Mid O O' O'' → Piece O O' O''
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => Sum.inl (C.cls (Sum.inr (Sum.inl l)))
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inl (C.cls (Sum.inr (Sum.inr l)))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (C'.cls (Sum.inr (Sum.inr l)))

/-- The glued component of a piece of the lower cobordism is the glued component of any of its
ports. -/
theorem pieceLabel_inl_cls (p : Port O O') :
    C.pieceLabel C' (Sum.inl (C.cls p)) = C.glueCls C' (lowPort O'' p) := by
  ext z
  simp only [pieceLabel, mem_filter, mem_univ, true_and, mem_glueCls, mem_cls]
  exact ⟨fun ⟨q, hq, h⟩ => (C.glue C').trans (C.glue_lowPort C' hq) h,
    fun h => ⟨p, C.rel.refl p, h⟩⟩

/-- The glued component of a piece of the upper cobordism is the glued component of any of its
ports. -/
theorem pieceLabel_inr_cls (p : Port O' O'') :
    C.pieceLabel C' (Sum.inr (C'.cls p)) = C.glueCls C' (upPort O p) := by
  ext z
  simp only [pieceLabel, mem_filter, mem_univ, true_and, mem_glueCls, mem_cls]
  exact ⟨fun ⟨q, hq, h⟩ => (C.glue C').trans (C.glue_upPort C' hq) h,
    fun h => ⟨p, C'.rel.refl p, h⟩⟩

/-- The piece through a port of the lower cobordism is its component. -/
theorem pieceOf_lowPort (p : Port O O') : C.pieceOf C' (lowPort O'' p) = Sum.inl (C.cls p) := by
  rcases p with i | l | l
  · exact i.elim0
  · rfl
  · rfl

/-- The piece through a port of the upper cobordism is joined to its component by middle loops. -/
theorem eqvGen_pieceOf_upPort (p : Port O' O'') :
    Relation.EqvGen (fun x y => ∃ l ∈ (univ : Finset O'.Loop), C.lowEnd O'' l = x ∧
      C'.upEnd O l = y) (C.pieceOf C' (upPort O p)) (Sum.inr (C'.cls p)) := by
  rcases p with i | l | l
  · exact i.elim0
  · exact Relation.EqvGen.rel _ _ ⟨l, mem_univ _, rfl, rfl⟩
  · exact Relation.EqvGen.refl _

/-- The pieces through two ports of the same glued component are joined by middle loops. -/
theorem eqvGen_pieceOf {z z' : Mid O O' O''} (h : (C.glue C').r z z') :
    Relation.EqvGen (fun x y => ∃ l ∈ (univ : Finset O'.Loop), C.lowEnd O'' l = x ∧
      C'.upEnd O l = y) (C.pieceOf C' z) (C.pieceOf C' z') := by
  change Relation.EqvGen (C.glueAdj C') z z' at h
  induction h with
  | rel z z' h =>
    rcases h with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq, pieceOf_lowPort,
        pieceOf_lowPort, C.cls_eq_of_rel hpq]
      exact Relation.EqvGen.refl _
    · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
      refine Relation.EqvGen.trans _ _ _ (C.eqvGen_pieceOf_upPort C' p) ?_
      rw [C'.cls_eq_of_rel hpq]
      exact Relation.EqvGen.symm _ _ (C.eqvGen_pieceOf_upPort C' q)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Every piece lies in the glued component of a port and is joined to the piece through that port
by middle loops. -/
theorem exists_pieceLabel_eq {x : Piece O O' O''} (hx : x ∈ C.pieces C') :
    ∃ z, C.pieceLabel C' x = C.glueCls C' z ∧
      Relation.EqvGen (fun x y => ∃ l ∈ (univ : Finset O'.Loop), C.lowEnd O'' l = x ∧
        C'.upEnd O l = y) (C.pieceOf C' z) x := by
  rcases mem_disjSum.1 hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hr
    exact ⟨lowPort O'' p, C.pieceLabel_inl_cls C' p, by
      rw [pieceOf_lowPort]
      exact Relation.EqvGen.refl _⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hr
    exact ⟨upPort O p, C.pieceLabel_inr_cls C' p, C.eqvGen_pieceOf_upPort C' p⟩

/-- The sum over the states of the middle smoothing, as a product over the glued components. -/
theorem exists_markSum_pieces :
    ∃ γ : Finset (Mid O O' O'') → ℕ,
      (∀ K ∈ (C.pieces C').image (C.pieceLabel C'),
        γ K + #{x ∈ C.pieces C' | C.pieceLabel C' x = K} =
          #{l ∈ (univ : Finset O'.Loop) | C.pieceLabel C' (C.lowEnd O'' l) = K} + 1) ∧
      ∀ W : Piece O O' O'' → ℕ, markSum (C.pieces C') (C.lowEnd O'') (C'.upEnd O) W univ =
        ∏ K ∈ (C.pieces C').image (C.pieceLabel C'),
          if (∑ x ∈ C.pieces C' with C.pieceLabel C' x = K, W x) + γ K = 1 then 2 ^ γ K else 0 := by
  refine exists_markSum_eq (C.pieceLabel C') univ (C.pieces C') (C.lowEnd O'') (C'.upEnd O)
    (fun l _ => ⟨?_, ?_⟩) (fun l _ => ?_) (fun x hx y hy h => ?_)
  · exact inl_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _))
  · exact inr_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _))
  · rw [lowEnd, upEnd, pieceLabel_inl_cls, pieceLabel_inr_cls]
    rfl
  · obtain ⟨z, hz, hzx⟩ := C.exists_pieceLabel_eq C' hx
    obtain ⟨z', hz', hzy⟩ := C.exists_pieceLabel_eq C' hy
    rw [hz, hz', glueCls_eq_iff] at h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzx)
      (Relation.EqvGen.trans _ _ _ (C.eqvGen_pieceOf C' h) hzy)

/-- The genus of a piece. -/
def pieceGenus : Piece O O' O'' → ℕ
  | Sum.inl r => r.sup C.genus
  | Sum.inr r => r.sup C'.genus

/-- The number of marked loops of the bottom and of the top smoothing on a piece. -/
def pieceMarks (O' : Smoothing 0) (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    Piece O O' O'' → ℕ
  | Sum.inl r => #{l ∈ S | Sum.inr (Sum.inl l) ∈ r}
  | Sum.inr r => #{l ∈ S''ᶜ | Sum.inr (Sum.inr l) ∈ r}

/-- The load of a piece of the lower cobordism is its genus plus the number of its marked loops. -/
theorem markLoad_inl (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop)
    {r : Finset (Port O O')} (hr : r ∈ univ.image C.cls) :
    markLoad (C.lowEnd O'') (C'.upEnd O)
      (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inl r) =
      r.sup C.genus + markCount S S' r := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hr
  have h1 : (univ \ S').filter (fun l => C.lowEnd O'' l = Sum.inl (C.cls p)) =
      S'ᶜ.filter fun l => Sum.inr (Sum.inr l) ∈ C.cls p := by
    rw [compl_eq_univ_sdiff]
    refine filter_congr fun l _ => ?_
    rw [lowEnd, Sum.inl.injEq, cls_eq_iff_mem]
  have h2 : S'.filter (fun l => C'.upEnd O l = Sum.inl (C.cls p)) = ∅ :=
    filter_eq_empty_iff.2 fun l _ h => by simp [upEnd] at h
  rw [markLoad, h1, h2, card_empty, add_zero, markCount, pieceGenus, pieceMarks, add_assoc]

/-- The load of a piece of the upper cobordism is its genus plus the number of its marked loops. -/
theorem markLoad_inr (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop)
    {r : Finset (Port O' O'')} (hr : r ∈ univ.image C'.cls) :
    markLoad (C.lowEnd O'') (C'.upEnd O)
      (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inr r) =
      r.sup C'.genus + markCount S' S'' r := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hr
  have h1 : (univ \ S').filter (fun l => C.lowEnd O'' l = Sum.inr (C'.cls p)) = ∅ :=
    filter_eq_empty_iff.2 fun l _ h => by simp [lowEnd] at h
  have h2 : S'.filter (fun l => C'.upEnd O l = Sum.inr (C'.cls p)) =
      S'.filter fun l => Sum.inr (Sum.inl l) ∈ C'.cls p := by
    refine filter_congr fun l _ => ?_
    rw [upEnd, Sum.inr.injEq, cls_eq_iff_mem]
  rw [markLoad, h1, h2, card_empty, add_zero, markCount, pieceGenus, pieceMarks]
  omega

/-- The factor of a component, with the power of two split off. -/
theorem markFactor_eq (g m : ℕ) : markFactor g m = 2 ^ g * if g + m = 1 then 1 else 0 := by
  rw [markFactor]
  split_ifs <;> simp

/-- The product of two matrix entries, in terms of the marks on the pieces of the stack. -/
theorem khovanovEntry_mul (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop) :
    khovanovEntry C S S' * khovanovEntry C' S' S'' =
      (C.closed.map fun g => markFactor g 0).prod * (C'.closed.map fun g => markFactor g 0).prod *
        (∏ x ∈ C.pieces C', (2 : ℤ) ^ C.pieceGenus C' x) *
        ((∏ x ∈ C.pieces C', if markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' x = 1 then 1 else 0 : ℕ) :
          ℤ) := by
  have e1 : ∏ r ∈ univ.image C.cls, markFactor (r.sup C.genus) (markCount S S' r) =
      (∏ r ∈ univ.image C.cls, (2 : ℤ) ^ C.pieceGenus C' (Sum.inl r)) *
        ((∏ r ∈ univ.image C.cls, if markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inl r) = 1
            then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [C.markLoad_inl C' S S' S'' hr, markFactor_eq, pieceGenus]
    split_ifs <;> simp
  have e2 : ∏ r ∈ univ.image C'.cls, markFactor (r.sup C'.genus) (markCount S' S'' r) =
      (∏ r ∈ univ.image C'.cls, (2 : ℤ) ^ C.pieceGenus C' (Sum.inr r)) *
        ((∏ r ∈ univ.image C'.cls, if markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inr r) = 1
            then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [C.markLoad_inr C' S S' S'' hr, markFactor_eq, pieceGenus]
    split_ifs <;> simp
  rw [khovanovEntry, khovanovEntry, e1, e2, pieces, prod_disjSum, prod_disjSum, Nat.cast_mul]
  ring

/-- The sum over the states of the middle smoothing of the products of two matrix entries. -/
theorem sum_khovanovEntry_mul (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, khovanovEntry C S S' * khovanovEntry C' S' S'' =
      (C.closed.map fun g => markFactor g 0).prod * (C'.closed.map fun g => markFactor g 0).prod *
        (∏ x ∈ C.pieces C', (2 : ℤ) ^ C.pieceGenus C' x) *
        (markSum (C.pieces C') (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ : ℕ) := by
  rw [markSum, Nat.cast_sum, mul_sum, powerset_univ]
  exact sum_congr rfl fun S' _ => C.khovanovEntry_mul C' S S' S''

/-- The number of marked loops of the bottom and of the top smoothing among the ports in `K` of
the stack. -/
def stackMarks (O' : Smoothing 0) (S : Finset O.Loop) (S'' : Finset O''.Loop)
    (K : Finset (Mid O O' O'')) : ℕ :=
  #{l ∈ S | Sum.inr (Sum.inl l) ∈ K} + #{l ∈ S''ᶜ | Sum.inr (Sum.inr (Sum.inr l)) ∈ K}

/-- The pieces inside a glued component. -/
theorem filter_pieces (z : Mid O O' O'') :
    (C.pieces C').filter (fun x => C.pieceLabel C' x = C.glueCls C' z) =
      ((univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z).image C.cls).disjSum
        ((univ.filter fun p => upPort O p ∈ C.glueCls C' z).image C'.cls) := by
  ext x
  rcases x with r | r
  · simp only [mem_filter, pieces, inl_mem_disjSum, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨p, rfl⟩, h⟩
      rw [pieceLabel_inl_cls, glueCls_eq_iff] at h
      exact ⟨p, (C.mem_glueCls C').2 ((C.glue C').symm h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rw [pieceLabel_inl_cls, glueCls_eq_iff]
      exact (C.glue C').symm ((C.mem_glueCls C').1 hp)
  · simp only [mem_filter, pieces, inr_mem_disjSum, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨p, rfl⟩, h⟩
      rw [pieceLabel_inr_cls, glueCls_eq_iff] at h
      exact ⟨p, (C.mem_glueCls C').2 ((C.glue C').symm h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rw [pieceLabel_inr_cls, glueCls_eq_iff]
      exact (C.glue C').symm ((C.mem_glueCls C').1 hp)

/-- The marked loops of the bottom and of the top on the pieces of a glued component are its marked
loops. -/
theorem sum_pieceMarks (z : Mid O O' O'') (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ x ∈ C.pieces C' with C.pieceLabel C' x = C.glueCls C' z, pieceMarks O' S S'' x =
      stackMarks O' S S'' (C.glueCls C' z) := by
  rw [filter_pieces, sum_disjSum, stackMarks]
  congr 1
  · have h := sum_card_image_filter_cls C.rel
      (univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z)
      (fun x hx y hxy => by
        rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, C.lowPort_mem_glueCls C' z hx.2 hxy⟩)
      S (fun l => Sum.inr (Sum.inl l)) id (fun b b' h => by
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
      S''ᶜ (fun l => Sum.inr (Sum.inr l)) id (fun b b' h => by
        rw [id, id] at h
        rw [h])
    simp only [image_id] at h
    refine h.trans ?_
    congr 1
    refine filter_congr fun l _ => ?_
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The middle loops between the pieces of a glued component are the middle loops in it. -/
theorem card_lowEnd_fiber (z : Mid O O' O'') :
    #{l ∈ (univ : Finset O'.Loop) | C.pieceLabel C' (C.lowEnd O'' l) = C.glueCls C' z} =
      #{l : O'.Loop | (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z} := by
  congr 1
  refine filter_congr fun l _ => ?_
  rw [lowEnd, pieceLabel_inl_cls, glueCls_eq_iff, mem_glueCls]
  exact ⟨fun h => (C.glue C').symm h, fun h => (C.glue C').symm h⟩

/-- The genus of a glued component: the genera of its pieces and the first Betti number of
the graph of the pieces and the middle loops. -/
theorem glueGenus_eq_sum_add (z : Mid O O' O'') (γ : ℕ)
    (hγ : γ + #{x ∈ C.pieces C' | C.pieceLabel C' x = C.glueCls C' z} =
      #{l ∈ (univ : Finset O'.Loop) | C.pieceLabel C' (C.lowEnd O'' l) = C.glueCls C' z} + 1) :
    C.glueGenus C' (C.glueCls C' z) =
      (∑ x ∈ C.pieces C' with C.pieceLabel C' x = C.glueCls C' z, C.pieceGenus C' x) + γ := by
  have h := C.two_mul_glueGenus C' z
  have hWl := C.sum_partWeight (univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z)
    (fun x hx y hxy => by
      rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, C.lowPort_mem_glueCls C' z hx.2 hxy⟩)
  have hWu := C'.sum_partWeight (univ.filter fun p => upPort O p ∈ C.glueCls C' z)
    (fun x hx y hxy => by
      rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, C.upPort_mem_glueCls C' z hx.2 hxy⟩)
  rw [card_loops_lowPort] at hWl
  rw [card_loops_upPort] at hWu
  rw [circleCount_keepPort] at h
  unfold glueWeight at h
  rw [hWl, hWu] at h
  rw [card_lowEnd_fiber, filter_pieces, card_disjSum] at hγ
  rw [filter_pieces, sum_disjSum]
  clear hWl hWu
  simp only [pointCount, univ_eq_empty, filter_empty, image_empty, card_empty, Nat.zero_div,
    Nat.cast_zero, sub_zero, zero_add] at h
  simp only [pieceGenus]
  omega

/-- Every glued component contains a piece. -/
theorem image_pieceLabel :
    (C.pieces C').image (C.pieceLabel C') = univ.image (C.glueCls C') := by
  ext K
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, -⟩ := C.exists_pieceLabel_eq C' hx
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, rfl⟩
    rcases z with i | l | l | l
    · exact i.elim0
    · exact ⟨Sum.inl (C.cls (Sum.inr (Sum.inl l))),
        inl_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)), C.pieceLabel_inl_cls C' _⟩
    · exact ⟨Sum.inl (C.cls (Sum.inr (Sum.inr l))),
        inl_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)), C.pieceLabel_inl_cls C' _⟩
    · exact ⟨Sum.inr (C'.cls (Sum.inr (Sum.inr l))),
        inr_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)), C.pieceLabel_inr_cls C' _⟩

/-- The powers of two of the pieces, collected by glued component. -/
theorem prod_pieces_pow :
    ∏ x ∈ C.pieces C', (2 : ℤ) ^ C.pieceGenus C' x =
      ∏ K ∈ (C.pieces C').image (C.pieceLabel C'),
        (2 : ℤ) ^ ∑ x ∈ C.pieces C' with C.pieceLabel C' x = K, C.pieceGenus C' x := by
  rw [← prod_fiberwise_of_maps_to (g := C.pieceLabel C') (fun x hx => mem_image_of_mem _ hx)]
  exact prod_congr rfl fun K _ => prod_pow_eq_pow_sum _ _ _

/-- The sum over the states of the middle smoothing of the products of two matrix entries is a
product over the glued components of the stack. -/
theorem sum_khovanovEntry_mul_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, khovanovEntry C S S' * khovanovEntry C' S' S'' =
      (C.closed.map fun g => markFactor g 0).prod * (C'.closed.map fun g => markFactor g 0).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          markFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
  obtain ⟨γ, hγ, hW⟩ := C.exists_markSum_pieces C'
  rw [sum_khovanovEntry_mul, hW, prod_pieces_pow, Nat.cast_prod, mul_assoc, ← prod_mul_distrib]
  rw [image_pieceLabel] at hγ ⊢
  congr 1
  refine prod_congr rfl fun K hK => ?_
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  rw [sum_add_distrib, sum_pieceMarks, C.glueGenus_eq_sum_add C' z (γ _) (hγ _ hK), markFactor]
  generalize (∑ x ∈ C.pieces C' with C.pieceLabel C' x = C.glueCls C' z, C.pieceGenus C' x) = G
  split_ifs with h1 h2 h2
  · push_cast
    rw [pow_add]
  · omega
  · omega
  · simp

/-- The marked loops of the composite on a glued component are its marked loops of the bottom and of
the top. -/
theorem markCount_keptPorts (S : Finset O.Loop) (S'' : Finset O''.Loop)
    (K : Finset (Mid O O' O'')) :
    markCount S S'' (keptPorts O' K) = stackMarks O' S S'' K := by
  rw [markCount, stackMarks]
  congr 2 <;> exact filter_congr fun l _ => by
    rw [keptPorts, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- A glued component that meets neither the bottom nor the top carries no mark. -/
theorem stackMarks_eq_zero (S : Finset O.Loop) (S'' : Finset O''.Loop)
    {K : Finset (Mid O O' O'')} (hK : ∀ x, keepPort O' x ∉ K) :
    stackMarks O' S S'' K = 0 := by
  have h1 : S.filter (fun l => (Sum.inr (Sum.inl l) : Mid O O' O'') ∈ K) = ∅ :=
    filter_eq_empty_iff.2 fun l _ => hK (Sum.inr (Sum.inl l))
  have h2 : S''ᶜ.filter (fun l => (Sum.inr (Sum.inr (Sum.inr l)) : Mid O O' O'') ∈ K) = ∅ :=
    filter_eq_empty_iff.2 fun l _ => hK (Sum.inr (Sum.inr l))
  rw [stackMarks, h1, h2, card_empty, card_empty]

/-- A matrix entry of a composite, as a product over the glued components of the stack. -/
theorem khovanovEntry_comp_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    khovanovEntry (C.comp C') S S'' =
      (C.closed.map fun g => markFactor g 0).prod * (C'.closed.map fun g => markFactor g 0).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          markFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
  have hcl : ((C.comp C').closed.map fun g => markFactor g 0).prod =
      (C.closed.map fun g => markFactor g 0).prod * (C'.closed.map fun g => markFactor g 0).prod *
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K,
          markFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
        (C.glueGenus C')).map fun g => markFactor g 0).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    rw [Function.comp_apply, stackMarks_eq_zero S S'' (mem_filter.1 hK).2]
  have hop : ∏ r ∈ univ.image (C.comp C').cls,
      markFactor (r.sup (C.comp C').genus) (markCount S S'' r) =
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K,
          markFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
    rw [image_cls_comp, prod_image fun K₁ h₁ K₂ h₂ h => C.keptPorts_injOn C' h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    rw [C.sup_genus_keptPorts C' hx, markCount_keptPorts]
  rw [khovanovEntry, hcl, hop, ← prod_filter_mul_prod_filter_not (univ.image (C.glueCls C'))
    (fun K => ∀ x, keepPort O' x ∉ K)]
  ring

end Glue

/-- **The gluing law of Khovanov's topological field theory**: the matrix of a composite of two
cobordisms is the product of their matrices. -/
theorem khovanovEntry_comp (C : Cobordism O O') (C' : Cobordism O' O'') (S : Finset O.Loop)
    (S'' : Finset O''.Loop) :
    khovanovEntry (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, khovanovEntry C S S' * khovanovEntry C' S' S'' := by
  rw [khovanovEntry_comp_eq, sum_khovanovEntry_mul_eq]

/-- The component of a bottom loop in the product cobordism is the cylinder over it. -/
theorem cls_id_inr_inl (O : Smoothing 0) (l : O.Loop) :
    (Cobordism.id O).cls (Sum.inr (Sum.inl l)) = {Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} := by
  ext y
  rw [mem_cls, mem_insert, mem_singleton]
  rcases y with i | m | m
  · exact i.elim0
  · rw [id_rel_inr_iff]
    simp [eq_comm]
  · rw [id_rel_inr_iff]
    simp [eq_comm]

/-- The components of the product cobordism of a collection of loops are the cylinders over the
loops. -/
theorem image_cls_id (O : Smoothing 0) :
    univ.image (Cobordism.id O).cls = univ.image fun l : O.Loop =>
      ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)) := by
  ext r
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with i | l | l
    · exact i.elim0
    · exact ⟨l, (cls_id_inr_inl O l).symm⟩
    · refine ⟨l, ?_⟩
      rw [← cls_id_inr_inl]
      exact cls_eq_of_rel _ (by rw [id_rel_inr_iff]; rfl)
  · rintro ⟨l, rfl⟩
    exact ⟨Sum.inr (Sum.inl l), cls_id_inr_inl O l⟩

/-- The matrix of the product cobordism is the identity matrix. -/
theorem khovanovEntry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    khovanovEntry (Cobordism.id O) S S' = if S = S' then 1 else 0 := by
  have hinj : Function.Injective fun l : O.Loop =>
      ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)) := by
    intro l m h
    have hl : (Sum.inr (Sum.inl l) : Port O O) ∈
        ({Sum.inr (Sum.inl m), Sum.inr (Sum.inr m)} : Finset (Port O O)) := by
      have h' : ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)) =
          {Sum.inr (Sum.inl m), Sum.inr (Sum.inr m)} := h
      rw [← h']
      exact mem_insert_self _ _
    simpa using hl
  have hclosed : (Cobordism.id O).closed = 0 := rfl
  rw [khovanovEntry, image_cls_id, prod_image (fun _ _ _ _ h => hinj h), hclosed,
    Multiset.map_zero, Multiset.prod_zero, mul_one]
  have key : ∀ l : O.Loop, markFactor
      (({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)).sup
        (Cobordism.id O).genus)
      (markCount S S' {Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)}) =
      if (l ∈ S ↔ l ∈ S') then 1 else 0 := by
    intro l
    have hg : ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)).sup
        (Cobordism.id O).genus = 0 :=
      le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
    rw [hg, markFactor, markCount]
    by_cases h1 : l ∈ S <;> by_cases h2 : l ∈ S' <;> simp [filter_eq', h1, h2]
  rw [prod_congr rfl fun l _ => key l]
  by_cases hS : S = S'
  · rw [if_pos hS, hS]
    exact prod_eq_one fun l _ => if_pos Iff.rfl
  · rw [if_neg hS]
    obtain ⟨l, hl⟩ : ∃ l, ¬ (l ∈ S ↔ l ∈ S') := by
      by_contra hcon
      exact hS (Finset.ext fun l => not_not.1 fun hl => hcon ⟨l, hl⟩)
    exact prod_eq_zero (mem_univ l) (if_neg hl)

/-! ### The local relations -/

/-- The relation `S` for Khovanov's matrices: the matrix of a cobordism with a closed sphere
is zero. -/
theorem khovanovEntry_eq_zero_of_zero_mem_closed (C : Cobordism O O') (h : 0 ∈ C.closed)
    (S : Finset O.Loop) (S' : Finset O'.Loop) : khovanovEntry C S S' = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨0, h, rfl⟩))

/-- One more closed component of genus `g` multiplies the matrix of a cobordism by the value
of the closed surface of genus `g`: by `0` for a sphere and by `2` for a torus. -/
theorem khovanovEntry_cons_closed (C : Cobordism O O') (g : ℕ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    khovanovEntry { C with closed := g ::ₘ C.closed } S S' =
      markFactor g 0 * khovanovEntry C S S' := by
  change (∏ r ∈ univ.image C.cls, markFactor (r.sup C.genus) (markCount S S' r)) *
    ((g ::ₘ C.closed).map fun g => markFactor g 0).prod = _
  rw [Multiset.map_cons, Multiset.prod_cons, khovanovEntry]
  ring

/-- The component of a port is the fibre of its label. -/
theorem cls_eq_filter_of_label {L : Type*} [DecidableEq L] (C : Cobordism O O')
    (f : Port O O' → L) (hf : ∀ x y, C.rel.r x y ↔ f x = f y) (x : Port O O') :
    C.cls x = univ.filter fun y => f y = f x := by
  ext y
  rw [mem_cls, mem_filter, hf]
  exact ⟨fun h => ⟨mem_univ _, h.symm⟩, fun h => h.2.symm⟩

/-- The matrix entries of a cobordism whose components are the fibres of a labelling `f` of its
ports, the component with label `c` having genus `g c`. -/
theorem khovanovEntry_eq_prod_label {L : Type*} [DecidableEq L] (C : Cobordism O O')
    (f : Port O O' → L) (g : L → ℕ) (hf : ∀ x y, C.rel.r x y ↔ f x = f y)
    (hg : ∀ x, C.genus x = g (f x)) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovEntry C S S' =
      (∏ c ∈ univ.image f, markFactor (g c)
        (#{l ∈ S | f (Sum.inr (Sum.inl l)) = c} + #{l ∈ S'ᶜ | f (Sum.inr (Sum.inr l)) = c})) *
        (C.closed.map fun g => markFactor g 0).prod := by
  have himg : univ.image C.cls = (univ.image f).image fun c => univ.filter fun y => f y = c := by
    rw [image_image]
    exact image_congr fun x _ => cls_eq_filter_of_label C f hf x
  have hinj : Set.InjOn (fun c => univ.filter fun y => f y = c) (univ.image f : Finset L) := by
    intro c hc c' _ h
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    have hx : x ∈ univ.filter fun y => f y = c' := by
      rw [← show (univ.filter fun y => f y = f x) = univ.filter fun y => f y = c' from h]
      exact mem_filter.2 ⟨mem_univ _, rfl⟩
    exact (mem_filter.1 hx).2
  rw [khovanovEntry, himg, prod_image hinj]
  congr 1
  refine prod_congr rfl fun c hc => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hc
  rw [← cls_eq_filter_of_label C f hf x, sup_genus_cls, hg, markCount]
  congr 2
  · refine congrArg card (filter_congr fun l _ => ?_)
    rw [cls_eq_filter_of_label C f hf, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  · refine congrArg card (filter_congr fun l _ => ?_)
    rw [cls_eq_filter_of_label C f hf, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The component through a port of a cobordism from `O` to `O` with four further loops, numbered
through `e`, that is made of the product `O × I`, of a tube bounded by the new loops `a` and `b`
and of a disk bounded by each of the other two: as in the product cobordism for the loops of
`O`; the new loop `b` lies on the component of the new loop `a`. -/
def tubeLab (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (a b : Fin 4) : Port O O' → O.Loop ⊕ Fin 4
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => Sum.inl l
  | Sum.inr (Sum.inr m) => Sum.map id (fun j => if j = b then a else j) (e m)

/-- The contribution of the tube and of the two disks to a matrix entry, when `T` is the set of
the new loops that carry `v₋`. -/
def tubeFactor (a b : Fin 4) (T : Finset (Fin 4)) : ℤ :=
  ∏ j ∈ univ.image fun j => if j = b then a else j,
    markFactor 0 #{j' ∈ Tᶜ | (if j' = b then a else j') = j}

/-- The relation `4Tu` for the contributions of the tube and the two disks. -/
theorem tubeFactor_fourTu (T : Finset (Fin 4)) :
    tubeFactor 0 1 T + tubeFactor 2 3 T = tubeFactor 0 2 T + tubeFactor 1 3 T := by
  revert T
  decide

/-- The labels in use: the loops of `O` and the new loops other than `b`. -/
theorem image_tubeLab (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (a b : Fin 4) :
    univ.image (tubeLab e a b) =
      (univ : Finset O.Loop).disjSum (univ.image fun j => if j = b then a else j) := by
  ext c
  rcases c with l | j
  · simp only [mem_image, mem_univ, true_and, inl_mem_disjSum, iff_true]
    exact ⟨Sum.inr (Sum.inl l), rfl⟩
  · simp only [mem_image, mem_univ, true_and, inr_mem_disjSum]
    constructor
    · rintro ⟨x, hx⟩
      rcases x with i | l | m
      · exact i.elim0
      · exact absurd hx (by simp [tubeLab])
      · rcases hem : e m with l | j'
        · simp [tubeLab, hem] at hx
        · exact ⟨j', by simpa [tubeLab, hem] using hx⟩
    · rintro ⟨j', rfl⟩
      exact ⟨Sum.inr (Sum.inr (e.symm (Sum.inr j'))), by simp [tubeLab]⟩

/-- The matrix entries of a cobordism made of a product, a tube between two of four further
loops and two disks. -/
theorem khovanovEntry_tube (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (a b : Fin 4) (C : Cobordism O O')
    (hrel : ∀ x y, C.rel.r x y ↔ tubeLab e a b x = tubeLab e a b y) (hgenus : ∀ x, C.genus x = 0)
    (hclosed : C.closed = 0) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovEntry C S S' =
      (∏ l : O.Loop, markFactor 0 (#{l' ∈ S | l' = l} + #{m ∈ S'ᶜ | e m = Sum.inl l})) *
        tubeFactor a b (univ.filter fun j => e.symm (Sum.inr j) ∈ S') := by
  rw [khovanovEntry_eq_prod_label C (tubeLab e a b) (fun _ => 0) hrel hgenus, hclosed,
    Multiset.map_zero, Multiset.prod_zero, mul_one, image_tubeLab, prod_disjSum, tubeFactor]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    congr 2
    · refine congrArg card (filter_congr fun l' _ => ?_)
      exact Sum.inl.injEq l' l ▸ Iff.rfl
    · refine congrArg card (filter_congr fun m _ => ?_)
      change Sum.map id (fun j => if j = b then a else j) (e m) = Sum.inl l ↔ e m = Sum.inl l
      rcases e m with l' | j' <;> simp
  · refine prod_congr rfl fun j _ => ?_
    have h1 : S.filter (fun l => tubeLab e a b (Sum.inr (Sum.inl l)) = Sum.inr j) = ∅ :=
      filter_eq_empty_iff.2 fun l _ h => by simp [tubeLab] at h
    have h2 : S'ᶜ.filter (fun m => tubeLab e a b (Sum.inr (Sum.inr m)) = Sum.inr j) =
        ((univ.filter fun j => e.symm (Sum.inr j) ∈ S')ᶜ.filter
          fun j' => (if j' = b then a else j') = j).map
          ⟨fun j' => e.symm (Sum.inr j'), fun _ _ h => Sum.inr_injective (e.symm.injective h)⟩ := by
      ext m
      simp only [mem_filter, mem_compl, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨hm, h⟩
        rcases hem : e m with l | j'
        · simp [tubeLab, hem] at h
        · have hm' : e.symm (Sum.inr j') = m := by rw [← hem, e.symm_apply_apply]
          exact ⟨j', ⟨by rwa [hm'], by simpa [tubeLab, hem] using h⟩, hm'⟩
      · rintro ⟨j', ⟨hj', hσ⟩, rfl⟩
        refine ⟨hj', ?_⟩
        change Sum.map id (fun j => if j = b then a else j) (e (e.symm (Sum.inr j'))) = Sum.inr j
        rw [e.apply_symm_apply]
        exact congrArg Sum.inr hσ
    rw [h1, h2, card_empty, zero_add, card_map]

/-- The relation `4Tu` for Khovanov's matrices: for four cobordisms made of a product, a tube
between two of four further loops and two disks, the matrices of the tubes `0, 1` and `2, 3`
add up to the same as the matrices of the tubes `0, 2` and `1, 3`. -/
theorem khovanovEntry_fourTu (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (T : Fin 4 → Fin 4 → Cobordism O O')
    (hrel : ∀ a b x y, (T a b).rel.r x y ↔ tubeLab e a b x = tubeLab e a b y)
    (hgenus : ∀ a b x, (T a b).genus x = 0) (hclosed : ∀ a b, (T a b).closed = 0)
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovEntry (T 0 1) S S' + khovanovEntry (T 2 3) S S' =
      khovanovEntry (T 0 2) S S' + khovanovEntry (T 1 3) S S' := by
  rw [khovanovEntry_tube e 0 1 _ (hrel 0 1) (hgenus 0 1) (hclosed 0 1),
    khovanovEntry_tube e 2 3 _ (hrel 2 3) (hgenus 2 3) (hclosed 2 3),
    khovanovEntry_tube e 0 2 _ (hrel 0 2) (hgenus 0 2) (hclosed 0 2),
    khovanovEntry_tube e 1 3 _ (hrel 1 3) (hgenus 1 3) (hclosed 1 3), ← mul_add, ← mul_add,
    tubeFactor_fourTu]

/-- The relation `4Tu` for Khovanov's matrices, for the four tubes followed by a cobordism. -/
theorem khovanovEntry_fourTu_comp (e : O'.Loop ≃ O.Loop ⊕ Fin 4)
    (T : Fin 4 → Fin 4 → Cobordism O O')
    (hrel : ∀ a b x y, (T a b).rel.r x y ↔ tubeLab e a b x = tubeLab e a b y)
    (hgenus : ∀ a b x, (T a b).genus x = 0) (hclosed : ∀ a b, (T a b).closed = 0)
    (D : Cobordism O' O'') (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    khovanovEntry ((T 0 1).comp D) S S'' + khovanovEntry ((T 2 3).comp D) S S'' =
      khovanovEntry ((T 0 2).comp D) S S'' + khovanovEntry ((T 1 3).comp D) S S'' := by
  rw [khovanovEntry_comp, khovanovEntry_comp, khovanovEntry_comp, khovanovEntry_comp,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S' _ => ?_
  rw [← add_mul, ← add_mul, khovanovEntry_fourTu e T hrel hgenus hclosed]

/-! ### Formal combinations of cobordisms -/

/-- The matrix of Khovanov's topological field theory on a formal integral combination of
cobordisms between two smoothings without boundary points. -/
noncomputable def khovanovMatrix (O O' : Smoothing 0) :
    (Cobordism O O' →₀ ℤ) →+ Matrix (Finset O.Loop) (Finset O'.Loop) ℤ :=
  (Finsupp.linearCombination ℤ fun C : Cobordism O O' => Matrix.of (khovanovEntry C)).toAddMonoidHom

/-- The matrix of a multiple of a cobordism. -/
theorem khovanovMatrix_single (C : Cobordism O O') (n : ℤ) :
    khovanovMatrix O O' (Finsupp.single C n) = n • Matrix.of (khovanovEntry C) :=
  Finsupp.linearCombination_single ℤ n C

/-- The entries of the matrix of a multiple of a cobordism. -/
theorem khovanovMatrix_single_apply (C : Cobordism O O') (n : ℤ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    khovanovMatrix O O' (Finsupp.single C n) S S' = n * khovanovEntry C S S' := by
  rw [khovanovMatrix_single]
  rfl

/-- The matrix of a composite of formal combinations of cobordisms is the product of their
matrices. -/
theorem khovanovMatrix_comp (f : Cobordism O O' →₀ ℤ) (g : Cobordism O' O'' →₀ ℤ) :
    khovanovMatrix O O''
        (f.sum fun C r => g.sum fun C' s => Finsupp.single (C.comp C') (r * s)) =
      khovanovMatrix O O' f * khovanovMatrix O' O'' g := by
  induction f using Finsupp.induction_linear with
  | zero => rw [Finsupp.sum_zero_index, map_zero, map_zero, Matrix.zero_mul]
  | add f₁ f₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun C => by simp) (fun C r₁ r₂ => by
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add), map_add, map_add, Matrix.add_mul, h₁, h₂]
  | single C r =>
    rw [Finsupp.sum_single_index (by simp)]
    induction g using Finsupp.induction_linear with
    | zero => rw [Finsupp.sum_zero_index, map_zero, map_zero, Matrix.mul_zero]
    | add g₁ g₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun C' => by simp) (fun C' s₁ s₂ => by
        rw [mul_add, Finsupp.single_add]), map_add, map_add, Matrix.mul_add, h₁, h₂]
    | single C' s =>
      rw [Finsupp.sum_single_index (by simp), khovanovMatrix_single, khovanovMatrix_single,
        khovanovMatrix_single, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ext S S''
      rw [Matrix.mul_apply]
      exact khovanovEntry_comp C C' S S''

/-- The matrix of a product cobordism is the identity matrix. -/
theorem khovanovMatrix_single_id (O : Smoothing 0) :
    khovanovMatrix O O (Finsupp.single (Cobordism.id O) 1) = 1 := by
  rw [khovanovMatrix_single, one_smul]
  ext S S'
  rw [Matrix.one_apply]
  exact khovanovEntry_id O S S'

end Cobordism

end BarNatan
