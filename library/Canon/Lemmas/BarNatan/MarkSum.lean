import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Sums over the directions of the edges of a graph

Let a finite graph have a number of marks at each vertex, and let every edge be directed towards one
of its ends, where it puts one more mark.  For a function `X` of the number of marks with
`X (m + 1) * X n + X m * X (n + 1) = X (m + n)` the sum, over all directions, of the products of
the values at the vertices is a product over the connected components.  This is the combinatorial
heart of the gluing laws of topological field theories in which the vertices are the components of
two surfaces and the edges are the circles along which they are glued.

For the function that is `1` at `1` alone, as in Khovanov's theory, the sum counts the ways to
direct the edges so that every vertex ends with exactly one mark: on a connected graph with first
Betti number `γ` there are `2 ^ γ` of them if the marks and `γ` add up to `1`, and none otherwise.

## Main results

* `BarNatan.exists_loadSum_eq`: the sum, as a product over the connected components.
* `BarNatan.exists_markSum_eq`: the count, as a product over the connected components.
-/

namespace BarNatan

open Finset

variable {V ι Λ R : Type*} [DecidableEq V] [DecidableEq ι] [DecidableEq Λ] [CommSemiring R]
  (X : ℕ → R)

/-- The number of marks at the vertex `x` when the edges in `S` are directed towards their
ends `b e` and the other edges in `E` towards their ends `a e`: the marks `W x` of the vertex
itself and one mark for each edge directed towards it. -/
def markLoad (a b : ι → V) (W : V → ℕ) (E S : Finset ι) (x : V) : ℕ :=
  W x + #{e ∈ E \ S | a e = x} + #{e ∈ S | b e = x}

/-- The sum, over the ways to direct the edges in `E`, of the products over the vertices in `𝒱` of
the values of `X` at their numbers of marks. -/
def loadSum (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) (E : Finset ι) : R :=
  ∑ S ∈ E.powerset, ∏ x ∈ 𝒱, X (markLoad a b W E S x)

/-- Further marks at the vertices add to the load. -/
theorem markLoad_add (a b : ι → V) (W c : V → ℕ) (E S : Finset ι) (x : V) :
    markLoad a b (fun x => W x + c x) E S x = markLoad a b W E S x + c x := by
  simp only [markLoad]
  omega

/-- The load after adding an edge that is directed towards its end `a e`. -/
theorem markLoad_insert (a b : ι → V) (W : V → ℕ) {e : ι} {E S : Finset ι} (he : e ∉ E)
    (hS : S ⊆ E) (x : V) :
    markLoad a b W (insert e E) S x = markLoad a b W E S x + if a e = x then 1 else 0 := by
  have heS : e ∉ S := fun h => he (hS h)
  simp only [markLoad]
  rw [insert_sdiff_of_notMem _ heS, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [he])]
    omega
  · omega

/-- The load after adding an edge that is directed towards its end `b e`. -/
theorem markLoad_insert_insert (a b : ι → V) (W : V → ℕ) {e : ι} {E S : Finset ι} (he : e ∉ E)
    (hS : S ⊆ E) (x : V) :
    markLoad a b W (insert e E) (insert e S) x =
      markLoad a b W E S x + if b e = x then 1 else 0 := by
  have heS : e ∉ S := fun h => he (hS h)
  simp only [markLoad]
  rw [insert_sdiff_insert, sdiff_insert_of_notMem he, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [heS])]
    omega
  · omega

/-- Contracting the edge from `u` to `v` does not change the load at the other vertices. -/
theorem markLoad_contract_of_ne (a b : ι → V) (W : V → ℕ) (E S : Finset ι) {u v x : V}
    (hu : x ≠ u) (hv : x ≠ v) :
    markLoad (fun i => if a i = v then u else a i) (fun i => if b i = v then u else b i)
      (fun x => W x + if x = u then W v else 0) E S x = markLoad a b W E S x := by
  have key : ∀ (c : ι → V) (T : Finset ι),
      (T.filter fun i => (if c i = v then u else c i) = x) = T.filter fun i => c i = x :=
    fun c T => filter_congr fun i _ => by
      by_cases h : c i = v
      · rw [if_pos h, h]
        exact ⟨fun h' => absurd h'.symm hu, fun h' => absurd h'.symm hv⟩
      · rw [if_neg h]
  simp only [markLoad, if_neg hu, add_zero, key]

/-- After the vertex `v` is merged into `u`, the edges ending at `u` are those that ended at `u` or
at `v`. -/
theorem card_filter_contract (c : ι → V) (T : Finset ι) {u v : V} (huv : u ≠ v) :
    #{i ∈ T | (if c i = v then u else c i) = u} = #{i ∈ T | c i = u} + #{i ∈ T | c i = v} := by
  have hd : Disjoint (T.filter fun i => c i = u) (T.filter fun i => c i = v) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    exact huv (h1.symm.trans h2)
  rw [← card_union_of_disjoint hd]
  congr 1
  ext i
  simp only [mem_filter, mem_union]
  by_cases h : c i = v
  · simp [h, huv.symm]
  · simp [h]

/-- Contracting the edge from `u` to `v` adds the load at `v` to the load at `u`. -/
theorem markLoad_contract (a b : ι → V) (W : V → ℕ) (E S : Finset ι) {u v : V} (huv : u ≠ v) :
    markLoad (fun i => if a i = v then u else a i) (fun i => if b i = v then u else b i)
      (fun x => W x + if x = u then W v else 0) E S u =
      markLoad a b W E S u + markLoad a b W E S v := by
  simp only [markLoad, if_true]
  rw [card_filter_contract a _ huv, card_filter_contract b _ huv]
  omega

/-- The sum after adding an edge: the edge is directed one way or the other. -/
theorem loadSum_insert (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) {e : ι} {E : Finset ι}
    (he : e ∉ E) :
    loadSum X 𝒱 a b W (insert e E) =
      ∑ S ∈ E.powerset, ((∏ x ∈ 𝒱, X (markLoad a b W E S x + if a e = x then 1 else 0)) +
        ∏ x ∈ 𝒱, X (markLoad a b W E S x + if b e = x then 1 else 0)) := by
  rw [loadSum, sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  congr 1
  · exact prod_congr rfl fun x _ => by rw [markLoad_insert a b W he hS]
  · exact prod_congr rfl fun x _ => by rw [markLoad_insert_insert a b W he hS]

/-- A loop doubles the sum and puts a mark on its vertex. -/
theorem loadSum_insert_of_eq (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) {e : ι} {E : Finset ι}
    (he : e ∉ E) (hab : a e = b e) :
    loadSum X 𝒱 a b W (insert e E) =
      2 * loadSum X 𝒱 a b (fun x => W x + if a e = x then 1 else 0) E := by
  rw [loadSum_insert X 𝒱 a b W he, loadSum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [two_mul]
  congr 1
  · exact prod_congr rfl fun x _ => by rw [markLoad_add]
  · exact prod_congr rfl fun x _ => by rw [markLoad_add, hab]

variable {X} (hX : ∀ m n, X (m + 1) * X n + X m * X (n + 1) = X (m + n))

include hX in
/-- An edge with two different ends can be contracted. -/
theorem loadSum_insert_of_ne (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) {e : ι} {E : Finset ι}
    (he : e ∉ E) (hab : a e ≠ b e) (ha : a e ∈ 𝒱) (hb : b e ∈ 𝒱) :
    loadSum X 𝒱 a b W (insert e E) =
      loadSum X (𝒱.erase (b e)) (fun i => if a i = b e then a e else a i)
        (fun i => if b i = b e then a e else b i)
        (fun x => W x + if x = a e then W (b e) else 0) E := by
  rw [loadSum_insert X 𝒱 a b W he, loadSum]
  refine sum_congr rfl fun S _ => ?_
  have hu : a e ∈ 𝒱.erase (b e) := mem_erase.2 ⟨hab, ha⟩
  rw [← mul_prod_erase _ _ hb, ← mul_prod_erase _ _ hu, ← mul_prod_erase _ _ hb,
    ← mul_prod_erase _ _ hu, ← mul_prod_erase _ _ hu, markLoad_contract a b W E S hab]
  have h (x) (hx : x ∈ (𝒱.erase (b e)).erase (a e)) : x ≠ a e ∧ x ≠ b e :=
    ⟨(mem_erase.1 hx).1, (mem_erase.1 (mem_erase.1 hx).2).1⟩
  rw [prod_congr rfl fun x hx => by rw [if_neg (Ne.symm (h x hx).1), add_zero],
    prod_congr (f := fun x => X (markLoad a b W E S x + if b e = x then 1 else 0)) rfl
      fun x hx => by rw [if_neg (Ne.symm (h x hx).2), add_zero],
    prod_congr (f := fun x => X (markLoad (fun i => if a i = b e then a e else a i) _ _ E S x)) rfl
      fun x hx => by rw [markLoad_contract_of_ne a b W E S (h x hx).1 (h x hx).2],
    if_neg hab, if_pos rfl, if_pos rfl, if_neg hab.symm, add_zero, add_zero]
  rw [← hX (markLoad a b W E S (a e)) (markLoad a b W E S (b e))]
  ring

include hX in
/-- **Sums over the directions of the edges.**  Let a graph have the vertices in `𝒱` and the edges
in `E`, the edge `e` joining `a e` and `b e`, and let `κ` label its connected components.  Then the
sum over the directions of the edges is a product over the components: a component with first Betti
number `γ` whose vertices have `m` marks contributes `2 ^ γ * X (m + γ)`. -/
theorem exists_loadSum_eq (κ : V → Λ) (E : Finset ι) :
    ∀ (𝒱 : Finset V) (a b : ι → V),
      (∀ e ∈ E, a e ∈ 𝒱 ∧ b e ∈ 𝒱) → (∀ e ∈ E, κ (a e) = κ (b e)) →
      (∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y →
        Relation.EqvGen (fun x y => ∃ e ∈ E, a e = x ∧ b e = y) x y) →
      ∃ γ : Λ → ℕ,
        (∀ l ∈ 𝒱.image κ, γ l + #{x ∈ 𝒱 | κ x = l} = #{e ∈ E | κ (a e) = l} + 1) ∧
        ∀ W : V → ℕ, loadSum X 𝒱 a b W E =
          ∏ l ∈ 𝒱.image κ, 2 ^ γ l * X ((∑ x ∈ 𝒱 with κ x = l, W x) + γ l) := by
  induction E using Finset.induction_on with
  | empty =>
    intro 𝒱 a b _ _ h2
    have key : ∀ x y, Relation.EqvGen
        (fun x y => ∃ e ∈ (∅ : Finset ι), a e = x ∧ b e = y) x y → x = y := by
      intro x y h
      induction h with
      | rel _ _ h => obtain ⟨e, he, _⟩ := h; simp at he
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hinj : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y → x = y := fun x hx y hy h =>
      key x y (h2 x hx y hy h)
    have hfib : ∀ x ∈ 𝒱, 𝒱.filter (fun y => κ y = κ x) = {x} := fun x hx => by
      ext y
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj y h.1 x hx h.2, fun h => by subst h; exact ⟨hx, rfl⟩⟩
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro l hl
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      simp [hfib x hx]
    · intro W
      rw [loadSum, powerset_empty, sum_singleton, prod_image hinj]
      refine prod_congr rfl fun x hx => ?_
      simp [markLoad, hfib x hx]
  | insert e E he ih =>
    intro 𝒱 a b h0 h1 h2
    have hu : a e ∈ 𝒱 := (h0 e (mem_insert_self _ _)).1
    have hv : b e ∈ 𝒱 := (h0 e (mem_insert_self _ _)).2
    have hκ : κ (a e) = κ (b e) := h1 e (mem_insert_self _ _)
    by_cases hab : a e = b e
    · have h2' : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y →
          Relation.EqvGen (fun x y => ∃ e ∈ E, a e = x ∧ b e = y) x y := by
        intro x hx y hy h
        have := h2 x hx y hy h
        clear hx hy h
        induction this with
        | rel x y h =>
          obtain ⟨e', he', rfl, rfl⟩ := h
          rcases mem_insert.1 he' with rfl | he'
          · rw [hab]
            exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ ⟨e', he', rfl, rfl⟩
        | refl => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      obtain ⟨γ₀, hγ₀, hW⟩ := ih 𝒱 a b (fun e' he' => h0 e' (mem_insert_of_mem he'))
        (fun e' he' => h1 e' (mem_insert_of_mem he')) h2'
      refine ⟨fun l => γ₀ l + if κ (a e) = l then 1 else 0, ?_, ?_⟩
      · intro l hl
        have := hγ₀ l hl
        beta_reduce
        rw [filter_insert]
        split_ifs with h
        · rw [card_insert_of_notMem (by simp [he])]
          omega
        · omega
      · intro W
        have hmem : κ (a e) ∈ 𝒱.image κ := mem_image_of_mem κ hu
        rw [loadSum_insert_of_eq X 𝒱 a b W he hab, hW, ← prod_erase_mul _ _ hmem,
          ← prod_erase_mul _ _ hmem]
        have hsum : ∀ l, ∑ x ∈ 𝒱 with κ x = l, (W x + if a e = x then 1 else 0) =
            (∑ x ∈ 𝒱 with κ x = l, W x) + if κ (a e) = l then 1 else 0 := by
          intro l
          rw [sum_add_distrib, sum_ite_eq]
          simp [hu]
        rw [prod_congr (g := fun l => 2 ^ (γ₀ l + if κ (a e) = l then 1 else 0) *
          X ((∑ x ∈ 𝒱 with κ x = l, W x) + (γ₀ l + if κ (a e) = l then 1 else 0))) rfl
            fun l hl => by rw [hsum, if_neg (Ne.symm (mem_erase.1 hl).1), add_zero, add_zero],
          hsum]
        beta_reduce
        rw [if_pos rfl, pow_succ, add_assoc, add_comm 1]
        ring
    · have hρκ : ∀ y, κ (if y = b e then a e else y) = κ y := fun y => by
        split_ifs with h
        · rw [h, hκ]
        · rfl
      have h0' : ∀ e' ∈ E, (if a e' = b e then a e else a e') ∈ 𝒱.erase (b e) ∧
          (if b e' = b e then a e else b e') ∈ 𝒱.erase (b e) := by
        intro e' he'
        have := h0 e' (mem_insert_of_mem he')
        constructor
        · split_ifs with h
          · exact mem_erase.2 ⟨hab, hu⟩
          · exact mem_erase.2 ⟨h, this.1⟩
        · split_ifs with h
          · exact mem_erase.2 ⟨hab, hu⟩
          · exact mem_erase.2 ⟨h, this.2⟩
      have h1' : ∀ e' ∈ E, κ (if a e' = b e then a e else a e') =
          κ (if b e' = b e then a e else b e') := fun e' he' => by
        rw [hρκ, hρκ]
        exact h1 e' (mem_insert_of_mem he')
      have h2' : ∀ x ∈ 𝒱.erase (b e), ∀ y ∈ 𝒱.erase (b e), κ x = κ y →
          Relation.EqvGen (fun x y => ∃ e' ∈ E, (if a e' = b e then a e else a e') = x ∧
            (if b e' = b e then a e else b e') = y) x y := by
        intro x hx y hy h
        have key : ∀ x y, Relation.EqvGen
            (fun x y => ∃ e' ∈ insert e E, a e' = x ∧ b e' = y) x y →
            Relation.EqvGen (fun x y => ∃ e' ∈ E, (if a e' = b e then a e else a e') = x ∧
              (if b e' = b e then a e else b e') = y)
              (if x = b e then a e else x) (if y = b e then a e else y) := by
          intro x y h
          induction h with
          | rel x y h =>
            obtain ⟨e', he', rfl, rfl⟩ := h
            rcases mem_insert.1 he' with rfl | he'
            · rw [if_neg hab, if_pos rfl]
              exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ ⟨e', he', rfl, rfl⟩
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
        have := key x y (h2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) h)
        rwa [if_neg (ne_of_mem_erase hx), if_neg (ne_of_mem_erase hy)] at this
      obtain ⟨γ₀, hγ₀, hW⟩ := ih (𝒱.erase (b e)) _ _ h0' h1' h2'
      have himg : (𝒱.erase (b e)).image κ = 𝒱.image κ := by
        ext l
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          by_cases h : x = b e
          · exact ⟨a e, ⟨hab, hu⟩, by rw [h, hκ]⟩
          · exact ⟨x, ⟨h, hx⟩, rfl⟩
      have hfil : ∀ l, 𝒱.filter (fun x => κ x = l) =
          if κ (b e) = l then insert (b e) ((𝒱.erase (b e)).filter fun x => κ x = l)
          else (𝒱.erase (b e)).filter fun x => κ x = l := by
        intro l
        nth_rewrite 1 [← insert_erase hv]
        rw [filter_insert]
      have hnot : ∀ l, b e ∉ (𝒱.erase (b e)).filter fun x => κ x = l := by simp
      refine ⟨γ₀, ?_, ?_⟩
      · intro l hl
        have := hγ₀ l (himg ▸ hl)
        simp only [hρκ] at this
        rw [hfil, filter_insert, hκ]
        split_ifs with h
        · rw [card_insert_of_notMem (hnot l), card_insert_of_notMem (by simp [he])]
          omega
        · omega
      · intro W
        rw [loadSum_insert_of_ne hX 𝒱 a b W he hab hu hv, hW, himg]
        refine prod_congr rfl fun l _ => ?_
        have : ∑ x ∈ 𝒱.erase (b e) with κ x = l, (W x + if x = a e then W (b e) else 0) =
            ∑ x ∈ 𝒱 with κ x = l, W x := by
          rw [sum_add_distrib, sum_ite_eq', hfil]
          by_cases h : κ (b e) = l
          · rw [if_pos h, sum_insert (hnot l), if_pos, add_comm]
            exact mem_filter.2 ⟨mem_erase.2 ⟨hab, hu⟩, hκ.trans h⟩
          · rw [if_neg h, if_neg, add_zero]
            exact fun h' => h (hκ.symm.trans (mem_filter.1 h').2)
        rw [this]

/-- The number of ways to direct the edges in `E` so that every vertex in `𝒱` gets exactly one
mark. -/
def markSum (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) (E : Finset ι) : ℕ :=
  ∑ S ∈ E.powerset, ∏ x ∈ 𝒱, if markLoad a b W E S x = 1 then 1 else 0

/-- **Counting marked orientations.**  Let a graph have the vertices in `𝒱` and the edges in `E`,
the edge `e` joining `a e` and `b e`, and let `κ` label its connected components.  Then the number
of ways to direct the edges so that every vertex carries exactly one mark, a vertex `x` having
`W x` marks of its own and one for each edge directed towards it, is a product over the
components: a component with first Betti number `γ` contributes `2 ^ γ` if the marks of its
vertices and `γ` add up to `1`, and `0` otherwise. -/
theorem exists_markSum_eq (κ : V → Λ) (E : Finset ι) :
    ∀ (𝒱 : Finset V) (a b : ι → V),
      (∀ e ∈ E, a e ∈ 𝒱 ∧ b e ∈ 𝒱) → (∀ e ∈ E, κ (a e) = κ (b e)) →
      (∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y →
        Relation.EqvGen (fun x y => ∃ e ∈ E, a e = x ∧ b e = y) x y) →
      ∃ γ : Λ → ℕ,
        (∀ l ∈ 𝒱.image κ, γ l + #{x ∈ 𝒱 | κ x = l} = #{e ∈ E | κ (a e) = l} + 1) ∧
        ∀ W : V → ℕ, markSum 𝒱 a b W E =
          ∏ l ∈ 𝒱.image κ, if (∑ x ∈ 𝒱 with κ x = l, W x) + γ l = 1 then 2 ^ γ l else 0 := by
  intro 𝒱 a b h0 h1 h2
  obtain ⟨γ, hγ, hW⟩ := exists_loadSum_eq (X := fun n => if n = 1 then (1 : ℕ) else 0)
    (fun m n => by rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp; omega)
    κ E 𝒱 a b h0 h1 h2
  refine ⟨γ, hγ, fun W => (hW W).trans (prod_congr rfl fun l _ => ?_)⟩
  rw [mul_ite, mul_one, mul_zero]

end BarNatan
