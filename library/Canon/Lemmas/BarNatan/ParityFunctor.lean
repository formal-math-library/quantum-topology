/-
Lee's deformation of Khovanov's topological field theory.
-/
import Canon.Lemmas.BarNatan.KhovanovFunctor

/-!
# Lee's deformation of Khovanov's topological field theory

In Lee's deformation the multiplication has `x ^ 2 = 1` instead of `x ^ 2 = 0`: a component of
genus `g` with `m` marked loops has the factor `2 ^ g` when `g + m` is odd, and `0` otherwise.
The local relations `S`, `T` and `4Tu` still hold, so this is again an additive functor on
`Cob³/l(∅)`; it does not respect the degrees.

## Main definitions and results

* `BarNatan.exists_paritySum_eq`: the ways to direct the edges of a graph so that every vertex
  carries an odd number of marks.
* `BarNatan.parityFunctor : Cob3l 0 ⥤ ModuleCat ℤ`: Lee's field theory, an additive functor.
-/

open CategoryTheory

namespace BarNatan

section Count

open Finset

variable {V ι Λ : Type*} [DecidableEq V] [DecidableEq ι] [DecidableEq Λ]

/-- The number of ways to direct the edges in `E` so that every vertex in `𝒱` gets an odd number
of marks. -/
def paritySum (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) (E : Finset ι) : ℕ :=
  ∑ S ∈ E.powerset, ∏ x ∈ 𝒱, if markLoad a b W E S x % 2 = 1 then 1 else 0

/-- The count of odd orientations after adding an edge, which is directed one way or the other. -/
theorem paritySum_insert (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) {e : ι} {E : Finset ι}
    (he : e ∉ E) :
    paritySum 𝒱 a b W (insert e E) =
      ∑ S ∈ E.powerset, ((∏ x ∈ 𝒱, if (markLoad a b W E S x + (if a e = x then 1 else 0)) % 2 = 1
          then 1 else 0) +
        ∏ x ∈ 𝒱, if (markLoad a b W E S x + (if b e = x then 1 else 0)) % 2 = 1 then 1 else 0) := by
  rw [paritySum, sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  congr 1
  · exact prod_congr rfl fun x _ => by rw [markLoad_insert a b W he hS]
  · exact prod_congr rfl fun x _ => by rw [markLoad_insert_insert a b W he hS]

/-- A loop doubles the count of odd orientations and puts a mark on its vertex. -/
theorem paritySum_insert_of_eq (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) {e : ι} {E : Finset ι}
    (he : e ∉ E) (hab : a e = b e) :
    paritySum 𝒱 a b W (insert e E) =
      2 * paritySum 𝒱 a b (fun x => W x + if a e = x then 1 else 0) E := by
  rw [paritySum_insert 𝒱 a b W he, paritySum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [two_mul]
  congr 1
  · exact prod_congr rfl fun x _ => by rw [markLoad_add]
  · exact prod_congr rfl fun x _ => by rw [markLoad_add, hab]

/-- An edge with two different ends can be contracted in the count of odd orientations. -/
theorem paritySum_insert_of_ne (𝒱 : Finset V) (a b : ι → V) (W : V → ℕ) {e : ι} {E : Finset ι}
    (he : e ∉ E) (hab : a e ≠ b e) (ha : a e ∈ 𝒱) (hb : b e ∈ 𝒱) :
    paritySum 𝒱 a b W (insert e E) =
      paritySum (𝒱.erase (b e)) (fun i => if a i = b e then a e else a i)
        (fun i => if b i = b e then a e else b i)
        (fun x => W x + if x = a e then W (b e) else 0) E := by
  rw [paritySum_insert 𝒱 a b W he, paritySum]
  refine sum_congr rfl fun S _ => ?_
  have hu : a e ∈ 𝒱.erase (b e) := mem_erase.2 ⟨hab, ha⟩
  obtain ⟨R, h𝒱', h2, h1, hR⟩ : ∃ R : Finset V, 𝒱.erase (b e) = insert (a e) R ∧ a e ∉ R ∧
      b e ∉ insert (a e) R ∧ ∀ x ∈ R, x ≠ a e ∧ x ≠ b e :=
    ⟨(𝒱.erase (b e)).erase (a e), (insert_erase hu).symm, by simp, by simp [hab.symm],
      fun x hx => ⟨(mem_erase.1 hx).1, (mem_erase.1 (mem_erase.1 hx).2).1⟩⟩
  have h𝒱 : 𝒱 = insert (b e) (insert (a e) R) := by rw [← h𝒱', insert_erase hb]
  rw [h𝒱']
  rw [h𝒱, prod_insert h1, prod_insert h1, prod_insert h2, prod_insert h2,
    prod_insert h2, markLoad_contract a b W E S hab]
  have e1 : ∀ x ∈ R,
      (if (markLoad a b W E S x + (if a e = x then 1 else 0)) % 2 = 1 then 1 else 0 : ℕ) =
        if markLoad a b W E S x % 2 = 1 then 1 else 0 := fun x hx => by
    rw [if_neg (Ne.symm (hR x hx).1), add_zero]
  have e2 : ∀ x ∈ R,
      (if (markLoad a b W E S x + (if b e = x then 1 else 0)) % 2 = 1 then 1 else 0 : ℕ) =
        if markLoad a b W E S x % 2 = 1 then 1 else 0 := fun x hx => by
    rw [if_neg (Ne.symm (hR x hx).2), add_zero]
  have e3 : ∀ x ∈ R,
      (if markLoad (fun i => if a i = b e then a e else a i)
        (fun i => if b i = b e then a e else b i)
        (fun x => W x + if x = a e then W (b e) else 0) E S x % 2 = 1 then 1 else 0 : ℕ) =
        if markLoad a b W E S x % 2 = 1 then 1 else 0 := fun x hx => by
    rw [markLoad_contract_of_ne a b W E S (hR x hx).1 (hR x hx).2]
  rw [prod_congr rfl e1, prod_congr rfl e2, prod_congr rfl e3, if_neg hab, if_pos rfl,
    if_pos rfl, if_neg hab.symm]
  generalize markLoad a b W E S (a e) = m
  generalize markLoad a b W E S (b e) = n
  generalize (∏ x ∈ R, if markLoad a b W E S x % 2 = 1 then 1 else 0) = P
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp [Nat.add_mod, hm, hn]

/-- On a connected graph with first Betti number `γ` there are `2 ^ γ` odd orientations if the marks
and `γ` have an odd sum, and none otherwise. -/
theorem exists_paritySum_eq (κ : V → Λ) (E : Finset ι) :
    ∀ (𝒱 : Finset V) (a b : ι → V),
      (∀ e ∈ E, a e ∈ 𝒱 ∧ b e ∈ 𝒱) → (∀ e ∈ E, κ (a e) = κ (b e)) →
      (∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y →
        Relation.EqvGen (fun x y => ∃ e ∈ E, a e = x ∧ b e = y) x y) →
      ∃ γ : Λ → ℕ,
        (∀ l ∈ 𝒱.image κ, γ l + #{x ∈ 𝒱 | κ x = l} = #{e ∈ E | κ (a e) = l} + 1) ∧
        ∀ W : V → ℕ, paritySum 𝒱 a b W E =
          ∏ l ∈ 𝒱.image κ,
            if ((∑ x ∈ 𝒱 with κ x = l, W x) + γ l) % 2 = 1 then 2 ^ γ l else 0 := by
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
      rw [paritySum, powerset_empty, sum_singleton, prod_image hinj]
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
        rw [paritySum_insert_of_eq 𝒱 a b W he hab, hW]
        have hsum : ∀ l, ∑ x ∈ 𝒱 with κ x = l, (W x + if a e = x then 1 else 0) =
            (∑ x ∈ 𝒱 with κ x = l, W x) + if κ (a e) = l then 1 else 0 := by
          intro l
          rw [sum_add_distrib, sum_ite_eq]
          simp [hu]
        calc 2 * ∏ l ∈ 𝒱.image κ,
              (if ((∑ x ∈ 𝒱 with κ x = l, (W x + if a e = x then 1 else 0)) + γ₀ l) % 2 = 1
                then 2 ^ γ₀ l else 0)
            = (∏ l ∈ 𝒱.image κ, if κ (a e) = l then 2 else 1) * ∏ l ∈ 𝒱.image κ,
              (if ((∑ x ∈ 𝒱 with κ x = l, (W x + if a e = x then 1 else 0)) + γ₀ l) % 2 = 1
                then 2 ^ γ₀ l else 0) := by
              rw [prod_ite_eq, if_pos (mem_image_of_mem κ hu)]
          _ = ∏ l ∈ 𝒱.image κ, ((if κ (a e) = l then 2 else 1) *
              (if ((∑ x ∈ 𝒱 with κ x = l, (W x + if a e = x then 1 else 0)) + γ₀ l) % 2 = 1
                then 2 ^ γ₀ l else 0)) := prod_mul_distrib.symm
          _ = _ := prod_congr rfl fun l _ => by
              rw [hsum]
              by_cases h : κ (a e) = l
              · simp only [if_pos h, pow_succ, add_assoc, mul_ite, mul_zero]
                rw [mul_comm]
                congr 1
                rw [add_comm 1]
              · simp only [if_neg h, add_zero, one_mul]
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
        rw [paritySum_insert_of_ne 𝒱 a b W he hab hu hv, hW, himg]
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

end Count

namespace Cobordism

open Finset

variable {O O' O'' : Smoothing 0}

/-- The factor of a component of genus `g` with `m` marks in Lee's field theory: `2 ^ g` if `g + m`
is odd, and `0` otherwise. -/
def parityFactor (g m : ℕ) : ℤ := if (g + m) % 2 = 1 then 2 ^ g else 0

/-- The matrix entry of Lee's field theory on a cobordism: the product of the factors of its
components. -/
def parityEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : ℤ :=
  (∏ r ∈ univ.image C.cls, parityFactor (r.sup C.genus) (markCount S S' r)) *
    (C.closed.map fun g => parityFactor g 0).prod

section Glue

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The odd orientations on the pieces of a stack, counted over the glued components. -/
theorem exists_paritySum_pieces :
    ∃ γ : Finset (Mid O O' O'') → ℕ,
      (∀ K ∈ (C.pieces C').image (C.pieceLabel C'),
        γ K + #{x ∈ C.pieces C' | C.pieceLabel C' x = K} =
          #{l ∈ (univ : Finset O'.Loop) | C.pieceLabel C' (C.lowEnd O'' l) = K} + 1) ∧
      ∀ W : Piece O O' O'' → ℕ, paritySum (C.pieces C') (C.lowEnd O'') (C'.upEnd O) W univ =
        ∏ K ∈ (C.pieces C').image (C.pieceLabel C'),
          if ((∑ x ∈ C.pieces C' with C.pieceLabel C' x = K, W x) + γ K) % 2 = 1 then 2 ^ γ K
          else 0 := by
  refine exists_paritySum_eq (C.pieceLabel C') univ (C.pieces C') (C.lowEnd O'') (C'.upEnd O)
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

/-- The factor of a component, with the power of two split off. -/
theorem parityFactor_eq (g m : ℕ) :
    parityFactor g m = 2 ^ g * if (g + m) % 2 = 1 then 1 else 0 := by
  rw [parityFactor]
  split_ifs <;> simp

/-- The product of two matrix entries, in terms of the marks on the pieces of the stack. -/
theorem parityEntry_mul (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop) :
    parityEntry C S S' * parityEntry C' S' S'' =
      (C.closed.map fun g => parityFactor g 0).prod *
        (C'.closed.map fun g => parityFactor g 0).prod *
        (∏ x ∈ C.pieces C', (2 : ℤ) ^ C.pieceGenus C' x) *
        ((∏ x ∈ C.pieces C', if markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' x % 2 = 1
            then 1 else 0 : ℕ) :
          ℤ) := by
  have e1 : ∏ r ∈ univ.image C.cls, parityFactor (r.sup C.genus) (markCount S S' r) =
      (∏ r ∈ univ.image C.cls, (2 : ℤ) ^ C.pieceGenus C' (Sum.inl r)) *
        ((∏ r ∈ univ.image C.cls, if markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inl r) % 2 = 1
            then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [C.markLoad_inl C' S S' S'' hr, parityFactor_eq, pieceGenus]
    split_ifs <;> simp
  have e2 : ∏ r ∈ univ.image C'.cls, parityFactor (r.sup C'.genus) (markCount S' S'' r) =
      (∏ r ∈ univ.image C'.cls, (2 : ℤ) ^ C.pieceGenus C' (Sum.inr r)) *
        ((∏ r ∈ univ.image C'.cls, if markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' (Sum.inr r) % 2 = 1
            then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [C.markLoad_inr C' S S' S'' hr, parityFactor_eq, pieceGenus]
    split_ifs <;> simp
  rw [parityEntry, parityEntry, e1, e2, pieces, prod_disjSum, prod_disjSum, Nat.cast_mul]
  ring

/-- The sum over the middle states of the products of two matrix entries. -/
theorem sum_parityEntry_mul (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, parityEntry C S S' * parityEntry C' S' S'' =
      (C.closed.map fun g => parityFactor g 0).prod *
        (C'.closed.map fun g => parityFactor g 0).prod *
        (∏ x ∈ C.pieces C', (2 : ℤ) ^ C.pieceGenus C' x) *
        (paritySum (C.pieces C') (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ : ℕ) := by
  rw [paritySum, Nat.cast_sum, mul_sum, powerset_univ]
  exact sum_congr rfl fun S' _ => C.parityEntry_mul C' S S' S''

/-- That sum is a product over the glued components. -/
theorem sum_parityEntry_mul_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, parityEntry C S S' * parityEntry C' S' S'' =
      (C.closed.map fun g => parityFactor g 0).prod *
        (C'.closed.map fun g => parityFactor g 0).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          parityFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
  obtain ⟨γ, hγ, hW⟩ := C.exists_paritySum_pieces C'
  rw [sum_parityEntry_mul, hW, prod_pieces_pow, Nat.cast_prod, mul_assoc, ← prod_mul_distrib]
  rw [image_pieceLabel] at hγ ⊢
  congr 1
  refine prod_congr rfl fun K hK => ?_
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  rw [sum_add_distrib, sum_pieceMarks, C.glueGenus_eq_sum_add C' z (γ _) (hγ _ hK), parityFactor]
  generalize (∑ x ∈ C.pieces C' with C.pieceLabel C' x = C.glueCls C' z, C.pieceGenus C' x) = G
  split_ifs with h1 h2 h2
  · push_cast
    rw [pow_add]
  · omega
  · omega
  · simp

/-- A matrix entry of a composite, as a product over the glued components. -/
theorem parityEntry_comp_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    parityEntry (C.comp C') S S'' =
      (C.closed.map fun g => parityFactor g 0).prod *
        (C'.closed.map fun g => parityFactor g 0).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          parityFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
  have hcl : ((C.comp C').closed.map fun g => parityFactor g 0).prod =
      (C.closed.map fun g => parityFactor g 0).prod *
        (C'.closed.map fun g => parityFactor g 0).prod *
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K,
          parityFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
        (C.glueGenus C')).map fun g => parityFactor g 0).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    rw [Function.comp_apply, stackMarks_eq_zero S S'' (mem_filter.1 hK).2]
  have hop : ∏ r ∈ univ.image (C.comp C').cls,
      parityFactor (r.sup (C.comp C').genus) (markCount S S'' r) =
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K,
          parityFactor (C.glueGenus C' K) (stackMarks O' S S'' K) := by
    rw [image_cls_comp, prod_image fun K₁ h₁ K₂ h₂ h => C.keptPorts_injOn C' h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    rw [C.sup_genus_keptPorts C' hx, markCount_keptPorts]
  rw [parityEntry, hcl, hop, ← prod_filter_mul_prod_filter_not (univ.image (C.glueCls C'))
    (fun K => ∀ x, keepPort O' x ∉ K)]
  ring

end Glue

/-- The gluing law of Lee's field theory. -/
theorem parityEntry_comp (C : Cobordism O O') (C' : Cobordism O' O'') (S : Finset O.Loop)
    (S'' : Finset O''.Loop) :
    parityEntry (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, parityEntry C S S' * parityEntry C' S' S'' := by
  rw [parityEntry_comp_eq, sum_parityEntry_mul_eq]

/-- The matrix of the product cobordism is the identity matrix. -/
theorem parityEntry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    parityEntry (Cobordism.id O) S S' = if S = S' then 1 else 0 := by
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
  rw [parityEntry, image_cls_id, prod_image (fun _ _ _ _ h => hinj h), hclosed,
    Multiset.map_zero, Multiset.prod_zero, mul_one]
  have key : ∀ l : O.Loop, parityFactor
      (({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)).sup
        (Cobordism.id O).genus)
      (markCount S S' {Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)}) =
      if (l ∈ S ↔ l ∈ S') then 1 else 0 := by
    intro l
    have hg : ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)).sup
        (Cobordism.id O).genus = 0 :=
      le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
    rw [hg, parityFactor, markCount]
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

/-- The relation `S` for Lee's matrices. -/
theorem parityEntry_eq_zero_of_zero_mem_closed (C : Cobordism O O') (h : 0 ∈ C.closed)
    (S : Finset O.Loop) (S' : Finset O'.Loop) : parityEntry C S S' = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨0, h, rfl⟩))

/-- One more closed component multiplies the matrix by the value of that surface. -/
theorem parityEntry_cons_closed (C : Cobordism O O') (g : ℕ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    parityEntry { C with closed := g ::ₘ C.closed } S S' =
      parityFactor g 0 * parityEntry C S S' := by
  change (∏ r ∈ univ.image C.cls, parityFactor (r.sup C.genus) (markCount S S' r)) *
    ((g ::ₘ C.closed).map fun g => parityFactor g 0).prod = _
  rw [Multiset.map_cons, Multiset.prod_cons, parityEntry]
  ring

/-- The matrix entries of a cobordism whose components are the fibres of a labelling of ports. -/
theorem parityEntry_eq_prod_label {L : Type*} [DecidableEq L] (C : Cobordism O O')
    (f : Port O O' → L) (g : L → ℕ) (hf : ∀ x y, C.rel.r x y ↔ f x = f y)
    (hg : ∀ x, C.genus x = g (f x)) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    parityEntry C S S' =
      (∏ c ∈ univ.image f, parityFactor (g c)
        (#{l ∈ S | f (Sum.inr (Sum.inl l)) = c} + #{l ∈ S'ᶜ | f (Sum.inr (Sum.inr l)) = c})) *
        (C.closed.map fun g => parityFactor g 0).prod := by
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
  rw [parityEntry, himg, prod_image hinj]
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

/-- The contribution of a tube and two disks to a matrix entry. -/
def parityTubeFactor (a b : Fin 4) (T : Finset (Fin 4)) : ℤ :=
  ∏ j ∈ univ.image fun j => if j = b then a else j,
    parityFactor 0 #{j' ∈ Tᶜ | (if j' = b then a else j') = j}

/-- The relation `4Tu` for these contributions. -/
theorem parityTubeFactor_fourTu (T : Finset (Fin 4)) :
    parityTubeFactor 0 1 T + parityTubeFactor 2 3 T =
      parityTubeFactor 0 2 T + parityTubeFactor 1 3 T := by
  revert T
  decide

/-- The matrix entries of a cobordism made of a product, a tube and two disks. -/
theorem parityEntry_tube (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (a b : Fin 4) (C : Cobordism O O')
    (hrel : ∀ x y, C.rel.r x y ↔ tubeLab e a b x = tubeLab e a b y) (hgenus : ∀ x, C.genus x = 0)
    (hclosed : C.closed = 0) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    parityEntry C S S' =
      (∏ l : O.Loop, parityFactor 0 (#{l' ∈ S | l' = l} + #{m ∈ S'ᶜ | e m = Sum.inl l})) *
        parityTubeFactor a b (univ.filter fun j => e.symm (Sum.inr j) ∈ S') := by
  rw [parityEntry_eq_prod_label C (tubeLab e a b) (fun _ => 0) hrel hgenus, hclosed,
    Multiset.map_zero, Multiset.prod_zero, mul_one, image_tubeLab, prod_disjSum, parityTubeFactor]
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

/-- The relation `4Tu` for Lee's matrices. -/
theorem parityEntry_fourTu (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (T : Fin 4 → Fin 4 → Cobordism O O')
    (hrel : ∀ a b x y, (T a b).rel.r x y ↔ tubeLab e a b x = tubeLab e a b y)
    (hgenus : ∀ a b x, (T a b).genus x = 0) (hclosed : ∀ a b, (T a b).closed = 0)
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    parityEntry (T 0 1) S S' + parityEntry (T 2 3) S S' =
      parityEntry (T 0 2) S S' + parityEntry (T 1 3) S S' := by
  rw [parityEntry_tube e 0 1 _ (hrel 0 1) (hgenus 0 1) (hclosed 0 1),
    parityEntry_tube e 2 3 _ (hrel 2 3) (hgenus 2 3) (hclosed 2 3),
    parityEntry_tube e 0 2 _ (hrel 0 2) (hgenus 0 2) (hclosed 0 2),
    parityEntry_tube e 1 3 _ (hrel 1 3) (hgenus 1 3) (hclosed 1 3), ← mul_add, ← mul_add,
    parityTubeFactor_fourTu]

/-- The relation `4Tu` for Lee's matrices, followed by a cobordism. -/
theorem parityEntry_fourTu_comp (e : O'.Loop ≃ O.Loop ⊕ Fin 4)
    (T : Fin 4 → Fin 4 → Cobordism O O')
    (hrel : ∀ a b x y, (T a b).rel.r x y ↔ tubeLab e a b x = tubeLab e a b y)
    (hgenus : ∀ a b x, (T a b).genus x = 0) (hclosed : ∀ a b, (T a b).closed = 0)
    (D : Cobordism O' O'') (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    parityEntry ((T 0 1).comp D) S S'' + parityEntry ((T 2 3).comp D) S S'' =
      parityEntry ((T 0 2).comp D) S S'' + parityEntry ((T 1 3).comp D) S S'' := by
  rw [parityEntry_comp, parityEntry_comp, parityEntry_comp, parityEntry_comp,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S' _ => ?_
  rw [← add_mul, ← add_mul, parityEntry_fourTu e T hrel hgenus hclosed]

/-- The matrix of Lee's field theory on a formal combination of cobordisms. -/
noncomputable def parityMatrix (O O' : Smoothing 0) :
    (Cobordism O O' →₀ ℤ) →+ Matrix (Finset O.Loop) (Finset O'.Loop) ℤ :=
  (Finsupp.linearCombination ℤ fun C : Cobordism O O' => Matrix.of (parityEntry C)).toAddMonoidHom

/-- The matrix of a multiple of a cobordism. -/
theorem parityMatrix_single (C : Cobordism O O') (n : ℤ) :
    parityMatrix O O' (Finsupp.single C n) = n • Matrix.of (parityEntry C) :=
  Finsupp.linearCombination_single ℤ n C

/-- The entries of the matrix of a multiple of a cobordism. -/
theorem parityMatrix_single_apply (C : Cobordism O O') (n : ℤ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    parityMatrix O O' (Finsupp.single C n) S S' = n * parityEntry C S S' := by
  rw [parityMatrix_single]
  rfl

/-- The matrix of a composite is the product of the matrices. -/
theorem parityMatrix_comp (f : Cobordism O O' →₀ ℤ) (g : Cobordism O' O'' →₀ ℤ) :
    parityMatrix O O''
        (f.sum fun C r => g.sum fun C' s => Finsupp.single (C.comp C') (r * s)) =
      parityMatrix O O' f * parityMatrix O' O'' g := by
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
      rw [Finsupp.sum_single_index (by simp), parityMatrix_single, parityMatrix_single,
        parityMatrix_single, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ext S S''
      rw [Matrix.mul_apply]
      exact parityEntry_comp C C' S S''

/-- The matrix of a product cobordism is the identity matrix. -/
theorem parityMatrix_single_id (O : Smoothing 0) :
    parityMatrix O O (Finsupp.single (Cobordism.id O) 1) = 1 := by
  rw [parityMatrix_single, one_smul]
  ext S S'
  rw [Matrix.one_apply]
  exact parityEntry_id O S S'

end Cobordism

/-- The matrix of Lee's field theory on the formal combinations of cobordisms of `Cob3`. -/
noncomputable def Cob3.parityMatrix (O O' : Smoothing 0) :
    (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ Matrix (Finset O.Loop) (Finset O'.Loop) ℤ :=
  Cobordism.parityMatrix O O'

/-- The matrix of a cobordism has Lee's entries. -/
theorem Cob3.parityMatrix_freeMk {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    Cob3.parityMatrix O O' (Cob3.freeMk C) S S' = Cobordism.parityEntry C S S' :=
  (Cobordism.parityMatrix_single_apply C 1 S S').trans (one_mul _)

/-- Lee's matrices are functorial. -/
theorem Cob3.parityMatrix_comp {O O' O'' : Smoothing 0} (f : Cob3.freeOf O ⟶ Cob3.freeOf O')
    (g : Cob3.freeOf O' ⟶ Cob3.freeOf O'') :
    Cob3.parityMatrix O O'' (f ≫ g) = Cob3.parityMatrix O O' f * Cob3.parityMatrix O' O'' g :=
  Cobordism.parityMatrix_comp f g

/-- The matrix of an identity is the identity matrix. -/
theorem Cob3.parityMatrix_id (O : Smoothing 0) :
    Cob3.parityMatrix O O (𝟙 (Cob3.freeOf O)) = 1 :=
  Cobordism.parityMatrix_single_id O

/-- Lee's matrices vanish on the local relations. -/
theorem Cob3.parityMatrix_eq_zero_of_mem_localGen {O O' : Smoothing 0}
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    Cob3.parityMatrix O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · ext S S'
    rw [Cob3.parityMatrix_freeMk]
    exact Cobordism.parityEntry_eq_zero_of_zero_mem_closed C hC S S'
  · ext S S'
    rw [map_sub, map_add, Matrix.sub_apply, Matrix.add_apply, Cob3.parityMatrix_freeMk,
      Cob3.parityMatrix_freeMk,
      show Cobordism.parityEntry (C.addClosed 1) S S' =
        Cobordism.parityFactor 1 0 * Cobordism.parityEntry C S S' from
        Cobordism.parityEntry_cons_closed C 1 S S']
    change (2 : ℤ) * _ - _ = 0
    ring
  · ext S S'
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, map_add, map_neg, Matrix.add_apply, Matrix.neg_apply,
      Cob3.parityMatrix_freeMk, Matrix.zero_apply]
    have h := Cobordism.parityEntry_fourTu_comp (Equiv.refl (O.Loop ⊕ Fin 4))
      (fun a b => Cobordism.tube O a b)
      (fun a b x y => by
        change tubeLabel O a b x = tubeLabel O a b y ↔ _
        rw [tubeLabel_eq_inr_tubeLab, tubeLabel_eq_inr_tubeLab]
        exact Sum.inr_injective.eq_iff)
      (fun _ _ _ => rfl) (fun _ _ => rfl) D S S'
    omega

/-- Combinations related by the local relations have the same matrix. -/
theorem Cob3.parityMatrix_eq_of_localRel {O O' : Smoothing 0}
    (f g : Cob3.freeOf O ⟶ Cob3.freeOf O') (h : localRel 0 f g) :
    Cob3.parityMatrix O O' f = Cob3.parityMatrix O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => Cob3.parityMatrix O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    have h1 : Cob3.parityMatrix O O' (a ≫ x ≫ b) =
        Cob3.parityMatrix O P a * (Cob3.parityMatrix P P' x * Cob3.parityMatrix P' O' b) := by
      rw [Cob3.parityMatrix_comp, Cob3.parityMatrix_comp]
    rw [h1, Cob3.parityMatrix_eq_zero_of_mem_localGen hx, Matrix.zero_mul, Matrix.mul_zero]
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

/-- Lee's field theory on formal combinations of cobordisms. -/
noncomputable def parityFree : Free ℤ (Cob3 0) ⥤ ModuleCat ℤ where
  obj X := ModuleCat.of ℤ (Finset (Cob3.smoothing X).Loop → ℤ)
  map {X Y} f := ModuleCat.ofHom
    (Matrix.vecMulLinear (Cob3.parityMatrix (Cob3.smoothing X) (Cob3.smoothing Y) f))
  map_id X :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3.parityMatrix_id (Cob3.smoothing X))).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_one v))
  map_comp {X Y Z} f g :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3.parityMatrix_comp (O := Cob3.smoothing X) (O' := Cob3.smoothing Y)
        (O'' := Cob3.smoothing Z) f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => (Matrix.vecMul_vecMul v _ _).symm))

/-- **Lee's field theory** on `Cob3l 0`: the deformation `x ^ 2 = 1` of Khovanov's. -/
noncomputable def parityFunctor : Cob3l 0 ⥤ ModuleCat ℤ :=
  CategoryTheory.Quotient.lift (localRel 0) parityFree fun X Y f g h =>
    congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3.parityMatrix_eq_of_localRel (O := Cob3.smoothing X) (O' := Cob3.smoothing Y) f g h)

/-- A cobordism acts by its matrix of `Cobordism.parityEntry`. -/
theorem parityFunctor_map_homMk {O O' : Smoothing 0} (C : Cobordism O O')
    (v : Finset O.Loop → ℤ) (S' : Finset O'.Loop) :
    (parityFunctor.map (Cob3l.homMk C)).hom v S' =
      ∑ S, v S * Cobordism.parityEntry C S S' := by
  change (Matrix.vecMulLinear (Cob3.parityMatrix O O' (Cob3.freeMk C))) v S' = _
  rw [Matrix.vecMulLinear_apply]
  exact Finset.sum_congr rfl fun S _ => congrArg (v S * ·) (Cob3.parityMatrix_freeMk C S S')

/-- Lee's field theory is additive on formal combinations of cobordisms. -/
instance parityFree_additive : parityFree.Additive where
  map_add {X Y f g} :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (map_add (Cob3.parityMatrix (Cob3.smoothing X) (Cob3.smoothing Y)) f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_add _ _ v))

/-- Lee's field theory is an additive functor. -/
instance parityFunctor_additive : parityFunctor.Additive :=
  have : (CategoryTheory.Quotient.functor (localRel 0) ⋙ parityFunctor).Additive :=
    { map_add := fun {_ _ f g} => parityFree.map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (localRel 0))
    parityFunctor

end BarNatan
