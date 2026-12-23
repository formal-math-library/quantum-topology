import Canon.AlgebraicTopology.Quasicategory.Complicial.HigherSaturated
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The nerve of a preorder with only the identities thin

With all simplices of dimension above one and only the identities among the edges thin, the nerve
of a preorder is a complicial set. It is saturated exactly when the preorder is a partial order,
since otherwise it has isomorphisms that are not thin.
-/

universe u

open CategoryTheory Simplicial MorphismProperty Opposite SSet SSet.Stratified

namespace ComplementaryLemmas

variable {P : Type u} [Preorder P]

/-- The `i`-th vertex of a simplex of the nerve. -/
abbrev nerveVertex {m : SimplexCategoryᵒᵖ} (x : (nerve P).obj m) (i : Fin (m.unop.len + 1)) : P :=
  Functor.obj (C := Fin (m.unop.len + 1)) x i

/-- Simplices of the nerve with the same vertices are equal. -/
theorem nerve_ext {m : SimplexCategoryᵒᵖ} {x y : (nerve P).obj m}
    (h : ∀ i, nerveVertex x i = nerveVertex y i) : x = y :=
  CategoryTheory.Functor.ext (C := Fin (m.unop.len + 1)) h fun _ _ _ ↦ Subsingleton.elim _ _

/-- The vertices of a simplex of the nerve form a chain. -/
theorem nerveVertex_mono {m : SimplexCategoryᵒᵖ} (x : (nerve P).obj m) : Monotone (nerveVertex x) :=
  fun _ _ h ↦ leOfHom (CategoryTheory.Functor.map (C := Fin (m.unop.len + 1)) x (homOfLE h))

variable (P) in
/-- The nerve of a preorder in which the thin edges are the identities and all simplices of
dimension above one are thin. -/
def identityMarkedNerve : Stratified.{u} where
  toSSet := nerve P
  thin m := {x | m = 0 → nerveVertex x 0 = nerveVertex x (Fin.last _)}
  degenerate_subset m x hx := by
    rintro rfl
    rw [SSet.mem_degenerate_iff] at hx
    obtain ⟨k, hk, f, -, y, rfl⟩ := hx
    obtain rfl : k = 0 := by omega
    exact congrArg (nerveVertex y) (Subsingleton.elim (α := Fin 1) _ _)

/-- The simplex of the nerve with given vertices, as a map. -/
def nerveMapOfMonotone {n : ℕ} {v : Fin (n + 1) → P} (hv : Monotone v) : Δ[n] ⟶ nerve P :=
  yonedaEquiv.symm (hv.functor : ComposableArrows P n)

/-- A map from a subcomplex of a simplex to the nerve is given by its values at vertices. -/
theorem nerveVertex_app {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex} (f : (A : SSet.{u}) ⟶ nerve P)
    {m : SimplexCategoryᵒᵖ} (x : (A : SSet.{u}).obj m) (i : Fin (m.unop.len + 1))
    {a : Fin (n + 1)} (ha : stdSimplex.asOrderHom x.1 i = a)
    (h : stdSimplex.const n a (op ⦋0⦌) ∈ A.obj _) :
    nerveVertex (f.app m x) i = nerveVertex (f.app (op ⦋0⦌) ⟨_, h⟩) 0 := by
  subst ha
  have h1 := congrArg (fun y ↦ nerveVertex y 0)
    (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ m.unop i).op x)
  refine Eq.trans h1.symm (congrArg (fun y ↦ nerveVertex (f.app (op ⦋0⦌) y) 0) (Subtype.ext ?_))
  exact stdSimplex.ext _ _ fun _ ↦ rfl

/-- An edge of the horn: its vertices miss a vertex other than the `k`-th. -/
theorem edge_mem_horn {n : ℕ} {k i j l : Fin (n + 1)} (h : i ≤ j) (hk : l ≠ k) (hi : l ≠ i)
    (hj : l ≠ j) :
    stdSimplex.edge n i j h ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_horn_iff_notMem_range]
  refine ⟨l, hk, ?_⟩
  rintro ⟨a, rfl⟩
  fin_cases a
  exacts [hi rfl, hj rfl]

/-- Maps to the nerve with the same values at vertices are equal. -/
theorem hom_ext_nerve {X : SSet.{u}} {f g : X ⟶ nerve P}
    (h : ∀ m x i, nerveVertex (f.app m x) i = nerveVertex (g.app m x) i) : f = g :=
  NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ nerve_ext (h m x))

/-- A map to the nerve from a horn extends to the simplex if it sends the edges that are thin in the
admissible simplex to identities. -/
theorem exists_extension_horn {n : ℕ} {k : Fin (n + 2)} (f : (Λ[n + 1, k] : SSet.{u}) ⟶ nerve P)
    (hf : ∀ x : (Λ[n + 1, k] : SSet.{u}) _⦋1⦌,
      (∀ i : Fin (n + 2), (i : ℕ) + 1 = k ∨ i = k ∨ (i : ℕ) = k + 1 → i ∈ Set.range x.1) →
        nerveVertex (f.app _ x) 0 = nerveVertex (f.app _ x) 1) :
    ∃ (v : Fin (n + 2) → P) (hv : Monotone v), Λ[n + 1, k].ι ≫ nerveMapOfMonotone hv = f ∧
      ∀ a b, a ≤ b → (∀ i : Fin (n + 2), (i : ℕ) + 1 = k ∨ i = k ∨ (i : ℕ) = k + 1 →
        i = a ∨ i = b) → v a = v b := by
  obtain _ | n := n
  · have hk : stdSimplex.const 1 k (op ⦋0⦌) ∈ (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := by
      rw [mem_horn_iff_notMem_range]
      have h : ∀ k : Fin 2, 1 - k ≠ k := by decide
      exact ⟨1 - k, h k, fun ⟨_, h'⟩ ↦ h k h'.symm⟩
    refine ⟨fun _ ↦ nerveVertex (f.app (op ⦋0⦌) ⟨_, hk⟩) 0, monotone_const, ?_, fun _ _ _ _ ↦ rfl⟩
    refine hom_ext_nerve fun m x i ↦ ?_
    have hx : stdSimplex.asOrderHom x.1 i = k := by
      obtain ⟨j, hj, hx⟩ := (mem_horn_iff_notMem_range x.1 k).1 x.2
      have h : ∀ a j k : Fin 2, j ≠ k → a ≠ j → a = k := by decide
      exact h _ _ _ hj fun h ↦ hx ⟨i, h⟩
    exact (nerveVertex_app f x i hx hk).symm
  · have hv0 (i : Fin (n + 3)) : stdSimplex.const (n + 2) i (op ⦋0⦌) ∈
        (Λ[n + 2, k] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _ := by
      rw [horn_obj_eq_univ k 0 (by omega)]; trivial
    let v (i : Fin (n + 3)) : P := nerveVertex (f.app (op ⦋0⦌) ⟨_, hv0 i⟩) 0
    have hv {m} (x : (Λ[n + 2, k] : SSet.{u}).obj m) (i) :
        nerveVertex (f.app _ x) i = v (stdSimplex.asOrderHom x.1 i) :=
      nerveVertex_app f x i rfl (hv0 _)
    have hedge {i j l : Fin (n + 3)} (h : i ≤ j) (hk : l ≠ k) (hi : l ≠ i) (hj : l ≠ j) :
        v i ≤ v j :=
      (hv ⟨_, edge_mem_horn h hk hi hj⟩ (0 : Fin 2)).symm.trans_le
        ((nerveVertex_mono _ (show (0 : Fin 2) ≤ 1 by decide)).trans_eq (hv _ _))
    have hthin {a b : Fin (n + 3)} (h : a ≤ b) (hab : ∀ i : Fin (n + 3), (i : ℕ) + 1 = k ∨ i = k ∨
        (i : ℕ) = k + 1 → i = a ∨ i = b) : v a = v b := by
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b})
        (t := (Finset.univ : Finset (Fin (n + 3)))) (by
          have := Finset.card_le_two (a := a) (b := b)
          simp
          omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have hlk : l ≠ k := fun h ↦ (hab l (Or.inr (Or.inl h))).elim hl.1 hl.2
      refine (hv ⟨_, edge_mem_horn h hlk hl.1 hl.2⟩ (0 : Fin 2)).symm.trans
        ((hf _ fun i hi ↦ ?_).trans (hv _ _))
      rcases hab i hi with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    refine ⟨v, fun i j hij ↦ ?_, hom_ext_nerve fun m x i ↦ (hv x i).symm, fun _ _ ↦ hthin⟩
    by_cases hl : ∃ l, l ≠ k ∧ l ≠ i ∧ l ≠ j
    · obtain ⟨l, hk, hi, hj⟩ := hl
      exact hedge hij hk hi hj
    · obtain rfl : n = 0 := by
        by_contra hn
        obtain ⟨l, -, hl'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {k, i, j})
          (t := (Finset.univ : Finset (Fin (n + 3)))) (by
            have := Finset.card_le_three (a := k) (b := i) (c := j)
            simp only [Finset.card_univ, Fintype.card_fin]
            omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl'
        exact hl ⟨l, hl'⟩
      have key : ∀ k i j : Fin 3, i ≤ j → (¬ ∃ l, l ≠ k ∧ l ≠ i ∧ l ≠ j) →
          (k = 0 ∧ i = 1 ∧ j = 2) ∨ (k = 1 ∧ i = 0 ∧ j = 2) ∨ (k = 2 ∧ i = 0 ∧ j = 1) := by decide
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := key k i j hij hl
      · exact (hthin (a := 0) (b := 1) (by decide) (by decide)).symm.trans_le
          (hedge (l := 1) (by decide) (by decide) (by decide) (by decide))
      · exact (hedge (j := 1) (l := 2) (by decide) (by decide) (by decide) (by decide)).trans
          (hedge (l := 0) (by decide) (by decide) (by decide) (by decide))
      · exact (hedge (j := 2) (l := 1) (by decide) (by decide) (by decide) (by decide)).trans_eq
          (hthin (a := 1) (b := 2) (by decide) (by decide)).symm

/-- A map from a simplex to the nerve is given by its values at vertices. -/
theorem nerveVertex_stdSimplex {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ nerve P) {m : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj m) (i : Fin (m.unop.len + 1)) :
    nerveVertex (f.app m x) i =
      nerveVertex (f.app (op ⦋0⦌) (stdSimplex.const n (stdSimplex.asOrderHom x i) _)) 0 :=
  (congrArg (fun y ↦ nerveVertex y 0)
    (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ m.unop i).op x)).symm.trans
    (congrArg (fun y ↦ nerveVertex (f.app (op ⦋0⦌) y) 0) (stdSimplex.ext _ _ fun _ ↦ rfl))

/-- If the edges that are thin in `Δ_k[2]'` go to identities, then every edge of `Δ[2]` does. -/
theorem edge_eq_of_thin {k : Fin 3} (f : (Δ[2] : SSet.{u}) ⟶ nerve P)
    (hf : ∀ x : (Δ[2] : SSet.{u}) _⦋1⦌,
      ((∀ i : Fin 3, (i : ℕ) + 1 = k ∨ i = k ∨ (i : ℕ) = k + 1 → i ∈ Set.range x) ∨
        ∃ j ∈ {j : Fin 3 | (j : ℕ) + 1 = k ∨ (j : ℕ) = k + 1}, Set.range x = {j}ᶜ) →
        nerveVertex (f.app _ x) 0 = nerveVertex (f.app _ x) 1)
    (x : (Δ[2] : SSet.{u}) _⦋1⦌) : nerveVertex (f.app _ x) 0 = nerveVertex (f.app _ x) 1 := by
  let v (a : Fin 3) : P := nerveVertex (f.app (op ⦋0⦌) (stdSimplex.const 2 a _)) 0
  have hthin {a b : Fin 3} (h : a ≤ b)
      (hab : (∀ i : Fin 3, (i : ℕ) + 1 = k ∨ i = k ∨ (i : ℕ) = k + 1 → i = a ∨ i = b) ∨
        ∃ j : Fin 3, ((j : ℕ) + 1 = k ∨ (j : ℕ) = k + 1) ∧ ∀ i, (i = a ∨ i = b) ↔ i ≠ j) :
      v a = v b := by
    have hr (i : Fin 3) : i ∈ Set.range (stdSimplex.edge.{u} 2 a b h) ↔ i = a ∨ i = b := by
      constructor
      · rintro ⟨t, rfl⟩
        fin_cases t
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    refine (nerveVertex_stdSimplex f (stdSimplex.edge.{u} 2 a b h) (0 : Fin 2)).symm.trans
      ((hf _ ?_).trans (nerveVertex_stdSimplex f _ _))
    refine hab.imp (fun h i hi ↦ (hr i).2 (h i hi)) fun ⟨j, hj, h⟩ ↦ ⟨j, hj, ?_⟩
    ext i
    exact (hr i).trans (h i)
  have h : ∀ a b, v a = v b := by
    have h01 := hthin (a := 0) (b := 1) (by decide)
    have h12 := hthin (a := 1) (b := 2) (by decide)
    have h02 := hthin (a := 0) (b := 2) (by decide)
    have : v 0 = v 1 ∧ v 1 = v 2 := by
      clear_value v
      clear hf hthin
      fin_cases k
      · have := h01 (by decide)
        exact ⟨this, this.symm.trans (h02 (by decide))⟩
      · exact ⟨h01 (by decide), h12 (by decide)⟩
      · have := h12 (by decide)
        exact ⟨(h02 (by decide)).trans this.symm, this⟩
    intro a b
    fin_cases a <;> fin_cases b <;> simp [this.1, this.2]
  exact (nerveVertex_stdSimplex f x _).trans ((h _ _).trans (nerveVertex_stdSimplex f x _).symm)

/-- The nerve of a preorder is complicial when only the identities among its edges are thin. -/
theorem isComplicial_identityMarkedNerve : (identityMarkedNerve P).IsComplicial := by
  rintro A B j (⟨⟨n, k⟩⟩ | ⟨⟨n, k⟩⟩) f
  · obtain ⟨v, hv, h, hthin⟩ := exists_extension_horn f.hom fun x hx ↦
      f.map_thin 0 x (Or.inr (Or.inl hx)) rfl
    refine ⟨⟨nerveMapOfMonotone hv, ?_⟩, Hom.ext h⟩
    rintro m x (hx | hx | ⟨_, h, _⟩) rfl
    · exact (identityMarkedNerve P).degenerate_subset 0 (degenerate_app_apply hx _) rfl
    · refine hthin _ _ (stdSimplex.monotone_apply x (Fin.zero_le 1)) fun i hi ↦ ?_
      obtain ⟨a, rfl⟩ := hx i hi
      change Fin 2 at a
      fin_cases a
      exacts [Or.inl rfl, Or.inr rfl]
    · exact h.elim
  · refine ⟨⟨f.hom, ?_⟩, Hom.ext (Category.id_comp _)⟩
    rintro m x (hx | hx | ⟨c, -, hc⟩) rfl
    · exact f.map_thin 0 x (Or.inl hx) rfl
    · exact f.map_thin 0 x (Or.inr (Or.inl hx)) rfl
    change (Δ[n + 2] : SSet.{u}) _⦋1⦌ at x
    obtain rfl : n = 0 := by
      have h1 : (Finset.univ : Finset (Fin (n + 3))) ⊆ {c, x 0, x 1} := fun a _ ↦ by
        by_cases ha : a = c
        · exact ha ▸ Finset.mem_insert_self _ _
        · obtain ⟨t, rfl⟩ : a ∈ Set.range x := by rw [hc]; exact ha
          fin_cases t <;> simp
      have h2 := Finset.card_le_card h1
      rw [Finset.card_univ, Fintype.card_fin] at h2
      have h3 := Finset.card_le_three (a := c) (b := x 0) (c := x 1)
      omega
    exact edge_eq_of_thin f.hom (fun y hy ↦ f.map_thin 0 y (Or.inr hy) rfl) x

/-- The vertices of an edge. -/
theorem mem_range_edge {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) (i : Fin (n + 1)) :
    i ∈ Set.range (stdSimplex.edge.{u} n a b h) ↔ i = a ∨ i = b := by
  constructor
  · rintro ⟨t, rfl⟩
    fin_cases t
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- An edge with more than one vertex in the tetrahedron of the join is an edge of it. -/
theorem exists_eq_of_nontrivial {a b : ℕ} {x : (Δ[a + 3 + b] : SSet.{u}) _⦋1⦌}
    (h : {i : Fin 4 | (⟨a + i, by omega⟩ : Fin (a + 3 + b + 1)) ∈ Set.range x}.Nontrivial) :
    ∃ i j : Fin 4, x 0 = ⟨a + i, by omega⟩ ∧ x 1 = ⟨a + j, by omega⟩ ∧
      {i : Fin 4 | (⟨a + i, by omega⟩ : Fin (a + 3 + b + 1)) ∈ Set.range x} = {i, j} := by
  have key (i j : Fin 4) (h0 : x 0 = ⟨a + i, by omega⟩) (h1 : x 1 = ⟨a + j, by omega⟩) :
      {i : Fin 4 | (⟨a + i, by omega⟩ : Fin (a + 3 + b + 1)) ∈ Set.range x} = {i, j} := by
    ext l
    constructor
    · rintro ⟨t, ht⟩
      fin_cases t
      · exact Or.inl (Fin.ext (by have := congrArg Fin.val (ht.symm.trans h0); simpa using this))
      · exact Or.inr (Fin.ext (by have := congrArg Fin.val (ht.symm.trans h1); simpa using this))
    · rintro (rfl | rfl)
      exacts [⟨0, h0⟩, ⟨1, h1⟩]
  obtain ⟨i, ⟨s, hs⟩, j, ⟨t, ht⟩, hij⟩ := h
  fin_cases s <;> fin_cases t
  · exact (hij (Fin.ext (by have := congrArg Fin.val (hs.symm.trans ht); simpa using this))).elim
  · exact ⟨i, j, hs, ht, key i j hs ht⟩
  · exact ⟨j, i, ht, hs, key j i ht hs⟩
  · exact (hij (Fin.ext (by have := congrArg Fin.val (hs.symm.trans ht); simpa using this))).elim

/-- The nerve of a preorder with only the identities thin is saturated exactly when the preorder is
a partial order, so that there are no other isomorphisms. -/
theorem isSaturated_identityMarkedNerve_iff :
    (identityMarkedNerve P).IsSaturated ↔ ∀ x y : P, x ≤ y → y ≤ x → x = y := by
  constructor
  · intro hP x y hxy hyx
    let v : Fin 4 → P := ![x, y, x, y]
    have hv : Monotone v := Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i <;> assumption
    obtain ⟨g, hg⟩ := hP _ (ofHoms.mk (⟨0, 0⟩ : ℕ × ℕ)) ⟨nerveMapOfMonotone hv, by
      rintro m x (hx | hx) rfl
      · exact (identityMarkedNerve P).degenerate_subset 0 (degenerate_app_apply hx _) rfl
      · change (Δ[0 + 3 + 0] : SSet.{u}) _⦋1⦌ at x
        obtain ⟨i, j, hi, hj, hs⟩ := exists_eq_of_nontrivial (twoOfSix_subset hx)
        have hv0 : v (x 0) = v i := congrArg v (hi.trans (Fin.ext (Nat.zero_add _)))
        have hv1 : v (x 1) = v j := congrArg v (hj.trans (Fin.ext (Nat.zero_add _)))
        refine hv0.trans (Eq.trans ?_ hv1.symm)
        rcases hs ▸ hx with h | h | h
        · have hi : i ∈ ({0, 2} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
          have hj : j ∈ ({0, 2} : Set (Fin 4)) := h ▸ Set.mem_insert_of_mem _ rfl
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
        · have hi : i ∈ ({1, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
          have hj : j ∈ ({1, 3} : Set (Fin 4)) := h ▸ Set.mem_insert_of_mem _ rfl
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
        · have := Set.ncard_insert_le i {j}
          rw [Set.ncard_singleton] at this
          omega⟩
    have h : nerveMapOfMonotone hv = g.hom := (congrArg Hom.hom hg).symm.trans (Category.id_comp _)
    have := g.map_thin 0 (stdSimplex.edge 3 0 1 (by decide))
      (Or.inr ⟨0, ⟨0, rfl⟩, 1, ⟨1, rfl⟩, by decide⟩) rfl
    rwa [← h] at this
  · rintro hP _ _ _ ⟨⟨a, b⟩⟩ f
    refine ⟨⟨f.hom, ?_⟩, Hom.ext (Category.id_comp _)⟩
    rintro m x (hx | hx) rfl
    · exact f.map_thin 0 x (Or.inl hx) rfl
    · change (Δ[a + 3 + b] : SSet.{u}) _⦋1⦌ at x
      obtain ⟨i, j, hi, hj, -⟩ := exists_eq_of_nontrivial hx
      let u (i : Fin 4) : P :=
        nerveVertex (f.hom.app (op ⦋0⦌) (stdSimplex.const _ ⟨a + i, by omega⟩ _)) 0
      have hx0 (t : Fin 2) {i : Fin 4} {y : (Δ[a + 3 + b] : SSet.{u}) _⦋1⦌}
          (hy : y t = ⟨a + i, by omega⟩) : nerveVertex (f.hom.app _ y) t = u i :=
        (nerveVertex_stdSimplex f.hom y t).trans
          (congrArg (fun l ↦ nerveVertex (f.hom.app (op ⦋0⦌) (stdSimplex.const _ l _)) 0) hy)
      have hij {i j : Fin 4} (h : i ≤ j) :
          (⟨a + i, by omega⟩ : Fin (a + 3 + b + 1)) ≤ ⟨a + j, by omega⟩ :=
        Nat.add_le_add_left h a
      have hle {i j : Fin 4} (h : i ≤ j) : u i ≤ u j :=
        (hx0 0 (y := stdSimplex.edge _ _ _ (hij h)) rfl).symm.trans_le
          ((nerveVertex_mono _ (Fin.zero_le 1)).trans_eq (hx0 1 rfl))
      have hthin {i j : Fin 4} (h : i ≤ j) (hs : {i, j} ∈ twoOfSix) : u i = u j := by
        refine (hx0 0 (y := stdSimplex.edge _ _ _ (hij h)) rfl).symm.trans
          ((f.map_thin 0 _ (Or.inr ?_) rfl).trans (hx0 1 rfl))
        convert hs using 1
        ext l
        refine (mem_range_edge.{u} (hij h) _).trans ?_
        simp only [Fin.ext_iff, Nat.add_left_cancel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      have h02 := hthin (i := 0) (j := 2) (by decide) (Or.inl rfl)
      have h13 := hthin (i := 1) (j := 3) (by decide) (Or.inr (Or.inl rfl))
      have h01 : u 0 = u 1 := hP _ _ (hle (by decide)) ((hle (by decide)).trans_eq h02.symm)
      have hu (i : Fin 4) : u i = u 0 := by
        fin_cases i
        exacts [rfl, h01.symm, h02.symm, (h01.trans h13).symm]
      exact (hx0 0 hi).trans ((hu i).trans ((hx0 1 hj).trans (hu j)).symm)

end ComplementaryLemmas
