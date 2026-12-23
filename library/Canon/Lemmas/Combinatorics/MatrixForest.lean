import Canon.Lemmas.Combinatorics.MatrixTree
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# The matrix-tree theorem for maximal forests

A finite multigraph with vertices `V`, edges `E` and ends `s t : E → V` need not be connected.
Let `R` be a set of vertices that contains exactly one vertex of every class of vertices joined
by chains of edges. The sets `A` of edges in which every vertex is joined to a vertex of `R` and
that have `|V| - |R|` elements are the maximal forests of the multigraph, and their number is the
determinant of the Laplacian with `1` added on the diagonal at the vertices of `R`
(`MatrixTree.det_laplacian_add_diagonal` together with `MatrixTree.card_spanningTrees_apex`).

## The proof

Add a new vertex, the apex, and an edge from the apex to every vertex of `R`
(`MatrixTree.apexSource`, `MatrixTree.apexTarget`). The Laplacian of the new multigraph without
the row and the column of the apex is the matrix above, so the matrix-tree theorem counts the
spanning trees of the new multigraph (`MatrixTree.det_laplacian_add_diagonal`). A spanning tree
contains all the new edges, and its old edges join every vertex to a vertex of `R`; conversely
such a set of old edges with the right number of elements and all the new edges form a spanning
tree (`MatrixTree.card_spanningTrees_apex`).
-/

namespace MatrixTree

variable {V E : Type*} [DecidableEq V] (s t : E → V) (R : Finset V)

/-- The sources of the edges of the multigraph with a new vertex, the apex `none`, and a new
edge from the apex to every vertex of `R`: the old edges keep their sources, the new ones start
at the apex. -/
def apexSource : E ⊕ R → Option V :=
  Sum.elim (fun e => some (s e)) fun _ => none

/-- The targets of the edges of the multigraph with a new vertex, the apex `none`, and a new
edge from the apex to every vertex of `R`: the old edges keep their targets, the new edge of
`r` ends at `r`. -/
def apexTarget : E ⊕ R → Option V :=
  Sum.elim (fun e => some (t e)) fun r => some r.1

variable {s t R}

omit [DecidableEq V] in
/-- A chain of old edges is a chain in the multigraph with the apex. -/
theorem reflTransGen_apex_of_reflTransGen {A : Finset E} (B : Finset R) {u v : V}
    (h : Relation.ReflTransGen (Adj s t A) u v) :
    Relation.ReflTransGen (Adj (apexSource s R) (apexTarget t R) (A.disjSum B))
      (some u) (some v) := by
  refine Relation.ReflTransGen.lift (p := Adj (apexSource s R) (apexTarget t R) (A.disjSum B))
    Option.some ?_ _ _ h
  rintro a b ⟨e, he, h⟩
  refine ⟨Sum.inl e, Finset.inl_mem_disjSum.2 he, ?_⟩
  simpa [apexSource, apexTarget] using h

omit [DecidableEq V] in
/-- In the multigraph with the apex, a vertex joined to the apex by a chain of edges of a set
`S` is joined by old edges of `S` to a vertex whose new edge lies in `S`. -/
theorem exists_reflTransGen_of_reflTransGen_apex {S : Finset (E ⊕ R)} {x : Option V}
    (h : Relation.ReflTransGen (Adj (apexSource s R) (apexTarget t R) S) x none) (u : V)
    (hx : x = some u) : ∃ r ∈ S.toRight, Relation.ReflTransGen (Adj s t S.toLeft) u r.1 := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing u with
  | refl => exact absurd hx (by simp)
  | head hac _ ih =>
    subst hx
    obtain ⟨e, he, h⟩ := hac
    rcases e with e | r
    · simp only [apexSource, apexTarget, Sum.elim_inl, Option.some.injEq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨r, hr, hur⟩ := ih (t e) h2.symm
        exact ⟨r, hr, Relation.ReflTransGen.head
          ⟨e, Finset.mem_toLeft.2 he, Or.inl ⟨h1, rfl⟩⟩ hur⟩
      · obtain ⟨r, hr, hur⟩ := ih (s e) h1.symm
        exact ⟨r, hr, Relation.ReflTransGen.head
          ⟨e, Finset.mem_toLeft.2 he, Or.inr ⟨rfl, h2⟩⟩ hur⟩
    · simp only [apexSource, apexTarget, Sum.elim_inr, Option.some.injEq] at h
      rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 (by simp)
      · exact ⟨r, Finset.mem_toRight.2 he, h2 ▸ Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
/-- A chain of edges of a set is a chain of edges of every larger set. -/
theorem reflTransGen_adj_mono {A B : Finset E} (h : A ⊆ B) {u v : V}
    (huv : Relation.ReflTransGen (Adj s t A) u v) : Relation.ReflTransGen (Adj s t B) u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ => ⟨e, h he, h'⟩) _ _ huv

variable [Fintype V] [Fintype E]

omit [DecidableEq V] in
/-- A spanning tree of the multigraph with the apex contains every new edge, if no two vertices
of `R` are joined by a chain of old edges. -/
theorem toRight_eq_univ_of_isSpanningTree
    (hR : ∀ r ∈ R, ∀ r' ∈ R, Relation.ReflTransGen (Adj s t Finset.univ) r r' → r = r')
    {S : Finset (E ⊕ R)} (hS : IsSpanningTree (apexSource s R) (apexTarget t R) S) :
    S.toRight = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun r₀ => ?_
  obtain ⟨r, hr, h⟩ :=
    exists_reflTransGen_of_reflTransGen_apex (hS.2 (some r₀.1) none) r₀.1 rfl
  have h' := hR r₀.1 r₀.2 r.1 r.2 (reflTransGen_adj_mono (Finset.subset_univ _) h)
  rwa [Subtype.ext h']

omit [DecidableEq V] in
/-- The number of spanning trees of the multigraph with the apex is the number of the sets `A`
of old edges that join every vertex to a vertex of `R` and have `|V| - |R|` elements, if no two
vertices of `R` are joined by a chain of old edges. The property is given by any decidable
predicate `P`. -/
theorem card_spanningTrees_apex
    (hR : ∀ r ∈ R, ∀ r' ∈ R, Relation.ReflTransGen (Adj s t Finset.univ) r r' → r = r')
    (P : Finset E → Prop) [DecidablePred P]
    (hP : ∀ A, P A ↔ (∀ u, ∃ r ∈ R, Relation.ReflTransGen (Adj s t A) u r) ∧
      A.card + R.card = Fintype.card V) :
    (spanningTrees (apexSource s R) (apexTarget t R)).card = (Finset.univ.filter P).card := by
  classical
  refine Finset.card_bij (fun (S : Finset (E ⊕ R)) _ => S.toLeft) ?_ ?_ ?_
  · intro S hS
    rw [spanningTrees, Finset.mem_filter] at hS
    have hS := hS.2
    have hright := toRight_eq_univ_of_isSpanningTree hR hS
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP _).2 ⟨fun u => ?_, ?_⟩⟩
    · obtain ⟨r, -, h⟩ := exists_reflTransGen_of_reflTransGen_apex (hS.2 (some u) none) u rfl
      exact ⟨r.1, r.2, h⟩
    · have h1 := hS.1
      rw [Fintype.card_option, ← Finset.card_toLeft_add_card_toRight, hright, Finset.card_univ,
        Fintype.card_coe] at h1
      omega
  · intro S hS S' hS' h
    rw [spanningTrees, Finset.mem_filter] at hS hS'
    rw [← Finset.toLeft_disjSum_toRight (u := S), ← Finset.toLeft_disjSum_toRight (u := S'),
      toRight_eq_univ_of_isSpanningTree hR hS.2, toRight_eq_univ_of_isSpanningTree hR hS'.2, h]
  · intro A hA
    rw [Finset.mem_filter, hP] at hA
    obtain ⟨-, hA1, hA2⟩ := hA
    refine ⟨A.disjSum Finset.univ, ?_, Finset.toLeft_disjSum⟩
    rw [spanningTrees, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_coe, Fintype.card_option, hA2]
    · have key : ∀ x : Option V, Relation.ReflTransGen
          (Adj (apexSource s R) (apexTarget t R) (A.disjSum Finset.univ)) x none := by
        intro x
        cases x with
        | none => exact Relation.ReflTransGen.refl
        | some u =>
          obtain ⟨r, hr, h⟩ := hA1 u
          refine (reflTransGen_apex_of_reflTransGen Finset.univ h).tail ?_
          exact ⟨Sum.inr ⟨r, hr⟩, Finset.inr_mem_disjSum.2 (Finset.mem_univ _),
            Or.inr ⟨rfl, rfl⟩⟩
      exact fun u v => (key u).trans (reflTransGen_adj_symm (key v))

variable (s t R) in
/-- The determinant of the Laplacian with `1` added on the diagonal at the vertices of `R` is
the number of spanning trees of the multigraph with a new vertex joined to every vertex of
`R`. -/
theorem det_laplacian_add_diagonal :
    (laplacian s t (fun _ => (1 : ℤ)) + Matrix.diagonal fun v => if v ∈ R then 1 else 0).det =
      ((spanningTrees (apexSource s R) (apexTarget t R)).card : ℤ) := by
  classical
  have h := det_submatrix_laplacian (s := apexSource s R) (t := apexTarget t R) none
    (fun _ => (1 : ℤ))
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  let e : V ≃ {v : Option V // v ≠ none} :=
    { toFun := fun v => ⟨some v, Option.some_ne_none v⟩
      invFun := fun x => Option.get x.1 (Option.ne_none_iff_isSome.1 x.2)
      left_inv := fun v => rfl
      right_inv := fun x => Subtype.ext (Option.some_get _) }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext u v
  simp only [laplacian, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Matrix.submatrix_apply, Fintype.sum_sum_type, one_mul, Int.cast_id, e, Equiv.coe_fn_mk]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [inc, apexSource, apexTarget]
  · have h1 : ∀ r : R, inc (apexSource s R) (apexTarget t R) (some u) (Sum.inr r) *
        inc (apexSource s R) (apexTarget t R) (some v) (Sum.inr r) =
        if r.1 = u ∧ u = v then 1 else 0 := by
      intro r
      have h2 : ∀ w : V, inc (apexSource s R) (apexTarget t R) (some w) (Sum.inr r) =
          -(if r.1 = w then 1 else 0) := fun w => by simp [inc, apexSource, apexTarget]
      rw [h2, h2]
      by_cases hu : r.1 = u
      · subst hu
        by_cases hv : r.1 = v <;> simp [hv]
      · simp [hu]
    rw [Finset.sum_congr rfl fun r _ => h1 r]
    by_cases huv : u = v
    · simp only [huv, and_true, if_true]
      rw [Finset.sum_coe_sort R fun r => if r = v then (1 : ℤ) else 0, Finset.sum_ite_eq']
    · simp [huv]

end MatrixTree
