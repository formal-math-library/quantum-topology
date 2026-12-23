/-
The products over the edges on the two sides of a bistellar move.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ExchangeOrder
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveSigns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue

/-!
# Edges along a bistellar move

The five vertices of a move have one order on both sides.  Only the edges in the two stars differ
along a move, and they are pairs of the five vertices.

## Main results

* `DefectTQFT.SurgeryHQFT.edgeProduct_exchange`: the comparison of the products.
-/

open Finset Function
open scoped Manifold ContDiff

universe w w'

noncomputable section

namespace DefectTQFT

namespace SurgeryHQFT

/-- The pairs of places whose two names contain `A`, in increasing order. -/
def pairsOn (v : Fin 5 ↪ ℕ) (A : Finset ℕ) : Finset (Fin 5 × Fin 5) :=
  univ.filter fun x => x.1 < x.2 ∧ A ⊆ {v x.1, v x.2}

variable {G : Type w'} {k : Type w} [CommMonoid k] (d : G → k) {W : Type} [TopologicalSpace W]
  {g : Fin 5 → Fin 5 → G} {v : Fin 5 ↪ ℕ}

/-- The edges in a star are the pairs on its five vertices that contain the face. -/
theorem prod_star_edges (p : NamedTriangulation W ℕ) (h : Fin p.T.numVertices → Fin p.T.numVertices → G)
    {A : Finset ℕ} (hsub : ∀ t ∈ p.faces, A ⊆ t → t ⊆ univ.map v)
    (hmem : ∀ a b, a < b → A ⊆ {v a, v b} → {v a, v b} ∈ p.faces)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hgp : ∀ i j a b, p.name i = v a → p.name j = v b → {i, j} ∈ p.T.faces → a < b →
      h j i = g a b) :
    ∏ e ∈ univ.filter (fun e : p.T.Simplex 1 => A ⊆ e.1.image p.name),
      d (h (e.vertex 1) (e.vertex 0)) = ∏ x ∈ pairsOn v A, d (g x.1 x.2) := by
  classical
  have key : ∀ e : p.T.Simplex 1, A ⊆ e.1.image p.name → ∃ x ∈ pairsOn v A,
      p.name (e.vertex 0) = v x.1 ∧ p.name (e.vertex 1) = v x.2 := fun e he => by
    have hpl : ∀ i, ∃ a, v a = p.name (e.vertex i) := fun i => by
      have := hsub _ (p.image_name_mem_faces e) he
        (mem_image_of_mem p.name (orderEmbOfFin_mem e.1 e.2.2 i))
      obtain ⟨a, -, ha⟩ := mem_map.1 this
      exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hpl 0
    obtain ⟨b, hb⟩ := hpl 1
    have h01 : e.vertex 0 < e.vertex 1 := e.vertex.strictMono (by decide)
    refine ⟨(a, b), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ha.symm, hb.symm⟩
    · rcases lt_trichotomy a b with hlt | rfl | hlt
      · exact hlt
      · exact absurd (p.name.injective (ha.symm.trans hb)) h01.ne
      · exact absurd (hop _ _ _ _ hb.symm ha.symm hlt) h01.not_gt
    · show A ⊆ {v a, v b}
      refine he.trans fun x hx => ?_
      rw [← p.image_name_vertex] at hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      fin_cases i <;> simp [ha, hb]
  choose f hfm hf₀ hf₁ using key
  refine prod_bij (fun e he => f e (mem_filter.1 he).2) (fun e _ => hfm _ _) (fun e he e' he' hee => ?_)
    (fun x hx => ?_) fun e he => ?_
  · refine p.eq_of_name_comp_eq (funext fun i => ?_)
    fin_cases i
    · exact (hf₀ _ (mem_filter.1 he).2).trans ((congrArg (fun y => v y.1) hee).trans
        (hf₀ _ (mem_filter.1 he').2).symm)
    · exact (hf₁ _ (mem_filter.1 he).2).trans ((congrArg (fun y => v y.2) hee).trans
        (hf₁ _ (mem_filter.1 he').2).symm)
  · obtain ⟨-, hlt, hA⟩ := mem_filter.1 hx
    obtain ⟨u, hu, hue⟩ := hmem _ _ hlt hA
    have hue' : u.image p.name = {v x.1, v x.2} := hue
    have hcard : u.card = 2 := by
      rw [← card_image_of_injective u p.name.injective, hue', card_pair (v.injective.ne hlt.ne)]
    let e : p.T.Simplex 1 := ⟨u, hu.resolve_left fun e => by simp [e] at hcard, hcard⟩
    have he : A ⊆ e.1.image p.name := hue'.symm ▸ hA
    refine ⟨e, mem_filter.2 ⟨mem_univ _, he⟩, ?_⟩
    obtain ⟨-, hlt', -⟩ := mem_filter.1 (hfm e he)
    have h0 : v (f e he).1 ∈ ({v x.1, v x.2} : Finset ℕ) :=
      hue' ▸ hf₀ e he ▸ mem_image_of_mem _ (orderEmbOfFin_mem _ _ _)
    have h1 : v (f e he).2 ∈ ({v x.1, v x.2} : Finset ℕ) :=
      hue' ▸ hf₁ e he ▸ mem_image_of_mem _ (orderEmbOfFin_mem _ _ _)
    simp only [mem_insert, mem_singleton, v.injective.eq_iff] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hlt'.ne
    · exact Prod.ext h0 h1
    · exact absurd hlt (h0 ▸ h1 ▸ hlt').not_gt
    · exact absurd (h0.trans h1.symm) hlt'.ne
  · obtain ⟨-, hlt, -⟩ := mem_filter.1 (hfm e (mem_filter.1 he).2)
    refine congrArg d (hgp _ _ _ _ (hf₀ _ _) (hf₁ _ _) ?_ hlt)
    exact (e.edge 0 1 (by decide)).2.1

/-- **The products over the edges along a move.** -/
theorem edgeProduct_exchange {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ}
    {h : Fin p.T.numVertices → Fin p.T.numVertices → G}
    {h' : Fin q.T.numVertices → Fin q.T.numVertices → G} (hex : p.IsExchangeOf q A Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A Q)
    (hcommon : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' →
      {i, j} ∈ p.T.faces → {i', j'} ∈ q.T.faces → h' i' j' = h i j)
    (hv : A ∪ Q = univ.map v)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hgp : ∀ i j a b, p.name i = v a → p.name j = v b → {i, j} ∈ p.T.faces → a < b → h j i = g a b)
    (hgq : ∀ i j a b, q.name i = v a → q.name j = v b → {i, j} ∈ q.T.faces → a < b →
      h' j i = g a b) :
    edgeProduct d q.T h' * ∏ x ∈ pairsOn v A, d (g x.1 x.2) =
      edgeProduct d p.T h * ∏ x ∈ pairsOn v Q, d (g x.1 x.2) := by
  classical
  have hK := p.isFiniteComplex_faces
  have hexq : Pachner.IsAdmissible (some 4) q.faces Q A := fun n hn =>
    ⟨by rw [Nat.add_comm, (hadm n hn).1], fun w h1 h2 hm => (hadm n hn).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint hK h2 h1).1 (hex.faces_eq ▸ hm))⟩
  have hcard := (hadm 4 rfl).1
  have hsub : ∀ {a b : Fin 5}, ({v a, v b} : Finset ℕ) ⊆ A ∪ Q := fun {a b} => by
    rw [hv]
    simp [insert_subset_iff]
  have hp := prod_star_edges d p h
    (fun t ht hAt => hv ▸ Away.subset_union_of_mem_star hK hadm ht hAt) (fun a b _ hA => by
      have hu : A ∪ ({v a, v b} \ A) = {v a, v b} := by
        rw [union_sdiff_of_subset hA]
      rw [← hu]
      refine hex.exchange.union_mem _ disjoint_sdiff (fun hQ => ?_) ?_
      · have h2 := card_le_two (a := v a) (b := v b)
        have h3 := card_le_card hQ
        rw [card_sdiff_of_subset hA] at h3
        have := card_le_card hA
        omega
      · rw [sdiff_eq_empty_iff_subset.2, union_empty]
        · exact hex.exchange.mem
        · exact fun x hx => (mem_union.1 (hsub (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2) hop hgp
  have hq := prod_star_edges d q h'
    (fun t ht hQt => by
      rw [← hv, union_comm]
      exact Away.subset_union_of_mem_star q.isFiniteComplex_faces hexq ht hQt)
    (fun a b _ hQ => by
      rw [hex.faces_eq]
      refine ⟨fun hA => ?_, Or.inr ?_⟩
      · have h2 := card_le_two (a := v a) (b := v b)
        have h3 := card_le_card (union_subset hA hQ)
        rw [card_union_of_disjoint hex.exchange.disjoint] at h3
        omega
      · rw [union_eq_left.2 fun x hx =>
          (mem_union.1 (hsub (mem_sdiff.1 hx).1)).resolve_right (mem_sdiff.1 hx).2]
        exact hex.exchange.mem) hoq hgq
  have hsum := hex.agreeOff.sum_eq_sum (M := Additive k) (d := 1)
    (fun e => if A ⊆ e.1.image p.name then 0 else Additive.ofMul (d (h (e.vertex 1) (e.vertex 0))))
    (fun e => if Q ⊆ e.1.image q.name then 0 else Additive.ofMul (d (h' (e.vertex 1) (e.vertex 0))))
    (fun e he => if_pos he) (fun e he => if_pos he) fun e e' he he' hn _ => by
      rw [if_neg he, if_neg he']
      exact congrArg _ (congrArg d (hcommon _ _ _ _ (congrFun hn 1).symm (congrFun hn 0).symm
        (by rw [pair_comm]; exact (e.edge 0 1 (by decide)).2.1)
        (by rw [pair_comm]; exact (e'.edge 0 1 (by decide)).2.1)))
  have hfar : ∏ e ∈ univ.filter (fun e : p.T.Simplex 1 => ¬A ⊆ e.1.image p.name),
      d (h (e.vertex 1) (e.vertex 0)) =
        ∏ e ∈ univ.filter (fun e : q.T.Simplex 1 => ¬Q ⊆ e.1.image q.name),
          d (h' (e.vertex 1) (e.vertex 0)) := by
    have := congrArg Additive.toMul hsum
    simp only [toMul_sum, apply_ite Additive.toMul, toMul_zero, toMul_ofMul] at this
    simpa only [prod_filter, ite_not] using this
  rw [edgeProduct, edgeProduct, ← hp, ← hq,
    ← prod_filter_mul_prod_filter_not univ (fun e : p.T.Simplex 1 => A ⊆ e.1.image p.name),
    ← prod_filter_mul_prod_filter_not univ (fun e : q.T.Simplex 1 => Q ⊆ e.1.image q.name), hfar]
  ac_rfl

end SurgeryHQFT

end DefectTQFT

end
