/-
The number of points of a chain on the edges of a page.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PageValue
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.RimCases

/-!
# The weight of a chain on the edges of a page

Mod 2, the number of points of a chain in a page on each edge is a cocycle on the triangles of the
page.  On an edge in one triangle it is the number of ends of the chain, and it vanishes on the
edges of the page in the boundary that are no edges of caps.

## Main definitions

* `LowDimensionalTopology.GridJoin.pageSum`: the weight of a chain on an edge.

## Main results

* `LowDimensionalTopology.GridJoin.pageSum_triple`, `pageSum_eq_ends`, `pageSum_eq_zero`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern LowDimensionalTopology.Matching Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {P : (exterior G).tetraComplex.Pattern} {k : ZMod n}
  {c : Finset (Fin (exterior G).numVertices) → Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2}
  {x y : Finset (Vertex n) × Finset (Vertex n)}

variable (P) in
/-- The points of a chain in a page on the edge of two pairs, mod 2. -/
noncomputable def pageSum (k : ZMod n)
    (c : Finset (Fin (exterior G).numVertices) →
      Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2)
    (x y : Finset (Vertex n) × Finset (Vertex n)) : ZMod 2 :=
  ∑ z ∈ P.pts with z.1 = vertexSet G {x, y}, pageValue G k c z

/-- The order of the pairs does not matter. -/
theorem pageSum_comm : pageSum P k c x y = pageSum P k c y x := by
  rw [pageSum, pageSum, pair_comm]

/-- An edge has two ends. -/
theorem pageSum_self : pageSum P k c x x = 0 := by
  refine sum_eq_zero fun z hz => absurd (mem_filter.1 hz).2 fun e => ?_
  obtain ⟨_, -, -, h2⟩ := (exterior G).tetraComplex.mem_edges.1 (P.mem_edges z (mem_filter.1 hz).1)
  have h1 : (vertexSet G {x, x}).card ≤ 1 := card_le_one.2 fun v hv w hw => by
    simp only [mem_vertexSet, mem_insert, mem_singleton, or_self] at hv hw
    exact vertexPair_injective G (hv.trans hw.symm)
  rw [e] at h2
  omega

/-- A chain passes an even number of points on the rim of a triangle. -/
theorem sum_chain_eq_zero {V : Type*} [LinearOrder V] {K : TetraComplex V} {Q : K.Pattern}
    {d : Finset V → Finset V × ℤ → ZMod 2} (hd : d ∈ Q.chains) {F : Finset V}
    (hF : F ∈ K.triangles) : ∑ z ∈ Q.pts with z.1 ⊆ F, d F z = 0 := by
  classical
  refine sum_involution (fun z _ => Q.partner F z) (fun z hz => ?_) (fun z hz _ => ?_)
    (fun z hz => ?_) fun z hz => ?_
  all_goals
    have h₁ := (mem_filter.1 hz).1
    have h₂ := (mem_filter.1 hz).2
  · rw [hd.2 F z ⟨hF, h₁, h₂⟩]
    exact CharTwo.add_self_eq_zero _
  · exact Q.partner_ne F hF z h₁ h₂
  · exact mem_filter.2 ⟨Q.partner_mem F hF z h₁ h₂, Q.partner_subset F hF z h₁ h₂⟩
  · exact Q.partner_partner F hF z h₁ h₂

/-- Round a triangle of a page the weight adds up. -/
theorem pageSum_triple (hn : 3 ≤ n)
    (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
      F ∈ (exterior G).complex.faces ∧ F.card = 3)
    (hc : c ∈ P.chains) (hcs : ∀ F, F ∉ pageTris G k → ∀ z, c F z = 0)
    (hend : ∀ z ∈ P.pts, boundary (K := (exterior G).tetraComplex) c z ≠ 0 →
      ((pageTris G k).filter (z.1 ⊆ ·)).card ≤ 1)
    {p q t : Finset (Vertex n) × Finset (Vertex n)} (hp : IsPair G p) (hq : IsPair G q)
    (ht : IsPair G t) (h₁ : p < q) (h₂ : q < t) (hcr : t.1 ⊆ p.2)
    (hk : t.2.toRight ⊆ {rowOf k}) :
    pageSum P k c p t = pageSum P k c p q + pageSum P k c q t := by
  classical
  set F := vertexSet G {p, q, t}
  have hF : F ∈ pageTris G k := vertexSet_mem_pageTris htri hp hq ht h₁ h₂ hcr hk
  have hedge : ∀ a b, vertexSet G {a, b} ⊆ F → pageSum P k c a b =
      ∑ z ∈ P.pts, if z.1 = vertexSet G {a, b} then c F z else 0 := fun a b hab => by
    rw [pageSum, ← sum_filter]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hz, he⟩ := mem_filter.1 hz
    exact (chain_eq_pageValue htri hn hcs hend hF hz (he ▸ hab)).symm
  have hsub : ∀ {S : Finset (Finset (Vertex n) × Finset (Vertex n))}, S ⊆ {p, q, t} →
      vertexSet G S ⊆ F := fun hS v hv => mem_vertexSet.2 (hS (mem_vertexSet.1 hv))
  have h₀ := sum_chain_eq_zero hc (mem_pageTris.1 hF).1
  rw [sum_filter] at h₀
  have hsplit : ∀ z ∈ P.pts, (if z.1 ⊆ F then c F z else 0) =
      (if z.1 = vertexSet G {p, q} then c F z else 0) +
        (if z.1 = vertexSet G {q, t} then c F z else 0) +
        if z.1 = vertexSet G {p, t} then c F z else 0 := by
    intro z hz
    have hne₁ : vertexSet G {p, q} ≠ vertexSet G {q, t} := fun e =>
      h₁.ne (vertexSet_pair_inj hp hq hq ht h₁ h₂ e).1
    have hne₂ : vertexSet G {p, q} ≠ vertexSet G {p, t} := fun e =>
      h₂.ne (vertexSet_pair_inj hp hq hp ht h₁ (h₁.trans h₂) e).2
    have hne₃ : vertexSet G {q, t} ≠ vertexSet G {p, t} := fun e =>
      h₁.ne' (vertexSet_pair_inj hq ht hp ht h₂ (h₁.trans h₂) e).1
    by_cases hzF : z.1 ⊆ F
    · obtain ⟨_, -, -, h2⟩ := (exterior G).tetraComplex.mem_edges.1 (P.mem_edges z hz)
      obtain ⟨u, v, huv, huve⟩ := card_eq_two.1 h2
      have hu := mem_vertexSet.1 (hzF (huve ▸ mem_insert_self u {v}))
      have hv := mem_vertexSet.1 (hzF (huve ▸ mem_insert_of_mem (mem_singleton_self v)))
      have hne := (vertexPair_injective G).ne huv
      have hze : z.1 = vertexSet G {vertexPair G u, vertexPair G v} := by
        rw [huve, ← vertexSet_image (G := G) {u, v}]
        simp
      have key : z.1 = vertexSet G {p, q} ∨ z.1 = vertexSet G {q, t} ∨
          z.1 = vertexSet G {p, t} := by
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with e | e | e <;> rcases hv with e' | e' | e' <;> rw [e, e'] at hne hze <;>
          first | exact absurd rfl hne | simp [hze, pair_comm]
      rw [if_pos hzF]
      rcases key with e | e | e <;> simp [e, hne₁, hne₂, hne₃, hne₁.symm, hne₂.symm, hne₃.symm]
    · have hno : ∀ {a b}, ({a, b} : Finset _) ⊆ {p, q, t} → z.1 ≠ vertexSet G {a, b} :=
        fun hS e => hzF (e ▸ hsub hS)
      rw [if_neg hzF, if_neg (hno (by simp [insert_subset_iff])),
        if_neg (hno (by simp)), if_neg (hno (by simp [insert_subset_iff]))]
      simp
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib,
    ← hedge _ _ (hsub (by simp [insert_subset_iff])),
    ← hedge _ _ (hsub (by simp)),
    ← hedge _ _ (hsub (by simp [insert_subset_iff]))] at h₀
  generalize pageSum P k c p q = A, pageSum P k c q t = B, pageSum P k c p t = C at h₀ ⊢
  revert A B C
  decide

/-- On an edge in one triangle of the page the weight is the number of ends there. -/
theorem pageSum_eq_ends (hcs : ∀ F, F ∉ pageTris G k → ∀ z, c F z = 0)
    {a b : Finset (Fin (exterior G).numVertices) × ℤ} (ha : a ∈ P.pts) (hb : b ∈ P.pts)
    (hbd : boundary (K := (exterior G).tetraComplex) c = Pi.single a 1 + Pi.single b 1)
    (h1 : ((pageTris G k).filter (vertexSet G {x, y} ⊆ ·)).card ≤ 1) :
    pageSum P k c x y = (if a.1 = vertexSet G {x, y} then 1 else 0) +
      if b.1 = vertexSet G {x, y} then 1 else 0 := by
  classical
  have hz : ∀ z ∈ P.pts.filter (·.1 = vertexSet G {x, y}),
      pageValue G k c z = (if z = a then 1 else 0) + if z = b then 1 else 0 := fun z hz => by
    rw [pageValue_eq_boundary hcs ((mem_filter.1 hz).2 ▸ h1), hbd, Pi.add_apply,
      Pi.single_apply, Pi.single_apply]
  rw [pageSum, sum_congr rfl hz, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp [ha, hb]

/-- Off the caps the weight vanishes on the edges of the page in the boundary. -/
theorem pageSum_eq_zero (hn : 3 ≤ n)
    (hout : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ v ∈ e, (vertexPair G v).1 ≠ ∅) →
      e ∉ rimEdges G R → P.count e = 0)
    (hR : R.IsRimOf G) (hx : IsPair G x) (hy : IsPair G y) (hlt : x < y) (hne : x.1 ≠ ∅)
    (hk : y.2.toRight ⊆ {rowOf k})
    (hnot : ∀ s, x ≠ ({.inl s}, {.inl s, .inr (rowOf k)})) : pageSum P k c x y = 0 := by
  refine sum_eq_zero fun z hz => absurd hz fun hz => ?_
  obtain ⟨hz, he⟩ := mem_filter.1 hz
  have hfst : ∀ v ∈ z.1, (vertexPair G v).1 ≠ ∅ ∧ (vertexPair G v).2.toRight ⊆ {rowOf k} :=
    fun v hv => by
      rw [he, mem_vertexSet, mem_insert, mem_singleton] at hv
      rcases hv with e | e <;> rw [e]
      exacts [⟨hne, (toRight_subset_toRight hlt.le.2).trans hk⟩,
        ⟨fun e => hne (subset_empty.1 (e ▸ hlt.le.1)), hk⟩]
  have hmem : z.1 ∈ rimEdges G R := by_contra fun hno => by
    have h0 := card_eq_zero.1 (hout z.1 (P.mem_edges z hz) (fun v hv => (hfst v hv).1) hno)
    exact notMem_empty z (h0 ▸ mem_filter.2 ⟨hz, rfl⟩)
  obtain ⟨s, l, h₁, h₂, hl, hsl⟩ := exists_cap_of_page hn hmem fun v hv => (hfst v hv).2
  obtain ⟨a₁, a₂, a₃⟩ := isPair_rim hn hR (p := (s, l)) h₁.le h₂.le
  have e := (vertexSet_pair_inj hx hy a₁ a₂ hlt a₃ (he.symm.trans hsl)).1
  exact hnot s (e.trans (rim_eq_cap (G := G) h₁ h₂ (congrArg rowOf hl)).1)

end LowDimensionalTopology.GridJoin
