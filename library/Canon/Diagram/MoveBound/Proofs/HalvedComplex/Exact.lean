/-
Edge cocycles mod two on the halved exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.GridCocycle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# Edge cocycles mod two on the exterior of a grid diagram

A vertex `(a, u)` of the exterior is joined to `(∅, u)`, so an edge function mod two which is even
on every triangle differs by a coboundary from a cochain on the pairs of faces off the arcs, its
core.  For a knot it is therefore a coboundary as soon as the core does not change round one
decorated point.

## Main definitions

* `LowDimensionalTopology.GridJoin.coreVertex`, `coreCochain`: the core of an edge function.

## Main results

* `LowDimensionalTopology.GridJoin.exists_potential_exterior`.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n}

/-- The vertices of the exterior at the barycentre of a face: one if it is off the arcs, else
none. -/
noncomputable def coreVertex (G : Grid.Diagram n) (u : Finset (Vertex n)) :
    Finset (Fin (exterior G).numVertices) :=
  {v | vertexPair G v = (∅, u)}

/-- The core of an edge function: its values between barycentres. -/
noncomputable def coreCochain (G : Grid.Diagram n)
    (m : Finset (Fin (exterior G).numVertices) → ZMod 2) (u u' : Finset (Vertex n)) : ZMod 2 :=
  if u = u' then 0 else m (coreVertex G u ∪ coreVertex G u')

/-- The barycentre of a face off the arcs. -/
theorem exists_coreVertex {u : Finset (Vertex n)} (hu : IsOffArcs G u) :
    ∃ v, vertexPair G v = (∅, u) ∧ coreVertex G u = {v} := by
  obtain ⟨v, hv⟩ := exists_halvedPair_eq (J := joinFaces n) (L := arcFaces G) (p := (∅, u))
    (.inl rfl) hu.1 hu.2 (Finset.empty_subset _)
  refine ⟨v, hv, Finset.ext fun w => ?_⟩
  simp only [coreVertex, mem_filter, mem_univ, true_and]
  exact ⟨fun h => Finset.mem_singleton.2 (halvedPair_injective (h.trans hv.symm)),
    fun h => Finset.mem_singleton.1 h ▸ hv⟩

/-- The second member of the pair of a vertex is off the arcs. -/
theorem isOffArcs_vertexPair (G : Grid.Diagram n) (v : Fin (exterior G).numVertices) :
    IsOffArcs G (vertexPair G v).2 :=
  ⟨(halvedPair_spec v).2.1, (halvedPair_spec v).2.2.1⟩

variable (hpure : ∀ s ∈ (exterior G).complex.faces,
  ∃ t ∈ (exterior G).tetraComplex.tets, s ⊆ t)

include hpure in
/-- Round a triangle the three values of an even edge function add up to zero. -/
theorem edge_add_edge {m : Finset (Fin (exterior G).numVertices) → ZMod 2}
    (hm : ∀ F ∈ (exterior G).tetraComplex.triangles, ∑ e ∈ F.powersetCard 2, m e = 0)
    {a b c : Fin (exterior G).numVertices} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h : ({a, b, c} : Finset _) ∈ (exterior G).complex.faces) :
    m {a, c} = m {a, b} + m {b, c} := by
  obtain ⟨t, ht, hst⟩ := hpure _ h
  have hF : ({a, b, c} : Finset (Fin (exterior G).numVertices)) ∈
      (exterior G).tetraComplex.triangles :=
    (exterior G).tetraComplex.mem_triangles.2 ⟨t, ht, hst, by simp [hab, hbc, hac]⟩
  have h0 := hm _ hF
  have hp : ({a, b, c} : Finset (Fin (exterior G).numVertices)).powersetCard 2 =
      {{a, b}, {b, c}, {a, c}} := by
    refine (Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        simp [mem_powersetCard, insert_subset_iff, hab, hbc, hac]
    · rw [card_powersetCard, show ({a, b, c} : Finset (Fin (exterior G).numVertices)).card = 3 by
        simp [hab, hbc, hac]]
      have n₁ : ({a, b} : Finset (Fin (exterior G).numVertices)) ≠ {b, c} := fun e => by
        simpa [hab, hac] using Finset.ext_iff.1 e a
      have n₂ : ({a, b} : Finset (Fin (exterior G).numVertices)) ≠ {a, c} := fun e => by
        simpa [hab.symm, hbc] using Finset.ext_iff.1 e b
      have n₃ : ({b, c} : Finset (Fin (exterior G).numVertices)) ≠ {a, c} := fun e => by
        simpa [hab.symm, hbc] using Finset.ext_iff.1 e b
      simp [n₁, n₂, n₃, Nat.choose]
  rw [hp, sum_insert, sum_insert, sum_singleton] at h0
  · exact (CharTwo.add_eq_zero.1 ((add_assoc _ _ _).trans h0)).symm
  · simp only [mem_singleton]
    exact fun e => by simpa [hab.symm, hbc] using Finset.ext_iff.1 e b
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => by simpa [hab, hac] using Finset.ext_iff.1 e a,
      fun e => by simpa [hab.symm, hbc] using Finset.ext_iff.1 e b⟩

include hpure in
/-- An edge function even on all triangles of the exterior of a knot whose core does not change
round one decorated point is a coboundary. -/
theorem exists_potential_exterior (hn : 3 ≤ n) (hknot : ∀ a b, G.next.SameCycle a b)
    {m : Finset (Fin (exterior G).numVertices) → ZMod 2}
    (hm : ∀ F ∈ (exterior G).tetraComplex.triangles, ∑ e ∈ F.powersetCard 2, m e = 0)
    {c₀ : Fin n} (h₀ : dualSum (coreCochain G m) c₀ (G.O c₀) = 0) :
    ∃ f : Fin (exterior G).numVertices → ZMod 2,
      ∀ e ∈ (exterior G).tetraComplex.edges, m e = ∑ v ∈ e, f v := by
  classical
  have hne : ∀ {x y : Fin (exterior G).numVertices}, vertexPair G x ≠ vertexPair G y → x ≠ y :=
    fun h e => h (e ▸ rfl)
  obtain ⟨f, hf⟩ := exists_potential_of_dualSum (g := coreCochain G m) hn hknot
    (fun u v w hu hv hw huv hvw => by
      by_cases e₁ : u = v
      · simp [coreCochain, e₁]
      by_cases e₂ : v = w
      · simp [coreCochain, e₂]
      have e₃ : u ≠ w := fun e => e₁ (subset_antisymm huv (e ▸ hvw))
      obtain ⟨a, ha, ca⟩ := exists_coreVertex hu
      obtain ⟨b, hb, cb⟩ := exists_coreVertex hv
      obtain ⟨c, hc, cc⟩ := exists_coreVertex hw
      simp only [coreCochain, if_neg e₁, if_neg e₂, if_neg e₃, ca, cb, cc, singleton_union]
      exact edge_add_edge hpure hm (hne (by simp [ha, hb, e₁])) (hne (by simp [hb, hc, e₂]))
        (hne (by simp [ha, hc, e₃])) (mem_faces_of_le (by rw [ha, hb]; exact ⟨le_rfl, huv⟩)
          (by rw [hb, hc]; exact ⟨le_rfl, hvw⟩) (by simp [hc])))
    h₀
  -- the value of the edge from a vertex down to its barycentre
  let d (v : Fin (exterior G).numVertices) : ZMod 2 :=
    if (vertexPair G v).1 = ∅ then 0 else m (insert v (coreVertex G (vertexPair G v).2))
  refine ⟨fun v => d v + f (vertexPair G v).2, fun e he => ?_⟩
  obtain ⟨t, ht, het, he2⟩ := (exterior G).tetraComplex.mem_edges.1 he
  have heF : e ∈ (exterior G).complex.faces := ((exterior G).complex.isRelLowerSet_faces
    (mem_filter.1 ht).2.1).2 het (card_pos.1 (by omega))
  obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 he2
  rw [mem_faces_exterior] at heF
  obtain ⟨-, hchain, hcross⟩ := heF
  clear he het he2
  wlog hle : vertexPair G v ≤ vertexPair G w generalizing v w
  · rw [pair_comm]
    exact this w v hvw.symm (by rwa [pair_comm] at hchain) (by rwa [pair_comm] at hcross)
      ((hchain.total (Set.mem_image_of_mem _ (by simp))
        (Set.mem_image_of_mem _ (by simp))).resolve_left hle)
  have hav : (vertexPair G v).1 ⊆ (vertexPair G v).2 := (halvedPair_spec v).2.2.2
  have hawv : (vertexPair G w).1 ⊆ (vertexPair G v).2 := hcross w (by simp) v (by simp)
  obtain ⟨p, hp, cp⟩ := exists_coreVertex (isOffArcs_vertexPair G v)
  obtain ⟨q, hq, cq⟩ := exists_coreVertex (isOffArcs_vertexPair G w)
  have hpv : vertexPair G p ≤ vertexPair G v := hp ▸ ⟨Finset.empty_subset _, le_rfl⟩
  have hpq : vertexPair G p ≤ vertexPair G q := by rw [hp, hq]; exact ⟨le_rfl, hle.2⟩
  have hqw : vertexPair G q ≤ vertexPair G w := hq ▸ ⟨Finset.empty_subset _, le_rfl⟩
  have inj : ∀ {x y : Fin (exterior G).numVertices}, vertexPair G x = vertexPair G y → x = y :=
    fun h => halvedPair_injective h
  have hd : ∀ {x y : Fin (exterior G).numVertices}, coreVertex G (vertexPair G x).2 = {y} →
      vertexPair G y = (∅, (vertexPair G x).2) → x ≠ y → d x = m {x, y} :=
    fun {x y} hxy hy hne' => by
    have : (vertexPair G x).1 ≠ ∅ := fun e => hne' (inj (by rw [hy, ← e]))
    simp only [d, if_neg this, hxy]
  have hd0 : ∀ {x y : Fin (exterior G).numVertices}, vertexPair G y = (∅, (vertexPair G x).2) →
      x = y → d x = 0 := fun {x y} hy e => by
    subst e
    simp only [d, if_pos (show (vertexPair G x).1 = ∅ by rw [hy])]
  -- the edge from the lower barycentre to the upper vertex
  have h₁ : v ≠ p → m {v, w} = m {v, p} + m {p, w} := fun hne' => by
    refine edge_add_edge hpure hm hne' (fun e => ?_) hvw ?_
    · exact hne' (inj (le_antisymm (hle.trans (le_of_eq (by rw [e]))) hpv))
    · rw [Finset.insert_comm]
      exact mem_faces_of_le hpv hle (by rw [hp]; exact hawv)
  have h₂ : p ≠ q → w ≠ q → m {p, w} = m {p, q} + m {q, w} := fun hne' hwq =>
    edge_add_edge hpure hm hne' hwq.symm (fun e => hwq (inj (le_antisymm
      (le_of_eq (by rw [e]) |>.trans hpq) hqw)))
      (mem_faces_of_le hpq hqw (by rw [hp]; exact hawv))
  have hcore : p ≠ q → m {p, q} = f (vertexPair G v).2 + f (vertexPair G w).2 := fun hne' => by
    have := hf _ _ (isOffArcs_vertexPair G v) (isOffArcs_vertexPair G w) hle.2
    rwa [coreCochain, if_neg fun e => hne' (inj (by rw [hp, hq, e])), cp, cq,
      singleton_union] at this
  have hcore0 : p = q → f (vertexPair G v).2 = f (vertexPair G w).2 := fun e => by
    rw [show (vertexPair G v).2 = (vertexPair G w).2 by
      simpa [hp, hq] using congrArg (vertexPair G) e]
  rw [sum_pair hvw]
  have hmv : v ≠ p → m {v, p} = d v := fun h => (hd cp hp h).symm
  have hmw : w ≠ q → m {q, w} = d w := fun h => by rw [hd cq hq h, pair_comm]
  by_cases evp : v = p
  · rw [hd0 hp evp]
    by_cases epq : p = q
    · have hwq : w ≠ q := fun e => hvw (evp.trans (epq.trans e.symm))
      rw [hcore0 epq]
      conv_lhs => rw [evp, epq, hmw hwq]
      generalize d w = a
      generalize f (vertexPair G w).2 = b
      revert a b
      decide
    by_cases ewq : w = q
    · rw [hd0 hq ewq]
      conv_lhs => rw [evp, ewq, hcore epq]
      simp
    · conv_lhs => rw [evp, h₂ epq ewq, hcore epq, hmw ewq]
      generalize d w = a
      generalize f (vertexPair G v).2 = b
      generalize f (vertexPair G w).2 = c
      revert a b c
      decide
  · rw [h₁ evp, hmv evp]
    by_cases epq : p = q
    · by_cases ewq : w = q
      · -- then the lower vertex would be above the upper one
        exact absurd (inj (le_antisymm hle (ewq ▸ epq ▸ hpv))) hvw
      · rw [epq, hmw ewq, hcore0 epq]
        generalize d v = a
        generalize d w = b
        generalize f (vertexPair G w).2 = c
        revert a b c
        decide
    · by_cases ewq : w = q
      · rw [hd0 hq ewq]
        conv_lhs => rw [ewq, hcore epq]
        generalize d v = a
        generalize f (vertexPair G v).2 = b
        generalize f (vertexPair G w).2 = c
        revert a b c
        decide
      · rw [h₂ epq ewq, hcore epq, hmw ewq]
        generalize d v = a
        generalize d w = b
        generalize f (vertexPair G v).2 = c
        generalize f (vertexPair G w).2 = e
        revert a b c e
        decide

end LowDimensionalTopology.GridJoin
