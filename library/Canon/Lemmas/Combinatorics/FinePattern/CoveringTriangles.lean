/-
Triangles at every vertex and edge of a subdivided surface complex.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedSurfaceComplex
import Canon.Lemmas.Combinatorics.FinePattern.RegionPattern

/-!
# Every vertex and edge is in a triangle

An edge of a surface complex lies in a triangle.  If every vertex does, then so does every vertex
of its subdivision and of its lift.

## Main results

* `FinePattern.IsSurfaceComplex.exists_triangle_of_edge`: an edge lies in a triangle.
* `FinePattern.exists_triangle_mem_fine`, `FinePattern.exists_triangle_mem_lift`: so does a vertex.
* `FinePattern.Region.exists_triangle_fineRegion`: both in the finest complex of a region.
-/

namespace FinePattern

universe u w

variable {V : Type u} [DecidableEq V] {X : Type w} {K : Set (Finset V)} {b : X → V}
  {σ : Equiv.Perm X}

/-- **An edge of a surface complex lies in a triangle.** -/
theorem IsSurfaceComplex.exists_triangle_of_edge (hK : IsSurfaceComplex K b σ) {e : Finset V}
    (he : e ∈ K) (h2 : e.card = 2) : ∃ t ∈ K, t.card = 3 ∧ e ⊆ t := by
  obtain ⟨a, c, hne, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨d, hda, hdc, hd⟩ : (trianglesAt K a c).Nonempty := by
    by_cases hx : ∃ x, ({a, c} : Finset V) = {b x, b (σ x)}
    · obtain ⟨x, hx⟩ := hx
      refine Set.encard_pos.1 ?_
      have h : ({a, c} : Set V) = {b x, b (σ x)} := by simpa using congrArg SetLike.coe hx
      rcases Set.pair_eq_pair_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hK.boundary x]; norm_num
      · rw [trianglesAt_comm, hK.boundary x]; norm_num
    · exact Set.encard_pos.1
        (by rw [hK.interior a c hne he (fun x h => hx ⟨x, h⟩)]; norm_num)
  refine ⟨_, hd, Finset.card_eq_three.2 ⟨a, c, d, hne, hda.symm, hdc.symm, rfl⟩, ?_⟩
  simp [Finset.insert_subset_iff]

/-- **A vertex of the subdivision lies in a triangle**, if those of the complex do. -/
theorem exists_triangle_mem_fine (hc : IsClosedComplex K)
    (hedge : ∀ e ∈ K, e.card = 2 → ∃ t ∈ K, t.card = 3 ∧ e ⊆ t)
    (hvertex : ∀ a, ∃ t ∈ K, t.card = 3 ∧ a ∈ t) (n : FineVertex K) :
    ∃ τ ∈ cliques (fineGraph K), τ.card = 3 ∧ n ∈ τ := by
  -- an old vertex, a middle and an inner vertex of one triangle
  obtain ⟨t, ht, h3, a, hat, c, hct, hac, hn⟩ : ∃ t ∈ K, t.card = 3 ∧ ∃ a ∈ t, ∃ c ∈ t, a ≠ c ∧
      (n.1 = .old a ∨ n.1 = .mid {a, c} ∨ n.1 = .inner t a) := by
    obtain ⟨⟨a⟩ | ⟨e⟩ | ⟨t, a⟩, hval⟩ := n
    · obtain ⟨t, ht, h3, hat⟩ := hvertex a
      obtain ⟨c, hct, hca⟩ := t.exists_mem_ne (by omega) a
      exact ⟨t, ht, h3, a, hat, c, hct, hca.symm, .inl rfl⟩
    · obtain ⟨t, ht, h3, het⟩ := hedge e hval.1 hval.2
      obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 hval.2
      exact ⟨t, ht, h3, a, het (by simp), c, het (by simp), hac, .inr (.inl rfl)⟩
    · obtain ⟨c, hct, hca⟩ := t.exists_mem_ne (show 1 < t.card by have := hval.2.1; omega) a
      exact ⟨t, hval.1, hval.2.1, a, hval.2.2, c, hct, hca.symm, .inr (.inr rfl)⟩
  have hsub : ({a, c} : Finset V) ⊆ t :=
    Finset.insert_subset hat (Finset.singleton_subset_iff.2 hct)
  let o : FineVertex K := oldVertex a
  let m : FineVertex K :=
    ⟨.mid {a, c}, hc t ht h3 _ hsub (Finset.card_pair hac), Finset.card_pair hac⟩
  let i : FineVertex K := ⟨.inner t a, ht, h3, hat⟩
  have hom : (fineGraph K).Adj o m := Finset.mem_insert_self a {c}
  have hoi : (fineGraph K).Adj o i := rfl
  have hmi : (fineGraph K).Adj m i := ⟨hsub, Finset.mem_insert_self a {c}⟩
  refine ⟨{o, m, i}, ⟨Finset.card_le_three, ?_⟩,
    Finset.card_eq_three.2 ⟨o, m, i, hom.ne, hoi.ne, hmi.ne, rfl⟩, ?_⟩
  · simp [SimpleGraph.isClique_insert, hom, hoi, hmi]
  · rcases hn with h | h | h
    · simp [show n = o from Subtype.ext h]
    · simp [show n = m from Subtype.ext h]
    · simp [show n = i from Subtype.ext h]

/-- **A vertex of a lift lies in a triangle**, if those below do. -/
theorem exists_triangle_mem_lift {π : Type} [Group π] [DecidableEq π] {ι : Type} [DecidableEq ι]
    {K : Set (Finset ι)} {ω : ι → ι → π} (hω : IsCocycle K ω) (hc : IsClosedComplex K)
    (hvertex : ∀ a, ∃ t ∈ K, t.card = 3 ∧ a ∈ t) (v : π × ι) :
    ∃ t ∈ liftFaces K ω, t.card = 3 ∧ v ∈ t := by
  obtain ⟨g, a⟩ := v
  obtain ⟨t, ht, h3, hat⟩ := hvertex a
  obtain ⟨c, d, hac, had, hcd, rfl⟩ : ∃ c d, a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ t = {a, c, d} := by
    obtain ⟨c, d, hcd, he⟩ := Finset.card_eq_two.1
      (show (t.erase a).card = 2 by rw [Finset.card_erase_of_mem hat, h3])
    have hc' : c ∈ t.erase a := by simp [he]
    have hd' : d ∈ t.erase a := by simp [he]
    exact ⟨c, d, (Finset.ne_of_mem_erase hc').symm, (Finset.ne_of_mem_erase hd').symm, hcd,
      by rw [← he, Finset.insert_erase hat]⟩
  exact ⟨_, triangle_mem_liftFaces hω hc hac hcd had ht g,
    Finset.card_eq_three.2 ⟨_, _, _, fun e => hac (congrArg Prod.snd e),
      fun e => had (congrArg Prod.snd e), fun e => hcd (congrArg Prod.snd e), rfl⟩, by simp⟩

attribute [local instance] Region.decEq Region.decEqColour Region.finite in
/-- **The finest complex of a surface region has a triangle at every edge and vertex.** -/
theorem Region.exists_triangle_fineRegion {π : Type} [Group π] {ι : Type} (R : Region π ι)
    (hK : IsSurfaceComplex R.faces R.bd R.next)
    (hvertex : ∀ a, ∃ t ∈ R.faces, t.card = 3 ∧ a ∈ t) :
    (∀ e ∈ R.fineRegion.faces, e.card = 2 → ∃ t ∈ R.fineRegion.faces, t.card = 3 ∧ e ⊆ t) ∧
      ∀ a, ∃ t ∈ R.fineRegion.faces, t.card = 3 ∧ a ∈ t := by
  have h₁ := isSurfaceComplex_fine R.isBoundary hK
  have hv₁ := exists_triangle_mem_fine hK.closed (fun _ he h2 => hK.exists_triangle_of_edge he h2)
    hvertex
  exact ⟨fun _ he h2 =>
      (isSurfaceComplex_fine R.subdivide.isBoundary h₁).exists_triangle_of_edge he h2,
    exists_triangle_mem_fine h₁.closed (fun _ he h2 => h₁.exists_triangle_of_edge he h2) hv₁⟩

end FinePattern
