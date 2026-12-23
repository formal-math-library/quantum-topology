import Canon.Bridge.Proofs.CraneYetter.Moves.Oriented
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Good facets and starrings of edges

Good facets stay good when an edge is starred and were good before, coherent signs go along a
starring, and starring an edge of facets is starring it in the complex of their faces.

## Main results

* `Canon.Pachner.IsGoodFacets.of_starFacets`, `Canon.Pachner.IsGoodFacets.star`: goodness goes
  along a starring.
* `Canon.Pachner.complexOf_starFacets`, `Canon.Pachner.exists_complexOf_of_starEdge`: starrings of
  complexes.
-/

namespace Canon.Pachner

variable {V : Type*}

section Sets

variable [DecidableEq V] {F : Finset (Finset V)} {u v w : V}

/-- A set after the starring, as a set before it. -/
def unstar (u v w : V) (s : Finset V) : Finset V := if w ∈ s then s.erase w ∪ {u, v} else s

/-- The 4-simplices after a starring. -/
theorem mem_starFacets {g : Finset V} :
    g ∈ starFacets F u v w ↔ (g ∈ F ∧ ¬ {u, v} ⊆ g) ∨
      ∃ f ∈ F, {u, v} ⊆ f ∧ (g = insert w (f.erase u) ∨ g = insert w (f.erase v)) := by
  simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  grind

/-- A set of the starred complex does not contain both ends of the edge. -/
theorem not_pair_subset (hw : ∀ f ∈ F, w ∉ f) {g : Finset V}
    (hg : g ∈ starFacets F u v w) : ¬ {u, v} ⊆ g := by
  rcases mem_starFacets.1 hg with ⟨-, h⟩ | ⟨f, hf, hsub, h⟩
  · exact h
  · intro h'
    have hu : u ∈ f := hsub (by simp)
    have hv : v ∈ f := hsub (by simp)
    have hwu : u ≠ w := fun e => hw f hf (e ▸ hu)
    have hwv : v ≠ w := fun e => hw f hf (e ▸ hv)
    rcases h with rfl | rfl
    · simpa [hwu] using h' (by simp : u ∈ ({u, v} : Finset V))
    · simpa [hwv] using h' (by simp : v ∈ ({u, v} : Finset V))

/-- A 4-simplex after the starring comes from one before it. -/
theorem unstar_mem (hw : ∀ f ∈ F, w ∉ f) {g : Finset V} (hg : g ∈ starFacets F u v w) :
    unstar u v w g ∈ F := by
  rcases mem_starFacets.1 hg with ⟨h, -⟩ | ⟨f, hf, hsub, h⟩
  · rwa [unstar, if_neg (hw g h)]
  · have he : ∀ x ∈ ({u, v} : Finset V),
        unstar u v w (insert w (f.erase x)) = f := fun x hx => by
      rw [unstar, if_pos (Finset.mem_insert_self _ _),
        Finset.erase_insert fun h => hw f hf (Finset.mem_of_mem_erase h)]
      ext y
      simp only [Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h => h.elim And.right fun h => hsub h,
        fun h => (em (y = x)).elim (fun e => .inr (e ▸ hx)) fun e => .inl ⟨e, h⟩⟩
    rcases h with rfl | rfl
    · rwa [he u (by simp)]
    · rwa [he v (by simp)]

/-- A set lies in a 4-simplex after the starring just if it does not contain the edge and comes
from a set that lies in one before it. -/
theorem subset_starFacets_iff (huv : u ≠ v) (hw : ∀ f ∈ F, w ∉ f) {s : Finset V} :
    (∃ g ∈ starFacets F u v w, s ⊆ g) ↔
      ¬ {u, v} ⊆ s ∧ ∃ f ∈ F, unstar u v w s ⊆ f := by
  constructor
  · rintro ⟨g, hg, hsg⟩
    refine ⟨fun h => not_pair_subset hw hg (h.trans hsg), unstar u v w g, unstar_mem hw hg, ?_⟩
    unfold unstar
    split_ifs with h1 h2 h2
    · exact Finset.union_subset_union (Finset.erase_subset_erase _ hsg) le_rfl
    · exact absurd (hsg h1) h2
    · exact fun x hx => Finset.mem_union_left _
        (Finset.mem_erase.2 ⟨fun e => h1 (e ▸ hx), hsg hx⟩)
    · exact hsg
  · rintro ⟨hs, f, hf, hsf⟩
    by_cases hsub : {u, v} ⊆ f
    · obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hs
      refine ⟨insert w (f.erase x), mem_starFacets.2 (.inr ⟨f, hf, hsub, ?_⟩), fun y hy => ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact .inl rfl
        · exact .inr (by rw [Finset.mem_singleton.1 hx])
      · by_cases hyw : y = w
        · exact hyw ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => hxs (e ▸ hy), hsf ?_⟩)
          unfold unstar
          split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hyw, hy⟩)
          · exact hy
    · have hws : w ∉ s := fun h => hsub fun x hx => hsf (by
        rw [unstar, if_pos h]; exact Finset.mem_union_right _ hx)
      rw [unstar, if_neg hws] at hsf
      exact ⟨f, mem_starFacets.2 (.inl ⟨hf, hsub⟩), hsf⟩

/-- Starring an edge of the facets stars it in the complex of their faces. -/
theorem complexOf_starFacets (huv : u ≠ v) (hw : ∀ f ∈ F, w ∉ f) :
    complexOf (starFacets F u v w) = Stellar.starEdge u v w (complexOf F) := by
  ext s
  simp only [complexOf, Stellar.starEdge, Set.mem_ofPred_eq]
  rw [subset_starFacets_iff huv hw, show (if w ∈ s then s.erase w ∪ {u, v} else s) =
    unstar u v w s from rfl]
  constructor
  · rintro (rfl | ⟨h, f, hf, hsf⟩)
    · exact ⟨by simp, .inl (by simp [unstar])⟩
    · exact ⟨h, .inr ⟨f, hf, hsf⟩⟩
  · rintro ⟨h, he | hex⟩
    · refine .inl ?_
      unfold unstar at he
      split_ifs at he
      · simp at he
      · exact he
    · exact .inr ⟨h, hex⟩

omit [DecidableEq V] in
/-- The complex of facets with five vertices each has them among its members. -/
theorem mem_complexOf {f : Finset V} (hf : f ∈ F) : f ∈ complexOf F := .inr ⟨f, hf, le_rfl⟩

/-- A complex whose starring is the complex of facets is the complex of facets itself. -/
theorem exists_complexOf_of_starEdge {A : Set (Finset V)} (hA : Stellar.IsComplex A) (huv : u ≠ v)
    (hw : w ∉ Stellar.verts A) (hedge : {u, v} ∈ A) {G : Finset (Finset V)} (hG : IsPseudoFacets G)
    (h : Stellar.starEdge u v w A = complexOf G) :
    ∃ F : Finset (Finset V), complexOf F = A ∧ (∀ f ∈ F, f.card = 5) ∧ (∀ f ∈ F, w ∉ f) ∧
      (∃ f ∈ F, {u, v} ⊆ f) ∧ starFacets F u v w = G := by
  have mem : ∀ g ∈ G, ¬ {u, v} ⊆ g ∧ unstar u v w g ∈ A := fun g hg => by
    have hg' := mem_complexOf hg
    rw [← h] at hg'
    exact hg'
  have fresh : ∀ s ∈ A, w ∉ s := fun s hs hws => hw ⟨s, hs, hws⟩
  have hwu : u ≠ w := fun e => fresh _ hedge (e ▸ by simp)
  have hwv : v ≠ w := fun e => fresh _ hedge (e ▸ by simp)
  -- a member of the starring lies in a facet
  have inG : ∀ s : Finset V, s ≠ ∅ → ¬ {u, v} ⊆ s → unstar u v w s ∈ A → ∃ g ∈ G, s ⊆ g :=
    fun s hs h1 h2 => (show s ∈ complexOf G from h ▸ (⟨h1, h2⟩ : s ∈ Stellar.starEdge u v w A))
      |>.resolve_left hs
  -- a facet at the new vertex has one end of the edge
  have one : ∀ g ∈ G, w ∈ g → u ∈ g ∨ v ∈ g := by
    intro g hg hwg
    by_contra hno
    rw [not_or] at hno
    obtain ⟨x, hx⟩ : (g.erase w).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hwg, hG.card_eq g hg]; omega)
    obtain ⟨hxw, hxg⟩ := Finset.mem_erase.1 hx
    have hA' := (mem g hg).2
    rw [unstar, if_pos hwg] at hA'
    have key : ∀ a ∈ ({u, v} : Finset V), insert a (g.erase x) ∈ G := by
      intro a ha
      have haw : a ≠ w := by
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hwu
        · exact Finset.mem_singleton.1 ha ▸ hwv
      have hag : a ∉ g := by
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hno.1
        · exact Finset.mem_singleton.1 ha ▸ hno.2
      have hc : (insert a (g.erase x)).card = 5 := by
        rw [Finset.card_insert_of_notMem fun h => hag (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hxg, hG.card_eq g hg]
      have hnot : ¬ {u, v} ⊆ insert a (g.erase x) := fun hs => by
        have h1 : u = a :=
          (Finset.mem_insert.1 (hs (by simp : u ∈ ({u, v} : Finset V)))).resolve_right
            fun h => hno.1 (Finset.mem_of_mem_erase h)
        have h2 : v = a :=
          (Finset.mem_insert.1 (hs (by simp : v ∈ ({u, v} : Finset V)))).resolve_right
            fun h => hno.2 (Finset.mem_of_mem_erase h)
        exact huv (h1.trans h2.symm)
      obtain ⟨g', hg', hsub⟩ := inG _ (Finset.insert_nonempty _ _).ne_empty hnot (by
        rw [unstar, if_pos (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxw.symm, hwg⟩))]
        refine hA.mono hA' fun y hy => ?_
        rcases Finset.mem_union.1 hy with hy | hy
        · obtain ⟨hyw, hy⟩ := Finset.mem_erase.1 hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Finset.mem_union_right _ ha
          · exact Finset.mem_union_left _
              (Finset.mem_erase.2 ⟨hyw, Finset.mem_of_mem_erase hy⟩)
        · exact Finset.mem_union_right _ hy)
      rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hG.card_eq g' hg', hc])]
    have hτ : (g.erase x).card = 4 := by
      rw [Finset.card_erase_of_mem hxg, hG.card_eq g hg]
    have h3 : ({g, insert u (g.erase x), insert v (g.erase x)} : Finset (Finset V)) ⊆
        G.filter fun q => g.erase x ⊆ q := by
      simp [Finset.insert_subset_iff, hg, key, Finset.erase_subset, Finset.subset_insert]
    have := Finset.card_le_card h3
    rw [hG.tetrahedron _ hτ g hg (Finset.erase_subset _ _), Finset.card_eq_three.2
      ⟨_, _, _, fun e => hno.1 (by rw [e]; exact Finset.mem_insert_self u _),
        fun e => hno.2 (by rw [e]; exact Finset.mem_insert_self v _),
        fun e => huv ((Finset.insert_inj fun h => hno.1 (Finset.mem_of_mem_erase h)).1 e),
        rfl⟩] at this
    omega
  have hcard : ∀ g ∈ G, (unstar u v w g).card = 5 := by
    intro g hg
    unfold unstar
    split_ifs with hwg
    · rcases one g hg hwg with hu | hv
      · have hv : v ∉ g := fun hv => (mem g hg).1 (by simp [Finset.insert_subset_iff, hu, hv])
        rw [Finset.union_insert, Finset.insert_eq_of_mem
            (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hwu, hu⟩)), Finset.union_comm,
          ← Finset.insert_eq, Finset.card_insert_of_notMem fun h => hv (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hwg, hG.card_eq g hg]
      · have hu : u ∉ g := fun hu => (mem g hg).1 (by simp [Finset.insert_subset_iff, hu, hv])
        rw [Finset.union_insert, Finset.union_comm, ← Finset.insert_eq,
          Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨hwv, hv⟩),
          Finset.card_insert_of_notMem fun h => hu (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hwg, hG.card_eq g hg]
    · exact hG.card_eq g hg
  refine ⟨G.image (unstar u v w), ?_, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro (rfl | ⟨f, hf, hsf⟩)
      · exact hA.empty_mem
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
        exact hA.mono (mem g hg).2 hsf
    · intro hs
      by_cases hs0 : s = ∅
      · exact .inl hs0
      refine .inr ?_
      by_cases hsub : {u, v} ⊆ s
      · have hu : u ∈ s := hsub (by simp)
        have hv : v ∈ s := hsub (by simp)
        have hback : unstar u v w (insert w (s.erase u)) = s := by
          rw [unstar, if_pos (Finset.mem_insert_self _ _),
            Finset.erase_insert fun h => fresh s hs (Finset.mem_of_mem_erase h)]
          ext y
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          grind
        obtain ⟨g, hg, hsg⟩ := inG (insert w (s.erase u)) (Finset.insert_nonempty _ _).ne_empty
          (fun h' => by
            have := h' (by simp : u ∈ ({u, v} : Finset V))
            simp [hwu] at this)
          (by rwa [hback])
        refine ⟨_, Finset.mem_image_of_mem _ hg, ?_⟩
        rw [unstar, if_pos (hsg (Finset.mem_insert_self _ _))]
        intro y hy
        by_cases hyu : y = u
        · exact Finset.mem_union_right _ (by simp [hyu])
        · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun e => fresh s hs (e ▸ hy),
            hsg (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyu, hy⟩))⟩)
      · obtain ⟨g, hg, hsg⟩ := inG s hs0 hsub (by rwa [unstar, if_neg (fresh s hs)])
        refine ⟨_, Finset.mem_image_of_mem _ hg, fun y hy => ?_⟩
        unfold unstar
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun e => fresh s hs (e ▸ hy), hsg hy⟩)
        · exact hsg hy
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    exact hcard g hg
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    exact fresh _ (mem g hg).2
  · obtain ⟨g, hg, hsg⟩ := inG {w} (Finset.singleton_nonempty w).ne_empty
      (fun h' => hwu (Finset.mem_singleton.1 (h' (by simp : u ∈ ({u, v} : Finset V)))))
      (by simpa [unstar] using hedge)
    refine ⟨_, Finset.mem_image_of_mem _ hg, ?_⟩
    rw [unstar, if_pos (hsg (Finset.mem_singleton_self w))]
    exact Finset.subset_union_right
  · have hFw : ∀ f ∈ G.image (unstar u v w), w ∉ f := fun f hf => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      exact fresh _ (mem g hg).2
    refine Finset.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩
    · have hg5 : g.card = 5 := by
        rcases mem_starFacets.1 hg with ⟨hgF, -⟩ | ⟨f, hf, hsub, hcase⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hgF
          exact hcard q hq
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
          rcases hcase with rfl | rfl <;>
            rw [Finset.card_insert_of_notMem fun h => hFw _ hf (Finset.mem_of_mem_erase h),
              Finset.card_erase_of_mem (hsub (by simp)), hcard q hq]
      obtain ⟨q, hq, hgq⟩ := inG g (by rintro rfl; simp at hg5) (not_pair_subset hFw hg) (by
        obtain ⟨q, hq, he⟩ := Finset.mem_image.1 (unstar_mem hFw hg)
        exact he ▸ (mem q hq).2)
      rwa [Finset.eq_of_subset_of_card_le hgq (by rw [hG.card_eq q hq, hg5])]
    · obtain ⟨g', hg', hsub⟩ := (subset_starFacets_iff huv hFw (s := g)).2
        ⟨(mem g hg).1, _, Finset.mem_image_of_mem _ hg, le_rfl⟩
      have hg'5 : g'.card ≤ 5 := by
        rcases mem_starFacets.1 hg' with ⟨hgF, -⟩ | ⟨f, hf, hpf, hcase⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hgF
          exact (hcard q hq).le
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
          rcases hcase with rfl | rfl <;>
            rw [Finset.card_insert_of_notMem fun h => hFw _ hf (Finset.mem_of_mem_erase h),
              Finset.card_erase_of_mem (hpf (by simp)), hcard q hq]
      rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hG.card_eq g hg]; exact hg'5)]

variable (huv : u ≠ v) (hw : ∀ f ∈ F, w ∉ f) (h5 : ∀ f ∈ F, f.card = 5)

/-- The faces with `k` vertices. -/
theorem mem_facesOfCard {k : ℕ} {s : Finset V} :
    s ∈ facesOfCard F k ↔ s.card = k ∧ ∃ f ∈ F, s ⊆ f := by
  simp only [facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨f, hf, hs, hc⟩ => ⟨hc, f, hf, hs⟩, fun ⟨hc, f, hf, hs⟩ => ⟨f, hf, hs, hc⟩⟩

include huv hw

/-- The faces at `e` after the starring, counted by those at `e` and at `e` with the edge before
it. -/
theorem card_cofacesOfCard_starFacets {e : Finset V} (k : ℕ) :
    ((cofacesOfCard (starFacets F u v w) e k).card : ℤ) =
      (if w ∈ e then 0 else
        ((cofacesOfCard F e k).card : ℤ) - (cofacesOfCard F (e ∪ {u, v}) k).card) +
      ((({u, v} : Finset V) \ e).card) * (cofacesOfCard F (e.erase w ∪ {u, v}) k).card +
      (if Disjoint {u, v} e then
        ((cofacesOfCard F (e.erase w ∪ {u, v}) (k + 1)).card : ℤ) else 0) := by
  classical
  set L := e.erase w ∪ {u, v} with hL
  have hwL : ∀ s : Finset V, (∃ f ∈ F, s ⊆ f) → w ∉ s := fun s ⟨f, hf, hs⟩ h => hw f hf (hs h)
  set S := cofacesOfCard (starFacets F u v w) e k
  have hS : ∀ s, s ∈ S ↔ s.card = k ∧ ¬ {u, v} ⊆ s ∧ (∃ f ∈ F, unstar u v w s ⊆ f) ∧ e ⊆ s := by
    intro s
    simp only [S, cofacesOfCard, Finset.mem_filter, mem_facesOfCard, subset_starFacets_iff huv hw]
    tauto
  have hT : ∀ (d : Finset V) (m : ℕ) s,
      s ∈ cofacesOfCard F d m ↔ s.card = m ∧ (∃ f ∈ F, s ⊆ f) ∧ d ⊆ s := by
    intro d m s
    simp only [cofacesOfCard, Finset.mem_filter, mem_facesOfCard]
    tauto
  -- no new vertex
  have hA : ((S.filter fun s => w ∉ s).card : ℤ) = if w ∈ e then 0 else
      ((cofacesOfCard F e k).card : ℤ) - (cofacesOfCard F (e ∪ {u, v}) k).card := by
    split_ifs with hwe
    · rw [Finset.filter_eq_empty_iff.2 fun s hs h => h (((hS s).1 hs).2.2.2 hwe)]
      rfl
    · have h₁ : S.filter (fun s => w ∉ s) =
          (cofacesOfCard F e k).filter fun s => ¬ {u, v} ⊆ s := by
        ext s
        rw [Finset.mem_filter, Finset.mem_filter, hS, hT]
        constructor
        · rintro ⟨⟨hc, hp, hex, hes⟩, hws⟩
          rw [unstar, if_neg hws] at hex
          exact ⟨⟨hc, hex, hes⟩, hp⟩
        · rintro ⟨⟨hc, hex, hes⟩, hp⟩
          have hws := hwL s hex
          exact ⟨⟨hc, hp, by rwa [unstar, if_neg hws], hes⟩, hws⟩
      have h₂ : cofacesOfCard F (e ∪ {u, v}) k =
          (cofacesOfCard F e k).filter fun s => {u, v} ⊆ s := by
        ext s
        rw [Finset.mem_filter, hT, hT, Finset.union_subset_iff]
        tauto
      rw [h₁, h₂, ← Finset.card_filter_add_card_filter_not (s := cofacesOfCard F e k)
        (p := fun s => {u, v} ⊆ s)]
      push_cast
      ring
  -- the new vertex and one end of the edge
  have hB : ∀ x y : V, ({x, y} : Finset V) = {u, v} →
      ((S.filter fun s => w ∈ s).filter fun s => y ∈ s).card =
        if x ∈ e then 0 else (cofacesOfCard F L k).card := by
    intro x y hxy
    have hne : x ≠ y := fun h => huv (by
      subst h
      have hu : u ∈ ({x, x} : Finset V) := hxy ▸ by simp
      have hv : v ∈ ({x, x} : Finset V) := hxy ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hu hv
      rw [hu, hv])
    have hxL : x ∈ ({u, v} : Finset V) := hxy ▸ by simp
    have hyL : y ∈ ({u, v} : Finset V) := hxy ▸ by simp
    have hpair : ∀ s : Finset V, {u, v} ⊆ s ↔ x ∈ s ∧ y ∈ s := fun s => by
      rw [← hxy]; simp [Finset.insert_subset_iff]
    have hnx : ∀ s : Finset V, ¬ {u, v} ⊆ s → y ∈ s → x ∉ s := fun s hs hy hx =>
      hs ((hpair s).2 ⟨hx, hy⟩)
    split_ifs with hxe
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs hy => by
        obtain ⟨-, hp, -, hes⟩ := (hS s).1 (Finset.mem_filter.1 hs).1
        exact hnx s hp hy (hes hxe))
    · refine Finset.card_bij' (fun s _ => insert x (s.erase w)) (fun s _ => insert w (s.erase x))
        (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
      · simp only [Finset.mem_filter, hS] at hs
        obtain ⟨⟨⟨hc, hp, ⟨f, hf, hsf⟩, hes⟩, hws⟩, hy⟩ := hs
        rw [unstar, if_pos hws] at hsf
        have hyw : y ≠ w := fun h => hw f hf (h ▸ hsf (Finset.mem_union_right _ hyL))
        refine (hT L k _).2 ⟨?_, ⟨f, hf, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem fun h => hnx s hp hy (Finset.mem_of_mem_erase h),
            Finset.card_erase_of_mem hws, hc]
          have : 0 < k := hc ▸ Finset.card_pos.2 ⟨w, hws⟩
          omega
        · exact Finset.insert_subset (hsf (Finset.mem_union_right _ hxL))
            (Finset.subset_union_left.trans hsf)
        · refine Finset.union_subset (fun z hz => Finset.mem_insert_of_mem
            (Finset.erase_subset_erase _ hes hz)) ?_
          rw [← hxy]
          simp [Finset.insert_subset_iff, hy, hyw]
      · obtain ⟨hc, ⟨f, hf, hsf⟩, hLs⟩ := (hT L k s).1 hs
        have hxs : x ∈ s := hLs (Finset.mem_union_right _ hxL)
        have hys : y ∈ s := hLs (Finset.mem_union_right _ hyL)
        have hws : w ∉ s := fun h => hw f hf (hsf h)
        have hwx : w ≠ x := fun h => hws (h ▸ hxs)
        simp only [Finset.mem_filter, hS]
        refine ⟨⟨⟨?_, fun h => ?_, ⟨f, hf, ?_⟩, fun z hz => ?_⟩, Finset.mem_insert_self _ _⟩,
          Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne.symm, hys⟩)⟩
        · rw [Finset.card_insert_of_notMem fun h => hws (Finset.mem_of_mem_erase h),
            Finset.card_erase_of_mem hxs, hc]
          have : 0 < k := hc ▸ Finset.card_pos.2 ⟨x, hxs⟩
          omega
        · simpa [hwx.symm] using h hxL
        · rw [unstar, if_pos (Finset.mem_insert_self _ _),
            Finset.erase_insert fun h => hws (Finset.mem_of_mem_erase h)]
          exact Finset.union_subset ((Finset.erase_subset _ _).trans hsf)
            (Finset.subset_union_right.trans (hLs.trans hsf))
        · by_cases hzw : z = w
          · exact hzw ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2
              ⟨fun h => hxe (h ▸ hz), hLs (Finset.mem_union_left _
                (Finset.mem_erase.2 ⟨hzw, hz⟩))⟩)
      · simp only [Finset.mem_filter, hS] at hs
        obtain ⟨⟨⟨-, hp, -⟩, hws⟩, hy⟩ := hs
        rw [Finset.erase_insert fun h => hnx s hp hy (Finset.mem_of_mem_erase h),
          Finset.insert_erase hws]
      · obtain ⟨-, ⟨f, hf, hsf⟩, hLs⟩ := (hT L k s).1 hs
        rw [Finset.erase_insert fun h => hw f hf (hsf (Finset.mem_of_mem_erase h)),
          Finset.insert_erase (hLs (Finset.mem_union_right _ hxL))]
  -- the new vertex and no end of the edge
  have hC : ((S.filter fun s => w ∈ s).filter fun s => u ∉ s ∧ v ∉ s).card =
      if Disjoint {u, v} e then (cofacesOfCard F L (k + 1)).card else 0 := by
    split_ifs with hd
    · refine Finset.card_bij' (fun s _ => s.erase w ∪ {u, v})
        (fun s _ => insert w (s \ {u, v})) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
        fun s hs => ?_
      · simp only [Finset.mem_filter, hS] at hs
        obtain ⟨⟨⟨hc, -, ⟨f, hf, hsf⟩, hes⟩, hws⟩, hu, hv⟩ := hs
        rw [unstar, if_pos hws] at hsf
        refine (hT L _ _).2 ⟨?_, ⟨f, hf, hsf⟩,
          Finset.union_subset_union (Finset.erase_subset_erase _ hes) le_rfl⟩
        rw [Finset.card_union_of_disjoint ((disjoint_pair (fun h => hu (Finset.mem_of_mem_erase h))
          fun h => hv (Finset.mem_of_mem_erase h)).symm), Finset.card_erase_of_mem hws, hc,
          Finset.card_pair huv]
        have : 0 < k := hc ▸ Finset.card_pos.2 ⟨w, hws⟩
        omega
      · obtain ⟨hc, ⟨f, hf, hsf⟩, hLs⟩ := (hT L _ s).1 hs
        have hp : {u, v} ⊆ s := Finset.subset_union_right.trans hLs
        have hws : w ∉ s := fun h => hw f hf (hsf h)
        have hwu : u ≠ w := fun h => hws (h ▸ hp (by simp))
        have hwv : v ≠ w := fun h => hws (h ▸ hp (by simp))
        simp only [Finset.mem_filter, hS]
        refine ⟨⟨⟨?_, fun h => ?_, ⟨f, hf, ?_⟩, fun z hz => ?_⟩, Finset.mem_insert_self _ _⟩,
          by simp [hwu], by simp [hwv]⟩
        · rw [Finset.card_insert_of_notMem fun h => hws (Finset.mem_sdiff.1 h).1,
            Finset.card_sdiff_of_subset hp, hc, Finset.card_pair huv]
          have := Finset.card_le_card hp
          rw [Finset.card_pair huv, hc] at this
          omega
        · simpa [hwu] using h (by simp : u ∈ ({u, v} : Finset V))
        · rw [unstar, if_pos (Finset.mem_insert_self _ _),
            Finset.erase_insert fun h => hws (Finset.mem_sdiff.1 h).1,
            Finset.sdiff_union_of_subset hp]
          exact hsf
        · by_cases hzw : z = w
          · exact hzw ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2
              ⟨hLs (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzw, hz⟩)),
                fun h => Finset.disjoint_left.1 hd h hz⟩)
      · simp only [Finset.mem_filter, hS] at hs
        obtain ⟨⟨-, hws⟩, hu, hv⟩ := hs
        rw [Finset.union_sdiff_cancel_right ((disjoint_pair
          (fun h => hu (Finset.mem_of_mem_erase h)) fun h => hv (Finset.mem_of_mem_erase h)).symm),
          Finset.insert_erase hws]
      · obtain ⟨-, ⟨f, hf, hsf⟩, hLs⟩ := (hT L _ s).1 hs
        rw [Finset.erase_insert fun h => hw f hf (hsf (Finset.mem_sdiff.1 h).1),
          Finset.sdiff_union_of_subset (Finset.subset_union_right.trans hLs)]
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs h => ?_)
      obtain ⟨-, -, -, hes⟩ := (hS s).1 (Finset.mem_filter.1 hs).1
      exact hd (disjoint_pair (fun h' => h.1 (hes h')) fun h' => h.2 (hes h'))
  have hsplit : (S.filter fun s => w ∈ s).card =
      ((S.filter fun s => w ∈ s).filter fun s => v ∈ s).card +
      ((S.filter fun s => w ∈ s).filter fun s => u ∈ s).card +
      ((S.filter fun s => w ∈ s).filter fun s => u ∉ s ∧ v ∉ s).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun s => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter]
      tauto
    · refine Finset.disjoint_filter.2 fun s hs hv hu => ?_
      exact ((hS s).1 (Finset.mem_filter.1 hs).1).2.1 (by simp [Finset.insert_subset_iff, hu, hv])
  have hcardS : (S.card : ℤ) = (S.filter fun s => w ∉ s).card +
      (S.filter fun s => w ∈ s).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun s => w ∈ s)]
    push_cast
    ring
  have hnum : (({u, v} : Finset V) \ e).card =
      (if u ∈ e then 0 else 1) + if v ∈ e then 0 else 1 := by
    rw [Finset.sdiff_eq_filter]
    by_cases h1 : u ∈ e <;> by_cases h2 : v ∈ e <;>
      simp [h1, h2, huv, Finset.filter_insert, Finset.filter_singleton]
  rw [hcardS, hA, hsplit, hB u v rfl, hB v u (Finset.pair_comm v u), hC, hnum]
  split_ifs <;> push_cast <;> ring

omit huv hw in
/-- The 4-simplices at a set are its cofaces with five vertices. -/
theorem cofacesOfCard_five (h5 : ∀ f ∈ F, f.card = 5) (s : Finset V) :
    cofacesOfCard F s 5 = F.filter fun f => s ⊆ f := by
  ext f
  simp only [cofacesOfCard, Finset.mem_filter, mem_facesOfCard]
  refine and_congr_left fun _ => ⟨fun ⟨hc, g, hg, hfg⟩ => ?_, fun hf => ⟨h5 f hf, f, hf, le_rfl⟩⟩
  rwa [Finset.eq_of_subset_of_card_le hfg (by rw [h5 g hg, hc])]

omit huv hw in
/-- No face is smaller than what it contains, or bigger than a 4-simplex. -/
theorem card_cofacesOfCard_eq_zero (h5 : ∀ f ∈ F, f.card = 5) {s : Finset V} {k : ℕ}
    (h : k < s.card ∨ 5 < k) : (cofacesOfCard F s k).card = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx hsx => ?_)
  obtain ⟨hc, f, hf, hxf⟩ := mem_facesOfCard.1 hx
  have := Finset.card_le_card hsx
  have := Finset.card_le_card hxf
  rw [h5 f hf] at this
  omega

omit huv hw in
/-- A face is its own only coface with as many vertices. -/
theorem card_cofacesOfCard_self {s f : Finset V} (hf : f ∈ F) (hsf : s ⊆ f) {k : ℕ}
    (hc : s.card = k) : (cofacesOfCard F s k).card = 1 := by
  refine Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨mem_facesOfCard.2 ⟨hc, f, hf, hsf⟩, le_rfl⟩, fun x hx => ?_⟩⟩
  obtain ⟨hx, hsx⟩ := Finset.mem_filter.1 hx
  exact (Finset.eq_of_subset_of_card_le hsx (by rw [(mem_facesOfCard.1 hx).1, hc])).symm

omit huv hw in
/-- Around a triangle there are as many tetrahedra as 4-simplices. -/
theorem card_cofacesOfCard_triangle (h5 : ∀ f ∈ F, f.card = 5) {s : Finset V} (hs : s.card = 3)
    (htet : ∀ τ ∈ cofacesOfCard F s 4, (F.filter fun g => τ ⊆ g).card = 2) :
    (cofacesOfCard F s 4).card = (cofacesOfCard F s 5).card := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun τ f : Finset V => τ ⊆ f)
    (s := cofacesOfCard F s 4) (t := cofacesOfCard F s 5)
  rw [Finset.sum_eq_card_nsmul (b := 2), Finset.sum_eq_card_nsmul (b := 2)] at h
  · simpa using h
  · intro f hf
    obtain ⟨hf', hsf⟩ := Finset.mem_filter.1 hf
    obtain ⟨hfc, g, hg, hfg⟩ := mem_facesOfCard.1 hf'
    have hset : Finset.bipartiteBelow (fun τ f : Finset V => τ ⊆ f) (cofacesOfCard F s 4) f =
        (f \ s).image f.erase := by
      ext τ
      simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff,
        cofacesOfCard, mem_facesOfCard]
      constructor
      · rintro ⟨⟨⟨hc, -⟩, hsτ⟩, hτf⟩
        obtain ⟨x, hxf, hxτ⟩ := Finset.not_subset.1 (show ¬ f ⊆ τ from fun h' => by
          have := Finset.card_le_card h'
          omega)
        refine ⟨x, ⟨hxf, fun h' => hxτ (hsτ h')⟩, (Finset.eq_of_subset_of_card_le
          (show τ ⊆ f.erase x from fun y hy =>
            Finset.mem_erase.2 ⟨fun e => hxτ (e ▸ hy), hτf hy⟩)
          (by rw [Finset.card_erase_of_mem hxf, hfc, hc])).symm⟩
      · rintro ⟨x, ⟨hxf, hxs⟩, rfl⟩
        exact ⟨⟨⟨by rw [Finset.card_erase_of_mem hxf, hfc], g, hg,
          (Finset.erase_subset _ _).trans hfg⟩,
          fun y hy => Finset.mem_erase.2 ⟨fun e => hxs (e ▸ hy), hsf hy⟩⟩,
          Finset.erase_subset _ _⟩
    rw [hset, Finset.card_image_of_injOn ((Bistellar.erase_injOn f).mono
      fun x hx => (Finset.mem_sdiff.1 hx).1), Finset.card_sdiff_of_subset hsf, hfc, hs]
  · intro τ hτ
    rw [← htet τ hτ, Finset.bipartiteAbove, cofacesOfCard_five h5, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun f _ => ?_)
    exact ⟨And.right, fun h' => ⟨(Finset.mem_filter.1 hτ).2.trans h', h'⟩⟩

include h5

/-- Good facets come from good facets before the starring. -/
theorem IsGoodFacets.of_starFacets (hG : IsGoodFacets (starFacets F u v w)) :
    IsGoodFacets F := by
  classical
  have h5' : ∀ g ∈ starFacets F u v w, g.card = 5 := hG.card_eq
  -- the face after the starring that stands for a face before it
  have child : ∀ s : Finset V, ∀ f ∈ F, s ⊆ f → ∃ s', ¬ {u, v} ⊆ s' ∧ unstar u v w s' = s ∧
      s'.card = s.card ∧ (∃ g ∈ starFacets F u v w, s' ⊆ g) ∧
      (({u, v} ⊆ s ∧ s' = insert w (s.erase u)) ∨ (¬ {u, v} ⊆ s ∧ s' = s)) := by
    intro s f hf hsf
    have hws : w ∉ s := fun h => hw f hf (hsf h)
    by_cases hp : {u, v} ⊆ s
    · have hu : u ∈ s := hp (by simp)
      have hnp : ¬ {u, v} ⊆ insert w (s.erase u) := fun h => by
        have hwu : u ≠ w := fun e => hws (e ▸ hu)
        simpa [hwu] using h (by simp : u ∈ ({u, v} : Finset V))
      have hun : unstar u v w (insert w (s.erase u)) = s := by
        rw [unstar, if_pos (Finset.mem_insert_self _ _),
          Finset.erase_insert fun h => hws (Finset.mem_of_mem_erase h)]
        ext y
        simp only [Finset.mem_union, Finset.mem_erase]
        exact ⟨fun h => h.elim And.right fun h => hp h,
          fun h => (em (y = u)).elim (fun e => .inr (e ▸ by simp)) fun e => .inl ⟨e, h⟩⟩
      exact ⟨_, hnp, hun, by rw [Finset.card_insert_of_notMem
          fun h => hws (Finset.mem_of_mem_erase h), Finset.card_erase_of_mem hu,
          Nat.sub_add_cancel (Finset.card_pos.2 ⟨u, hu⟩)],
        (subset_starFacets_iff huv hw).2 ⟨hnp, f, hf, hun.symm ▸ hsf⟩, .inl ⟨hp, rfl⟩⟩
    · exact ⟨s, hp, if_neg hws, rfl, (subset_starFacets_iff huv hw).2
        ⟨hp, f, hf, by rwa [unstar, if_neg hws]⟩, .inr ⟨hp, rfl⟩⟩
  have htet : ∀ τ : Finset V, τ.card = 4 → ∀ f ∈ F, τ ⊆ f →
      (F.filter fun g => τ ⊆ g).card = 2 := by
    intro τ hc f hf hτf
    obtain ⟨τ', hp', hun, hc', ⟨g, hg, hτg⟩, hcase⟩ := child τ f hf hτf
    have h2 := hG.tetrahedron τ' (hc'.trans hc) g hg hτg
    rw [← cofacesOfCard_five h5', ← Nat.cast_inj (R := ℤ),
      card_cofacesOfCard_starFacets huv hw] at h2
    rw [← cofacesOfCard_five h5, ← Nat.cast_inj (R := ℤ), ← h2]
    have hwτ : w ∉ τ := fun h => hw f hf (hτf h)
    have h6 : ∀ s, (cofacesOfCard F s 6).card = 0 := fun s =>
      card_cofacesOfCard_eq_zero h5 (.inr (by omega))
    rcases hcase with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · have hu : u ∈ τ := hp (by simp)
      have hv : v ∈ τ := hp (by simp)
      have e1 : ({u, v} : Finset V) \ insert w (τ.erase u) = {u} := by
        have hwu : u ≠ w := fun e => hwτ (e ▸ hu)
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        refine ⟨fun ⟨h1, h2⟩ => h1.elim id fun e => absurd (.inr ⟨e ▸ huv.symm, e ▸ hv⟩) h2,
          fun e => ⟨.inl e, fun h => h.elim (fun h => hwu (e.symm.trans h)) fun h => h.1 e⟩⟩
      have e2 : (insert w (τ.erase u)).erase w ∪ {u, v} = τ := by
        have h := hun
        rwa [unstar, if_pos (Finset.mem_insert_self _ _)] at h
      rw [if_pos (Finset.mem_insert_self _ _), e1, e2, h6]
      simp
    · rw [if_neg hwτ, Finset.erase_eq_of_notMem hwτ, h6]
      by_cases hd : Disjoint {u, v} τ'
      · have : (cofacesOfCard F (τ' ∪ {u, v}) 5).card = 0 := card_cofacesOfCard_eq_zero h5 (.inl (by
          rw [Finset.card_union_of_disjoint hd.symm, hc, Finset.card_pair huv]; omega))
        rw [this]; simp
      · obtain ⟨x, hx, hxτ⟩ := Finset.not_disjoint_iff.1 hd
        have : (({u, v} : Finset V) \ τ').card = 1 := by
          obtain ⟨y, hy, hyτ⟩ := Finset.not_subset.1 hp
          refine Finset.card_eq_one.2 ⟨y, Finset.eq_singleton_iff_unique_mem.2
            ⟨Finset.mem_sdiff.2 ⟨hy, hyτ⟩, fun z hz => ?_⟩⟩
          obtain ⟨hz, hzτ⟩ := Finset.mem_sdiff.1 hz
          have hxy : x ≠ y := fun e => hyτ (e ▸ hxτ)
          have hxz : x ≠ z := fun e => hzτ (e ▸ hxτ)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
          grind
        simp [this]
  refine ⟨h5, htet, fun e hec f hf f' hf' hef hef' => ?_, fun e hec f hf hef => ?_⟩
  · obtain ⟨e', hp', hun, hc', -, -⟩ := child e f hf hef
    have lift : ∀ f ∈ F, e ⊆ f → ∃ g ∈ starFacets F u v w, e' ⊆ g ∧ unstar u v w g = f := by
      intro f hf hef
      obtain ⟨g, hg, heg⟩ := (subset_starFacets_iff huv hw).2 ⟨hp', f, hf, hun.symm ▸ hef⟩
      by_cases hpf : {u, v} ⊆ f
      · obtain ⟨x, hx, hxe⟩ := Finset.not_subset.1 hp'
        have hxf : insert w (f.erase x) ∈ starFacets F u v w := by
          refine mem_starFacets.2 (.inr ⟨f, hf, hpf, ?_⟩)
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact .inl rfl
          · exact .inr (by rw [Finset.mem_singleton.1 hx])
        refine ⟨_, hxf, fun y hy => ?_, ?_⟩
        · by_cases hyw : y = w
          · exact hyw ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e' => hxe (e' ▸ hy), hef ?_⟩)
            rw [← hun, unstar]
            split_ifs
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hyw, hy⟩)
            · exact hy
        · rw [unstar, if_pos (Finset.mem_insert_self _ _),
            Finset.erase_insert fun h => hw f hf (Finset.mem_of_mem_erase h)]
          ext y
          simp only [Finset.mem_union, Finset.mem_erase]
          exact ⟨fun h => h.elim And.right fun h => hpf h,
            fun h => (em (y = x)).elim (fun e => .inr (e ▸ hx)) fun e => .inl ⟨e, h⟩⟩
      · have hwe : w ∉ e' := fun h => hpf (by
          rw [unstar, if_pos h] at hun
          exact Finset.subset_union_right.trans (hun.le.trans hef))
        rw [unstar, if_neg hwe] at hun
        exact ⟨f, mem_starFacets.2 (.inl ⟨hf, hpf⟩), hun ▸ hef, if_neg (hw f hf)⟩
    obtain ⟨g, hg, heg, rfl⟩ := lift f hf hef
    obtain ⟨g', hg', heg', rfl⟩ := lift f' hf' hef'
    have hpath := hG.star_connected e' (hc' ▸ hec) g hg g' hg' heg heg'
    clear hg' heg' hf' hef'
    induction hpath with
    | refl => exact .refl
    | @tail a b _ hs ih =>
      obtain ⟨ha, hb, hea, heb, hab⟩ := hs
      have hsub : ∀ q, e' ⊆ q → e ⊆ unstar u v w q := fun q hq => by
        rw [← hun]
        unfold unstar
        split_ifs with h1 h2 h2
        · exact Finset.union_subset_union (Finset.erase_subset_erase _ hq) le_rfl
        · exact absurd (hq h1) h2
        · exact fun y hy => Finset.mem_union_left _
            (Finset.mem_erase.2 ⟨fun e' => h1 (e' ▸ hy), hq hy⟩)
        · exact hq
      by_cases hne : unstar u v w a = unstar u v w b
      · rw [← hne]
        exact ih
      refine ih.tail ⟨unstar_mem hw ha, unstar_mem hw hb, hsub a hea, hsub b heb, ?_⟩
      have hle : (unstar u v w a ∩ unstar u v w b).card < 5 := by
        by_contra hge
        have h1 := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_left : unstar u v w a ∩ unstar u v w b ⊆ _)
          (by rw [h5 _ (unstar_mem hw ha)]; omega)
        have h2 := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right : unstar u v w a ∩ unstar u v w b ⊆ _)
          (by rw [h5 _ (unstar_mem hw hb)]; omega)
        exact hne (h1.symm.trans h2)
      have hge : 4 ≤ (unstar u v w a ∩ unstar u v w b).card := by
        have hnp : ¬ {u, v} ⊆ a ∩ b := fun h =>
          not_pair_subset hw ha (h.trans Finset.inter_subset_left)
        have hsub' : ∀ q, a ∩ b ⊆ q → unstar u v w (a ∩ b) ⊆ unstar u v w q := fun q hq => by
          unfold unstar
          split_ifs with h1 h2 h2
          · exact Finset.union_subset_union (Finset.erase_subset_erase _ hq) le_rfl
          · exact absurd (hq h1) h2
          · exact fun y hy => Finset.mem_union_left _
              (Finset.mem_erase.2 ⟨fun e' => h1 (e' ▸ hy), hq hy⟩)
          · exact hq
        refine le_trans ?_ (Finset.card_le_card (Finset.subset_inter
          (hsub' a Finset.inter_subset_left) (hsub' b Finset.inter_subset_right)))
        unfold unstar
        split_ifs with h1
        · obtain ⟨x, hx, hxab⟩ := Finset.not_subset.1 hnp
          refine le_trans ?_ (Finset.card_le_card
            (show insert x ((a ∩ b).erase w) ⊆ (a ∩ b).erase w ∪ {u, v} from
              Finset.insert_subset (Finset.mem_union_right _ hx) Finset.subset_union_left))
          rw [Finset.card_insert_of_notMem fun h => hxab (Finset.mem_of_mem_erase h),
            Finset.card_erase_of_mem h1, hab]
        · exact hab.ge
      omega
  · obtain ⟨e', hp', hun, hc', ⟨g, hg, heg⟩, hcase⟩ := child e f hf hef
    have hE := hG.euler e' (hc'.trans hec) g hg heg
    have hwe : w ∉ e := fun h => hw f hf (hef h)
    rw [card_cofacesOfCard_starFacets huv hw 3, card_cofacesOfCard_starFacets huv hw 4,
      card_cofacesOfCard_starFacets huv hw 5] at hE
    have h6 : ∀ s, (cofacesOfCard F s 6).card = 0 := fun s =>
      card_cofacesOfCard_eq_zero h5 (.inr (by omega))
    rcases hcase with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · have hu : u ∈ e := hp (by simp)
      have hv : v ∈ e := hp (by simp)
      have e1 : ({u, v} : Finset V) \ insert w (e.erase u) = {u} := by
        have hwu : u ≠ w := fun e => hwe (e ▸ hu)
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        refine ⟨fun ⟨h1, h2⟩ => h1.elim id fun e => absurd (.inr ⟨e ▸ huv.symm, e ▸ hv⟩) h2,
          fun e => ⟨.inl e, fun h => h.elim (fun h => hwu (e.symm.trans h)) fun h => h.1 e⟩⟩
      have e2 : (insert w (e.erase u)).erase w ∪ {u, v} = e := by
        have h := hun
        rwa [unstar, if_pos (Finset.mem_insert_self _ _)] at h
      have hd : ¬ Disjoint {u, v} (insert w (e.erase u)) := Finset.not_disjoint_iff.2
        ⟨v, by simp, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huv.symm, hv⟩)⟩
      simp only [e1, e2, hd, if_false, if_pos (Finset.mem_insert_self w (e.erase u))] at hE
      simpa using hE
    · rw [Finset.erase_eq_of_notMem hwe] at hE
      by_cases hd : Disjoint {u, v} e'
      · have h3 : (cofacesOfCard F (e' ∪ {u, v}) 3).card = 0 := card_cofacesOfCard_eq_zero h5
          (.inl (by rw [Finset.card_union_of_disjoint hd.symm, hec, Finset.card_pair huv]; omega))
        simp only [if_neg hwe, if_pos hd, h3, h6, Finset.sdiff_eq_self_of_disjoint hd,
          Finset.card_pair huv] at hE
        push_cast at hE ⊢
        linarith
      · obtain ⟨x, hx, hxe⟩ := Finset.not_disjoint_iff.1 hd
        have hone : (({u, v} : Finset V) \ e').card = 1 := by
          obtain ⟨y, hy, hye⟩ := Finset.not_subset.1 hp
          refine Finset.card_eq_one.2 ⟨y, Finset.eq_singleton_iff_unique_mem.2
            ⟨Finset.mem_sdiff.2 ⟨hy, hye⟩, fun z hz => ?_⟩⟩
          obtain ⟨hz, hze⟩ := Finset.mem_sdiff.1 hz
          have hxy : x ≠ y := fun e => hye (e ▸ hxe)
          have hxz : x ≠ z := fun e => hze (e ▸ hxe)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
          grind
        simp only [if_neg hwe, if_neg hd, hone] at hE
        simpa using hE

end Sets

section Signs

variable [LinearOrder V] {F : Finset (Finset V)} {u v w : V} {σ : Finset V → ℤˣ}

/-- A chain of moves keeps the pseudo-manifold and the coherence of the signs. -/
theorem IsPseudoFacets.coherent_transGen {F' : Finset (Finset V)} {σ' : Finset V → ℤˣ}
    (hF : IsPseudoFacets F) (hσ : IsCoherent F σ)
    (h : Relation.TransGen SignedMove (F, σ) (F', σ')) :
    IsPseudoFacets F' ∧ IsCoherent F' σ' := by
  suffices ∀ q, Relation.TransGen SignedMove (F, σ) q → IsPseudoFacets q.1 ∧ IsCoherent q.1 q.2
    from this _ h
  have step : ∀ p q : Finset (Finset V) × (Finset V → ℤˣ), IsPseudoFacets p.1 →
      IsCoherent p.1 p.2 → SignedMove p q → IsPseudoFacets q.1 ∧ IsCoherent q.1 q.2 := by
    intro p q hp hc hs
    refine ⟨?_, hp.coherent_signedMove hc hs⟩
    obtain ⟨A, B, hm, -, he, -⟩ := hs
    exact he ▸ hp.flip hm
  intro q hq
  induction hq with
  | single hs => exact step _ _ hF hσ hs
  | tail _ hs ih => exact step _ _ ih.1 ih.2 hs

/-- Good facets with coherent signs stay good when an edge is starred, and the signs stay
coherent. -/
theorem IsGoodFacets.star (hF : IsGoodFacets F) (huv : u ≠ v) (hw : ∀ f ∈ F, w ∉ f)
    (hedge : ∃ f ∈ F, {u, v} ⊆ f) (hσ : IsCoherent F σ) :
    IsGoodFacets (starFacets F u v w) ∧
      IsCoherent (starFacets F u v w) (starSign σ u v w) := by
  obtain ⟨hP, hC⟩ := hF.toPseudo.coherent_transGen hσ (hF.transGen_starFacets huv hw hedge hσ)
  refine ⟨⟨hP.card_eq, hP.tetrahedron, hP.star_connected, fun e hec g hg heg => ?_⟩, hC⟩
  obtain ⟨hp, f, hf, hef⟩ := (subset_starFacets_iff huv hw).1 ⟨g, hg, heg⟩
  have h6 : ∀ s, (cofacesOfCard F s 6).card = 0 := fun s =>
    card_cofacesOfCard_eq_zero hF.card_eq (.inr (by omega))
  rw [card_cofacesOfCard_starFacets huv hw 3, card_cofacesOfCard_starFacets huv hw 4,
    card_cofacesOfCard_starFacets huv hw 5]
  by_cases hwe : w ∈ e
  · rw [unstar, if_pos hwe] at hef
    by_cases hd : Disjoint {u, v} e
    · have hd' : Disjoint {u, v} (e.erase w) := hd.mono_right (Finset.erase_subset _ _)
      have hc : (e.erase w ∪ {u, v}).card = 3 := by
        rw [Finset.card_union_of_disjoint hd'.symm, Finset.card_erase_of_mem hwe, hec,
          Finset.card_pair huv]
      have h3 := card_cofacesOfCard_self hf hef hc
      have h45 := card_cofacesOfCard_triangle hF.card_eq hc fun τ hτ => by
        obtain ⟨hτc, f', hf', hτf⟩ := mem_facesOfCard.1 (Finset.mem_filter.1 hτ).1
        exact hF.tetrahedron τ hτc f' hf' hτf
      simp only [if_pos hwe, if_pos hd, h6, h3, h45, Finset.sdiff_eq_self_of_disjoint hd,
        Finset.card_pair huv]
      push_cast
      ring
    · obtain ⟨x, hx, hxe⟩ := Finset.not_disjoint_iff.1 hd
      have hxw : x ≠ w := fun h => hw f hf (h ▸ hef (Finset.mem_union_right _ hx))
      have he : e = {w, x} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hwe, hxe])
        (by rw [hec, Finset.card_pair hxw.symm])).symm
      have hL : e.erase w ∪ {u, v} = {u, v} := by
        rw [he, Finset.erase_insert (by simp [hxw.symm]), Finset.union_eq_right,
          Finset.singleton_subset_iff]
        exact hx
      have hone : (({u, v} : Finset V) \ e).card = 1 := by
        obtain ⟨y, hy, hye⟩ := Finset.not_subset.1 hp
        refine Finset.card_eq_one.2 ⟨y, Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_sdiff.2 ⟨hy, hye⟩, fun z hz => ?_⟩⟩
        obtain ⟨hz, hze⟩ := Finset.mem_sdiff.1 hz
        have hxy : x ≠ y := fun e => hye (e ▸ hxe)
        have hxz : x ≠ z := fun e => hze (e ▸ hxe)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        grind
      have hE := hF.euler {u, v} (Finset.card_pair huv) f hf (Finset.subset_union_right.trans hef)
      simp only [if_pos hwe, if_neg hd, hone, hL]
      simpa using hE
  · rw [unstar, if_neg hwe] at hef
    have hE := hF.euler e hec f hf hef
    rw [Finset.erase_eq_of_notMem hwe]
    by_cases hd : Disjoint {u, v} e
    · have h3 : (cofacesOfCard F (e ∪ {u, v}) 3).card = 0 :=
        card_cofacesOfCard_eq_zero hF.card_eq (.inl (by
          rw [Finset.card_union_of_disjoint hd.symm, hec, Finset.card_pair huv]; omega))
      simp only [if_neg hwe, if_pos hd, h3, h6, Finset.sdiff_eq_self_of_disjoint hd,
        Finset.card_pair huv]
      push_cast
      linarith
    · obtain ⟨x, hx, hxe⟩ := Finset.not_disjoint_iff.1 hd
      have hone : (({u, v} : Finset V) \ e).card = 1 := by
        obtain ⟨y, hy, hye⟩ := Finset.not_subset.1 hp
        refine Finset.card_eq_one.2 ⟨y, Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_sdiff.2 ⟨hy, hye⟩, fun z hz => ?_⟩⟩
        obtain ⟨hz, hze⟩ := Finset.mem_sdiff.1 hz
        have hxy : x ≠ y := fun e => hye (e ▸ hxe)
        have hxz : x ≠ z := fun e => hze (e ▸ hxe)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        grind
      simp only [if_neg hwe, if_neg hd, hone]
      simpa using hE

end Signs

end Canon.Pachner
