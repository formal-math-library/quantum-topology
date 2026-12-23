import Canon.Bridge.Proofs.CraneYetter.Moves.Basic

/-!
# Pseudo-manifold conditions along bistellar moves

Bistellar moves keep the conditions that each tetrahedron is in two 4-simplices and that the
4-simplices around an edge or a triangle are connected. Under them the 4-simplices through the
set `A` of a move at `A` and `B` are the removed ones.

## Main results

* `Canon.Pachner.IsPseudoFacets.flip`: the conditions survive a move.
* `Canon.Pachner.IsPseudoFacets.mem_omitting_of_subset`: the 4-simplices through `A` are removed.
-/

namespace Canon.Pachner

open Bistellar

variable {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {A B : Finset V}

/-- The 4-simplices of a closed pseudo-manifold with connected stars of edges and triangles. -/
structure IsPseudoFacets (F : Finset (Finset V)) : Prop where
  /-- A 4-simplex has five vertices. -/
  card_eq : ∀ f ∈ F, f.card = 5
  /-- A tetrahedron lies in exactly two 4-simplices. -/
  tetrahedron : ∀ τ : Finset V, τ.card = 4 → ∀ f ∈ F, τ ⊆ f →
    (F.filter fun g => τ ⊆ g).card = 2
  /-- The 4-simplices around an edge or a triangle are connected through tetrahedra. -/
  star_connected : ∀ e : Finset V, e.card = 2 ∨ e.card = 3 → ∀ f ∈ F, ∀ g ∈ F, e ⊆ f → e ⊆ g →
    Relation.ReflTransGen (StarAdj F e) f g

/-- Good facets form a pseudo-manifold. -/
theorem IsGoodFacets.toPseudo (h : IsGoodFacets F) : IsPseudoFacets F :=
  ⟨h.card_eq, h.tetrahedron, h.star_connected⟩

/-- Adjacency around a face is symmetric. -/
theorem StarAdj.symm {e f g : Finset V} (h : StarAdj F e f g) : StarAdj F e g f :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, Finset.inter_comm f g ▸ h.2.2.2.2⟩

namespace CanMove

variable (h : CanMove F A B)
include h

/-- An added 4-simplex is new. -/
theorem erase_notMem {a : V} (ha : a ∈ A) : (A ∪ B).erase a ∉ F := fun hm =>
  h.not_face _ hm fun _ hb => Finset.mem_erase.2
    ⟨fun he => Finset.disjoint_left.1 h.disjoint ha (he ▸ hb), Finset.mem_union_right _ hb⟩

/-- The removed 4-simplices are present. -/
theorem omitting_subset : omitting A B ⊆ F := fun _ hf => by
  obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hf
  exact h.mem b hb

/-- The added 4-simplices are new. -/
theorem disjoint_omitting : Disjoint F (omitting B A) :=
  Finset.disjoint_left.2 fun f hf hf' => by
    obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf'
    exact h.erase_notMem ha (Finset.union_comm A B ▸ hf)

/-- Two added 4-simplices through a face are adjacent around it. -/
theorem starAdj_omitting {e f g : Finset V} (hf : f ∈ omitting B A) (hg : g ∈ omitting B A)
    (hef : e ⊆ f) (heg : e ⊆ g) (hne : f ≠ g) : StarAdj (flip F A B) e f g := by
  obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf
  obtain ⟨a', ha', rfl⟩ := mem_omitting.1 hg
  refine ⟨mem_flip.2 (Or.inr hf), mem_flip.2 (Or.inr hg), hef, heg, ?_⟩
  have := card_erase_inter_erase (Finset.mem_union_right B ha) (Finset.mem_union_right B ha')
    fun he => hne (he ▸ rfl)
  rw [Finset.union_comm B A] at this ⊢
  have := h.card_eq
  omega

end CanMove

namespace IsPseudoFacets

variable (hF : IsPseudoFacets F)
include hF

/-- A move keeps the condition on tetrahedra. -/
theorem tetrahedron_flip (h : CanMove F A B) (τ : Finset V) (hτc : τ.card = 4) (f : Finset V)
    (hf : f ∈ flip F A B) (hτf : τ ⊆ f) : ((flip F A B).filter fun g => τ ⊆ g).card = 2 := by
  have hflip : ((flip F A B).filter fun g => τ ⊆ g) = (F.filter (fun g => τ ⊆ g) \
      (omitting A B).filter fun g => τ ⊆ g) ∪ (omitting B A).filter fun g => τ ⊆ g := by
    ext g; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, mem_flip]; tauto
  by_cases hτ : τ ⊆ A ∪ B
  · have hN := card_filter_omitting B A τ (Finset.union_comm A B ▸ hτ)
    have hR := card_filter_omitting A B τ hτ
    have hsum : (B \ τ).card + (A \ τ).card = 2 := by
      rw [← Finset.card_union_of_disjoint
        (h.disjoint.symm.mono Finset.sdiff_subset Finset.sdiff_subset),
        ← Finset.union_sdiff_distrib, Finset.union_comm B A,
        Finset.card_sdiff_of_subset hτ, h.card_eq, hτc]
    have hsub : (omitting A B).filter (fun g => τ ⊆ g) ⊆ F.filter fun g => τ ⊆ g :=
      Finset.filter_subset_filter _ h.omitting_subset
    have hd : Disjoint (F.filter (fun g => τ ⊆ g) \ (omitting A B).filter fun g => τ ⊆ g)
        ((omitting B A).filter fun g => τ ⊆ g) :=
      h.disjoint_omitting.mono (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hc := Finset.card_union_of_disjoint hd
    rw [Finset.card_sdiff_of_subset hsub, hN, hR] at hc
    rw [hflip, hc]
    by_cases he : ∃ g ∈ F, τ ⊆ g
    · obtain ⟨g, hg, hτg⟩ := he
      have h2 := hF.tetrahedron τ hτc g hg hτg
      have hBne : (B \ τ).Nonempty := Finset.sdiff_nonempty.2 fun hB =>
        h.not_face g hg (hB.trans hτg)
      have := hBne.card_pos
      rcases mem_flip.1 hf with ⟨hfF, hfR⟩ | hfN
      · have : (omitting A B).filter (fun g => τ ⊆ g) ≠ F.filter fun g => τ ⊆ g := fun he =>
          hfR (Finset.mem_filter.1 (he ▸ Finset.mem_filter.2 ⟨hfF, hτf⟩)).1
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, this⟩)
        omega
      · have : ((omitting B A).filter fun g => τ ⊆ g).card ≠ 0 :=
          Finset.card_ne_zero.2 ⟨f, Finset.mem_filter.2 ⟨hfN, hτf⟩⟩
        omega
    · have h0 : F.filter (fun g => τ ⊆ g) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun g hg hτg => he ⟨g, hg, hτg⟩
      have : ((omitting A B).filter fun g => τ ⊆ g).card = 0 :=
        Finset.card_eq_zero.2 (Finset.subset_empty.1 (h0 ▸ hsub))
      rw [h0, Finset.card_empty]
      omega
  · have hfn : ∀ {A' B' : Finset V}, A' ∪ B' = A ∪ B → ∀ g ∈ omitting A' B', ¬ τ ⊆ g :=
      fun he g hg hτg => hτ (he ▸ subset_union_of_subset_omitting hg hτg)
    have hfF : f ∈ F := by
      rcases mem_flip.1 hf with hfF | hfN
      · exact hfF.1
      · exact absurd hτf (hfn (Finset.union_comm B A) f hfN)
    rw [hflip, Finset.filter_eq_empty_iff.2 (hfn rfl),
      Finset.filter_eq_empty_iff.2 (hfn (Finset.union_comm B A)), Finset.sdiff_empty,
      Finset.union_empty, hF.tetrahedron τ hτc f hfF hτf]

/-- A 4-simplex that stays and is adjacent to one that goes is adjacent to a new one. -/
theorem exists_starAdj_omitting (h : CanMove F A B) {e f g : Finset V} (hfg : StarAdj F e f g)
    (hf : f ∉ omitting A B) (hg : g ∈ omitting A B) :
    ∃ n ∈ omitting B A, e ⊆ n ∧ StarAdj (flip F A B) e f n := by
  obtain ⟨hfF, -, hef, heg, hcard⟩ := hfg
  obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hg
  have hgc : ((A ∪ B).erase b).card = 5 := hF.card_eq _ (h.mem b hb)
  obtain ⟨z, hz, hzf⟩ : ∃ z ∈ (A ∪ B).erase b, z ∉ f := by
    by_contra hcon
    push Not at hcon
    rw [Finset.inter_eq_right.2 hcon] at hcard
    omega
  have hzU := Finset.mem_of_mem_erase hz
  have hzb : z ≠ b := (Finset.mem_erase.1 hz).1
  have hbU : b ∈ A ∪ B := Finset.mem_union_right _ hb
  have ht : f ∩ (A ∪ B).erase b = ((A ∪ B).erase b).erase z := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨hxf, hxg⟩ := Finset.mem_inter.1 hx
      exact Finset.mem_erase.2 ⟨fun he => hzf (he ▸ hxf), hxg⟩
    · rw [Finset.card_erase_of_mem hz, hgc, hcard]
  have htf : ((A ∪ B).erase b).erase z ⊆ f := ht ▸ Finset.inter_subset_left
  have htz : ((A ∪ B).erase b).erase z ⊆ (A ∪ B).erase z :=
    Finset.erase_subset_erase _ (Finset.erase_subset _ _)
  have hzA : z ∈ A := by
    by_contra hzA
    have hzB : z ∈ B := (Finset.mem_union.1 hzU).resolve_left hzA
    have h2 := hF.tetrahedron (((A ∪ B).erase b).erase z)
      (by rw [Finset.card_erase_of_mem hz, hgc]) f hfF htf
    have hsub : ({f, (A ∪ B).erase b, (A ∪ B).erase z} : Finset (Finset V)) ⊆
        F.filter fun x => ((A ∪ B).erase b).erase z ⊆ x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.2 ?_
      obtain rfl | rfl | rfl := hx
      exacts [⟨hfF, htf⟩, ⟨h.mem b hb, Finset.erase_subset _ _⟩, ⟨h.mem z hzB, htz⟩]
    have h3 : ({f, (A ∪ B).erase b, (A ∪ B).erase z} : Finset (Finset V)).card = 3 := by
      refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · exact fun he => hf (he ▸ hg)
      · exact fun he => hf (he ▸ mem_omitting.2 ⟨z, hzB, rfl⟩)
      · exact fun he => hzb (erase_injOn _ hzU hbU he.symm)
    have := Finset.card_le_card hsub
    omega
  refine ⟨(B ∪ A).erase z, mem_omitting.2 ⟨z, hzA, rfl⟩, ?_⟩
  rw [Finset.union_comm B A]
  have het : e ⊆ ((A ∪ B).erase b).erase z := ht ▸ Finset.subset_inter hef heg
  refine ⟨het.trans htz, mem_flip.2 (Or.inl ⟨hfF, hf⟩),
    mem_flip.2 (Or.inr (mem_omitting.2 ⟨z, hzA, by rw [Finset.union_comm B A]⟩)),
    hef, het.trans htz, ?_⟩
  have hle : 4 ≤ (f ∩ (A ∪ B).erase z).card := by
    have := Finset.card_le_card (Finset.subset_inter htf htz)
    rwa [Finset.card_erase_of_mem hz, hgc] at this
  have hlt : (f ∩ (A ∪ B).erase z).card < 5 := by
    rw [← hF.card_eq f hfF]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.inter_subset_left, fun he => h.erase_notMem hzA ?_⟩)
    have : f = (A ∪ B).erase z := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 he)
      (by rw [hF.card_eq f hfF, Finset.card_erase_of_mem hzU, h.card_eq])
    exact this ▸ hfF
  omega

/-- A move keeps the stars of edges and triangles connected. -/
theorem star_connected_flip (h : CanMove F A B) (e : Finset V) (hec : e.card = 2 ∨ e.card = 3)
    (f : Finset V) (hf : f ∈ flip F A B) (g : Finset V) (hg : g ∈ flip F A B) (hef : e ⊆ f)
    (heg : e ⊆ g) : Relation.ReflTransGen (StarAdj (flip F A B) e) f g := by
  have clique : ∀ {n m}, n ∈ omitting B A → m ∈ omitting B A → e ⊆ n → e ⊆ m →
      Relation.ReflTransGen (StarAdj (flip F A B) e) n m := by
    intro n m hn hm hen hem
    by_cases hne : n = m
    · exact hne ▸ .refl
    · exact .single (h.starAdj_omitting hn hm hen hem hne)
  have hsymm : ∀ {x y}, Relation.ReflTransGen (StarAdj (flip F A B) e) x y →
      Relation.ReflTransGen (StarAdj (flip F A B) e) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hs ih => exact .head hs.symm ih
  have key : ∀ {x y}, x ∈ F → x ∉ omitting A B → Relation.ReflTransGen (StarAdj F e) x y →
      (y ∉ omitting A B → Relation.ReflTransGen (StarAdj (flip F A B) e) x y) ∧
      (y ∈ omitting A B → ∀ n ∈ omitting B A, e ⊆ n →
        Relation.ReflTransGen (StarAdj (flip F A B) e) x n) := by
    intro x y hx hxR hxy
    induction hxy with
    | refl => exact ⟨fun _ => .refl, fun hy => absurd hy hxR⟩
    | @tail b c _ hs ih =>
      by_cases hb : b ∈ omitting A B
      · refine ⟨fun hc => ?_, fun _ => ih.2 hb⟩
        obtain ⟨n, hn, hen, hadj⟩ := hF.exists_starAdj_omitting h hs.symm hc hb
        exact (ih.2 hb n hn hen).tail hadj.symm
      · refine ⟨fun hc => (ih.1 hb).tail
          ⟨mem_flip.2 (Or.inl ⟨hs.1, hb⟩), mem_flip.2 (Or.inl ⟨hs.2.1, hc⟩), hs.2.2⟩,
          fun hc n hn hen => ?_⟩
        obtain ⟨n₀, hn₀, hen₀, hadj⟩ := hF.exists_starAdj_omitting h hs hb hc
        exact ((ih.1 hb).tail hadj).trans (clique hn₀ hn hen₀ hen)
  have mixed : ∀ {x n}, x ∈ F → x ∉ omitting A B → e ⊆ x → n ∈ omitting B A → e ⊆ n →
      Relation.ReflTransGen (StarAdj (flip F A B) e) x n := by
    intro x n hx hxR hex hn hen
    obtain ⟨b, hb, hbe⟩ := Finset.not_subset.1
      (show ¬ B ⊆ e from fun hB => h.not_face x hx (hB.trans hex))
    have heb : e ⊆ (A ∪ B).erase b := Finset.subset_erase.2
      ⟨Finset.union_comm B A ▸ subset_union_of_subset_omitting hn hen, hbe⟩
    exact (key hx hxR (hF.star_connected e hec x hx _ (h.mem b hb) hex heb)).2
      (mem_omitting.2 ⟨b, hb, rfl⟩) n hn hen
  rcases mem_flip.1 hf with ⟨hfF, hfR⟩ | hfN <;> rcases mem_flip.1 hg with ⟨hgF, hgR⟩ | hgN
  · exact (key hfF hfR (hF.star_connected e hec f hfF g hgF hef heg)).1 hgR
  · exact mixed hfF hfR hef hgN heg
  · exact hsymm (mixed hgF hgR heg hfN hef)
  · exact clique hfN hgN hef heg

/-- A move keeps the conditions of a pseudo-manifold. -/
theorem flip (h : CanMove F A B) : IsPseudoFacets (Bistellar.flip F A B) where
  card_eq f hf := by
    rcases mem_flip.1 hf with ⟨hfF, -⟩ | hfN
    · exact hF.card_eq f hfF
    · obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hfN
      rw [Finset.card_erase_of_mem (Finset.mem_union_right _ ha), Finset.union_comm, h.card_eq]
  tetrahedron := hF.tetrahedron_flip h
  star_connected := hF.star_connected_flip h

/-- The 4-simplices through `A` are those that a move at `A` and `B` removes. -/
theorem mem_omitting_of_subset (h : CanMove F A B) (hA : 2 ≤ A.card) {g : Finset V} (hg : g ∈ F)
    (hAg : A ⊆ g) : g ∈ omitting A B := by
  obtain ⟨b₀, hb₀⟩ := h.nonempty
  have hAb : ∀ b ∈ B, A ⊆ (A ∪ B).erase b := fun b hb x hx => Finset.mem_erase.2
    ⟨fun e => Finset.disjoint_left.1 h.disjoint hx (e ▸ hb), Finset.mem_union_left _ hx⟩
  have hA5 : A.card ≤ 5 := (hF.card_eq g hg) ▸ Finset.card_le_card hAg
  rcases (show A.card = 5 ∨ A.card = 4 ∨ A.card = 2 ∨ A.card = 3 by omega) with hc | hc | hc
  · have h₁ : g = A :=
      (Finset.eq_of_subset_of_card_le hAg (by rw [hF.card_eq g hg, hc])).symm
    have h₂ : (A ∪ B).erase b₀ = A :=
      (Finset.eq_of_subset_of_card_le (hAb b₀ hb₀) (by rw [hF.card_eq _ (h.mem b₀ hb₀), hc])).symm
    exact mem_omitting.2 ⟨b₀, hb₀, h₂.trans h₁.symm⟩
  · have hBc : B.card = 2 := by
      have := Finset.card_union_of_disjoint h.disjoint
      rw [h.card_eq] at this
      omega
    have hsub : (omitting A B).filter (fun x => A ⊆ x) ⊆ F.filter fun x => A ⊆ x :=
      Finset.filter_subset_filter _ h.omitting_subset
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [hF.tetrahedron A hc g hg hAg, card_filter_omitting A B A Finset.subset_union_left,
        Finset.sdiff_eq_self_of_disjoint h.disjoint.symm, hBc])
    exact (Finset.mem_filter.1 (heq ▸ Finset.mem_filter.2 ⟨hg, hAg⟩ :
      g ∈ (omitting A B).filter fun x => A ⊆ x)).1
  · have hpath := hF.star_connected A hc _ (h.mem b₀ hb₀) g hg (hAb b₀ hb₀) hAg
    clear hg hAg hA5
    induction hpath with
    | refl => exact mem_omitting.2 ⟨b₀, hb₀, rfl⟩
    | @tail p q _ hs ih =>
      obtain ⟨b, hb, rfl⟩ := mem_omitting.1 ih
      by_contra hq
      obtain ⟨n, hn, hAn, -⟩ := hF.exists_starAdj_omitting h hs.symm hq ih
      obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hn
      exact Finset.notMem_erase a _ (hAn ha)

end IsPseudoFacets

end Canon.Pachner
