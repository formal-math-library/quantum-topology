/-
Two discs joined by a node can each be contracted to the other.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.DiscMap
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.LabelSwap
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Transport

/-!
# Two discs joined by a node

If two discs are joined by a node and each has at most two special points, then either can be
contracted to the other.  The results match.

## Main results

* `exists_discMap_sum`: any two discs are isomorphic, with two boundary points prescribed.
* `nonempty_matching_swap`: the two contractions match.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

/-- Any two discs in Riemann surfaces are isomorphic after an embedding. -/
theorem exists_discMap_image {X Y Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [CompactSpace Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] {m n : ℕ}
    {c : BoundaryCoordinates X m} {c' : BoundaryCoordinates Y n} {i : Fin m} {i' : Fin n}
    {e : X → Z} {e' : Y → Z} (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (he' : IsOpenEmbedding e)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e') (hd' : IsOpenEmbedding e') (h : BoundsDisc c i)
    (h' : BoundsDisc c' i') {p q p' q' : Circle} (hpq : p ≠ q) (hpq' : p' ≠ q') :
    ∃ (Φ Ψ : Z → Z) (ψ : Circle ≃ₜ Circle), IsIncreasing ψ ∧
      PieceMap True (e '' piece c i) (e' '' piece c' i') Φ Ψ ∧
      (∀ ζ, Φ (e (c.boundaryParam i ζ)) = e' (c'.boundaryParam i' (ψ ζ))) ∧
      ψ p = p' ∧ ψ q = q' := by
  obtain ⟨Φ, Ψ, ψ, hψ, hm, hb, h⟩ := exists_discMap h h' hpq hpq'
  obtain ⟨Φ', Ψ', hm', hΦ⟩ := hm.exists_image he he' hd hd' (c.point i)
  exact ⟨Φ', Ψ', ψ, hψ, hm', fun ζ => (hΦ _).trans (congrArg e' (hb ζ)), h⟩

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {G : GluingStage S T}
  {q r : (Fin S.holes ⊕ Fin T.holes) × Circle}

attribute [local instance] BorderedNodalSurface.compactSpace in
/-- **Any two discs of two surfaces are isomorphic**, with two boundary points prescribed. -/
theorem exists_discMap_sum {i j : Fin S.holes ⊕ Fin T.holes} (hi : IsDisc S T i)
    (hj : IsDisc S T j) {p q p' q' : Circle} (hpq : p ≠ q) (hpq' : p' ≠ q') :
    ∃ (Φ Ψ : S.carrier ⊕ T.carrier → S.carrier ⊕ T.carrier) (ψ : Circle ≃ₜ Circle),
      IsIncreasing ψ ∧ PieceMap True (part S T i) (part S T j) Φ Ψ ∧
      (∀ ζ, Φ (rim S T i ζ) = rim S T j (ψ ζ)) ∧ ψ p = p' ∧ ψ q = q' := by
  rcases i with i | i <;> rcases j with j | j
  · rw [part_inl, part_inl]
    exact exists_discMap_image mdifferentiable_inl .inl mdifferentiable_inl .inl
      ((isDisc_inl_iff _).1 hi) ((isDisc_inl_iff _).1 hj) hpq hpq'
  · rw [part_inl, part_inr]
    exact exists_discMap_image mdifferentiable_inl .inl mdifferentiable_inr .inr
      ((isDisc_inl_iff _).1 hi) ((isDisc_inr_iff _).1 hj) hpq hpq'
  · rw [part_inr, part_inl]
    exact exists_discMap_image mdifferentiable_inr .inr mdifferentiable_inl .inl
      ((isDisc_inr_iff _).1 hi) ((isDisc_inl_iff _).1 hj) hpq hpq'
  · rw [part_inr, part_inr]
    exact exists_discMap_image mdifferentiable_inr .inr mdifferentiable_inr .inr
      ((isDisc_inr_iff _).1 hi) ((isDisc_inr_iff _).1 hj) hpq hpq'

/-- A disc that can be contracted has at most one special point besides the branch of the node. -/
theorem CanContract.exists_other (h : G.CanContract q r) :
    ∃ ξ ≠ q.2, ∀ p ∈ G.special q.1, p ≠ q → p = (q.1, ξ) := by
  by_cases hq : ∃ p ∈ G.special q.1, p ≠ q
  · obtain ⟨p, hp, hpq⟩ := hq
    have hp' : p = (q.1, p.2) := Prod.ext hp.1 rfl
    refine ⟨p.2, fun h' => hpq (hp'.trans (Prod.ext rfl h')), fun p' hp'' hne => ?_⟩
    exact ((h.eq_or_eq hp hpq.symm hp'').resolve_left hne).trans hp'
  · refine ⟨q.2 * Circle.exp Real.pi, fun h' => exp_ne_one ⟨Real.pi_pos, ?_⟩ (mul_eq_left.1 h'),
      fun p hp hne => absurd ⟨p, hp, hne⟩ hq⟩
    linarith [Real.pi_pos]

/-- Every point of a boundary circle that is not closed has labels on both sides. -/
theorem Listing.exists_sides (L : Listing G) {p : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (hp : p.1 ∉ G.contracted) (hc : ∀ c, p.1 ≠ .inr (T.closedOut c)) :
    ∃ l l', Before (circleLabel S T p.1) p.2 l ∧ After (circleLabel S T p.1) p.2 l' := by
  by_cases h1 : p ∈ range L.point
  · obtain ⟨u, rfl⟩ := h1
    exact ⟨_, _, L.before_point u, L.after_point u⟩
  · obtain ⟨l, hl⟩ := L.other p hp hc h1
    exact ⟨l, l, hl⟩

/-- The labels on the two sides of one branch of a node are those of the other, exchanged. -/
theorem Listing.exists_node_label (L : Listing G) (h : s(q, r) ∈ G.node) :
    ∃ a b, (Before (circleLabel S T q.1) q.2 a ∧ After (circleLabel S T q.1) q.2 b) ∧
      Before (circleLabel S T r.1) r.2 b ∧ After (circleLabel S T r.1) r.2 a := by
  obtain ⟨n, b, rfl, rfl⟩ : ∃ n b, q = L.point (.inr (n, b)) ∧ r = L.point (.inr (n, !b)) := by
    rw [L.node_eq] at h
    obtain ⟨n, hn⟩ := h
    rcases Sym2.eq_iff.1 hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨n, false, h1.symm, h2.symm⟩, ⟨n, true, h2.symm, h1.symm⟩]
  have h1 := L.node_label n b
  have h2 := L.node_label n !b
  rw [Bool.not_not] at h2
  exact ⟨_, _, ⟨L.before_point _, L.after_point _⟩, h2 ▸ L.before_point _, h1 ▸ L.after_point _⟩

/-- **Two discs joined by a node can each be contracted to the other**, with matching results. -/
theorem nonempty_matching_swap (L : Listing G) (h : G.CanContract q r) (h' : G.CanContract r q) :
    Nonempty (Matching (G.contract q r) (G.contract r q)) := by
  classical
  obtain ⟨ξ, hξ, hsq⟩ := h.exists_other
  obtain ⟨η, hη, hsr⟩ := h'.exists_other
  obtain ⟨Φ, Ψ, ψ, hψ, hm, hb, hψr, hψη⟩ :=
    exists_discMap_sum h'.isDisc h.isDisc hη.symm hξ
  have hq := L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_left q r)
  have hr := L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_right q r)
  let σ : Fin S.holes ⊕ Fin T.holes → Fin S.holes ⊕ Fin T.holes := Function.update id r.1 q.1
  let χ : Fin S.holes ⊕ Fin T.holes → Circle ≃ₜ Circle :=
    Function.update (fun _ => Homeomorph.refl _) r.1 ψ
  have hσr : σ r.1 = q.1 := Function.update_self ..
  have hσ : ∀ i ≠ r.1, σ i = i := fun i hi => Function.update_of_ne hi ..
  have hχr : χ r.1 = ψ := Function.update_self ..
  have hχ : ∀ i ≠ r.1, χ i = Homeomorph.refl _ := fun i hi => Function.update_of_ne hi ..
  clear_value σ χ
  -- the other special points
  have key : ∀ p, p ∈ G.special p.1 → p ≠ q → p ≠ r →
      move r q p = (σ (move q r p).1, χ (move q r p).1 (move q r p).2) := by
    intro p hp hpq hpr
    by_cases h1 : p.1 = q.1
    · rw [move_of_eq h1, move_of_ne (h1.trans_ne h.ne.symm), hσr, hχr, hψr]
      exact hsq p (h1 ▸ hp) hpq
    · by_cases h2 : p.1 = r.1
      · have := hsr p (h2 ▸ hp) hpr
        rw [move_of_eq h2, move_of_ne h1, h2, hσr, hχr, this, hψη]
      · rw [move_of_ne h1, move_of_ne h2, hσ _ h2, hχ _ h2]
        rfl
  have hcl : ∀ p ∈ s(q, r), ∀ c, p.1 ≠ .inr (T.closedOut c) := fun p hp => by
    obtain ⟨-, u, rfl⟩ := (L.mem_special_iff _ _).1 (mem_special_of_mem_node h.mem hp)
    exact L.ne_closedOut u
  have hopen : ∀ a, G.openIn a ≠ q ∧ G.openIn a ≠ r := fun a =>
    ⟨fun h1 => L.notMem_node_of_openIn h.mem a (h1 ▸ Sym2.mem_mk_left _ _),
      fun h1 => L.notMem_node_of_openIn h.mem a (h1 ▸ Sym2.mem_mk_right _ _)⟩
  have hopen' : ∀ a, G.openOut a ≠ q ∧ G.openOut a ≠ r := fun a =>
    ⟨fun h1 => L.notMem_node_of_openOut h.mem a (h1 ▸ Sym2.mem_mk_left _ _),
      fun h1 => L.notMem_node_of_openOut h.mem a (h1 ▸ Sym2.mem_mk_right _ _)⟩
  refine ⟨{
    σ := σ
    ψ := χ
    bijOn := ?_
    isDisc_iff := fun i hi => ?_
    exists_map := fun i hi => ?_
    openIn := fun a => key _ ⟨rfl, .inl ⟨a, rfl⟩⟩ (hopen a).1 (hopen a).2
    openOut := fun a => key _ ⟨rfl, .inr (.inl ⟨a, rfl⟩)⟩ (hopen' a).1 (hopen' a).2
    node := ?_
    closed := fun c => ?_
    label := fun i hi hc => ?_ }⟩
  · refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · by_cases hir : i = r.1
      · rw [hir, hσr]
        exact not_or.2 ⟨h.ne.symm, hq⟩
      · rw [hσ i hir]
        exact not_or.2 ⟨hir, fun h1 => hi (.inr h1)⟩
    · by_cases hir : i = r.1 <;> by_cases hjr : j = r.1
      · rw [hir, hjr]
      · rw [hir, hσr, hσ j hjr] at hij
        exact absurd (.inl hij.symm) hj
      · rw [hjr, hσr, hσ i hir] at hij
        exact absurd (.inl hij) hi
      · rwa [hσ i hir, hσ j hjr] at hij
    · by_cases hiq : i = q.1
      · exact ⟨r.1, not_or.2 ⟨h.ne, hr⟩, hσr.trans hiq.symm⟩
      · exact ⟨i, not_or.2 ⟨hiq, fun h1 => hi (.inr h1)⟩, hσ i fun h1 => hi (.inl h1)⟩
  · by_cases hir : i = r.1
    · rw [hir, hσr]
      exact iff_of_true h.isDisc h'.isDisc
    · rw [hσ i hir]
  · by_cases hir : i = r.1
    · subst hir
      rw [hσr]
      refine ⟨Φ, Ψ, hm.mono fun _ => trivial, fun j hj => ?_⟩
      obtain rfl := h'.isDisc.2 j hj
      rw [hσr, hχr]
      exact ⟨mem_connectedComponent, hb⟩
    · rw [hσ i hir]
      refine ⟨id, id, .refl _ _, fun j hj => ?_⟩
      have hjr : j ≠ r.1 := by
        rintro rfl
        exact hir (h'.isDisc.2 i (connectedComponent_eq hj ▸ mem_connectedComponent))
      rw [hσ j hjr, hχ j hjr]
      exact ⟨hj, fun _ => rfl⟩
  · change Sym2.map (move r q) '' (G.node \ {s(r, q)}) =
      _ '' (Sym2.map (move q r) '' (G.node \ {s(q, r)}))
    rw [Sym2.eq_swap, image_image]
    refine image_congr fun z hz => ?_
    rw [Sym2.map_map]
    exact Sym2.map_congr fun p hp => key p (mem_special_of_mem_node hz.1 hp)
      (fun h1 => hz.2 (L.node_eq_of_mem hz.1 h.mem hp (h1 ▸ Sym2.mem_mk_left _ _)))
      fun h1 => hz.2 (L.node_eq_of_mem hz.1 h.mem hp (h1 ▸ Sym2.mem_mk_right _ _))
  · have hcr := (hcl r (Sym2.mem_mk_right q r) c).symm
    rw [hσ _ hcr, hχ _ hcr]
    exact ⟨rfl, rfl⟩
  · by_cases hir : i = r.1
    · subst hir
      rw [hσr, hχr]
      obtain ⟨a, b, ⟨h1, h2⟩, h3, h4⟩ := L.exists_node_label h.mem
      have hcq := hcl q (Sym2.mem_mk_left q r)
      refine finite_ne_swap hψ hψr hψη (fun ζ h5 h6 => L.other (r.1, ζ) hr hc fun ⟨u, hu⟩ => ?_)
        (fun ζ h5 h6 => L.other (q.1, ζ) hq hcq fun ⟨u, hu⟩ => ?_) h3 h4 h1 h2
        (L.exists_sides (p := (r.1, η)) hr hc) (L.exists_sides (p := (q.1, ξ)) hq hcq)
      · exact h6 (congrArg Prod.snd (hsr (r.1, ζ) ((L.mem_special_iff _ _).2 ⟨rfl, u, hu⟩)
          fun h7 => h5 (congrArg Prod.snd h7)))
      · exact h6 (congrArg Prod.snd (hsq (q.1, ζ) ((L.mem_special_iff _ _).2 ⟨rfl, u, hu⟩)
          fun h7 => h5 (congrArg Prod.snd h7)))
    · rw [hσ i hir, hχ i hir]
      exact finite_empty.subset fun ζ hζ => hζ rfl

end ComplementaryLemmas.GluingStage
