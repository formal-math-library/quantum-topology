/-
The collapse of a derived neighbourhood.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DerivedBlocks
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Levels
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DerivedCollapse

/-!
# Derived neighbourhoods collapse

The derived neighbourhood of a full subcomplex collapses onto the subcomplex: a chain of faces
which meet the set, not all inside it, is paired by the part in the set of its first face that is
not inside.

## Main results

* `HandleCalculus.reflTransGen_collapse_of_chains`: collapses along toggles of chains.
* `HandleCalculus.polyhedronCollapses_derivedNhd`: the collapse of a neighbourhood.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **Collapse along toggles of chains.** Let `S` and its subcomplex `L` consist of simplices of the
derived complex of `M`, and let each chain `C` in `S` outside `L` have a face `e C` of `M` and a
level `ℓ C`, both unchanged when the face is put in or taken out, which leaves the chain in `S` and
outside `L`.  If the level is monotone and the face is the same on nested chains of one level, then
`S` collapses onto `L`. -/
theorem reflTransGen_collapse_of_chains {M S L : SimplicialComplex ℝ E} (hM : M.faces.Finite)
    {c : Finset E → E} (hc : IsCentreMap M c) (hS : S.faces ⊆ (derived M c hc).faces)
    (hLS : L.faces ⊆ S.faces) {G : Finset (Finset E) → Prop}
    (hG : ∀ C, IsFaceChain M C → C.Nonempty →
      (G C ↔ C.image c ∈ S.faces ∧ C.image c ∉ L.faces))
    (e : Finset (Finset E) → Finset E) (ℓ : Finset (Finset E) → ℕ)
    (hins : ∀ C, IsFaceChain M C → G C → IsFaceChain M (insert (e C) C) ∧ G (insert (e C) C) ∧
      e (insert (e C) C) = e C ∧ ℓ (insert (e C) C) = ℓ C)
    (hdel : ∀ C, IsFaceChain M C → G C → e C ∈ C → (C.erase (e C)).Nonempty ∧ G (C.erase (e C)) ∧
      e (C.erase (e C)) = e C ∧ ℓ (C.erase (e C)) = ℓ C)
    (hmono : ∀ C D, IsFaceChain M D → G C → G D → C ⊆ D → ℓ C ≤ ℓ D ∧ (ℓ C = ℓ D → e C = e D)) :
    Relation.ReflTransGen IsElementaryCollapse S L := by
  classical
  let ch : Finset E → Finset (Finset E) := fun x => hM.toFinset.filter (c · ∈ x)
  have hch : ∀ C, IsFaceChain M C → ch (C.image c) = C := fun C hC => by
    ext s
    simp only [ch, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => (centre_mem_image_iff hc hC h.1).1 h.2,
      fun h => ⟨hC.1 s h, Finset.mem_image_of_mem c h⟩⟩
  refine reflTransGen_collapse_of_toggle S L ((finite_derived hM).subset hS) hLS
    (fun x => c (e (ch x))) (fun x => ℓ (ch x)) (fun x hx hxL => ?_) (fun x hx hxL he => ?_)
    fun x hx y hy hxL hyL hxy => ?_
  · obtain ⟨C, hC, hne, rfl⟩ := hS hx
    obtain ⟨h1, h2, h3, h4⟩ := hins C hC ((hG C hC hne).2 ⟨hx, hxL⟩)
    rw [hch C hC, ← Finset.image_insert, hch _ h1, h3, h4]
    exact ⟨((hG _ h1 (Finset.insert_nonempty _ _)).1 h2).1, rfl, rfl⟩
  · obtain ⟨C, hC, hne, rfl⟩ := hS hx
    have hGC := (hG C hC hne).2 ⟨hx, hxL⟩
    rw [hch C hC] at he ⊢
    have heC : e C ∈ C := (centre_mem_image_iff hc hC
      ((hins C hC hGC).1.1 _ (Finset.mem_insert_self _ _))).1 he
    obtain ⟨h1, h2, h3, h4⟩ := hdel C hC hGC heC
    have hC' : IsFaceChain M (C.erase (e C)) := hC.mono (Finset.erase_subset _ _)
    have h5 : (C.image c).erase (c (e C)) = (C.erase (e C)).image c := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hy, s, hs, rfl⟩
        exact ⟨s, ⟨fun h => hy (h ▸ rfl), hs⟩, rfl⟩
      · rintro ⟨s, ⟨hse, hs⟩, rfl⟩
        exact ⟨fun h => hse (hc.injOn (hC.1 s hs) (hC.1 _ heC) h), s, hs, rfl⟩
    rw [h5, hch _ hC', h3, h4]
    exact ⟨((hG _ hC' h1).1 h2).1, ((hG _ hC' h1).1 h2).2, rfl, rfl⟩
  · obtain ⟨C, hC, hne, rfl⟩ := hS hx
    obtain ⟨D, hD, hne', rfl⟩ := hS hy
    rw [hch C hC, hch D hD]
    obtain ⟨h1, h2⟩ := hmono C D hD ((hG C hC hne).2 ⟨hx, hxL⟩) ((hG D hD hne').2 ⟨hy, hyL⟩)
      fun s hs => (centre_mem_image_iff hc hD (hC.1 s hs)).1 (hxy (Finset.mem_image_of_mem c hs))
    exact ⟨h1, fun h => congrArg c (h2 h)⟩

/-- **A derived neighbourhood collapses** onto the full subcomplex that it surrounds. -/
theorem polyhedronCollapses_derivedNhd {T : SimplicialComplex ℝ E} {c : Finset E → E}
    (hT : T.faces.Finite) (hc : IsCentreMap T c) {X : Set E} (hX : fullSet T X = X) :
    PolyhedronCollapses (derivedNhd T c X) X := by
  classical
  let A := restrictFaces T (fun s => ↑s ⊆ X) fun _ _ h h' => (Finset.coe_subset.2 h).trans h'
  have hA : IsCentreMap A c := isCentreMap_of_subset hc fun _ hs => hs.1
  have hAX : A.space = X := hX
  -- the chains which meet the set and those inside it
  have hS {C} (hC : IsFaceChain T C) (hne : C.Nonempty) :
      C.image c ∈ (derivedKept T A c hc X).faces ↔ ∀ s ∈ C, ∃ y ∈ s, y ∈ X := by
    refine ⟨fun h s hs => ?_, fun h => (mem_derivedKept hc).2 ⟨C, hC, hne, rfl, .inr h⟩⟩
    rcases h.2 with h | h
    · obtain ⟨y, hy⟩ := T.nonempty_of_mem_faces (hC.1 s hs)
      exact ⟨y, hy, (h s (hC.1 s hs) (Finset.mem_image_of_mem c hs)).2 hy⟩
    · exact h s (hC.1 s hs) (Finset.mem_image_of_mem c hs)
  have hL {C} (hC : IsFaceChain T C) (hne : C.Nonempty) :
      C.image c ∈ (derived A c hA).faces ↔ ∀ s ∈ C, ↑s ⊆ X := by
    refine ⟨fun ⟨D, hD, _, h⟩ s hs => ?_, fun h => ⟨C, ⟨fun s hs => ⟨hC.1 s hs, h s hs⟩, hC.2⟩,
      hne, rfl⟩⟩
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem c hs)
    exact hc.injOn (hD.1 t ht).1 (hC.1 s hs) hts ▸ (hD.1 t ht).2
  -- the part in the set of the first face that is not inside
  let W : Finset E := hT.toFinset.biUnion id
  let e (C : Finset (Finset E)) : Finset E :=
    W.filter fun x => x ∈ X ∧ ∀ s ∈ C, ¬ ↑s ⊆ X → x ∈ s
  have he {C D : Finset (Finset E)} (h : ∀ s ∈ C, ¬ ↑s ⊆ X → s ∈ D) : e D ⊆ e C :=
    Finset.monotone_filter_right _ fun x _ hx => ⟨hx.1, fun s hs hsX => hx.2 s (h s hs hsX) hsX⟩
  have heX (C) : ↑(e C) ⊆ X := fun x hx => (Finset.mem_filter.1 hx).2.1
  have key {C} (hC : IsFaceChain T C) (h : ∀ s ∈ C, ∃ y ∈ s, y ∈ X) (h' : ∃ s ∈ C, ¬ ↑s ⊆ X) :
      e C ∈ T.faces ∧ ∀ s ∈ C, s ⊆ e C ∨ e C ⊆ s := by
    obtain ⟨s₀, hs₀, hs₀X⟩ := h'
    obtain ⟨r, hr, hmin⟩ := (C.filter fun s : Finset E => ¬ (s : Set E) ⊆ X).exists_min_image
      Finset.card ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hs₀X⟩⟩
    obtain ⟨hrC, hrX⟩ := Finset.mem_filter.1 hr
    have h1 (s) (hs : s ∈ C) (hsX : ¬ ↑s ⊆ X) : r ⊆ s := (hC.2 r hrC s hs).elim id fun h =>
      (Finset.eq_of_subset_of_card_le h (hmin s (Finset.mem_filter.2 ⟨hs, hsX⟩))).ge
    have h2 (x) (hx : x ∈ r) (hxX : x ∈ X) : x ∈ e C := Finset.mem_filter.2
      ⟨Finset.mem_biUnion.2 ⟨r, hT.mem_toFinset.2 (hC.1 r hrC), hx⟩, hxX,
        fun s hs hsX => h1 s hs hsX hx⟩
    have h3 : e C ⊆ r := fun x hx => (Finset.mem_filter.1 hx).2.2 r hrC hrX
    obtain ⟨y, hy, hyX⟩ := h r hrC
    refine ⟨T.down_closed (hC.1 r hrC) h3 ⟨y, h2 y hy hyX⟩, fun s hs => ?_⟩
    by_cases hsX : ↑s ⊆ X
    · refine .inl fun x hx => h2 x (((hC.2 s hs r hrC).resolve_right fun h => hrX ?_) hx) (hsX hx)
      exact (Finset.coe_subset.2 h).trans hsX
    · exact .inr (h3.trans (h1 s hs hsX))
  refine ⟨derivedKept T A c hc X, derived A c hA, (finite_derived hT).subset fun _ h => h.1, ?_,
    (isSubdivision_derived hA).space_eq.trans hAX,
    reflTransGen_collapse_of_chains hT hc (fun _ h => h.1) ?_
      (G := fun C => (∀ s ∈ C, ∃ y ∈ s, y ∈ X) ∧ ∃ s ∈ C, ¬ ↑s ⊆ X) (fun C hC hne => ?_)
      e (fun C => W.card - (e C).card) (fun C hC hG => ?_) (fun C hC hG heC => ?_)
      fun C D hD hC hD' hCD => ?_⟩
  · refine (space_derivedKept_eq_iUnion_dualCell hc fun s hs => ?_).trans
      (derivedNhd_congr fun v hv => ⟨And.left, fun h => ⟨h, hv⟩⟩)
    obtain ⟨y, hy⟩ := T.nonempty_of_mem_faces hs.1
    exact ⟨y, hy, hs.2 hy⟩
  · rintro _ ⟨C, hC, hne, rfl⟩
    exact (mem_derivedKept hc).2 ⟨C, ⟨fun s hs => (hC.1 s hs).1, hC.2⟩, hne, rfl, .inl hC.1⟩
  · rw [hS hC hne, hL hC hne]
    push Not
    rfl
  · obtain ⟨h1, h2⟩ := key hC hG.1 hG.2
    have h3 : e (insert (e C) C) = e C := (he fun s hs _ => Finset.mem_insert_of_mem hs).antisymm
      (he fun s hs hsX => (Finset.mem_insert.1 hs).resolve_left fun h => hsX (h ▸ heX C))
    refine ⟨⟨(Finset.forall_mem_insert _ _ _).2 ⟨h1, hC.1⟩, fun s hs t ht => ?_⟩,
      ⟨(Finset.forall_mem_insert _ _ _).2 ⟨?_, hG.1⟩,
        hG.2.imp fun s hs => ⟨Finset.mem_insert_of_mem hs.1, hs.2⟩⟩, h3, by rw [h3]⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs <;> rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [.inl subset_rfl, (h2 t ht).symm, h2 s hs, hC.2 s hs t ht]
    · obtain ⟨y, hy⟩ := T.nonempty_of_mem_faces h1
      exact ⟨y, hy, heX C hy⟩
  · obtain ⟨s, hs, hsX⟩ := hG.2
    have h1 {s : Finset E} (hs : s ∈ C) (hsX : ¬ ↑s ⊆ X) : s ∈ C.erase (e C) :=
      Finset.mem_erase.2 ⟨fun h => hsX (h ▸ heX C), hs⟩
    have h3 : e (C.erase (e C)) = e C :=
      (he fun s hs hsX => h1 hs hsX).antisymm (he fun s hs _ => Finset.mem_of_mem_erase hs)
    exact ⟨⟨s, h1 hs hsX⟩, ⟨fun s hs => hG.1 s (Finset.mem_of_mem_erase hs), s, h1 hs hsX, hsX⟩, h3,
      by rw [h3]⟩
  · have h1 : e D ⊆ e C := he fun s hs _ => hCD hs
    have h2 : (e C).card ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h3 := Finset.card_le_card h1
    exact ⟨by omega, fun h => (Finset.eq_of_subset_of_card_le h1 (by omega)).symm⟩

end HandleCalculus
