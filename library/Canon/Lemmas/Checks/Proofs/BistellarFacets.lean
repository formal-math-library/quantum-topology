/-
Bistellar moves of closed combinatorial manifolds by their top simplices.
-/
import Canon.Bridge.Proofs.Pachner.SphereLinks
import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces

/-!
# Bistellar moves by exchanged facets

The boundary of an `(n + 1)`-simplex is cut into two complementary sides.  A bistellar move of
dimension `n` between closed combinatorial manifolds takes out a copy of one side and puts in the
other: the `n`-simplices alone decide whether two complexes are joined by a move.

* `Checks.BistellarFacets.eq_boundary_of_subset`: a sphere that contains the boundary of a simplex
  of the same dimension is that boundary.
* `Checks.BistellarFacets.isBistellarMoveOfDim_iff`: the description of the moves.
-/

open Finset Geometry.SimplicialComplex PreAbstractSimplicialComplex Pachner

noncomputable section

namespace Checks.BistellarFacets

variable {V : Type*} [DecidableEq V]

/-- In a sphere a ridge lies in exactly two facets. -/
theorem exists_pair_of_ridge {d : ℕ} {L : Set (Finset V)} (h : IsSphere d L) {r : Finset V}
    (hr : r ∈ L) (hc : r.card + 1 = d) :
    ∃ x y, x ≠ y ∧ ∀ z, (z ∉ r ∧ insert z r ∈ L) ↔ z = x ∨ z = y := by
  obtain rfl | hne := r.eq_empty_or_nonempty
  · obtain rfl : 1 = d := by simpa using hc
    obtain ⟨x, y, hxy, hz⟩ := h.exists_pair
    exact ⟨x, y, hxy, fun z => by simpa using hz z⟩
  · have hs := (h.hasSphereLinks.isSphere_link h.isFiniteComplex (by omega) hne hr).2
    rw [show d - r.card = 1 by omega] at hs
    obtain ⟨x, y, hxy, hz⟩ := hs.exists_pair
    refine ⟨x, y, hxy, fun z => ?_⟩
    rw [← hz z, Pachner.mem_link, disjoint_singleton_right, union_comm, ← insert_eq]

/-- A sphere that contains the boundary of a simplex of the same dimension is that boundary. -/
theorem eq_boundary_of_subset {d : ℕ} {L : Set (Finset V)} (h : IsSphere d L) {Δ : Finset V}
    (hΔ : Δ.card = d + 1) (hsub : boundary Δ ⊆ L) : L = boundary Δ := by
  refine Set.Subset.antisymm (fun f hf => ?_) hsub
  obtain ⟨g, hg, hfg, hgd⟩ := h.exists_facet hf
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < Δ.card by omega)
  have hcard : ∀ w ∈ Δ, (Δ.erase w).card = d := fun w hw => by
    rw [card_erase_of_mem hw]; omega
  have hstart : Δ.erase v ∈ boundary Δ := erase_ssubset hv
  suffices hall : ∀ g, Relation.ReflTransGen (RidgeAdj L d) (Δ.erase v) g → g ⊂ Δ from
    hfg.trans_ssubset (hall g (h.connected (hsub hstart) (hcard v hv) hg hgd))
  intro g hg
  induction hg with
  | refl => exact hstart
  | @tail b c _ hbc hbΔ =>
    obtain ⟨hb, hc, hbd, hcd, hrd⟩ := hbc
    obtain ⟨w, hwb, hwc⟩ := not_subset.1 fun hs : b ⊆ c => by
      rw [inter_eq_left.2 hs] at hrd; omega
    obtain ⟨z, hzc, hzb⟩ := not_subset.1 fun hs : c ⊆ b => by
      rw [inter_eq_right.2 hs] at hrd; omega
    obtain ⟨u, huΔ, hub⟩ := exists_of_ssubset hbΔ
    have hbe : insert w (b ∩ c) = b := eq_of_subset_of_card_le
      (insert_subset hwb inter_subset_left)
      (by rw [card_insert_of_notMem (by simp [hwc])]; omega)
    have hce : insert z (b ∩ c) = c := eq_of_subset_of_card_le
      (insert_subset hzc inter_subset_right)
      (by rw [card_insert_of_notMem (by simp [hzb])]; omega)
    obtain ⟨x, y, hxy, hp⟩ := exists_pair_of_ridge h
      (h.isFiniteComplex.mem_of_subset hb inter_subset_left) hrd
    have hu : insert u (b ∩ c) ∈ L := hsub <| by
      refine ⟨insert_subset huΔ (inter_subset_left.trans hbΔ.subset), fun hs => ?_⟩
      have hw : w ∈ insert u (b ∩ c) := hs (hbΔ.subset hwb)
      rw [mem_insert, mem_inter] at hw
      exact hw.elim (fun e => hub (e ▸ hwb)) fun hw => hwc hw.2
    have h1 := (hp w).1 ⟨fun hw => hwc (mem_inter.1 hw).2, hbe.symm ▸ hb⟩
    have h2 := (hp z).1 ⟨fun hz => hzb (mem_inter.1 hz).1, hce.symm ▸ hc⟩
    have h3 := (hp u).1 ⟨fun hu => hub (mem_inter.1 hu).1, hu⟩
    have hzw : z ≠ w := fun e => hzb (e ▸ hwb)
    have huw : u ≠ w := fun e => hub (e ▸ hwb)
    obtain rfl : z = u := by grind
    refine ssubset_of_subset_of_ne (hce ▸ insert_subset huΔ (inter_subset_left.trans hbΔ.subset))
      fun e => ?_
    rw [e] at hcd
    omega

/-- The standard realisation of a closed combinatorial manifold is a combinatorial manifold. -/
theorem isCombinatorialManifold_onFinsupp {n : ℕ} {K : PreAbstractSimplicialComplex V}
    (h : K.IsClosedCombinatorialManifold n) :
    (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifold n := by
  refine ⟨h.1.image _, fun v hv => ?_⟩
  obtain ⟨k, hk, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  have hl : (onFinsupp (𝕜 := ℝ) K).link {Finsupp.single k 1} = onFinsupp (K.link {k}) := by
    refine link_single_onFinsupp _ _ _ fun u => ?_
    rw [disjoint_comm, union_comm]
    refine ⟨fun hu => ⟨?_, hu.2⟩, fun hu => ⟨(K.isRelLowerSet_faces hu.1).1, hu.2⟩⟩
    exact (K.isRelLowerSet_faces hu.2.2).2 subset_union_left hu.1
  cases n with
  | zero =>
    show ((onFinsupp (𝕜 := ℝ) K).link {Finsupp.single k 1}).faces = ∅
    rw [hl, faces_onFinsupp, Set.image_eq_empty]
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨t, -, hut, ht⟩ := h.2.1 _ hu.2.2
    have hle := card_le_card hut
    rw [card_union_of_disjoint hu.2.1, card_singleton] at hle
    have hpos := hu.1.card_pos
    omega
  | succ m => exact hl ▸ h.2.2 k hk

/-- If the star of a simplex `A` of a closed combinatorial manifold contains the join of `A` with
the boundary of a simplex `B` of complementary dimension, it is that join. -/
theorem union_mem_iff {n : ℕ} {K : PreAbstractSimplicialComplex V}
    (hK : K.IsClosedCombinatorialManifold n) {A B : Finset V} (hA : A ∈ K.faces)
    (hAB : Disjoint A B) (hc : A.card + B.card = n + 2)
    (hsub : ∀ b ∈ B, A ∪ B.erase b ∈ K.faces) {t : Finset V} (ht : Disjoint A t) :
    A ∪ t ∈ K.faces ↔ t ⊂ B := by
  let f : V → V ⊕ ℕ := Sum.inl
  have hf : Function.Injective f := Sum.inl_injective
  have hne := (K.isRelLowerSet_faces hA).1
  have hmem : ∀ s : Finset V, s.Nonempty → (s.image f ∈ augment (K.map f) ↔ s ∈ K.faces) := by
    intro s hs
    rw [mem_augment_iff_of_nonempty (hs.image f)]
    exact ⟨fun ⟨u, hu, he⟩ => image_injective hf he ▸ hu, fun hs => ⟨s, hs, rfl⟩⟩
  have hfin : (K.map f).faces.Finite := hK.1.image _
  obtain ⟨φ⟩ : Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) (K.map f)) (onFinsupp (𝕜 := ℝ) K)) := by
    refine nonempty_plEquiv_of_image hfin
      (Sum.elim (fun v => Finsupp.single v 1) fun _ => 0) _ ?_ ?_
    · rintro _ ⟨s, -, hs⟩ _ ⟨u, -, hu⟩ he
      obtain ⟨x, -, rfl⟩ := mem_image.1 (hs.symm.subset (mem_singleton_self _))
      obtain ⟨y, -, rfl⟩ := mem_image.1 (hu.symm.subset (mem_singleton_self _))
      exact congrArg f (single_one_injective he)
    · refine (Set.ext fun t => ⟨?_, ?_⟩ : (onFinsupp (𝕜 := ℝ) K).faces = _)
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, ⟨s, hs, rfl⟩, image_image⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, (image_image (s := s) (f := f)
          (g := Sum.elim (fun v => Finsupp.single v (1 : ℝ)) fun _ => 0)).symm⟩
  have hlinks := hasSphereLinks_of_plEquiv hfin (isCombinatorialManifold_onFinsupp hK) φ
  obtain ⟨hle, hs⟩ := hlinks.isSphere_link (isFiniteComplex_augment hfin) n.succ_pos
    (hne.image f) ((hmem A hne).2 hA)
  rw [card_image_of_injective _ hf] at hle hs
  have hb := eq_boundary_of_subset hs (Δ := B.image f)
    (by rw [card_image_of_injective _ hf]; omega) fun u hu => by
      obtain ⟨u, hu', rfl⟩ := subset_image_iff.1 hu.subset
      obtain ⟨b, hb, hbu⟩ := exists_of_ssubset
        (ssubset_of_subset_of_ne hu' fun e => ssubset_irrefl _ (e ▸ hu : image f B ⊂ image f B))
      refine ⟨(disjoint_image hf).2 (hAB.mono_right hu'), ?_⟩
      rw [← image_union, hmem _ (hne.mono subset_union_left)]
      exact (K.isRelLowerSet_faces (hsub b hb)).2
        (union_subset_union_right (subset_erase.2 ⟨hu', hbu⟩)) (hne.mono subset_union_left)
  rw [← hmem _ (hne.mono subset_union_left), image_union, ← image_ssubset_image hf]
  exact ⟨fun h => (hb.subset ⟨(disjoint_image hf).2 ht, h⟩ : _ ∈ boundary _), fun h =>
    (hb.symm.subset h).2⟩

/-- The `n`-simplices of a side of the boundary of an `(n + 1)`-simplex are the facets opposite to
its vertices. -/
theorem mem_omittingFaces_iff {n : ℕ} {S B t : Finset V} (hS : S.card = n + 2) (hB : B ⊆ S)
    (ht : t.card = n + 1) : t ∈ (omittingFaces S B).faces ↔ ∃ b ∈ B, t = S.erase b := by
  constructor
  · rintro ⟨-, hts, b, hb, hbt⟩
    exact ⟨b, hb, eq_of_subset_of_card_le (subset_erase.2 ⟨hts, hbt⟩)
      (by rw [card_erase_of_mem (hB hb)]; omega)⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨card_pos.1 (by omega), erase_subset _ _, b, hb, notMem_erase _ _⟩

/-- A bistellar move between closed combinatorial `n`-manifolds takes out one side of the boundary
of an `(n + 1)`-simplex and puts in the complementary side: the facets of the simplex on a set `S`
of `n + 2` vertices are divided into those opposite to a set `B` of vertices and those opposite to
the others, both kinds occurring; the first lie in `K`, none of the second does, and the
`n`-simplices of `L` are the remaining ones of `K` together with the second facets. -/
theorem isBistellarMoveOfDim_iff {n : ℕ} {K L : PreAbstractSimplicialComplex V}
    (hK : K.IsClosedCombinatorialManifold n) (hL : L.IsClosedCombinatorialManifold n) :
    K.IsBistellarMoveOfDim n L ↔ ∃ S B : Finset V, S.card = n + 2 ∧ B.Nonempty ∧ B ⊂ S ∧
      ∀ t : Finset V, t.card = n + 1 →
        (t ∈ (omittingFaces S B).faces → t ∈ K.faces) ∧
        (t ∈ (omittingFaces S (S \ B)).faces → t ∉ K.faces) ∧
        (t ∈ L.faces ↔ t ∈ K.faces ∧ t ∉ (omittingFaces S B).faces ∨
          t ∈ (omittingFaces S (S \ B)).faces) := by
  rw [PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff]
  constructor
  · rintro ⟨A, B, ⟨hA, hB, hd, hBK, hlk⟩, hc, rfl⟩
    have hne := (K.isRelLowerSet_faces hA).1
    have hS : (A ∪ B).card = n + 2 := by rw [card_union_of_disjoint hd, hc]
    have hSB : (A ∪ B) \ B = A := by rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd]
    have hAe : ∀ b ∈ B, A ⊆ (A ∪ B).erase b := fun b hb =>
      subset_erase.2 ⟨subset_union_left, disjoint_right.1 hd hb⟩
    refine ⟨A ∪ B, B, hS, hB, ⟨subset_union_right, fun h => ?_⟩, fun t ht => ?_⟩
    · obtain ⟨a, ha⟩ := hne
      exact disjoint_left.1 hd ha (h (mem_union_left _ ha))
    rw [hSB]
    refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := (mem_omittingFaces_iff hS subset_union_right ht).1 h
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 hd hb)]
      obtain he | he := (B.erase b).eq_empty_or_nonempty
      · rwa [he, union_empty]
      · exact (hlk _ he (hd.mono_right (erase_subset _ _))).2 (erase_ssubset hb)
    · obtain ⟨a, ha, rfl⟩ := (mem_omittingFaces_iff hS subset_union_left ht).1 h
      exact hBK ((K.isRelLowerSet_faces h').2
        (subset_erase.2 ⟨subset_union_right, disjoint_left.1 hd ha⟩) hB)
    · obtain ⟨htK, hAt⟩ | ⟨hne, hts, hAt⟩ := h
      · refine Or.inl ⟨htK, fun h => ?_⟩
        obtain ⟨b, hb, rfl⟩ := (mem_omittingFaces_iff hS subset_union_right ht).1 h
        exact hAt (hAe b hb)
      · exact Or.inr ⟨hne, hts, not_subset.1 hAt⟩
    · obtain ⟨htK, hn⟩ | ⟨hne, hts, a, ha, hat⟩ := h
      · refine Or.inl ⟨htK, fun hAt => hn ?_⟩
        have hsub : t \ A ⊂ B := by
          obtain he | he := (t \ A).eq_empty_or_nonempty
          · exact he ▸ hB.empty_ssubset
          · exact (hlk _ he disjoint_sdiff).1 (by rwa [union_sdiff_of_subset hAt])
        obtain ⟨b, hb, hbt⟩ := exists_of_ssubset hsub
        exact ⟨hne.mono hAt, sdiff_le_iff.1 hsub.subset, b, hb, fun h =>
          hbt (mem_sdiff.2 ⟨h, disjoint_right.1 hd hb⟩)⟩
      · exact Or.inr ⟨hne, hts, fun h => hat (h ha)⟩
  · rintro ⟨S, B, hS, hB, hBS, h⟩
    obtain ⟨A, hA, hAB, rfl⟩ : ∃ A : Finset V, A.Nonempty ∧ Disjoint A B ∧ A ∪ B = S :=
      ⟨S \ B, sdiff_nonempty.2 hBS.2, sdiff_disjoint, sdiff_union_of_subset hBS.subset⟩
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint hAB] at h
    have hc : A.card + B.card = n + 2 := by rw [← hS, card_union_of_disjoint hAB]
    have hcard : ∀ x ∈ A ∪ B, ((A ∪ B).erase x).card = n + 1 := fun x hx => by
      rw [card_erase_of_mem hx]; omega
    have hside : ∀ {C t : Finset V}, t.Nonempty → t ⊆ A ∪ B → ¬C ⊆ t →
        t ∈ (omittingFaces (A ∪ B) C).faces := fun hne hts hC => ⟨hne, hts, not_subset.1 hC⟩
    have hBe : ∀ b ∈ B, A ∪ B.erase b = (A ∪ B).erase b := fun b hb => by
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 hAB hb)]
    have hAe : ∀ a ∈ A, B ∪ A.erase a = (A ∪ B).erase a := fun a ha => by
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 hAB ha), union_comm]
    have hKb : ∀ b ∈ B, A ∪ B.erase b ∈ K.faces := fun b hb => by
      have hb' := hcard b (mem_union_right _ hb)
      rw [hBe b hb]
      exact (h _ hb').1 ((mem_omittingFaces_iff hS subset_union_right hb').2 ⟨b, hb, rfl⟩)
    have hLa : ∀ a ∈ A, B ∪ A.erase a ∈ L.faces := fun a ha => by
      have ha' := hcard a (mem_union_left _ ha)
      rw [hAe a ha]
      exact (h _ ha').2.2.2 (Or.inr
        ((mem_omittingFaces_iff hS subset_union_left ha').2 ⟨a, ha, rfl⟩))
    have hAK : A ∈ K.faces :=
      (K.isRelLowerSet_faces (hKb _ hB.choose_spec)).2 subset_union_left hA
    have hBL : B ∈ L.faces :=
      (L.isRelLowerSet_faces (hLa _ hA.choose_spec)).2 subset_union_left hB
    have hlkK := fun t => union_mem_iff hK hAK hAB hc hKb (t := t)
    have hlkL := fun t => union_mem_iff hL hBL hAB.symm (by omega) hLa (t := t)
    have hBK : B ∉ K.faces := fun hBK => by
      obtain ⟨σ, hσ, hBσ, hσc⟩ := hK.2.1 B hBK
      have hσL : σ ∈ L.faces := (h σ hσc).2.2.2
        (Or.inl ⟨hσ, fun ⟨_, _, b, hb, hbσ⟩ => hbσ (hBσ hb)⟩)
      have hsub := (hlkL (σ \ B) disjoint_sdiff).1 (by rwa [union_sdiff_of_subset hBσ])
      refine (h σ hσc).2.1 (hside (hB.mono hBσ) ?_ fun hAσ => hsub.2 ?_) hσ
      · rw [union_comm]
        exact sdiff_le_iff.1 hsub.subset
      · exact subset_sdiff.2 ⟨hAσ, hAB⟩
    refine ⟨A, B, ⟨hAK, hB, hAB, hBK, fun t _ ht => hlkK t ht⟩, hc,
      PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)⟩
    · obtain ⟨σ, hσ, htσ, hσc⟩ := hL.2.1 t ht
      refine ((K.bistellarFlip A B).isRelLowerSet_faces ?_).2 htσ (L.isRelLowerSet_faces ht).1
      obtain ⟨hσK, hn⟩ | ⟨hne, hσs, a, ha, haσ⟩ := (h σ hσc).2.2.1 hσ
      · refine Or.inl ⟨hσK, fun hAσ => hn ?_⟩
        have hsub := (hlkK (σ \ A) disjoint_sdiff).1 (by rwa [union_sdiff_of_subset hAσ])
        exact hside (hA.mono hAσ) (sdiff_le_iff.1 hsub.subset) fun hBσ =>
          hsub.2 (subset_sdiff.2 ⟨hBσ, hAB.symm⟩)
      · exact Or.inr ⟨hne, hσs, fun hs => haσ (hs ha)⟩
    · have key : ∀ u : Finset V, u.Nonempty → u ⊆ A ∪ B → ¬A ⊆ u → u ∈ L.faces := by
        intro u hu hus hAu
        obtain ⟨a, ha, hau⟩ := not_subset.1 hAu
        exact (L.isRelLowerSet_faces (hLa a ha)).2
          (hAe a ha ▸ subset_erase.2 ⟨hus, hau⟩) hu
      obtain ⟨htK, hAt⟩ | ⟨hne, hts, hAt⟩ := ht
      · obtain ⟨σ, hσ, htσ, hσc⟩ := hK.2.1 t htK
        have hne := (K.isRelLowerSet_faces htK).1
        by_cases hσ' : σ ∈ (omittingFaces (A ∪ B) B).faces
        · exact key t hne (htσ.trans hσ'.2.1) hAt
        · exact (L.isRelLowerSet_faces ((h σ hσc).2.2.2 (Or.inl ⟨hσ, hσ'⟩))).2 htσ hne
      · exact key t hne hts hAt

end Checks.BistellarFacets
