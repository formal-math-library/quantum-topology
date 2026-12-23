import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# Subdiagrams containing the unit intervals of one direction

Let a direction `i` be fixed.  A subdiagram of `corep(⟨r⟩, k)` which contains every map whose
span in the direction `i` is a unit interval, and with a map every map with fewer labels, a
smaller span in the direction `i` and fewer vertices in the other directions, is local: this is
the Segal condition in the direction `i`, with nothing assumed about the other directions.

## Main definitions

* `CobordismLow.Local.shortIn`: the faces inside a unit interval of the direction.
* `CobordismLow.Local.endBoundary`: the faces which miss an end of the direction, a vertex of
  another direction or a label.

## Main results

* `CobordismLow.Local.isLocal_endBoundary`: the faces missing an end are local.
* `CobordismLow.Local.isLocal_of_unitIntervals`: the subdiagrams containing all unit intervals.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.Local

variable {N r p : ℕ} {k q : Fin N → SimplexCategory} {i : Fin N}

/-- A set of faces is convex in a direction when with a face it contains the face in which the
vertices between two of its vertices in that direction are added. -/
def IsConvexIn (i : Fin N) (s : LowerSet (Face r k)) : Prop :=
  ∀ G ∈ s, ∀ a ∈ G.1 i, ∀ b ∈ G.1 i,
    ((Function.update G.1 i (Finset.Icc a b), G.2) : Face r k) ∈ s

/-- A face is a box in a direction when it contains the vertices between two of its vertices
there. -/
def IsBoxIn (i : Fin N) (G : Face r k) : Prop :=
  ∀ a ∈ G.1 i, ∀ b ∈ G.1 i, Finset.Icc a b ⊆ G.1 i

/-- The faces inside a unit interval of a direction. -/
def shortIn (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) : LowerSet (Face r k) where
  carrier := {G | ∀ a ∈ G.1 i, ∀ b ∈ G.1 i, b.val ≤ a.val + 1}
  lower' _ _ hle h a ha b hb := h a (hle.1 i ha) b (hle.1 i hb)

/-- The faces which miss an end of a direction, a vertex of another direction or a label. -/
def endBoundary (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) : LowerSet (Face r k) where
  carrier := {G | ¬(0 ∈ G.1 i ∧ Fin.last (k i).len ∈ G.1 i ∧
    (∀ j, j ≠ i → G.1 j = Finset.univ) ∧ G.2 = Finset.univ)}
  lower' _ _ hle h e := h ⟨hle.1 i e.1, hle.1 i e.2.1,
    fun j hj ↦ Finset.univ_subset_iff.1 (e.2.2.1 j hj ▸ hle.1 j),
    Finset.univ_subset_iff.1 (e.2.2.2 ▸ hle.2)⟩

/-- The vertices in one direction can be enlarged to the interval which they span. -/
def hullIn (i : Fin N) (G : Face r k) (hG : (G.1 i).Nonempty) : Face r k :=
  (Function.update G.1 i (Finset.Icc ((G.1 i).min' hG) ((G.1 i).max' hG)), G.2)

/-- In the enlarged direction the vertices form the interval. -/
theorem hullIn_self (G : Face r k) (hG : (G.1 i).Nonempty) :
    (hullIn i G hG).1 i = Finset.Icc ((G.1 i).min' hG) ((G.1 i).max' hG) :=
  Function.update_self i _ _

/-- In the other directions the vertices are kept. -/
theorem hullIn_of_ne (G : Face r k) (hG : (G.1 i).Nonempty) {j : Fin N} (hj : j ≠ i) :
    (hullIn i G hG).1 j = G.1 j :=
  Function.update_of_ne hj _ _

/-- A face lies below its enlargement. -/
theorem le_hullIn (G : Face r k) (hG : (G.1 i).Nonempty) : G ≤ hullIn i G hG := by
  refine Prod.le_def.2 ⟨fun j ↦ ?_, le_rfl⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [hullIn_self]
    exact fun x hx ↦ Finset.mem_Icc.2 ⟨(G.1 j).min'_le x hx, (G.1 j).le_max' x hx⟩
  · rw [hullIn_of_ne G hG hj]

/-- The enlargement is a box in the direction. -/
theorem isBoxIn_hullIn (G : Face r k) (hG : (G.1 i).Nonempty) : IsBoxIn i (hullIn i G hG) := by
  intro a ha b hb
  rw [hullIn_self] at ha hb ⊢
  exact Finset.Icc_subset_Icc (Finset.mem_Icc.1 ha).1 (Finset.mem_Icc.1 hb).2

/-- Pulled back to a smallest box outside a convex set, the set is the boundary of the two ends. -/
theorem part_pullFaces_eq_endBoundary {s t : LowerSet (Face r k)} (hs : IsConvexIn i s)
    {G : Face r k} (hne : ∀ j, (G.1 j).Nonempty) (hG : IsBoxIn i G) (hGt : G ∈ t) (hGs : G ∉ s)
    (hmin : ∀ ⦃H : Face r k⦄, H ∈ {G | (G : Face r k) ∈ t ∧ G ∉ s ∧
      (∀ j, (G.1 j).Nonempty) ∧ IsBoxIn i G} → H ≤ G → G ≤ H) :
    part (pullFaces (faceVertices G hne) (faceLabels G) s) =
      part (endBoundary G.2.card (faceIndex G) i) := by
  classical
  have htop := embFace_faceVertices G hne
  let v := faceVertices G hne
  let l := faceLabels G
  refine part_congr fun H hH ↦ ⟨fun hmem e ↦ hGs ?_, fun hmem ↦ ?_⟩
  · -- the image of `H` contains both ends of `G`, so its enlargement contains `G`
    refine s.lower (Prod.le_def.2 ⟨fun j ↦ ?_, ?_⟩)
      (hs _ hmem (v i 0) (Finset.mem_map_of_mem _ e.1) (v i (Fin.last _))
        (Finset.mem_map_of_mem _ e.2.1))
    · rcases eq_or_ne j i with rfl | hj
      · intro x hx
        rw [← htop] at hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        change v j y ∈ Function.update (embFace v l H).1 j _ j
        rw [Function.update_self]
        exact Finset.mem_Icc.2
          ⟨(v j).monotone (Fin.zero_le y), (v j).monotone (Fin.le_last y)⟩
      · refine Eq.subset ?_
        change G.1 j = Function.update (embFace v l H).1 i _ j
        rw [Function.update_of_ne hj]
        change _ = (H.1 j).map _
        rw [e.2.2.1 j hj]
        exact (congrFun (congrArg Prod.fst htop) j).symm
    · change G.2 ⊆ H.2.map _
      rw [e.2.2.2]
      exact (congrArg Prod.snd htop).ge
  · let E := embFace v l H
    have hE : E ≤ G := (embFace_mono _ _ (le_topFace H)).trans htop.le
    have hEne : ∀ j, (E.1 j).Nonempty := fun j ↦ (hH j).map
    have hE' : hullIn i E (hEne i) ≤ G := Prod.le_def.2 ⟨fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · rw [hullIn_self]
        exact hG _ (hE.1 j ((E.1 j).min'_mem _)) _ (hE.1 j ((E.1 j).max'_mem _))
      · rw [hullIn_of_ne _ _ hj]
        exact hE.1 j, hE.2⟩
    refine s.lower (le_hullIn E (hEne i)) ?_
    by_contra hE's
    have heq : hullIn i E (hEne i) = G := le_antisymm hE' (hmin ⟨t.lower hE' hGt, hE's,
      fun j ↦ (hEne j).mono ((le_hullIn E (hEne i)).1 j), isBoxIn_hullIn E _⟩ hE')
    have hi : G.1 i = Finset.Icc ((E.1 i).min' (hEne i)) ((E.1 i).max' (hEne i)) :=
      heq ▸ hullIn_self E (hEne i)
    have hv : ∀ x, v i x ∈ G.1 i := fun x ↦ Finset.orderEmbOfFin_mem _ _ _
    refine hmem ⟨?_, ?_, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 ((E.1 i).min'_mem (hEne i))
      have h0 : (E.1 i).min' (hEne i) ≤ v i 0 := (Finset.mem_Icc.1 (hi ▸ hv 0)).1
      rw [← hx'] at h0
      exact le_antisymm ((v i).le_iff_le.1 h0) (Fin.zero_le x) ▸ hx
    · obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 ((E.1 i).max'_mem (hEne i))
      have h0 : v i (Fin.last _) ≤ (E.1 i).max' (hEne i) :=
        (Finset.mem_Icc.1 (hi ▸ hv (Fin.last _))).2
      rw [← hx'] at h0
      exact le_antisymm (Fin.le_last x) ((v i).le_iff_le.1 h0) ▸ hx
    · refine Finset.map_injective (v j).toEmbedding ?_
      have h0 : E.1 j = G.1 j :=
        (hullIn_of_ne E (hEne i) hj).symm.trans (congrFun (congrArg Prod.fst heq) j)
      exact h0.trans (congrFun (congrArg Prod.fst htop) j).symm
    · refine Finset.map_injective l ?_
      exact ((congrArg Prod.snd heq).trans (congrArg Prod.snd htop).symm :)

/-- The inclusion of a set of faces, convex in a direction, in a larger one is local when the
faces missing an end are local in the indices of the boxes added. -/
theorem isLocal_part_of_endBoundary {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (hs : IsConvexIn i s) (ht : IsConvexIn i t)
    (h : ∀ G ∈ t, G ∉ s → (∀ j, (G.1 j).Nonempty) → IsBoxIn i G →
      IsLocal (part (endBoundary G.2.card (faceIndex G) i)).ι) :
    IsLocal (Sub.homOfLE (part_mono hle)) := by
  classical
  generalize hn : (Finset.univ.filter fun G ↦ G ∈ t ∧ G ∉ s).card = c
  induction c using Nat.strong_induction_on generalizing s with
  | _ c ih =>
    by_cases hD : ∃ G : Face r k, G ∈ t ∧ G ∉ s ∧ (∀ j, (G.1 j).Nonempty) ∧ IsBoxIn i G
    · obtain ⟨G, ⟨hGt, hGs, hne, hG⟩, hmin⟩ := (Set.toFinite {G | (G : Face r k) ∈ t ∧ G ∉ s ∧
        (∀ j, (G.1 j).Nonempty) ∧ IsBoxIn i G}).exists_minimal hD
      let s' := s ⊔ LowerSet.Iic G
      have hs' : s' ≤ t := sup_le hle fun H hH ↦ t.lower hH hGt
      have hs'c : IsConvexIn i s' := fun H hH a ha b hb ↦
        hH.imp (fun hH ↦ hs H hH a ha b hb) fun hH ↦ Prod.le_def.2
          ⟨fun j ↦ by
            rcases eq_or_ne j i with rfl | hj
            · simpa using hG _ (hH.1 j ha) _ (hH.1 j hb)
            · simpa [Function.update_of_ne hj] using hH.1 j, hH.2⟩
      have htop := embFace_faceVertices G hne
      let v := faceVertices G hne
      let l := faceLabels G
      have h₁ : IsLocal (Sub.homOfLE (part_mono (le_sup_left : s ≤ s'))) := by
        refine isLocal_part_attach v l le_sup_left (Or.inr htop.le)
          (fun H hH ↦ hH.imp id fun hH ↦ hH.trans htop.ge) ?_
        exact part_pullFaces_eq_endBoundary hs hne hG hGt hGs hmin ▸ h G hGt hGs hne hG
      have h₂ := ih _ ?_ hs' hs'c (fun H hH hHs ↦ h H hH fun h' ↦ hHs (Or.inl h')) rfl
      · rw [← Sub.homOfLE_comp (part_mono (le_sup_left : s ≤ s')) (part_mono hs')]
        exact h₁.comp h₂
      · rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun H hH ↦ ?_) |>.2
          ⟨G, by simp [hGt, hGs], by simp [s']⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        exact ⟨hH.1, fun h' ↦ hH.2 (Or.inl h')⟩
    · refine isLocal_homOfLE_part hle (part_congr fun H hne ↦ ⟨fun h' ↦ hle h', fun hH ↦ ?_⟩)
      refine s.lower (le_hullIn H (hne i)) ?_
      by_contra hns
      exact hD ⟨_, ht H hH _ ((H.1 i).min'_mem (hne i)) _ ((H.1 i).max'_mem (hne i)), hns,
        fun j ↦ (hne j).mono ((le_hullIn H (hne i)).1 j), isBoxIn_hullIn H _⟩

/-- The faces inside a unit interval form a set convex in the direction. -/
theorem isConvexIn_shortIn (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) :
    IsConvexIn i (shortIn r k i) := by
  intro G hG a ha b hb x hx y hy
  simp only [Function.update_self, Finset.mem_Icc] at hx hy
  have := hG a ha b hb
  have hax : a.val ≤ x.val := hx.1
  have hyb : y.val ≤ b.val := hy.2
  omega

/-- The faces missing an end form a set convex in the direction. -/
theorem isConvexIn_endBoundary (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) :
    IsConvexIn i (endBoundary r k i) := by
  intro G hG a ha b hb e
  refine hG ⟨?_, ?_, fun j hj ↦ ?_, e.2.2.2⟩
  · have := e.1
    simp only [Function.update_self, Finset.mem_Icc] at this
    exact le_antisymm this.1 (Fin.zero_le _) ▸ ha
  · have := e.2.1
    simp only [Function.update_self, Finset.mem_Icc] at this
    exact le_antisymm (Fin.le_last _) this.2 ▸ hb
  · simpa [Function.update_of_ne hj] using e.2.2.1 j hj

/-- Two intervals form a set convex in their direction. -/
theorem isConvexIn_twoIntervals (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) (c : ℕ) :
    IsConvexIn i (twoIntervals r k i c) := by
  intro G hG a ha b hb
  refine hG.imp (fun h x hx ↦ ?_) fun h x hx ↦ ?_
  · simp only [Function.update_self, Finset.mem_Icc] at hx
    exact (Fin.val_le_of_le hx.2).trans (h b hb)
  · simp only [Function.update_self, Finset.mem_Icc] at hx
    exact (h a ha).trans (Fin.val_le_of_le hx.1)

/-- A box outside the unit intervals is long in its direction. -/
theorem two_le_len_faceIndex {G : Face r k} (hG : IsBoxIn i G) (h : G ∉ shortIn r k i) :
    2 ≤ (faceIndex G i).len := by
  change ¬∀ a ∈ G.1 i, ∀ b ∈ G.1 i, b.val ≤ a.val + 1 at h
  push Not at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have := Finset.card_le_card (hG a ha b hb)
  rw [Fin.card_Icc] at this
  change 2 ≤ (G.1 i).card - 1
  omega

/-- In a direction of length at least two the faces missing an end, a vertex of another
direction or a label are local. -/
theorem isLocal_endBoundary (h : 2 ≤ (q i).len) : IsLocal (part (endBoundary p q i)).ι := by
  generalize hM : p + size q = M
  induction M using Nat.strong_induction_on generalizing p q with
  | _ M ih =>
    have step : ∀ {t : LowerSet (Face p q)} (ht : shortIn p q i ≤ t), IsConvexIn i t →
        topFace p q ∉ t → IsLocal (Sub.homOfLE (part_mono ht)) := fun {t} ht htc htop ↦
      isLocal_part_of_endBoundary ht (isConvexIn_shortIn p q i) htc fun G hG hGs hne hbox ↦ by
        refine ih _ ?_ (two_le_len_faceIndex hbox hGs) rfl
        have hL : G.2.card ≤ p := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
        have := size_faceIndex_le G
        rw [← hM]
        by_contra hlt
        refine htop ((Prod.ext (funext fun j ↦ Finset.eq_univ_of_forall fun x ↦ by_contra
          fun hx ↦ ?_) (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)) :
          G = topFace p q) ▸ hG)
        have := size_faceIndex_lt (hne j) hx
        omega
    have hle : shortIn p q i ≤ twoIntervals p q i 1 := fun G hG ↦ by
      by_contra hc
      obtain ⟨h₁, h₂⟩ := not_or.1 hc
      push Not at h₁ h₂
      obtain ⟨a, ha, ha'⟩ := h₁
      obtain ⟨b, hb, hb'⟩ := h₂
      have := hG b hb a ha
      omega
    have hshort : IsLocal (part (shortIn p q i)).ι := by
      refine Sub.isLocal_ι_of_le _ (step hle (isConvexIn_twoIntervals p q i 1) fun hc ↦ ?_)
        (isLocal_twoIntervals p q i (by omega))
      obtain ⟨x, hx⟩ := exists_notMem_of_mem_twoIntervals h hc
      exact hx (Finset.mem_univ x)
    have hle' : shortIn p q i ≤ endBoundary p q i := fun G hG e ↦ by
      have := hG 0 e.1 (Fin.last _) e.2.1
      simp only [Fin.val_last, Fin.val_zero] at this
      omega
    refine (step hle' (isConvexIn_endBoundary p q i) fun hc ↦ hc ?_).of_comp_left
      (by rw [Sub.homOfLE_ι]; exact hshort)
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun _ _ ↦ rfl, rfl⟩

/-- The faces inside a unit interval of a direction are local. -/
theorem isLocal_shortIn (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) :
    IsLocal (part (shortIn r k i)).ι := by
  let s := shortIn r k i
  have hs : IsLocal (Sub.homOfLE (part_mono (le_top : s ≤ ⊤))) :=
    isLocal_part_of_endBoundary le_top (isConvexIn_shortIn r k i)
      (fun _ _ _ _ _ _ ↦ trivial) fun G _ hG _ hbox ↦
        isLocal_endBoundary (two_le_len_faceIndex hbox hG)
  exact Sub.isLocal_ι_of_le _ hs (isLocal_part_top trivial)

/-- A subdiagram of a corepresentable diagram which contains the maps inside a unit interval of a
direction, and with a map those with fewer labels, a smaller span there and fewer vertices in
the other directions, is local. -/
theorem isLocal_of_unitIntervals (U : Sub (corep (Index.mk r k))) (i : Fin N)
    (hU : ∀ {d d' : Index N} {l l' : SimplexCategoryᵒᵖ} (f : Index.mk r k ⟶ d)
      (g : Index.mk r k ⟶ d'), labels f ⊆ labels g →
        vertexMap g i 0 ≤ vertexMap f i 0 →
        vertexMap f i (Fin.last _) ≤ vertexMap g i (Fin.last _) →
        (∀ j, j ≠ i → (face f).1 j ⊆ (face g).1 j) →
          U.Mem (l := l') (show ((corep (Index.mk r k)).obj d').obj l' from g) →
            U.Mem (l := l) (show ((corep (Index.mk r k)).obj d).obj l from f))
    (hunit : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (f : Index.mk r k ⟶ d),
      (vertexMap f i (Fin.last _)).val ≤ (vertexMap f i 0).val + 1 →
        U.Mem (l := l) (show ((corep (Index.mk r k)).obj d).obj l from f)) :
    IsLocal U.ι := by
  classical
  let s : LowerSet (Face r k) :=
    ⟨{G | ∃ (d : Index N) (f : Index.mk r k ⟶ d),
        U.Mem (l := op ⦋0⦌) (show ((corep (Index.mk r k)).obj d).obj _ from f) ∧
          G.2 ⊆ labels f ∧ (∀ j, j ≠ i → G.1 j ⊆ (face f).1 j) ∧ ∀ a ∈ G.1 i,
            vertexMap f i 0 ≤ a ∧ a ≤ vertexMap f i (Fin.last _)},
      fun _ _ hle ⟨d, f, hf, hL, hj, hV⟩ ↦ ⟨d, f, hf, hle.2.trans hL,
        fun j hne ↦ (hle.1 j).trans (hj j hne), fun a ha ↦ hV a (hle.1 i ha)⟩⟩
  have e : part s = U := Sub.ext fun {d l} z ↦ by
    refine ⟨fun ⟨d', g, hg, hL, hj, hV⟩ ↦ hU (d := d) (d' := d') z g hL
      (hV _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).1
      (hV _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).2 hj hg, fun hz ↦
      ⟨d, z, hU (d := d) (d' := d) z z subset_rfl le_rfl le_rfl (fun _ _ ↦ subset_rfl) hz,
        subset_rfl, fun _ _ ↦ subset_rfl, fun a ha ↦ ?_⟩⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨(vertexMap _ i).monotone (Fin.zero_le x), (vertexMap _ i).monotone (Fin.le_last x)⟩
  have hsc : IsConvexIn i s := fun G ⟨d, f, hf, hL, hj, hV⟩ a ha b hb ↦
    ⟨d, f, hf, hL, fun j hne ↦ by simpa [Function.update_of_ne hne] using hj j hne,
      fun x hx ↦ by
        simp only [Function.update_self, Finset.mem_Icc] at hx
        exact ⟨(hV a ha).1.trans hx.1, hx.2.trans (hV b hb).2⟩⟩
  have hshort : shortIn r k i ≤ s := fun G hG ↦ by
    -- a face with all other vertices and all labels
    obtain ⟨G', hle, hne, hG'⟩ :
        ∃ G', G ≤ G' ∧ (∀ j, (G'.1 j).Nonempty) ∧ G' ∈ shortIn r k i := by
      refine ⟨(fun j ↦ if (G.1 j).Nonempty then G.1 j else {0}, G.2),
        Prod.le_def.2 ⟨fun j ↦ ?_, le_rfl⟩, fun j ↦ ?_, fun a ha b hb ↦ ?_⟩
      · change G.1 j ⊆ ite _ _ _
        split_ifs with h
        · exact subset_rfl
        · rw [Finset.not_nonempty_iff_eq_empty.1 h]
          exact Finset.empty_subset _
      · change (ite _ _ _ : Finset _).Nonempty
        split_ifs with h
        exacts [h, ⟨0, Finset.mem_singleton_self 0⟩]
      · change a ∈ ite _ _ _ at ha
        change b ∈ ite _ _ _ at hb
        split_ifs at ha hb
        · exact hG a ha b hb
        · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
          omega
    let f := faceHom (faceVertices G' hne) (faceLabels G') ≫ 𝟙 _
    have hf : face f = G' := by
      rw [face_faceHom_comp, show face (𝟙 (Index.mk G'.2.card (faceIndex G'))) =
        topFace _ _ from Prod.ext (funext fun _ ↦ Finset.image_id)
          (Finset.eq_univ_of_forall fun β ↦ mem_labels.2 (Fin.succ_ne_zero β)),
        embFace_faceVertices]
    have hend : ∀ x, vertexMap f i x ∈ G'.1 i := fun x ↦
      (congrFun (congrArg Prod.fst hf) i).subset (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    refine s.lower hle ⟨_, f, hunit f (hG' _ (hend 0) _ (hend _)), ?_, fun j _ ↦ ?_,
      fun a ha ↦ ?_⟩
    · exact (congrArg Prod.snd hf).ge
    · exact (congrFun (congrArg Prod.fst hf) j).ge
    · rw [← hf] at ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨(vertexMap _ i).monotone (Fin.zero_le x), (vertexMap _ i).monotone (Fin.le_last x)⟩
  refine e ▸ (isLocal_part_of_endBoundary hshort (isConvexIn_shortIn r k i) hsc
    fun G _ hG _ hbox ↦ isLocal_endBoundary (two_le_len_faceIndex hbox hG)).of_comp_left ?_
  rw [Sub.homOfLE_ι]
  exact isLocal_shortIn r k i

end CobordismLow.Local
