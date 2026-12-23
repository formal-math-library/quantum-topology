/-
Signs of maps of adjacent pieces that agree where the pieces meet.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Gluing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary

/-!
# Signs of adjacent pieces

Two pieces of an oriented manifold that meet in a piece of one dimension less have their top
simplices at it on its two sides, and so do their images.  So bijections of the two pieces which
agree where these meet, and together are injective, keep or reverse the orientation together.

## Main results

* `HandleCalculus.HasSign.eq_of_adjacent`: the two signs are equal.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon
  Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {m : ℕ} {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A sign and a simplex with nonzero volumes. -/
theorem HasSign.mul_pos {n : ℕ} {ω : K.Orientation n} {ω' : K'.Orientation n} {g : E → F}
    {S : Set E} {ε : ℝ} (h : HasSign ω ω' g S ε) (hε : ε = 1 ∨ ε = -1) {p : Fin (n + 1) → E}
    {d d' : ℝ} (hp : convexHull ℝ (Set.range p) ⊆ S)
    (hg : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i))
    (hd : ω.HasSignedVolume p d) (hd' : ω'.HasSignedVolume (g ∘ p) d') (hne : d * d' ≠ 0) :
    0 < ε * (d * d') :=
  (h p d d' hp hg hd hd').lt_of_ne
    (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hne).symm

/-- **Adjacent pieces.**  Bijections of two pieces that meet in a piece of one dimension less,
agree there and together are injective have the same sign. -/
theorem HasSign.eq_of_adjacent (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2)
    {ω : K.Orientation (m + 1)} {ω' : K'.Orientation (m + 1)} {A A' C : SimplicialComplex ℝ E}
    (hA : A.IsCombinatorialManifoldWithBoundary (m + 1))
    (hA' : A'.IsCombinatorialManifoldWithBoundary (m + 1)) (hC : C.faces.Finite)
    (hCc : ∀ s ∈ C.faces, s.card ≤ m + 1) (hCtop : ∃ s ∈ C.faces, s.card = m + 1)
    (hAA' : A.space ∩ A'.space = C.space) (hAK : A.space ⊆ K.space) (hA'K : A'.space ⊆ K.space)
    {g g' : E → F} {B B' : Set F} (hB : B ⊆ K'.space) (hB' : B' ⊆ K'.space)
    (hg : IsPiecewiseAffineBijOn g A.space B) (hg' : IsPiecewiseAffineBijOn g' A'.space B')
    (heq : EqOn g g' C.space) (hex : B ∩ B' ⊆ g '' C.space) {ε ε' : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hs : HasSign ω ω' g A.space ε)
    (hs' : HasSign ω ω' g' A'.space ε') : ε' = ε := by
  classical
  -- one bijection of the union
  have heq' : ∀ i j : Bool, EqOn (cond i g g') (cond j g g')
      (cond i A.space A'.space ∩ cond j A.space A'.space) := by
    intro i j
    cases i <;> cases j <;> simp only [cond_true, cond_false, inter_self]
    · exact eqOn_refl g' _
    · rw [inter_comm, hAA']; exact heq.symm
    · rw [hAA']; exact heq
    · exact eqOn_refl g _
  have hex' : ∀ i j : Bool, cond i B B' ∩ cond j B B' ⊆
      cond i g g' '' (cond i A.space A'.space ∩ cond j A.space A'.space) := by
    intro i j
    cases i <;> cases j <;> simp only [cond_true, cond_false, inter_self]
    · rw [hg'.bijOn.image_eq]
    · rw [inter_comm, inter_comm A'.space, hAA', ← heq.image_eq]; exact hex
    · rw [hAA']; exact hex
    · rw [hg.bijOn.image_eq]
  obtain ⟨G, hG, hGA⟩ := exists_bijOn_glue (ι := Bool) (B := fun b ↦ cond b A.space A'.space)
    (B' := fun b ↦ cond b B B') (h := fun b ↦ cond b g g')
    (fun b ↦ by cases b <;> exact ⟨_, by first | exact hA.1 | exact hA'.1, rfl⟩)
    (fun b ↦ by cases b <;> assumption) heq' hex'
  simp only [← union_eq_iUnion] at hG
  have hGA₁ : EqOn G g A.space := hGA true
  have hGA₂ : EqOn G g' A'.space := hGA false
  -- subdivisions in which the pieces are subcomplexes
  obtain ⟨K₁, hK₁, hsub₁, -, hfull⟩ := exists_subdivision hK ∅ (hA.1.union hA'.1)
  have hspace : ∀ {L : SimplicialComplex ℝ E},
      (⋃ t ∈ L.faces, convexHull ℝ (t : Set E)) = L.space := fun {L} ↦ by
    ext x; simp [mem_space_iff]
  have hfullA := hfull A.faces subset_union_left
  have hfullA' := hfull A'.faces subset_union_right
  have hfullU := hfull (A.faces ∪ A'.faces) subset_rfl
  rw [hspace] at hfullA hfullA'
  rw [biUnion_union, hspace, hspace] at hfullU
  set U := A.space ∪ A'.space with hU
  have hUsp : (restrict K₁ U).space = U := by
    rw [space_restrict]
    refine Subset.antisymm (iUnion₂_subset fun s hs ↦ hfullU s hs.1 (.inl hs.2)) fun x hx ↦ ?_
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K₁
      (hsub₁.space_eq.symm ▸ union_subset hAK hA'K hx)
    exact mem_biUnion (x := s)
      ⟨hs, (subset_convexHull ℝ _).trans (hfullU s hs (.inr ⟨x, hxs, hx⟩))⟩
      (openFace_subset_convexHull s hxs)
  obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image (f := G)
    ⟨restrict K₁ U, hK₁.subset fun s hs ↦ hs.1, hUsp⟩ hG.isPiecewiseAffineOn
  rw [hG.bijOn.image_eq] at hQs
  obtain ⟨K₂, hK₂, hsub₂, hfull₂, -⟩ :=
    exists_subdivision_restrict hK' hQ (hQs.subset.trans (union_subset hB hB'))
  obtain ⟨T, T', hT, -, hsubT, hsubT', hfaces, haff⟩ := exists_common_subdivisions
    (hK₁.subset fun s hs ↦ hs.1 : (restrict K₁ U).faces.Finite)
    (hK₂.subset fun s hs ↦ hs.1 : (restrict K₂ Q.space).faces.Finite) (φ := G)
    (by rwa [hUsp, space_restrict, hfull₂, hQs])
  have hTsp : T.space = U := hsubT.space_eq.trans hUsp
  -- faces near a piece lie in it
  have hin : ∀ {V : Set E}, (∀ s ∈ K₁.faces, (↑s ⊆ V ∨ (openFace s ∩ V).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ V) → ∀ s ∈ T.faces, (openFace s ∩ V).Nonempty →
      convexHull ℝ (s : Set E) ⊆ V := by
    rintro V hV s hs ⟨x, hxs, hxV⟩
    obtain ⟨t, ht, hst⟩ := hsubT.exists_openFace_subset hs
    exact (convexHull_subset_of_openFace_subset hst).trans (hV t ht.1 (.inr ⟨x, hst hxs, hxV⟩))
  -- a facet where the pieces meet
  set D : Set (Finset E) := {s ∈ T.faces | convexHull ℝ (s : Set E) ⊆ C.space}
  have hDle : ∀ s ∈ D, s.card ≤ m + 1 := fun s hs ↦ card_le_of_cover hC hCc (T.indep hs.1)
    (hs.2.trans hspace.symm.subset)
  obtain ⟨h₀, ⟨hh₀, hh₀C⟩, hh₀c⟩ : ∃ s ∈ D, s.card = m + 1 := by
    by_contra! hno
    obtain ⟨u, hu, huc⟩ := hCtop
    have := card_le_of_cover (k := m) (hT.subset fun s hs ↦ hs.1)
      (fun s hs ↦ Nat.le_of_lt_succ ((hDle s hs).lt_of_ne (hno s hs))) (C.indep hu) fun x hx ↦ ?_
    · omega
    have hxC := C.convexHull_subset_space hu hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace T
      (hTsp.symm ▸ subset_union_left (hAA'.symm.subset hxC).1 : x ∈ T.space)
    refine mem_biUnion (x := s) ⟨hs, fun y hy ↦ hAA'.subset ?_⟩ (openFace_subset_convexHull s hxs)
    exact ⟨hin hfullA s hs ⟨x, hxs, (hAA'.symm.subset hxC).1⟩ hy,
      hin hfullA' s hs ⟨x, hxs, (hAA'.symm.subset hxC).2⟩ hy⟩
  -- top simplices on both sides
  have htop : ∀ {P : SimplicialComplex ℝ E}, P.IsCombinatorialManifoldWithBoundary (m + 1) →
      (∀ s ∈ K₁.faces, (↑s ⊆ P.space ∨ (openFace s ∩ P.space).Nonempty) →
        convexHull ℝ (s : Set E) ⊆ P.space) → P.space ⊆ U → C.space ⊆ P.space →
      ∃ x, x ∉ h₀ ∧ insert x h₀ ∈ T.faces ∧
        convexHull ℝ ((insert x h₀ : Finset E) : Set E) ⊆ P.space := by
    intro P hP hV hPU hCP
    let TP : SimplicialComplex ℝ E :=
      { faces := {s ∈ T.faces | convexHull ℝ (s : Set E) ⊆ P.space}
        isRelLowerSet_faces := fun _ hs ↦ ⟨T.nonempty_of_mem_faces hs.1, fun _ hts ht ↦
          ⟨T.down_closed hs.1 hts ht, (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
        indep := fun hs ↦ T.indep hs.1
        inter_subset_convexHull := fun hs ht ↦ T.inter_subset_convexHull hs.1 ht.1 }
    have hsp : TP.space = P.space := by
      refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
      · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
        exact hs.2 hxs
      · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace T (hTsp.symm ▸ hPU hx : x ∈ T.space)
        exact mem_space_iff.2
          ⟨s, ⟨hs, hin hV s hs ⟨x, hxs, hx⟩⟩, openFace_subset_convexHull s hxs⟩
    obtain ⟨t, ht, hht, htc⟩ := exists_topFace (isCombinatorialManifoldWithBoundary_of_bijOn hP
      (L := TP) (hT.subset fun s hs ↦ hs.1) (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsp.symm ▸ bijOn_id _⟩) (s := h₀) ⟨hh₀, hh₀C.trans hCP⟩
    obtain ⟨x, hx, hxh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show h₀.card < t.card by omega)
    obtain rfl : insert x h₀ = t := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx hht) (by rw [Finset.card_insert_of_notMem hxh]; omega)
    exact ⟨x, hxh, ht.1, ht.2⟩
  obtain ⟨a, hah, haT, haA⟩ := htop hA hfullA subset_union_left
    (hAA'.symm.subset.trans inter_subset_left)
  obtain ⟨b, hbh, hbT, hbA⟩ := htop hA' hfullA' subset_union_right
    (hAA'.symm.subset.trans inter_subset_right)
  have hab : a ≠ b := fun e ↦ by
    have := hDle _ ⟨haT, fun y hy ↦ hAA'.subset ⟨haA hy, hbA (e ▸ hy)⟩⟩
    rw [Finset.card_insert_of_notMem hah] at this
    omega
  obtain ⟨k, hk, hkimg⟩ := exists_listing hh₀c
  have hrange : ∀ x, Finset.univ.image (Fin.cons x k : Fin (m + 2) → E) = insert x h₀ := fun x ↦ by
    ext y
    simp [Fin.exists_fin_succ, ← hkimg, eq_comm]
  -- the data at a top simplex
  have hTK : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E) := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsubT.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₁.exists_face t ht.1
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  have hT'K : ∀ s ∈ T'.faces, ∃ t ∈ K'.faces, (s : Set F) ⊆ convexHull ℝ (t : Set F) :=
    fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsubT'.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₂.exists_face t ht.1
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  have hinj : InjOn G T.space := hTsp ▸ hG.bijOn.injOn
  have hdata : ∀ x, x ∉ h₀ → insert x h₀ ∈ T.faces →
      T.IsOrderedFace (Fin.cons x k : Fin (m + 2) → E) ∧
      T'.IsOrderedFace (Fin.cons (G x) (G ∘ k) : Fin (m + 2) → F) ∧
      ∃ d d', ω.HasSignedVolume (Fin.cons x k : Fin (m + 2) → E) d ∧
        ω'.HasSignedVolume (Fin.cons (G x) (G ∘ k) : Fin (m + 2) → F) d' ∧ d * d' ≠ 0 ∧
        ∀ w ∈ _root_.stdSimplex ℝ (Fin (m + 2)),
          G (∑ i, w i • (Fin.cons x k : Fin (m + 2) → E) i) =
            ∑ i, w i • G ((Fin.cons x k : Fin (m + 2) → E) i) := by
    intro x hx hxT
    set u : Fin (m + 2) → E := Fin.cons x k
    have hu : T.IsOrderedFace u :=
      ⟨Fin.cons_injective_iff.2 ⟨by rintro ⟨i, rfl⟩; exact hx (hkimg ▸ Finset.mem_image_of_mem k
        (Finset.mem_univ i)), hk⟩, (hrange x).symm ▸ hxT⟩
    have hu' : T'.IsOrderedFace (G ∘ u) := by
      refine ⟨fun i j h ↦ hu.1 (hinj ?_ ?_ h), ?_⟩
      · exact T.convexHull_subset_space hu.2 (subset_convexHull ℝ _ (by simp))
      · exact T.convexHull_subset_space hu.2 (subset_convexHull ℝ _ (by simp))
      · rw [hfaces, ← Finset.image_image]
        exact ⟨_, hu.2, rfl⟩
    obtain ⟨t, ht, htc, htu⟩ := exists_coarse_top hKc (T.indep hu.2)
      (by rw [Finset.card_image_of_injective _ hu.1, Finset.card_fin]) (hTK _ hu.2)
    obtain ⟨t', ht', ht'c, htu'⟩ := exists_coarse_top hK'c (T'.indep hu'.2)
      (by rw [Finset.card_image_of_injective _ hu'.1, Finset.card_fin]) (hT'K _ hu'.2)
    obtain ⟨d, hd⟩ := exists_hasSignedVolume ω ht htc fun i ↦
      htu _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
    obtain ⟨d', hd'⟩ := exists_hasSignedVolume ω' ht' ht'c fun i ↦
      htu' _ (Finset.mem_image_of_mem (G ∘ u) (Finset.mem_univ i))
    obtain ⟨l, hl⟩ := haff _ hu.2
    refine ⟨hu, by rwa [← Fin.comp_cons], d, d', hd, by rwa [← Fin.comp_cons],
      mul_ne_zero (hd.ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hu))
        (hd'.ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hu')), ?_⟩
    exact affineOn_of_eqOn (convex_convexHull ℝ _)
      (fun i ↦ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem u (Finset.mem_univ i))))
      hl
  obtain ⟨hua, hga, d, d', hd, hd', hne, haffa⟩ := hdata a hah haT
  obtain ⟨hub, hgb, e, e', he, he', hne', haffb⟩ := hdata b hbh hbT
  have hhull : ∀ {x : E} {P : Set E}, convexHull ℝ ((insert x h₀ : Finset E) : Set E) ⊆ P →
      convexHull ℝ (Set.range (Fin.cons x k : Fin (m + 2) → E)) ⊆ P := fun {x P} h ↦ by
    refine le_trans (convexHull_mono ?_) h
    rintro _ ⟨i, rfl⟩
    exact hrange x ▸ Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h₁ := (hs.congr hGA₁).mul_pos hε (hhull haA) haffa hd (by rwa [Fin.comp_cons]) hne
  have h₂ := (hs'.congr hGA₂).mul_pos hε' (hhull hbA) haffb he (by rwa [Fin.comp_cons]) hne'
  have h₃ := signedVolume_mul_neg hua hub hab hd he
  have h₄ := signedVolume_mul_neg hga hgb (fun h ↦ hab (hinj
    (T.convexHull_subset_space haT (subset_convexHull ℝ _ (by simp)))
    (T.convexHull_subset_space hbT (subset_convexHull ℝ _ (by simp))) h)) hd' he'
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
    first | rfl | nlinarith [mul_pos_of_neg_of_neg h₃ h₄]

end HandleCalculus
