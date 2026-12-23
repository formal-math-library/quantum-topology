/-
A net with disc faces and its union with another one are related by moves.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Cover
import Canon.Lemmas.DefectTQFT.FRS.Net.FaceCollar

/-!
# The overlay of two decompositions

`DefectTQFT.Net.related_union`: if the faces of the net `T` are discs and `T ∪ T'` is a net, joined
to `T`, whose part off `T` reaches `T` in finitely many points, then `T` and `T ∪ T'` are related
by moves in discs away from the interior marks, if these lie in an open set whose frontier is in
`T` and which `T' \ T` avoids; no common subdivision is used.

The proof covers `T` by small discs; adding a circle is a move in a larger disc, so is adding what
`T'` has inside a disc around one of its crossings with `T`. What is left of `T'` lies in the
faces, one large disc in each of them, whose points on the circles are linked along the edge of
the covering.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An open set that a chart maps onto a round disc off the boundary line. -/
def IsDiscFace (F : Set X) : Prop :=
  ∃ (φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) (c : Plane),
    φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ 1 < c 0 ∧ φ.source = F ∧
      (φ.extend (𝓡∂ 2)).target = ball c 1

/-- The circle of a star's disc together with the star is connected. -/
theorem IsStar.isPreconnected_rim_union {m : ℕ} {T : Set X} {D : Disc X}
    {θ : Fin m → ℝ → ℝ} (h : IsStar T D θ) :
    IsPreconnected (D.rim ∪ T ∩ D.carrier) := by
  obtain ⟨p, hp, hpr⟩ := h.exists_mem_rim
  exact D.isPreconnected_rim.union p hpr hp h.isConnected_inter_carrier.isPreconnected

/-- In a disc where `T` is a star, a connected piece of a larger set through a point of `T` is
linked to the centre. -/
theorem IsStar.linked_centre {m : ℕ} {T G : Set X} {W : Disc X} {θ : Fin m → ℝ → ℝ}
    (h : IsStar T W θ) (hTG : T ⊆ G) {C : Set X} (hC : IsPreconnected C)
    (hCsub : C ⊆ G ∩ W.carrier) {t x : X} (htC : t ∈ C) (ht : t ∈ T) (hxC : x ∈ C) :
    Linked G W W.centrePt x :=
  (hC.union t htC (show t ∈ T ∩ W.carrier from ⟨ht, (hCsub htC).2⟩)
      h.isConnected_inter_carrier.isPreconnected).subset_connectedComponentIn
    (Or.inr ⟨h.centrePt_mem, W.openPart_subset_carrier W.centrePt_mem_openPart⟩)
    (union_subset hCsub (inter_subset_inter_left _ hTG)) (Or.inl hxC)

variable [T2Space X] {M T Z O : Set X}

namespace GenericCover

variable (g : GenericCover M T Z O)

omit [T2Space X] in
/-- Circles added to an anchored set stay anchored. -/
theorem anchored_circles {G : Set X} (hTG : T ⊆ G) (hanch : Anchored G T) (k : ℕ) :
    Anchored (G ∪ circles g.disc k) T := by
  rintro x (hx | hx)
  · obtain ⟨C, hC, hCG, hxC, hCT⟩ := hanch x hx
    exact ⟨C, hC, hCG.trans subset_union_left, hxC, hCT⟩
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    obtain ⟨m, θ, hs⟩ := g.star j
    exact ⟨(g.disc j).rim ∪ T ∩ (g.disc j).carrier, hs.isPreconnected_rim_union,
      union_subset (fun y hy => Or.inr (mem_iUnion₂.2 ⟨j, hj, hy⟩))
        (inter_subset_left.trans (hTG.trans subset_union_left)), Or.inl hxj,
      (g.disc j).centrePt, Or.inr ⟨hs.centrePt_mem,
        (g.disc j).openPart_subset_carrier (g.disc j).centrePt_mem_openPart⟩, hs.centrePt_mem⟩

/-- A large disc around a small one, generic for two given nets. -/
theorem exists_move_disc (hM : M.Finite) {G G' : Set X} (hG : IsNet G) (hG' : IsNet G')
    (i : Fin g.n) :
    ∃ (W : Disc X) (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar T W θ ∧
      (M ∩ W.carrier ⊆ {W.centrePt} ∧ M ∩ W.carrier ⊆ Oᶜ) ∧ CutsCleanly M G W ∧ CutsCleanly M G' W ∧
      ∀ j, ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty →
        (g.disc j).carrier ⊆ W.openPart := by
  set K := ⋃ j ∈ {j | ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty}, (g.disc j).carrier
  have hK : IsCompact K := (Set.toFinite _).isCompact_biUnion fun j _ => (g.disc j).isCompact_carrier
  obtain ⟨a, ha0, haR, ha⟩ := (g.big i).exists_shrink_covering hK
    (iUnion₂_subset fun j hj => g.big_contains i j hj)
  obtain ⟨r, hr, hle, hra, hc, hc'⟩ := hG.exists_radius_pair hG' hM (g.big i) ha0 haR le_rfl
  obtain ⟨m, θ, hs⟩ := g.big_star i
  have hsub : M ∩ ((g.big i).shrink r hr hle).carrier ⊆ {(g.big i).centrePt} := fun x hx =>
    g.big_marks i ⟨hx.1, Disc.carrier_shrink_subset _ _ _ hx.2⟩
  refine ⟨(g.big i).shrink r hr hle, m, θ, hs.shrink hr hle, ⟨hsub, fun x hx => ?_⟩, hc, hc',
    fun j hj => (subset_biUnion_of_mem (u := fun j => (g.disc j).carrier) hj).trans
      (ha r hr hle hra.1)⟩
  rw [mem_singleton_iff.1 (hsub hx)]
  exact g.big_centre i

/-- **Circles are moves.** Adding the circles of a generic cover to `G` are moves, if `G` contains
`T`, is anchored in it, and is joined to the centre inside each small disc. -/
theorem related_circles (hM : M.Finite) (hMO : M \ (𝓡∂ 2).boundary X ⊆ O) {G : Set X}
    (hTG : T ⊆ G) (hMG : M ⊆ G)
    (hanch : Anchored G T) (hnet : ∀ k, IsNet (G ∪ circles g.disc k))
    (hloc : ∀ i, ∀ x ∈ G ∩ (g.disc i).carrier, ∃ C, IsPreconnected C ∧
      C ⊆ G ∩ (g.disc i).carrier ∧ x ∈ C ∧ (g.disc i).centrePt ∈ C) (k : ℕ) (hk : k ≤ g.n) :
    Related M G (G ∪ circles g.disc k) := by
  induction k with
  | zero =>
    have h0 : circles g.disc 0 = ∅ := by simp [circles]
    rw [h0, union_empty]
    exact Relation.EqvGen.refl G
  | succ k ih =>
    refine Relation.EqvGen.trans _ _ _ (ih (Nat.le_of_succ_le hk)) ?_
    set i : Fin g.n := ⟨k, hk⟩ with hi
    set G₀ := G ∪ circles g.disc k with hG₀
    have hsucc : G ∪ circles g.disc (k + 1) = G₀ ∪ (g.disc i).rim := by
      rw [hG₀, union_assoc]
      congr 1
      ext x
      simp only [circles, mem_iUnion, mem_union]
      constructor
      · rintro ⟨j, hj, hx⟩
        rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | h
        · exact Or.inl ⟨j, h, hx⟩
        · obtain rfl : j = i := Fin.ext h
          exact Or.inr hx
      · rintro (⟨j, hj, hx⟩ | hx)
        · exact ⟨j, hj.trans (lt_add_one _), hx⟩
        · exact ⟨i, lt_add_one _, hx⟩
    obtain ⟨W, m, θ, hW, hWM, hc, hc', hcont⟩ :=
      g.exists_move_disc hM (hnet k) (hnet (k + 1)) i
    have hTG₀ : T ⊆ G₀ := hTG.trans subset_union_left
    have hctr : (g.disc i).centrePt ∈ (g.disc i).carrier :=
      (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart
    have hiW : (g.disc i).carrier ⊆ W.openPart := hcont i ⟨_, hctr, hctr⟩
    refine Relation.EqvGen.rel _ _ ⟨W, hsucc ▸ IsMove.of_union (hnet k) (hsucc ▸ hnet (k + 1))
      ((g.disc i).rim_subset_carrier.trans hiW) (g.disc i).isClosed_rim hWM.1
      (hMG.trans subset_union_left) hc
      (fun x hx => (hnet k).exists_linked_rim_of_anchored hTG₀ (g.anchored_circles hTG hanch k) hc
        (Or.inr ⟨m, θ, hW⟩) hx)
      (fun x hx => hsucc ▸ (hnet (k + 1)).exists_linked_rim_of_anchored
        (hTG.trans subset_union_left) (g.anchored_circles hTG hanch (k + 1)) hc'
        (Or.inr ⟨m, θ, hW⟩) (hsucc.symm ▸ hx)) ?_, fun x hx =>
          by_contra fun hb => hWM.2 hx (hMO ⟨hx.1, hb⟩)⟩
    -- what the circle meets is linked to the centre of the large disc
    suffices h : ∀ x ∈ G₀ ∩ (g.disc i).rim, Linked G₀ W W.centrePt x from
      fun x hx y hy => (h x hx).symm.trans (h y hy)
    rintro x ⟨hx, hxi⟩
    obtain ⟨mi, θi, hsi⟩ := g.star i
    rcases hx with hx | hx
    · obtain ⟨C, hC, hCsub, hxC, hcC⟩ := hloc i x ⟨hx, (g.disc i).rim_subset_carrier hxi⟩
      exact hW.linked_centre hTG₀ hC
        (fun y hy => ⟨Or.inl (hCsub hy).1, W.openPart_subset_carrier (hiW (hCsub hy).2)⟩)
        hcC hsi.centrePt_mem hxC
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      obtain ⟨mj, θj, hsj⟩ := g.star j
      have hjW : (g.disc j).carrier ⊆ W.openPart :=
        hcont j ⟨x, (g.disc i).rim_subset_carrier hxi, (g.disc j).rim_subset_carrier hxj⟩
      refine hW.linked_centre hTG₀ hsj.isPreconnected_rim_union ?_
        (t := (g.disc j).centrePt) (Or.inr ⟨hsj.centrePt_mem,
          (g.disc j).openPart_subset_carrier (g.disc j).centrePt_mem_openPart⟩)
        hsj.centrePt_mem (Or.inl hxj)
      rintro y (hy | hy)
      · exact ⟨Or.inr (mem_iUnion₂.2 ⟨j, hj, hy⟩),
          W.openPart_subset_carrier (hjW ((g.disc j).rim_subset_carrier hy))⟩
      · exact ⟨hTG₀ hy.1, W.openPart_subset_carrier (hjW hy.2)⟩

/-- The crossing discs: those centred on `Z`. -/
def stubs (Q : Finset (Fin g.n)) : Set X := ⋃ i ∈ Q, (T ∪ Z) ∩ (g.disc i).carrier

/-- The whole family of circles with the stubs of some crossings is a net. -/
theorem isNet_stubs (hT : IsNet T) (hR : IsNet (T ∪ Z)) (hZ : IsClosed Z) (Q : Finset (Fin g.n))
    (hQ : ∀ i ∈ Q, (g.disc i).centrePt ∈ Z) :
    IsNet (T ∪ circles g.disc g.n ∪ g.stubs Q) := by
  classical
  set K := circles g.disc g.n with hK
  refine (g.net_left g.n).union ((Set.toFinite (Q : Set (Fin g.n))).isClosed_biUnion fun i _ =>
    hR.isClosed.inter (g.disc i).isClosed_carrier) fun x hx => ?_
  obtain ⟨i, hiQ, hxR, hxi⟩ := mem_iUnion₂.1 hx
  rcases (g.disc i).openPart_union_rim.symm ▸ hxi with hxo | hxr
  · -- inside the disc it is the larger net
    refine ((g.net_right g.n).hasStar x (Or.inl hxR)).congr
      ((g.disc i).isOpen_openPart.mem_nhds hxo) (Subset.antisymm ?_ ?_)
    · rintro y ⟨hy | hy, hyo⟩
      · exact ⟨Or.inr (mem_iUnion₂.2 ⟨i, hiQ, hy, (g.disc i).openPart_subset_carrier hyo⟩), hyo⟩
      · exact ⟨Or.inl (Or.inr hy), hyo⟩
    · rintro y ⟨(hy | hy) | hy, hyo⟩
      · exact ⟨Or.inl (Or.inl hy), hyo⟩
      · exact ⟨Or.inr hy, hyo⟩
      · obtain ⟨j, -, hyR, -⟩ := mem_iUnion₂.1 hy
        exact ⟨Or.inl hyR, hyo⟩
  · have hKi : x ∈ K := mem_iUnion₂.2 ⟨i, i.2, hxr⟩
    by_cases hxT : x ∈ T
    · -- on `T` nothing new is near
      have hxZ : x ∉ Z := fun hxZ => by
        have : x = (g.disc i).centrePt := g.only_centre i ⟨⟨hxZ, hxT⟩, hxi⟩
        have h0 := mem_sphere.1 hxr.2
        rw [this, (g.disc i).coord_centrePt, dist_self] at h0
        exact (g.disc i).radius_pos.ne h0
      refine ((g.net_left g.n).hasStar x (Or.inl hxT)).congr (hZ.isOpen_compl.mem_nhds hxZ)
        (Subset.antisymm (fun y hy => ⟨Or.inl hy.1, hy.2⟩) ?_)
      rintro y ⟨hy | hy, hyZ⟩
      · exact ⟨hy, hyZ⟩
      · obtain ⟨j, -, hyR, -⟩ := mem_iUnion₂.1 hy
        exact ⟨Or.inl (hyR.resolve_right hyZ), hyZ⟩
    · -- off `T` it is the circle with the inward ray
      have hxR' : x ∈ (T ∪ Z) ∩ (g.disc i).rim := ⟨hxR, hxr⟩
      obtain ⟨E, θ, hEc, rfl, hs, hout, hin⟩ := (g.cuts_whole i).crossing x hxR'
      obtain ⟨m, η, r₁, hr₁, hr₁E, -, hperp, hη⟩ := exists_star_rim (g.disc i) E hEc hxr
      obtain ⟨r₂, hr₂, hr₂E, hin'⟩ := exists_star_inward hEc hxr hs hout hin
      have h1 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
      have h2 : min r₁ r₂ ≤ E.radius := (min_le_left _ _).trans hr₁E
      obtain ⟨r₃, hr₃, hr₃E, hu⟩ := (hη _ h1 h2 (min_le_left _ _)).exists_union
        (hin' _ h1 h2 (min_le_right _ _)) fun j j' he => hin.ne (by rw [← he]; exact hperp j)
      set U := (T ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin g.n)), (g.disc j).rim ∪
        (if j ∈ Q then (g.disc j).carrier else ∅))ᶜ with hU
      have hxU : U ∈ 𝓝 E.centrePt := by
        refine (IsClosed.union hT.isClosed ((Set.toFinite _).isClosed_biUnion fun j _ =>
          (g.disc j).isClosed_rim.union (by
            split_ifs
            exacts [(g.disc j).isClosed_carrier, isClosed_empty]))).isOpen_compl.mem_nhds ?_
        rintro (h | h)
        · exact hxT h
        · obtain ⟨j, hj, hjr | hjc⟩ := mem_iUnion₂.1 h
          · exact eq_empty_iff_forall_notMem.1 (g.separated i j (Ne.symm hj)) _
              ⟨⟨hxR, hxr⟩, hjr⟩
          · split_ifs at hjc with hjQ
            · exact (g.cross_disjoint i j (Ne.symm hj) (hQ i hiQ) (hQ j hjQ)).notMem_of_mem_left
                hxi hjc
            · exact hjc
      refine ((hu r₃ hr₃ hr₃E le_rfl).hasStar_congr hxU (Subset.antisymm ?_ ?_) :
        HasStar _ E.centrePt)
      · rintro y ⟨hy | hy, hyU⟩
        · exact ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, i.2, hy⟩)), hyU⟩
        · exact ⟨Or.inr (mem_iUnion₂.2 ⟨i, hiQ, hy⟩), hyU⟩
      · rintro y ⟨(hy | hy) | hy, hyU⟩
        · exact absurd (Or.inl hy) hyU
        · obtain ⟨j, -, hyj⟩ := mem_iUnion₂.1 hy
          by_cases hji : j = i
          · exact ⟨Or.inl (hji ▸ hyj), hyU⟩
          · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hji, Or.inl hyj⟩)) hyU
        · obtain ⟨j, hjQ, hyR, hyj⟩ := mem_iUnion₂.1 hy
          by_cases hji : j = i
          · exact ⟨Or.inr ⟨hyR, hji ▸ hyj⟩, hyU⟩
          · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hji, Or.inr (by rwa [if_pos hjQ])⟩)) hyU

omit [T2Space X] in
/-- Circles and stubs are anchored. -/
theorem anchored_stubs (Q : Finset (Fin g.n)) (hQ : ∀ i ∈ Q, (g.disc i).centrePt ∈ Z) :
    Anchored (T ∪ circles g.disc g.n ∪ g.stubs Q) T := by
  rintro x (hx | hx)
  · obtain ⟨C, hC, hCG, hxC, hCT⟩ :=
      g.anchored_circles subset_rfl (anchored_self T) g.n x hx
    exact ⟨C, hC, hCG.trans subset_union_left, hxC, hCT⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨m, θ, hs⟩ := g.star_cross i (hQ i hi)
    obtain ⟨mi, θi, hsi⟩ := g.star i
    exact ⟨(T ∪ Z) ∩ (g.disc i).carrier, hs.isConnected_inter_carrier.isPreconnected,
      fun y hy => Or.inr (mem_iUnion₂.2 ⟨i, hi, hy⟩), hxi, (g.disc i).centrePt,
      ⟨Or.inl hsi.centrePt_mem,
        (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart⟩, hsi.centrePt_mem⟩

/-- **Stubs are moves.** -/
theorem related_stubs (hM : M.Finite) (hMO : M \ (𝓡∂ 2).boundary X ⊆ O) (hT : IsNet T)
    (hR : IsNet (T ∪ Z)) (hZ : IsClosed Z) (hMT : M ⊆ T) (Q : Finset (Fin g.n)) (hQ : ∀ i ∈ Q, (g.disc i).centrePt ∈ Z) :
    Related M (T ∪ circles g.disc g.n) (T ∪ circles g.disc g.n ∪ g.stubs Q) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    rw [show g.stubs ∅ = ∅ by simp [stubs], union_empty]
    exact Relation.EqvGen.refl _
  | insert i Q hiQ ih =>
    have hQ' : ∀ j ∈ Q, (g.disc j).centrePt ∈ Z := fun j hj => hQ j (Finset.mem_insert_of_mem hj)
    have hiZ := hQ i (Finset.mem_insert_self i Q)
    refine Relation.EqvGen.trans _ _ _ (ih hQ') ?_
    set K := circles g.disc g.n
    set G := T ∪ K ∪ g.stubs Q with hG
    set A := (T ∪ Z) ∩ (g.disc i).carrier with hA
    have hsucc : T ∪ K ∪ g.stubs (insert i Q) = G ∪ A := by
      rw [hG, union_assoc (T ∪ K), hA, stubs, stubs, Finset.set_biUnion_insert, union_comm
        ((T ∪ Z) ∩ (g.disc i).carrier)]
    have hn' := g.isNet_stubs hT hR hZ (insert i Q) hQ
    obtain ⟨W, m, θ, hW, hWM, hc, hc', hcont⟩ :=
      g.exists_move_disc hM (g.isNet_stubs hT hR hZ Q hQ') hn' i
    have hTG : T ⊆ G := subset_union_left.trans subset_union_left
    have hctr : (g.disc i).centrePt ∈ (g.disc i).carrier :=
      (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart
    have hiW : (g.disc i).carrier ⊆ W.openPart := hcont i ⟨_, hctr, hctr⟩
    refine Relation.EqvGen.rel _ _ ⟨W, hsucc ▸ IsMove.of_union (g.isNet_stubs hT hR hZ Q hQ')
      (hsucc ▸ hn') (inter_subset_right.trans hiW)
      (hR.isClosed.inter (g.disc i).isClosed_carrier) hWM.1 (hMT.trans hTG) hc
      (fun x hx => (g.isNet_stubs hT hR hZ Q hQ').exists_linked_rim_of_anchored hTG
        (g.anchored_stubs Q hQ') hc (Or.inr ⟨m, θ, hW⟩) hx)
      (fun x hx => hsucc ▸ hn'.exists_linked_rim_of_anchored
        (subset_union_left.trans subset_union_left) (g.anchored_stubs _ hQ) hc'
        (Or.inr ⟨m, θ, hW⟩) (hsucc.symm ▸ hx)) ?_, fun x hx =>
          by_contra fun hb => hWM.2 hx (hMO ⟨hx.1, hb⟩)⟩
    suffices h : ∀ x ∈ G ∩ A, Linked G W W.centrePt x from
      fun x hx y hy => (h x hx).symm.trans (h y hy)
    rintro x ⟨hx, hxA⟩
    have hxW : x ∈ W.carrier := W.openPart_subset_carrier (hiW hxA.2)
    rcases hx with (hx | hx) | hx
    · exact hW.linked_centre hTG isPreconnected_singleton
        (singleton_subset_iff.2 ⟨hTG hx, hxW⟩) rfl hx rfl
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      obtain ⟨mj, θj, hsj⟩ := g.star j
      have hjW : (g.disc j).carrier ⊆ W.openPart :=
        hcont j ⟨x, hxA.2, (g.disc j).rim_subset_carrier hxj⟩
      refine hW.linked_centre hTG hsj.isPreconnected_rim_union ?_
        (t := (g.disc j).centrePt) (Or.inr ⟨hsj.centrePt_mem,
          (g.disc j).openPart_subset_carrier (g.disc j).centrePt_mem_openPart⟩)
        hsj.centrePt_mem (Or.inl hxj)
      rintro y (hy | hy)
      · exact ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, hy⟩)),
          W.openPart_subset_carrier (hjW ((g.disc j).rim_subset_carrier hy))⟩
      · exact ⟨hTG hy.1, W.openPart_subset_carrier (hjW hy.2)⟩
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      exact absurd hxA.2 ((g.cross_disjoint j i (fun h => hiQ (h ▸ hj)) (hQ' j hj)
        hiZ).notMem_of_mem_left hxj.2)

/-- A closed set next to the covering, joined to it, is added face by face. -/
theorem related_faces [CompactSpace X] (hM : M.Finite) (hT : IsNet T) (hMT : M ⊆ T)
    (hfaces : ∀ x ∉ T, IsDiscFace (connectedComponentIn Tᶜ x)) (hO : IsOpen O)
    (hOT : frontier O ⊆ T) {L E : Set X} (hEO : Disjoint E O) (hL : IsNet L)
    (hLE : IsNet (L ∪ E)) (hEc : IsClosed E) (hET : Disjoint E T) (hTL : T ⊆ L)
    (hKL : circles g.disc g.n ⊆ L)
    (hLU : L ⊆ T ∪ (⋃ i, (g.disc i).openPart) ∪ circles g.disc g.n)
    (hEU : Disjoint E (⋃ i, (g.disc i).openPart)) (hanch : Anchored L T)
    (hanch' : Anchored (L ∪ E) T) : Related M L (L ∪ E) := by
  classical
  have hface : ∀ x ∉ T, IsOpen (connectedComponentIn Tᶜ x) ∧
      closure (connectedComponentIn Tᶜ x) ⊆ connectedComponentIn Tᶜ x ∪ T := by
    intro x hx
    obtain ⟨φ, c, -, -, hs, -⟩ := hfaces x hx
    refine ⟨hs ▸ φ.open_source, fun y hy => ?_⟩
    by_cases hyT : y ∈ T
    · exact Or.inr hyT
    · obtain ⟨ψ, d, -, -, hs', -⟩ := hfaces y hyT
      obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.1 hy _ (hs' ▸ ψ.open_source)
        (mem_connectedComponentIn hyT)
      rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
      exact Or.inl (mem_connectedComponentIn hyT)
  obtain ⟨S, hS⟩ := hEc.isCompact.elim_finite_subcover
    (fun x : E => connectedComponentIn Tᶜ (x : X))
    (fun x => (hface x (hET.notMem_of_mem_left x.2)).1)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn (hET.notMem_of_mem_left hy)⟩
  set 𝔉 := S.image fun x : E => connectedComponentIn Tᶜ (x : X) with h𝔉
  suffices h : ∀ Q ⊆ 𝔉, Related M L (L ∪ E ∩ ⋃₀ (Q : Set (Set X))) by
    have := h 𝔉 subset_rfl
    rwa [inter_eq_self_of_subset_left (fun y hy => by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hS hy)
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), hyx⟩)] at this
  intro Q hQ
  induction Q using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, sUnion_empty, inter_empty, union_empty]
    exact Relation.EqvGen.refl L
  | insert F Q hFQ ih =>
    refine Relation.EqvGen.trans _ _ _ (ih fun s hs => hQ (Finset.mem_insert_of_mem hs)) ?_
    obtain ⟨⟨x₀, hx₀⟩, -, hFeq⟩ := Finset.mem_image.1 (hQ (Finset.mem_insert_self F Q))
    have hx₀T : x₀ ∉ T := hET.notMem_of_mem_left hx₀
    obtain ⟨φ, c, hφ, hc, hsrc, himg⟩ := hfaces x₀ hx₀T
    rw [hFeq] at hsrc
    have hFT : Disjoint φ.source T := by
      rw [hsrc, ← hFeq]
      exact disjoint_left.2 fun y hy hyT => connectedComponentIn_subset _ _ hy hyT
    have hFcl : closure φ.source ⊆ φ.source ∪ T := by
      rw [hsrc, ← hFeq]; exact (hface x₀ hx₀T).2
    have hother : ∀ s ∈ Q, Disjoint s F := by
      intro s hs
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.1 (hQ (Finset.mem_insert_of_mem hs))
      refine disjoint_left.2 fun y hy hy' => hFQ ?_
      rw [← hFeq] at hy'
      rw [← hFeq, connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact hs
    have hclosedpart : ∀ s ∈ 𝔉, IsClosed (E ∩ s) := by
      intro s hs
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.1 hs
      have heq : E ∩ connectedComponentIn Tᶜ x = E ∩ closure (connectedComponentIn Tᶜ x) :=
        Subset.antisymm (inter_subset_inter_right _ subset_closure) fun y hy => ⟨hy.1,
          ((hface x (hET.notMem_of_mem_left hx)).2 hy.2).resolve_right
            (hET.notMem_of_mem_left hy.1)⟩
      rw [heq]
      exact hEc.inter isClosed_closure
    set G := L ∪ E ∩ ⋃₀ (Q : Set (Set X)) with hG
    set A := E ∩ φ.source with hA
    have hsucc : L ∪ E ∩ ⋃₀ ((insert F Q : Finset (Set X)) : Set (Set X)) = G ∪ A := by
      rw [hG, hA, hsrc, Finset.coe_insert, sUnion_insert, inter_union_distrib_left,
        union_comm (E ∩ F), union_assoc]
    have hnetP : ∀ P ⊆ 𝔉, IsNet (L ∪ E ∩ ⋃₀ (P : Set (Set X))) := by
      intro P hP
      refine hL.union ?_ fun x hx => ?_
      · rw [sUnion_eq_biUnion, inter_iUnion₂]
        exact P.finite_toSet.isClosed_biUnion fun s hs => hclosedpart s (hP hs)
      · obtain ⟨s, hsP, hxs⟩ := hx.2
        obtain ⟨⟨x', hx'⟩, -, rfl⟩ := Finset.mem_image.1 (hP hsP)
        refine (hLE.hasStar x (Or.inr hx.1)).congr
          ((hface x' (hET.notMem_of_mem_left hx')).1.mem_nhds hxs) ?_
        refine Subset.antisymm ?_ fun y hy => ⟨hy.1.imp id fun h => h.1, hy.2⟩
        rintro y ⟨hy | hy, hys⟩
        exacts [⟨Or.inl hy, hys⟩, ⟨Or.inr ⟨hy, _, hsP, hys⟩, hys⟩]
    have hGn : IsNet G := hnetP Q fun s hs => hQ (Finset.mem_insert_of_mem hs)
    have hGAn : IsNet (G ∪ A) := hsucc ▸ hnetP _ hQ
    have hGF : ∀ y ∈ φ.source, y ∈ G ↔ y ∈ L := by
      refine fun y hy => ⟨fun h => h.resolve_right fun hEQ => ?_, Or.inl⟩
      obtain ⟨s, hs, hys⟩ := hEQ.2
      exact (hother s hs).notMem_of_mem_left hys (hsrc ▸ hy)
    have hGAF : ∀ y ∈ φ.source, y ∈ G ∪ A ↔ y ∈ L ∪ E := fun y hy =>
      ⟨fun h => h.elim (fun h => Or.inl ((hGF y hy).1 h)) fun h => Or.inr h.1,
        fun h => h.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr ⟨h, hy⟩⟩
    -- a face meeting the set stays outside `O`
    have hsrcO : Disjoint φ.source O := by
      rw [hsrc, ← hFeq]
      refine disjoint_left.2 fun y hy => ?_
      have hsub : connectedComponentIn Tᶜ x₀ ⊆ O ∪ (closure O)ᶜ := fun z hz => by
        by_cases hzc : z ∈ closure O
        · refine Or.inl (by_contra fun hzO => connectedComponentIn_subset _ _ hz (hOT ?_))
          rw [hO.frontier_eq]
          exact ⟨hzc, hzO⟩
        · exact Or.inr hzc
      have hx₀O : x₀ ∉ closure O := fun h =>
        (hsub (mem_connectedComponentIn hx₀T)).elim (hEO.notMem_of_mem_left hx₀) fun h' => h' h
      exact fun hyO => isPreconnected_connectedComponentIn.subset_right_of_subset_union hO
        isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) hsub
        ⟨x₀, mem_connectedComponentIn hx₀T, hx₀O⟩ hy (subset_closure hyO)
    have hcov : T ∩ closure φ.source ⊆ ⋃ i, (g.disc i).openPart := fun y hy => g.cover ⟨hy.1,
      (hsrcO.closure_left hO).notMem_of_mem_left hy.2⟩
    -- the points on the circles are linked along the edge of the covering
    obtain ⟨Ze, hZe, hZesub, hedge⟩ :=
      exists_preconnected_edge hT g.disc g.star hcov hφ hc himg hFT hFcl
    have hAc : IsClosed A := by rw [hA, hsrc]; exact hclosedpart F (hQ (Finset.mem_insert_self F Q))
    have hcircU : circles g.disc g.n ⊆ closure (⋃ i, (g.disc i).openPart) := by
      intro y hy
      obtain ⟨j, -, hyj⟩ := mem_iUnion₂.1 hy
      exact closure_mono (subset_iUnion (fun i => (g.disc i).openPart) j)
        ((g.disc j).rim_subset_closure hyj)
    have hLA : L ∩ A ⊆ Ze := fun y hy => hedge
      ⟨⟨((hLU hy.1).elim (fun h => h.elim
          (fun h => absurd h (hFT.notMem_of_mem_left hy.2.2)) fun h => subset_closure h)
          fun h => hcircU h), hy.2.2⟩, hEU.notMem_of_mem_left hy.2.1⟩
    obtain ⟨r₁, hr₁, hr₁0, hlink⟩ := hL.exists_linked_exhaust hφ hc himg hZe
      (fun y hy => ⟨hKL (by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hZesub hy).1
        exact mem_iUnion₂.2 ⟨j, j.2, hj⟩), (hZesub hy).2⟩)
      (hL.isClosed.inter hAc).isCompact hLA
    obtain ⟨r₂, hr₂, hr₂0, hin⟩ :=
      exists_subset_faceDisc hφ hc himg hAc.isCompact inter_subset_right
    obtain ⟨b, hb0, hb1⟩ := exists_between (max_lt hr₁ hr₂)
    have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨(lt_max_of_lt_left hr₁0).trans hb0, hb1⟩
    obtain ⟨r, hr0, hrb, hr, hc1, hc2⟩ := hL.exists_radius_pair hLE hM
      (faceDisc hφ hc himg b hbI) (le_max_of_le_left hr₁0.le) hb0 le_rfl
    have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr.2.trans hb1⟩
    set D := faceDisc hφ hc himg r hrI
    have hc1' : CutsCleanly M L D := hc1
    have hc2' : CutsCleanly M (L ∪ E) D := hc2
    have hDF : D.carrier ⊆ φ.source := fun y hy => hy.1
    have hrimF : D.rim ⊆ φ.source := fun y hy => hy.1
    have hcG : CutsCleanly M G D := hc1'.congr φ.open_source hrimF
      (Set.ext fun y => ⟨fun h => ⟨(hGF y h.2).2 h.1, h.2⟩, fun h => ⟨(hGF y h.2).1 h.1, h.2⟩⟩)
    have hTD : Disjoint T D.openPart := hFT.symm.mono_right fun y hy => hy.1
    have hcar : G ∩ D.carrier = L ∩ D.carrier := Set.ext fun y =>
      ⟨fun h => ⟨(hGF y (hDF h.2)).1 h.1, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    have hcar' : (G ∪ A) ∩ D.carrier = (L ∪ E) ∩ D.carrier := Set.ext fun y =>
      ⟨fun h => ⟨(hGAF y (hDF h.2)).1 h.1, h.2⟩, fun h => ⟨(hGAF y (hDF h.2)).2 h.1, h.2⟩⟩
    refine Relation.EqvGen.rel _ _ ⟨D, ⟨hsucc ▸ IsMove.of_union hGn hGAn
      (hin r hrI ((le_max_right _ _).trans_lt hr.1)) hAc ?_ (hMT.trans (hTL.trans subset_union_left))
      hcG (fun x hx => ?_) (fun x hx => ?_) fun x hx y hy => ?_,
      fun y hy => absurd (hMT hy.1) (hFT.notMem_of_mem_left (hDF hy.2))⟩⟩
    · exact fun y hy => absurd (hMT hy.1) (hFT.notMem_of_mem_left (hDF hy.2))
    · obtain ⟨p, hp, hxp⟩ := hL.exists_linked_rim_of_anchored hTL hanch hc1' (Or.inl hTD)
        (hcar ▸ hx)
      exact ⟨p, ⟨Or.inl hp.1, hp.2⟩, hxp.mono subset_union_left⟩
    · obtain ⟨p, hp, hxp⟩ := hLE.exists_linked_rim_of_anchored
        (hTL.trans subset_union_left) hanch' hc2' (Or.inl hTD) (hcar' ▸ hx)
      refine ⟨p, ⟨(hGAF p (hrimF hp.2)).2 hp.1, hp.2⟩, ?_⟩
      rw [Linked, hcar']
      exact hxp
    · exact (hlink r hrI ((le_max_left _ _).trans_lt hr.1) x
        ⟨(hGF x hx.2.2).1 hx.1, hx.2⟩ y ⟨(hGF y hy.2.2).1 hy.1, hy.2⟩).mono subset_union_left

end GenericCover

variable [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X]

/-- **The overlay.** A net whose faces are discs is related by moves to its union with another
one, when the union is a net joined to it, the part off it reaches it in finitely many points,
it holds the marks and the frontier of an open set around the interior marks, and the part off it
stays outside that set. -/
theorem related_union {M T T' O : Set X} (hM : M.Finite) (hT : IsNet T) (hR : IsNet (T ∪ T'))
    (hMT : M ⊆ T) (hfin : (closure (T' \ T) ∩ T).Finite)
    (hfaces : ∀ x ∉ T, IsDiscFace (connectedComponentIn Tᶜ x))
    (hanch : Anchored (T ∪ T') T) (hO : IsOpen O) (hOT : frontier O ⊆ T)
    (hMO : M \ (𝓡∂ 2).boundary X ⊆ O) (hT'O : Disjoint (T' \ T) O) :
    Related M T (T ∪ T') := by
  classical
  set Z := closure (T' \ T) with hZdef
  have hTZ : T ∪ T' = T ∪ Z := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset subset_union_left
      (closure_minimal (sdiff_subset.trans subset_union_right) hR.isClosed))
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    · exact Or.inr (subset_closure ⟨hx.resolve_left hxT, hxT⟩)
  rw [hTZ] at hR hanch ⊢
  have hZ : IsClosed Z := isClosed_closure
  have hZO : Disjoint Z O := hT'O.closure_left hO
  obtain ⟨g⟩ := exists_genericCover hM hT hR hZ hfin hO hZO
  set K := circles g.disc g.n with hK
  set U := ⋃ i, (g.disc i).openPart with hU
  set Q := Finset.univ.filter fun i => (g.disc i).centrePt ∈ Z with hQdef
  have hQ : ∀ i ∈ Q, (g.disc i).centrePt ∈ Z := fun i hi => (Finset.mem_filter.1 hi).2
  set L := T ∪ K ∪ g.stubs Q with hL
  -- the circles
  have hlocT : ∀ i, ∀ x ∈ T ∩ (g.disc i).carrier, ∃ C, IsPreconnected C ∧
      C ⊆ T ∩ (g.disc i).carrier ∧ x ∈ C ∧ (g.disc i).centrePt ∈ C := fun i x hx => by
    obtain ⟨m, θ, hs⟩ := g.star i
    exact ⟨_, hs.isConnected_inter_carrier.isPreconnected, subset_rfl, hx, hs.centrePt_mem,
      (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart⟩
  have hlocR : ∀ i, ∀ x ∈ (T ∪ Z) ∩ (g.disc i).carrier, ∃ C, IsPreconnected C ∧
      C ⊆ (T ∪ Z) ∩ (g.disc i).carrier ∧ x ∈ C ∧ (g.disc i).centrePt ∈ C := fun i x hx => by
    by_cases hiZ : (g.disc i).centrePt ∈ Z
    · obtain ⟨m, θ, hs⟩ := g.star_cross i hiZ
      exact ⟨_, hs.isConnected_inter_carrier.isPreconnected, subset_rfl, hx, hs.centrePt_mem,
        (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart⟩
    · obtain ⟨C, hC, hCsub, hxC, hcC⟩ := hlocT i x
        ⟨hx.1.resolve_right ((g.avoid i hiZ).notMem_of_mem_left hx.2), hx.2⟩
      exact ⟨C, hC, hCsub.trans (inter_subset_inter_left _ subset_union_left), hxC, hcC⟩
  have h1 : Related M T (T ∪ K) :=
    g.related_circles hM hMO subset_rfl hMT (anchored_self T) g.net_left hlocT g.n le_rfl
  have h4 : Related M (T ∪ Z) (T ∪ Z ∪ K) :=
    g.related_circles hM hMO subset_union_left (hMT.trans subset_union_left) hanch g.net_right hlocR
      g.n le_rfl
  have h2 : Related M (T ∪ K) L := g.related_stubs hM hMO hT hR hZ hMT Q hQ
  -- the rest lies in the faces
  have hLE : L ∪ Z \ U = T ∪ Z ∪ K := by
    refine Subset.antisymm ?_ ?_
    · rintro x (((hx | hx) | hx) | hx)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
      · obtain ⟨i, -, hxR, -⟩ := mem_iUnion₂.1 hx
        exact Or.inl hxR
      · exact Or.inl (Or.inr hx.1)
    · rintro x ((hx | hx) | hx)
      · exact Or.inl (Or.inl (Or.inl hx))
      · by_cases hxU : x ∈ U
        · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
          have hiZ : (g.disc i).centrePt ∈ Z := by_contra fun h =>
            (g.avoid i h).notMem_of_mem_left ((g.disc i).openPart_subset_carrier hxi) hx
          exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hiZ⟩,
            Or.inr hx, (g.disc i).openPart_subset_carrier hxi⟩))
        · exact Or.inr ⟨hx, hxU⟩
      · exact Or.inl (Or.inl (Or.inr hx))
  have h3 : Related M L (T ∪ Z ∪ K) := by
    rw [← hLE]
    refine g.related_faces hM hT hMT hfaces hO hOT (hZO.mono_left sdiff_subset)
      (g.isNet_stubs hT hR hZ Q hQ) (hLE ▸ g.net_right g.n)
      (hZ.sdiff (isOpen_iUnion fun i => (g.disc i).isOpen_openPart))
      (disjoint_left.2 fun x hx hxT => hx.2 (g.cover ⟨hxT, hZO.notMem_of_mem_left hx.1⟩))
      (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
      ?_ (disjoint_left.2 fun x hx hxU => hx.2 hxU) (g.anchored_stubs Q hQ)
      (hLE ▸ g.anchored_circles subset_union_left hanch g.n)
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
    · obtain ⟨i, -, -, hxi⟩ := mem_iUnion₂.1 hx
      rcases (g.disc i).openPart_union_rim.symm ▸ hxi with h | h
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩))
      · exact Or.inr (mem_iUnion₂.2 ⟨i, i.2, h⟩)
  exact ((h1.trans _ _ _ h2).trans _ _ _ h3).trans _ _ _ (h4.symm _ _)

end

end DefectTQFT.Net
