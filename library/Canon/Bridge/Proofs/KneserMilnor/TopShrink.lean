/-
Other coordinates for a connected sum of topological three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopGlue
import Canon.Lemmas.TopManifold.Double

/-!
# Shrinking the balls of a connected sum

A connected sum does not change when both summands are pushed off their centres: the new pieces
overlap in a thin shell, and the coordinates of the new overlap lie in a small ball of the old
ones.  With the disc moves this puts the balls of a second sum where one wishes.

* `KneserMilnor.IsSumBy`: the clauses of a connected sum for given coordinates and maps.
* `KneserMilnor.connectedSpace_of_isSumBy`, `KneserMilnor.connectedSpace_left_of_isSumBy`.
* `KneserMilnor.IsSumBy.exists_shrink`, `KneserMilnor.IsSumBy.scale`.
* `KneserMilnor.isPreconnected_manifoldInterior`.
* `KneserMilnor.IsSumBy.moveTo`: the centre of the first ball moved to a given point.
-/

open Set Filter Topology TopManifold Metric Function

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The clauses of a connected sum `A # B = P`, for given coordinates and maps. -/
structure IsSumBy {A B P : OrientedManifold.{u} 3} (i₁ : E3 → A.carrier) (i₂ : E3 → B.carrier)
    (j₁ : A.carrier → P.carrier) (j₂ : B.carrier → P.carrier) : Prop where
  chart₁ : IsOpenEmbedding i₁
  chart₂ : IsOpenEmbedding i₂
  piece₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁)
  piece₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂)
  preserves₁ : A.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ
  preserves₂ : B.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  meet : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)
  glue : ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))

variable {A B P : OrientedManifold.{u} 3} {i₁ : E3 → A.carrier} {i₂ : E3 → B.carrier}
  {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}

/-- A connected sum has coordinates and maps with the clauses. -/
theorem exists_isSumBy (h : TopManifold.IsConnectedSum A B P) :
    ∃ (i₁ : E3 → A.carrier) (i₂ : E3 → B.carrier) (j₁ : A.carrier → P.carrier)
      (j₂ : B.carrier → P.carrier), IsSumBy i₁ i₂ j₁ j₂ :=
  let ⟨i₁, i₂, j₁, j₂, a, b, c, d, e, f, g, h, k⟩ := h
  ⟨i₁, i₂, j₁, j₂, ⟨a, b, c, d, e, f, g, h, k⟩⟩

/-- The inversion of a nonzero vector is nonzero. -/
theorem inversion_ne_zero {x : E3} (hx : x ≠ 0) : EuclideanGeometry.inversion 0 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center] using hx

/-- The norm of an inverted vector. -/
theorem norm_inversion (x : E3) : ‖EuclideanGeometry.inversion 0 1 x‖ = 1 / ‖x‖ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : E3) x 1
  simpa using h

/-- The inversion as a multiple of the vector. -/
theorem inversion_eq_smul (x : E3) :
    EuclideanGeometry.inversion 0 1 x = (1 / ‖x‖) ^ 2 • x := by
  simp [EuclideanGeometry.inversion_def]

namespace IsSumBy

/-- The clauses give a connected sum. -/
theorem isConnectedSum (h : IsSumBy i₁ i₂ j₁ j₂) : TopManifold.IsConnectedSum A B P :=
  ⟨i₁, i₂, j₁, j₂, h.chart₁, h.chart₂, h.piece₁, h.piece₂, h.preserves₁, h.preserves₂, h.cover,
    h.meet, h.glue⟩

/-- The overlap is the same seen from either side. -/
theorem image_overlap (h : IsSumBy i₁ i₂ j₁ j₂) :
    j₁ '' (i₁ '' {0}ᶜ) = j₂ '' (i₂ '' {0}ᶜ) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, inversion_ne_zero hx, rfl⟩, (h.glue x hx).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, inversion_ne_zero hx, rfl⟩, ?_⟩
    rw [h.glue _ (inversion_ne_zero hx), EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- The clauses are symmetric. -/
theorem swap (h : IsSumBy i₁ i₂ j₁ j₂) : IsSumBy i₂ i₁ j₂ j₁ where
  chart₁ := h.chart₂
  chart₂ := h.chart₁
  piece₁ := h.piece₂
  piece₂ := h.piece₁
  preserves₁ := h.preserves₂
  preserves₂ := h.preserves₁
  cover := union_comm _ _ ▸ h.cover
  meet := by rw [inter_comm, h.meet, h.image_overlap]
  glue x hx := by
    rw [h.glue _ (inversion_ne_zero hx), EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- The first map is injective off the centre. -/
theorem injOn₁ (h : IsSumBy i₁ i₂ j₁ j₂) : InjOn j₁ {i₁ 0}ᶜ := fun a ha b hb hab =>
  congrArg Subtype.val (h.piece₁.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)

/-- The second map is injective off the centre. -/
theorem injOn₂ (h : IsSumBy i₁ i₂ j₁ j₂) : InjOn j₂ {i₂ 0}ᶜ :=
  h.swap.injOn₁

/-- Points of the two pieces which agree come from the overlap. -/
theorem exists_of_eq (h : IsSumBy i₁ i₂ j₁ j₂) {a : A.carrier} {b : B.carrier} (ha : a ≠ i₁ 0)
    (hb : b ≠ i₂ 0) (hab : j₁ a = j₂ b) :
    ∃ x : E3, x ≠ 0 ∧ a = i₁ x ∧ b = i₂ (EuclideanGeometry.inversion 0 1 x) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := h.meet.subset
    ⟨mem_image_of_mem j₁ ha, hab ▸ mem_image_of_mem j₂ hb⟩
  refine ⟨x, hx, (h.injOn₁ (fun e => hx (h.chart₁.injective e)) ha hxa).symm,
    h.injOn₂ hb (fun e => inversion_ne_zero hx (h.chart₂.injective e)) ?_⟩
  rw [← h.glue x hx, hxa, hab]

/-- The preservation of orientations, point by point. -/
theorem carries₁ (h : IsSumBy i₁ i₂ j₁ j₂) {a : A.carrier} (ha : a ≠ i₁ 0)
    (hai : a ∈ manifoldInterior 3 A.carrier) :
    Carries (localClass A.orientation) (localClass P.orientation) j₁ a :=
  have := A.isTopologicalManifold.t2Space
  (preservesOn_iff A.isTopologicalManifold P.isTopologicalManifold isOpen_compl_singleton
    h.piece₁).1 h.preserves₁ a ha hai

/-- The preservation of orientations by the second map, point by point. -/
theorem carries₂ (h : IsSumBy i₁ i₂ j₁ j₂) {b : B.carrier} (hb : b ≠ i₂ 0)
    (hbi : b ∈ manifoldInterior 3 B.carrier) :
    Carries (localClass B.orientation) (localClass P.orientation) j₂ b :=
  h.swap.carries₁ hb hbi

end IsSumBy

section Connected

/-- In a connected space coordinates keep the complement of their centre connected. -/
theorem isPreconnected_compl_center {X : Type*} [TopologicalSpace X] [T1Space X]
    [PreconnectedSpace X] {i : E3 → X} (hi : IsOpenEmbedding i) :
    IsPreconnected ({i 0}ᶜ : Set X) := by
  have hP : IsPreconnected (i '' {0}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected.image _
      hi.continuous.continuousOn
  have hsub : i '' {0}ᶜ ⊆ ({i 0}ᶜ : Set X) := fun _ ⟨x, hx, hxe⟩ h =>
    hx (hi.injective (hxe.trans h))
  have hO : IsOpen ({i 0}ᶜ : Set X) := isOpen_compl_singleton
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  -- the part of the cover which contains the punctured coordinates
  have main : ∀ u v : Set X, IsOpen u → IsOpen v → {i 0}ᶜ ⊆ u ∪ v → {i 0}ᶜ ∩ (u ∩ v) = ∅ →
      i '' {0}ᶜ ⊆ u → {i 0}ᶜ ⊆ u := by
    intro u v hu hv huv hd hPu
    have hd' : Disjoint ((u ∩ {i 0}ᶜ) ∪ range i) (v ∩ {i 0}ᶜ) := by
      refine disjoint_left.2 ?_
      rintro y (⟨hyu, hy⟩ | ⟨x, rfl⟩) ⟨hyv, hy'⟩
      · exact (eq_empty_iff_forall_notMem.1 hd) y ⟨hy, hyu, hyv⟩
      · exact (eq_empty_iff_forall_notMem.1 hd) (i x)
          ⟨hy', hPu ⟨x, fun e => hy' (by rw [show x = 0 from e]; rfl), rfl⟩, hyv⟩
    have hall : univ ⊆ ((u ∩ {i 0}ᶜ) ∪ range i) ∪ (v ∩ {i 0}ᶜ) := fun y _ => by
      by_cases hy : y = i 0
      · exact .inl (.inr ⟨0, hy.symm⟩)
      · rcases huv hy with h | h
        exacts [.inl (.inl ⟨h, hy⟩), .inr ⟨h, hy⟩]
    rcases isPreconnected_univ.subset_or_subset ((hu.inter hO).union hi.isOpen_range)
      (hv.inter hO) hd' hall with h | h
    · intro y hy
      rcases h (mem_univ y) with h' | ⟨x, rfl⟩
      · exact h'.1
      · exact hPu ⟨x, fun e => hy (by rw [show x = 0 from e]; rfl), rfl⟩
    · exact absurd (h (mem_univ (i 0))).2 fun e => e rfl
  rcases isPreconnected_iff_subset_of_disjoint.1 hP u v hu hv (hsub.trans huv)
    (subset_eq_empty (inter_subset_inter_left _ hsub) hd) with h | h
  · exact .inl (main u v hu hv huv hd h)
  · exact .inr (main v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h)

/-- **A sum of connected manifolds is connected.** -/
theorem connectedSpace_of_isSumBy (h : IsSumBy i₁ i₂ j₁ j₂) [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] : ConnectedSpace P.carrier := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  obtain ⟨x, hx⟩ := exists_ne (0 : E3)
  have h₁ : IsPreconnected (j₁ '' {i₁ 0}ᶜ) := (isPreconnected_compl_center h.chart₁).image _
    (continuousOn_iff_continuous_domRestrict.2 h.piece₁.continuous)
  have h₂ : IsPreconnected (j₂ '' {i₂ 0}ᶜ) := (isPreconnected_compl_center h.chart₂).image _
    (continuousOn_iff_continuous_domRestrict.2 h.piece₂.continuous)
  have hm : j₁ (i₁ x) ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
    h.meet.symm.subset ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact { toPreconnectedSpace := ⟨h.cover ▸ h₁.union _ hm.1 hm.2 h₂⟩, toNonempty := ⟨j₁ (i₁ x)⟩ }

/-- **The summands of a connected sum are connected.** -/
theorem connectedSpace_left_of_isSumBy (h : IsSumBy i₁ i₂ j₁ j₂) [ConnectedSpace P.carrier] :
    ConnectedSpace A.carrier := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have key : ∀ s : Set A.carrier, IsClopen s → i₁ 0 ∉ s → s = ∅ := by
    intro s hs h0
    have hsi : ∀ x, i₁ x ∉ s := fun x hx => h0
      ((isPreconnected_range h.chart₁.continuous).subset_isClopen
      hs ⟨_, mem_range_self x, hx⟩ (mem_range_self 0))
    have hsub : s ⊆ {i₁ 0}ᶜ := fun a ha e => h0 (e ▸ ha)
    have open₁ : ∀ t : Set A.carrier, IsOpen t → t ⊆ {i₁ 0}ᶜ → IsOpen (j₁ '' t) := by
      intro t ht hts
      have := h.piece₁.isOpenMap _ (ht.preimage continuous_subtype_val)
      convert this using 1
      ext z
      exact ⟨fun ⟨a, ha, e⟩ => ⟨⟨a, hts ha⟩, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e⟩⟩
    have hO₂ : IsOpen (j₂ '' {i₂ 0}ᶜ) := range_domRestrict j₂ _ ▸ h.piece₂.isOpen_range
    have hcompl : (j₁ '' s)ᶜ = j₁ '' ({i₁ 0}ᶜ \ s) ∪ j₂ '' {i₂ 0}ᶜ := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rcases h.cover.ge (mem_univ z) with ⟨a, ha, rfl⟩ | hz'
        · exact .inl (mem_image_of_mem j₁ ⟨ha, fun has => hz (mem_image_of_mem j₁ has)⟩)
        · exact .inr hz'
      · rintro _ (⟨a, ⟨ha, has⟩, rfl⟩ | ⟨b, hb, rfl⟩) ⟨a', ha', e⟩
        · exact has (h.injOn₁ (hsub ha') ha e ▸ ha')
        · obtain ⟨x, -, rfl, -⟩ := h.exists_of_eq (hsub ha') hb e
          exact hsi x ha'
    have hclopen : IsClopen (j₁ '' s) := ⟨isOpen_compl_iff.1 (hcompl ▸
      (open₁ _ (isOpen_compl_singleton.sdiff hs.isClosed) sdiff_subset).union hO₂),
      open₁ s hs.isOpen hsub⟩
    rcases isClopen_iff.1 hclopen with e | e
    · exact image_eq_empty.1 e
    · obtain ⟨x, hx⟩ := exists_ne (0 : E3)
      obtain ⟨a, ha, e'⟩ := e.ge (mem_univ (j₁ (i₁ x)))
      exact absurd (h.injOn₁ (hsub ha) (fun e => hx (h.chart₁.injective e)) e' ▸ ha) (hsi x)
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun s hs => ?_,
           toNonempty := ⟨i₁ 0⟩ }
  by_cases h0 : i₁ 0 ∈ s
  · exact .inr (compl_empty_iff.1 (key sᶜ hs.compl fun e => e h0))
  · exact .inl (key s hs h0)

/-- **The interior of a connected manifold is preconnected.** -/
theorem isPreconnected_manifoldInterior {X : Type u} [TopologicalSpace X]
    (hX : IsTopologicalManifold 3 X) [PreconnectedSpace X] :
    IsPreconnected (manifoldInterior 3 X) := by
  have hI := isOpen_manifoldInterior hX
  have hloc : ∀ x : X, ∃ O ∈ 𝓝 x, IsPreconnected (O ∩ manifoldInterior 3 X) := by
    intro x
    rcases hX.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hΦ)
      refine ⟨Φ.symm '' ball (Φ x) r,
        (Φ.symm.isOpen_image_of_subset_source isOpen_ball hsub).mem_nhds
        ⟨Φ x, mem_ball_self hr, Φ.left_inv hΦ⟩, ?_⟩
      rw [inter_eq_left.2 ?_]
      · exact (convex_ball _ _).isPreconnected.image _ (Φ.continuousOn_symm.mono hsub)
      · rintro _ ⟨v, hv, rfl⟩
        exact fun {_} => notMem_boundary_of_mem_source Φ (Φ.map_target (hsub hv))
    · obtain ⟨S, hS, hSt⟩ := isOpen_induced_iff.1 Φ.open_target
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS (Φ x).1
        (hSt.symm.subset (Φ.map_source hΦ))
      set T : Set (EuclideanHalfSpace 3) :=
        Subtype.val ⁻¹' (ball (Φ x).1 r ∩ {y | 0 < y 0}) with hT
      have hTpre : IsPreconnected T := by
        rw [← (IsInducing.isPreconnected_image (f := (Subtype.val : EuclideanHalfSpace 3 → E3))
          ⟨rfl⟩), hT, image_preimage_eq_of_subset]
        · exact ((convex_ball _ _).inter (convex_halfSpace_gt
            (f := fun y : E3 => y 0) ⟨fun a b => rfl, fun c a => rfl⟩ 0)).isPreconnected
        · exact fun y hy => ⟨⟨y, le_of_lt hy.2⟩, rfl⟩
      set B : Set (EuclideanHalfSpace 3) := Subtype.val ⁻¹' ball (Φ x).1 r with hB
      have hBt : B ⊆ Φ.target := fun y hy => hSt.subset (hsub hy)
      refine ⟨Φ.symm '' B, (Φ.symm.isOpen_image_of_subset_source
        (isOpen_ball.preimage continuous_subtype_val) hBt).mem_nhds
          ⟨Φ x, mem_ball_self hr, Φ.left_inv hΦ⟩, ?_⟩
      have : Φ.symm '' B ∩ manifoldInterior 3 X = Φ.symm '' T := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨y, hy, rfl⟩, hyI⟩
          have hy0 : y.1 0 ≠ 0 := fun e => hyI ((mem_boundary_iff_of_mem_source Φ
            (Φ.map_target (hBt hy))).2 (by rw [Φ.right_inv (hBt hy)]; exact e))
          exact ⟨y, ⟨hy, lt_of_le_of_ne y.2 (Ne.symm hy0)⟩, rfl⟩
        · rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
          refine ⟨mem_image_of_mem _ hy, fun {_} hb => ?_⟩
          have := (mem_boundary_iff_of_mem_source Φ (Φ.map_target (hBt hy))).1 hb
          rw [Φ.right_inv (hBt hy)] at this
          exact (ne_of_gt hy0) this
      rw [this]
      exact hTpre.image _ (Φ.continuousOn_symm.mono fun y hy => hBt hy.1)
  have hdense : Dense (manifoldInterior 3 X) := by
    rw [show manifoldInterior 3 X = (boundary 3 X)ᶜ from
      Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩]
    exact dense_compl_boundary_of_forall_exists_chart hX.exists_halfSpace_chart
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  set U := closure (u ∩ manifoldInterior 3 X)
  set V := closure (v ∩ manifoldInterior 3 X)
  have hall : univ ⊆ U ∪ V := fun x _ => by
    rw [← closure_union]
    refine closure_mono (fun y hy => ?_) (hdense x)
    rcases huv hy with h | h
    exacts [.inl ⟨h, hy⟩, .inr ⟨h, hy⟩]
  have hUV : univ ∩ (U ∩ V) = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨_, hxU, hxV⟩ => by
    obtain ⟨O, hO, hOc⟩ := hloc x
    obtain ⟨a, haO, hau, haI⟩ := mem_closure_iff_nhds.1 hxU O hO
    obtain ⟨b, hbO, hbv, hbI⟩ := mem_closure_iff_nhds.1 hxV O hO
    obtain ⟨c, ⟨-, hcI⟩, hc⟩ := hOc u v hu hv (fun y hy => huv hy.2) ⟨a, ⟨haO, haI⟩, hau⟩
      ⟨b, ⟨hbO, hbI⟩, hbv⟩
    exact (eq_empty_iff_forall_notMem.1 hd) c ⟨hcI, hc⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ U V isClosed_closure
    isClosed_closure hall hUV with h | h
  · refine .inl fun y hy => (huv hy).resolve_right fun hyv => ?_
    exact (eq_empty_iff_forall_notMem.1 hUV) y
      ⟨mem_univ y, h (mem_univ y), subset_closure ⟨hyv, hy⟩⟩
  · refine .inr fun y hy => (huv hy).resolve_left fun hyu => ?_
    exact (eq_empty_iff_forall_notMem.1 hUV) y
      ⟨mem_univ y, subset_closure ⟨hyu, hy⟩, h (mem_univ y)⟩

end Connected

section Radial

/-- The push of punctured space off the closed ball of radius one half, fixed outside the unit
ball. -/
def pushOut : OpenPartialHomeomorph E3 E3 where
  toFun x := max 1 ((1 + ‖x‖⁻¹) / 2) • x
  invFun y := min 1 (2 - ‖y‖⁻¹) • y
  source := {0}ᶜ
  target := {y | 1 / 2 < ‖y‖}
  map_source' x hx := by
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    show 1 / 2 < ‖max 1 ((1 + ‖x‖⁻¹) / 2) • x‖
    rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    calc (1 : ℝ) / 2 < (1 + ‖x‖⁻¹) / 2 * ‖x‖ := by field_simp; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  map_target' y hy := by
    have hn : (1 : ℝ) / 2 < ‖y‖ := hy
    have : 0 < min 1 (2 - ‖y‖⁻¹) := lt_min one_pos (by
      rw [sub_pos, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith)
    exact smul_ne_zero this.ne' (norm_pos_iff.1 (by linarith))
  left_inv' x hx := by
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    show min 1 (2 - ‖max 1 ((1 + ‖x‖⁻¹) / 2) • x‖⁻¹) • max 1 ((1 + ‖x‖⁻¹) / 2) • x = x
    rcases le_total ‖x‖ 1 with h | h
    · have h1 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hn).2 h
      have ha : max 1 ((1 + ‖x‖⁻¹) / 2) = (1 + ‖x‖⁻¹) / 2 := max_eq_right (by linarith)
      rw [ha, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      conv_rhs => rw [← one_smul ℝ x]
      congr 1
      rw [min_eq_right]
      · field_simp
        ring
      · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        field_simp
        linarith
    · have ha : max 1 ((1 + ‖x‖⁻¹) / 2) = 1 := max_eq_left (by
        have := (inv_le_one₀ hn).2 h
        linarith)
      rw [ha, one_smul, min_eq_left (by have := (inv_le_one₀ hn).2 h; linarith), one_smul]
  right_inv' y hy := by
    have hn : (1 : ℝ) / 2 < ‖y‖ := hy
    have h0 : 0 < 2 - ‖y‖⁻¹ := by
      rw [sub_pos, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
    show max 1 ((1 + ‖min 1 (2 - ‖y‖⁻¹) • y‖⁻¹) / 2) • min 1 (2 - ‖y‖⁻¹) • y = y
    rcases le_total ‖y‖ 1 with h | h
    · have h1 : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ (by linarith)).2 h
      rw [min_eq_right (by linarith), norm_smul, Real.norm_of_nonneg h0.le, smul_smul]
      conv_rhs => rw [← one_smul ℝ y]
      congr 1
      rw [max_eq_right]
      · have hy1 : 2 * ‖y‖ - 1 ≠ 0 := by linarith
        have hy0 : ‖y‖ ≠ 0 := by linarith
        rw [show (2 : ℝ) - ‖y‖⁻¹ = (2 * ‖y‖ - 1) / ‖y‖ by field_simp, div_mul_cancel₀ _ hy0]
        field_simp
        ring
      · rw [le_div_iff₀ two_pos, ← sub_le_iff_le_add',
          le_inv_comm₀ (by norm_num) (mul_pos h0 (by linarith))]
        rw [sub_mul, inv_mul_cancel₀ (by linarith)]
        norm_num
        linarith
    · have h1 := (inv_le_one₀ (show 0 < ‖y‖ by linarith)).2 h
      rw [min_eq_left (by linarith), one_smul, max_eq_left (by linarith), one_smul]
  open_source := isOpen_compl_singleton
  open_target := isOpen_lt continuous_const continuous_norm
  continuousOn_toFun := by
    refine ContinuousOn.fun_smul (f := fun x : E3 => max 1 ((1 + ‖x‖⁻¹) / 2)) ?_ continuousOn_id
    exact continuousOn_const.sup ((continuousOn_const.add
      (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx)).div_const 2)
  continuousOn_invFun := by
    refine ContinuousOn.fun_smul (f := fun y : E3 => min 1 (2 - ‖y‖⁻¹)) ?_ continuousOn_id
    exact continuousOn_const.inf (continuousOn_const.sub
      (continuous_norm.continuousOn.inv₀ fun y hy =>
        ne_of_gt (lt_trans (by norm_num) (hy : (1 : ℝ) / 2 < ‖y‖))))

/-- The push fixes the points outside the unit ball. -/
theorem pushOut_apply_of_one_le {x : E3} (hx : 1 ≤ ‖x‖) : pushOut x = x := by
  show max 1 ((1 + ‖x‖⁻¹) / 2) • x = x
  have := (inv_le_one₀ (show (0 : ℝ) < ‖x‖ by linarith)).2 hx
  rw [max_eq_left (by linarith), one_smul]

/-- The inverse push fixes the points outside the unit ball. -/
theorem pushOut_symm_apply_of_one_le {x : E3} (hx : 1 ≤ ‖x‖) : pushOut.symm x = x := by
  show min 1 (2 - ‖x‖⁻¹) • x = x
  have := (inv_le_one₀ (show (0 : ℝ) < ‖x‖ by linarith)).2 hx
  rw [min_eq_left (by linarith), one_smul]

/-- The push keeps nonzero vectors nonzero. -/
theorem pushOut_ne_zero {x : E3} (hx : x ≠ 0) : pushOut x ≠ 0 := fun h => by
  have h1 : (1 : ℝ) / 2 < ‖pushOut x‖ := pushOut.map_source hx
  rw [h, norm_zero] at h1
  linarith

/-- The inverse push does not lengthen. -/
theorem norm_pushOut_symm_le {y : E3} (hy : y ∈ pushOut.target) : ‖pushOut.symm y‖ ≤ ‖y‖ := by
  show ‖min 1 (2 - ‖y‖⁻¹) • y‖ ≤ ‖y‖
  have hn : (1 : ℝ) / 2 < ‖y‖ := hy
  have h0 : 0 < 2 - ‖y‖⁻¹ := by rw [sub_pos, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
  rw [norm_smul, Real.norm_of_nonneg (lt_min one_pos h0).le]
  exact mul_le_of_le_one_left (norm_nonneg y) (min_le_left _ _)

/-- The coefficient of `shrinkBall`. -/
def shrinkFactor (s : ℝ) : ℝ := (1 + 2 * max s 1) / (max s 1 * (2 + s))

/-- Space squeezed into the ball of radius two, so that after the push the inversion is kept. -/
def shrinkBall : OpenPartialHomeomorph E3 E3 where
  toFun x := shrinkFactor ‖x‖ • x
  invFun y := ((2 * max ‖y‖ 1 - 1) / (max ‖y‖ 1 * (2 - max ‖y‖ 1)) *
    (2 / (3 - min ‖y‖ 1))) • y
  source := univ
  target := ball 0 2
  map_source' x _ := by
    rw [mem_ball_zero_iff, norm_smul]
    have hm : 1 ≤ max ‖x‖ 1 := le_max_right _ _
    rw [Real.norm_of_nonneg (by unfold shrinkFactor; positivity), shrinkFactor, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    rcases le_total ‖x‖ 1 with h | h
    · rw [max_eq_right h]; nlinarith [norm_nonneg x]
    · rw [max_eq_left h]; nlinarith [norm_nonneg x]
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    show (_ * _) • shrinkFactor ‖x‖ • x = x
    rw [smul_smul]
    have hs := norm_nonneg x
    have hnorm : ‖shrinkFactor ‖x‖ • x‖ = shrinkFactor ‖x‖ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by unfold shrinkFactor; positivity)]
    conv_rhs => rw [← one_smul ℝ x]
    congr 1
    rw [hnorm]
    rcases le_total ‖x‖ 1 with h | h
    · have ht : shrinkFactor ‖x‖ * ‖x‖ ≤ 1 := by
        rw [shrinkFactor, max_eq_right h, div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith
      rw [max_eq_right ht, min_eq_left ht, shrinkFactor, max_eq_right h]
      have : (3 : ℝ) - (1 + 2 * 1) / (1 * (2 + ‖x‖)) * ‖x‖ = 6 / (2 + ‖x‖) := by
        field_simp
        ring
      rw [this]
      field_simp
      ring
    · have hx0 : 0 < ‖x‖ := by linarith
      have hf : shrinkFactor ‖x‖ * ‖x‖ = (1 + 2 * ‖x‖) / (2 + ‖x‖) := by
        rw [shrinkFactor, max_eq_left h]
        field_simp
      have ht : 1 ≤ shrinkFactor ‖x‖ * ‖x‖ := by
        rw [hf, one_le_div (by positivity)]; linarith
      rw [max_eq_left ht, min_eq_right ht, hf,
        show shrinkFactor ‖x‖ = (1 + 2 * ‖x‖) / (2 + ‖x‖) / ‖x‖ by
          rw [← hf]; field_simp]
      have h2 : (2 : ℝ) - (1 + 2 * ‖x‖) / (2 + ‖x‖) = 3 / (2 + ‖x‖) := by
        field_simp
        ring
      have h1 : 2 * ((1 + 2 * ‖x‖) / (2 + ‖x‖)) - 1 = 3 * ‖x‖ / (2 + ‖x‖) := by
        field_simp
        ring
      rw [h1, h2]
      field_simp
      ring
  right_inv' y hy := by
    rw [mem_ball_zero_iff] at hy
    have hs := norm_nonneg y
    show shrinkFactor ‖((2 * max ‖y‖ 1 - 1) / (max ‖y‖ 1 * (2 - max ‖y‖ 1)) *
      (2 / (3 - min ‖y‖ 1))) • y‖ • _ = y
    rw [smul_smul]
    conv_rhs => rw [← one_smul ℝ y]
    congr 1
    rcases le_total ‖y‖ 1 with h | h
    · rw [max_eq_right h, min_eq_left h]
      have h3 : 0 < 3 - ‖y‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle : (2 * 1 - 1) / (1 * (2 - 1)) * (2 / (3 - ‖y‖)) * ‖y‖ ≤ 1 := by
        norm_num
        rw [div_mul_eq_mul_div, div_le_one h3]
        linarith
      rw [shrinkFactor, max_eq_right hle]
      field_simp
      ring
    · rw [max_eq_left h, min_eq_right h]
      have h2 : 0 < 2 - ‖y‖ := by linarith
      have hpos : 0 < (2 * ‖y‖ - 1) / (‖y‖ * (2 - ‖y‖)) * (2 / (3 - 1)) := by
        have : 0 < 2 * ‖y‖ - 1 := by linarith
        positivity
      rw [norm_smul, Real.norm_of_nonneg hpos.le]
      have hge : 1 ≤ (2 * ‖y‖ - 1) / (‖y‖ * (2 - ‖y‖)) * (2 / (3 - 1)) * ‖y‖ := by
        norm_num
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      rw [shrinkFactor, max_eq_left hge]
      have hy1 : 2 * ‖y‖ - 1 ≠ 0 := by linarith
      norm_num
      field_simp
      ring
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := by
    refine ContinuousOn.fun_smul (f := fun x : E3 => shrinkFactor ‖x‖) ?_ continuousOn_id
    refine ContinuousOn.div (f := fun x : E3 => 1 + 2 * max ‖x‖ 1)
      (g := fun x : E3 => max ‖x‖ 1 * (2 + ‖x‖)) (by fun_prop) (by fun_prop) fun x _ => ?_
    positivity
  continuousOn_invFun := by
    refine ContinuousOn.fun_smul (f := fun y : E3 => (2 * max ‖y‖ 1 - 1) /
      (max ‖y‖ 1 * (2 - max ‖y‖ 1)) * (2 / (3 - min ‖y‖ 1))) ?_ continuousOn_id
    refine ContinuousOn.fun_mul (ContinuousOn.div (f := fun y : E3 => 2 * max ‖y‖ 1 - 1)
      (g := fun y : E3 => max ‖y‖ 1 * (2 - max ‖y‖ 1)) (by fun_prop) (by fun_prop) fun y hy => ?_)
      (ContinuousOn.div (f := fun _ : E3 => (2 : ℝ)) (g := fun y : E3 => 3 - min ‖y‖ 1)
        (by fun_prop) (by fun_prop) fun y _ => ?_)
    · rw [mem_ball_zero_iff] at hy
      have : max ‖y‖ 1 < 2 := max_lt hy one_lt_two
      have : (1 : ℝ) ≤ max ‖y‖ 1 := le_max_right _ _
      positivity
    · have := min_le_right ‖y‖ 1
      linarith

/-- The squeeze is an open embedding. -/
theorem isOpenEmbedding_shrinkBall : IsOpenEmbedding shrinkBall :=
  shrinkBall.isOpenEmbedding rfl

/-- The squeeze fixes the origin. -/
theorem shrinkBall_zero : shrinkBall 0 = 0 := smul_zero _

/-- The squeeze keeps nonzero vectors nonzero. -/
theorem shrinkBall_ne_zero {x : E3} (hx : x ≠ 0) : shrinkBall x ≠ 0 := fun h =>
  hx (isOpenEmbedding_shrinkBall.injective (h.trans shrinkBall_zero.symm))

/-- The squeeze takes its values in the ball of radius two. -/
theorem norm_shrinkBall_lt (x : E3) : ‖shrinkBall x‖ < 2 :=
  mem_ball_zero_iff.1 (shrinkBall.map_source (mem_univ x))

/-- Pushed, the squeeze is a radial map. -/
theorem pushOut_shrinkBall {x : E3} (hx : x ≠ 0) :
    pushOut (shrinkBall x) = ((1 + 2 * ‖x‖) / (‖x‖ * (2 + ‖x‖))) • x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  show max 1 ((1 + ‖shrinkFactor ‖x‖ • x‖⁻¹) / 2) • shrinkFactor ‖x‖ • x = _
  rw [norm_smul, Real.norm_of_nonneg (by unfold shrinkFactor; positivity), smul_smul]
  congr 1
  rcases le_total ‖x‖ 1 with h | h
  · have hf : shrinkFactor ‖x‖ = 3 / (2 + ‖x‖) := by
      rw [shrinkFactor, max_eq_right h]; norm_num
    rw [hf, max_eq_right]
    · field_simp
      ring
    · rw [le_div_iff₀ two_pos, ← sub_le_iff_le_add', le_inv_comm₀ (by norm_num) (by positivity),
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      norm_num
      linarith
  · have hf : shrinkFactor ‖x‖ = (1 + 2 * ‖x‖) / (‖x‖ * (2 + ‖x‖)) := by
      rw [shrinkFactor, max_eq_left h]
    rw [hf, max_eq_left, one_mul]
    rw [div_le_iff₀ two_pos, ← le_sub_iff_add_le', inv_le_comm₀ (by positivity) (by norm_num),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- Pushed, the squeeze commutes with the inversion. -/
theorem inversion_pushOut_shrinkBall {x : E3} (hx : x ≠ 0) :
    EuclideanGeometry.inversion 0 1 (pushOut (shrinkBall x)) =
      pushOut (shrinkBall (EuclideanGeometry.inversion 0 1 x)) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [pushOut_shrinkBall hx, pushOut_shrinkBall (inversion_ne_zero hx), inversion_eq_smul,
    norm_inversion, inversion_eq_smul, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul,
    smul_smul]
  congr 1
  field_simp
  ring

end Radial

section Push

variable {X : Type u} [TopologicalSpace X] [T2Space X] {i : E3 → X}

/-- A map of space which fixes the complement of the unit ball, carried to coordinates. -/
def inCoords (i : E3 → X) (g : E3 → E3) : X → X := extend i (i ∘ g) id

omit [TopologicalSpace X] [T2Space X] in
/-- In the coordinates. -/
theorem inCoords_apply (hi : Injective i) (g : E3 → E3) (x : E3) :
    inCoords i g (i x) = i (g x) :=
  hi.extend_apply _ _ x

omit [T2Space X] in
/-- Away from the closed unit ball nothing moves. -/
theorem inCoords_eq_self (hi : IsOpenEmbedding i) {g : E3 → E3}
    (hg : ∀ x, 1 ≤ ‖x‖ → g x = x) {a : X} (ha : a ∉ i '' closedBall 0 1) :
    inCoords i g a = a := by
  by_cases h : a ∈ range i
  · obtain ⟨x, rfl⟩ := h
    rw [inCoords_apply hi.injective, hg x (le_of_lt (not_le.1 fun h => ha
      (mem_image_of_mem i (mem_closedBall_zero_iff.2 h))))]
  · exact extend_apply' _ _ _ h

/-- Continuity at the points of the coordinates and off the closed unit ball. -/
theorem continuousAt_inCoords (hi : IsOpenEmbedding i) {g : E3 → E3}
    (hg : ∀ x, 1 ≤ ‖x‖ → g x = x) {a : X}
    (ha : a ∉ i '' closedBall 0 1 ∨ ∃ x, i x = a ∧ ContinuousAt g x) :
    ContinuousAt (inCoords i g) a := by
  rcases ha with ha | ⟨x, rfl, hx⟩
  · refine continuousAt_id.congr ?_
    filter_upwards [((isCompact_closedBall (0 : E3) 1).image
      hi.continuous).isClosed.isOpen_compl.mem_nhds ha] with b hb
    exact (inCoords_eq_self hi hg hb).symm
  · rw [← hi.continuousAt_iff, show inCoords i g ∘ i = i ∘ g from
      funext (inCoords_apply hi.injective g)]
    exact hi.continuous.continuousAt.comp hx

/-- The push off the centre of coordinates. -/
def pushCoords (hi : IsOpenEmbedding i) : OpenPartialHomeomorph X X where
  toFun := inCoords i pushOut
  invFun := inCoords i pushOut.symm
  source := {i 0}ᶜ
  target := (i '' closedBall 0 (1 / 2))ᶜ
  map_source' a ha := by
    rintro ⟨y, hy, hya⟩
    by_cases h : a ∈ range i
    · obtain ⟨x, rfl⟩ := h
      rw [inCoords_apply hi.injective] at hya
      have hy' := hi.injective hya
      have : 1 / 2 < ‖pushOut x‖ := pushOut.map_source fun e => ha (by rw [show x = 0 from e]; rfl)
      rw [hy'] at hy
      exact absurd (mem_closedBall_zero_iff.1 hy) (not_le.2 this)
    · rw [show inCoords i pushOut a = a from extend_apply' _ _ _ h] at hya
      exact h ⟨y, hya⟩
  map_target' a ha := by
    intro h0
    by_cases h : a ∈ range i
    · obtain ⟨y, rfl⟩ := h
      rw [mem_singleton_iff, inCoords_apply hi.injective] at h0
      have hy : y ∈ pushOut.target := not_le.1 fun e =>
        ha (mem_image_of_mem i (mem_closedBall_zero_iff.2 e))
      exact pushOut.map_target hy (hi.injective h0)
    · rw [mem_singleton_iff, show inCoords i pushOut.symm a = a from extend_apply' _ _ _ h] at h0
      exact h ⟨0, h0.symm⟩
  left_inv' a ha := by
    by_cases h : a ∈ range i
    · obtain ⟨x, rfl⟩ := h
      rw [inCoords_apply hi.injective, inCoords_apply hi.injective,
        pushOut.left_inv fun e => ha (by rw [show x = 0 from e]; rfl)]
    · rw [show inCoords i pushOut a = a from extend_apply' _ _ _ h]
      exact extend_apply' _ _ _ h
  right_inv' a ha := by
    by_cases h : a ∈ range i
    · obtain ⟨y, rfl⟩ := h
      rw [inCoords_apply hi.injective, inCoords_apply hi.injective, pushOut.right_inv
        (not_le.1 fun e => ha (mem_image_of_mem i (mem_closedBall_zero_iff.2 e)) :
          1 / 2 < ‖y‖)]
    · rw [show inCoords i pushOut.symm a = a from extend_apply' _ _ _ h]
      exact extend_apply' _ _ _ h
  open_source := isOpen_compl_singleton
  open_target := ((isCompact_closedBall (0 : E3) (1 / 2)).image hi.continuous).isClosed.isOpen_compl
  continuousOn_toFun a ha := by
    refine (continuousAt_inCoords hi (fun x hx => pushOut_apply_of_one_le hx) ?_).continuousWithinAt
    by_cases h : a ∈ range i
    · obtain ⟨x, rfl⟩ := h
      exact .inr ⟨x, rfl, pushOut.continuousAt fun e => ha (by rw [show x = 0 from e]; rfl)⟩
    · exact .inl fun e => h (image_subset_range _ _ e)
  continuousOn_invFun a ha := by
    refine (continuousAt_inCoords hi (fun x hx => pushOut_symm_apply_of_one_le hx)
      ?_).continuousWithinAt
    by_cases h : a ∈ range i
    · obtain ⟨y, rfl⟩ := h
      exact .inr ⟨y, rfl, pushOut.continuousAt_symm
        (not_le.1 fun e => ha (mem_image_of_mem i (mem_closedBall_zero_iff.2 e)) : 1 / 2 < ‖y‖)⟩
    · exact .inl fun e => h (image_subset_range _ _ e)

/-- The push keeps every orientation. -/
theorem carries_pushCoords (hX : IsTopologicalManifold 3 X) (o : TopManifold.Orientation 3 X)
    (hi : IsOpenEmbedding i) {a : X} (ha : a ≠ i 0) (hai : a ∈ manifoldInterior 3 X) :
    Carries (localClass o) (localClass o) (pushCoords hi) a := by
  have := regularSpace_of_manifold hX
  have hout : ∀ b ∉ i '' closedBall 0 1,
      Carries (localClass o) (localClass o) (pushCoords hi) b := fun b hb =>
    (Carries.self _ b).congr (by
      filter_upwards [((isCompact_closedBall (0 : E3) 1).image
        hi.continuous).isClosed.isOpen_compl.mem_nhds hb] with c hc
      exact (inCoords_eq_self hi (fun x hx => pushOut_apply_of_one_le hx) hc).symm)
  by_cases h : a ∈ range i
  · have hsubI : i '' {0}ᶜ ⊆ manifoldInterior 3 X :=
      image_subset_iff.2 fun x _ => mem_manifoldInterior_of_chart hi x
    have hU : IsOpen (i '' ({0}ᶜ : Set E3)) := hi.isOpenMap _ isOpen_compl_singleton
    have hUs : i '' {0}ᶜ ⊆ (pushCoords hi).source := by
      rintro _ ⟨x, hx, rfl⟩ e
      exact hx (hi.injective e)
    have hUe : IsOpenEmbedding ((i '' {0}ᶜ).domRestrict (pushCoords hi)) :=
      isOpenEmbedding_domRestrict_mono (pushCoords hi).open_source
        (pushCoords hi).isOpenEmbedding_restrict hU hUs
    obtain ⟨x, rfl⟩ := h
    obtain ⟨p, hp⟩ : ∃ p : E3, 1 < ‖p‖ :=
      ⟨(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by norm_num [norm_smul]⟩
    have hfam := isFamilyOn_localClass o hX
    refine carries_of_carries (hfam.mono hU hsubI) hfam
      ((isConnected_compl_singleton_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
          0).isPreconnected.image _ hi.continuous.continuousOn) hUe
      (fun b hb => (mem_manifoldInterior_iff_of_embedding hU hUe hb).2 (hsubI hb))
      (x₀ := i p) ⟨p, fun e => by rw [show p = 0 from e, norm_zero] at hp; linarith, rfl⟩
      (hout _ ?_)
      ⟨x, fun e => ha (by rw [show x = 0 from e]), rfl⟩
    rintro ⟨q, hq, hqp⟩
    rw [hi.injective hqp] at hq
    exact absurd (mem_closedBall_zero_iff.1 hq) (not_le.2 hp)
  · exact hout a fun e => h (image_subset_range _ _ e)

end Push

namespace IsSumBy

/-- Homotheties of inverse ratios in the two coordinates. -/
theorem scale (h : IsSumBy i₁ i₂ j₁ j₂) {c : ℝ} (hc : 0 < c) :
    IsSumBy (fun x => i₁ (c • x)) (fun x => i₂ (c⁻¹ • x)) j₁ j₂ := by
  let S : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero c hc.ne'
  let S' : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')
  have h0 : i₁ (c • (0 : E3)) = i₁ 0 := by rw [smul_zero]
  have h0' : i₂ (c⁻¹ • (0 : E3)) = i₂ 0 := by rw [smul_zero]
  refine ⟨h.chart₁.comp S.isOpenEmbedding, h.chart₂.comp S'.isOpenEmbedding, ?_, ?_, ?_, ?_, ?_,
    ?_, fun x hx => ?_⟩
  · beta_reduce; rw [h0]; exact h.piece₁
  · beta_reduce; rw [h0']; exact h.piece₂
  · beta_reduce; rw [h0]; exact h.preserves₁
  · beta_reduce; rw [h0']; exact h.preserves₂
  · beta_reduce; rw [h0, h0']; exact h.cover
  · beta_reduce; rw [h0, h0', h.meet]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨c⁻¹ • x, smul_ne_zero (inv_ne_zero hc.ne') hx, by simp [smul_smul, hc.ne']⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨c • x, smul_ne_zero hc.ne' hx, rfl⟩
  · beta_reduce
    rw [h.glue _ (smul_ne_zero hc.ne' hx), inversion_eq_smul, inversion_eq_smul, norm_smul,
      Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
    congr 3
    field_simp

/-- **A connected sum in thinner coordinates.** -/
theorem exists_shrink (h : IsSumBy i₁ i₂ j₁ j₂) :
    ∃ (j₁' : A.carrier → P.carrier) (j₂' : B.carrier → P.carrier),
      IsSumBy (i₁ ∘ shrinkBall) (i₂ ∘ shrinkBall) j₁' j₂' := by
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have := hA.t2Space
  have := hB.t2Space
  let ψ₁ := pushCoords h.chart₁
  let ψ₂ := pushCoords h.chart₂
  have h₁0 : (i₁ ∘ shrinkBall) 0 = i₁ 0 := congrArg i₁ shrinkBall_zero
  have h₂0 : (i₂ ∘ shrinkBall) 0 = i₂ 0 := congrArg i₂ shrinkBall_zero
  have outside : ∀ {X : Type u} [TopologicalSpace X] [T2Space X] {i : E3 → X}
      (hi : IsOpenEmbedding i) (a : X), a ∈ (pushCoords hi).target → a ≠ i 0 := fun hi a ha e =>
    ha ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have piece : ∀ {A P : OrientedManifold.{u} 3} [T2Space A.carrier] {i : E3 → A.carrier}
      {j : A.carrier → P.carrier} (hi : IsOpenEmbedding i),
      IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j) →
      A.orientation.PreservesOn P.orientation j {i 0}ᶜ →
      IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict (j ∘ pushCoords hi)) ∧
        A.orientation.PreservesOn P.orientation (j ∘ pushCoords hi) {i 0}ᶜ := by
    intro A P _ i j hi hj hp
    have hA := A.isTopologicalManifold
    have hP := P.isTopologicalManifold
    have := hP.t2Space
    let ψ := pushCoords hi
    have hmem : ∀ a : ↥({i 0}ᶜ : Set A.carrier), ψ a ∈ ({i 0}ᶜ : Set A.carrier) :=
      fun a e => (ψ.map_source a.2)
        ⟨0, mem_closedBall_self (by norm_num), (mem_singleton_iff.1 e).symm⟩
    have he : IsOpenEmbedding (fun a : ↥({i 0}ᶜ : Set A.carrier) =>
        (⟨ψ a, hmem a⟩ : ↥({i 0}ᶜ : Set A.carrier))) :=
      .of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal ψ.isOpenEmbedding_restrict
    have hemb : IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict (j ∘ ψ)) := hj.comp he
    refine ⟨hemb, (preservesOn_iff hA hP isOpen_compl_singleton hemb).2 fun a ha hai => ?_⟩
    exact (carries_pushCoords hA A.orientation hi ha hai).comp
      ((preservesOn_iff hA hP isOpen_compl_singleton hj).1 hp _ (hmem ⟨a, ha⟩)
        ((mem_manifoldInterior_iff_of_embedding ψ.open_source ψ.isOpenEmbedding_restrict ha).2 hai))
  obtain ⟨hj₁, hp₁⟩ := piece h.chart₁ h.piece₁ h.preserves₁
  obtain ⟨hj₂, hp₂⟩ := piece h.chart₂ h.piece₂ h.preserves₂
  have him₁ : ψ₁ '' {i₁ 0}ᶜ = ψ₁.target := ψ₁.image_source_eq_target
  have him₂ : ψ₂ '' {i₂ 0}ᶜ = ψ₂.target := ψ₂.image_source_eq_target
  refine ⟨j₁ ∘ ψ₁, j₂ ∘ ψ₂, ⟨h.chart₁.comp isOpenEmbedding_shrinkBall,
    h.chart₂.comp isOpenEmbedding_shrinkBall, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩⟩
  · rw [h₁0]; exact hj₁
  · rw [h₂0]; exact hj₂
  · rw [h₁0]; exact hp₁
  · rw [h₂0]; exact hp₂
  · rw [h₁0, h₂0, image_comp, image_comp, him₁, him₂]
    refine eq_univ_of_forall fun z => ?_
    rcases h.cover.ge (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · by_cases hat : a ∈ ψ₁.target
      · exact .inl (mem_image_of_mem j₁ hat)
      obtain ⟨x, hx, rfl⟩ := not_not.1 hat
      have hx0 : x ≠ 0 := by rintro rfl; exact ha rfl
      refine .inr ⟨_, fun e => ?_, (h.glue x hx0).symm⟩
      obtain ⟨y, hy, hye⟩ := e
      rw [h.chart₂.injective hye, mem_closedBall_zero_iff, norm_inversion] at hy
      rw [mem_closedBall_zero_iff] at hx
      have := norm_pos_iff.2 hx0
      rw [div_le_iff₀ this] at hy
      linarith
    · by_cases hbt : b ∈ ψ₂.target
      · exact .inr (mem_image_of_mem j₂ hbt)
      obtain ⟨x, hx, rfl⟩ := not_not.1 hbt
      have hx0 : x ≠ 0 := by rintro rfl; exact hb rfl
      refine .inl ⟨_, fun e => ?_, (h.swap.glue x hx0).symm⟩
      obtain ⟨y, hy, hye⟩ := e
      rw [h.chart₁.injective hye, mem_closedBall_zero_iff, norm_inversion] at hy
      rw [mem_closedBall_zero_iff] at hx
      have := norm_pos_iff.2 hx0
      rw [div_le_iff₀ this] at hy
      linarith
  · rw [h₁0, h₂0]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
      have hat := ψ₁.map_source ha
      have hbt := ψ₂.map_source hb
      obtain ⟨y, hy, hay, hby⟩ := h.exists_of_eq (outside h.chart₁ _ hat)
        (outside h.chart₂ _ hbt) e.symm
      have n₁ : 1 / 2 < ‖y‖ := not_le.1 fun e => hat (by
        rw [hay]; exact mem_image_of_mem i₁ (mem_closedBall_zero_iff.2 e))
      have n₂ : 1 / 2 < ‖EuclideanGeometry.inversion 0 1 y‖ := not_le.1 fun e => hbt (by
        rw [hby]; exact mem_image_of_mem i₂ (mem_closedBall_zero_iff.2 e))
      have hy2 : ‖y‖ < 2 := by
        rw [norm_inversion, lt_div_iff₀ (by linarith)] at n₂
        linarith
      have hQ : pushOut.symm y ∈ ball (0 : E3) 2 := mem_ball_zero_iff.2
        ((norm_pushOut_symm_le n₁).trans_lt hy2)
      obtain ⟨x, -, hx⟩ := shrinkBall.image_source_eq_target.symm.subset hQ
      refine ⟨a, ⟨x, fun e => pushOut.map_target n₁ ?_, ?_⟩, rfl⟩
      · rw [← hx, show x = 0 from e, shrinkBall_zero]; rfl
      · show i₁ (shrinkBall x) = a
        rw [hx, ← ψ₁.left_inv ha, hay]
        exact (inCoords_apply h.chart₁.injective _ y).symm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨mem_image_of_mem _ fun e => shrinkBall_ne_zero hx (h.chart₁.injective e),
        i₂ (shrinkBall (EuclideanGeometry.inversion 0 1 x)),
        fun e => shrinkBall_ne_zero (inversion_ne_zero hx) (h.chart₂.injective e), ?_⟩
      show j₂ (inCoords i₂ pushOut _) = j₁ (inCoords i₁ pushOut (i₁ (shrinkBall x)))
      rw [inCoords_apply h.chart₂.injective, inCoords_apply h.chart₁.injective,
        h.glue _ (pushOut_ne_zero (shrinkBall_ne_zero hx)), inversion_pushOut_shrinkBall hx]
  · show j₁ (inCoords i₁ pushOut (i₁ (shrinkBall x))) = j₂ (inCoords i₂ pushOut (i₂ _))
    rw [inCoords_apply h.chart₁.injective, inCoords_apply h.chart₂.injective,
      h.glue _ (pushOut_ne_zero (shrinkBall_ne_zero hx)), inversion_pushOut_shrinkBall hx]

/-- The centre of the first ball moved to another interior point. -/
theorem moveTo (h : IsSumBy i₁ i₂ j₁ j₂) [ConnectedSpace A.carrier] {q : A.carrier}
    (hq : q ∈ manifoldInterior 3 A.carrier) :
    ∃ (i₁' : E3 → A.carrier) (j₁' : A.carrier → P.carrier),
      IsSumBy i₁' i₂ j₁' j₂ ∧ i₁' 0 = q := by
  have hA := A.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have := hA.t2Space
  have hchart : ∀ x ∈ manifoldInterior 3 A.carrier,
      ∃ e : E3 → A.carrier, IsOpenEmbedding e ∧ x ∈ range e := by
    intro x hx
    rcases hA.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hΦ)
      let e := (OpenPartialHomeomorph.univBall (Φ x) r).trans Φ.symm
      have hes : e.source = univ := eq_univ_of_forall fun v => ⟨by simp, hsub (by
        rw [← OpenPartialHomeomorph.univBall_target (Φ x) hr]
        exact OpenPartialHomeomorph.map_source _ (by simp))⟩
      exact ⟨e, e.isOpenEmbedding hes, 0, by simp [e, Φ.left_inv hΦ]⟩
    · exact absurd ⟨Φ, hΦ, h0⟩ hx
  obtain ⟨G, hG, hGq⟩ := exists_isMove_apply_eq (isOpen_manifoldInterior hA)
    (isPreconnected_manifoldInterior hA) hchart (mem_manifoldInterior_of_chart h.chart₁ 0) hq
  have hGp := (hG.symm).preservesOn hA A.orientation
  have hmem : ∀ a : ↥({q}ᶜ : Set A.carrier), G.symm a ∈ ({i₁ 0}ᶜ : Set A.carrier) := fun a e =>
    a.2 (by rw [mem_singleton_iff, ← G.apply_symm_apply a, e, hGq])
  have hG0 : (G ∘ i₁) 0 = q := hGq
  have hemb : IsOpenEmbedding (({q}ᶜ : Set A.carrier).domRestrict (j₁ ∘ G.symm)) :=
    h.piece₁.comp (IsOpenEmbedding.of_comp
      (fun a : ↥({q}ᶜ : Set A.carrier) => (⟨G.symm a, hmem a⟩ : ↥({i₁ 0}ᶜ : Set A.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (G.symm.isOpenEmbedding.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal))
  have himg : (j₁ ∘ G.symm) '' {q}ᶜ = j₁ '' {i₁ 0}ᶜ := by
    rw [image_comp, image_compl_eq (Homeomorph.bijective _), image_singleton, ← hGq,
      G.symm_apply_apply]
  refine ⟨G ∘ i₁, j₁ ∘ G.symm, ⟨G.isOpenEmbedding.comp h.chart₁, h.chart₂, ?_, h.piece₂, ?_,
    h.preserves₂, ?_, ?_, fun x hx => ?_⟩, hGq⟩
  · rw [hG0]; exact hemb
  · rw [hG0]
    refine (preservesOn_iff hA hP isOpen_compl_singleton hemb).2 fun a ha hai => ?_
    have := hP.t2Space
    exact ((preservesOn_iff hA hA isOpen_univ
      (G.symm.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 hGp a (mem_univ a)
        hai).comp (h.carries₁ (hmem ⟨a, ha⟩) ((mem_manifoldInterior_iff_of_embedding isOpen_univ
          (G.symm.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ a)).2 hai))
  · rw [hG0, himg]; exact h.cover
  · rw [hG0, himg, h.meet, image_comp G, image_comp j₁ G.symm,
      ← image_comp G.symm G, G.symm_comp_self, image_id]
  · show j₁ (G.symm (G (i₁ x))) = _
    rw [G.symm_apply_apply]
    exact h.glue x hx

end IsSumBy

end KneserMilnor
