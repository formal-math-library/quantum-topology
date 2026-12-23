/-
Drawings of nets related by moves have equal vectors, in models with small zones.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Divisions
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Shrink
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Agree
import Canon.Lemmas.DefectTQFT.FRS.Net.FiniteStraight
import Canon.Lemmas.DefectTQFT.FRS.Net.Cover
import Canon.Lemmas.DefectTQFT.FRS.Net.Enlarge

/-!
# Independence of the net

A move of a net is read in a model with zones so small that they fit both nets and miss its disc.
There it gives equal vectors: in a disc inside the surface by the invariance of disc parts, at the
boundary and at the bulk insertions by two hypotheses on the model.  So nets related by moves near
the marks have drawings with equal vectors in all models with small zones.

## Main definitions

* `DefectTQFT.FRS.CanMoveOnBoundary Z P`, `DefectTQFT.FRS.CanMoveAtMark Z P`: the two local
  invariances.
* `DefectTQFT.FRS.CanCompare Z P`: what is used of one model.
* `DefectTQFT.FRS.Fits P G V E`: the divided net can be drawn in the model.
* `DefectTQFT.FRS.IsEquivalentNet Z P G G'`: drawings of the nets have equal vectors in all
  comparable models with small zones.

## Main results

* `DefectTQFT.FRS.CanMoveOnBoundary.canInsert`: insertion on the boundary is such a move.
* `DefectTQFT.FRS.isEquivalentNet_of_relatedNear`: independence of the net.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Drawings of two nets which differ in a disc centred on the boundary only, off the zones, and
link its circle alike have equal vectors. -/
def CanMoveOnBoundary (Z : RTTheory k θ d) (P : Model D) : Prop :=
  ∀ {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
    {K K' : Network X}, Net.IsNet G → Net.IsNet G' →
    IsDrawnAlong P G V E disc K → K.IsInRegion D → (∃ M, IsCarried D K M) →
    IsDrawnAlong P G' V' E' disc' K' → K'.IsInRegion D → (∃ M, IsCarried D K' M) →
    ∀ W : Net.Disc X.carrier, W.centre 0 = 0 → markSet X ∩ W.carrier ⊆ {W.centrePt} →
    (∀ b, Disjoint (P.zone b).carrier W.carrier) →
    Disjoint (V ∪ E) W.rim → Disjoint (V' ∪ E') W.rim →
    (∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E')) →
    (∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') →
    (∀ x ∈ G, x ∉ W.openPart → ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧
      S ⊆ G \ W.openPart ∧ (S ∩ (V ∪ E)).Nonempty) →
    Net.CutsCleanly (markSet X) G W → Net.CutsCleanly (markSet X) G' W →
    (∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p) →
    (∀ x ∈ G' ∩ W.carrier, ∃ p ∈ G' ∩ W.rim, Net.Linked G' W x p) →
    (∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim, Net.Linked G W a b ↔ Net.Linked G' W a b) →
    HaveEqualVectors Z.map Z.unit D K K'

/-- Drawings of two nets which differ by a move at a bulk insertion, in a disc around its zone on
which the embedding rests, have equal vectors. -/
def CanMoveAtMark (Z : RTTheory k θ d) (P : Model D) : Prop :=
  ∀ {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
    {K K' : Network X}, Net.IsNet G → Net.IsNet G' →
    IsDrawnAlong P G V E disc K → K.IsInRegion D → (∃ M, IsCarried D K M) →
    IsDrawnAlong P G' V' E' disc' K' → K'.IsInRegion D → (∃ M, IsCarried D K' M) →
    ∀ (b : X.Bulk) (W : Net.Disc X.carrier), W.chart = (P.zone b).chart →
    W.centre = (P.zone b).centre → (P.zone b).radius < W.radius → W.radius < W.centre 0 →
    (∀ x ∈ W.carrier, ∀ᶠ y in 𝓝 x, P.push y = y) → markSet X ∩ W.carrier ⊆ {W.centrePt} →
    (∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier) →
    Disjoint (V ∪ E) W.rim → Disjoint (V' ∪ E') W.rim →
    (∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E')) →
    (∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') →
    (∀ x ∈ G, x ∉ W.openPart → ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧
      S ⊆ G \ W.openPart ∧ (S ∩ (V ∪ E)).Nonempty) →
    Net.CutsCleanly (markSet X) G W → Net.CutsCleanly (markSet X) G' W →
    (∀ x ∈ G ∩ W.carrier, Net.Linked G W W.centrePt x) →
    (∀ x ∈ G' ∩ W.carrier, Net.Linked G' W W.centrePt x) →
    (∃ t, Disjoint (G ∩ W.carrier) (W.radial t) ∧
      (G' ∩ W.carrier ∩ W.radial t).Subsingleton ∧
      (∀ x ∈ G' ∩ W.carrier ∩ W.radial t, (P.zone b).radius < dist (W.coord x) W.centre ∧
        ∀ᶠ y in 𝓝 x, y ∈ G' ↔ dist (W.coord y) W.centre = dist (W.coord x) W.centre) ∧
      ∀ x ∈ (G' \ W.radial t) ∩ W.carrier, Net.Linked (G' \ W.radial t) W W.centrePt x) →
    HaveEqualVectors Z.map Z.unit D K K'

/-- What the comparison of drawings uses of one model. -/
structure CanCompare (Z : RTTheory k θ d) (P : Model D) : Prop where
  exchange : CanExchange Z P
  draw : CanDraw P
  boundary : CanMoveOnBoundary Z P
  mark : CanMoveAtMark Z P

variable {Z : RTTheory k θ d} {P P' : Model D} {G V E G' V' E' : Set X.carrier}
  {disc disc' : X.carrier → Net.Disc X.carrier} {K K' : Network X}

/-- **A vertex inserted on the boundary keeps the vector**: a move in a half disc. -/
theorem CanMoveOnBoundary.canInsert (h : CanMoveOnBoundary Z P) : CanInsertOnBoundary Z P := by
  intro G V E disc disc' K K' x hG hx hxV hK hKr hKc hK' hK'r hK'c
  have hxG : x ∈ G \ V := ⟨hG.boundary_subset hx, hxV⟩
  have hxi : x ∉ (𝓡∂ 2).interior X.carrier := by
    rw [← ModelWithCorners.compl_boundary]
    exact fun h => h hx
  have hfin : (V ∪ E ∪ markSet X).Finite :=
    (hK.division.finite.union hK.division.finite').union
      ((finite_range _).union (finite_range _))
  have hxQ : x ∉ V ∪ E ∪ markSet X := fun h => h.elim (fun h => h.elim hxV fun h' =>
    hxi (hK.division.edge_interior x h')) fun h' => hxV (hK.division.marks h')
  obtain ⟨W, τ, rfl, hW⟩ := hK.division.straight x hxG
  obtain ⟨r, hr, hle, hsub⟩ := W.exists_shrink_subset
    (U := (⋃ b, (P.zone b).carrier)ᶜ ∩ (V ∪ E ∪ markSet X)ᶜ)
    (inter_mem
      ((isClosed_iUnion_of_finite fun b => (P.zone b).isClosed_carrier).isOpen_compl.mem_nhds
      (by simpa using fun b h => hxi (P.zone_interior b h)))
      (hfin.isClosed.isOpen_compl.mem_nhds hxQ))
  have hlt : r / 2 < W.radius := by linarith
  have hoff := hsub _ (half_pos hr) hlt.le (by linarith)
  set U := W.shrink (r / 2) (half_pos hr) hlt.le
  have hU := hW.shrink (half_pos hr) hlt.le
  have hcut : Net.CutsCleanly (markSet X) G U :=
    (hW.shrink hr hle).cutsCleanly_shrink hG.isClosed
      (fun y hy => absurd (Or.inr hy.1) (hsub r hr hle le_rfl hy.2).2) (half_pos hr)
        (half_lt_self hr)
  obtain ⟨p, hp, hpr⟩ := hU.exists_mem_rim
  have hlink : ∀ y ∈ G ∩ U.carrier, ∃ p ∈ G ∩ U.rim, Net.Linked G U y p := fun y hy =>
    ⟨p, ⟨hp.1, hpr⟩, hU.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn hy
      Subset.rfl hp⟩
  have hUV : Disjoint U.carrier V :=
    disjoint_left.2 fun y hy hyV => (hoff hy).2 (Or.inl (Or.inl hyV))
  refine h hG hG hK hKr hKc hK' hK'r hK'c U ((W.isBoundaryPoint_centrePt_iff).1 hx)
    (fun y hy => absurd (Or.inr hy.1) (hoff hy.2).2)
    (fun b => disjoint_left.2 fun y hy hy' => (hoff hy').1 (mem_iUnion.2 ⟨b, hy⟩))
    (disjoint_left.2 fun q hq hqr => (hoff (U.rim_subset_carrier hqr)).2 (Or.inl hq))
    (disjoint_left.2 fun q hq hqr => ?_) (fun q hq => ⟨?_, Iff.rfl⟩)
    (fun _ _ => Eventually.of_forall fun _ => Iff.rfl) (fun y hy hyU => ?_) hcut hcut hlink hlink
    fun _ _ _ _ => Iff.rfl
  · rcases hq with (rfl | hq) | hq
    · have hd := mem_sphere.1 hqr.2
      rw [show U.coord W.centrePt = U.centre from W.coord_centrePt, dist_self] at hd
      exact U.radius_pos.ne hd
    · exact (hoff (U.rim_subset_carrier hqr)).2 (Or.inl (Or.inl hq))
    · exact (hoff (U.rim_subset_carrier hqr)).2 (Or.inl (Or.inr hq))
  · have hne : q ≠ W.centrePt := fun e =>
      hq (e ▸ U.openPart_subset_carrier U.centrePt_mem_openPart)
    simp [hne]
  · obtain ⟨S, h1, h2, h3, h4, h5⟩ :=
      hK.division.exists_reach hG hUV hU.isPreconnected_inter_openPart hy hyU
    exact ⟨S, h1, h2, h3, h4, h5.mono (inter_subset_inter_right _ subset_union_left)⟩

/-- The divided net can be drawn in the model: around each bulk insertion it is a star in a disc
wider than the zone which has no further point of the division. -/
def Fits (P : Model D) (G V E : Set X.carrier) : Prop :=
  IsDivision (markSet X) G V E ∧ ∀ b, ∃ U : Net.Disc X.carrier,
    U.chart = (P.zone b).chart ∧ U.centre = (P.zone b).centre ∧ (P.zone b).radius < U.radius ∧
      (V ∪ E) ∩ U.carrier ⊆ {X.bulkPt b} ∧ ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G U φ

/-- **A divided net which fits is drawn**, given any carried drawing in the model. -/
theorem Fits.exists_drawing (h : Fits P G' V' E') (hdraw : CanDraw P) (hG' : Net.IsNet G')
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) :
    ∃ disc₁ K₁, IsDrawnAlong P G' V' E' disc₁ K₁ ∧ K₁.IsInRegion D ∧ ∃ M, IsCarried D K₁ M := by
  choose U hUc hUx hUr hUV m φ hφ using h.2
  set r : X.Bulk → ℝ := fun b =>
    ((P.zone b).radius + min (U b).radius (disc (X.bulkPt b)).radius) / 2
  have hr : ∀ b, (P.zone b).radius < r b ∧ r b < (U b).radius ∧
      r b < (disc (X.bulkPt b)).radius := fun b => by
    have h1 : (P.zone b).radius < min (U b).radius (disc (X.bulkPt b)).radius :=
      lt_min (hUr b) (hK.zone_lt_disc b)
    have h2 := min_le_left (U b).radius (disc (X.bulkPt b)).radius
    have h3 := min_le_right (U b).radius (disc (X.bulkPt b)).radius
    simp only [r]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hr0 : ∀ b, 0 < r b := fun b => (P.zone b).radius_pos.trans (hr b).1
  set W : X.Bulk → Net.Disc X.carrier := fun b => (U b).shrink (r b) (hr0 b) (hr b).2.1.le
  have hsub : ∀ b, (W b).carrier ⊆ (disc (X.bulkPt b)).carrier := fun b x hx => by
    obtain ⟨e1, e2⟩ := hK.zone_chart b
    have hco : (disc (X.bulkPt b)).coord = (W b).coord := by
      show _ = (U b).coord
      unfold Net.Disc.coord; rw [e1, hUc b]
    refine ⟨by rw [e1, ← hUc b]; exact hx.1, ?_⟩
    rw [mem_preimage, hco, e2, ← hUx b]
    exact closedBall_subset_closedBall (hr b).2.2.le hx.2
  have hint : ∀ b, (W b).carrier ⊆ (𝓡∂ 2).interior X.carrier := fun b =>
    (hsub b).trans (hK.inner _ (hK.bulkPt_mem_union b) (X.bulkPt_interior b))
  have hs : ∀ b, Net.IsStar G' (W b) (φ b) := fun b => (hφ b).shrink _ _
  choose F hF hexit using fun b => hK.exists_exitAngles b
  choose t ht htG htK using fun b => (hs b).exists_cut (r := (P.zone b).radius)
    ⟨(P.zone b).radius_pos.le, (hr b).1.le⟩ (hF b)
  obtain ⟨disc₁, K₁, h1, h2, h3, -⟩ := hdraw hK hKr hKc hG' h.1 (fun _ => univ)
    (fun _ _ => univ_mem) W t (fun b => ⟨hUc b, hUx b, (hr b).1, hint b,
      fun q hq => hUV b ⟨hq.1, Net.Disc.carrier_shrink_subset _ _ _ hq.2⟩,
      fun x hx => hK.zone_rest b x (hsub b hx),
      (hφ b).cutsCleanly_shrink hG'.isClosed (by simp) _ (hr b).2.1, m b, φ b, hs b⟩)
    (fun b b' hne => (hK.apart _ (hK.bulkPt_mem_union b) _ (hK.bulkPt_mem_union b')
      fun e => hne (X.bulkPt_injective e)).mono (hsub b) (hsub b'))
    fun b => ⟨ht b, fun ρ hρ => (hs b).polar_notMem hρ (polar_mem_disc (r := 0)
      (radius_lt_centre_of_interior (hint b ((W b).openPart_subset_carrier
        (W b).centrePt_mem_openPart))) le_rfl le_rfl ⟨hρ.1.le, hρ.2⟩ _)
      (htG b ρ ⟨hρ.1.le, hρ.2⟩), by
      have hco : (W b).coord = (P.zone b).coord := by
        show (U b).coord = _
        unfold Net.Disc.coord; rw [hUc b]
      rw [hco, show (W b).centre = (P.zone b).centre from hUx b]
      exact hexit b _ (htK b)⟩
  exact ⟨disc₁, K₁, h1, h2, h3⟩

/-- Two nets have drawings with equal vectors in all comparable models with small zones. -/
def IsEquivalentNet (Z : RTTheory k θ d) (P : Model D) (G G' : Set X.carrier) : Prop :=
  ∃ δ > 0, ∀ P' : Model D, P.IsShrink P' → (∀ b, (P'.zone b).radius < δ) → CanCompare Z P' →
    ∀ {V E V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier} {K K' : Network X},
      IsDrawnAlong P' G V E disc K → K.IsInRegion D → (∃ M, IsCarried D K M) →
      IsDrawnAlong P' G' V' E' disc' K' → K'.IsInRegion D → (∃ M, IsCarried D K' M) →
      HaveEqualVectors Z.map Z.unit D K K'

/-- In models with small zones the zones miss a closed set off the insertions. -/
theorem exists_zone_small (P : Model D) {S : Set X.carrier} (hS : IsClosed S)
    (hb : ∀ b, X.bulkPt b ∈ S → False) :
    ∃ δ > 0, ∀ P' : Model D, P.IsShrink P' → (∀ b, (P'.zone b).radius < δ) →
      ∀ b, Disjoint (P'.zone b).carrier S := by
  choose r hr hle hsub using fun b => (P.zone b).exists_shrink_subset
    (hS.isOpen_compl.mem_nhds (show (P.zone b).centrePt ∈ Sᶜ by
      rw [P.zone_centre]; exact hb b))
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ b, δ ≤ r b := by
    rcases isEmpty_or_nonempty X.Bulk with h | h
    · exact ⟨1, one_pos, fun b => (IsEmpty.false b).elim⟩
    · obtain ⟨b₀, hb₀⟩ := Finite.exists_min r
      exact ⟨r b₀, hr b₀, hb₀⟩
  refine ⟨δ, hδ, fun P' hP' hlt b => disjoint_left.2 fun x hx => ?_⟩
  obtain ⟨s, hs, hsle, e⟩ := hP'.2.2.2 b
  have hsr : s ≤ r b := ((congrArg Net.Disc.radius e).symm.trans_le (hlt b).le).trans (hδr b)
  exact hsub b s hs hsle hsr (e ▸ hx)

/-- In models with small zones a divided net fits. -/
theorem exists_fits (P : Model D) (hG : Net.IsNet G) (hdiv : IsDivision (markSet X) G V E) :
    ∃ δ > 0, ∀ P' : Model D, P.IsShrink P' → (∀ b, (P'.zone b).radius < δ) → Fits P' G V E := by
  have hkey : ∀ b, ∃ (ρ : ℝ) (hρ : 0 < ρ) (hle : ρ ≤ (P.zone b).radius),
      (V ∪ E) ∩ ((P.zone b).shrink ρ hρ hle).carrier ⊆ {X.bulkPt b} ∧
      ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G ((P.zone b).shrink ρ hρ hle) φ := fun b => by
    obtain ⟨Dsc, m, θ', hc, hs⟩ :=
      hG.hasStar (X.bulkPt b) (hdiv.subset (hdiv.marks (Or.inl (mem_range_self b))))
    obtain ⟨φ, r₀, hr₀, hr₀D, hstar⟩ :=
      hs.exists_star_in (P.zone b) ((P.zone_centre b).trans hc.symm)
    obtain ⟨r₁, hr₁, hr₁D, hsub⟩ := (P.zone b).exists_shrink_subset
      (U := ((V ∪ E) \ {X.bulkPt b})ᶜ)
      ((hdiv.finite.union hdiv.finite').sdiff.isClosed.isOpen_compl.mem_nhds
        (by rw [P.zone_centre]; simp))
    have hρ : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    refine ⟨min r₀ r₁, hρ, (min_le_left _ _).trans hr₀D, fun q hq => ?_, m, φ,
      hstar _ hρ _ (min_le_left _ _)⟩
    by_contra hne
    exact hsub _ hρ _ (min_le_right _ _) hq.2 ⟨hq.1, hne⟩
  choose ρ hρ hle hone hstar using hkey
  obtain ⟨δ, hδ, hδρ⟩ : ∃ δ > 0, ∀ b, δ ≤ ρ b := by
    rcases isEmpty_or_nonempty X.Bulk with h | h
    · exact ⟨1, one_pos, fun b => (IsEmpty.false b).elim⟩
    · obtain ⟨b₀, hb₀⟩ := Finite.exists_min ρ
      exact ⟨ρ b₀, hρ b₀, hb₀⟩
  refine ⟨δ, hδ, fun P' hP' hlt => ⟨hdiv, fun b => ?_⟩⟩
  obtain ⟨s, hs, hsle, e⟩ := hP'.2.2.2 b
  refine ⟨(P.zone b).shrink (ρ b) (hρ b) (hle b), ?_, ?_, (hlt b).trans_le (hδρ b), hone b,
    hstar b⟩ <;> rw [e] <;> rfl

/-- **Every net fits small zones with some division.** -/
theorem exists_division_fits (P : Model D) (hG : Net.IsNet G) (hMG : markSet X ⊆ G) :
    ∃ V E, ∃ δ > 0, ∀ P' : Model D, P.IsShrink P' → (∀ b, (P'.zone b).radius < δ) →
      Fits P' G V E := by
  obtain ⟨F, hF, hFG, hFs, hFm, hFb⟩ := hG.exists_finite_straight
  obtain ⟨E, -, hdiv, -⟩ := exists_isDivision hG (V := markSet X ∪ F) (E₀ := ∅) (Q := ∅)
    subset_union_left (((finite_range _).union (finite_range _)).union hF)
    (union_subset hMG hFG) finite_empty (fun x hx => hFs x ⟨hx.1, fun h => hx.2 (Or.inr h)⟩)
    (fun x hx => (hFb x hx).mono (inter_subset_inter_right _ subset_union_right))
    (fun x hx => (hFm x hx).mono (inter_subset_inter_right _ subset_union_right))
    finite_empty (empty_subset _) (fun x _ => by simp)
  obtain ⟨δ, hδ, h⟩ := exists_fits P hG hdiv
  exact ⟨_, E, δ, hδ, h⟩

/-- Given points may avoid the circle of a slightly larger disc. -/
theorem exists_generic_radius {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {F : Set Y} (hF : F.Finite) (W : Net.Disc Y)
    {a b : ℝ} (hab : a < b) : ∃ r ∈ Ioo a b, ∀ x ∈ F, x ∈ W.chart.source →
      dist (W.coord x) W.centre ≠ r := by
  obtain ⟨r, hr, hne⟩ := ((Ioo_infinite hab).sdiff
    (hF.image fun x => dist (W.coord x) W.centre)).nonempty
  exact ⟨r, hr, fun x hx _ e => hne ⟨x, hx, e⟩⟩

section Moves

variable (hdisc : IsDiscInvariant Z.map Z.unit D)
include hdisc

/-- **One move away from the interior marks.** -/
theorem isEquivalentNet_of_isMove {W₀ : Net.Disc X.carrier}
    (h : Net.IsMove (markSet X) G G' W₀)
    (hM : markSet X ∩ W₀.carrier ⊆ (𝓡∂ 2).boundary X.carrier) : IsEquivalentNet Z P G G' := by
  have hMfin : (markSet X).Finite := (finite_range _).union (finite_range _)
  obtain ⟨F, hF, hFG, hFs, hFm, hFb⟩ := h.left.exists_finite_straight
  obtain ⟨F', hF', hFG', hFs', -, -⟩ := h.right.exists_finite_straight
  obtain ⟨W₁, hc₁, hx₁, hR₁, -, hmove⟩ := h.exists_enlarge hMfin (lt_add_one W₀.radius)
  have hMc : markSet X ∩ W₁.carrier ⊆ {W₁.centrePt} := by
    have := (hmove W₁.radius W₁.radius_pos le_rfl hR₁.le).marks
    exact this
  obtain ⟨r, hr, hne⟩ := exists_generic_radius (hF.union hF') W₁ hR₁
  have hr0 : 0 < r := W₀.radius_pos.trans hr.1
  set W := W₁.shrink r hr0 hr.2.le
  have hW := hmove r hr0 hr.2.le hr.1.le
  have hcp : W.centrePt = W₀.centrePt := by
    show W₁.coord.symm W₁.centre = W₀.coord.symm W₀.centre
    rw [Net.Disc.coord, Net.Disc.coord, hc₁, hx₁]
  have hrimF : ∀ {S : Set X.carrier}, S ⊆ F ∪ F' → Disjoint S W.rim := fun hS =>
    disjoint_left.2 fun x hx hxr => hne x (hS hx) hxr.1 (mem_sphere.1 hxr.2)
  have hbulk : ∀ b, X.bulkPt b ∈ W.carrier → False := fun b hb => by
    have hm : X.bulkPt b ∈ markSet X := Or.inl (mem_range_self b)
    have hmc : X.bulkPt b = W₀.centrePt := hcp ▸ (hW.marks ⟨hm, hb⟩)
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (X.bulkPt_interior b)
      (hM ⟨hm, hmc ▸ W₀.openPart_subset_carrier W₀.centrePt_mem_openPart⟩)
  have hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G' := fun x hx => by
    have hx₀ : x ∉ W₀.carrier := fun hxc => hx ⟨show x ∈ W₁.chart.source by rw [hc₁]; exact hxc.1,
      mem_ball.2 (by
        show dist (W₁.coord x) W₁.centre < r
        rw [hx₁, Net.Disc.coord, hc₁]
        exact (mem_closedBall.1 hxc.2).trans_lt hr.1)⟩
    filter_upwards [W₀.isClosed_carrier.isOpen_compl.mem_nhds hx₀] with z hz
    have hz' : z ∉ W₀.openPart := fun h' => hz (W₀.openPart_subset_carrier h')
    exact ⟨fun hzG => (h.agree ▸ (⟨hzG, hz'⟩ : z ∈ G \ W₀.openPart) : z ∈ G' \ W₀.openPart).1,
      fun hzG => (h.agree.symm ▸ (⟨hzG, hz'⟩ : z ∈ G' \ W₀.openPart) : z ∈ G \ W₀.openPart).1⟩
  obtain ⟨V₀, E₀, V₁, E₁, hd₀, hd₁, hrim₀, hrim₁, hsame, hreach⟩ :=
    exists_agreeing_divisions hMfin h.left h.right h.marks_subset_left h.marks_subset_right
      hW.cuts_left hW.cuts_right hGG' hW.linked_right hF hFG hF' hFG' hFs hFs' hFm hFb
      (hrimF subset_union_left) (hrimF subset_union_right)
  obtain ⟨δ₀, hδ₀, hfit₀⟩ := exists_fits P h.left hd₀
  obtain ⟨δ₁, hδ₁, hfit₁⟩ := exists_fits P h.right hd₁
  obtain ⟨δ₂, hδ₂, hsmall⟩ := exists_zone_small P W.isClosed_carrier hbulk
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun P' hP' hlt hcomp => ?_⟩
  intro V E V' E' disc disc' K K' hK hKr hKc hK' hK'r hK'c
  obtain ⟨hexch, hdraw, hbdry, -⟩ := hcomp
  obtain ⟨d₀, K₀, hK₀, hK₀r, hK₀c⟩ :=
    (hfit₀ P' hP' fun b => (hlt b).trans_le (min_le_left _ _)).exists_drawing hdraw h.left
      hK hKr hKc
  obtain ⟨d₁, K₁, hK₁, hK₁r, hK₁c⟩ :=
    (hfit₁ P' hP' fun b => (hlt b).trans_le ((min_le_right _ _).trans
      (min_le_left _ _))).exists_drawing
      hdraw h.right hK hKr hKc
  have hzone := hsmall P' hP' fun b =>
    (hlt b).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcc : Net.CutsCleanly ∅ G W := hW.cuts_left.anti (empty_subset _)
  have hcc' : Net.CutsCleanly ∅ G' W := hW.cuts_right.anti (empty_subset _)
  have hiff : ∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim, Net.Linked G W a b ↔ Net.Linked G' W a b :=
    fun a ha b hb => hW.linked_iff a (Or.inl ha) b (Or.inl hb)
  refine ((hK.haveEqualVectors_of_net hdisc hexch hdraw hbdry.canInsert h.left hKr hKc hK₀ hK₀r
    hK₀c).trans ?_).trans (hK₁.haveEqualVectors_of_net hdisc hexch hdraw hbdry.canInsert h.right
      hK₁r hK₁c hK' hK'r hK'c)
  have hreach' : ∀ x ∈ G, x ∉ W.openPart → ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧
      S ⊆ G \ W.openPart ∧ (S ∩ (V₀ ∪ E₀)).Nonempty := fun x hx hxo => by
    obtain ⟨S, a1, a2, a3, a4, a5⟩ := hreach x hx hxo
    exact ⟨S, a1, a2, a3, a4, a5.mono (inter_subset_inter_right _ subset_union_left)⟩
  by_cases h0 : W.centre 0 = 0
  · exact hbdry h.left h.right hK₀ hK₀r hK₀c hK₁ hK₁r hK₁c W h0 hW.marks hzone hrim₀ hrim₁ hsame
      hGG' hreach' hW.cuts_left hW.cuts_right hW.linked_left hW.linked_right hiff
  · exact hK₀.haveEqualVectors_of_local hdisc hexch hdraw h.left h.right hK₀r hK₀c hK₁ hK₁r hK₁c W
      (fun x hx => by
        rw [← ModelWithCorners.compl_boundary]
        exact W.not_isBoundaryPoint (W.centred.resolve_left h0) hx)
      hzone hrim₀ hrim₁ hsame hGG' (fun x hx hxo _ => hreach' x hx hxo) hcc hcc' hW.linked_left
      hW.linked_right hiff

/-- **One move at an interior mark.** -/
theorem isEquivalentNet_of_isMarkMove {Zd : X.carrier → Net.Disc X.carrier}
    (hZd : ∀ b, (Zd (X.bulkPt b)).chart = (P.zone b).chart ∧
      (Zd (X.bulkPt b)).centre = (P.zone b).centre ∧
      ∀ x ∈ (Zd (X.bulkPt b)).carrier, P.push x = x)
    {W₀ : Net.Disc X.carrier} (h : Net.IsMarkMove Zd (markSet X) G G' W₀) :
    IsEquivalentNet Z P G G' := by
  have hMfin : (markSet X).Finite := (finite_range _).union (finite_range _)
  have hG := h.isMove.left
  have hG' := h.isMove.right
  obtain ⟨b, hb⟩ : W₀.centrePt ∈ range X.bulkPt := h.centre_mem.resolve_right fun ⟨i, hi⟩ =>
    W₀.not_isBoundaryPoint h.off_boundary
      (W₀.openPart_subset_carrier W₀.centrePt_mem_openPart) (hi ▸ X.bdryPt_boundary i)
  obtain ⟨F, hF, hFG, hFs, hFm, hFb⟩ := hG.exists_finite_straight
  obtain ⟨F', hF', hFG', hFs', -, -⟩ := hG'.exists_finite_straight
  obtain ⟨W₁, hc₁, hx₁, hR₁, -, hmove⟩ := h.exists_enlarge hMfin (lt_add_one W₀.radius)
  obtain ⟨r, hr, hne⟩ := exists_generic_radius (hF.union hF') W₁ hR₁
  have hr0 : 0 < r := W₀.radius_pos.trans hr.1
  set W := W₁.shrink r hr0 hr.2.le
  have hW := hmove r hr0 hr.2.le hr.1.le
  have hcp : W.centrePt = X.bulkPt b := by
    rw [hb]
    show W₁.coord.symm W₁.centre = W₀.coord.symm W₀.centre
    rw [Net.Disc.coord, Net.Disc.coord, hc₁, hx₁]
  have hrimF : ∀ {S : Set X.carrier}, S ⊆ F ∪ F' → Disjoint S W.rim := fun hS =>
    disjoint_left.2 fun x hx hxr => hne x (hS hx) hxr.1 (mem_sphere.1 hxr.2)
  have hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G' := fun x hx => by
    have hx₀ : x ∉ W₀.carrier := fun hxc => hx ⟨show x ∈ W₁.chart.source by rw [hc₁]; exact hxc.1,
      mem_ball.2 (by
        show dist (W₁.coord x) W₁.centre < r
        rw [hx₁, Net.Disc.coord, hc₁]
        exact (mem_closedBall.1 hxc.2).trans_lt hr.1)⟩
    filter_upwards [W₀.isClosed_carrier.isOpen_compl.mem_nhds hx₀] with z hz
    have hz' : z ∉ W₀.openPart := fun h' => hz (W₀.openPart_subset_carrier h')
    exact ⟨fun hzG =>
        (h.isMove.agree ▸ (⟨hzG, hz'⟩ : z ∈ G \ W₀.openPart) : z ∈ G' \ W₀.openPart).1,
      fun hzG =>
        (h.isMove.agree.symm ▸ (⟨hzG, hz'⟩ : z ∈ G' \ W₀.openPart) : z ∈ G \ W₀.openPart).1⟩
  obtain ⟨hWc, hWx, hWr⟩ := hW.concentric
  rw [hcp] at hWc hWx hWr
  obtain ⟨hZc, hZx, hZpush⟩ := hZd b
  have hWi : W.carrier ⊆ (𝓡∂ 2).interior X.carrier := fun x hx => by
    rw [← ModelWithCorners.compl_boundary]
    exact W.not_isBoundaryPoint hW.off_boundary hx
  have hpush : ∀ x ∈ W.carrier, ∀ᶠ y in 𝓝 x, P.push y = y := fun x hx => by
    have hxZ : x ∈ (Zd (X.bulkPt b)).openPart := by
      refine ⟨hWc ▸ hx.1, ?_⟩
      rw [mem_preimage, show (Zd (X.bulkPt b)).coord = W.coord by unfold Net.Disc.coord; rw [hWc],
        ← hWx]
      exact mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hWr)
    filter_upwards [(Zd (X.bulkPt b)).isOpen_openPart.mem_nhds hxZ] with y hy
    exact hZpush y ((Zd (X.bulkPt b)).openPart_subset_carrier hy)
  obtain ⟨V₀, E₀, V₁, E₁, hd₀, hd₁, hrim₀, hrim₁, hsame, hreach⟩ :=
    exists_agreeing_divisions hMfin hG hG' h.isMove.marks_subset_left h.isMove.marks_subset_right
      hW.isMove.cuts_left hW.isMove.cuts_right hGG' hW.isMove.linked_right hF hFG hF' hFG' hFs
      hFs' hFm hFb (hrimF subset_union_left) (hrimF subset_union_right)
  obtain ⟨t, hmiss, hsing, harc, hcon⟩ := hW.gap
  obtain ⟨ρ₀, hρ₀, hρ₀x⟩ : ∃ ρ₀ > 0,
      ∀ x ∈ G' ∩ W.carrier ∩ W.radial t, ρ₀ ≤ dist (W.coord x) W.centre := by
    by_cases hne' : (G' ∩ W.carrier ∩ W.radial t).Nonempty
    · obtain ⟨x, hx⟩ := hne'
      obtain ⟨ρ, hρ, he⟩ := hx.2
      refine ⟨ρ, hρ, fun y hy => ?_⟩
      rw [hsing hy hx, ← he, Net.dist_polar, abs_of_pos hρ]
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne'⟩
  obtain ⟨δ₀, hδ₀, hfit₀⟩ := exists_fits P hG hd₀
  obtain ⟨δ₁, hδ₁, hfit₁⟩ := exists_fits P hG' hd₁
  have hS : IsClosed (W.carrier \ (P.zone b).openPart) :=
    W.isClosed_carrier.sdiff (P.zone b).isOpen_openPart
  obtain ⟨δ₂, hδ₂, hsmall⟩ := exists_zone_small P hS fun b' hb' => by
    have := hW.isMove.marks ⟨Or.inl (mem_range_self b'), hb'.1⟩
    rw [mem_singleton_iff, hcp] at this
    obtain rfl := X.bulkPt_injective this
    exact hb'.2 (P.zone_centre b' ▸ (P.zone b').centrePt_mem_openPart)
  refine ⟨min (min δ₀ δ₁) (min δ₂ (min ρ₀ W.radius)), lt_min (lt_min hδ₀ hδ₁)
    (lt_min hδ₂ (lt_min hρ₀ W.radius_pos)), fun P' hP' hlt hcomp => ?_⟩
  intro V E V' E' disc disc' K K' hK hKr hKc hK' hK'r hK'c
  obtain ⟨hexch, hdraw, hbdry, hmark⟩ := hcomp
  have hlt' : ∀ b', ((P'.zone b').radius < δ₀ ∧ (P'.zone b').radius < δ₁) ∧
      (P'.zone b').radius < δ₂ ∧ (P'.zone b').radius < ρ₀ ∧
        (P'.zone b').radius < W.radius := fun b' => by
    simpa [lt_min_iff] using hlt b'
  obtain ⟨d₀, K₀, hK₀, hK₀r, hK₀c⟩ :=
    (hfit₀ P' hP' fun b => (hlt' b).1.1).exists_drawing hdraw hG hK hKr hKc
  obtain ⟨d₁, K₁, hK₁, hK₁r, hK₁c⟩ :=
    (hfit₁ P' hP' fun b => (hlt' b).1.2).exists_drawing hdraw hG' hK hKr hKc
  refine ((hK.haveEqualVectors_of_net hdisc hexch hdraw hbdry.canInsert hG hKr hKc hK₀ hK₀r
    hK₀c).trans ?_).trans (hK₁.haveEqualVectors_of_net hdisc hexch hdraw hbdry.canInsert hG'
      hK₁r hK₁c hK' hK'r hK'c)
  have hpush' : P'.push = P.push := hP'.2.2.1
  have hzones := hP'.2.2.2
  obtain ⟨s, hs, hsle, hzb⟩ := hzones b
  refine hmark hG hG' hK₀ hK₀r hK₀c hK₁ hK₁r hK₁c b W (by rw [hzb]; exact hWc.trans hZc)
    (by rw [hzb]; exact hWx.trans hZx) (hlt' b).2.2.2 hW.off_boundary
    (fun x hx => by rw [hpush']; exact hpush x hx) hW.isMove.marks (fun b' hb' => ?_)
    hrim₀ hrim₁ hsame hGG' (fun x hx hxo => ?_) hW.isMove.cuts_left hW.isMove.cuts_right
    hW.linked_left hW.linked_right
    ⟨t, hmiss, hsing, fun x hx => ⟨(hlt' b).2.2.1.trans_le (hρ₀x x hx), harc x hx⟩, hcon⟩
  · refine disjoint_left.2 fun x hx hxW => ?_
    refine disjoint_left.1 (hsmall P' hP' (fun c => (hlt' c).2.1) b') hx ⟨hxW, fun hxz => ?_⟩
    · obtain ⟨s', hs', hsle', hzb'⟩ := hzones b'
      exact disjoint_left.1 (P.zone_disjoint b' b hb')
        (Net.Disc.carrier_shrink_subset _ _ _ (hzb' ▸ hx)) ((P.zone b).openPart_subset_carrier hxz)
  · obtain ⟨S, a1, a2, a3, a4, a5⟩ := hreach x hx hxo
    exact ⟨S, a1, a2, a3, a4, a5.mono (inter_subset_inter_right _ subset_union_left)⟩

/-- **Independence of the net**: nets related by moves near the marks have drawings with equal
vectors in all models with small zones. -/
theorem isEquivalentNet_of_relatedNear {Zd : X.carrier → Net.Disc X.carrier}
    (hZd : ∀ b, (Zd (X.bulkPt b)).chart = (P.zone b).chart ∧
      (Zd (X.bulkPt b)).centre = (P.zone b).centre ∧
      ∀ x ∈ (Zd (X.bulkPt b)).carrier, P.push x = x)
    (h : Net.RelatedNear Zd (markSet X) G G') (hG : Net.IsNet G) (hMG : markSet X ⊆ G) :
    IsEquivalentNet Z P G G' := by
  suffices ((Net.IsNet G ∧ markSet X ⊆ G) ↔ (Net.IsNet G' ∧ markSet X ⊆ G')) ∧
      (Net.IsNet G → markSet X ⊆ G → IsEquivalentNet Z P G G') from this.2 hG hMG
  clear hG hMG
  induction h with
  | rel G G' h =>
    obtain ⟨W, h⟩ := h
    have hmove : Net.IsMove (markSet X) G G' W := h.elim And.left fun h => h.isMove
    refine ⟨iff_of_true ⟨hmove.left, hmove.marks_subset_left⟩
      ⟨hmove.right, hmove.marks_subset_right⟩, fun _ _ => ?_⟩
    rcases h with ⟨h, hM⟩ | h
    exacts [isEquivalentNet_of_isMove hdisc h hM,
      isEquivalentNet_of_isMarkMove hdisc hZd h]
  | refl G =>
    refine ⟨Iff.rfl, fun hG _ => ⟨1, one_pos, fun P' _ _ hcomp => ?_⟩⟩
    intro V E V' E' disc disc' K K' hK hKr hKc hK' hK'r hK'c
    obtain ⟨hexch, hdraw, hbdry, -⟩ := hcomp
    exact hK.haveEqualVectors_of_net hdisc hexch hdraw hbdry.canInsert hG hKr hKc hK' hK'r hK'c
  | symm G G' _ ih =>
    refine ⟨ih.1.symm, fun hG hM => ?_⟩
    obtain ⟨hG', hM'⟩ := ih.1.2 ⟨hG, hM⟩
    obtain ⟨δ, hδ, h'⟩ := ih.2 hG' hM'
    exact ⟨δ, hδ, fun P' hP' hlt hcomp _ _ _ _ _ _ _ _ hK hKr hKc hK' hK'r
      hK'c => (h' P' hP' hlt hcomp hK' hK'r hK'c hK hKr hKc).symm⟩
  | trans G G₁ G₂ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hG hM => ?_⟩
    obtain ⟨hG₁, hM₁⟩ := ih₁.1.1 ⟨hG, hM⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁.2 hG hM
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂.2 hG₁ hM₁
    obtain ⟨V₁, E₁, δ₃, hδ₃, hfit⟩ := exists_division_fits P hG₁ hM₁
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun P' hP' hlt hcomp => ?_⟩
    intro V E V' E' disc disc' K K' hK hKr hKc hK' hK'r hK'c
    have hlt' : ∀ b, (P'.zone b).radius < δ₁ ∧ (P'.zone b).radius < δ₂ ∧
        (P'.zone b).radius < δ₃ := fun b => by simpa [lt_min_iff] using hlt b
    obtain ⟨d, N, hN, hNr, hNc⟩ := (hfit P' hP' fun b => (hlt' b).2.2).exists_drawing
      hcomp.draw hG₁ hK hKr hKc
    exact (h₁ P' hP' (fun b => (hlt' b).1) hcomp hK hKr hKc hN hNr hNc).trans
      (h₂ P' hP' (fun b => (hlt' b).2.1) hcomp hN hNr hNc hK' hK'r hK'c)

end Moves

end DefectTQFT.FRS

end
