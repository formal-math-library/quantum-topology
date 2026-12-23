import Canon.Lemmas.Checks.FockGoncharov.BoundaryPush
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.BoundaryCorners
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The rotation of the special points as a motion of the surface

Goncharov and Shen define the rotation `r` on framed local systems by turning the surface near its
boundary so that each special point moves to the next one, and carrying the framing along.  The
relation `FockGoncharov.IsRotationImage` describes the new flags by transport along the boundary
intervals.  Here the two are compared: the image under any such motion of the surface is isomorphic
to every rotation image.

## Main definitions and statements

* `Checks.BoundaryRotation.closedSide`: a side of a face with its ends.
* `Checks.BoundaryRotation.IsRotation`: an isotopy of the surface that moves each special point to
  the next one.
* `Checks.BoundaryRotation.isIsomorphic_pushforward`: its effect on framed local systems.
-/

open CategoryTheory Checks.BoundaryPush Filter FockGoncharov GarsideBaxter.DonaldsonThomas Set
  Surface TopManifold Topology
open scoped MatrixGroups unitInterval

noncomputable section

namespace Checks.BoundaryRotation

universe u v

section Transport

variable {X G : Type*} [TopologicalSpace X] [Group G] (ρ : FundamentalGroupoid X ⥤ SingleObj G)

/-- Paths with the same points have the same transport. -/
theorem transport_congr {a b a' b' : X} {γ : Path a b} {γ' : Path a' b'} (h : ∀ t, γ t = γ' t) :
    transport ρ γ = transport ρ γ' := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  rw [Path.ext (funext h)]

/-- The transport along a path made of two. -/
theorem transport_trans {a b c : X} (γ : Path a b) (δ : Path b c) :
    transport ρ (γ.trans δ) = transport ρ δ * transport ρ γ := by
  rw [transport_eq_classTransport, Path.Homotopic.Quotient.mk_trans, classTransport_trans]
  rfl

/-- The transport of homotopic paths. -/
theorem transport_eq_of_homotopic {a b : X} {γ δ : Path a b} (h : γ.Homotopic δ) :
    transport ρ γ = transport ρ δ :=
  congrArg (classTransport ρ) (Path.Homotopic.Quotient.eq.2 h)

/-- The transport along the part of a curve from the parameter `a` to `b`. -/
def along (s : C(ℝ, X)) (a b : ℝ) : G :=
  transport ρ ((Path.segment a b).map s.continuous)

/-- All paths within the curve have that transport. -/
theorem transport_eq_along (s : C(ℝ, X)) {a b : ℝ} (δ : Path a b) {x y : X} {γ : Path x y}
    (h : ∀ t, γ t = s (δ t)) : transport ρ γ = along ρ s a b :=
  (transport_congr ρ (γ' := δ.map s.continuous) h).trans <| transport_eq_of_homotopic ρ <|
    (SimplyConnectedSpace.paths_homotopic δ (Path.segment a b)).map s

/-- The transports along two parts that follow each other. -/
theorem along_mul (s : C(ℝ, X)) (a b c : ℝ) : along ρ s b c * along ρ s a b = along ρ s a c := by
  rw [along, along, ← transport_trans]
  exact transport_eq_along ρ s ((Path.segment a b).trans (Path.segment b c)) fun t => by
    rw [← Path.map_trans]
    rfl

end Transport

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} [CompactSpace M] [T2Space M]

/-- The side `k` of the face `f` with its ends: the point at the parameter `t` of the open unit
interval, the corner `k` before it and the corner `k + 1` after it. -/
def closedSide (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (f : F) (k : Fin 3) (t : ℝ) : M :=
  if h : 0 < t ∧ t < 1 then T.faceMap f ⟨sideAt k t, sideAt_mem k h.1 h.2⟩
  else if t ≤ 0 then cornerPoint T (f, k) else cornerPoint T (f, k + 1)

variable (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (f : F) (k : Fin 3)

/-- At a parameter between zero and one the closed side is at the point of the side with this
parameter. -/
theorem closedSide_of_mem {t : ℝ} (h : 0 < t ∧ t < 1) :
    closedSide T f k t = T.faceMap f ⟨sideAt k t, sideAt_mem k h.1 h.2⟩ :=
  dif_pos h

/-- At the parameters up to zero the closed side is at the corner `k`. -/
theorem closedSide_of_nonpos {t : ℝ} (h : t ≤ 0) : closedSide T f k t = cornerPoint T (f, k) := by
  rw [closedSide, dif_neg fun h' => h.not_gt h'.1, if_pos h]

/-- At the parameters from one on the closed side is at the corner `k + 1`. -/
theorem closedSide_of_one_le {t : ℝ} (h : 1 ≤ t) :
    closedSide T f k t = cornerPoint T (f, k + 1) := by
  rw [closedSide, dif_neg fun h' => h.not_gt h'.2, if_neg (one_pos.trans_le h).not_ge]

/-- The side with its ends is a curve. -/
theorem continuous_closedSide : Continuous (closedSide T f k) := by
  have hcont : Continuous fun t : ℝ => sideAt k t :=
    continuous_pi fun i => by unfold sideAt; split_ifs <;> fun_prop
  have hend : ∀ (t₀ : ℝ) (i : Fin 3), sideAt k t₀ = Pi.single i 1 →
      closedSide T f k t₀ = cornerPoint T (f, i) →
      (∀ᶠ t in 𝓝 t₀, (0 < t ∧ t < 1) ∨ closedSide T f k t = cornerPoint T (f, i)) →
      ContinuousAt (closedSide T f k) t₀ := by
    intro t₀ i h1 h2 h3
    rw [ContinuousAt, h2]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 (tendsto_cornerPoint T f i hU)
    refine mem_map.2 ?_
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (h1 ▸ hV), h3] with t ht ht'
    rcases ht' with h | h
    · rw [mem_preimage, closedSide_of_mem T f k h]
      exact hVU ht
    · rw [mem_preimage, h]
      exact mem_of_mem_nhds hU
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  rcases lt_trichotomy t₀ 0 with h | rfl | h
  · refine continuousAt_const.congr (f := fun _ => (cornerPoint T (f, k) : M)) ?_
    exact (eventually_lt_nhds h).mono fun t ht => (closedSide_of_nonpos T f k ht.le).symm
  · refine hend 0 k (by funext i; fin_cases k <;> fin_cases i <;> simp [sideAt])
      (closedSide_of_nonpos T f k le_rfl) ?_
    filter_upwards [Iio_mem_nhds one_pos] with t ht
    exact (lt_or_ge 0 t).imp (fun h => ⟨h, ht⟩) (closedSide_of_nonpos T f k)
  rcases lt_trichotomy t₀ 1 with h' | rfl | h'
  · have ho : IsOpen {t : ℝ | 0 < t ∧ t < 1} := isOpen_Ioo
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (ho.mem_nhds ⟨h, h'⟩)
    have hc : Continuous fun t : {t : ℝ | 0 < t ∧ t < 1} =>
        (T.faceMap f ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩ : M) :=
      continuous_subtype_val.comp ((T.continuous_faceMap f).comp
        ((hcont.comp continuous_subtype_val).subtype_mk _))
    exact hc.congr fun t => (closedSide_of_mem T f k t.2).symm
  · refine hend 1 (k + 1) (by funext i; fin_cases k <;> fin_cases i <;> simp [sideAt])
      (closedSide_of_one_le T f k le_rfl) ?_
    filter_upwards [Ioi_mem_nhds one_pos] with t ht
    exact (lt_or_ge t 1).imp (fun h => ⟨ht, h⟩) (closedSide_of_one_le T f k)
  · refine continuousAt_const.congr (f := fun _ => (cornerPoint T (f, k + 1) : M)) ?_
    exact (eventually_gt_nhds h').mono fun t ht => (closedSide_of_one_le T f k ht.le).symm

variable {T f k} in
/-- A segment of the face that starts on the side and ends in its midpoint runs along the side. -/
theorem faceMap_trianglePath {a : ℝ} (ha : 0 < a ∧ a < 1) {y : idealTriangle}
    (hy : (y : Fin 3 → ℝ) = sideAt k a) (t : I) :
    (T.faceMap f (trianglePath y (triangleMid k) t) : M) =
      closedSide T f k (Path.segment a (1 / 2) t) := by
  have ht := t.2
  have h : 0 < (1 - (t : ℝ)) * a + t * (1 / 2) ∧ (1 - (t : ℝ)) * a + t * (1 / 2) < 1 := by
    constructor <;> nlinarith [ht.1, ht.2]
  have e : Path.segment a (1 / 2) t = (1 - (t : ℝ)) * a + t * (1 / 2) := by
    simp [Path.segment, AffineMap.lineMap_apply]
    ring
  rw [e, closedSide_of_mem T f k h]
  congr 2
  refine Subtype.ext ?_
  show (1 - (t : ℝ)) • (y : Fin 3 → ℝ) + (t : ℝ) • sideAt k (1 / 2) = _
  rw [hy]
  funext i
  simp only [sideAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

variable {T f k} in
/-- Points of the side that tend to one of its ends. -/
theorem exists_tendsto_end {e : ℝ} {i : Fin 3} (h : e = 0 ∧ i = k ∨ e = 1 ∧ i = k + 1) :
    ∃ (c : ℝ → ℝ) (w : ℝ → idealTriangle), Tendsto c (𝓝[>] 0) (𝓝 e) ∧
      Tendsto w (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < c t ∧ c t < 1) ∧ (w t : Fin 3 → ℝ) = sideAt k (c t) := by
  obtain ⟨v, w, hv, hw, hvw⟩ := exists_sidePoints_tendsto k k
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := Ioo_mem_nhdsGT one_pos
  have h0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨id, v, h0, hv, (h1.and hvw).mono fun t ht => ⟨ht.1, ht.2.1⟩⟩
  · exact ⟨fun t => 1 - t, w, by simpa using h0.const_sub 1, hw, (h1.and hvw).mono fun t ht =>
      ⟨⟨sub_pos.2 ht.1.2, sub_lt_self _ ht.1.1⟩, ht.2.2⟩⟩

/-- An isotopy `H` of the surface is a **rotation of the special points by one**: it fixes the
punctures and moves each special point along a boundary interval to the next one, from the corner
`k + 1` of a face to its corner `k`. -/
structure IsRotation (H : C(M × I, M)) : Prop where
  /-- It starts at the identity. -/
  apply_zero (x : M) : H (x, 0) = x
  /-- At each time it is a bijection of the compact surface, hence a homeomorphism. -/
  bijective (t : I) : Function.Bijective fun x => H (x, t)
  /-- It fixes the punctures. -/
  apply_puncture : ∀ p ∈ punctures P, ∀ t, H (p, t) = p
  /-- It carries the end of each boundary interval along the interval to its start. -/
  exists_track (f : F) (k : Fin 3) : T.IsBoundaryEdge (T.side f k) → ∃ u : C(I, ℝ),
    u 0 = 1 ∧ u 1 = 0 ∧ ∀ t, H (cornerPoint T (f, k + 1), t) = closedSide T f k (u t)

variable {T} {L L' : FramedLocalSystem K m P} [ChartedSpace (EuclideanHalfSpace 2) M]

variable {f k} in
/-- The flags near an end of a side are those carried there along the side. -/
theorem exists_flag_eq (L : FramedLocalSystem K m P)
    {ρ : FundamentalGroupoid ↥(punctures P)ᶜ ⥤ SingleObj PGL(m, K)}
    (hρ : ∀ ⦃x y⦄ (γ : Path x y),
      transport ρ (γ.map (inclusion P).continuous) = transport L.localSystem γ)
    {s : C(ℝ, ↥(punctures P)ᶜ)} (hs : ∀ t, (s t : M) = closedSide T f k t) {e : ℝ} {i : Fin 3}
    (h : e = 0 ∧ i = k ∨ e = 1 ∧ i = k + 1) {A : Flag K m}
    (hA : IsCornerFlag T L f i (triangleMid k) A) :
    ∃ V ∈ 𝓝 (cornerPoint T (f, i) : M), ∀ q (γ : Path (s e) (inclusion P q)),
      (∀ t, (γ t : M) ∈ V) →
        L.flag (cornerPoint T (f, i)) q = (transport ρ γ * along ρ s (1 / 2) e) • A := by
  have hM : IsTopologicalManifold 2 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  obtain ⟨p, hp, hA⟩ := hA
  obtain rfl := eq_cornerPoint hp
  obtain ⟨V, hV, hflat⟩ := exists_flat hM L hρ (cornerPoint T (f, i))
  refine ⟨V, hV, fun q γ hγ => ?_⟩
  obtain ⟨c, w, hc, hw, hcw⟩ := exists_tendsto_end h
  have hse : (s e : M) = cornerPoint T (f, i) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hs, closedSide_of_nonpos T f _ le_rfl]
    · rw [hs, closedSide_of_one_le T f _ le_rfl]
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 ((continuous_subtype_val.comp
    s.continuous).continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (s e : M) by rwa [hse]))
  obtain ⟨t, ⟨⟨hc01, hwt⟩, hAt⟩, hct⟩ := ((hcw.and (hw.eventually hA)).and
    (hc.eventually (Metric.ball_mem_nhds e hε))).exists
  have hst : s (c t) = inclusion P (T.faceMap f (w t)) := Subtype.ext <| by
    rw [hs, closedSide_of_mem T f k hc01]
    exact congrArg (fun y => (T.faceMap f y : M)) (Subtype.ext hwt.symm)
  have e1 : transport L.localSystem ((trianglePath (w t) (triangleMid k)).map
      (T.faceC f).continuous) = along ρ s (c t) (1 / 2) := by
    rw [← hρ]
    exact transport_eq_along ρ s (Path.segment _ _) fun r =>
      Subtype.ext ((faceMap_trianglePath hc01 hwt r).trans (hs _).symm)
  let δ := ((Path.segment (c t) e).map s.continuous).trans γ
  have hδ : ∀ r, (δ r : M) ∈ V := fun r => by
    have hr : δ r ∈ range δ := mem_range_self r
    rw [Path.trans_range] at hr
    rcases hr with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    · refine hεV ((convex_ball e ε).segment_subset hct (Metric.mem_ball_self hε) ?_)
      rw [← Path.range_segment]
      exact mem_range_self r
    · exact hγ r
  have e2 : transport ρ (δ.cast hst.symm rfl) = transport ρ γ * along ρ s (c t) e :=
    (transport_congr ρ (γ := δ.cast hst.symm rfl) (γ' := δ) fun _ => rfl).trans
      (transport_trans ρ _ _)
  rw [hflat (T.faceMap f (w t)) q (δ.cast hst.symm rfl) hδ, e2, hAt, e1, smul_smul, mul_assoc,
    along_mul]

/-- **The rotation image is the image under a rotation of the surface.** -/
theorem isIsomorphic_pushforward {H : C(M × I, M)} (hH : IsRotation T H) {h : M ≃ₜ M}
    (hh : ∀ x, H (x, 1) = h x) (hP : ∀ x, h x ∈ P ↔ x ∈ P) (hL : IsRotationImage T L L') :
    (L.pushforward h hP).IsIsomorphic L' := by
  have hM : IsTopologicalManifold 2 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  obtain ⟨ρ, hρ⟩ := exists_extension hM L.localSystem
  have hρ' : ∀ ⦃x y⦄ (γ : Path x y),
      transport ρ (γ.map (inclusion P).continuous) = transport L'.localSystem γ := by
    rw [hL.1]; exact hρ
  have hQ : ∀ x ∉ punctures P, ∀ t, H (x, t) ∉ punctures P := fun x hx t ht =>
    hx ((hH.bijective t).1 (hH.apply_puncture _ ht t) ▸ ht)
  let h' := FramedLocalSystem.restrictHomeomorph h hP
  let g : C(↥(punctures P)ᶜ, ↥(punctures P)ᶜ) :=
    ⟨fun x => ⟨h x, hh x ▸ hQ x x.2 1⟩, by fun_prop⟩
  let η : (ContinuousMap.id ↥(punctures P)ᶜ).Homotopy g :=
    { toFun := fun z => ⟨H (z.2, z.1), hQ z.2 z.2.2 z.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (hH.apply_zero x)
      map_one_left := fun x => Subtype.ext (hh x) }
  -- the isotopy carries paths along
  have hnat : ∀ {x y : ↥(punctures P)ᶜ} (γ : Path x y), transport ρ (η.evalAt y) * transport ρ γ =
      transport ρ (γ.map g.continuous) * transport ρ (η.evalAt x) := fun {x y} γ =>
    (transport_trans ρ γ (η.evalAt y)).symm.trans <| (transport_eq_of_homotopic ρ
      (Path.Homotopic.map_trans_evalAt η γ)).trans (transport_trans ρ _ _)
  refine ⟨fun z => transport ρ (η.evalAt (inclusion P (h'.symm z))), fun x y γ => ?_, fun p => ?_⟩
  · rw [eq_mul_inv_iff_mul_eq, ← hρ']
    refine (Eq.trans ?_ (hnat ((γ.map h'.symm.continuous).map (inclusion P).continuous)).symm).trans
      (congrArg _ (hρ _))
    congr 1
    exact transport_congr ρ fun t => Subtype.ext (h.apply_symm_apply _).symm
  suffices key : ∀ p₀ : P, h p₀ = p → ∀ᶠ q in comap Subtype.val (𝓝 (p₀ : M)), L'.flag p (h' q) =
      transport ρ (η.evalAt (inclusion P q)) • L.flag p₀ q by
    have ht : Tendsto h'.symm (comap Subtype.val (𝓝 (p : M))) (comap Subtype.val (𝓝 (h.symm p))) :=
      tendsto_comap_iff.2 ((h.symm.continuous.tendsto _).comp tendsto_comap)
    exact (ht.eventually (key ⟨h.symm p, (hP _).1 (by simp)⟩ (h.apply_symm_apply _))).mono
      fun z hz => by rwa [h'.apply_symm_apply] at hz
  intro p₀ hp₀
  by_cases hp : (p : M) ∈ boundary 2 M
  · obtain ⟨f, k, hb, rfl⟩ := exists_boundaryEdge_start (T := T) hp
    obtain ⟨u, hu0, hu1, hu⟩ := hH.exists_track f k hb
    obtain rfl : p₀ = cornerPoint T (f, k + 1) := Subtype.ext <| h.injective <| hp₀.trans <| by
      rw [← hh, hu, hu1, closedSide_of_nonpos T f k le_rfl]
    obtain ⟨A, hA, hA'⟩ := hL.2.2 f k hb
    -- the side as a curve off the punctures
    let s : C(ℝ, ↥(punctures P)ᶜ) := ⟨fun t => ⟨closedSide T f k t, fun ht => by
      by_cases h : 0 < t ∧ t < 1
      · exact (T.faceMap f ⟨sideAt k t, sideAt_mem k h.1 h.2⟩).2 (closedSide_of_mem T f k h ▸ ht.1)
      rcases le_or_gt t 0 with h0 | h0
      · exact ht.2 (closedSide_of_nonpos T f k h0 ▸ (cornerPoint_mem_boundary hb).1)
      · exact ht.2 (closedSide_of_one_le T f k (not_lt.1 fun h1 => h ⟨h0, h1⟩) ▸
          (cornerPoint_mem_boundary hb).2)⟩, (continuous_closedSide T f k).subtype_mk _⟩
    have hs0 : (s 0 : M) = cornerPoint T (f, k) := closedSide_of_nonpos T f k le_rfl
    have hs1 : (s 1 : M) = cornerPoint T (f, k + 1) := closedSide_of_one_le T f k le_rfl
    have hgs : s 0 = g (s 1) := Subtype.ext <| by
      rw [hs0, ← hp₀, ← hs1]
      rfl
    obtain ⟨V, hV, hflat⟩ := exists_flag_eq L hρ (s := s) (fun _ => rfl) (.inr ⟨rfl, rfl⟩) hA
    obtain ⟨V', hV', hflat'⟩ := exists_flag_eq L' hρ' (s := s) (fun _ => rfl) (.inl ⟨rfl, rfl⟩) hA'
    -- the special point runs along the side
    have hη : transport ρ (η.evalAt (s 1)) = along ρ s 1 0 :=
      transport_eq_along ρ s (δ := ⟨u, hu0, hu1⟩) fun t => Subtype.ext <| by
        show H (s 1, t) = _
        rw [hs1]
        exact hu t
    -- short paths from the special point
    have := hM.locallyPathConnectedSpace
    have := ((P.finite_toSet.subset fun _ h => h.1 :
      (punctures P).Finite).isClosed.isOpen_compl).locallyPathConnectedSpace
    obtain ⟨W, ⟨hW, hWc⟩, hWV⟩ := (LocallyPathConnectedSpace.path_connected_basis (s 1)).mem_iff.1
      (inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds (by rwa [hs1]))
        ((h.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
          (by rwa [Function.comp_apply, hs1, hp₀])) :
        {x : ↥(punctures P)ᶜ | (x : M) ∈ V ∧ h x ∈ V'} ∈ 𝓝 (s 1))
    obtain ⟨W', hW', hWW'⟩ := mem_nhds_subtype _ _ _ |>.1 hW
    filter_upwards [preimage_mem_comap (hs1 ▸ hW')] with q hq
    obtain ⟨κ, hκ⟩ := hWc.joinedIn (s 1) (mem_of_mem_nhds hW) (inclusion P q) (hWW' hq)
    let τ : Path (s 0) (inclusion P (h' q)) := (κ.map g.continuous).cast hgs rfl
    have hτ : transport ρ τ = transport ρ (κ.map g.continuous) := transport_congr ρ fun _ => rfl
    rw [hflat q κ fun t => (hWV (hκ t)).1, hflat' (h' q) τ fun t => (hWV (hκ t)).2, smul_smul,
      hτ, ← mul_assoc, hnat, hη, mul_assoc, along_mul]
  · have hpQ : (p : M) ∈ punctures P := ⟨p.2, hp⟩
    have hp1 : h p = p := (hh _).symm.trans (hH.apply_puncture _ hpQ 1)
    obtain rfl : p₀ = p := Subtype.ext (h.injective (hp₀.trans hp1.symm))
    obtain ⟨V, hV, hflat⟩ := exists_flat hM L hρ p₀
    have hnear : ∀ᶠ x in 𝓝 (p₀ : M), ∀ t ∈ (univ : Set I), H (x, t) ∈ V :=
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
        H.continuous.continuousAt.preimage_mem_nhds (by rwa [hH.apply_puncture _ hpQ t])
    have ht : Tendsto h' (comap Subtype.val (𝓝 (p₀ : M))) (comap Subtype.val (𝓝 (p₀ : M))) := by
      refine tendsto_comap_iff.2 ?_
      have := (h.continuous.tendsto (p₀ : M)).comp (tendsto_comap (f := (Subtype.val :
        ↥((P : Set M)ᶜ) → M)))
      rwa [hp1] at this
    filter_upwards [preimage_mem_comap hnear, ht.eventually (hL.2.1 p₀ hp)] with q hq hq'
    exact hq'.trans (hflat q (h' q) (η.evalAt (inclusion P q)) fun t => hq t trivial)

end Checks.BoundaryRotation
