/-
Sheets spread over clear plane sets of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripClear
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSheets

/-!
# Spreading a sheet

Over a layout in strips a sheet stays off both families of circles along clear sets of a strip,
changes to the other sheet across a short upper arc which carries a loop, and on the far part of a
strip is joined to the pole.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.allowed`: the equator's preimage off the circles.
* `FloerAnalysis.BDC.StripLayout.IsMarked`: a place on a sheet in a given set.

## Main results

* `FloerAnalysis.BDC.StripLayout.isMarked_of_isClear`,
  `FloerAnalysis.BDC.StripLayout.isMarked_cross`, `FloerAnalysis.BDC.StripLayout.isMarked_far`.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X} {s : Fin 2 → C(L.data.upperOff, Y)}
  {α β : Fin g → Circle → Y}

/-- The part of the cover over the equator off both families of circles. -/
def allowed (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (α β : Fin g → Circle → Y) :
    Set Y :=
  π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a))

variable {L}

/-- A point over a point off the arcs and loops is allowed; it may lie over a short upper arc
which carries a loop. -/
theorem mem_allowed_of_off (hc : L.IsStripCircles π root s α β) {x : X} {z : ℂ}
    (hz : z ∈ strip (L.turn x) (L.num x))
    (hlow : ∀ r : LowerRole (L.num x), r ≠ .gap → z ∉ lowerArc (L.turn x) r) (hgap : z ∉ gapRim)
    (hrim : ∀ r : UpperRole (L.num x), r ≠ .south → z ∉ upperRim (L.turn x) r)
    (hup : z ∈ upperSet (L.turn x) (L.num x) →
      ∃ r : UpperRole (L.num x), r ≠ .south ∧ z ∈ upperArc (L.turn x) r)
    {y : Y} (hy : π y = L.stripPoint x z) : y ∈ allowed π α β := by
  refine ⟨(hy ▸ equatorPoint_mem_equator _ : π y ∈ equator), ?_⟩
  rintro (h | h)
  · obtain ⟨x', z', e, h'⟩ := hc.alpha_over y h
    have hz' : z' ∈ strip (L.turn x') (L.num x') := by
      rcases h' with h' | ⟨r, -, -, h'⟩
      exacts [gapDisc_subset_strip h'.1, lowerArc_subset_strip r h']
    obtain ⟨rfl, rfl⟩ := L.place_inj hz hz' (equatorPoint_injective (hy.symm.trans e))
    rcases h' with h' | ⟨r, hr, -, h'⟩
    exacts [hgap h', hlow r hr h']
  · rcases hc.beta_over y h with ⟨i, -, hi, hmem⟩ | ⟨x', r, z', hr, hz'', e⟩
    · replace hmem : L.place x z ∈ L.data.upper i :=
        equatorPoint_injective.mem_set_image.1 (hy ▸ hmem :)
      obtain ⟨r, hr, hzr⟩ := hup (L.mem_upperSet_of_mem_upper hz hmem)
      refine hi x r hr ?_
      by_contra hne
      exact disjoint_left.1 (L.data.disjoint_upper hne) hmem
        (L.upper_eq x r ▸ mem_image_of_mem _ hzr)
    · obtain ⟨rfl, rfl⟩ := L.place_inj hz (upperDisc_subset_strip r hz''.1)
        (equatorPoint_injective (hy.symm.trans e))
      exact hrim r hr hz''

/-- A clear point is allowed on its sheet. -/
theorem sheet_mem_allowed (hc : L.IsStripCircles π root s α β)
    (hs : ∀ i y, π (s i y) = (y : sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y) {x : X} {i : Fin 2}
    {z : ℂ} (h : IsClear (L.turn x) (L.num x) i z) (hz : L.stripPoint x z ∈ L.data.upperOff) :
    s i ⟨_, hz⟩ ∈ allowed π α β := by
  have hinj : ∀ {j}, s i ⟨_, hz⟩ = s j ⟨_, hz⟩ → j = i := fun {j} e =>
    (L.sheet_injective hne _ e).symm
  refine ⟨show π (s i ⟨_, hz⟩) ∈ equator from (hs i _).symm ▸ hz.1, ?_⟩
  rintro (h' | h')
  · obtain ⟨x', z', e, hz'⟩ := hc.alpha_over _ h'
    have hstrip : z' ∈ strip (L.turn x') (L.num x') := by
      rcases hz' with hz' | ⟨r, -, -, hz'⟩
      exacts [gapDisc_subset_strip hz'.1, lowerArc_subset_strip r hz']
    obtain ⟨rfl, rfl⟩ := L.place_inj h.mem hstrip (equatorPoint_injective ((hs i _).symm.trans e))
    rcases hz' with hz' | ⟨r, hr, -, hz'⟩
    · exact h.gap_ne hz' (hinj ((hc.alpha_rim x z hz' hz _ (hs i _)).1 h'))
    · exact h.notMem_lowerArc r hr hz'
  · rcases hc.beta_over _ h' with ⟨j, -, -, hmem⟩ | ⟨x', r, z', hr, hz', e⟩
    · replace hmem : L.place x z ∈ L.data.upper j :=
        equatorPoint_injective.mem_set_image.1 (hs i _ ▸ hmem :)
      exact h.notMem_upperSet (L.mem_upperSet_of_mem_upper h.mem hmem)
    · obtain ⟨rfl, rfl⟩ := L.place_inj h.mem (upperDisc_subset_strip r hz'.1)
        (equatorPoint_injective ((hs i _).symm.trans e))
      exact h.rim_ne r hr hz' (hinj ((hc.beta_rim x r hr z hz' hz _ (hs i _)).1 h'))

variable (L) in
/-- A place on a sheet in the set `M`. -/
def IsMarked (s : Fin 2 → C(L.data.upperOff, Y)) (M : Set Y) (x : X) (i : Fin 2) (z : ℂ) : Prop :=
  ∃ hz : L.stripPoint x z ∈ L.data.upperOff, s i ⟨_, hz⟩ ∈ M

variable {M : Set Y}

/-- Marks spread over preconnected clear sets. -/
theorem isMarked_of_isClear (hc : L.IsStripCircles π root s α β)
    (hs : ∀ i y, π (s i y) = (y : sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hM : ∀ C : Set Y, IsPreconnected C → C ⊆ allowed π α β → (C ∩ M).Nonempty → C ⊆ M)
    {x : X} {i : Fin 2} {S : Set ℂ} (hS : IsPreconnected S)
    (hclear : ∀ z ∈ S, IsClear (L.turn x) (L.num x) i z) {z z' : ℂ} (hz : z ∈ S) (hz' : z' ∈ S)
    (h : L.IsMarked s M x i z) : L.IsMarked s M x i z' := by
  obtain ⟨h1, h2⟩ := h
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hoff : ∀ w : S, L.stripPoint x w ∈ L.data.upperOff := fun w =>
    (L.stripPoint_mem_upperOff_iff (hclear w w.2).mem).2 (hclear w w.2).notMem_upperSet
  let F : S → Y := fun w => s i ⟨_, hoff w⟩
  have hF : Continuous F := (s i).continuous.comp (Continuous.subtype_mk
    (continuous_equatorPoint.comp ((L.place x).continuous.comp continuous_subtype_val)) hoff)
  exact ⟨hoff ⟨z', hz'⟩, hM (range F) (isPreconnected_range hF)
    (range_subset_iff.2 fun w => sheet_mem_allowed hc hs hne (hclear w w.2) (hoff w))
    ⟨_, ⟨⟨z, hz⟩, rfl⟩, h2⟩ ⟨⟨z', hz'⟩, rfl⟩⟩

variable [T2Space Y]

/-- Marks change their sheet across a short upper arc which carries a loop.  In the coordinates
`p + d * w` the arc leaves an end along the positive axis. -/
theorem isMarked_cross (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hc : L.IsStripCircles π root s α β) (hs : ∀ i y, π (s i y) = (y : sphere _ _))
    (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y)
    (hM : ∀ C : Set Y, IsPreconnected C → C ⊆ allowed π α β → (C ∩ M).Nonempty → C ⊆ M)
    {x : X} {r : UpperRole (L.num x)} (hr : r ≠ .south) {p d : ℂ} (hd : d ≠ 0)
    (hp : ∃ q : LowerRole (L.num x), ∃ b, p = lowerEnd (L.turn x) q b) {ε t δ η : ℝ}
    (hη : 0 < η) (hηδ : η < δ) (hδt : δ ≤ t)
    (htε : t + δ ≤ ε)
    (hball : ∀ w ∈ ball (0 : ℂ) ε, p + d * w ∈ strip (L.turn x) (L.num x) ∧
      (p + d * w ∈ upperSet (L.turn x) (L.num x) ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
      (w ≠ 0 → ∀ (q : LowerRole (L.num x)) (b : Bool), p + d * w ≠ lowerEnd (L.turn x) q b))
    (hdisc : ∀ w ∈ ball (t : ℂ) δ,
      (∀ r' : LowerRole (L.num x), r' ≠ .gap → p + d * w ∉ lowerArc (L.turn x) r') ∧
      p + d * w ∉ gapRim ∧
      (∀ r' : UpperRole (L.num x), r' ≠ .south → p + d * w ∉ upperRim (L.turn x) r') ∧
      (w.im = 0 → p + d * w ∈ upperArc (L.turn x) r))
    (i : Fin 2) :
    L.IsMarked s M x i (p + d * ⟨t, η⟩) ↔ L.IsMarked s M x (1 - i) (p + d * ⟨t, -η⟩) := by
  have hδ : 0 < δ := hη.trans hηδ
  have hε : 0 < ε := by linarith
  let φ : ℂ → ℂ := fun w => L.place x (p + d * w)
  have hφ : IsEmbedding φ := (L.place x).isEmbedding.comp
    ((Homeomorph.addLeft p).isEmbedding.comp (Homeomorph.mulLeft₀ d hd).isEmbedding)
  have hsub : ∀ w ∈ ball (t : ℂ) δ, w ∈ ball (0 : ℂ) ε ∧ w ≠ 0 := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - t)).trans_lt hw
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := norm_le_norm_add_norm_sub' w (t : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)] at h2
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun h => ?_⟩
    rw [h, Complex.zero_re] at h1
    linarith [(abs_lt.1 h1).1]
  have hB : ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → dir (φ w) ∉ L.data.points := fun w hw h0 h => by
    obtain ⟨q, b, e⟩ := L.exists_lowerEnd_of_mem_points (hball w hw).1 h
    exact (hball w hw).2.2 h0 q b e
  have hmem : ∀ u : ℂ, OpenPartialHomeomorph.univBall (t : ℂ) δ u ∈ ball (t : ℂ) δ := fun u => by
    rw [← OpenPartialHomeomorph.univBall_target (t : ℂ) hδ]
    exact (OpenPartialHomeomorph.univBall (t : ℂ) δ).map_source (by simp)
  set e := OpenPartialHomeomorph.univBall (t : ℂ) δ with he
  let c : C(ℂ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨fun u => equatorPoint (φ (e u)),
    continuous_equatorPoint.comp (hφ.continuous.comp
      (OpenPartialHomeomorph.continuous_univBall _ _))⟩
  have hcar : ∀ u, c u ∉ L.data.carrier := fun u h => hB _ (hsub _ (hmem u)).1 (hsub _ (hmem u)).2
    ((L.data.equatorPoint_mem_carrier_iff g.succ_pos _).1 h)
  obtain ⟨G, hG, hGne, hGall⟩ := exists_sheets_of_map hπ c hcar
  have hoff : ∀ w ∈ ball (t : ℂ) δ, w.im ≠ 0 →
      L.stripPoint x (p + d * w) ∈ L.data.upperOff := fun w hw h =>
    (L.stripPoint_mem_upperOff_iff (hball w (hsub w hw).1).1).2 fun h' =>
      h ((hball w (hsub w hw).1).2.1.1 h').1
  have hmemη : ∀ η' : ℝ, |η'| = η → (⟨t, η'⟩ : ℂ) ∈ ball (t : ℂ) δ := fun η' h => by
    rw [mem_ball, dist_eq_norm, show (⟨t, η'⟩ : ℂ) - t = (η' : ℂ) * Complex.I from
      Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, h]
    exact hηδ
  have hwp := hmemη η (abs_of_pos hη)
  have hwm := hmemη (-η) (by rw [abs_neg, abs_of_pos hη])
  have hinv : ∀ w ∈ ball (t : ℂ) δ, e (e.symm w) = w := fun w hw => e.right_inv (by
    rwa [he, OpenPartialHomeomorph.univBall_target (t : ℂ) hδ])
  -- the lift of the disc through the first point
  have hpoff := hoff _ hwp hη.ne'
  obtain ⟨k, hk⟩ := hGall (s i ⟨_, hpoff⟩) (e.symm ⟨t, η⟩) (by
    rw [hs]
    simp only [c, ContinuousMap.coe_mk, hinv _ hwp]
    rfl)
  let τ : ℂ → Y := fun w => G k (e.symm w)
  have hτ : ContinuousOn τ (ball (t : ℂ) δ) := by
    refine (G k).continuous.comp_continuousOn (e.continuousOn_symm.mono ?_)
    rw [he, OpenPartialHomeomorph.univBall_target (t : ℂ) hδ]
  have hτp : ∀ w ∈ ball (t : ℂ) δ, π (τ w) = equatorPoint (φ w) := fun w hw => by
    simp only [τ, hG, c, ContinuousMap.coe_mk, hinv w hw]
  obtain ⟨j, hj⟩ := L.data.upperSheets_change hπ hs hne hall hφ hε
    (by
      obtain ⟨q, b, rfl⟩ := hp
      simpa [φ] using L.dir_place_lowerEnd_mem_points x q b)
    hB (fun w hw => (L.mem_upper_iff_upperSet (hball w hw).1).trans (hball w hw).2.1) hδ hδt htε
    hτ hτp
  have hplus : s i ⟨_, hpoff⟩ = s j ⟨_, hpoff⟩ := hk.symm.trans ((hj _ hwp hpoff).1 hη)
  obtain rfl : j = i := (L.sheet_injective hne _ hplus).symm
  have hmoff := hoff _ hwm (neg_ne_zero.2 hη.ne')
  have hminus : τ ⟨t, -η⟩ = s (1 - j) ⟨_, hmoff⟩ := (hj _ hwm hmoff).2 (neg_lt_zero.2 hη)
  have hall' : range (G k) ⊆ allowed π α β := by
    rintro _ ⟨u, rfl⟩
    have hu := hsub _ (hmem u)
    obtain ⟨hlow, hgap, hrim, harc⟩ := hdisc _ (hmem u)
    exact mem_allowed_of_off hc (hball _ hu.1).1 hlow hgap hrim
      (fun h => ⟨r, hr, harc ((hball _ hu.1).2.1.1 h).1⟩) (hG k u)
  have hC := fun y (hy : y ∈ range (G k) ∩ M) =>
    hM _ (isPreconnected_range (G k).continuous) hall' ⟨y, hy⟩
  constructor
  · rintro ⟨hz, hzM⟩
    refine ⟨hmoff, ?_⟩
    rw [← hminus]
    exact hC _ ⟨⟨_, hk⟩, hzM⟩ ⟨_, rfl⟩
  · rintro ⟨hz, hzM⟩
    refine ⟨hpoff, ?_⟩
    rw [← hk]
    exact hC _ ⟨⟨_, rfl⟩, hminus ▸ hzM⟩ ⟨_, rfl⟩

omit [T2Space Y] in
/-- The pole is joined to the endless part of every strip on the first sheet. -/
theorem isMarked_far (hc : L.IsStripCircles π root s α β)
    (hs : ∀ i y, π (s i y) = (y : sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hM : ∀ C : Set Y, IsPreconnected C → C ⊆ allowed π α β → (C ∩ M).Nonempty → C ⊆ M)
    (hpole : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ M) {x : X} {a : ℝ}
    (hclear : ∀ r, a ≤ r → IsClear (L.turn x) (L.num x) 0 (point (L.turn x) (-1) r)) :
    L.IsMarked s M x 0 (point (L.turn x) (-1) a) := by
  set cap : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ClosedBall.hemisphere 1 '' {v : ClosedBall 3 | ‖v.val‖ = 1 ∧ 0 ≤ v.val 2} with hcap
  have hcap_off : ∀ w : ℂ, equatorPoint w ∉ cap := by
    rintro w ⟨v, hv, e⟩
    rw [equatorPoint] at e
    have := congrArg ClosedBall.val (ClosedBall.hemisphere_injective 1 e)
    rw [ClosedBall.val_mk] at this
    linarith [hv.2, dir_two_neg w, congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) this]
  have hcap_up : cap ⊆ L.data.upperOff := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_equator_iff.2 ⟨v, hv.1, rfl⟩,
      fun ⟨w, _, e⟩ => hcap_off w ⟨v, hv, e.symm⟩⟩
  have hpole' : pole ∈ cap := ⟨ClosedBall.mk (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp),
    ⟨by simp, by simp⟩, rfl⟩
  let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun r =>
    L.stripPoint x (point (L.turn x) (-1) r)
  have hγ : Continuous γ := continuous_equatorPoint.comp ((L.place x).continuous.comp
    ((stripMap (L.turn x)).symm.continuous.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id'))))
  set E := γ '' Ici a with hE
  have hEeq : closure E ⊆ equator := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨r, -, rfl⟩
      exact equatorPoint_mem_equator _
    · exact (ClosedBall.isClosedEmbedding_hemisphere (n := 3) 1).isClosed_range.inter
        (ClosedBall.isClosedEmbedding_hemisphere (n := 3) (-1)).isClosed_range
  -- the ray leaves every compact set of the plane
  obtain ⟨q, hqE, hqcap⟩ : ∃ q ∈ closure E, q ∈ cap := by
    by_contra! hno
    have hrange : closure E ⊆ range equatorPoint := fun q hq => by
      obtain ⟨v, hv, rfl⟩ := mem_equator_iff.1 (hEeq hq)
      have h2 : v.val 2 < 0 := not_le.1 fun h => hno _ hq ⟨v, ⟨hv, h⟩, rfl⟩
      obtain ⟨w, hw⟩ := exists_dir_eq hv h2
      exact ⟨w, (hemisphere_eq_equatorPoint 1 hw.symm).symm⟩
    have hK : IsCompact (equatorPoint ⁻¹' closure E) :=
      isEmbedding_equatorPoint.isInducing.isCompact_preimage' isClosed_closure.isCompact hrange
    have hK' : IsCompact (along (L.turn x) '' ((L.place x).symm '' (equatorPoint ⁻¹' closure E))) :=
      (hK.image (L.place x).symm.continuous).image
        (Complex.continuous_re.neg.add (continuous_const.mul Complex.continuous_im))
    have hIci : Ici a ⊆ along (L.turn x) '' ((L.place x).symm '' (equatorPoint ⁻¹' closure E)) :=
      fun r hr => ⟨point (L.turn x) (-1) r, ⟨L.place x (point (L.turn x) (-1) r),
        subset_closure ⟨r, hr, rfl⟩, (L.place x).symm_apply_apply _⟩, along_point _ _ _⟩
    obtain ⟨b, hb⟩ := hK'.bddAbove
    linarith [hb (hIci (le_max_left a (b + 1))), le_max_right a (b + 1)]
  have hEup : E ⊆ L.data.upperOff := by
    rintro _ ⟨r, hr, rfl⟩
    exact (L.stripPoint_mem_upperOff_iff (hclear r hr).mem).2 (hclear r hr).notMem_upperSet
  have hcapconn : IsPreconnected cap :=
    isPreconnected_cap.image _ (ClosedBall.continuous_hemisphere 1).continuousOn
  set U := (E ∪ closure E ∩ cap) ∪ cap with hU
  have hUconn : IsPreconnected U := IsPreconnected.union q (Or.inr ⟨hqE, hqcap⟩) hqcap
    ((isPreconnected_Ici.image _ hγ.continuousOn).subset_closure subset_union_left
      (union_subset subset_closure inter_subset_left)) hcapconn
  have hUup : U ⊆ L.data.upperOff :=
    union_subset (union_subset hEup (inter_subset_right.trans hcap_up)) hcap_up
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUconn
  let F : U → Y := fun u => s 0 ⟨u, hUup u.2⟩
  have hF : Continuous F :=
    (s 0).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hallowed : range F ⊆ allowed π α β := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    by_cases hcu : u ∈ cap
    · refine ⟨show π (s 0 ⟨u, hUup hu⟩) ∈ equator from (hs 0 _).symm ▸ (hUup hu).1, ?_⟩
      rintro (h | h)
      · obtain ⟨x', z, e, -⟩ := hc.alpha_over _ h
        have e' : u = _ := (hs 0 ⟨u, hUup hu⟩).symm.trans e
        exact hcap_off _ (e' ▸ hcu)
      · rcases hc.beta_over _ h with ⟨_, _, _, w, -, e⟩ | ⟨x', _, z, -, -, e⟩
        · exact hcap_off w ((e.trans (hs 0 _) : _ = u) ▸ hcu)
        · have e' : u = _ := (hs 0 ⟨u, hUup hu⟩).symm.trans e
          exact hcap_off _ (e' ▸ hcu)
    · obtain ⟨r, hr, rfl⟩ : u ∈ E := by
        rcases hu with (hu | hu) | hu
        exacts [hu, absurd hu.2 hcu, absurd hu hcu]
      exact sheet_mem_allowed hc hs hne (hclear r hr) _
  have hz : L.stripPoint x (point (L.turn x) (-1) a) ∈ L.data.upperOff :=
    hEup ⟨a, self_mem_Ici, rfl⟩
  exact ⟨hz, hM _ (isPreconnected_range hF) hallowed ⟨_, ⟨⟨pole, Or.inr hpole'⟩, rfl⟩, hpole⟩
    ⟨⟨_, Or.inl (Or.inl ⟨a, self_mem_Ici, rfl⟩)⟩, rfl⟩⟩

end FloerAnalysis.BDC.StripLayout
