/-
The sheets and the circles over the box about a crossing.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.DoubledDisc
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionModel

/-!
# The sheets over the box about a crossing

Where two lifts take all values over an open set of a strip, the image of each is open in the
surface over the equator and closed over that set.  In the box about a crossing a point lies on a
circle only over the under strand, over the next lower arc on the over strand, or on one sheet
over the boundaries of the two discs.  The one branch point in the box before the under strand is
the end of the stub after the gap, about which the surface is the squaring map; so two lifts over
a rectangle about that stub change their sheets along it.

## Main results

* `FloerAnalysis.BDC.StripLayout.isOpen_lift_image`,
  `FloerAnalysis.BDC.StripLayout.lift_eq_of_mem_closure`: the images of lifts.
* `FloerAnalysis.BDC.StripLayout.notMem_circles`: points off the circles.
* `FloerAnalysis.BDC.StripLayout.exists_endChart`: the chart at the end of the stub.
* `FloerAnalysis.BDC.StripLayout.exists_eastLift`: the lifts about the stub.
-/

open Set Metric Topology Bornology Manifold BranchedCover BranchedCover.BridgeModel Manifold3

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

/-- The end of the stub after the gap. -/
def endPoint : ℂ :=
  ⟨-(1 / 2), 0⟩

/-- A box about that end. -/
def endBox : Set ℂ :=
  Ioo (-(9 / 10)) (1 / 10) ×ℂ Ioo (-(12 / 25)) (12 / 25)

/-- A rectangle about the stub after the gap without its ends. -/
def stubBox : Set ℂ :=
  Ioo (-(1 / 2)) 2 ×ℂ Ioo (-(2 / 5)) (7 / 20)

theorem endBox_subset_coreBox : endBox ⊆ coreBox :=
  fun _ h => ⟨⟨h.1.1, h.1.2.trans (by norm_num)⟩, h.2⟩

theorem stubBox_subset_coreBox : stubBox ⊆ coreBox := fun _ h =>
  ⟨⟨lt_trans (by norm_num) h.1.1, h.1.2.trans (by norm_num)⟩,
    ⟨lt_trans (by norm_num) h.2.1, h.2.2.trans (by norm_num)⟩⟩

end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {x : X}

theorem isEmbedding_stripPoint (x : X) : IsEmbedding (L.stripPoint x) :=
  isEmbedding_equatorPoint.comp (L.place x).isEmbedding

theorem stripPoint_mem_equator (x : X) (z : ℂ) : L.stripPoint x z ∈ equator :=
  equatorPoint_mem_equator _

/-- The points of the plane of a strip which lie off the upper arcs. -/
def offSet (x : X) : Set ℂ :=
  {z | L.stripPoint x z ∈ L.data.upperOff}

theorem isOpen_offSet (x : X) : IsOpen (L.offSet x) := by
  have h : L.offSet x = L.place x ⁻¹' (⋃ i, L.data.upper i)ᶜ := by
    ext z
    exact ⟨fun h h' => h.2 (mem_image_of_mem _ h'), fun h => ⟨equatorPoint_mem_equator _,
      fun h' => h (equatorPoint_injective.mem_set_image.1 h')⟩⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun i =>
    (L.data.isArc_upper i).isCompact.isClosed).isOpen_compl.preimage (L.place x).continuous

theorem mem_offSet_of_coreBox {z : ℂ} (hz : z ∈ coreBox)
    (h : z.im = 0 → z.re < -(1 / 2) ∨ 2 < z.re) : z ∈ L.offSet x := by
  refine (L.stripPoint_mem_upperOff_iff (coreBox_subset_strip hz)).2 fun hu => ?_
  obtain ⟨h0, h1, h2⟩ := (mem_upperSet_iff_of_coreBox hz).1 hu
  rcases h h0 with h | h <;> linarith

theorem notMem_upperSet_of_offSet {z : ℂ} (hz : z ∈ coreBox) (h : z ∈ L.offSet x) :
    z ∉ upperSet (L.turn x) (L.num x) :=
  (L.stripPoint_mem_upperOff_iff (coreBox_subset_strip hz)).1 h

theorem mem_offSet_of_upperRim {r : UpperRole (L.num x)} {z : ℂ}
    (hz : z ∈ upperRim (L.turn x) r) : z ∈ L.offSet x :=
  (L.stripPoint_mem_upperOff_iff (upperDisc_subset_strip _ hz.1)).2
    (notMem_upperSet_of_mem_upperRim hz)

theorem diff_upperSet_eq {A : Set ℂ} (hA : A ⊆ coreBox) :
    A \ upperSet (L.turn x) (L.num x) = A ∩ L.offSet x := by
  ext z
  exact and_congr_right fun h => (L.stripPoint_mem_upperOff_iff (coreBox_subset_strip (hA h))).symm

/-- The points over a set of a strip are, relative to the equator, open with the set. -/
theorem exists_preimage_stripPoint {O : Set ℂ} (hO : IsOpen O) (x : X) :
    ∃ V, IsOpen V ∧ L.stripPoint x '' O = V ∩ equator := by
  obtain ⟨V, hV, e⟩ := isOpen_preimage_image_equatorPoint ((L.place x).isOpenMap O hO)
  exact ⟨V, hV, by rw [← e, ← image_comp]; rfl⟩

/-- Points near a set in the closure of points over it lie over its closure. -/
theorem exists_mem_closure_of_mem_closure (hcont : Continuous π) {P : Set Y} {A : Set ℂ}
    (hA : IsBounded A) (hP : ∀ p ∈ P, ∃ a ∈ A, π p = L.stripPoint x a) {y : Y}
    (hy : y ∈ closure P) : ∃ z ∈ closure A, π y = L.stripPoint x z := by
  have h : π y ∈ L.stripPoint x '' closure A := by
    refine closure_minimal ?_ (hA.isCompact_closure.image
      (L.isEmbedding_stripPoint x).continuous).isClosed
      (image_closure_subset_closure_image hcont (mem_image_of_mem π hy))
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, e⟩ := hP p hp
    exact ⟨a, subset_closure ha, e.symm⟩
  obtain ⟨z, hz, e⟩ := h
  exact ⟨z, hz, e.symm⟩

section Lifts

variable {O : Set ℂ} {σ τ : ℂ → Y}

/-- **The image of one of two lifts is open in the surface over the equator.** -/
theorem isOpen_lift_image [T2Space Y] (hcont : Continuous π) (hO : IsOpen O)
    (hτ : ContinuousOn τ O) (hσp : ∀ z ∈ O, π (σ z) = L.stripPoint x z)
    (hne : ∀ z ∈ O, σ z ≠ τ z)
    (hall : ∀ z ∈ O, ∀ y, π y = L.stripPoint x z → y = σ z ∨ y = τ z) :
    ∃ V, IsOpen V ∧ σ '' O = V ∩ π ⁻¹' equator := by
  obtain ⟨V₀, hV₀, hV₀e⟩ := L.exists_preimage_stripPoint hO x
  let e := (L.isEmbedding_stripPoint x).toHomeomorph
  let E : Set Y := π ⁻¹' (L.stripPoint x '' O)
  let q : E → O := fun y => ⟨e.symm ⟨π y, image_subset_range _ _ y.2⟩, by
    obtain ⟨z, hz, h⟩ := y.2
    have : e.symm ⟨π y, image_subset_range _ _ y.2⟩ = z := by
      rw [e.symm_apply_eq]
      exact Subtype.ext h.symm
    rwa [this]⟩
  have hq : ∀ y : E, π y = L.stripPoint x (q y) := fun y =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨π y, image_subset_range _ _ y.2⟩)).symm
  have hqc : Continuous q :=
    (e.symm.continuous.comp ((hcont.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have hC : IsClosed {y : E | τ (q y) = (y : Y)} :=
    isClosed_eq (hτ.domRestrict.comp hqc) continuous_subtype_val
  obtain ⟨V₁, hV₁, hV₁e⟩ := isOpen_induced_iff.1 hC.isOpen_compl
  refine ⟨V₁ ∩ π ⁻¹' V₀, hV₁.inter (hV₀.preimage hcont), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hm : σ z ∈ E := ⟨z, hz, (hσp z hz).symm⟩
    refine ⟨⟨(Set.ext_iff.1 hV₁e ⟨σ z, hm⟩).2 fun h => hne z hz ?_, ?_⟩, ?_⟩
    · have e' : (q ⟨σ z, hm⟩ : ℂ) = z :=
        (L.isEmbedding_stripPoint x).injective ((hq _).symm.trans (hσp z hz))
      have h' : τ (q ⟨σ z, hm⟩) = σ z := h
      rw [← h', e']
    · exact ((hV₀e.le ⟨z, hz, (hσp z hz).symm⟩)).1
    · show π (σ z) ∈ equator
      rw [hσp z hz]
      exact L.stripPoint_mem_equator x z
  · rintro y ⟨⟨h1, h0⟩, heq⟩
    have hm : y ∈ E := hV₀e.ge ⟨h0, heq⟩
    have h := (Set.ext_iff.1 hV₁e ⟨y, hm⟩).1 h1
    rcases hall _ (q ⟨y, hm⟩).2 y (hq ⟨y, hm⟩) with h' | h'
    · exact ⟨_, (q ⟨y, hm⟩).2, h'.symm⟩
    · exact absurd h'.symm h

/-- **The image of one of two lifts is closed over the set.** -/
theorem lift_eq_of_mem_closure [T2Space Y] (hcont : Continuous π) (hO : IsOpen O)
    (hσ : ContinuousOn σ O) (hτp : ∀ z ∈ O, π (τ z) = L.stripPoint x z) (hne : ∀ z ∈ O, σ z ≠ τ z)
    (hall : ∀ z ∈ O, ∀ y, π y = L.stripPoint x z → y = σ z ∨ y = τ z) {A : Set ℂ}
    {f : ℂ → Y} (hf : ∀ a ∈ A, π (f a) = L.stripPoint x a) (hfσ : ∀ a ∈ A, a ∈ O → f a = σ a)
    {y : Y} (hy : y ∈ closure (f '' A)) {z : ℂ} (hz : π y = L.stripPoint x z) (hzO : z ∈ O) :
    y = σ z := by
  refine (hall z hzO y hz).resolve_right fun h => ?_
  obtain ⟨V, hV, hVe⟩ := L.isOpen_lift_image hcont hO hσ hτp (fun z hz => (hne z hz).symm)
    fun z hz y hy => (hall z hz y hy).symm
  have hyV : y ∈ V := (hVe.le ⟨z, hzO, h.symm⟩).1
  obtain ⟨_, haV, a, ha, rfl⟩ := mem_closure_iff.1 hy V hV hyV
  obtain ⟨z', hz', e⟩ := hVe.ge ⟨haV, show π (f a) ∈ equator by
    rw [hf a ha]
    exact L.stripPoint_mem_equator x a⟩
  obtain rfl : z' = a :=
    (L.isEmbedding_stripPoint x).injective (by rw [← hτp z' hz', e, hf a ha])
  exact hne z' hz' ((hfσ z' ha hz').symm.trans e.symm)

end Lifts

variable {s : Fin 2 → C(L.data.upperOff, Y)} (hs : ∀ i x, π (s i x) = (x : sphere _ _))
  (hne : ∀ x, s 0 x ≠ s 1 x) (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y)

include hs in
theorem pi_onSheet (i : Fin 2) {z : ℂ} (hz : z ∈ L.offSet x) :
    π (L.onSheet s i x z) = L.stripPoint x z := by
  rw [L.onSheet_eq s i hz, hs]

theorem continuousOn_onSheet_offSet (i : Fin 2) : ContinuousOn (L.onSheet s i x) (L.offSet x) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr ((s i).continuous.comp
    (?_ : Continuous fun z : L.offSet x => (⟨_, z.2⟩ : L.data.upperOff))) fun z =>
      (L.onSheet_eq s i z.2).symm
  exact ((L.isEmbedding_stripPoint x).continuous.comp continuous_subtype_val).subtype_mk _

include hne in
theorem onSheet_injective {i j : Fin 2} {z : ℂ} (hz : z ∈ L.offSet x)
    (h : L.onSheet s i x z = L.onSheet s j x z) : i = j := by
  rw [L.onSheet_eq s i hz, L.onSheet_eq s j hz] at h
  exact L.sheet_injective hne _ h

include hne in
theorem onSheet_ne {z : ℂ} (hz : z ∈ L.offSet x) (k : ℕ) :
    L.onSheet s (parity k) x z ≠ L.onSheet s (parity (k + 1)) x z := fun h => by
  have := L.onSheet_injective hne hz h
  rw [parity_flip] at this
  revert this
  generalize parity k = i
  decide +revert

include hall in
theorem exists_onSheet_eq {y : Y} {z : ℂ} (hy : π y = L.stripPoint x z) (hz : z ∈ L.offSet x) :
    ∃ i, y = L.onSheet s i x z := by
  obtain ⟨i, hi⟩ := hall y (by rw [hy]; exact hz)
  refine ⟨i, ?_⟩
  rw [L.onSheet_eq s i hz]
  convert hi.symm using 3
  exact Subtype.ext hy.symm

include hall in
theorem eq_onSheet_or {y : Y} {z : ℂ} (hy : π y = L.stripPoint x z) (hz : z ∈ L.offSet x)
    (k : ℕ) : y = L.onSheet s (parity k) x z ∨ y = L.onSheet s (parity (k + 1)) x z := by
  obtain ⟨i, rfl⟩ := L.exists_onSheet_eq hall hy hz
  by_cases h : i = parity k
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [eq_one_sub h, ← parity_flip])

include hs hne hall in
theorem eq_onSheet_of_mem_closure [T2Space Y] (hcont : Continuous π) {A : Set ℂ} (hA : A ⊆ coreBox)
    {k : ℕ} {y : Y} (hy : y ∈ closure (L.liftSet s (parity k) x A)) {z : ℂ}
    (hz : π y = L.stripPoint x z) (hzO : z ∈ L.offSet x) :
    y = L.onSheet s (parity k) x z := by
  refine L.lift_eq_of_mem_closure hcont (L.isOpen_offSet x) (L.continuousOn_onSheet_offSet (parity k))
    (τ := L.onSheet s (parity (k + 1)) x) (fun z hz => L.pi_onSheet hs _ hz)
    (fun z hz => L.onSheet_ne hne hz k) (fun z hz y hy => L.eq_onSheet_or hall hy hz k)
    (A := A ∩ L.offSet x) (fun a ha => L.pi_onSheet hs _ ha.2) (fun _ _ _ => rfl) ?_ hz hzO
  rwa [← L.diff_upperSet_eq hA]

include hs hne hall in
theorem isOpen_liftSet [T2Space Y] (hcont : Continuous π) {A : Set ℂ} (hA : A ⊆ coreBox)
    (hAo : IsOpen A) (k : ℕ) :
    ∃ V, IsOpen V ∧ L.liftSet s (parity k) x A = V ∩ π ⁻¹' equator := by
  rw [liftSet, L.diff_upperSet_eq hA]
  exact L.isOpen_lift_image hcont (hAo.inter (L.isOpen_offSet x))
    ((L.continuousOn_onSheet_offSet _).mono inter_subset_right)
    (fun z hz => L.pi_onSheet hs _ hz.2) (fun z hz => L.onSheet_ne hne hz.2 k)
    fun z hz y hy => L.eq_onSheet_or hall hy hz.2 k

include hs in
theorem exists_mem_of_mem_liftSet {A : Set ℂ} (hA : A ⊆ coreBox) {i : Fin 2} {y : Y}
    (hy : y ∈ L.liftSet s i x A) :
    ∃ z ∈ A, z ∈ L.offSet x ∧ π y = L.stripPoint x z ∧ y = L.onSheet s i x z := by
  rw [liftSet, L.diff_upperSet_eq hA] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz.1, hz.2, L.pi_onSheet hs i hz.2, rfl⟩

section Circles

variable {root : X} {α β : Fin g → Circle → Y} (hc : L.IsStripCircles π root s α β)

include hc in
/-- **The points off the circles in the box.** -/
theorem notMem_circles {y : Y} {z : ℂ} (hz : z ∈ coreBox) (hy : π y = L.stripPoint x z)
    (hre : z.re ≠ 0) (hleg : z.im = 0 → z.re < 2)
    (heast : z ∈ upperRim (L.turn x) (.east : UpperRole (L.num x)) →
      y ≠ L.onSheet s (parity (L.num x)) x z)
    (hnorth : z ∈ upperRim (L.turn x) (.north : UpperRole (L.num x)) →
      y ≠ L.onSheet s (parity (L.num x + 1)) x z) :
    y ∉ (⋃ a, range (α a)) ∪ ⋃ a, range (β a) := by
  have hzs := coreBox_subset_strip (e := L.turn x) (n := L.num x) hz
  rintro (h | h)
  · obtain ⟨x', z', hπz, hz'⟩ := hc.alpha_over y h
    have he : L.place x z = L.place x' z' := equatorPoint_injective (hy.symm.trans hπz)
    have hzs' : z' ∈ strip (L.turn x') (L.num x') := by
      rcases hz' with h | ⟨r, -, -, h⟩
      exacts [gapDisc_subset_strip h.1, lowerArc_subset_strip r h]
    obtain ⟨rfl, rfl⟩ := L.place_inj hzs hzs' he
    rcases hz' with h | ⟨r, hr, -, h⟩
    · exact notMem_gapRim_of_coreBox hz h
    · rcases lowerArc_coreBox_cases hr hz h with h | ⟨h0, h2⟩
      · exact hre h
      · exact absurd (hleg h0) (not_lt.2 h2)
  · rcases hc.beta_over y h with ⟨i, -, hi, hyi⟩ | ⟨x', r, z', hr, hz', hπz⟩
    · rw [hy] at hyi
      rcases L.upper_cases hzs (equatorPoint_injective.mem_set_image.1 hyi) with
        ⟨r, rfl, hr⟩ | ⟨r, -, hr⟩
      · by_cases hs' : r = .south
        · exact notMem_south_of_coreBox hz (hs' ▸ hr)
        · exact hi x r hs' rfl
      · exact notMem_stem_of_coreBox hz r hr
    · have he : L.place x z = L.place x' z' := equatorPoint_injective (hy.symm.trans hπz)
      obtain ⟨rfl, rfl⟩ := L.place_inj hzs (upperDisc_subset_strip _ hz'.1) he
      have hoff := L.mem_offSet_of_upperRim hz'
      have hys := (hc.beta_rim x r hr z hz' hoff y hy).1 h
      rw [← L.onSheet_eq s (upperSheet r) hoff] at hys
      rcases upperRim_coreBox_cases hz hz' with rfl | rfl
      exacts [heast hz' hys, hnorth hz' hys]

include hc in
/-- All points over the under strand and over the next lower arc on the over strand are on the
circles. -/
theorem mem_circles_of_lowerArc {r : LowerRole (L.num x)} (hr : r = .cross ∨ r = .leg 0) {y : Y}
    {z : ℂ} (hy : π y = L.stripPoint x z) (hz : z ∈ lowerArc (L.turn x) r) :
    y ∈ (⋃ a, range (α a)) ∪ ⋃ a, range (β a) := by
  refine Or.inl (hc.alpha_arc (L.lowerIdx ⟨x, r⟩) ?_ ?_ y ?_)
  · intro h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    rcases hr with rfl | rfl <;> simp at h'
  · intro x' h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    rcases hr with rfl | rfl <;> simp at h'
  · rw [hy, L.lower_eq]
    exact mem_image_of_mem _ (mem_image_of_mem _ hz)

include hc in
/-- The named lift of the boundary of a disc is on the circles. -/
theorem mem_circles_of_upperRim {r : UpperRole (L.num x)} (hr : r ≠ .south) {y : Y} {z : ℂ}
    (hy : π y = L.stripPoint x z) (hz : z ∈ upperRim (L.turn x) r)
    (h : y = L.onSheet s (upperSheet r) x z) : y ∈ (⋃ a, range (α a)) ∪ ⋃ a, range (β a) :=
  Or.inr ((hc.beta_rim x r hr z hz (L.mem_offSet_of_upperRim hz) y hy).2
    (h.trans (L.onSheet_eq s _ (L.mem_offSet_of_upperRim hz))))

end Circles

variable [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)

include hπ hs hne hall in
/-- **The chart at the end of the stub after the gap.**  Over a box about that end the surface is
the squaring map, the upper half plane on the sheet of the loop of the stub. -/
theorem exists_endChart (x : X) : ∃ (G : ℂ → Y) (k : ℂ → ℂ), IsEmbedding G ∧ IsEmbedding k ∧
    range k = (endPoint + ·) ⁻¹' endBox ∧ (∀ u, ∃ a : ℝ, 0 < a ∧ k u = a • u) ∧
    (∀ w, π (G w) = L.stripPoint x (endPoint + k (w ^ 2))) ∧
    range G = π ⁻¹' (L.stripPoint x '' endBox) ∧
    (∀ w : ℂ, w.im ≠ 0 → endPoint + k (w ^ 2) ∈ L.offSet x) ∧
    ∀ w : ℂ, (0 < w.im → G w = L.onSheet s (parity (L.num x)) x (endPoint + k (w ^ 2))) ∧
      (w.im < 0 → G w = L.onSheet s (parity (L.num x + 1)) x (endPoint + k (w ^ 2))) := by
  have hK : (endPoint + ·) ⁻¹' endBox =
      Ioo (-(2 / 5)) (3 / 5) ×ℂ Ioo (-(12 / 25) : ℝ) (12 / 25) := by
    ext u
    simp only [mem_preimage, endBox, Complex.mem_reProdIm, Complex.add_re, Complex.add_im,
      endPoint, mem_Ioo, zero_add]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  obtain ⟨k, hk, hkr, hray⟩ := exists_rayEmbedding
    (K := Ioo (-(2 / 5)) (3 / 5) ×ℂ Ioo (-(12 / 25) : ℝ) (12 / 25))
    (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm))
    (isOpen_Ioo.reProdIm isOpen_Ioo) ⟨by norm_num, by norm_num⟩
    (((Metric.isBounded_Icc _ _).subset Ioo_subset_Icc_self).reProdIm
      ((Metric.isBounded_Icc _ _).subset Ioo_subset_Icc_self))
  rw [← hK] at hkr
  have hk0 : k 0 = 0 := by
    obtain ⟨a, -, e⟩ := hray 0
    rw [e, smul_zero]
  let pos : ℂ → ℂ := fun u => endPoint + k u
  have hbox : ∀ u, pos u ∈ endBox := fun u => hkr.le (mem_range_self u)
  let c : ℂ → ℂ := fun u => L.place x (pos u)
  have hc : IsEmbedding c :=
    (L.place x).isEmbedding.comp ((Homeomorph.addLeft endPoint).isEmbedding.comp hk)
  have h0 : dir (c 0) ∈ L.data.points := by
    simpa [c, pos, hk0, endPoint, lowerEnd] using L.dir_place_lowerEnd_mem_points x .gap true
  have hB : ∀ z, z ≠ 0 → dir (c z) ∉ L.data.points := fun z hz h => by
    have hm := endBox_subset_coreBox (hbox z)
    obtain ⟨r, b, e⟩ := L.exists_lowerEnd_of_mem_points (coreBox_subset_strip hm) h
    have hzb := (hbox z).1.2
    rcases lowerEnd_mem_coreBox (e ▸ hm) with e' | e'
    · refine hz (hk.injective (add_left_cancel (a := endPoint) ?_))
      rw [hk0, add_zero]
      exact e.trans e'
    · rw [← e] at e'
      linarith
  obtain ⟨G, hG, hGp, hGr⟩ := L.data.exists_branchChart hπ hc h0 hB
  have hGr' : range G = π ⁻¹' (L.stripPoint x '' endBox) := by
    rw [hGr, ← range_comp]
    congr 1
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨pos u, hbox u, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu⟩ : z - endPoint ∈ range k := hkr.ge (by simpa using hz)
      exact ⟨u, by show equatorPoint (L.place x (endPoint + k u)) = _; rw [hu]; simp [stripPoint]⟩
  have hoff : ∀ w : ℂ, w.im ≠ 0 → pos (w ^ 2) ∈ L.offSet x := fun w hw => by
    refine L.mem_offSet_of_coreBox (endBox_subset_coreBox (hbox _)) fun h => Or.inl ?_
    obtain ⟨a, ha, e⟩ := hray (w ^ 2)
    simp only [pos, e] at h ⊢
    simp only [Complex.add_im, Complex.add_re, endPoint, Complex.smul_im, Complex.smul_re,
      smul_eq_mul, zero_add, pow_two, Complex.mul_im, Complex.mul_re] at h ⊢
    have h' : w.re * w.im + w.im * w.re = 0 := (mul_eq_zero.1 h).resolve_left ha.ne'
    rcases mul_eq_zero.1 (show w.re * w.im = 0 by linarith) with h1 | h1
    · rw [h1]
      nlinarith [mul_pos ha (mul_self_pos.2 hw)]
    · exact absurd h1 hw
  -- the upper half plane is on one sheet, the lower on the other
  have hsheet : ∀ (G' : ℂ → Y), Continuous G' → (∀ w, π (G' w) = L.stripPoint x (pos (w ^ 2))) →
      ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, w.im ≠ 0) → ∀ w₀ ∈ S, ∀ i,
        G' w₀ = L.onSheet s i x (pos (w₀ ^ 2)) →
        EqOn G' (fun w => L.onSheet s i x (pos (w ^ 2))) S := by
    intro G' hG' hG'p S hS hSim w₀ hw₀ i hi
    refine lifts_eqOn hπ hS hG'.continuousOn ((L.continuousOn_onSheet_offSet i).comp
      (continuous_const.add (hk.continuous.comp (continuous_pow 2))).continuousOn
      fun w hw => hoff w (hSim w hw)) (fun w hw => ?_) (fun w hw => ?_) hw₀ hi
    · rw [hG'p, L.pi_onSheet hs _ (hoff w (hSim w hw))]
    · rw [hG'p]
      exact L.notMem_carrier hs hne hπ ⟨_, hoff w (hSim w hw)⟩
  set n := L.num x
  obtain ⟨G', hG', hG'p, hG'r, hI⟩ : ∃ G' : ℂ → Y, IsEmbedding G' ∧
      (∀ w, π (G' w) = L.stripPoint x (pos (w ^ 2))) ∧ range G' = range G ∧
      G' Complex.I = L.onSheet s (parity n) x (pos (Complex.I ^ 2)) := by
    have hp : π (G Complex.I) = L.stripPoint x (pos (Complex.I ^ 2)) := hGp _
    have hp' : π (G (-Complex.I)) = L.stripPoint x (pos (Complex.I ^ 2)) :=
      (hGp _).trans (by rw [neg_sq]; rfl)
    have hIo := hoff Complex.I (by simp)
    rcases L.eq_onSheet_or hall hp hIo n with h | h
    · exact ⟨G, hG, hGp, rfl, h⟩
    refine ⟨G ∘ Neg.neg, hG.comp (Homeomorph.neg ℂ).isEmbedding, fun w => (hGp _).trans
      (by rw [neg_sq]; rfl), (Homeomorph.neg ℂ).surjective.range_comp G, ?_⟩
    refine (L.eq_onSheet_or hall hp' hIo n).resolve_right fun h' => ?_
    have h2 := hG.injective (h.trans h'.symm)
    norm_num [Complex.ext_iff] at h2
  have htop := hsheet G' hG'.continuous hG'p _ (convex_halfSpace_im_gt 0).isPreconnected
    (fun w hw => ne_of_gt hw) Complex.I (by simp) _ hI
  have hbot := hsheet G' hG'.continuous hG'p _ (convex_halfSpace_im_lt 0).isPreconnected
    (fun w hw => ne_of_lt hw) (-Complex.I) (by simp) (parity (n + 1)) <| by
      have hp : π (G' (-Complex.I)) = L.stripPoint x (pos ((-Complex.I) ^ 2)) := hG'p _
      refine (L.eq_onSheet_or hall hp (hoff _ (by simp)) n).resolve_left fun h => ?_
      rw [neg_sq, ← hI] at h
      have h2 := hG'.injective h
      norm_num [Complex.ext_iff] at h2
  exact ⟨G', k, hG', hk, hkr, hray, hG'p, hG'r.trans hGr', hoff,
    fun w => ⟨fun h => htop h, fun h => hbot h⟩⟩

include hπ hs hne hall in
/-- **The lifts about the stub after the gap.**  They change their sheets along it. -/
theorem exists_eastLift (x : X) : ∃ σ τ : ℂ → Y, ContinuousOn σ stubBox ∧
    ContinuousOn τ stubBox ∧ (∀ z ∈ stubBox, π (σ z) = L.stripPoint x z) ∧
    (∀ z ∈ stubBox, π (τ z) = L.stripPoint x z) ∧ (∀ z ∈ stubBox, σ z ≠ τ z) ∧
    (∀ z ∈ stubBox, ∀ y, π y = L.stripPoint x z → y = σ z ∨ y = τ z) ∧
    (∀ z ∈ stubBox, 0 < z.im → σ z = L.onSheet s (parity (L.num x)) x z) ∧
    ∀ z ∈ stubBox, z.im < 0 → σ z = L.onSheet s (parity (L.num x + 1)) x z := by
  classical
  obtain ⟨G, k, hG, hk, hkr, hray, hGp, -, hoff, hsheet⟩ := L.exists_endChart hs hne hall hπ x
  have hB : ∀ z ∈ stubBox, L.stripPoint x z ∉ L.data.carrier := fun z hz h => by
    have hm := stubBox_subset_coreBox hz
    obtain ⟨r, b, e⟩ := L.exists_lowerEnd_of_mem_points (coreBox_subset_strip hm)
      ((L.data.equatorPoint_mem_carrier_iff g.succ_pos _).1 h)
    rcases lowerEnd_mem_coreBox (e ▸ hm) with e' | e'
    · exact hz.1.1.ne' (congrArg Complex.re (e.trans e'))
    · exact hz.1.2.ne ((congrArg Complex.re e).trans e')
  have hconv : Convex ℝ stubBox := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have : ContractibleSpace stubBox := hconv.contractibleSpace
    ⟨⟨0, 0⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have : LocallyPathConnectedSpace stubBox :=
    (isOpen_Ioo.reProdIm isOpen_Ioo : IsOpen stubBox).locallyPathConnectedSpace
  obtain ⟨σs, hσs, hσne, hσall⟩ := exists_sheets_of_map hπ
    (⟨fun z : stubBox => L.stripPoint x z,
      (L.isEmbedding_stripPoint x).continuous.comp continuous_subtype_val⟩ : C(_, _))
    fun z => hB z z.2
  let f : Fin 2 → ℂ → Y := fun i z =>
    if h : z ∈ stubBox then σs i ⟨z, h⟩ else s 0 ⟨pole, L.pole_mem_upperOff⟩
  have hf : ∀ i z, ∀ h : z ∈ stubBox, f i z = σs i ⟨z, h⟩ := fun i z h => dif_pos h
  have hfc : ∀ i, ContinuousOn (f i) stubBox := fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (σs i).continuous.congr fun z => (hf i z z.2).symm
  have hfp : ∀ i, ∀ z ∈ stubBox, π (f i z) = L.stripPoint x z := fun i z h => by
    rw [hf i z h]
    exact hσs i _
  have hfne : ∀ i, ∀ z ∈ stubBox, f i z ≠ f (1 - i) z := fun i z h => by
    rw [hf i z h, hf _ z h]
    fin_cases i
    exacts [hσne _, (hσne _).symm]
  have hfall : ∀ i, ∀ z ∈ stubBox, ∀ y, π y = L.stripPoint x z →
      y = f i z ∨ y = f (1 - i) z := fun i z h y hy => by
    obtain ⟨j, rfl⟩ := hσall y ⟨z, h⟩ hy
    by_cases hj : j = i
    · exact Or.inl (by rw [hf i z h, hj])
    · exact Or.inr (by rw [hf _ z h, eq_one_sub hj])
  -- near a point on the stub the chart follows one lift
  let pos : ℂ → ℂ := fun w => endPoint + k (w ^ 2)
  have hpc : Continuous pos := continuous_const.add (hk.continuous.comp (continuous_pow 2))
  have h1 : pos 1 ∈ stubBox := by
    have hbox : pos 1 ∈ endBox := hkr.le (mem_range_self _)
    obtain ⟨a, ha, e⟩ := hray 1
    simp only [pos, one_pow, e, endPoint, endBox, stubBox, Complex.mem_reProdIm, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re, Complex.one_im,
      smul_eq_mul, mul_one, mul_zero, add_zero, mem_Ioo] at hbox ⊢
    exact ⟨⟨by linarith, by linarith [hbox.1.2]⟩, by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
    ((isOpen_Ioo.reProdIm isOpen_Ioo : IsOpen stubBox).preimage hpc) 1 h1
  obtain ⟨i, hi⟩ : ∃ i, G 1 = f i (pos 1) := by
    obtain ⟨i, hi⟩ := hσall (G 1) ⟨_, h1⟩ (hGp 1)
    exact ⟨i, by rw [hf i _ h1, hi]⟩
  have heq : EqOn G (fun w => f i (pos w)) (ball 1 δ) :=
    lifts_eqOn hπ (convex_ball _ _).isPreconnected hG.continuous.continuousOn
      ((hfc i).comp hpc.continuousOn hδsub)
      (fun w hw => by rw [hGp, hfp i _ (hδsub hw)])
      (fun w hw => by rw [hGp]; exact hB _ (hδsub hw)) (mem_ball_self hδ) hi
  have hside : ∀ (m : ℕ) (S : Set ℂ), Convex ℝ S → S ⊆ stubBox → (∀ z ∈ S, z.im ≠ 0) →
      ∀ w ∈ ball (1 : ℂ) δ, pos w ∈ S → G w = L.onSheet s (parity m) x (pos w) →
      ∀ z ∈ S, f i z = L.onSheet s (parity m) x z := by
    intro m S hS hSb hSim w hw hwS hGw z hz
    have hSoff : ∀ z ∈ S, z ∈ L.offSet x := fun z hz =>
      L.mem_offSet_of_coreBox (stubBox_subset_coreBox (hSb hz)) fun h => absurd h (hSim z hz)
    obtain ⟨j, hj⟩ := L.exists_eqOn_onSheet hs hne hπ hall hS.isPreconnected hwS hSoff
      ((hfc i).mono hSb) fun z hz => hfp i z (hSb hz)
    rw [hj hz, L.onSheet_injective hne (hSoff _ hwS)
      (((hj hwS).symm.trans (heq hw).symm).trans hGw)]
  have hpim : ∀ w : ℂ, ∃ a : ℝ, 0 < a ∧ (pos w).im = a * (2 * w.re * w.im) := fun w => by
    obtain ⟨a, ha, e⟩ := hray (w ^ 2)
    refine ⟨a, ha, ?_⟩
    simp only [pos, e]
    simp only [endPoint, Complex.add_im, Complex.smul_im, smul_eq_mul, zero_add, pow_two,
      Complex.mul_im]
    ring
  have hbu : ∀ t : ℝ, |t| < δ → (⟨1, t⟩ : ℂ) ∈ ball (1 : ℂ) δ := fun t ht => by
    rw [mem_ball, dist_eq_norm,
      show (⟨1, t⟩ : ℂ) - 1 = (t : ℂ) * Complex.I from Complex.ext (by simp) (by simp),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact ht
  refine ⟨f i, f (1 - i), hfc i, hfc _, hfp i, hfp _, hfne i, hfall i, fun z hz hzi => ?_,
    fun z hz hzi => ?_⟩
  · have hw := hbu (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    refine hside (L.num x) (stubBox ∩ {z | 0 < z.im}) (hconv.inter (convex_halfSpace_im_gt 0))
      inter_subset_left (fun z hz => ne_of_gt hz.2) _ hw ⟨hδsub hw, ?_⟩
      ((hsheet _).1 (half_pos hδ)) z ⟨hz, hzi⟩
    obtain ⟨a, ha, e⟩ := hpim ⟨1, δ / 2⟩
    show 0 < (pos _).im
    rw [e]
    exact mul_pos ha (by simp [hδ])
  · have hw := hbu (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    refine hside (L.num x + 1) (stubBox ∩ {z | z.im < 0}) (hconv.inter (convex_halfSpace_im_lt 0))
      inter_subset_left (fun z hz => ne_of_lt hz.2) _ hw ⟨hδsub hw, ?_⟩
      ((hsheet _).2 (neg_neg_of_pos (half_pos hδ))) z ⟨hz, hzi⟩
    obtain ⟨a, ha, e⟩ := hpim ⟨1, -(δ / 2)⟩
    show (pos _).im < 0
    rw [e]
    exact mul_neg_of_pos_of_neg ha (by simp [hδ])

end StripLayout

end FloerAnalysis.BDC

end
