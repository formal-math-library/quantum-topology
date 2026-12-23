/-
The core of a piece from the cores of the pieces left by one of its curves.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Core
import Canon.Lemmas.Surface.TypeHandle

/-!
# Cutting a piece along one curve inside it

A curve inside a piece cuts it into one or two smaller pieces, those of the pairs of pants on
its two sides.  The core of the piece is theirs with the annulus around the curve: two cores
joined along the annulus, or one core with a handle.

## Main results

* `BordismPresentation.Markings.AreOpposite.inner_eq`
* `BordismPresentation.Markings.AreOpposite.exists_isCore_of_disjoint`
* `BordismPresentation.Markings.AreOpposite.exists_isCore_of_subset`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S}

/-- The inversion of the circle has degree `-1`. -/
theorem degree_inv : Circle.degree (⟨fun z : Circle => z⁻¹, continuous_inv⟩ : C(Circle, Circle))
    = -1 := by
  rw [← Circle.degree_zpow (-1)]
  exact congrArg Circle.degree (ContinuousMap.ext fun z => (zpow_neg_one z).symm)

/-- A point of norm `6/5` is on the circle of radius `6/5`. -/
theorem exists_collarCircle_eq (u : Side M) {v : ℂ} (hv : ‖v‖ = 6 / 5) :
    ∃ z, collarCircle u z = sideMap u v :=
  ⟨Jordan.dir v, congrArg (sideMap u) (by
    have h := Jordan.norm_mul_dir (z := v) (norm_pos_iff.1 (by rw [hv]; norm_num))
    rw [hv] at h
    simpa using h)⟩

/-- Pieces of a set cut along one more curve. -/
theorem exists_subpiece (U : Set S) {c : Set S} (hc : c ∈ M.curves) {P : Set S}
    (hP : IsPants M P) :
    ∃ V, IsCutComponent I (insert c (outer M U)) V ∧ P ⊆ V := by
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  have hsub : insert c (outer M U) ⊆ M.curves := insert_subset hc fun d hd => hd.1
  have hr := region_anti (I := I) hsub
  exact ⟨_, ⟨y, hr (subset_region hP hy), rfl⟩,
    (isConnected_of_isCutComponent hP).isPreconnected.subset_connectedComponentIn hy
      ((subset_region hP).trans hr)⟩

namespace AreOpposite

variable {c : Set S} {s t : Side M} (h : AreOpposite c s t)

/-! ### The annulus around the curve -/

/-- The outer circle of the annulus. -/
theorem bicollar_outer_eq (z : Circle) : h.bicollar ((6 / 5 : ℂ) * z) = collarCircle s z :=
  h.bicollar_of_one_le (by rw [norm_six_fifths_mul]; norm_num)

/-- The inner circle of the annulus. -/
theorem bicollar_inner_eq (z : Circle) :
    h.bicollar ((5 / 6 : ℂ) * z) = collarCircle t (h.tau z) := by
  have hn : ‖(5 / 6 : ℂ) * z‖ = 5 / 6 := by simp [Circle.norm_coe]
  rw [h.bicollar_of_le_one (by rw [hn]; norm_num), collarCircle, turn, hn,
    show (5 / 6 : ℂ) * z = ((5 / 6 : ℝ) : ℂ) * z by norm_num,
    Jordan.dir_ofReal_mul (by norm_num : (0 : ℝ) < 5 / 6) z]
  congr 1
  push_cast
  ring

/-- The second side up to radius `6/5` lies in the annulus. -/
theorem exists_bicollar_eq_right {u : ℂ} (h₁ : 1 ≤ ‖u‖) (h₂ : ‖u‖ ≤ 6 / 5) :
    ∃ w ∈ biAnnulus, h.bicollar w = sideMap t u := by
  have hpos : 0 < ‖u‖ := one_pos.trans_le h₁
  set z := h.tau.symm (Jordan.dir u) with hz
  have hn : ‖((‖u‖⁻¹ : ℝ) : ℂ) * z‖ = ‖u‖⁻¹ := by simp [Circle.norm_coe]
  have hle : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
  · rw [hn, le_inv_comm₀ (by norm_num) hpos]
    linarith
  · rw [hn]
    linarith
  · rw [h.bicollar_of_le_one (hn.trans_le hle), turn, hn, Jordan.dir_ofReal_mul (inv_pos.2 hpos) z,
        hz,
      Homeomorph.apply_symm_apply]
    refine congrArg (sideMap t) ?_
    rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm]
    exact Jordan.norm_mul_dir (norm_pos_iff.1 hpos)

/-- The two bands lie in the annulus. -/
theorem band_subset_image :
    sideMap s '' band ∪ sideMap t '' band ⊆ h.bicollar '' biAnnulus := by
  rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact ⟨v, ⟨by linarith [hv.1], hv.2.le⟩, h.bicollar_of_one_le hv.1.le⟩
  · exact h.exists_bicollar_eq_right hv.1.le hv.2.le

/-- The annulus is the curve and the two half open bands with their circles. -/
theorem bicollar_cases {w : ℂ} (hw : w ∈ biAnnulus) :
    h.bicollar w ∈ c ∨ ∃ u v, (u = s ∨ u = t) ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ 6 / 5 ∧
      h.bicollar w = sideMap u v := by
  rcases lt_trichotomy ‖w‖ 1 with h₁ | h₁ | h₁
  · refine Or.inr ⟨t, turn h.tau w, Or.inr rfl, ?_, ?_, h.bicollar_of_le_one h₁.le⟩
    · rw [norm_turn]
      exact (one_lt_inv₀ (norm_pos_iff.2 (ne_zero_of_mem_biAnnulus hw))).2 h₁
    · rw [norm_turn, inv_le_comm₀ (norm_pos_iff.2 (ne_zero_of_mem_biAnnulus hw)) (by norm_num)]
      linarith [hw.1]
  · exact Or.inl (h.bicollar_mem_curve h₁)
  · exact Or.inr ⟨s, w, Or.inl rfl, h₁, hw.2, h.bicollar_of_one_le h₁.le⟩

include h in
/-- The annulus lies in a piece containing the curve. -/
theorem image_subset (hU : M.IsAdapted U) (hcU : c ⊆ U) : h.bicollar '' biAnnulus ⊆ U := by
  rintro _ ⟨w, hw, rfl⟩
  rcases h.bicollar_cases hw with hc | ⟨u, v, hu, hv₁, hv₂, huv⟩
  · exact hcU hc
  · rw [huv]
    refine pants_subset_of_sideCurve_subset hU ?_ (sideMap_mem u hv₁ (hv₂.trans (by norm_num)))
    rcases hu with rfl | rfl
    exacts [h.left ▸ hcU, h.right ▸ hcU]

include h in
/-- The annulus avoids the bands of the other sides. -/
theorem image_disjoint_band {u : Side M} (hus : u ≠ s) (hut : u ≠ t) :
    Disjoint (h.bicollar '' biAnnulus) (sideMap u '' band) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
  rcases h.bicollar_cases hw with hc | ⟨u', v', hu', hv'₁, hv'₂, huv⟩
  · exact (mem_region.1 (subset_region u.1.2 (image_band_subset u ⟨v, hv, hvw⟩))).2 c h.mem hc
  · rw [huv] at hvw
    have he : u = u' := (eq_of_sideMap_eq (band_subset_closedBand hv)
      ⟨hv'₁.le, hv'₂.trans (by norm_num)⟩ hv.1 hvw).1
    rcases hu' with rfl | rfl
    exacts [hus he, hut he]

include h in
/-- A core off the curve meets the annulus in circles of radius `6/5` of its sides. -/
theorem mem_core_inter {W : Set S} (hW : M.IsAdapted W) (hcW : Disjoint c W) {x : S}
    (hx : x ∈ core M W) (hxZ : x ∈ h.bicollar '' biAnnulus) :
    (s.1.1 ⊆ W ∧ x ∈ range (collarCircle s)) ∨ (t.1.1 ⊆ W ∧ x ∈ range (collarCircle t)) := by
  obtain ⟨w, hw, rfl⟩ := hxZ
  rcases h.bicollar_cases hw with hc | ⟨u, v, hu, hv₁, hv₂, huv⟩
  · exact absurd (core_subset hx) (disjoint_left.1 hcW hc)
  rw [huv] at hx ⊢
  have huW : u.1.1 ⊆ W := (u.1.2.subset_or_disjoint hW).resolve_right fun hd =>
    disjoint_left.1 hd (sideMap_mem u hv₁ (hv₂.trans (by norm_num))) (core_subset hx)
  have hcu : sideCurve u = c := by
    rcases hu with rfl | rfl
    exacts [h.left, h.right]
  have hout : IsOuter W u := by
    refine ⟨huW, fun hsub => ?_⟩
    obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c h.mem).isConnected.nonempty
    exact disjoint_left.1 hcW hy (hsub (hcu.symm ▸ hy))
  have hv : ‖v‖ = 6 / 5 := hv₂.eq_of_not_lt fun hlt =>
    (mem_core.1 hx).2 u hout ⟨v, ⟨hv₁, hlt⟩, rfl⟩
  obtain ⟨z, hz⟩ := exists_collarCircle_eq u hv
  rcases hu with rfl | rfl
  exacts [Or.inl ⟨huW, z, hz⟩, Or.inr ⟨huW, z, hz⟩]

/-- **Across the curve the windings are opposite.** -/
theorem outerWinding_add {f : S → Circle} (hf : ContinuousOn f (h.bicollar '' biAnnulus)) :
    outerWinding f s + outerWinding f t = 0 := by
  have hc : ContinuousOn (f ∘ h.bicollar) biAnnulus :=
    hf.comp h.continuousOn_bicollar (mapsTo_image _ _)
  have hsub : closedBall (0 : ℂ) (6 / 5) \ ball 0 (5 / 6) ⊆ biAnnulus := fun x hx => by
    simpa [biAnnulus, and_comm] using hx
  have hann := Circle.winding_eq_of_continuousOn_annulus (g := f ∘ h.bicollar) (p := 0)
    (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num : (5 / 6 : ℝ) ≤ 6 / 5) (hc.mono hsub)
  have hs : outerWinding f s = Circle.winding (f ∘ h.bicollar) 0 (6 / 5) :=
    Circle.winding_congr (by norm_num) fun w hw => by
      rw [mem_sphere_zero_iff_norm] at hw
      simp only [Function.comp_apply, h.bicollar_of_one_le (hw ▸ by norm_num : 1 ≤ ‖w‖)]
  have hmemt : ∀ z, collarCircle t z ∈ h.bicollar '' biAnnulus := fun z => by
    obtain ⟨w, hw, hwz⟩ := h.exists_bicollar_eq_right (u := (6 / 5 : ℂ) * z)
      (by rw [norm_six_fifths_mul]; norm_num) (norm_six_fifths_mul z).le
    exact ⟨w, hw, hwz⟩
  let γ : C(Circle, Circle) := ⟨fun z => f (collarCircle t z),
    hf.comp_continuous (continuous_collarCircle t) hmemt⟩
  have ht : Circle.winding (f ∘ h.bicollar) 0 (5 / 6) = -outerWinding f t := by
    have hr : (0 : ℝ) ≤ 5 / 6 := by norm_num
    have hsp : ContinuousOn (f ∘ h.bicollar) (sphere 0 (5 / 6)) := hc.mono fun x hx => by
      rw [mem_sphere_zero_iff_norm] at hx
      rw [biAnnulus, mem_ofPred_eq, hx]
      norm_num
    have he : (⟨_, Circle.continuous_loop hr hsp⟩ : C(Circle, Circle)) =
        γ.comp (h.tau : C(Circle, Circle)) := ContinuousMap.ext fun z => by
      simp [γ, ← h.bicollar_inner_eq]
    rw [Circle.winding_eq_degree hr hsp, he, Circle.degree_comp, h.degree_tau,
      degree_eq_outerWinding (hf.mono (range_subset_iff.2 hmemt)) γ fun z => rfl]
    ring
  rw [hs, ← hann, ht]
  ring

/-! ### The smaller pieces -/

variable {V V' : Set S}

include h in
/-- A smaller piece is adapted, lies in the piece and misses the curve. -/
theorem subpiece_spec (hU : M.IsAdapted U) {P : Set S} (hPV : P ⊆ V) (hPU : P ⊆ U)
    (hP : IsPants M P) (hV : IsCutComponent I (insert c (outer M U)) V) :
    M.IsAdapted V ∧ V ⊆ U ∧ Disjoint c V := by
  refine ⟨⟨_, insert_subset h.mem fun d hd => hd.1, hV⟩, ?_, disjoint_left.2 fun x hxc hxV =>
    (mem_region.1 (subset_region hV hxV)).2 c (mem_insert _ _) hxc⟩
  refine (subset_or_disjoint_of_subset (subset_insert _ _) (isCutComponent_outer hU)
      hV).resolve_right
    fun hd => ?_
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  exact disjoint_left.1 hd (hPV hy) (hPU hy)

include h in
/-- The two smaller pieces and the curve fill the piece. -/
theorem mem_or_mem (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V)
    (hV' : IsCutComponent I (insert c (outer M U)) V') (htV' : t.1.1 ⊆ V') {x : S} (hx : x ∈ U)
    (hxc : x ∉ c) : x ∈ V ∨ x ∈ V' := by
  have hUo := isCutComponent_outer hU
  have hD : insert c (outer M U) ⊆ M.curves := insert_subset h.mem fun d hd => hd.1
  have hreg : ∀ {y}, y ∈ U → y ∉ c → y ∈ region I (insert c (outer M U)) := fun {y} hy hyc =>
    mem_region.2 ⟨notMem_boundary_of_isAdapted hU hy, forall_mem_insert.2
      ⟨hyc, (mem_region.1 (subset_region hUo hy)).2⟩⟩
  set W := connectedComponentIn (region I (insert c (outer M U))) x with hWdef
  have hxW : x ∈ W := mem_connectedComponentIn (hreg hx hxc)
  have hW : IsCutComponent I (insert c (outer M U)) W := ⟨x, hreg hx hxc, rfl⟩
  have hWU : W ⊆ U := (subset_or_disjoint_of_subset (subset_insert _ _) hUo hW).resolve_right
    fun hd => disjoint_left.1 hd hxW hx
  have hWc : ∀ {y}, y ∈ W → y ∉ c := fun {y} hy =>
    (mem_region.1 (subset_region hW hy)).2 c (mem_insert _ _)
  obtain ⟨y, hyW, hyc⟩ : ∃ y, y ∈ closure W ∧ y ∈ c := by
    by_contra! hne
    have hUW : U ⊆ W := (isConnected_of_isCutComponent hUo).isPreconnected
      |>.subset_of_closure_inter_subset (isOpen_of_isCutComponent M hD hW) ⟨x, hx, hxW⟩
        fun y hy => mem_of_mem_closure hD hW hy.1 (hreg hy.2 (hne y hy.1))
    obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c h.mem).isConnected.nonempty
    exact hWc (hUW (hcU hy)) hy
  obtain ⟨_, ⟨w, hw, rfl⟩, hwW⟩ := mem_closure_iff_nhds.1 hyW _
    (h.isOpen_image_interior.mem_nhds (h.curve_subset hyc))
  rcases h.bicollar_cases (interior_subset hw) with hc | ⟨u, v, hu, hv₁, hv₂, huv⟩
  · exact absurd hc (hWc hwW)
  have hmem := sideMap_mem u hv₁ (hv₂.trans (by norm_num))
  rw [← huv] at hmem
  rcases hu with rfl | rfl
  · exact Or.inl (((eq_or_disjoint hV hW).resolve_right fun hd =>
      disjoint_left.1 hd hwW (hsV hmem)) ▸ hxW)
  · exact Or.inr (((eq_or_disjoint hV' hW).resolve_right fun hd =>
      disjoint_left.1 hd hwW (htV' hmem)) ▸ hxW)

include h in
/-- An outer side of a smaller piece is outer or one of the two sides. -/
theorem isOuter_or (hVs : M.IsAdapted V ∧ V ⊆ U ∧ Disjoint c V)
    (hU : M.IsAdapted U) (hV : IsCutComponent I (insert c (outer M U)) V) {u : Side M}
    (hu : IsOuter V u) : IsOuter U u ∨ u = s ∨ u = t := by
  by_cases hsub : sideCurve u ⊆ U
  · refine Or.inr (h.eq_or_eq ?_)
    by_contra hne
    obtain ⟨hVa, -, -⟩ := hVs
    have hy := sideMap_mem_sideCurve u (w := 1) norm_one
    rcases sideCurve_mem u with hcu | ⟨x₀, -, hb⟩
    · refine hu.2 ((curve_subset_or_disjoint hVa hcu).resolve_right fun hd => ?_)
      refine disjoint_left.1 hd hy (mem_of_mem_closure (insert_subset h.mem fun d hd => hd.1) hV
        (closure_mono hu.1 (sideCurve_subset_closure u hy)) (mem_region.2
          ⟨disjoint_left.1 (M.disjoint_boundary _ hcu) hy, forall_mem_insert.2
            ⟨fun hyc => hne (sideCurve_eq_of_mem h.mem hy hyc),
              (mem_region.1 (subset_region (isCutComponent_outer hU) (hsub hy))).2⟩⟩))
    · exact notMem_boundary_of_isAdapted hU (hsub hy)
        (connectedComponentIn_subset _ _ (hb ▸ hy))
  · exact Or.inl ⟨hu.1.trans hVs.2.1, hsub⟩

include h in
/-- The core of the piece from the smaller cores. -/
theorem core_eq (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V)
    (hV' : IsCutComponent I (insert c (outer M U)) V') (htV' : t.1.1 ⊆ V') :
    core M U = core M V ∪ core M V' ∪ h.bicollar '' biAnnulus := by
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
  have hVs := h.subpiece_spec hU hsV hsU s.1.2 hV
  have hVs' := h.subpiece_spec hU htV' htU t.1.2 hV'
  refine Subset.antisymm (fun x hx => ?_) ?_
  · by_cases hxc : x ∈ c
    · exact Or.inr (image_mono interior_subset (h.curve_subset hxc))
    · have key : ∀ {W}, (M.IsAdapted W ∧ W ⊆ U ∧ Disjoint c W) →
          IsCutComponent I (insert c (outer M U)) W → x ∈ W →
          x ∈ core M W ∨ x ∈ h.bicollar '' biAnnulus := fun {W} hWs hW hxW => by
        by_cases hxK : x ∈ core M W
        · exact Or.inl hxK
        simp only [mem_core, hxW, true_and, not_forall, not_not] at hxK
        obtain ⟨u, hu, hxu⟩ := hxK
        rcases h.isOuter_or hWs hU hW hu with ho | rfl | rfl
        · exact absurd hxu ((mem_core.1 hx).2 u ho)
        · exact Or.inr (h.band_subset_image (Or.inl hxu))
        · exact Or.inr (h.band_subset_image (Or.inr hxu))
      rcases h.mem_or_mem hU hcU hV hsV hV' htV' (core_subset hx) hxc with hxW | hxW
      · exact (key hVs hV hxW).imp_left Or.inl
      · exact (key hVs' hV' hxW).imp_left Or.inr
  · have hK : ∀ {W}, M.IsAdapted W → W ⊆ U → core M W ⊆ core M U := fun {W} hW hWU x hx => by
      refine mem_core.2 ⟨hWU (core_subset hx), fun u hu hxu => (mem_core.1 hx).2 u ⟨?_, ?_⟩ hxu⟩
      · exact (u.1.2.subset_or_disjoint hW).resolve_right fun hd =>
          disjoint_left.1 hd (image_band_subset u hxu) (core_subset hx)
      · exact fun hsub => hu.2 (hsub.trans hWU)
    refine union_subset (union_subset (hK hVs.1 hVs.2.1) (hK hVs'.1 hVs'.2.1)) fun x hx =>
      mem_core.2 ⟨h.image_subset hU hcU hx, fun u hu hxu => disjoint_left.1
        (h.image_disjoint_band (u := u) ?_ ?_) hx hxu⟩ <;> rintro rfl
    exacts [hu.2 (h.left.symm ▸ hcU), hu.2 (h.right.symm ▸ hcU)]

include h in
/-- The outer sides of the piece. -/
theorem isOuter_iff (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V)
    (hV' : IsCutComponent I (insert c (outer M U)) V') (htV' : t.1.1 ⊆ V') (u : Side M) :
    IsOuter U u ↔ (IsOuter V u ∨ IsOuter V' u) ∧ u ≠ s ∧ u ≠ t := by
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
  have hVs := h.subpiece_spec hU hsV hsU s.1.2 hV
  have hVs' := h.subpiece_spec hU htV' htU t.1.2 hV'
  constructor
  · intro hu
    refine ⟨?_, fun e => hu.2 (e ▸ h.left.symm ▸ hcU), fun e => hu.2 (e ▸ h.right.symm ▸ hcU)⟩
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent u.1.2).nonempty
    rcases h.mem_or_mem hU hcU hV hsV hV' htV' (hu.1 hy)
        ((mem_region.1 (subset_region u.1.2 hy)).2 c h.mem) with hyV | hyV
    · exact Or.inl ⟨(u.1.2.subset_or_disjoint hVs.1).resolve_right fun hd =>
        disjoint_left.1 hd hy hyV, fun hsub => hu.2 (hsub.trans hVs.2.1)⟩
    · exact Or.inr ⟨(u.1.2.subset_or_disjoint hVs'.1).resolve_right fun hd =>
        disjoint_left.1 hd hy hyV, fun hsub => hu.2 (hsub.trans hVs'.2.1)⟩
  · rintro ⟨hu | hu, hus, hut⟩
    · exact (h.isOuter_or hVs hU hV hu).resolve_right (by rintro (rfl | rfl) <;> simp at *)
    · exact (h.isOuter_or hVs' hU hV' hu).resolve_right (by rintro (rfl | rfl) <;> simp at *)

include h in
/-- The two sides are outer in the pieces on their sides. -/
theorem isOuter_left (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V) : IsOuter V s := by
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  refine ⟨hsV, fun hsub => ?_⟩
  obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c h.mem).isConnected.nonempty
  exact disjoint_left.1 (h.subpiece_spec hU hsV hsU s.1.2 hV).2.2 hy (hsub (h.left.symm ▸ hy))

include h in
/-- The curves inside the piece. -/
theorem inner_eq (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V)
    (hV' : IsCutComponent I (insert c (outer M U)) V') (htV' : t.1.1 ⊆ V') :
    inner M U = insert c (inner M V ∪ inner M V') := by
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
  have hVs := h.subpiece_spec hU hsV hsU s.1.2 hV
  have hVs' := h.subpiece_spec hU htV' htU t.1.2 hV'
  ext d
  constructor
  · rintro ⟨hd, hdU⟩
    rcases eq_or_ne d c with rfl | hne
    · exact mem_insert _ _
    obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve d hd).isConnected.nonempty
    rcases h.mem_or_mem hU hcU hV hsV hV' htV' (hdU hy)
        (disjoint_left.1 (M.pairwise_disjoint hd h.mem hne) hy) with hyV | hyV
    · exact Or.inr (Or.inl ⟨hd, (curve_subset_or_disjoint hVs.1 hd).resolve_right fun hd' =>
        disjoint_left.1 hd' hy hyV⟩)
    · exact Or.inr (Or.inr ⟨hd, (curve_subset_or_disjoint hVs'.1 hd).resolve_right fun hd' =>
        disjoint_left.1 hd' hy hyV⟩)
  · rintro (rfl | ⟨hd, hdV⟩ | ⟨hd, hdV⟩)
    exacts [⟨h.mem, hcU⟩, ⟨hd, hdV.trans hVs.2.1⟩, ⟨hd, hdV.trans hVs'.2.1⟩]

/-! ### The two cases -/

/-- The outer circle of the annulus consists of boundary points of it. -/
theorem not_isPlanarAt_outer {A : Set ℂ} (hA : IsCompact A) (hAb : A ⊆ biAnnulus) {z : Circle}
    (hz : (6 / 5 : ℂ) * z ∈ A) (hx : collarCircle s z ∈ h.bicollar '' A) :
    ¬ IsPlanarAt (⟨collarCircle s z, hx⟩ : ↥(h.bicollar '' A)) := by
  have := X.t2Space
  intro hp
  have hint := (isPlanarAt_image_iff hA (h.continuousOn_bicollar.mono hAb)
    (h.injOn_bicollar.mono hAb) hz).1 (by
      rw [show (⟨h.bicollar ((6 / 5 : ℂ) * z), mem_image_of_mem _ hz⟩ : ↥(h.bicollar '' A)) =
        ⟨collarCircle s z, hx⟩ from Subtype.ext (h.bicollar_outer_eq z)]
      exact hp)
  have := interior_mono hAb hint
  rw [interior_biAnnulus, mem_ofPred_eq, norm_six_fifths_mul] at this
  exact lt_irrefl _ this.2

/-- The inner circle of the annulus consists of boundary points of it. -/
theorem not_isPlanarAt_inner {A : Set ℂ} (hA : IsCompact A) (hAb : A ⊆ biAnnulus) {z : Circle}
    (hz : (5 / 6 : ℂ) * h.tau.symm z ∈ A) (hx : collarCircle t z ∈ h.bicollar '' A) :
    ¬ IsPlanarAt (⟨collarCircle t z, hx⟩ : ↥(h.bicollar '' A)) := by
  have := X.t2Space
  intro hp
  have hint := (isPlanarAt_image_iff hA (h.continuousOn_bicollar.mono hAb)
    (h.injOn_bicollar.mono hAb) hz).1 (by
      rw [show (⟨h.bicollar ((5 / 6 : ℂ) * h.tau.symm z), mem_image_of_mem _ hz⟩ :
        ↥(h.bicollar '' A)) = ⟨collarCircle t z, hx⟩ from Subtype.ext
          ((h.bicollar_inner_eq _).trans (congrArg (collarCircle t) (h.tau.apply_symm_apply z)))]
      exact hp)
  have := interior_mono hAb hint
  rw [interior_biAnnulus, mem_ofPred_eq] at this
  simp [Circle.norm_coe] at this

/-- The points of the two circles of the annulus. -/
theorem circle_mem_biAnnulus (z : Circle) :
    (6 / 5 : ℂ) * z ∈ biAnnulus ∧ (5 / 6 : ℂ) * z ∈ biAnnulus := by
  constructor <;> simp [biAnnulus, Circle.norm_coe] <;> norm_num

include h in
/-- The circles of radius `6/5` of the two sides lie in the annulus. -/
theorem collarCircle_mem_image (z : Circle) :
    collarCircle s z ∈ h.bicollar '' biAnnulus ∧ collarCircle t z ∈ h.bicollar '' biAnnulus :=
  ⟨⟨_, (circle_mem_biAnnulus z).1, h.bicollar_outer_eq z⟩,
    ⟨_, (circle_mem_biAnnulus (h.tau.symm z)).2,
      by rw [h.bicollar_inner_eq, Homeomorph.apply_symm_apply]⟩⟩

include h in
/-- **Two cores joined along the annulus.** -/
theorem exists_isCore_of_disjoint (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V)
    (hV' : IsCutComponent I (insert c (outer M U)) V') (htV' : t.1.1 ⊆ V')
    (hVV' : Disjoint V V') {g g' : ℕ} {T T' : Finset (Side M)} (hT : IsCore M V g T)
    (hT' : IsCore M V' g' T') :
    ∃ T₀ : Finset (Side M), T₀.card + 2 = T.card + T'.card ∧ IsCore M U (g + g') T₀ := by
  classical
  have := X.t2Space
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
  have hVs := h.subpiece_spec hU hsV hsU s.1.2 hV
  have hVs' := h.subpiece_spec hU htV' htU t.1.2 hV'
  have hsT : s ∈ T := (hT.mem_iff s).2 (h.isOuter_left hU hcU hV hsV)
  have htT : t ∈ T' := (hT'.mem_iff t).2 (h.symm.isOuter_left hU hcU hV' htV')
  have hTT : Disjoint T T' := Finset.disjoint_left.2 fun u hu hu' => by
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent u.1.2).nonempty
    exact disjoint_left.1 hVV' (((hT.mem_iff u).1 hu).1 hy) (((hT'.mem_iff u).1 hu').1 hy)
  have htmem : t ∈ (T ∪ T').erase s :=
    Finset.mem_erase.2 ⟨h.ne.symm, Finset.mem_union_right _ htT⟩
  set T₀ := ((T ∪ T').erase s).erase t with hT₀
  have hcard : T₀.card + 2 = T.card + T'.card := by
    have h₁ := Finset.card_erase_add_one htmem
    have h₂ := Finset.card_erase_add_one (Finset.mem_union_left T' hsT)
    rw [← Finset.card_union_of_disjoint hTT, hT₀]
    omega
  obtain ⟨a, ha⟩ : ∃ a, T.card = a + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨s, hsT⟩).ne'
  obtain ⟨b, hb⟩ : ∃ b, T'.card = b + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨t, htT⟩).ne'
  set Z := h.bicollar '' biAnnulus with hZdef
  have hZ : IsOfType ↥Z 0 (1 + 1) 0 :=
    isOfType_planeImage isCompact_biAnnulus h.continuousOn_bicollar h.injOn_bicollar
        isOfType_biAnnulus
  have hKc : ∀ {W} {g : ℕ} {T : Finset (Side M)}, IsCore M W g T → IsClosed (core M W) :=
    fun hW => (isCompact_iff_compactSpace.2 hW.isOfType.compactSpace).isClosed
  have hnotV : ∀ {W}, Disjoint V' W → ¬ t.1.1 ⊆ W := fun hd hsub => by
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent t.1.2).nonempty
    exact disjoint_left.1 hd (htV' hy) (hsub hy)
  have hnotV' : ¬ s.1.1 ⊆ V' := fun hsub => by
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent s.1.2).nonempty
    exact disjoint_left.1 hVV' (hsV hy) (hsub hy)
  -- the first core with the annulus
  have hi₁ : Z ∩ core M V = range (collarCircle s) := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun z =>
      ⟨(h.collarCircle_mem_image z).1, collarCircle_mem_core hsV z⟩)
    exact ((h.mem_core_inter hVs.1 hVs.2.2 hx.2 hx.1).resolve_right fun h' =>
      hnotV hVV'.symm h'.1).2
  have h₁ : IsOfType ↥(Z ∪ core M V) (0 + g) (1 + a) 0 :=
    IsOfType.union_of_inter_eq_range hZ (ha ▸ hT.isOfType) (continuous_collarCircle s)
      (injective_collarCircle s) hi₁
      (by
        rintro ⟨x, hx⟩ ⟨z, rfl⟩
        exact h.not_isPlanarAt_outer isCompact_biAnnulus Subset.rfl (circle_mem_biAnnulus z).1 hx)
      (by
        rintro ⟨x, hx⟩ ⟨z, rfl⟩
        exact not_isPlanarAt_collarCircle (h.isOuter_left hU hcU hV hsV) z)
  -- the second core
  have hi₂ : (Z ∪ core M V) ∩ core M V' = range (collarCircle t) := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun z =>
      ⟨Or.inl (h.collarCircle_mem_image z).2, collarCircle_mem_core htV' z⟩)
    rcases hx.1 with hxZ | hxV
    · exact ((h.mem_core_inter hVs'.1 hVs'.2.2 hx.2 hxZ).resolve_left fun h' => hnotV' h'.1).2
    · exact absurd (core_subset hx.2) (disjoint_left.1 hVV' (core_subset hxV))
  have h₂ : IsOfType ↥(Z ∪ core M V ∪ core M V') (0 + g + g') (a + b) 0 :=
    IsOfType.union_of_inter_eq_range (n₁ := a) (by rwa [Nat.add_comm 1 a] at h₁)
      (hb ▸ hT'.isOfType) (continuous_collarCircle t) (injective_collarCircle t) hi₂
      (by
        rintro ⟨x, hx⟩ ⟨z, rfl⟩
        have hzV : collarCircle t z ∉ core M V := fun h' => hnotV hVV'.symm
          ((t.1.2.subset_or_disjoint hVs.1).resolve_right fun hd =>
            disjoint_left.1 hd (collarCircle_mem_pants t z) (core_subset h'))
        rw [isPlanarAt_union_iff (hKc hT) (h.collarCircle_mem_image z).2 hzV]
        exact h.not_isPlanarAt_inner isCompact_biAnnulus Subset.rfl (circle_mem_biAnnulus _).2 _)
      (by
        rintro ⟨x, hx⟩ ⟨z, rfl⟩
        exact not_isPlanarAt_collarCircle (h.symm.isOuter_left hU hcU hV' htV') z)
  have heq := h.core_eq hU hcU hV hsV hV' htV'
  refine ⟨T₀, hcard, fun u => ?_, ?_, fun f hf => ?_⟩
  · simp only [hT₀, Finset.mem_erase, Finset.mem_union, hT.mem_iff, hT'.mem_iff,
      h.isOuter_iff hU hcU hV hsV hV' htV' u]
    tauto
  · rw [show T₀.card = a + b by omega]
    rw [Nat.zero_add] at h₂
    refine h₂.of_homeomorph (Homeomorph.setCongr ?_)
    rw [heq, union_comm Z, union_right_comm]
  · rw [heq] at hf
    have h₃ := h.outerWinding_add (hf.mono subset_union_right)
    have h₄ := Finset.add_sum_erase _ (outerWinding f) htmem
    have h₅ := Finset.add_sum_erase _ (outerWinding f) (Finset.mem_union_left T' hsT)
    rw [Finset.sum_union hTT,
      hT.sum_eq_zero f (hf.mono (subset_union_left.trans subset_union_left)),
      hT'.sum_eq_zero f (hf.mono (subset_union_right.trans subset_union_left))] at h₅
    rw [hT₀]
    linarith

include h in
/-- **One core with a handle.** -/
theorem exists_isCore_of_subset (hU : M.IsAdapted U) (hcU : c ⊆ U)
    (hV : IsCutComponent I (insert c (outer M U)) V) (hsV : s.1.1 ⊆ V) (htV : t.1.1 ⊆ V)
    {g : ℕ} {T : Finset (Side M)} (hT : IsCore M V g T) :
    ∃ T₀ : Finset (Side M), T₀.card + 2 = T.card ∧ IsCore M U (g + 1) T₀ := by
  classical
  have := X.t2Space
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  have hVs := h.subpiece_spec hU hsV hsU s.1.2 hV
  have hsO := h.isOuter_left hU hcU hV hsV
  have htO := h.symm.isOuter_left hU hcU hV htV
  have hsT : s ∈ T := (hT.mem_iff s).2 hsO
  have htmem : t ∈ T.erase s := Finset.mem_erase.2 ⟨h.ne.symm, (hT.mem_iff t).2 htO⟩
  set T₀ := (T.erase s).erase t with hT₀
  have hcard : T₀.card + 2 = T.card := by
    have h₁ := Finset.card_erase_add_one htmem
    have h₂ := Finset.card_erase_add_one hsT
    rw [hT₀]
    omega
  obtain ⟨a, ha⟩ : ∃ a, T.card = a + 2 := ⟨T.card - 2, by omega⟩
  set A := core M V with hAdef
  set B := h.bicollar '' cutAnnulus with hBdef
  have hcutb : cutAnnulus ⊆ biAnnulus := fun w hw => ⟨hw.1, hw.2.1⟩
  have hfar : ∀ z : Circle,
      (6 / 5 : ℂ) * z ∈ cutAnnulus ∧ (5 / 6 : ℂ) * z ∈ cutAnnulus := fun z => by
    have h₁ := abs_norm_sub_norm_le ((6 / 5 : ℂ) * z) Complex.I
    have h₂ := abs_norm_sub_norm_le ((5 / 6 : ℂ) * z) Complex.I
    simp only [norm_mul, Circle.norm_coe, Complex.norm_I, mul_one] at h₁ h₂
    norm_num at h₁ h₂
    constructor <;> simp [cutAnnulus, Circle.norm_coe] <;> norm_num <;> linarith
  let a₁ : C(Circle, ↥A) := ⟨fun z => ⟨collarCircle s z, collarCircle_mem_core hsV z⟩,
    (continuous_collarCircle s).subtype_mk _⟩
  let a₂ : C(Circle, ↥A) := ⟨fun z => ⟨collarCircle t (h.tau z⁻¹), collarCircle_mem_core htV _⟩,
    ((continuous_collarCircle t).comp (h.tau.continuous.comp continuous_inv)).subtype_mk _⟩
  let b₁ : C(Circle, ↥B) := ⟨fun z => ⟨collarCircle s z, _, (hfar z).1, h.bicollar_outer_eq z⟩,
    (continuous_collarCircle s).subtype_mk _⟩
  let b₂ : C(Circle, ↥B) := ⟨fun z => ⟨collarCircle t (h.tau z⁻¹), _, (hfar z⁻¹).2,
      h.bicollar_inner_eq z⁻¹⟩,
    ((continuous_collarCircle t).comp (h.tau.continuous.comp continuous_inv)).subtype_mk _⟩
  have hAB : A ∩ B = Subtype.val '' (range a₁ ∪ range a₂) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · rcases h.mem_core_inter hVs.1 hVs.2.2 hx.1 (image_mono hcutb hx.2) with
        ⟨-, z, rfl⟩ | ⟨-, z, rfl⟩
      · exact ⟨a₁ z, Or.inl (mem_range_self z), rfl⟩
      · exact ⟨a₂ (h.tau.symm z)⁻¹, Or.inr (mem_range_self _), by simp [a₂]⟩
    · rintro _ ⟨_, ⟨z, rfl⟩ | ⟨z, rfl⟩, rfl⟩
      · exact ⟨(a₁ z).2, (b₁ z).2⟩
      · exact ⟨(a₂ z).2, (b₂ z).2⟩
  have hpA : ∀ x ∈ range a₁ ∪ range a₂, ¬ IsPlanarAt x := by
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [not_isPlanarAt_collarCircle hsO z, not_isPlanarAt_collarCircle htO _]
  have hpB : ∀ x ∈ range b₁ ∪ range b₂, ¬ IsPlanarAt x := by
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact h.not_isPlanarAt_outer isCompact_cutAnnulus hcutb (hfar z).1 _
    · exact h.not_isPlanarAt_inner isCompact_cutAnnulus hcutb
        (by simpa using (hfar z⁻¹).2) _
  have hcA : ∀ f : C(↥A, Circle),
      (∀ δ : C(Circle, ↥A), (∀ z, ¬ IsPlanarAt (δ z)) → (∀ z, δ z ∉ range a₁ ∪ range a₂) →
        Circle.degree (f.comp δ) = 0) →
      Circle.degree (f.comp a₁) + Circle.degree (f.comp a₂) = 0 := by
    intro f hf
    set F : S → Circle := Function.extend Subtype.val f fun _ => 1 with hFdef
    have hFA : ∀ x : ↥A, F x = f x := fun x => Subtype.val_injective.extend_apply _ _ _
    have hFc : ContinuousOn F A :=
      continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => (hFA x).symm)
    have hsum := hT.sum_eq_zero F hFc
    have hu : ∀ u, u.1.1 ⊆ V → ContinuousOn F (range (collarCircle u)) := fun u hu =>
      hFc.mono (range_subset_iff.2 (collarCircle_mem_core hu))
    have hdeg : ∀ u (hu' : u.1.1 ⊆ V), outerWinding F u = Circle.degree (f.comp
        ⟨fun z => ⟨collarCircle u z, collarCircle_mem_core hu' z⟩,
          (continuous_collarCircle u).subtype_mk _⟩) := fun u hu' =>
      (degree_eq_outerWinding (hu u hu') _ fun z => (hFA _).symm).symm
    rw [Finset.sum_eq_add s t h.ne (fun u hu hne => ?_) (fun hn => absurd hsT hn)
      (fun hn => absurd ((hT.mem_iff t).2 htO) hn)] at hsum
    · have e₁ : Circle.degree (f.comp a₁) = outerWinding F s := (hdeg s hsV).symm
      have e₂ : Circle.degree (f.comp a₂) = outerWinding F t := by
        rw [hdeg t htV, show f.comp a₂ = (f.comp ⟨fun z => ⟨collarCircle t z,
            collarCircle_mem_core htV z⟩, (continuous_collarCircle t).subtype_mk _⟩).comp
          ((h.tau : C(Circle, Circle)).comp ⟨fun z => z⁻¹, continuous_inv⟩) from rfl,
          Circle.degree_comp, Circle.degree_comp, h.degree_tau, degree_inv]
        ring
      rw [e₁, e₂]
      exact hsum
    · rw [hdeg u ((hT.mem_iff u).1 hu).1]
      refine hf _ (fun z => not_isPlanarAt_collarCircle ((hT.mem_iff u).1 hu) z) ?_
      rintro z (⟨w, hw⟩ | ⟨w, hw⟩)
      exacts [hne.1 (eq_of_collarCircle_eq (congrArg Subtype.val hw).symm),
        hne.2 (eq_of_collarCircle_eq (congrArg Subtype.val hw).symm)]
  have hsph : sphere Complex.I (1 / 10) ⊆ cutAnnulus := fun x hx => by
    have hx' := interior_subset (closedBall_I_subset (sphere_subset_closedBall hx))
    rw [mem_sphere, dist_eq_norm] at hx
    exact ⟨hx'.1, hx'.2, hx.ge⟩
  let hole : Circle → ℂ := fun z => Complex.I + (1 / 10 : ℂ) * z
  have hhole : ∀ z, hole z ∈ sphere Complex.I (1 / 10) := fun z => by
    simp [hole, Circle.norm_coe]
  have hcB : ∀ f : C(↥B, Circle),
      (∀ δ : C(Circle, ↥B), (∀ z, ¬ IsPlanarAt (δ z)) → (∀ z, δ z ∉ range b₁ ∪ range b₂) →
        Circle.degree (f.comp δ) = 0) →
      Circle.degree (f.comp b₁) + Circle.degree (f.comp b₂) = 0 := by
    intro f hf
    set F : S → Circle := Function.extend Subtype.val f fun _ => 1 with hFdef
    have hFB : ∀ x : ↥B, F x = f x := fun x => Subtype.val_injective.extend_apply _ _ _
    have hu : ContinuousOn (F ∘ h.bicollar) cutAnnulus :=
      (show ContinuousOn F B from
        continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => (hFB x).symm)).comp
        (h.continuousOn_bicollar.mono hcutb) (mapsTo_image _ _)
    let δ : C(Circle, ↥B) := ⟨fun z => ⟨h.bicollar (hole z), mem_image_of_mem _ (hsph (hhole z))⟩,
      ((h.continuousOn_bicollar.mono hcutb).comp_continuous (by fun_prop)
        fun z => hsph (hhole z)).subtype_mk _⟩
    have hδ : ∀ z, ¬ IsPlanarAt (δ z) := fun z hp => by
      have hint := interior_mono (t := (ball Complex.I (1 / 10))ᶜ)
        (fun w hw => by simpa [dist_eq_norm] using hw.2.2)
        ((isPlanarAt_image_iff isCompact_cutAnnulus (h.continuousOn_bicollar.mono hcutb)
          (h.injOn_bicollar.mono hcutb) (hsph (hhole z))).1 hp)
      rw [interior_compl, closure_ball _ (by norm_num)] at hint
      exact hint (sphere_subset_closedBall (hhole z))
    have hδ' : ∀ z, δ z ∉ range b₁ ∪ range b₂ := by
      have hint := fun z => closedBall_I_subset (sphere_subset_closedBall (hhole z))
      rw [interior_biAnnulus] at hint
      rintro z (⟨w, hw⟩ | ⟨w, hw⟩)
      · have e := h.injOn_bicollar (circle_mem_biAnnulus w).1 (hcutb (hsph (hhole z)))
          ((h.bicollar_outer_eq w).trans (congrArg Subtype.val hw))
        have := (hint z).2
        rw [← e, norm_six_fifths_mul] at this
        exact lt_irrefl _ this
      · have e := h.injOn_bicollar (circle_mem_biAnnulus w⁻¹).2 (hcutb (hsph (hhole z)))
          ((h.bicollar_inner_eq w⁻¹).trans (congrArg Subtype.val hw))
        have := (hint z).1
        rw [← e] at this
        simp [Circle.norm_coe] at this
    let γi : C(Circle, Circle) := ⟨fun z => (F ∘ h.bicollar) ((5 / 6 : ℂ) * z),
      hu.comp_continuous (by fun_prop) fun z => (hfar z).2⟩
    have key := degree_eq_of_cutAnnulus hu γi (f.comp b₁) (f.comp δ) (fun z => rfl)
      (fun z => by simp [b₁, Function.comp_apply, h.bicollar_outer_eq, ← hFB])
      (fun z => by simp [δ, hole, ← hFB]) (hf δ hδ hδ')
    have e₂ : f.comp b₂ = γi.comp ⟨fun z => z⁻¹, continuous_inv⟩ := ContinuousMap.ext fun z => by
      have := h.bicollar_inner_eq z⁻¹
      simp only [γi, b₂, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp_apply,
        this, ← hFB]
    rw [e₂, Circle.degree_comp, degree_inv, key]
    ring
  have hU₁ : IsOfType ↥(A ∪ B) (g + 1) (a + 1) 0 :=
    IsOfType.union_of_inter_eq_two_circles (ha ▸ hT.isOfType)
      (isOfType_planeImage isCompact_cutAnnulus (h.continuousOn_bicollar.mono hcutb)
        (h.injOn_bicollar.mono hcutb) isOfType_cutAnnulus)
      a₁ a₂ b₁ b₂ (fun z => rfl) (fun z => rfl)
      (fun z w e => injective_collarCircle s (congrArg Subtype.val e))
      (fun z w e => inv_injective (h.tau.injective
        (injective_collarCircle t (congrArg Subtype.val e))))
      (disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
        h.ne (eq_of_collarCircle_eq (congrArg Subtype.val (hz.trans hw.symm))))
      hAB hpA hpB hcA hcB
  -- the disc of the hole
  set D := h.bicollar '' closedBall Complex.I (1 / 10) with hDdef
  have hballb : closedBall Complex.I (1 / 10) ⊆ biAnnulus :=
    closedBall_I_subset.trans interior_subset
  have hDc := h.continuousOn_bicollar.mono hballb
  have hDi := h.injOn_bicollar.mono hballb
  have hoffA : ∀ v ∈ closedBall Complex.I (1 / 10), h.bicollar v ∉ A := fun v hv hvA => by
    have hint := closedBall_I_subset hv
    rw [interior_biAnnulus] at hint
    rcases h.mem_core_inter hVs.1 hVs.2.2 hvA (mem_image_of_mem _ (hballb hv)) with
      ⟨-, z, hz⟩ | ⟨-, z, hz⟩
    · have e := h.injOn_bicollar (circle_mem_biAnnulus z).1 (hballb hv)
        ((h.bicollar_outer_eq z).trans hz)
      have := hint.2
      rw [← e, norm_six_fifths_mul] at this
      exact lt_irrefl _ this
    · have e := h.injOn_bicollar (circle_mem_biAnnulus (h.tau.symm z)).2 (hballb hv)
        ((h.bicollar_inner_eq _).trans (by rw [Homeomorph.apply_symm_apply]; exact hz))
      have := hint.1
      rw [← e] at this
      simp [Circle.norm_coe] at this
  have hin : (A ∪ B) ∩ D = range fun z => h.bicollar (hole z) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun z =>
      ⟨Or.inr (mem_image_of_mem _ (hsph (hhole z))),
        mem_image_of_mem _ (sphere_subset_closedBall (hhole z))⟩)
    rintro _ ⟨hx, v, hv, rfl⟩
    obtain ⟨w, hw, hwv⟩ := hx.resolve_left (hoffA v hv)
    obtain rfl := h.injOn_bicollar (hcutb hw) (hballb hv) hwv
    have hd : ‖w - Complex.I‖ = 1 / 10 :=
      le_antisymm (by simpa [dist_eq_norm] using hv) hw.2.2
    refine ⟨⟨10 * (w - Complex.I), by simp [Submonoid.unitSphere, hd]⟩, ?_⟩
    simp [hole]
  have hU₂ : IsOfType ↥(A ∪ B ∪ D) (g + 1) a 0 :=
    IsOfType.union_of_inter_eq_range (g₂ := 0) (n₂ := 0) hU₁
      (isOfType_planeImage (isCompact_closedBall _ _) hDc hDi isOfType_closedBall_I)
      (h.continuousOn_bicollar.comp_continuous (by fun_prop)
        fun z => hballb (sphere_subset_closedBall (hhole z)))
      (fun z w e => Circle.ext (by
        simpa [hole] using hDi (sphere_subset_closedBall (hhole z))
          (sphere_subset_closedBall (hhole w)) e))
      hin
      (by
        rintro ⟨_, hxAB⟩ ⟨z, rfl⟩ hp
        have hnhds := IsPlanarAt.mem_nhds_of_subtype hxAB
          (h.isPlanarAt_bicollar (hballb (sphere_subset_closedBall (hhole z)))) hp
        have hcl : h.bicollar (hole z) ∈ closure (h.bicollar '' ball Complex.I (1 / 10)) := by
          refine ((hDc _ (sphere_subset_closedBall (hhole z))).mono
            ball_subset_closedBall).mem_closure_image ?_
          rw [closure_ball _ (by norm_num)]
          exact sphere_subset_closedBall (hhole z)
        obtain ⟨_, hy, v, hv, rfl⟩ := mem_closure_iff_nhds.1 hcl _ hnhds
        obtain ⟨w, hw, hwv⟩ := hy.resolve_left (hoffA v (ball_subset_closedBall hv))
        obtain rfl := h.injOn_bicollar (hcutb hw) (hballb (ball_subset_closedBall hv)) hwv
        rw [mem_ball, dist_eq_norm] at hv
        linarith [hw.2.2])
      (by
        rintro ⟨_, hxD⟩ ⟨z, rfl⟩ hp
        have hint := (isPlanarAt_image_iff (isCompact_closedBall _ _) hDc hDi
          (sphere_subset_closedBall (hhole z))).1 hp
        rw [interior_closedBall _ (by norm_num), mem_ball] at hint
        exact absurd (mem_sphere.1 (hhole z)) hint.ne)
  have hBD : B ∪ D = h.bicollar '' biAnnulus := by
    rw [hBdef, hDdef, ← image_union]
    refine congrArg _ (Subset.antisymm (union_subset hcutb hballb) fun w hw => ?_)
    rcases le_or_gt (1 / 10) ‖w - Complex.I‖ with hw' | hw'
    · exact Or.inl ⟨hw.1, hw.2, hw'⟩
    · exact Or.inr (by rw [mem_closedBall, dist_eq_norm]; exact hw'.le)
  have heq := h.core_eq hU hcU hV hsV hV htV
  rw [union_self] at heq
  refine ⟨T₀, hcard, fun u => ?_, ?_, fun f hf => ?_⟩
  · simp only [hT₀, Finset.mem_erase, hT.mem_iff, h.isOuter_iff hU hcU hV hsV hV htV u]
    tauto
  · rw [show T₀.card = a by omega]
    exact hU₂.of_homeomorph (Homeomorph.setCongr (by rw [union_assoc, hBD, heq]))
  · rw [heq] at hf
    have h₃ := h.outerWinding_add (hf.mono subset_union_right)
    have h₄ := Finset.add_sum_erase _ (outerWinding f) htmem
    have h₅ := Finset.add_sum_erase _ (outerWinding f) hsT
    rw [hT.sum_eq_zero f (hf.mono subset_union_left)] at h₅
    rw [hT₀]
    linarith

end AreOpposite

end BordismPresentation.Markings
