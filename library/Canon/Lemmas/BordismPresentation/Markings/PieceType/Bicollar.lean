/-
The two sides of a curve of a marking and the annulus they form.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation

/-!
# The two sides of a curve

Each curve of a marking has exactly two sides.  Read on the annulus `5/6 ≤ |w| ≤ 6/5`, one of
them outside and the other inside the unit circle, they form an annulus around the curve.  As
the charts preserve orientation, the two sides induce opposite orientations on the curve.

## Main definitions

* `BordismPresentation.Markings.AreOpposite`, `BordismPresentation.Markings.matching`,
  `BordismPresentation.Markings.AreOpposite.bicollar`

## Main results

* `BordismPresentation.Markings.exists_areOpposite`
* `BordismPresentation.Markings.AreOpposite.eq_or_eq`
* `BordismPresentation.Markings.AreOpposite.degree_tau`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X}

/-! ### Turning an annulus inside out -/

/-- The map `w ↦ τ (w / |w|) / |w|`. -/
def turn (τ : Circle ≃ₜ Circle) (w : ℂ) : ℂ := (τ (Jordan.dir w) : ℂ) / (‖w‖ : ℂ)

/-- Turning inverts the norm. -/
theorem norm_turn (τ : Circle ≃ₜ Circle) (w : ℂ) : ‖turn τ w‖ = ‖w‖⁻¹ := by
  simp [turn, Circle.norm_coe]

/-- On the unit circle turning is the homeomorphism of the circle. -/
theorem turn_of_norm_eq_one (τ : Circle ≃ₜ Circle) {w : ℂ} (hw : ‖w‖ = 1) :
    turn τ w = τ (Jordan.dir w) := by
  simp [turn, hw]

/-- Turning is continuous off the origin. -/
theorem continuousOn_turn (τ : Circle ≃ₜ Circle) : ContinuousOn (turn τ) {0}ᶜ :=
  (continuous_subtype_val.comp_continuousOn
    (τ.continuous.comp_continuousOn Jordan.continuousOn_dir)).div
    (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun _ hw => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)

/-- Turning is injective off the origin. -/
theorem injOn_turn (τ : Circle ≃ₜ Circle) : InjOn (turn τ) {0}ᶜ := by
  intro a ha b hb h
  have hn : ‖a‖ = ‖b‖ := inv_injective (by rw [← norm_turn τ a, h, norm_turn])
  have hb0 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
  have h' : (τ (Jordan.dir a) : ℂ) = τ (Jordan.dir b) := by
    simpa [turn, hn, hb0] using h
  rw [← Jordan.norm_mul_dir ha, ← Jordan.norm_mul_dir hb, hn, τ.injective (Subtype.ext h')]

/-- A point of norm one is its direction. -/
theorem dir_eq_self {w : ℂ} (hw : ‖w‖ = 1) : (Jordan.dir w : ℂ) = w := by
  have h := Jordan.norm_mul_dir (z := w) (by rintro rfl; simp at hw)
  simpa [hw] using h

/-! ### The parametrisations of a circle -/

/-- The circle of a side is parametrised by the circle. -/
theorem exists_circleHomeo (s : Side M) :
    ∃ e : Circle ≃ₜ ↥(sideCurve s), ∀ z, (e z : S) = sideMap s z := by
  have := X.t2Space
  have hmem : ∀ z : Circle, sideMap s z ∈ sideCurve s :=
    fun z => sideMap_mem_sideCurve s (Circle.norm_coe z)
  have hb : ∀ z : Circle, (z : ℂ) ∈ closedBand := fun z =>
    sphere_subset_closedBand (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z : Circle => (⟨sideMap s z, hmem z⟩ : ↥(sideCurve s))) ⟨?_, ?_⟩)
    (((continuousOn_sideMap s).comp_continuous continuous_subtype_val hb).subtype_mk _),
    fun z => rfl⟩
  · exact fun a b h => Circle.ext (injOn_sideMap s (hb a) (hb b) (congrArg Subtype.val h))
  · rintro ⟨_, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- The change of parametrisation between two sides on the same circle. -/
def matching {s t : Side M} (h : sideCurve s = sideCurve t) : Circle ≃ₜ Circle :=
  (exists_circleHomeo s).choose.trans
    ((Homeomorph.setCongr h).trans (exists_circleHomeo t).choose.symm)

/-- The defining property of the change of parametrisation. -/
theorem sideMap_matching {s t : Side M} (h : sideCurve s = sideCurve t) (z : Circle) :
    sideMap t (matching h z) = sideMap s z := by
  rw [← (exists_circleHomeo t).choose_spec, ← (exists_circleHomeo s).choose_spec, matching]
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rfl

/-- Two different sides on the curve `c`. -/
structure AreOpposite (c : Set S) (s t : Side M) : Prop where
  mem : c ∈ M.curves
  left : sideCurve s = c
  right : sideCurve t = c
  ne : s ≠ t

namespace AreOpposite

variable {c : Set S} {s t : Side M} (h : AreOpposite c s t)

include h in
/-- The two sides may be exchanged. -/
theorem symm : AreOpposite c t s :=
  ⟨h.mem, h.right, h.left, h.ne.symm⟩

/-- The change of parametrisation between the two sides. -/
def tau : Circle ≃ₜ Circle :=
  matching (h.left.trans h.right.symm)

/-- The annulus around the curve formed by the two sides. -/
def bicollar (w : ℂ) : S :=
  if 1 ≤ ‖w‖ then sideMap s w else sideMap t (turn h.tau w)

/-- Outside the unit circle the annulus is the first side. -/
theorem bicollar_of_one_le {w : ℂ} (hw : 1 ≤ ‖w‖) : h.bicollar w = sideMap s w :=
  if_pos hw

/-- Inside the unit circle the annulus is the turned second side. -/
theorem bicollar_of_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    h.bicollar w = sideMap t (turn h.tau w) := by
  rcases hw.lt_or_eq with hw | hw
  · exact if_neg hw.not_ge
  rw [h.bicollar_of_one_le hw.ge, turn_of_norm_eq_one _ hw, tau, sideMap_matching, dir_eq_self hw]

/-- Turning carries the inner half of the annulus into the closed band. -/
theorem turn_mem {w : ℂ} (hw : w ∈ biAnnulus) (hw' : ‖w‖ ≤ 1) :
    turn h.tau w ∈ closedBand := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_mem_biAnnulus hw)
  have h' : ‖w‖⁻¹ ≤ 6 / 5 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith [hw.1]
  rw [closedBand, mem_ofPred_eq, norm_turn]
  exact ⟨(one_le_inv₀ hpos).2 hw', h'.trans (by norm_num)⟩

/-- The outer half of the annulus is in the closed band. -/
theorem mem_closedBand_of_one_le {w : ℂ} (hw : w ∈ biAnnulus) (hw' : 1 ≤ ‖w‖) : w ∈ closedBand :=
  ⟨hw', hw.2.trans (by norm_num)⟩

/-- The annulus is continuous. -/
theorem continuousOn_bicollar : ContinuousOn h.bicollar biAnnulus := by
  have h₁ : ContinuousOn h.bicollar (biAnnulus ∩ {w | 1 ≤ ‖w‖}) :=
    ((continuousOn_sideMap s).mono fun w hw => mem_closedBand_of_one_le hw.1 hw.2).congr
      fun w hw => h.bicollar_of_one_le hw.2
  have h₂ : ContinuousOn h.bicollar (biAnnulus ∩ {w | ‖w‖ ≤ 1}) :=
    ((continuousOn_sideMap t).comp
      ((continuousOn_turn h.tau).mono fun w hw => ne_zero_of_mem_biAnnulus hw.1)
      fun w hw => h.turn_mem hw.1 hw.2).congr fun w hw => h.bicollar_of_le_one hw.2
  refine (h₁.union_of_isClosed h₂
    (isCompact_biAnnulus.isClosed.inter (isClosed_le continuous_const continuous_norm))
    (isCompact_biAnnulus.isClosed.inter (isClosed_le continuous_norm continuous_const))).mono
    fun w hw => ?_
  rcases le_total 1 ‖w‖ with h' | h'
  · exact Or.inl ⟨hw, h'⟩
  · exact Or.inr ⟨hw, h'⟩

/-- The annulus is injective. -/
theorem injOn_bicollar : InjOn h.bicollar biAnnulus := by
  have key : ∀ v ∈ biAnnulus, ∀ w ∈ biAnnulus, 1 ≤ ‖v‖ → ‖w‖ < 1 →
      h.bicollar v ≠ h.bicollar w := fun v hv w hw h₁ h₂ e => by
    rw [h.bicollar_of_one_le h₁, h.bicollar_of_le_one h₂.le] at e
    refine h.ne (eq_of_sideMap_eq (h.turn_mem hw h₂.le) (mem_closedBand_of_one_le hv h₁) ?_
      e.symm).1.symm
    rw [norm_turn]
    exact (one_lt_inv₀ (norm_pos_iff.2 (ne_zero_of_mem_biAnnulus hw))).2 h₂
  intro v hv w hw e
  rcases le_or_gt 1 ‖v‖ with h₁ | h₁ <;> rcases le_or_gt 1 ‖w‖ with h₂ | h₂
  · rw [h.bicollar_of_one_le h₁, h.bicollar_of_one_le h₂] at e
    exact injOn_sideMap s (mem_closedBand_of_one_le hv h₁) (mem_closedBand_of_one_le hw h₂) e
  · exact absurd e (key v hv w hw h₁ h₂)
  · exact absurd e.symm (key w hw v hv h₂ h₁)
  · rw [h.bicollar_of_le_one h₁.le, h.bicollar_of_le_one h₂.le] at e
    exact injOn_turn h.tau (ne_zero_of_mem_biAnnulus hv) (ne_zero_of_mem_biAnnulus hw)
      (injOn_sideMap t (h.turn_mem hv h₁.le) (h.turn_mem hw h₂.le) e)

/-- The unit circle goes to the curve. -/
theorem bicollar_mem_curve {w : ℂ} (hw : ‖w‖ = 1) : h.bicollar w ∈ c := by
  rw [h.bicollar_of_one_le hw.ge]
  exact h.left ▸ sideMap_mem_sideCurve s hw

/-- Off the unit circle the annulus lies in the two pairs of pants. -/
theorem bicollar_mem_pants {w : ℂ} (hw : w ∈ biAnnulus) :
    (1 < ‖w‖ → h.bicollar w ∈ s.1.1) ∧ (‖w‖ < 1 → h.bicollar w ∈ t.1.1) := by
  refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
  · rw [h.bicollar_of_one_le h₁.le]
    exact sideMap_mem s h₁ (hw.2.trans (by norm_num))
  · rw [h.bicollar_of_le_one h₁.le]
    refine sideMap_mem t ?_ (h.turn_mem hw h₁.le).2
    rw [norm_turn]
    exact (one_lt_inv₀ (norm_pos_iff.2 (ne_zero_of_mem_biAnnulus hw))).2 h₁

include h in
/-- The curve and the pairs of pants consist of planar points. -/
theorem isPlanarAt_bicollar {w : ℂ} (hw : w ∈ biAnnulus) : IsPlanarAt (h.bicollar w) := by
  rcases lt_trichotomy ‖w‖ 1 with h₁ | h₁ | h₁
  · exact t.1.2.isPlanarAt ((h.bicollar_mem_pants hw).2 h₁)
  · exact isPlanarAt_of_notMem_boundary X
      (disjoint_left.1 (M.disjoint_boundary c h.mem) (h.bicollar_mem_curve h₁))
  · exact s.1.2.isPlanarAt ((h.bicollar_mem_pants hw).1 h₁)

/-- The open annulus around the curve is open. -/
theorem isOpen_image_interior : IsOpen (h.bicollar '' interior biAnnulus) :=
  have := X.t2Space
  isOpen_image_of_injOn isOpen_interior (h.continuousOn_bicollar.mono interior_subset)
    (h.injOn_bicollar.mono interior_subset) fun _ hw => h.isPlanarAt_bicollar (interior_subset hw)

/-- The curve lies in the open annulus. -/
theorem curve_subset : c ⊆ h.bicollar '' interior biAnnulus := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := (Set.ext_iff.1 h.left x).2 hx
  rw [mem_sphere_zero_iff_norm] at hw
  refine ⟨w, ?_, h.bicollar_of_one_le hw.ge⟩
  rw [interior_biAnnulus, mem_ofPred_eq, hw]
  norm_num

/-- A point of the annulus on the curve comes from the unit circle. -/
theorem norm_eq_one_of_mem {w : ℂ} (hw : w ∈ biAnnulus) (hc : h.bicollar w ∈ c) : ‖w‖ = 1 := by
  have hoff : ∀ u : Side M, h.bicollar w ∉ u.1.1 := fun u hu =>
    (mem_region.1 (subset_region u.1.2 hu)).2 c h.mem hc
  rcases lt_trichotomy ‖w‖ 1 with h₁ | h₁ | h₁
  · exact absurd ((h.bicollar_mem_pants hw).2 h₁) (hoff t)
  · exact h₁
  · exact absurd ((h.bicollar_mem_pants hw).1 h₁) (hoff s)

include h in
/-- **A curve has no third side.** -/
theorem eq_or_eq {u : Side M} (hu : sideCurve u = c) : u = s ∨ u = t := by
  have hy : sideMap u 1 ∈ c := hu ▸ sideMap_mem_sideCurve u norm_one
  obtain ⟨_, ⟨w, hw, rfl⟩, v, hv, hvw⟩ := mem_closure_iff_nhds.1
    (sideMap_mem_closure_band u norm_one.ge (by norm_num)) _
        (h.isOpen_image_interior.mem_nhds (h.curve_subset hy))
  have hw' := interior_subset hw
  rcases le_total 1 ‖w‖ with h₁ | h₁
  · rw [h.bicollar_of_one_le h₁] at hvw
    exact Or.inl (eq_of_sideMap_eq (band_subset_closedBand hv) (mem_closedBand_of_one_le hw' h₁)
      hv.1 hvw).1
  · rw [h.bicollar_of_le_one h₁] at hvw
    exact Or.inr (eq_of_sideMap_eq (band_subset_closedBand hv) (h.turn_mem hw' h₁) hv.1 hvw).1

/-- **The two sides induce opposite orientations on the curve.** -/
theorem degree_tau : Circle.degree (h.tau : C(Circle, Circle)) = -1 := by
  have hE := X.finrank_eq_two
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hmem : ∀ r : ℝ, 5 / 6 < r → r < 6 / 5 → (r : ℂ) ∈ interior biAnnulus := fun r h₁ h₂ => by
    rw [interior_biAnnulus, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨h₁, h₂⟩
  set w₁ : ℂ := ((11 / 10 : ℝ) : ℂ) with hw₁def
  set w₀ : ℂ := ((11 / 12 : ℝ) : ℂ) with hw₀def
  have hn₁ : ‖w₁‖ = 11 / 10 := by rw [hw₁def, Complex.norm_real]; norm_num
  have hn₀ : ‖w₀‖ = 11 / 12 := by rw [hw₀def, Complex.norm_real]; norm_num
  -- the annulus preserves orientation outside, hence everywhere
  have hout : PreservesOrientationAt X.orientation h.bicollar w₁ := by
    refine (preservesOrientationAt_sideMap s (by rw [hn₁]; norm_num)
      (by rw [hn₁]; norm_num)).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show w₁ ∈ {w : ℂ | 1 < ‖w‖} by rw [mem_ofPred_eq, hn₁]; norm_num)] with w hw
    exact (h.bicollar_of_one_le (le_of_lt hw)).symm
  have hseg : IsPreconnected ((fun r : ℝ => (r : ℂ)) '' Icc (11 / 12) (11 / 10)) :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hin : PreservesOrientationAt X.orientation h.bicollar w₀ :=
    preservesOrientationAt_of_isPreconnected hE isOpen_interior
      (h.continuousOn_bicollar.mono interior_subset) (h.injOn_bicollar.mono interior_subset) hseg
      (by
        rintro _ ⟨r, hr, rfl⟩
        exact hmem r (by linarith [hr.1]) (by linarith [hr.2]))
      (mem_image_of_mem _ (by norm_num)) hout (mem_image_of_mem _ (by norm_num))
  -- inside it is the chart of the second side after the turned side model
  let g : ℂ → ℂ := sideModel t.2 ∘ turn h.tau
  set O : Set ℂ := {w | 5 / 6 < ‖w‖ ∧ ‖w‖ < 1} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hO0 : O ⊆ {0}ᶜ := fun w hw e => by
    rw [mem_singleton_iff] at e
    subst e
    have := hw.1
    norm_num at this
  have hTO : MapsTo (turn h.tau) O {0}ᶜ := fun w hw e => by
    rw [mem_singleton_iff, ← norm_eq_zero, norm_turn, inv_eq_zero, norm_eq_zero] at e
    exact hO0 hw e
  have hgc : ContinuousOn g O :=
    (continuousOn_sideModel t.2).comp ((continuousOn_turn _).mono hO0) hTO
  have hgi : InjOn g O := fun a ha b hb e =>
    injOn_turn _ (hO0 ha) (hO0 hb) (injective_sideModel t.2 e)
  have hw₀ : w₀ ∈ O := by rw [hOdef, mem_ofPred_eq, hn₀]; norm_num
  have hz₀ : PreservesOrientationAt X.orientation t.1.2.chart (g w₀) := by
    refine t.1.2.isPieceChart_chart.2.2.2.1 _ (sideModel_mem_openPants t.2 ?_ ?_) <;>
      rw [norm_turn, hn₀] <;> norm_num
  have hF : h.bicollar =ᶠ[𝓝 w₀] t.1.2.chart ∘ g := by
    filter_upwards [hO.mem_nhds hw₀] with w hw
    rw [h.bicollar_of_le_one hw.2.le]
    rfl
  have hg : IsOrientationPreservingAt g w₀ := by
    refine (Complex.isOrientationPreservingAt_or_conj hO hgc hgi hw₀).resolve_right fun hc => ?_
    have hc' : IsOrientationPreservingAt (g ∘ conj) (conj w₀) :=
      (hc.conj Complex.conjCLE).congr (Eventually.of_forall fun w => by
        simp [g, Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm])
    refine not_preservesOrientationAt_conj (hin.congr hF) ?_
    have hz : PreservesOrientationAt X.orientation t.1.2.chart ((g ∘ conj) (conj w₀)) := by
      simpa using hz₀
    exact hz.comp_right hc'
  have hturn : IsOrientationPreservingAt (turn h.tau) w₀ :=
    IsOrientationPreservingAt.of_comp_left hg
      (isOrientationPreservingAt_sideModel t.2 (hTO hw₀)) isOpen_compl_singleton
      (continuousOn_sideModel t.2) (injective_sideModel t.2).injOn (hTO hw₀)
      ((continuousOn_turn _).continuousAt (isOpen_compl_singleton.mem_nhds (hO0 hw₀)))
  exact degree_eq_neg_one_of_preserving h.tau (hO0 hw₀) EventuallyEq.rfl hturn

end AreOpposite

/-- **A curve has two sides.** -/
theorem exists_areOpposite {c : Set S} (hc : c ∈ M.curves) :
    ∃ s t : Side M, AreOpposite c s t := by
  have := X.t2Space
  classical
  obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
  obtain ⟨W, hW, P, P', hP, hP', hWP⟩ := exists_nhds_two_pants hc hy
  have hyS : ∀ {R : Set S}, IsPants M R → y ∉ R := fun hR hyR =>
    (mem_region.1 (subset_region hR hyR)).2 c hc hy
  have hyb : y ∉ I.boundary S := disjoint_left.1 (M.disjoint_boundary c hc) hy
  obtain ⟨Q, hQ, hyQ⟩ : ∃ Q, IsPants M Q ∧ y ∈ closure Q := by
    have h : y ∈ closure (P ∪ P') := by
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨z, ⟨hzV, hzW⟩, hz⟩ := mem_closure_iff_nhds.1 (mem_closure_region M hyb) (V ∩ W)
        (inter_mem hV hW)
      exact ⟨z, hzV, hWP ⟨hzW, (mem_region.1 hz).2 c hc⟩⟩
    rw [closure_union] at h
    rcases h with h | h
    exacts [⟨P, hP, h⟩, ⟨P', hP', h⟩]
  obtain ⟨k, hk⟩ := exists_sideCurve_of_mem_closure hQ hyQ (hyS hQ)
  set s : Side M := (⟨Q, hQ⟩, k) with hs_def
  have hs : sideCurve s = c := sideCurve_eq_of_mem hc hk hy
  by_contra hne
  push Not at hne
  have honly : ∀ u : Side M, sideCurve u = c → u = s := fun u hu => by
    by_contra hus
    exact hne u s ⟨hc, hu, hs, hus⟩
  -- all other pieces stay away from the point
  let Ann : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < 61 / 50}
  have hAnn : IsOpen Ann :=
    isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  have hAimg : ∀ l, IsOpen (sideModel l '' Ann) := fun l =>
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two Complex.finrank_real_complex
      Complex.finrank_real_complex hAnn ((continuousOn_sideModel l).mono fun _ hw => hw.1)
      (injective_sideModel l).injOn
  have hrest : ∀ {R : Set S} (hR : IsPants M R), ∀ᶠ x in 𝓝 y,
      x ∈ R → x ∈ sideMap s '' closedBand := fun {R} hR => by
    let O : Set ℂ := ⋃ l ∈ {l | ((⟨R, hR⟩, l) : Side M) = s}, sideModel l '' Ann
    have hC : IsCompact (hR.chart '' (Planar.holedDisc 2 Planar.pantsHoles \ O)) :=
      (isCompact_closedPants.diff (isOpen_biUnion fun l _ => hAimg l)).image_of_continuousOn
        (hR.isPieceChart_chart.1.mono sdiff_subset)
    have hyC : y ∉ hR.chart '' (Planar.holedDisc 2 Planar.pantsHoles \ O) := by
      rintro ⟨z, ⟨hz, hzO⟩, hzy⟩
      obtain ⟨l, v, hv, rfl⟩ := exists_side_of_notMem_openPants hz fun h => hyS hR
        (hzy ▸ (Set.ext_iff.1 hR.image_chart _).1 (mem_image_of_mem _ h))
      rw [mem_sphere_zero_iff_norm] at hv
      have hy' : y ∈ sideCurve ((⟨R, hR⟩, l) : Side M) :=
        hzy ▸ sideMap_mem_sideCurve ((⟨R, hR⟩, l) : Side M) hv
      refine hzO (mem_iUnion₂.2 ⟨l, honly _ (sideCurve_eq_of_mem hc hy' hy), v, ⟨?_, ?_⟩, rfl⟩)
      · rintro rfl
        simp at hv
      · rw [hv]
        norm_num
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hyC] with x hx hxR
    obtain ⟨z, hz, rfl⟩ := (Set.ext_iff.1 hR.image_chart x).2 hxR
    by_cases hzO : z ∈ O
    · obtain ⟨l, hl, w, hw, rfl⟩ := mem_iUnion₂.1 hzO
      refine ⟨w, mem_closedBand_of_sideModel_mem l hw.1 hw.2.le
        (openHoledDisc_subset 2 _ hz), ?_⟩
      rw [← (hl : ((⟨R, hR⟩, l) : Side M) = s)]
      rfl
    · exact absurd ⟨z, ⟨openHoledDisc_subset 2 _ hz, hzO⟩, rfl⟩ hx
  have hA : sideMap s '' closedBand ∈ 𝓝 y := by
    filter_upwards [hrest hP, hrest hP', hW] with x h₁ h₂ hxW
    by_cases hxc : x ∈ c
    · exact image_mono sphere_subset_closedBand ((Set.ext_iff.1 hs x).2 hxc)
    · exact (hWP ⟨hxW, hxc⟩).elim h₁ h₂
  obtain ⟨w, hw, rfl⟩ := hk
  rw [mem_sphere_zero_iff_norm] at hw
  have hwB : w ∈ closedBand := sphere_subset_closedBand (mem_sphere_zero_iff_norm.2 hw)
  have hint := (isPlanarAt_image_iff isCompact_closedBand (continuousOn_sideMap s)
    (injOn_sideMap s) hwB).1
    (IsPlanarAt.of_mem_interior (mem_interior_iff_mem_nhds.2 hA)
      (isPlanarAt_of_notMem_boundary X hyb))
  have hle : interior closedBand ⊆ {w : ℂ | 1 < ‖w‖} := by
    refine (interior_mono (t := (ball (0 : ℂ) 1)ᶜ) fun v hv => by simpa using hv.1).trans ?_
    rw [interior_compl, closure_ball _ one_ne_zero]
    intro v hv
    simpa using hv
  exact absurd (hle hint) (by simp [hw])

end BordismPresentation.Markings
