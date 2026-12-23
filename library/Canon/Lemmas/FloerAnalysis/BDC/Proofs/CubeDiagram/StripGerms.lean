/-
The curves on the sheets near a crossing of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegions
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.BranchChart

/-!
# The curves on the sheets near a crossing

Off the upper arcs a point of the surface over a strip is named by a sheet and a place.  The alpha
circles take such a point exactly when the place is on a lower arc which carries no loop, or on
the loop of the gap on the sheet of its lift; the beta circles exactly when the place is on the
loop of a short upper arc on the sheet of its lift.  Near a crossing of two of these curves a
sheet is a chart of the surface.

## Main results

* `FloerAnalysis.BDC.StripLayout.mem_alpha_onSheet_iff`,
  `FloerAnalysis.BDC.StripLayout.mem_beta_onSheet_iff`.
* `FloerAnalysis.BDC.StripLayout.exists_isOpen_onSheet`: a sheet is open in the surface.
-/

open Set Topology BranchedCover BranchedCover.BridgeModel Manifold3 Filter

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

variable {e : ℤˣ} {n : ℕ} {z : ℂ}

theorem across_along_bound (hz : |z.re| + |z.im| < 5) :
    |across e z| < 5 ∧ |along e z| < 5 := by
  have ha := abs_add_le z.re z.im
  have hb := abs_sub z.re z.im
  rcases across_along_cases e z with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> constructor
  · linarith
  · rw [show -z.re + z.im = -(z.re - z.im) by ring, abs_neg]
    linarith
  · linarith
  · rw [show -z.re - z.im = -(z.re + z.im) by ring, abs_neg]
    linarith

/-- Near the crossing there are no levels. -/
theorem lowerArc_hit_far {j : Fin n} {side : Bool} (hz : |z.re| + |z.im| < 5) :
    z ∉ lowerArc e (.hit j side) := fun h => by
  have h' := (mem_lowerArc_hit.1 h).1
  have := (abs_lt.1 (across_along_bound (e := e) hz).2).2
  linarith [le_level (j : ℕ)]

/-- The boxes of the levels keep away from the crossing. -/
theorem upperRim_mid_far {j : Fin n} (hz : |z.re| + |z.im| < 5) :
    z ∉ upperRim e (.mid j) := fun h => by
  obtain ⟨ha, hb⟩ := across_along_bound (e := e) hz
  have hw := (boxWidth_mem_Ico j.2).1
  have hl := le_level (j : ℕ)
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  refine h.2 (mem_upperInside_mid.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩) <;>
    linarith [(abs_lt.1 ha).1, (abs_lt.1 ha).2, (abs_lt.1 hb).1, (abs_lt.1 hb).2]

theorem mem_strip_of_lt (hz : |z.re| + |z.im| < 5) : z ∈ strip e n :=
  mem_strip_of_small (by linarith)

theorem isClosed_upperSet : IsClosed (upperSet e n) := by
  have h : ∀ a b : ℂ, IsClosed (segment ℝ a b) := fun a b => by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  exact (isClosed_iUnion_of_finite fun _ => h _ _).union (isClosed_iUnion_of_finite fun _ => h _ _)

end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y}
  (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
  {x : X} {z : ℂ} {i : Fin 2}

include hs in
theorem proj_onSheet (hz : z ∈ strip (L.turn x) (L.num x))
    (hu : z ∉ upperSet (L.turn x) (L.num x)) : π (L.onSheet s i x z) = L.stripPoint x z := by
  rw [L.onSheet_eq s i ((L.stripPoint_mem_upperOff_iff hz).2 hu), hs]

include hne in
theorem onSheet_inj (hz : z ∈ strip (L.turn x) (L.num x))
    (hu : z ∉ upperSet (L.turn x) (L.num x)) {j : Fin 2}
    (h : L.onSheet s i x z = L.onSheet s j x z) : i = j := by
  have hoff := (L.stripPoint_mem_upperOff_iff hz).2 hu
  rw [L.onSheet_eq s i hoff, L.onSheet_eq s j hoff] at h
  exact L.sheet_injective hne ⟨_, hoff⟩ h

theorem eq_onSheet (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
    (hz : z ∈ strip (L.turn x) (L.num x)) (hu : z ∉ upperSet (L.turn x) (L.num x)) {y : Y}
    (hy : π y = L.stripPoint x z) : ∃ k, y = L.onSheet s k x z := by
  obtain ⟨k, hk⟩ := hall y (hy ▸ (L.stripPoint_mem_upperOff_iff hz).2 hu)
  refine ⟨k, ?_⟩
  rw [L.onSheet_eq s k ((L.stripPoint_mem_upperOff_iff hz).2 hu)]
  convert hk.symm using 3
  exact hy.symm

include hs in
/-- The alpha circles on a sheet over a strip. -/
theorem mem_alpha_onSheet_iff (hc : L.IsStripCircles π root s α β)
    (hz : z ∈ strip (L.turn x) (L.num x)) (hu : z ∉ upperSet (L.turn x) (L.num x)) :
    L.onSheet s i x z ∈ (⋃ a, range (α a)) ↔
      (∃ r, r ≠ LowerRole.gap ∧ L.lowerIdx ⟨x, r⟩ ≠ L.rootLower root ∧
        z ∈ lowerArc (L.turn x) (n := L.num x) r) ∨
      (z ∈ gapRim ∧ L.onSheet s i x z =
        L.onSheet s (gapSheet (L.turn x) (L.num x) z) x z) := by
  have hoff := (L.stripPoint_mem_upperOff_iff hz).2 hu
  have hp := L.proj_onSheet hs hz hu (i := i)
  have hrim : z ∈ gapRim → (L.onSheet s i x z ∈ (⋃ a, range (α a)) ↔
      L.onSheet s i x z = L.onSheet s (gapSheet (L.turn x) (L.num x) z) x z) := fun h => by
    rw [L.onSheet_eq s (gapSheet _ _ _) hoff]
    exact hc.alpha_rim x z h hoff _ hp
  constructor
  · intro h
    obtain ⟨x', z', e, hz'⟩ := hc.alpha_over _ h
    rw [hp] at e
    have hz's : z' ∈ strip (L.turn x') (L.num x') := by
      rcases hz' with h' | ⟨r, -, -, h'⟩
      exacts [gapDisc_subset_strip h'.1, lowerArc_subset_strip r h']
    obtain ⟨rfl, rfl⟩ := L.place_inj hz hz's (equatorPoint_injective e)
    exact hz'.symm.imp id fun hr => ⟨hr, (hrim hr).1 h⟩
  · rintro (⟨r, hr, hroot, hmem⟩ | ⟨hr, he⟩)
    · refine hc.alpha_arc _ hroot (fun y h => ?_) _ ?_
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
        exact hr (eq_of_heq h')
      · rw [hp, L.lower_eq]
        exact mem_image_of_mem equatorPoint (mem_image_of_mem (L.place x) hmem)
    · exact (hrim hr).2 he

include hs hne in
/-- The beta circles on a sheet over a strip. -/
theorem mem_beta_onSheet_iff (hc : L.IsStripCircles π root s α β)
    (hz : z ∈ strip (L.turn x) (L.num x)) (hu : z ∉ upperSet (L.turn x) (L.num x)) :
    L.onSheet s i x z ∈ (⋃ a, range (β a)) ↔
      ∃ r, r ≠ UpperRole.south ∧ z ∈ upperRim (L.turn x) (n := L.num x) r ∧ i = upperSheet r := by
  have hoff := (L.stripPoint_mem_upperOff_iff hz).2 hu
  have hp := L.proj_onSheet hs hz hu (i := i)
  constructor
  · intro h
    rcases hc.beta_over _ h with ⟨j, -, -, w, hw, e⟩ | ⟨x', r, z', hr, hz', e⟩
    · rw [hp] at e
      obtain rfl := equatorPoint_injective e
      exact absurd (L.mem_upperSet_of_mem_upper hz hw) hu
    · rw [hp] at e
      obtain ⟨rfl, rfl⟩ :=
        L.place_inj hz (upperDisc_subset_strip r hz'.1) (equatorPoint_injective e)
      refine ⟨r, hr, hz', L.onSheet_inj hne hz hu ?_⟩
      rw [L.onSheet_eq s (upperSheet r) hoff]
      exact (hc.beta_rim x r hr z hz' hoff _ hp).1 h
  · rintro ⟨r, hr, hmem, rfl⟩
    exact (hc.beta_rim x r hr z hmem hoff _ hp).2 (L.onSheet_eq s _ hoff)

theorem continuousOn_onSheet_sdiff : ContinuousOn (L.onSheet s i x)
    (strip (L.turn x) (L.num x) \ upperSet (L.turn x) (L.num x)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hoff := fun w : ↥(strip (L.turn x) (L.num x) \ upperSet (L.turn x) (L.num x)) =>
    (L.stripPoint_mem_upperOff_iff w.2.1).2 w.2.2
  exact ((s i).continuous.comp (((continuous_equatorPoint.comp (L.place x).continuous).comp
    continuous_subtype_val).subtype_mk hoff)).congr fun w => (L.onSheet_eq s i (hoff w)).symm

include hs hne in
/-- **A sheet is open in the surface.** -/
theorem exists_isOpen_onSheet [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y) {A : Set ℂ}
    (hA : IsOpen A) (hAs : A ⊆ strip (L.turn x) (L.num x))
    (hAu : Disjoint A (upperSet (L.turn x) (L.num x))) :
    ∃ W, IsOpen W ∧ L.onSheet s i x '' A = W ∩ π ⁻¹' equator := by
  have hcont := continuous_of_isDoubleBranchedCover hπ
  refine ⟨interior (π ⁻¹' equator \ L.onSheet s i x '' A)ᶜ, isOpen_interior, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwu : w ∉ upperSet (L.turn x) (L.num x) := disjoint_left.1 hAu hw
    have hp := L.proj_onSheet hs (hAs hw) hwu (i := i)
    refine ⟨?_, by rw [mem_preimage, hp]; exact equatorPoint_mem_equator _⟩
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := ⟨1 - i, by fin_cases i <;> decide⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hd⟩ :=
      t2_separation fun e : L.onSheet s i x w = L.onSheet s j x w =>
        hj (L.onSheet_inj hne (hAs hw) hwu e).symm
    -- places near this one whose other lift is away from this lift
    have hev : ∀ᶠ w' in 𝓝 w, w' ∈ A ∧ L.onSheet s j x w' ∈ U₂ :=
      (hA.eventually_mem hw).and
        ((((L.continuousOn_onSheet_sdiff (i := j)).mono fun w' hw' =>
          (⟨hAs hw', disjoint_left.1 hAu hw'⟩ :
            w' ∈ strip (L.turn x) (L.num x) \ upperSet (L.turn x) (L.num x))).continuousAt (hA.mem_nhds hw))
            (hU₂.mem_nhds h₂))
    obtain ⟨A', hA', hA'o, hwA'⟩ := eventually_nhds_iff.1 hev
    obtain ⟨V', hV', hV'eq⟩ :=
      isOpen_preimage_image_equatorPoint ((L.place x).isOpenMap _ hA'o)
    have hwV' : L.stripPoint x w ∈ V' ∩ equator :=
      hV'eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hwA')
    rw [mem_interior]
    refine ⟨U₁ ∩ π ⁻¹' V', fun y hy ⟨hye, hyA⟩ => hyA ?_, hU₁.inter (hV'.preimage hcont),
      h₁, by rw [mem_preimage, hp]; exact hwV'.1⟩
    obtain ⟨_, ⟨w', hw', rfl⟩, he⟩ : π y ∈ equatorPoint '' (L.place x '' A') :=
      hV'eq ▸ ⟨hy.2, hye⟩
    have hw'A := (hA' w' hw').1
    obtain ⟨k, hk⟩ := L.eq_onSheet hall (hAs hw'A) (disjoint_left.1 hAu hw'A) he.symm
    refine ⟨w', hw'A, ?_⟩
    obtain rfl : k = i := by
      by_contra hki
      obtain rfl : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      exact disjoint_left.1 hd hy.1 (hk ▸ (hA' w' hw').2)
    exact hk.symm
  · rintro y ⟨hy, hye⟩
    by_contra h
    exact interior_subset hy ⟨hye, h⟩

end StripLayout

end FloerAnalysis.BDC

end
