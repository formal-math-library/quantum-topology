/-
Sub-stars of the parts of a set which is a star in a chart, for the smooth models of marked
surfaces.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.StarRigidity

/-!
# The parts of a star

Let a set be a star in a chart at a point and the union of finitely many closed sets which meet,
near the point, in the point only.  Near the point each of the closed sets is the star on some of
the directions, and different sets get different directions.

## Main results

* `Canon.exists_substars`: the directions of the parts.
* `Canon.card_eq_two_of_substar_line`: a part which is a line in some chart has two directions.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon

/-- A nonzero point of a star on unit directions is a positive multiple of one of them. -/
theorem exists_pos_of_mem_star {dirs : Finset ℂ} {z : ℂ}
    (hz : z ∈ _root_.MarkedSurface.star dirs) (hz0 : z ≠ 0) :
    ∃ u ∈ dirs, ∃ t : ℝ, 0 < t ∧ z = t * u := by
  obtain ⟨u, hu, t, ht, rfl⟩ := hz
  exact ⟨u, hu, t, ht.lt_of_ne (by rintro rfl; simp at hz0), rfl⟩

/-- The direction and the length of a positive multiple of a unit vector are determined. -/
theorem eq_and_eq_of_pos_mul_eq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (h : (s : ℂ) * u = (t : ℂ) * v) : s = t ∧ u = v := by
  have hst : s = t := by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simpa [hu, hv, abs_of_pos hs, abs_of_pos ht] using this
  subst hst
  exact ⟨rfl, mul_left_cancel₀ (by exact_mod_cast hs.ne') h⟩

/-- The real axis is the star on `1` and `-1`. -/
theorem mem_star_axis_iff {z : ℂ} :
    z ∈ _root_.MarkedSurface.star ({1, -1} : Finset ℂ) ↔ z.im = 0 :=
  (Set.ext_iff.1 _root_.MarkedSurface.line_eq_rays z).symm

/-- The imaginary axis is the star on `i` and `-i`. -/
theorem mem_star_imaginaryAxis_iff {z : ℂ} :
    z ∈ _root_.MarkedSurface.star ({Complex.I, -Complex.I} : Finset ℂ) ↔ z.re = 0 := by
  constructor
  · rintro ⟨u, hu, t, -, rfl⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp
    · rw [Finset.mem_singleton.1 hu]
      simp
  · intro h
    rcases le_total 0 z.im with h' | h'
    · exact ⟨Complex.I, by simp, z.im, h', by apply Complex.ext <;> simp [h]⟩
    · exact ⟨-Complex.I, by simp, -z.im, by linarith, by apply Complex.ext <;> simp [h]⟩

/-- The star on a union of sets of directions is the union of the stars. -/
theorem mem_star_union_iff [DecidableEq ℂ] {D D' : Finset ℂ} {z : ℂ} :
    z ∈ _root_.MarkedSurface.star (D ∪ D') ↔
      z ∈ _root_.MarkedSurface.star D ∨ z ∈ _root_.MarkedSurface.star D' := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact (Finset.mem_union.1 hu).imp (fun hu => ⟨u, hu, h⟩) fun hu => ⟨u, hu, h⟩
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨u, Finset.mem_union_left _ hu, h⟩
    · exact ⟨u, Finset.mem_union_right _ hu, h⟩

variable {X : Type*} [TopologicalSpace X]

/-- The points of a chart whose coordinates lie in an open set form an open set; the chart
restricted to it. -/
def chartWindow (e : OpenPartialHomeomorph X ℂ) (V : Set ℂ) (hV : IsOpen V) :
    OpenPartialHomeomorph X ℂ :=
  e.trans (OpenPartialHomeomorph.ofSet V hV)

/-- **The parts of a star.**  If the union of finitely many closed sets is the star on `dirs` in
the chart `e` at `x`, and any two of them meet in `x` only inside the chart, then in a round
window of the chart each of them is, off `x`, the star on some of the directions, different sets
having different directions. -/
theorem exists_substars {n : ℕ} {C : Fin n → Set X} (hC : ∀ i, IsClosed (C i))
    {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ e.source) (hx0 : e x = 0)
    {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (hstar : ∀ y ∈ e.source, y ∈ ⋃ i, C i ↔ e y ∈ _root_.MarkedSurface.star dirs)
    (hsep : ∀ i j, i ≠ j → C i ∩ C j ∩ e.source ⊆ {x}) :
    ∃ ρ > 0, ball 0 ρ ⊆ e.target ∧ ∃ D : Fin n → Finset ℂ, (∀ i, D i ⊆ dirs) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∀ i, ∀ y ∈ e.source, e y ∈ ball (0 : ℂ) ρ → y ≠ x →
        (y ∈ C i ↔ e y ∈ _root_.MarkedSurface.star (D i)) := by
  classical
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 (hx0 ▸ e.map_source hx)
  -- the open segments of the window
  let seg : ℂ → Set X := fun u => (fun t : ℝ => e.symm (t * u)) '' Ioo 0 ρ
  have hsegball : ∀ u ∈ dirs, ∀ t ∈ Ioo 0 ρ, ((t : ℝ) : ℂ) * u ∈ ball (0 : ℂ) ρ := by
    intro u hu t ht
    rw [mem_ball_zero_iff, norm_mul, hdirs u hu, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hsegsrc : ∀ u ∈ dirs, ∀ y ∈ seg u, y ∈ e.source ∧ y ≠ x ∧ y ∈ ⋃ i, C i := by
    rintro u hu _ ⟨t, ht, rfl⟩
    have ht' := hball (hsegball u hu t ht)
    refine ⟨e.map_target ht', fun h => ?_, ?_⟩
    · have h1 := congrArg e h
      rw [e.right_inv ht', hx0] at h1
      have h2 := congrArg (fun z : ℂ => ‖z‖) h1
      simp [hdirs u hu, ht.1.ne'] at h2
    · rw [hstar _ (e.map_target ht'), e.right_inv ht']
      exact ⟨u, hu, t, ht.1.le, rfl⟩
  have hsegc : ∀ u ∈ dirs, IsPreconnected (seg u) := fun u hu =>
    isPreconnected_Ioo.image _ ((e.continuousOn_symm.mono hball).comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun t ht =>
        hsegball u hu t ht)
  have hseg1 : ∀ u ∈ dirs, ∀ i, ∀ y ∈ seg u, y ∈ C i → seg u ⊆ C i := by
    intro u hu i y hy hyi z hz
    by_contra hzi
    obtain ⟨w, hw, hwi, hwj⟩ := isPreconnected_closed_iff.1 (hsegc u hu) (C i)
      (⋃ j ∈ {j | j ≠ i}, C j) (hC i) ((Set.toFinite _).isClosed_biUnion fun j _ => hC j)
      (fun w hw => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hsegsrc u hu w hw).2.2
        rcases eq_or_ne j i with rfl | hji
        · exact Or.inl hj
        · exact Or.inr (mem_biUnion hji hj))
      ⟨y, hy, hyi⟩ ⟨z, hz, by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hsegsrc u hu z hz).2.2
        exact mem_biUnion (fun hji : j = i => hzi (hji ▸ hj)) hj⟩
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hwj
    exact (hsegsrc u hu w hw).2.1 (hsep i j (Ne.symm hji) ⟨⟨hwi, hj⟩, (hsegsrc u hu w hw).1⟩)
  refine ⟨ρ, hρ, hball, fun i => dirs.filter fun u => seg u ⊆ C i,
    fun i => Finset.filter_subset _ _, fun i j hij => ?_, fun i y hy hyρ hyx => ?_⟩
  · rw [Finset.disjoint_left]
    intro u hui huj
    obtain ⟨hu, hi⟩ := Finset.mem_filter.1 hui
    obtain ⟨-, hj⟩ := Finset.mem_filter.1 huj
    have hne : (seg u).Nonempty := (nonempty_Ioo.2 hρ).image _
    obtain ⟨y, hy⟩ := hne
    exact (hsegsrc u hu y hy).2.1 (hsep i j hij ⟨⟨hi hy, hj hy⟩, (hsegsrc u hu y hy).1⟩)
  · have hey : e y ≠ 0 := fun h => hyx (e.injOn hy hx (h.trans hx0.symm))
    have key : ∀ u ∈ dirs, ∀ t : ℝ, 0 < t → e y = t * u → y ∈ seg u := by
      intro u hu t ht heq
      refine ⟨t, ⟨ht, ?_⟩, ?_⟩
      · rw [heq, mem_ball_zero_iff, norm_mul, hdirs u hu, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.le] at hyρ
        exact hyρ
      · show e.symm ((t : ℂ) * u) = y
        rw [← heq, e.left_inv hy]
    constructor
    · intro hyi
      obtain ⟨u, hu, t, ht, heq⟩ :=
        exists_pos_of_mem_star ((hstar y hy).1 (mem_iUnion.2 ⟨i, hyi⟩)) hey
      exact ⟨u, Finset.mem_filter.2 ⟨hu, hseg1 u hu i y (key u hu t ht heq) hyi⟩, t, ht.le, heq⟩
    · intro hys
      obtain ⟨u, hu, t, ht, heq⟩ := exists_pos_of_mem_star hys hey
      obtain ⟨hu, hsub⟩ := Finset.mem_filter.1 hu
      exact hsub (key u hu t ht heq)

/-- A part of a star which is a line at the centre in some chart has exactly two directions. -/
theorem card_eq_two_of_substar_line {A : Set X} {e ℓ : OpenPartialHomeomorph X ℂ} {x : X}
    (hx : x ∈ e.source) (hx0 : e x = 0) {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hA : ∀ y ∈ e.source, e y ∈ ball (0 : ℂ) ρ → y ≠ x →
      (y ∈ A ↔ e y ∈ _root_.MarkedSurface.star D))
    (hℓx : x ∈ ℓ.source) (hℓ0 : ℓ x = 0) (hℓA : ∀ y ∈ ℓ.source, y ∈ A ↔ (ℓ y).im = 0) :
    D.card = 2 := by
  classical
  set e' := chartWindow e (ball 0 ρ) isOpen_ball
  have hxA : x ∈ A := (hℓA x hℓx).2 (by rw [hℓ0]; simp)
  -- a point of the line near the centre gives a direction
  have hne : D.Nonempty := by
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (s : ℂ) ∈ ℓ.target ∧
        ℓ.symm (s : ℂ) ∈ e.source ∧ e (ℓ.symm (s : ℂ)) ∈ ball (0 : ℂ) ρ ∧ (0 : ℝ) < s := by
      have h0t : ((0 : ℝ) : ℂ) ∈ ℓ.target := by simpa [hℓ0] using ℓ.map_source hℓx
      have hx' : ℓ.symm ((0 : ℝ) : ℂ) = x := by
        rw [Complex.ofReal_zero, ← hℓ0, ℓ.left_inv hℓx]
      have hO : IsOpen (e.source ∩ e ⁻¹' ball 0 ρ) := e.isOpen_inter_preimage isOpen_ball
      have hopen : IsOpen (ℓ.target ∩ ℓ.symm ⁻¹' (e.source ∩ e ⁻¹' ball 0 ρ)) :=
        ℓ.isOpen_inter_preimage_symm hO
      have hmem : ((0 : ℝ) : ℂ) ∈ ℓ.target ∩ ℓ.symm ⁻¹' (e.source ∩ e ⁻¹' ball 0 ρ) :=
        ⟨h0t, by rw [mem_preimage, hx']; exact ⟨hx, by simp [hx0, hρ]⟩⟩
      have h1 := Complex.continuous_ofReal.continuousAt.eventually_mem (hopen.mem_nhds hmem)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
      exact ⟨hs.1, hs.2.1, hs.2.2, hs0⟩
    obtain ⟨s, hst, hse, hsρ, hs0⟩ := hev.exists
    have hsx : ℓ.symm (s : ℂ) ≠ x := fun h => by
      have := congrArg ℓ h
      rw [ℓ.right_inv hst, hℓ0] at this
      exact hs0.ne' (by exact_mod_cast this)
    obtain ⟨u, hu, -⟩ := (hA _ hse hsρ hsx).1
      ((hℓA _ (ℓ.map_target hst)).2 (by rw [ℓ.right_inv hst]; simp))
    exact ⟨u, hu⟩
  have he' : ∀ y ∈ e'.source, y ∈ A ↔ e' y ∈ _root_.MarkedSurface.star D := by
    intro y hy
    rcases eq_or_ne y x with hyx | hne'
    · subst hyx
      refine iff_of_true hxA ?_
      show e y ∈ _root_.MarkedSurface.star D
      rw [hx0]
      exact ⟨hne.choose, hne.choose_spec, 0, le_rfl, by simp⟩
    · exact hA y hy.1 hy.2 hne'
  exact _root_.MarkedSurface.card_eq_two_of_line hD ℓ e' hℓx hℓ0
    ((_root_.MarkedSurface.image_inter_source_eq_iff ℓ).2 hℓA)
    ⟨hx, by simp [hx0, hρ]⟩ hx0 ((_root_.MarkedSurface.image_inter_source_eq_iff e').2 he')

end Canon

end
