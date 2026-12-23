/-
The annulus in which holes of pairs of pants meet along one curve.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.CircleCompare
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.PantsEmbedding
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceModel
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.BordismPresentation.Markings.PiecePush

/-!
# The neck between two holes

Let the right hole of a chart of a pair of pants and the left hole of the same or of another chart
lie over one curve.  The annuli about the holes form an annulus around the curve.  As the charts
preserve orientation, they match the holes by a map which reverses their directions; after a change
of the parameters this is the mirror.

## Main results

* `AdditionalLemmas.Lego.exists_neckChart`: the annulus around the curve as a chart of the surface.
* `AdditionalLemmas.Lego.norm_le_of_apply_eq`: no other circle of the charts lies over the curve.
* `AdditionalLemmas.Lego.exists_mirrorChart`: standard charts matched by the mirror.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {D : Set (Set S)} {V : Set S} {φ ψ : ℂ → S} {j : ℂ → ℂ}

/-- The circle of the left hole. -/
theorem left_mem_circles : sphere (-1 : ℂ) (1 / 2) ∈ circles 2 pantsHoles :=
  mem_pantsCircles.2 (Or.inr (Or.inl rfl))

/-- The circle of the right hole. -/
theorem right_mem_circles : sphere (1 : ℂ) (1 / 2) ∈ circles 2 pantsHoles :=
  mem_pantsCircles.2 (Or.inr (Or.inr rfl))

/-- The outer circle. -/
theorem outer_mem_circles : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles :=
  mem_pantsCircles.2 (Or.inl rfl)

/-- The circles lie in the closed pair of pants. -/
theorem circle_subset {C : Set ℂ} (hC : C ∈ circles 2 pantsHoles) : C ⊆ holedDisc 2 pantsHoles :=
  fun _ hz => mem_pants_iff.2 (Or.inr ⟨_, hC, hz⟩)

/-- The annulus about the circle of radius `1 / 2`. -/
def neck : Set ℂ := {u | 2 / 5 < ‖u‖ ∧ ‖u‖ < 5 / 8}

/-- The annulus is open. -/
theorem isOpen_neck : IsOpen neck :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The annulus about the right hole of one chart, continued by a map to the annulus about the left
hole of the other one. -/
def neckMap (φ ψ : ℂ → S) (j : ℂ → ℂ) (u : ℂ) : S :=
  if 1 / 2 ≤ ‖u‖ then φ (1 + u) else ψ (j u)

omit [TopologicalSpace S] in
/-- If the two maps agree on the circle, the second one counts up to it. -/
theorem neckMap_of_le (hm : ∀ u : ℂ, ‖u‖ = 1 / 2 → φ (1 + u) = ψ (j u)) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    neckMap φ ψ j u = ψ (j u) := by
  rcases hu.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · exact (if_pos h.ge).trans (hm u h)

/-- The map `j` turns the annulus inside out, onto the one about the left hole. -/
structure IsInsideOut (j : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn j {0}ᶜ
  injOn : InjOn j {0}ᶜ
  norm_add_one : ∀ u, ‖j u + 1‖ = (4 * ‖u‖)⁻¹

/-- A point of the annulus is not the origin. -/
theorem ne_zero_of_mem_neck {u : ℂ} (hu : u ∈ neck) : u ≠ 0 := by
  rintro rfl
  have := hu.1
  norm_num at this

/-- The points about the right hole. -/
theorem one_add_mem {u : ℂ} (h₁ : 1 / 2 ≤ ‖u‖) (h₂ : ‖u‖ < 5 / 8) :
    1 + u ∈ holedDisc 2 pantsHoles ∧ (1 / 2 < ‖u‖ → 1 + u ∈ openHoledDisc 2 pantsHoles) := by
  have h3 := norm_add_le (1 : ℂ) u
  have h4 := norm_sub_le (1 + u + 1) u
  rw [show 1 + u + 1 - u = 2 by ring, Complex.norm_ofNat] at h4
  rw [norm_one] at h3
  have h5 : 1 + u - 1 = u := by ring
  refine ⟨mem_closedPants.2 ⟨by linarith, by linarith, by rwa [h5]⟩, fun h => ?_⟩
  rw [mem_openHoledDisc_pants, h5]
  exact ⟨by linarith, by linarith, h⟩

/-- A chart does not map its circles into the pieces. -/
theorem apply_notMem_region (hφ : IsPieceChart X D V 2 pantsHoles φ) {C : Set ℂ}
    (hC : C ∈ circles 2 pantsHoles) {z : ℂ} (hz : z ∈ C) : φ z ∉ region I D := fun h => by
  have hr := mem_region.1 h
  rcases (hφ.2.2.2.2.1 C hC).2 with hc | ⟨y, -, hy⟩
  · exact hr.2 _ hc (mem_image_of_mem φ hz)
  · exact hr.1 (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hz))

namespace IsInsideOut

variable (hj : IsInsideOut j)

include hj in
/-- The points about the left hole. -/
theorem mem {u : ℂ} (h₁ : 2 / 5 < ‖u‖) (h₂ : ‖u‖ ≤ 1 / 2) :
    j u ∈ holedDisc 2 pantsHoles ∧ ‖j u + 1‖ < 5 / 8 ∧
      (‖u‖ < 1 / 2 → j u ∈ openHoledDisc 2 pantsHoles) := by
  have h0 : 0 < 4 * ‖u‖ := by linarith
  have hn := hj.norm_add_one u
  have hlt : ‖j u + 1‖ < 5 / 8 := by
    rw [hn, inv_lt_comm₀ h0 (by norm_num)]
    linarith
  have hle : 1 / 2 ≤ ‖j u + 1‖ := by
    rw [hn, le_inv_comm₀ (by norm_num) h0]
    linarith
  have h3 := norm_sub_le (j u + 1) 1
  have h4 := norm_sub_le (j u + 1) (j u - 1)
  rw [add_sub_cancel_right, norm_one] at h3
  rw [show j u + 1 - (j u - 1) = 2 by ring, Complex.norm_ofNat] at h4
  refine ⟨mem_closedPants.2 ⟨by linarith, hle, by linarith⟩, hlt, fun h => ?_⟩
  have hlt' : 1 / 2 < ‖j u + 1‖ := by
    rw [hn, lt_inv_comm₀ (by norm_num) h0]
    linarith
  rw [mem_openHoledDisc_pants]
  exact ⟨by linarith, hlt', by linarith⟩

variable (hφ : IsPieceChart X D V 2 pantsHoles φ) (hψ : IsPieceChart X D V 2 pantsHoles ψ)
  (hm : ∀ u : ℂ, ‖u‖ = 1 / 2 → φ (1 + u) = ψ (j u))

include hj hφ hψ hm in
/-- The annulus around the curve is continuous. -/
theorem continuousOn_neckMap : ContinuousOn (neckMap φ ψ j) neck := by
  have h₁ : ContinuousOn (neckMap φ ψ j) (neck ∩ {u | 1 / 2 ≤ ‖u‖}) :=
    (hφ.1.comp (continuous_const.add continuous_id).continuousOn fun u hu =>
      (one_add_mem hu.2 hu.1.2).1).congr fun u hu => if_pos hu.2
  have h₂ : ContinuousOn (neckMap φ ψ j) (neck ∩ {u | ‖u‖ ≤ 1 / 2}) :=
    (hψ.1.comp (hj.continuousOn.mono fun u hu => ne_zero_of_mem_neck hu.1) fun u hu =>
      (hj.mem hu.1.1 hu.2).1).congr fun u hu => neckMap_of_le hm hu.2
  intro u hu
  have hcov : neck ⊆ (neck ∩ {u | 1 / 2 ≤ ‖u‖}) ∪ (neck ∩ {u | ‖u‖ ≤ 1 / 2}) := fun v hv =>
    (le_total (1 / 2) ‖v‖).imp (fun h => ⟨hv, h⟩) fun h => ⟨hv, h⟩
  refine (ContinuousWithinAt.union ?_ ?_).mono hcov
  · by_cases h : 1 / 2 ≤ ‖u‖
    · exact h₁ u ⟨hu, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hmem => h
        ((isClosed_le continuous_const continuous_norm).closure_subset
          (closure_mono inter_subset_right hmem))
  · by_cases h : ‖u‖ ≤ 1 / 2
    · exact h₂ u ⟨hu, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hmem => h
        ((isClosed_le continuous_norm continuous_const).closure_subset
          (closure_mono inter_subset_right hmem))

include hj hφ hψ hm in
/-- The annulus around the curve is injective. -/
theorem injOn_neckMap (hd : φ = ψ ∨
    Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles)) :
    InjOn (neckMap φ ψ j) neck := by
  have hopen : ∀ u ∈ neck, ‖u‖ ≠ 1 / 2 → neckMap φ ψ j u ∈ region I D := by
    intro u hu hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [neckMap_of_le hm h.le]
      exact subset_region hψ.2.2.1 (mem_image_of_mem ψ ((hj.mem hu.1 h.le).2.2 h))
    · rw [neckMap, if_pos h.le]
      exact subset_region hφ.2.2.1 (mem_image_of_mem φ ((one_add_mem h.le hu.2).2 h))
  have hs : ∀ {u : ℂ}, ‖u‖ = 1 / 2 → 1 + u ∈ sphere (1 : ℂ) (1 / 2) := fun {u} h => by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, h]
  have hcirc : ∀ u : ℂ, ‖u‖ = 1 / 2 → neckMap φ ψ j u ∉ region I D := fun u hu => by
    rw [neckMap, if_pos hu.ge]
    exact apply_notMem_region hφ right_mem_circles (hs hu)
  have hne : ∀ u ∈ neck, ∀ v ∈ neck, 1 / 2 < ‖u‖ → ‖v‖ < 1 / 2 →
      neckMap φ ψ j u ≠ neckMap φ ψ j v := by
    intro u hu v hv h₁ h₂ e
    rw [neckMap, if_pos h₁.le, neckMap_of_le hm h₂.le] at e
    have hu' := (one_add_mem h₁.le hu.2).2 h₁
    have hv' := (hj.mem hv.1 h₂.le).2.2 h₂
    rcases hd with rfl | hd
    · have e' := hφ.2.1 hu' hv' e
      have h3 := (hj.mem hv.1 h₂.le).2.1
      have h4 := norm_sub_le (1 + u + 1) u
      rw [show 1 + u + 1 - u = 2 by ring, Complex.norm_ofNat, e'] at h4
      linarith [hu.2]
    · exact disjoint_left.1 hd (mem_image_of_mem φ hu') (e ▸ mem_image_of_mem ψ hv')
  intro u hu v hv e
  rcases lt_trichotomy ‖u‖ (1 / 2) with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy ‖v‖ (1 / 2) with h₂ | h₂ | h₂
  · rw [neckMap_of_le hm h₁.le, neckMap_of_le hm h₂.le] at e
    exact hj.injOn (ne_zero_of_mem_neck hu) (ne_zero_of_mem_neck hv)
      (hψ.2.1 ((hj.mem hu.1 h₁.le).2.2 h₁) ((hj.mem hv.1 h₂.le).2.2 h₂) e)
  · exact absurd (e ▸ hopen u hu h₁.ne) (hcirc v h₂)
  · exact absurd e.symm (hne v hv u hu h₂ h₁)
  · exact absurd (e.symm ▸ hopen v hv h₂.ne) (hcirc u h₁)
  · rw [neckMap, neckMap, if_pos h₁.ge, if_pos h₂.ge] at e
    exact add_left_cancel ((hφ.2.2.2.2.1 _ right_mem_circles).1 (hs h₁) (hs h₂) e)
  · exact absurd (e.symm ▸ hopen v hv h₂.ne') (hcirc u h₁)
  · exact absurd e (hne u hu v hv h₁ h₂)
  · exact absurd (e ▸ hopen u hu h₁.ne') (hcirc v h₂)
  · rw [neckMap, neckMap, if_pos h₁.le, if_pos h₂.le] at e
    exact add_left_cancel (hφ.2.1 ((one_add_mem h₁.le hu.2).2 h₁) ((one_add_mem h₂.le hv.2).2 h₂) e)

end IsInsideOut

/-- A map of the annulus which preserves orientation outside the circle does so everywhere. -/
theorem preservesOrientationAt_neck [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {f : ℂ → S} (hc : ContinuousOn f neck) (hi : InjOn f neck)
    (h : ∀ u ∈ neck, 1 / 2 < ‖u‖ → PreservesOrientationAt o f u) {u : ℂ} (hu : u ∈ neck) :
    PreservesOrientationAt o f u := by
  rcases lt_or_ge (1 / 2) ‖u‖ with h₁ | h₁
  · exact h u hu h₁
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 (ne_zero_of_mem_neck hu)
  have hle : 1 ≤ 3 / 5 / ‖u‖ := (one_le_div h0).2 (by linarith)
  have hn : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * u‖ = t * ‖u‖ := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  refine preservesOrientationAt_of_isPreconnected hE isOpen_neck hc hi
    (K := (fun t : ℝ => (t : ℂ) * u) '' Icc 1 (3 / 5 / ‖u‖))
    (isPreconnected_Icc.image _ (by fun_prop)) ?_ (mem_image_of_mem _ (right_mem_Icc.2 hle)) ?_
    ⟨1, left_mem_Icc.2 hle, by simp⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' := (le_div_iff₀ h0).1 ht.2
    refine ⟨?_, ?_⟩ <;> rw [hn t (by linarith [ht.1])]
    · nlinarith [hu.1, ht.1]
    · linarith
  · have e : ‖((3 / 5 / ‖u‖ : ℝ) : ℂ) * u‖ = 3 / 5 := by
      rw [hn _ (by positivity), div_mul_cancel₀ _ h0.ne']
    exact h _ ⟨by rw [e]; norm_num, by rw [e]; norm_num⟩ (by rw [e]; norm_num)

/-! ### The direction of the matching -/

/-- Outside the circle the annulus preserves orientation. -/
theorem preservesOrientationAt_neckMap {o : Manifold.Orientation I S}
    (hφ : ∀ z ∈ openHoledDisc 2 pantsHoles, PreservesOrientationAt o φ z) {u : ℂ} (hu : u ∈ neck)
    (h : 1 / 2 < ‖u‖) : PreservesOrientationAt o (neckMap φ ψ j) u := by
  refine ((hφ _ ((one_add_mem h.le hu.2).2 h)).comp_right
    (isOrientationPreservingAt_add_left 1 u)).congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with v hv
  exact (if_pos (le_of_lt hv)).symm

/-- **The annulus around the curve** as a chart of the surface, on which homeomorphisms preserve
orientation if they do so in the pair of pants on one side of the curve. -/
theorem exists_neckChart [FiniteDimensional ℝ E] (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (hψ : IsPieceChart X D V 2 pantsHoles ψ) (hd : φ = ψ ∨
      Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    (hm : ∀ u : ℂ, ‖u‖ = 1 / 2 → ψ (mirror (1 + u)) = φ (1 + u)) :
    ∃ f : ℂ → S, ContinuousOn f neck ∧ InjOn f neck ∧ (∀ u : ℂ, ‖u‖ = 1 / 2 → f u = φ (1 + u)) ∧
      (∀ u ∈ neck, (∃ z ∈ holedDisc 2 pantsHoles, ‖z - 1‖ < 5 / 8 ∧ φ z = f u) ∨
        ∃ z ∈ holedDisc 2 pantsHoles, ‖z + 1‖ < 5 / 8 ∧ ψ z = f u) ∧
      ∀ (o : Manifold.Orientation I S) (h : S ≃ₜ S),
        (∀ z ∈ openHoledDisc 2 pantsHoles, PreservesOrientationAt o (h ∘ φ) z) →
          ∀ u ∈ neck, PreservesOrientationAt o (h ∘ f) u := by
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  let j : ℂ → ℂ := fun u => -1 - (4 * u)⁻¹
  have hj : IsInsideOut j := by
    refine ⟨continuousOn_const.sub ((continuous_const.mul continuous_id).continuousOn.inv₀
      fun w hw => mul_ne_zero h4 hw), fun a _ b _ e => ?_, fun u => ?_⟩
    · exact mul_left_cancel₀ h4 (inv_injective (sub_right_injective e))
    · simp [j, sub_eq_add_neg, add_comm]
  have hm' : ∀ u : ℂ, ‖u‖ = 1 / 2 → φ (1 + u) = ψ (j u) := fun u hu => by
    rw [← hm u hu]
    have : conj u = (4 * u)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_left_comm, mul_comm (conj u), Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      norm_num
    congr 1
    simp only [j, ← this, mirror, map_add, map_one]
    ring
  have hc := hj.continuousOn_neckMap hφ hψ hm'
  have hi := hj.injOn_neckMap hφ hψ hm' hd
  refine ⟨neckMap φ ψ j, hc, hi, fun u hu => if_pos hu.ge, fun u hu => ?_, fun o h ho u hu =>
    preservesOrientationAt_neck X.finrank_eq_two (h.continuous.comp_continuousOn hc)
      (h.injective.comp_injOn hi) (fun v hv hlt => ?_) hu⟩
  · rcases le_total (1 / 2) ‖u‖ with h | h
    · exact Or.inl ⟨1 + u, (one_add_mem h hu.2).1, by rw [add_sub_cancel_left]; exact hu.2,
        (if_pos h).symm⟩
    · obtain ⟨h₁, h₂, -⟩ := hj.mem hu.1 h
      exact Or.inr ⟨j u, h₁, h₂, (neckMap_of_le hm' h).symm⟩
  · rw [show h ∘ neckMap φ ψ j = neckMap (h ∘ φ) (h ∘ ψ) j from funext fun w => apply_ite h _ _ _]
    exact preservesOrientationAt_neckMap ho hv hlt

/-- **No third side.**  The charts are over the curve only in the two holes. -/
theorem norm_le_of_apply_eq [FiniteDimensional ℝ E] (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (hψ : IsPieceChart X D V 2 pantsHoles ψ)
    (hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    (hm : ∀ u : ℂ, ‖u‖ = 1 / 2 → ψ (mirror (1 + u)) = φ (1 + u)) {u w : ℂ} (hu : ‖u‖ = 1 / 2)
    (hw : w ∈ holedDisc 2 pantsHoles) :
    (φ w = φ (1 + u) → ‖w - 1‖ ≤ 5 / 8) ∧ (ψ w = φ (1 + u) → ‖w + 1‖ ≤ 5 / 8) := by
  obtain ⟨f, hf, hfi, hfu, hfm, -⟩ := exists_neckChart hφ hψ (Or.inr hd) hm
  have hF : f '' neck ∈ 𝓝 (φ (1 + u)) := by
    rw [← hfu u hu]
    exact (isOpen_image_planeMap I X.finrank_eq_two isOpen_neck hf hfi).mem_nhds
      (mem_image_of_mem f (by constructor <;> rw [hu] <;> norm_num))
  have key : ∀ {χ : ℂ → S} {A : Set ℂ}, ContinuousOn χ (holedDisc 2 pantsHoles) → IsClosed A →
      (∀ z ∈ openHoledDisc 2 pantsHoles, χ z ∈ f '' neck → z ∈ A) → χ w = φ (1 + u) → w ∈ A := by
    intro χ A hχ hA h e
    by_contra hwA
    obtain ⟨z, ⟨h₁, h₂⟩, hz⟩ := mem_closure_iff_nhds.1 (closure_pants.symm.subset hw) _
      (inter_mem (mem_nhdsWithin_iff_eventually.1 (hχ w hw (e.symm ▸ hF)))
        (hA.isOpen_compl.mem_nhds hwA))
    exact h₂ (h z hz (h₁ (openHoledDisc_subset 2 _ hz)))
  have hopen : ∀ {χ : ℂ → S} {z : ℂ}, IsPieceChart X D V 2 pantsHoles χ →
      z ∈ holedDisc 2 pantsHoles → χ z ∈ region I D → z ∈ openHoledDisc 2 pantsHoles :=
    fun hχ hz h => (mem_pants_iff.1 hz).resolve_right fun ⟨C, hC, h'⟩ =>
      apply_notMem_region hχ hC h' h
  refine ⟨key (A := {w | ‖w - 1‖ ≤ 5 / 8}) hφ.1 (isClosed_le (by fun_prop) continuous_const) ?_,
    key (A := {w | ‖w + 1‖ ≤ 5 / 8}) hψ.1 (isClosed_le (by fun_prop) continuous_const) ?_⟩
  · rintro z hz ⟨v, hv, e⟩
    have hr := subset_region hφ.2.2.1 (mem_image_of_mem φ hz)
    rcases hfm v hv with ⟨y, hy, hn, e'⟩ | ⟨y, hy, -, e'⟩ <;> rw [e] at e' <;>
      rw [← e'] at hr
    · exact hφ.2.1 (hopen hφ hy hr) hz e' ▸ hn.le
    · exact absurd (e' ▸ mem_image_of_mem ψ (hopen hψ hy hr))
        (disjoint_left.1 hd (mem_image_of_mem φ hz))
  · rintro z hz ⟨v, hv, e⟩
    have hr := subset_region hψ.2.2.1 (mem_image_of_mem ψ hz)
    rcases hfm v hv with ⟨y, hy, -, e'⟩ | ⟨y, hy, hn, e'⟩ <;> rw [e] at e' <;>
      rw [← e'] at hr
    · exact absurd (mem_image_of_mem ψ hz)
        (disjoint_left.1 hd (e' ▸ mem_image_of_mem φ (hopen hφ hy hr)))
    · exact hψ.2.1 (hopen hψ hy hr) hz e' ▸ hn.le

/-- **The direction of the matching.**  Two holes over one curve do not match by the translation. -/
theorem not_forall_translation [FiniteDimensional ℝ E] (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (hψ : IsPieceChart X D V 2 pantsHoles ψ) (hd : φ = ψ ∨
      Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles)) :
    ¬ ∀ u : ℂ, ‖u‖ = 1 / 2 → φ (1 + u) = ψ (-1 + u) := by
  intro h
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  let k : ℂ → ℂ := fun w => -1 + (4 * w)⁻¹
  have hk : ContinuousOn k {0}ᶜ := continuousOn_const.add
    ((continuous_const.mul continuous_id).continuousOn.inv₀ fun w hw => mul_ne_zero h4 hw)
  have hj : IsInsideOut (k ∘ conj) := by
    refine ⟨hk.comp Complex.continuous_conj.continuousOn fun u hu => ?_, fun a _ b _ e => ?_,
      fun u => ?_⟩
    · simpa using hu
    · exact (starRingEnd ℂ).injective (mul_left_cancel₀ h4 (inv_injective (add_left_cancel e)))
    · simp [k]
  have hm : ∀ u : ℂ, ‖u‖ = 1 / 2 → φ (1 + u) = ψ ((k ∘ conj) u) := fun u hu => by
    rw [h u hu]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hn : ‖((9 / 20 : ℝ) : ℂ)‖ = 9 / 20 := by rw [Complex.norm_real]; norm_num
  set u₀ : ℂ := ((9 / 20 : ℝ) : ℂ)
  have hu₀ : u₀ ∈ neck := by
    constructor <;> rw [hn] <;> norm_num
  have key := preservesOrientationAt_neck X.finrank_eq_two (o := X.orientation)
    (hj.continuousOn_neckMap hφ hψ hm) (hj.injOn_neckMap hφ hψ hm hd)
    (fun u hu h => preservesOrientationAt_neckMap hφ.2.2.2.1 hu h) hu₀
  have hlt : ‖u₀‖ < 1 / 2 := by rw [hn]; norm_num
  have hc0 : conj u₀ ≠ 0 := by simpa using ne_zero_of_mem_neck hu₀
  have hd : HasDerivAt k (-(4 : ℂ) / (4 * conj u₀) ^ 2) (conj u₀) := by
    simpa [k] using
      (((hasDerivAt_id (conj u₀)).const_mul (4 : ℂ)).inv (mul_ne_zero h4 hc0)).const_add (-1 : ℂ)
  have h1 : PreservesOrientationAt X.orientation (ψ ∘ k) (conj u₀) :=
    PreservesOrientationAt.comp_right (g := k) (z := conj u₀)
      (hψ.2.2.2.1 _ ((hj.mem hu₀.1 hlt.le).2.2 hlt))
      (Complex.isOrientationPreservingAt_of_hasDerivAt hd
        (div_ne_zero (neg_ne_zero.2 h4) (pow_ne_zero 2 (mul_ne_zero h4 hc0)))
        (by filter_upwards [isOpen_compl_singleton.mem_nhds hc0] with w hw
            exact hk.continuousAt (isOpen_compl_singleton.mem_nhds hw)))
  refine not_preservesOrientationAt_conj h1 ?_
  rw [Complex.conj_conj]
  refine key.congr ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with v hv
  exact neckMap_of_le hm (le_of_lt hv)

/-- The points of a circle under the mirror. -/
theorem mirror_circlePoint (a : ℂ) (r x : ℝ) :
    mirror (circlePoint a r x) = circlePoint (mirror a) r (-x) := by
  have h1 : 2 * Real.pi * -x - Real.pi / 2 = -(2 * Real.pi * x) - Real.pi / 2 := by ring
  have h2 : ∀ y : ℝ, Complex.exp ((y - Real.pi / 2 : ℝ) * Complex.I) =
      ⟨Real.sin y, -Real.cos y⟩ := fun y => by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two]
  rw [circlePoint, circlePoint, h1, h2, h2]
  apply Complex.ext <;> simp [mirror] <;> ring

/-- A reparametrisation of the circles of the pair of pants keeps standard charts. -/
theorem isStandardChart_comp_reparam {M : Marking X} (hφ : M.IsStandardChart φ) {R : ℂ ≃ₜ ℂ}
    (ho : ∀ z, IsOrientationPreservingAt R z)
    (hK : ∀ z, R z ∈ holedDisc 2 pantsHoles ↔ z ∈ holedDisc 2 pantsHoles)
    (hO : ∀ z, R z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles)
    (hC : ∀ C ∈ circles 2 pantsHoles, R '' C = C) (hs : ∀ s ∈ standardSeams, ∀ z ∈ s, R z = z) :
    M.IsStandardChart (φ ∘ R) := by
  have hb : ∀ {A : Set ℂ}, (∀ w, R w ∈ A ↔ w ∈ A) → BijOn R A A := fun {A} h =>
    ⟨fun w hw => (h w).2 hw, R.injective.injOn, fun w hw =>
      ⟨R.symm w, (h _).1 (by rwa [R.apply_symm_apply]), R.apply_symm_apply w⟩⟩
  refine isStandardChart_comp_symmetry hφ R.continuous.continuousOn (hb hK) (hb hO)
    (fun z _ => ho z) (fun C hC' => (hC C hC').symm ▸ hC') ?_
    ((image_congr fun s hs' => (image_congr fun z hz => hs s hs' z hz).trans (image_id s)).trans
      (image_id _))
  rw [PantsModel.vertices_eq]
  rintro v (rfl | rfl | rfl)
  · rw [hs _ (Or.inr (Or.inl rfl)) _ (right_mem_segment ℝ _ _)]; simp
  · rw [hs _ (Or.inl rfl) _ (left_mem_segment ℝ _ _)]; simp
  · rw [hs _ (Or.inl rfl) _ (right_mem_segment ℝ _ _)]; simp

/-- A standard chart with other parameters of the left hole. -/
theorem exists_reparamChart {M : Marking X} (hφ : M.IsStandardChart φ) (G : CircleLift) :
    ∃ φ' : ℂ → S, M.IsStandardChart φ' ∧
      φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles ∧
      (∀ C ∈ circles 2 pantsHoles, φ' '' C = φ '' C) ∧ (∀ s ∈ standardSeams, EqOn φ' φ s) ∧
      (∀ x, φ' (circlePoint (-1) (1 / 2) x) = φ (circlePoint (-1) (1 / 2) (G.toFun x))) ∧
      ∀ x, φ' (circlePoint 1 (1 / 2) x) = φ (circlePoint 1 (1 / 2) x) := by
  obtain ⟨R, ho, hm, hi, hC, hs, -, hl, hr⟩ :=
    exists_pants_reparam CircleLift.refl G CircleLift.refl
  refine ⟨φ ∘ R, isStandardChart_comp_reparam hφ ho hm hi hC hs, ?_, fun C hC' => ?_,
    fun s hs' z hz => congrArg φ (hs s hs' z hz), fun x => congrArg φ (hl x),
    fun x => congrArg φ (hr x)⟩
  · rw [image_comp, R.image_eq_preimage_symm]
    congr 1
    ext z
    rw [mem_preimage, ← hi, R.apply_symm_apply]
  · rw [image_comp, hC C hC']

/-- **The mirror.**  If the right hole of a standard chart and the left hole of the same or another
one lie over one curve, the parameters of the latter may be chosen such that the mirror matches the
holes. -/
theorem exists_mirrorChart [FiniteDimensional ℝ E] {M : Marking X} (hφ : M.IsStandardChart φ)
    (hψ : M.IsStandardChart ψ) (hd : φ = ψ ∨
      Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    {c : Set S} (hc : c ∈ M.curves) (hr : φ '' holeCircle 1 = c) (hl : ψ '' holeCircle (-1) = c) :
    ∃ ψ' : ℂ → S, M.IsStandardChart ψ' ∧
      ψ' '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles ∧
      (∀ C ∈ circles 2 pantsHoles, ψ' '' C = ψ '' C) ∧ (∀ s ∈ standardSeams, EqOn ψ' ψ s) ∧
      (∀ u : ℂ, ‖u‖ = 1 / 2 → ψ' (mirror (1 + u)) = φ (1 + u)) ∧
      ∀ u : ℂ, ‖u‖ = 1 / 2 → ψ' (1 + u) = ψ (1 + u) := by
  have := X.t2Space
  have hx : ∀ u : ℂ, ‖u‖ = 1 / 2 → ∃ x, 1 + u = circlePoint 1 (1 / 2) x := fun u hu => by
    have h1 : 1 + u ∈ sphere (1 : ℂ) (1 / 2) := by rw [mem_sphere_iff_norm, add_sub_cancel_left, hu]
    rw [← range_circlePoint 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    exact h1.imp fun x hx => hx.symm
  have hmir : mirror 1 = -1 := by simp [mirror]
  have he : ψ leftPoint = φ rightPoint := subsingleton_points_inter hc
    ⟨hψ.1.2.2.2.2.2 (by simp [PantsModel.vertices_eq]), hl ▸ mem_image_of_mem ψ (by
      rw [holeCircle, mem_sphere_iff_norm, show leftPoint - -1 = -(Complex.I / 2) by
        rw [leftPoint]; ring]
      simp)⟩
    ⟨hφ.1.2.2.2.2.2 (by simp [PantsModel.vertices_eq]), hr ▸ mem_image_of_mem φ (by
      simp [holeCircle, rightPoint])⟩
  obtain ⟨G, hG⟩ := exists_circleLift_compare (f := ψ) (g := φ) (a := (-1 : ℂ)) (b := (1 : ℂ))
    (r := 1 / 2) (s := 1 / 2) (by norm_num) (by norm_num)
    (hψ.1.1.mono (circle_subset left_mem_circles)) (hψ.1.2.2.2.2.1 _ left_mem_circles).1
    (hφ.1.1.mono (circle_subset right_mem_circles)) (hφ.1.2.2.2.2.1 _ right_mem_circles).1
    (hr.trans hl.symm).subset (by
      rw [circlePoint_zero, circlePoint_zero]
      refine Eq.trans (congrArg ψ ?_) (he.trans (congrArg φ ?_)) <;>
        simp [leftPoint, rightPoint] <;> ring)
  rcases hG with hG | hG
  · obtain ⟨ψ', hψ', ho', -, -, hl', hr'⟩ := exists_reparamChart hψ G
    have htr : ∀ u : ℂ, ‖u‖ = 1 / 2 → φ (1 + u) = ψ' (-1 + u) := fun u hu => by
      obtain ⟨x, hx⟩ := hx u hu
      have hx' : -1 + u = circlePoint (-1) (1 / 2) x := by
        have : u = circlePoint 1 (1 / 2) x - 1 := by rw [← hx]; ring
        rw [this, circlePoint, circlePoint]
        ring
      rw [hx, hx', hl', hG]
    rcases hd with rfl | hd
    · refine absurd (fun u hu => ?_) (not_forall_translation hψ'.1 hψ'.1 (Or.inl rfl))
      rw [← htr u hu]
      obtain ⟨x, hx⟩ := hx u hu
      rw [hx, hr']
    · exact absurd htr (not_forall_translation hφ.1 hψ'.1 (Or.inr (ho'.symm ▸ hd)))
  · obtain ⟨ψ', hψ', ho', hC', hs', hl', hr'⟩ := exists_reparamChart hψ
      ⟨fun x => -G.toFun (-x), by have := G.continuous; fun_prop,
        fun a b hab => neg_lt_neg (G.strictMono (neg_lt_neg hab)), fun x => by
          have := G.map_add_one (-(x + 1))
          rw [show -(x + 1) + 1 = -x by ring] at this
          linarith, by simp [G.map_zero]⟩
    refine ⟨ψ', hψ', ho', hC', hs', fun u hu => ?_, fun u hu => ?_⟩ <;> obtain ⟨x, hx⟩ := hx u hu
    · rw [hx, mirror_circlePoint, hmir, hl', hG]
      simp
    · rw [hx, hr']

end AdditionalLemmas.Lego
