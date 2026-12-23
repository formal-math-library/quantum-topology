import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Port.Topology.Shrinking

/-!
# Fibrewise stretches in charts

A radial stretch of `ℂ × ℂ` about an axis, with radii depending on the second coordinate, and the
motion of a manifold which it gives in a chart containing its support.

## Main results

* `DiscEmbedding.StageEmbedding.exists_fibreStretch`: the stretch.
* `DiscEmbedding.StageEmbedding.exists_homeomorph_of_injOn`: the motion of the manifold.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.StageEmbedding

section Stretch

variable {c : ℂ} {R : ℝ} {α β : ℂ → ℝ}

/-- In each fibre, the radial map about `c` which takes the radius `α` to `β` and is the identity
from `R` on. -/
def fibreStretch (c : ℂ) (α β : ℂ → ℝ) (R : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (Schoenflies.radialFun c (Jordan.radialProfile (α w.2) (β w.2) R) w.1, w.2)

theorem norm_fibreStretch (hα : ∀ b, α b ∈ Ioo 0 R) (hβ : ∀ b, β b ∈ Ioo 0 R) (w : ℂ × ℂ) :
    ‖(fibreStretch c α β R w).1 - c‖ =
      Jordan.radialProfile (α w.2) (β w.2) R ‖w.1 - c‖ :=
  Schoenflies.norm_radialFun_sub
    (by rw [Jordan.radialProfile_of_le (hα _).1.le, mul_zero])
    (fun _ => Jordan.radialProfile_nonneg (hα _).1 (hα _).2 (hβ _).1 (hβ _).2) _

theorem fibreStretch_fibreStretch (hα : ∀ b, α b ∈ Ioo 0 R) (hβ : ∀ b, β b ∈ Ioo 0 R)
    (w : ℂ × ℂ) : fibreStretch c β α R (fibreStretch c α β R w) = w := by
  have h0 : ∀ {ρ r : ℝ}, 0 < ρ → Jordan.radialProfile ρ r R 0 = 0 := fun hρ => by
    rw [Jordan.radialProfile_of_le hρ.le, mul_zero]
  refine Prod.ext ?_ rfl
  simp only [fibreStretch]
  rw [Schoenflies.radialFun_radialFun (h0 (hβ _).1) (h0 (hα _).1)
    fun _ => Jordan.radialProfile_nonneg (hα _).1 (hα _).2 (hβ _).1 (hβ _).2]
  exact Schoenflies.radialFun_eq_self
    (Jordan.radialProfile_radialProfile (hα _).1 (hα _).2 (hβ _).1 (hβ _).2 _)

theorem continuous_fibreStretch (hαc : Continuous α) (hβc : Continuous β)
    (hα : ∀ b, α b ∈ Ioo 0 R) : Continuous (fibreStretch c α β R) := by
  let m : ℂ × ℂ → ℝ := fun w => max ‖w.1 - c‖ (α w.2)
  have hm : ∀ w, 0 < m w := fun w => (hα w.2).1.trans_le (le_max_right _ _)
  have hm' : Continuous m :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).max (hαc.comp continuous_snd)
  let g : ℂ × ℂ → ℝ := fun w => (β w.2 + (R - β w.2) / (R - α w.2) * (min (m w) R - α w.2) +
    (m w - min (m w) R)) / m w
  have hg : Continuous g := by
    refine Continuous.div ?_ hm' fun w => (hm w).ne'
    exact ((hβc.comp continuous_snd).add ((((continuous_const.sub (hβc.comp continuous_snd)).div
      (continuous_const.sub (hαc.comp continuous_snd)) fun w => (sub_pos.2 (hα w.2).2).ne').mul
      ((hm'.min continuous_const).sub (hαc.comp continuous_snd))))).add
      (hm'.sub (hm'.min continuous_const))
  have heq : fibreStretch c α β R = fun w => (c + g w • (w.1 - c), w.2) := by
    funext w
    refine Prod.ext ?_ rfl
    rcases eq_or_ne w.1 c with h | h
    · simp [fibreStretch, Schoenflies.radialFun, h]
    have hs : 0 < ‖w.1 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    show c + (_ / _) • _ = c + g w • _
    congr 2
    obtain ⟨hα0, hαR⟩ := hα w.2
    rcases le_or_gt ‖w.1 - c‖ (α w.2) with h1 | h1
    · simp only [g, m, max_eq_right h1, min_eq_left hαR.le, sub_self, mul_zero, add_zero]
      rw [Jordan.radialProfile_of_le h1]
      field_simp
    rcases le_or_gt ‖w.1 - c‖ R with h2 | h2
    · simp [g, m, max_eq_left h1.le, Jordan.radialProfile, not_le.2 h1, h2]
    · simp only [g, m, max_eq_left h1.le, min_eq_right h2.le, Jordan.radialProfile_of_ge hαR h2.le]
      rw [div_mul_cancel₀ _ (sub_pos.2 hαR).ne']
      ring
  rw [heq]
  fun_prop

theorem fibreStretch_eq_self (hα : ∀ b, α b ∈ Ioo 0 R) (w : ℂ × ℂ)
    (h : R ≤ ‖w.1 - c‖ ∨ α w.2 = β w.2) : fibreStretch c α β R w = w := by
  refine Prod.ext (Schoenflies.radialFun_eq_self ?_) rfl
  rcases h with h | h
  · exact Jordan.radialProfile_of_ge (hα _).2 h
  · rw [← h, Jordan.radialProfile]
    obtain ⟨h0, hR⟩ := hα w.2
    split_ifs
    · rw [div_self h0.ne', one_mul]
    · rw [div_self (sub_pos.2 hR).ne']
      ring
    · rfl

theorem fibreStretch_mem_annulus (hα : ∀ b, α b ∈ Ioo 0 R) (hβ : ∀ b, β b ∈ Ioo 0 R)
    {w : ℂ × ℂ} (h1 : α w.2 ≤ ‖w.1 - c‖) (h2 : ‖w.1 - c‖ ≤ R) :
    β w.2 ≤ ‖(fibreStretch c α β R w).1 - c‖ ∧ ‖(fibreStretch c α β R w).1 - c‖ ≤ R := by
  rw [norm_fibreStretch hα hβ]
  obtain ⟨hα0, hαR⟩ := hα w.2
  obtain ⟨hβ0, hβR⟩ := hβ w.2
  rcases h1.eq_or_lt with h | h
  · rw [← h, Jordan.radialProfile_of_le le_rfl, div_mul_cancel₀ _ hα0.ne']
    exact ⟨le_rfl, hβR.le⟩
  rw [Jordan.radialProfile, if_neg (not_le.2 h), if_pos h2]
  have h3 : 0 ≤ (R - β w.2) / (R - α w.2) * (‖w.1 - c‖ - α w.2) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  have h4 : (R - β w.2) / (R - α w.2) * (‖w.1 - c‖ - α w.2) ≤ R - β w.2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 hαR)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  constructor <;> linarith

/-- **A fibrewise radial stretch.** -/
theorem exists_fibreStretch (c : ℂ) (hαc : Continuous α) (hβc : Continuous β)
    (hα : ∀ b, α b ∈ Ioo 0 R) (hβ : ∀ b, β b ∈ Ioo 0 R) :
    ∃ W : ℂ × ℂ ≃ₜ ℂ × ℂ,
      (∀ w, R ≤ ‖w.1 - c‖ ∨ α w.2 = β w.2 → W w = w) ∧ (∀ b, W (c, b) = (c, b)) ∧
      (∀ a b, ‖a‖ = α b → W (c + a, b) = (c + (β b / α b) • a, b)) ∧
      ∀ b, W '' ({x | α b ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ R} ×ˢ {b}) =
        {x | β b ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ R} ×ˢ {b} := by
  refine ⟨⟨⟨fibreStretch c α β R, fibreStretch c β α R, fibreStretch_fibreStretch hα hβ,
    fibreStretch_fibreStretch hβ hα⟩, continuous_fibreStretch hαc hβc hα,
    continuous_fibreStretch hβc hαc hβ⟩, fibreStretch_eq_self hα, fun b => ?_, fun a b ha => ?_,
    fun b => ?_⟩
  · exact Prod.ext (Schoenflies.radialFun_center _ _) rfl
  · show fibreStretch c α β R (c + a, b) = _
    refine Prod.ext ?_ rfl
    simp only [fibreStretch, Schoenflies.radialFun, add_sub_cancel_left]
    rw [ha, Jordan.radialProfile_of_le le_rfl, div_mul_cancel₀ _ (hα b).1.ne']
  · refine Subset.antisymm ?_ fun w ⟨hw, hwb⟩ => ?_
    · rintro _ ⟨⟨x, y⟩, ⟨hx, rfl : y = b⟩, rfl⟩
      exact ⟨fibreStretch_mem_annulus hα hβ (w := (x, y)) hx.1 hx.2, rfl⟩
    · obtain rfl : w.2 = b := hwb
      exact ⟨fibreStretch c β α R w, ⟨fibreStretch_mem_annulus hβ hα hw.1 hw.2, rfl⟩,
        fibreStretch_fibreStretch hβ hα w⟩

end Stretch

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- An injective regular map of an open set into the interior is an open embedding. -/
theorem isOpenEmbedding_restrict {f : E → M} {O : Set E} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, E) J ∞ f O) (hi : InjOn f O)
    (hbij : ∀ p ∈ O, Function.Bijective (mfderiv 𝓘(ℝ, E) J f p))
    (hint : ∀ p ∈ O, f p ∈ J.interior M) : IsOpenEmbedding (O.domRestrict f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuousOn.domRestrict
    hi.injective fun V hV => ?_
  rw [show O.domRestrict f '' V = f '' ((↑) '' V) from (image_image f _ _).symm]
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hpO : p ∈ O := by
    obtain ⟨q, -, rfl⟩ := hp
    exact q.2
  obtain ⟨e, hpe, -, he⟩ := exists_openPartialHomeomorph hO hf hpO (hbij p hpO) (hint p hpO)
  exact mem_of_superset ((e.isOpen_image_source_inter (hO.isOpenMap_subtype_val V hV)).mem_nhds
    ⟨p, ⟨hpe, hp⟩, he hpe⟩) (by rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩; exact ⟨q, hq', (he hq).symm⟩)

/-- **Motions in a chart.** A homeomorphism with compact support in an open set on which a regular
map is injective moves the manifold, fixing the rest. -/
theorem exists_homeomorph_of_injOn [T2Space M] {f : E → M} {O : Set E} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, E) J ∞ f O) (hi : InjOn f O)
    (hbij : ∀ p ∈ O, Function.Bijective (mfderiv 𝓘(ℝ, E) J f p))
    (hint : ∀ p ∈ O, f p ∈ J.interior M) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O)
    (W : E ≃ₜ E) (hW : ∀ x, x ∉ K → W x = x) :
    ∃ g : M ≃ₜ M, (∀ x ∈ O, g (f x) = f (W x)) ∧ ∀ y, y ∉ f '' K → g y = y := by
  have hmem : ∀ x, x ∈ O ↔ W x ∈ O := fun x => by
    by_cases hx : x ∈ K
    · refine iff_of_true (hKO hx) (hKO ?_)
      by_contra h
      exact h (by rwa [W.injective (hW _ h)])
    · rw [hW x hx]
  have hr : ∀ x : O, x ∉ (↑) ⁻¹' K → W.subtype (p := (· ∈ O)) (q := (· ∈ O)) hmem x = x :=
    fun x hx => Subtype.ext (hW x hx)
  obtain ⟨g, hg, hgK⟩ := Port.exists_homeomorph_extend
    (isOpenEmbedding_restrict hO hf hi hbij hint) _
    (IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKO)) hr
  refine ⟨g, fun x hx => hg ⟨x, hx⟩, fun y hy => hgK y ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact hy ⟨x, hx, rfl⟩

end Chart

end DiscEmbedding.StageEmbedding
