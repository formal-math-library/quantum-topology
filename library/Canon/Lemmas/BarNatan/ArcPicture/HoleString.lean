/-
A hole in a disc with a string to the rim.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.Jordan.SpanningArc

/-!
# A hole with a string

Let `γ` parametrise a Jordan curve inside a Jordan curve `J`, the rim, and let an arc, the string,
run from a point of `γ` to a point of `J` between the two curves.  Any two such holes with strings,
with the same parameter and the same point of the rim as ends of the string and with the same
direction of the parameters, are carried onto each other by a homeomorphism of the plane that moves
only points inside `J`.

## Main results

* `Jordan.exists_homeomorph_oriented`: the standard position of a hole with a string.
* `Jordan.exists_homeomorph_hole_string`: the homeomorphism.
-/

open Set Metric Function Filter
open scoped Topology ComplexConjugate
open BordismPresentation.GenusZero

namespace Jordan

variable {J L L' : Set ℂ} {q : ℂ} {γ γ' : Circle → ℂ}

/-- A homeomorphism of the plane preserves or reverses the orientation. -/
theorem isOrientationPreservingAt_or_conj (Ψ : ℂ ≃ₜ ℂ) :
    (∀ z, IsOrientationPreservingAt Ψ z) ∨
      ∀ z, IsOrientationPreservingAt (fun w => conj (Ψ w)) z := by
  have key : ∀ f : ℂ ≃ₜ ℂ, IsOrientationPreservingAt f 0 → ∀ z, IsOrientationPreservingAt f z :=
    fun f hf z => LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ f.continuous.continuousOn
      f.injective.injOn isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ _) hf
  rcases Complex.isOrientationPreservingAt_or_conj isOpen_univ Ψ.continuous.continuousOn
    Ψ.injective.injOn (mem_univ 0) with h | h
  · exact Or.inl (key Ψ h)
  · exact Or.inr (key (Ψ.trans Complex.conjCLE.toHomeomorph) h)

/-- **The standard position of a hole with a string.**  An orientation-preserving homeomorphism of
the plane carries the hole and the rim onto the circles of radii one and two about the origin and
the string onto the segment between their lowest points. -/
theorem exists_homeomorph_oriented (hγ : Continuous γ) (hinj : Injective γ)
    (hJ : IsJordanCurve J) (h01 : range γ ⊆ inside J) {ζ₀ : Circle} (hq : q ∈ J)
    (hL : IsArc L (γ ζ₀) q) (hLs : L ⊆ inside J ∩ outside (range γ) ∪ {γ ζ₀, q}) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ z, IsOrientationPreservingAt Ψ z) ∧ Ψ '' range γ = sphere 0 1 ∧
      Ψ '' J = sphere 0 2 ∧ Ψ '' L = (fun t : ℝ => (t : ℂ) * -Complex.I) '' Icc 1 2 := by
  obtain ⟨Ψ, hΨK, hΨJ, hΨL⟩ := exists_homeomorph_spanning_arc hγ hinj hJ h01 hq hL hLs
    (u := -Complex.I) (by rw [norm_neg, Complex.norm_I])
  rcases isOrientationPreservingAt_or_conj Ψ with h | h
  · exact ⟨Ψ, h, hΨK, hΨJ, hΨL⟩
  · -- reflect in the vertical axis
    have hrefl : ∀ r : ℝ, (fun z : ℂ => -conj z) '' sphere 0 r = sphere 0 r := fun r => by
      ext z
      simp only [mem_image, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨w, hw, e⟩ => by rw [← e, norm_neg, Complex.norm_conj, hw],
        fun hz => ⟨-conj z, by rw [norm_neg, Complex.norm_conj, hz], by simp⟩⟩
    refine ⟨Ψ.trans (Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)), fun z => ?_, ?_, ?_,
      ?_⟩
    · refine (IsOrientationPreservingAt.comp (g := fun w => conj (Ψ w))
        (isOrientationPreservingAt_affine (c := -1) (by norm_num) 0 _) (h z)).congr
        (Eventually.of_forall fun w => ?_)
      simp
    · rw [← hrefl 1, ← hΨK, ← image_comp]
      rfl
    · rw [← hrefl 2, ← hΨJ, ← image_comp]
      rfl
    · have : (fun z : ℂ => -conj z) '' ((fun t : ℝ => (t : ℂ) * -Complex.I) '' Icc 1 2) =
          (fun t : ℝ => (t : ℂ) * -Complex.I) '' Icc 1 2 := by
        rw [← image_comp]
        exact image_congr fun t _ => by simp
      rw [← this, ← hΨL, ← image_comp]
      rfl

/-- A point of the vertical segment at distance `r` from the origin. -/
private theorem eq_circlePoint {z : ℂ} (hz : z ∈ (fun t : ℝ => (t : ℂ) * -Complex.I) '' Icc 1 2)
    {r : ℝ} (hr : ‖z‖ = r) : z = circlePoint 0 r 0 := by
  obtain ⟨t, ht, rfl⟩ := hz
  have : t = r := by
    rw [← hr, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.1])]
  rw [circlePoint_zero, this]
  ring

/-- **A hole with its string, moved onto another one.** -/
theorem exists_homeomorph_hole_string (hγ : Continuous γ) (hinj : Injective γ)
    (hγ' : Continuous γ') (hJ : IsJordanCurve J) (h01 : range γ ⊆ inside J)
    (h01' : range γ' ⊆ inside J) {ζ₀ : Circle} (hq : q ∈ J)
    (hL : IsArc L (γ ζ₀) q) (hLs : L ⊆ inside J ∩ outside (range γ) ∪ {γ ζ₀, q})
    (hL' : IsArc L' (γ' ζ₀) q) (hLs' : L' ⊆ inside J ∩ outside (range γ') ∪ {γ' ζ₀, q})
    {F : ℂ ≃ₜ ℂ} (hF : ∀ z, IsOrientationPreservingAt F z) (hFγ : ∀ ζ, F (γ ζ) = γ' ζ) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → G z = z) ∧ (∀ ζ, G (γ ζ) = γ' ζ) ∧ G '' L = L' := by
  have hinj' : Injective γ' := fun a b h => hinj (F.injective (by rw [hFγ, hFγ, h]))
  obtain ⟨Ψ, hΨ, hΨK, hΨJ, hΨL⟩ := exists_homeomorph_oriented hγ hinj hJ h01 hq hL hLs
  obtain ⟨Ψ', hΨ', hΨK', hΨJ', hΨL'⟩ := exists_homeomorph_oriented hγ' hinj' hJ h01' hq hL' hLs'
  have hp : Ψ (γ ζ₀) = circlePoint 0 1 0 := eq_circlePoint (hΨL ▸ mem_image_of_mem Ψ hL.left_mem)
    (mem_sphere_zero_iff_norm.1 (hΨK ▸ mem_image_of_mem Ψ (mem_range_self ζ₀)))
  have hp' : Ψ' (γ' ζ₀) = circlePoint 0 1 0 :=
    eq_circlePoint (hΨL' ▸ mem_image_of_mem Ψ' hL'.left_mem)
      (mem_sphere_zero_iff_norm.1 (hΨK' ▸ mem_image_of_mem Ψ' (mem_range_self ζ₀)))
  have hq2 : Ψ q = circlePoint 0 2 0 := eq_circlePoint (hΨL ▸ mem_image_of_mem Ψ hL.right_mem)
    (mem_sphere_zero_iff_norm.1 (hΨJ ▸ mem_image_of_mem Ψ hq))
  have hq2' : Ψ' q = circlePoint 0 2 0 := eq_circlePoint (hΨL' ▸ mem_image_of_mem Ψ' hL'.right_mem)
    (mem_sphere_zero_iff_norm.1 (hΨJ' ▸ mem_image_of_mem Ψ' hq))
  have hsK : Ψ.symm '' sphere 0 1 = range γ := by
    rw [← hΨK, ← image_comp, Ψ.symm_comp_self, image_id]
  have hsJ : Ψ.symm '' sphere 0 2 = J := by
    rw [← hΨJ, ← image_comp, Ψ.symm_comp_self, image_id]
  have hFK : F '' range γ = range γ' := by
    rw [← range_comp]
    exact congrArg range (funext hFγ)
  -- the wanted maps of the two circles
  obtain ⟨G₁, hG₁⟩ := exists_circleLift_of_homeomorph (Ψ.symm.trans (F.trans Ψ'))
    (fun z => ((hΨ' _).comp (hF _)).comp (isOrientationPreservingAt_symm hΨ z)) one_pos one_pos
    (by
      show (Ψ' ∘ F ∘ Ψ.symm) '' _ = _
      rw [image_comp, image_comp, hsK, hFK, hΨK'])
    (by
      show Ψ' (F (Ψ.symm _)) = _
      rw [← hp, Ψ.symm_apply_apply, hFγ, hp', hp])
  obtain ⟨G₂, hG₂⟩ := exists_circleLift_of_homeomorph (Ψ.symm.trans Ψ')
    (fun z => (hΨ' _).comp (isOrientationPreservingAt_symm hΨ z)) two_pos two_pos
    (by
      show (Ψ' ∘ Ψ.symm) '' _ = _
      rw [image_comp, hsJ, hΨJ'])
    (by
      show Ψ' (Ψ.symm _) = _
      rw [← hq2, Ψ.symm_apply_apply, hq2', hq2])
  obtain ⟨R₁, -, hR₁n, hR₁f, hR₁s, hR₁⟩ := exists_circle_reparam 0 G₁ (B := fun _ => 1)
    continuous_const (r := 1) (ε := 1 / 2) (by norm_num) one_pos le_rfl
  obtain ⟨R₂, -, hR₂n, hR₂f, hR₂s, hR₂⟩ := exists_circle_reparam 0 G₂ (B := fun _ => 1)
    continuous_const (r := 2) (ε := 1 / 2) (by norm_num) two_pos le_rfl
  simp only [sub_zero] at hR₁n hR₁f hR₁s hR₂n hR₂f hR₂s
  -- the map on the closed domain of the rim
  have hcell : ∀ z, z ∈ cell J ↔ ‖Ψ z‖ ≤ 2 := fun z => by
    rw [← Ψ.injective.mem_set_image, ← cell_image, hΨJ, cell, inside_sphere two_pos,
      ball_union_sphere, mem_closedBall_zero_iff]
  have hcell' : ∀ z, z ∈ cell J ↔ ‖Ψ' z‖ ≤ 2 := fun z => by
    rw [← Ψ'.injective.mem_set_image, ← cell_image, hΨJ', cell, inside_sphere two_pos,
      ball_union_sphere, mem_closedBall_zero_iff]
  let H : ℂ ≃ₜ ℂ := Ψ.trans (R₁.trans (R₂.trans Ψ'.symm))
  have hH : ∀ z, Ψ' (H z) = R₂ (R₁ (Ψ z)) := fun z => Ψ'.apply_symm_apply _
  have hHJ : ∀ z ∈ J, H z = z := fun z hz => by
    have h2 : ‖Ψ z‖ = 2 := mem_sphere_zero_iff_norm.1 (hΨJ ▸ mem_image_of_mem Ψ hz)
    refine Ψ'.injective ?_
    rw [hH, hR₁f _ (by rw [h2]; norm_num)]
    obtain ⟨x, hx⟩ := (range_circlePoint 0 zero_le_two).superset
      (mem_sphere_zero_iff_norm.2 h2)
    rw [← hx]
    refine (hR₂ x).trans ((hG₂ x).symm.trans ?_)
    rw [hx]
    exact congrArg Ψ' (Ψ.symm_apply_apply z)
  have hHmem : ∀ z, H z ∈ cell J ↔ z ∈ cell J := fun z => by
    rw [hcell', hcell, hH, hR₂n, hR₁n]
  have hHcell : H '' cell J = cell J := Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact (hHmem z).2 hz)
    fun w hw => ⟨H.symm w, (hHmem _).1 (by rwa [H.apply_symm_apply]), H.apply_symm_apply w⟩
  obtain ⟨G, hGout, hG⟩ := hJ.exists_homeomorph_of_eqOn H.continuous.continuousOn
    H.injective.injOn hHcell hHJ
  refine ⟨G, hGout, fun ζ => ?_, ?_⟩
  · rw [hG (Or.inl (h01 (mem_range_self ζ)))]
    have h1 : ‖Ψ (γ ζ)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (hΨK ▸ mem_image_of_mem Ψ (mem_range_self ζ))
    refine Ψ'.injective ?_
    obtain ⟨x, hx⟩ := (range_circlePoint 0 zero_le_one).superset
      (mem_sphere_zero_iff_norm.2 h1)
    have h1' : R₁ (Ψ (γ ζ)) = Ψ' (γ' ζ) := by
      rw [← hx]
      refine (hR₁ x).trans ((hG₁ x).symm.trans ?_)
      rw [hx]
      exact (congrArg (fun w => Ψ' (F w)) (Ψ.symm_apply_apply _)).trans (by rw [hFγ])
    rw [hH, hR₂f _ (by rw [hR₁n, h1]; norm_num), h1']
  · have hLc : L ⊆ cell J := fun z hz => by
      rcases hLs hz with hz | rfl | rfl
      · exact Or.inl hz.1
      · exact Or.inl (h01 (mem_range_self ζ₀))
      · exact Or.inr hq
    rw [(hG.mono hLc).image_eq, ← Ψ'.injective.image_injective.eq_iff, hΨL', ← hΨL, ← image_comp]
    refine image_congr fun z hz => (hH z).trans ?_
    obtain ⟨t, ht, htz⟩ := hΨL.subset (mem_image_of_mem Ψ hz)
    have hray : ‖Ψ z‖ * max 0 (min 1 1) ≤ -(Ψ z).im := by
      rw [← htz, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
      simp
    rw [hR₁s _ hray, hR₂s _ hray]

end Jordan
