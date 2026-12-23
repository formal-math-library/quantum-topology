/-
Extending maps of the model disc over its holes and its outside by cones.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo

/-!
# Cones over the circles of the model

A map of one round circle onto another extends over the plane along the rays from the centres,
keeping the distance to the centre.  So a bijection of the model disc, continuous with continuous
inverse, which permutes the hole circles and keeps the outer one extends to a homeomorphism of the
plane, by translations over the holes where it translates and by the identity outside if it is
the identity on the outer circle.

## Main results

* `BordismPresentation.GenusZero.exists_modelExtension`.
-/

open Metric Set Filter
open scoped Topology

noncomputable section

namespace BordismPresentation.GenusZero

/-- The cone over a map `h` of the circle of radius `r` about `c`, with apex going to `c'`. -/
def coneMap (c c' : ℂ) (r : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  c' + ((‖z - c‖ / r : ℝ) : ℂ) * (h (c + ((r / ‖z - c‖ : ℝ) : ℂ) * (z - c)) - c')

variable {c c' c'' : ℂ} {r : ℝ} {h h' : ℂ → ℂ}

theorem coneMap_centre (c c' : ℂ) (r : ℝ) (h : ℂ → ℂ) : coneMap c c' r h c = c' := by
  simp [coneMap]

/-- The point of the circle on the ray through `z`. -/
theorem ray_mem_sphere (hr : 0 ≤ r) {z : ℂ} (hz : z ≠ c) :
    c + ((r / ‖z - c‖ : ℝ) : ℂ) * (z - c) ∈ sphere c r := by
  have hn : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]

/-- The cone is the map on the circle. -/
theorem coneMap_of_mem_sphere (hr : r ≠ 0) {z : ℂ} (hz : ‖z - c‖ = r) :
    coneMap c c' r h z = h z := by
  simp [coneMap, hz, hr]

/-- The cone keeps the distance to the centre. -/
theorem norm_coneMap_sub (hr : 0 < r) (hh : MapsTo h (sphere c r) (sphere c' r)) (z : ℂ) :
    ‖coneMap c c' r h z - c'‖ = ‖z - c‖ := by
  rcases eq_or_ne z c with rfl | hz
  · simp [coneMap_centre]
  have := hh (ray_mem_sphere hr.le hz)
  rw [mem_sphere, dist_eq_norm] at this
  rw [coneMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), this, div_mul_cancel₀ _ hr.ne']

/-- The cone is continuous. -/
theorem continuous_coneMap (hr : 0 < r) (hc : ContinuousOn h (sphere c r))
    (hh : MapsTo h (sphere c r) (sphere c' r)) : Continuous (coneMap c c' r h) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z c with rfl | hz
  · rw [ContinuousAt, coneMap_centre, tendsto_iff_norm_sub_tendsto_zero]
    simp only [norm_coneMap_sub hr hh]
    exact (continuous_id.sub continuous_const).norm.tendsto' z 0 (by simp)
  · have hn : ∀ w ∈ ({c}ᶜ : Set ℂ), ‖w - c‖ ≠ 0 := fun w hw =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
    have hray : ContinuousOn (fun w => c + ((r / ‖w - c‖ : ℝ) : ℂ) * (w - c)) {c}ᶜ :=
      continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div (by fun_prop) hn)).mul (by fun_prop))
    refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hz)
    exact continuousOn_const.add ((Continuous.continuousOn (by fun_prop)).mul
      ((hc.comp hray fun w hw => ray_mem_sphere hr.le hw).sub continuousOn_const))

/-- Cones compose. -/
theorem coneMap_coneMap (hr : 0 < r) (hh : MapsTo h (sphere c r) (sphere c' r)) (z : ℂ) :
    coneMap c' c'' r h' (coneMap c c' r h z) = coneMap c c'' r (h' ∘ h) z := by
  rcases eq_or_ne z c with rfl | hz
  · simp [coneMap_centre]
  have hn : ((‖z - c‖ : ℝ) : ℂ) ≠ 0 := by simpa using sub_ne_zero.2 hz
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [coneMap, norm_coneMap_sub hr hh, coneMap, coneMap, add_sub_cancel_left, ← mul_assoc,
    show ((r / ‖z - c‖ : ℝ) : ℂ) * ((‖z - c‖ / r : ℝ) : ℂ) = 1 by push_cast; field_simp,
    one_mul, add_sub_cancel]
  rfl

/-- The cone over a translation is the translation. -/
theorem coneMap_of_translation (hr : 0 < r) (hh : ∀ z ∈ sphere c r, h z = z + (c' - c)) (z : ℂ) :
    coneMap c c' r h z = z + (c' - c) := by
  rcases eq_or_ne z c with rfl | hz
  · simp [coneMap_centre]
  have hn : ((‖z - c‖ : ℝ) : ℂ) ≠ 0 := by simpa using sub_ne_zero.2 hz
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [coneMap, hh _ (ray_mem_sphere hr.le hz)]
  push_cast
  field_simp
  ring

/-- **Extension over the holes and the outside.**  A bijection of the model disc, continuous with
continuous inverse, which keeps the outer circle and permutes the hole circles extends to a
homeomorphism of the plane, which is the identity outside if the map is the identity on the outer
circle, and a translation on each hole whose circle is translated. -/
theorem exists_modelExtension {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin k))
    (hc : ContinuousOn h (modelDisc k)) (hc' : ContinuousOn h' (modelDisc k))
    (hm : MapsTo h (modelDisc k) (modelDisc k)) (hm' : MapsTo h' (modelDisc k) (modelDisc k))
    (hinv : LeftInvOn h' h (modelDisc k)) (hinv' : RightInvOn h' h (modelDisc k))
    (ho : h '' sphere 0 (nodeRadius k) = sphere 0 (nodeRadius k))
    (hi : ∀ i : Fin k, h '' sphere (holeCentre k i) (1 / 2) = sphere (holeCentre k (π i)) (1 / 2)) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z ∈ modelDisc k, G z = h z) ∧
      ((∀ z, ‖z‖ = nodeRadius k → h z = z) → ∀ z, nodeRadius k ≤ ‖z‖ → G z = z) ∧
      ∀ i : Fin k, (∀ z, ‖z - holeCentre k i‖ = 1 / 2 →
          h z = z + (holeCentre k (π i) - holeCentre k i)) →
        ∀ z, ‖z - holeCentre k i‖ ≤ 1 / 2 →
          G z = z + (holeCentre k (π i) - holeCentre k i) := by
  classical
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hsub : ∀ C ∈ ({sphere 0 (nodeRadius k)} : Set (Set ℂ)) ∪
      range (fun i : Fin k => sphere (holeCentre k i) (1 / 2)), C ⊆ modelDisc k := by
    rintro _ (rfl | ⟨i, rfl⟩) z hz <;>
      simp only [mem_sphere, dist_eq_norm, sub_zero] at hz <;>
      refine mem_modelDisc.2 ⟨?_, fun l hl => ?_⟩
    · exact hz.le
    · by_contra! h1
      linarith [norm_lt_nodeRadius_of_mem_hole hl hk h1.le]
    · exact (norm_lt_nodeRadius_of_mem_hole i.2 hk hz.le).le
    · rcases eq_or_ne (i : ℕ) l with he | he
      · exact he ▸ hz.ge
      · have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k l)
        rw [norm_sub_rev (holeCentre k i) z] at h1
        linarith [two_le_norm_holeCentre_sub (k := k) he]
  -- the data over one map
  let T : (ℂ → ℂ) → Equiv.Perm (Fin k) → ℂ → ℂ := fun f σ z =>
    if nodeRadius k ≤ ‖z‖ then coneMap 0 0 (nodeRadius k) f z
    else if hz : ∃ i : Fin k, ‖z - holeCentre k i‖ ≤ 1 / 2 then
      coneMap (holeCentre k hz.choose) (holeCentre k (σ hz.choose)) (1 / 2) f z
    else f z
  have hTo : ∀ f σ z, nodeRadius k ≤ ‖z‖ → T f σ z = coneMap 0 0 (nodeRadius k) f z :=
    fun f σ z hz => if_pos hz
  have hTi : ∀ f σ (i : Fin k) z, ‖z - holeCentre k i‖ ≤ 1 / 2 →
      T f σ z = coneMap (holeCentre k i) (holeCentre k (σ i)) (1 / 2) f z := fun f σ i z hz => by
    have hz' : ∃ i : Fin k, ‖z - holeCentre k i‖ ≤ 1 / 2 := ⟨i, hz⟩
    have he : hz'.choose = i := by
      by_contra hne
      have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k hz'.choose) z (holeCentre k i)
      rw [norm_sub_rev (holeCentre k hz'.choose) z] at h1
      linarith [two_le_norm_holeCentre_sub (k := k) (Fin.val_ne_of_ne hne), hz'.choose_spec]
    simp only [T, if_neg (norm_lt_nodeRadius_of_mem_hole i.2 hk hz).not_ge, dif_pos hz', he]
  have hTd : ∀ f σ z, z ∈ modelDisc k → T f σ z = f z := fun f σ z hz => by
    obtain ⟨h1, h2⟩ := mem_modelDisc.1 hz
    by_cases ho' : nodeRadius k ≤ ‖z‖
    · rw [hTo f σ z ho', coneMap_of_mem_sphere hR.ne' (by rw [sub_zero]; linarith)]
    by_cases hh : ∃ i : Fin k, ‖z - holeCentre k i‖ ≤ 1 / 2
    · obtain ⟨i, hzi⟩ := hh
      rw [hTi f σ i z hzi,
        coneMap_of_mem_sphere (by norm_num) (le_antisymm hzi (h2 i i.2))]
    · simp only [T, if_neg ho', dif_neg hh]
  have hcover : ∀ z, z ∈ modelDisc k ∨ nodeRadius k ≤ ‖z‖ ∨
      ∃ i : Fin k, ‖z - holeCentre k i‖ ≤ 1 / 2 := fun z => by
    by_cases h1 : nodeRadius k ≤ ‖z‖
    · exact Or.inr (Or.inl h1)
    by_cases h2 : ∃ i : Fin k, ‖z - holeCentre k i‖ ≤ 1 / 2
    · exact Or.inr (Or.inr h2)
    push Not at h1 h2
    exact Or.inl (mem_modelDisc.2 ⟨h1.le, fun i hi => (h2 ⟨i, hi⟩).le⟩)
  have hT : ∀ f f' σ σ', (∀ z ∈ modelDisc k, f' (f z) = z) → MapsTo f (modelDisc k) (modelDisc k) →
      MapsTo f (sphere 0 (nodeRadius k)) (sphere 0 (nodeRadius k)) →
      (∀ i : Fin k, MapsTo f (sphere (holeCentre k i) (1 / 2))
        (sphere (holeCentre k (σ i)) (1 / 2))) → (∀ i, σ' (σ i) = i) →
      ∀ z, T f' σ' (T f σ z) = z := by
    intro f f' σ σ' hff hf hfo hfi hσ z
    rcases hcover z with hz | hz | ⟨i, hz⟩
    · rw [hTd f σ z hz, hTd f' σ' _ (hf hz), hff z hz]
    · have hn := norm_coneMap_sub hR hfo z
      simp only [sub_zero] at hn
      rw [hTo f σ z hz, hTo f' σ' _ (hn ▸ hz), coneMap_coneMap hR hfo,
        coneMap_of_translation hR (fun w hw => by
          rw [Function.comp_apply, hff w (hsub _ (Or.inl rfl) hw), sub_zero, add_zero])]
      simp
    · have hn := norm_coneMap_sub (one_half_pos (α := ℝ)) (hfi i) z
      rw [hTi f σ i z hz, hTi f' σ' (σ i) _ (hn ▸ hz),
        coneMap_coneMap (by norm_num) (hfi i), hσ,
        coneMap_of_translation (by norm_num) (fun w hw => by
          rw [Function.comp_apply, hff w (hsub _ (Or.inr ⟨i, rfl⟩) hw), sub_self, add_zero])]
      simp
  have hTc : ∀ f σ, ContinuousOn f (modelDisc k) →
      MapsTo f (sphere 0 (nodeRadius k)) (sphere 0 (nodeRadius k)) →
      (∀ i : Fin k, MapsTo f (sphere (holeCentre k i) (1 / 2))
        (sphere (holeCentre k (σ i)) (1 / 2))) → Continuous (T f σ) := by
    intro f σ hf hfo hfi
    let P : Option (Option (Fin k)) → Set ℂ
      | none => modelDisc k
      | some none => {z | nodeRadius k ≤ ‖z‖}
      | some (some i) => {z | ‖z - holeCentre k i‖ ≤ 1 / 2}
    refine (locallyFinite_of_finite P).continuous ?_ ?_ ?_
    · refine eq_univ_iff_forall.2 fun z => mem_iUnion.2 ?_
      rcases hcover z with hz | hz | ⟨i, hz⟩
      · exact ⟨none, hz⟩
      · exact ⟨some none, hz⟩
      · exact ⟨some (some i), hz⟩
    · rintro (_ | _ | i)
      · exact isCompact_modelDisc.isClosed
      · exact isClosed_le continuous_const continuous_norm
      · exact isClosed_le (by fun_prop) continuous_const
    · rintro (_ | _ | i)
      · exact hf.congr fun z hz => hTd f σ z hz
      · exact (continuous_coneMap hR (hf.mono (hsub _ (Or.inl rfl))) hfo).continuousOn.congr
          fun z hz => hTo f σ z hz
      · exact (continuous_coneMap (by norm_num) (hf.mono (hsub _ (Or.inr ⟨i, rfl⟩)))
          (hfi i)).continuousOn.congr fun z hz => hTi f σ i z hz
  have hmo : MapsTo h (sphere 0 (nodeRadius k)) (sphere 0 (nodeRadius k)) :=
    mapsTo_iff_image_subset.2 ho.subset
  have hmi : ∀ i : Fin k, MapsTo h (sphere (holeCentre k i) (1 / 2))
      (sphere (holeCentre k (π i)) (1 / 2)) := fun i => mapsTo_iff_image_subset.2 (hi i).subset
  have hback : ∀ C D : Set ℂ, C ⊆ modelDisc k → h '' C = D → MapsTo h' D C := by
    rintro C _ hC rfl _ ⟨z, hz, rfl⟩
    rwa [hinv (hC hz)]
  have hmo' : MapsTo h' (sphere 0 (nodeRadius k)) (sphere 0 (nodeRadius k)) :=
    hback _ _ (hsub _ (Or.inl rfl)) ho
  have hmi' : ∀ i : Fin k, MapsTo h' (sphere (holeCentre k i) (1 / 2))
      (sphere (holeCentre k (π⁻¹ i)) (1 / 2)) := fun i => by
    have := hback _ _ (hsub _ (Or.inr ⟨π⁻¹ i, rfl⟩)) (hi (π⁻¹ i))
    rwa [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
  let G : ℂ ≃ₜ ℂ :=
    { toFun := T h π
      invFun := T h' π⁻¹
      left_inv := hT h h' π π⁻¹ hinv hm hmo hmi (by simp)
      right_inv := hT h' h π⁻¹ π hinv' hm' hmo' hmi' (by simp)
      continuous_toFun := hTc h π hc hmo hmi
      continuous_invFun := hTc h' π⁻¹ hc' hmo' hmi' }
  refine ⟨G, hTd h π, fun hid z hz => ?_, fun i hid z hz => ?_⟩
  · refine (hTo h π z hz).trans ?_
    rw [coneMap_of_translation hR fun w hw => by
      rw [hid w (mem_sphere_zero_iff_norm.1 hw), sub_zero, add_zero]]
    simp
  · exact (hTi h π i z hz).trans (coneMap_of_translation (by norm_num)
      (fun w hw => hid w (mem_sphere_iff_norm.1 hw)) z)

end BordismPresentation.GenusZero
