/-
The two faces of the model domain.
-/
import Canon.Lemmas.FieldTheoryResults.BV.FaceExact

/-!
# The two faces of the model domain

The first point of a pair is on the boundary, over a positive height, where `1 - κ` vanishes and
the second where `(1 - κ) |u| + κ u₀` does.  In the linear coordinates both are faces, so a
primitive of a form which vanishes along one of them can be corrected to one which does.

## Main definitions

* `FieldTheoryResults.BV.firstFace`, `FieldTheoryResults.BV.secondFace`: the functionals.

## Main results

* `FieldTheoryResults.BV.isFaceData_first`, `FieldTheoryResults.BV.isFaceData_second`: they are faces.
* `FieldTheoryResults.BV.IsFaceData.exists_modelPrimitive_face`: the corrected primitive.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ}

/-- The functional of the face of the first point. -/
def firstFace (n : ℕ) : ModelPoint n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Coord n) ℝ).comp (ContinuousLinearMap.fst ℝ (Coord n × ℝ) (Coord n))

/-- The functional of the face of the second point. -/
def secondFace (n : ℕ) : ModelPoint n →L[ℝ] ℝ :=
  firstFace n + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
    (ContinuousLinearMap.snd ℝ (Coord n × ℝ) (Coord n))

variable {B : Set (Coord n)} {b₀ : Coord n}

/-- The first face. -/
theorem isFaceData_first (hb₀ : b₀ ∈ B) :
    IsFaceData B (firstFace n) ((0, 1), -normalVector n) ((b₀, 0), normalVector n) where
  apply_dir := by simp [firstFace]
  proj_mem d hd := by
    obtain ⟨hb, ha, hq⟩ := hd
    refine ⟨by simpa [faceProj, firstFace] using hb, by simp [faceProj, firstFace], ?_⟩
    simpa [faceProj, firstFace, add_comm] using hq
  centre_mem := ⟨hb₀, le_rfl, by simp⟩
  apply_centre := by simp [firstFace]
  join_ne x hx hx0 hne s hs h := by
    obtain ⟨-, -, hq⟩ := hx
    have ha : x.1.2 = 0 := by simpa [firstFace] using hx0
    rw [ha, zero_add] at hq
    have h0 := congrArg (fun z : Coord n => z 0) h
    simp at h0
    have hs1 : s = 1 := by nlinarith [hs.1, hs.2]
    subst hs1
    exact hne (by simpa using h)
  collar d hd hsize hw := by
    obtain ⟨-, ha, -⟩ := hd
    have hw' : d.1.2 < 1 / 3 := by simpa [firstFace] using hw
    refine ⟨fun h => by rw [h, norm_zero] at hsize; linarith, fun h => ?_⟩
    have h' : d.2 + d.1.2 • normalVector n = 0 := by simpa [faceProj, firstFace] using h
    rw [eq_neg_of_add_eq_zero_left h', norm_neg, norm_smul, PiLp.norm_single] at hsize
    simp [abs_of_nonneg ha] at hsize
    linarith

/-- The second face. -/
theorem isFaceData_second (hb₀ : b₀ ∈ B) :
    IsFaceData B (secondFace n) ((0, 0), normalVector n) ((b₀, 1), -normalVector n) where
  apply_dir := by simp [secondFace, firstFace]
  proj_mem d hd := by
    obtain ⟨hb, ha, hq⟩ := hd
    exact ⟨by simpa [faceProj] using hb, by simpa [faceProj] using ha,
      by simp [faceProj, secondFace, firstFace]⟩
  centre_mem := ⟨hb₀, zero_le_one, by simp⟩
  apply_centre := by simp [secondFace, firstFace]
  join_ne x hx hx0 hne s hs h := by
    obtain ⟨-, ha, -⟩ := hx
    have hw : x.1.2 + x.2 0 = 0 := by simpa [secondFace, firstFace] using hx0
    have h0 := congrArg (fun z : Coord n => z 0) h
    simp at h0
    have hs1 : s = 1 := by nlinarith [hs.1, hs.2]
    subst hs1
    exact hne (by simpa using h)
  collar d hd hsize hw := by
    obtain ⟨-, ha, hq⟩ := hd
    have hw' : d.1.2 + d.2 0 < 1 / 3 := by simpa [secondFace, firstFace] using hw
    refine ⟨fun h => by simp [h] at hsize hw'; linarith, fun h => ?_⟩
    have h' : d.2 = (d.1.2 + d.2 0) • normalVector n := by
      have := h
      simp [faceProj, secondFace, firstFace, sub_eq_zero] at this
      exact this
    have h0 := congrArg (fun z : Coord n => z 0) h'
    simp at h0
    have hn : ‖d.2‖ = |d.1.2 + d.2 0| := by
      conv_lhs => rw [h', norm_smul, PiLp.norm_single]
      simp
    rw [hn] at hsize
    rcases abs_cases (d.1.2 + d.2 0) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hsize <;> linarith

/-- The linear coordinates are inverse to the model coordinates off the axis. -/
theorem rayCone_rayConeInv {d : ModelPoint n} (hz : d.2 ≠ 0) (hden : 0 < d.1.2 + ‖d.2‖) :
    rayCone (rayConeInv d) = d := by
  have hn : ‖(rayConeInv d).2‖ = d.1.2 + ‖d.2‖ := by
    rw [rayConeInv, norm_smul, NormedSpace.norm_normalize hz, mul_one,
      Real.norm_of_nonneg hden.le]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · show (1 - ‖d.2‖ / (d.1.2 + ‖d.2‖)) * ‖(rayConeInv d).2‖ = d.1.2
    rw [hn]
    field_simp
    ring
  · show (‖d.2‖ / (d.1.2 + ‖d.2‖)) • ((d.1.2 + ‖d.2‖) • NormedSpace.normalize d.2) = d.2
    rw [smul_smul, div_mul_cancel₀ _ hden.ne', NormedSpace.norm_smul_normalize]

/-- The size of a point of the cone off the axis is positive. -/
theorem size_pos {d : ModelPoint n} (hd : d ∈ rayConeOff B) : 0 < d.1.2 + ‖d.2‖ :=
  add_pos_of_nonneg_of_pos hd.1.2.1 (norm_pos_iff.2 hd.2)

/-- The linear coordinates of normalised model points are smooth. -/
theorem contDiffAt_rayUnit {c : ModelPoint n} (hu : c.2 ≠ 0) : ContDiffAt ℝ ∞ (rayUnit (n := n)) c :=
  (contDiffAt_rayCone (by simpa [unitDirection] using hu)).comp c (contDiffAt_unitDirection hu)

variable {ε : ℝ}

/-- The model coordinates map the cone off the axis into the model domain. -/
theorem rayConeInv_mem_of_one_lt (hε : 1 < ε) {d : ModelPoint n} (hd : d ∈ rayConeOff B) :
    rayConeInv d ∈ modelSet B ε :=
  rayConeInv_mem hd.1 hd.2 (lt_of_le_of_lt ((div_le_one (size_pos hd)).2 (by
    linarith [hd.1.2.1])) hε)

/-- They map the interior into the interior. -/
theorem rayConeInv_mem_interior (hε : 1 < ε) {d : ModelPoint n}
    (hd : d ∈ interior (rayConeOff B)) : rayConeInv d ∈ interior (modelSet B ε) := by
  have hdm := interior_subset hd
  have hden := size_pos hdm
  have hopen : IsOpen {c : ModelPoint n | 0 < c.1.2 ∧ c.2 ≠ 0} :=
    (isOpen_lt continuous_const continuous_fst.snd).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hc : rayConeInv d ∈ {c : ModelPoint n | 0 < c.1.2 ∧ c.2 ≠ 0} :=
    ⟨div_pos (norm_pos_iff.2 hdm.2) hden, smul_ne_zero hden.ne' (by simpa using hdm.2)⟩
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (inter_mem (hopen.mem_nhds hc)
    ((contDiffAt_rayCone hc.2).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by rw [rayCone_rayConeInv hdm.2 hden]; exact hd)))) fun c hc' => ?_
  rw [← rayConeInv_rayCone hc'.1.1 hc'.1.2]
  exact rayConeInv_mem_of_one_lt hε (interior_subset hc'.2 : rayCone c ∈ rayConeOff B)

/-- The normalised linear coordinates map the model domain into the band. -/
theorem rayUnit_mem {c : ModelPoint n} (hc : c ∈ modelSet B ε) : rayUnit c ∈ rayBand B := by
  have hu := unitDirection_mem hc
  have hsz : (rayUnit c).1.2 + ‖(rayUnit c).2‖ = 1 := by
    simp [rayUnit, rayCone, unitDirection, norm_smul, abs_of_nonneg hc.2.1,
      NormedSpace.norm_normalize hc.2.2.2.2.1]
  exact ⟨rayCone_mem hu, by rw [hsz]; norm_num, by rw [hsz]; norm_num⟩

/-- They map the interior into the interior. -/
theorem rayUnit_mem_interior (hBr : B ⊆ range (𝓡∂ (n + 1))) {c : ModelPoint n}
    (hc : c ∈ interior (modelSet B ε)) : rayUnit c ∈ interior (rayBand B) := by
  have hband := rayUnit_mem (interior_subset hc)
  have hu := unitDirection_mem_interior hBr hc
  obtain ⟨-, hκ, -, -, hne, -⟩ := (mem_interior_modelSet_iff hBr).1 hu
  have hz : (rayUnit c).2 ≠ 0 := smul_ne_zero hκ.ne' hne
  have hden : 0 < (rayUnit c).1.2 + ‖(rayUnit c).2‖ :=
    add_pos_of_nonneg_of_pos hband.1.2.1 (norm_pos_iff.2 hz)
  have hopen : IsOpen ({d : ModelPoint n | d.2 ≠ 0 ∧ 0 < d.1.2 + ‖d.2‖} ∩
      {d : ModelPoint n | 3 / 4 < d.1.2 + ‖d.2‖ ∧ d.1.2 + ‖d.2‖ < 5 / 4}) :=
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.snd.add continuous_snd.norm))).inter
        isOpen_sizeBand
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (inter_mem (hopen.mem_nhds ⟨⟨hz, hden⟩, hband.2⟩)
    ((contDiffAt_rayConeInv hz hden.ne').continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (show rayConeInv (rayUnit c) ∈ interior (modelSet B ε) by
        rw [rayUnit, rayConeInv_rayCone hκ hne]; exact hu)))) fun d hd => ?_
  refine ⟨?_, hd.1.2⟩
  rw [← rayCone_rayConeInv hd.1.1.1 hd.1.1.2]
  exact rayCone_mem (interior_subset hd.2 : rayConeInv d ∈ modelSet B ε)

variable {ℓ : ModelPoint n →L[ℝ] ℝ} {k p : ModelPoint n} {q : ℕ}

/-- A homogeneous form is the pull-back of its form in the linear coordinates off `κ = 0`. -/
theorem pullForm_rayUnit_rayConeInv (α : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ)
    {c : ModelPoint n} (hκ : 0 < c.1.2) (hu : c.2 ≠ 0) :
    pullForm rayUnit (pullForm rayConeInv α) c = pullForm unitDirection α c := by
  have hne : (unitDirection c).2 ≠ 0 := by simpa [unitDirection] using hu
  have hz : (rayUnit c).2 ≠ 0 := smul_ne_zero hκ.ne' hne
  rw [pullForm_comp α ((contDiffAt_rayConeInv hz (by
      simp [rayUnit, rayCone, unitDirection, norm_smul, abs_of_nonneg hκ.le,
        NormedSpace.norm_normalize hu])).differentiableAt
        (by simp)) ((contDiffAt_rayUnit hu).differentiableAt (by simp))]
  refine pullForm_congr α ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst.snd).mem_nhds hκ,
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hu] with d hd hd'
  exact rayConeInv_rayCone hd (by simpa [unitDirection] using hd')

/-- **A primitive corrected on a face.** -/
theorem IsFaceData.exists_modelPrimitive_face (h : IsFaceData B ℓ k p) (hB : Convex ℝ B)
    (hi : (interior B).Nonempty) (hBr : B ⊆ range (𝓡∂ (n + 1))) (hε : 1 < ε)
    (hface : ∀ c ∈ modelSet B ε, ℓ (rayUnit c) = 0 → 0 < c.1.2)
    {G : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {β₁ : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (modelSet B ε)) (hβ : ContDiffOn ℝ ∞ β₁ (modelSet B ε))
    (hβh : ∀ c ∈ modelSet B ε, β₁ c = pullForm unitDirection β₁ c)
    (hβd : ∀ c ∈ interior (modelSet B ε), extDeriv β₁ c = G c)
    (hG0 : ∀ x ∈ rayConeOff B, ℓ x = 0 → ∀ v : Fin (q + 1) → ModelPoint n,
      (∀ i, ℓ (v i) = 0) → pullForm rayConeInv G x v = 0) :
    ∃ β : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ β (modelSet B ε) ∧
      (∀ c ∈ interior (modelSet B ε), extDeriv β c = G c) ∧
      ∀ c ∈ modelSet B ε, ℓ (rayUnit c) = 0 → ∀ v : Fin q → ModelPoint n,
        (∀ i, ℓ (fderiv ℝ rayUnit c (v i)) = 0) → β c v = 0 := by
  have hsmooth : ∀ {r : ℕ} {H : ModelPoint n → ModelPoint n [⋀^Fin r]→L[ℝ] ℝ},
      ContDiffOn ℝ ∞ H (modelSet B ε) →
        ContDiffOn ℝ ∞ (pullForm rayConeInv H) (rayConeOff B) := fun hH d hd =>
    contDiffWithinAt_pullForm (contDiffAt_rayConeInv hd.2 (size_pos hd).ne')
      (hH _ (rayConeInv_mem_of_one_lt hε hd)) fun e he => rayConeInv_mem_of_one_lt hε he
  have hd : ∀ d ∈ interior (rayConeOff B),
      extDeriv (pullForm rayConeInv β₁) d = pullForm rayConeInv G d := fun d hd' => by
    have hm := rayConeInv_mem_interior hε hd'
    rw [BVBFV.extDeriv_pullForm (contDiffAt_rayConeInv (interior_subset hd').2
      (size_pos (interior_subset hd')).ne') ((hβ.differentiableOn (by simp)).differentiableAt
        (mem_interior_iff_mem_nhds.1 hm)), pullForm_congr_form _ (hβd _ hm)]
  have hval : ∀ c ∈ modelSet B ε, ℓ (rayUnit c) = 0 →
      β₁ c = pullForm rayUnit (pullForm rayConeInv β₁) c := fun c hc hc0 => by
    rw [pullForm_rayUnit_rayConeInv β₁ (hface c hc hc0) hc.2.2.2.2.1]
    exact hβh c hc
  cases q with
  | zero =>
    set a := pullForm rayConeInv β₁ p ![]
    refine ⟨fun c => β₁ c - ContinuousAlternatingMap.constOfIsEmpty ℝ (ModelPoint n) (Fin 0) a,
      hβ.sub contDiffOn_const, fun c hc => ?_, fun c hc hc0 v _ => ?_⟩
    · rw [← hβd c hc, extDeriv, extDeriv, fderiv_sub_const]
    · have hx := h.apply_eq_const_on_face hB hi (hsmooth hβ) (hsmooth hG) hd hG0 (rayUnit_mem hc)
        hc0
      show β₁ c v - ContinuousAlternatingMap.constOfIsEmpty ℝ (ModelPoint n) (Fin 0) a v = 0
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply, sub_eq_zero, hval c hc hc0]
      show pullForm rayConeInv β₁ (rayUnit c) _ = a
      rw [hx]
      exact congrArg _ (Subsingleton.elim _ _)
  | succ q =>
    obtain ⟨D, hD, hDd, hD0⟩ := h.exists_facePrimitive hB hi (hsmooth hβ) (hsmooth hG) hd hG0
    have hDs : ContDiffOn ℝ ∞ (pullForm rayUnit D) (modelSet B ε) := fun c hc =>
      contDiffWithinAt_pullForm (contDiffAt_rayUnit hc.2.2.2.2.1) (hD _ (rayUnit_mem hc))
        fun e he => rayUnit_mem he
    refine ⟨β₁ - pullForm rayUnit D, hβ.sub hDs, fun c hc => ?_, fun c hc hc0 v hv => ?_⟩
    · have hm := rayUnit_mem_interior hBr hc
      rw [sub_eq_add_neg β₁, ← neg_one_smul ℝ (pullForm rayUnit D),
        extDeriv_add ((hβ.differentiableOn (by simp)).differentiableAt
            (mem_interior_iff_mem_nhds.1 hc))
          (((hDs.differentiableOn (by simp)).differentiableAt
            (mem_interior_iff_mem_nhds.1 hc)).const_smul _), extDeriv_smul, hβd c hc,
        BVBFV.extDeriv_pullForm (contDiffAt_rayUnit (interior_subset hc).2.2.2.2.1)
          ((hD.differentiableOn (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hm)),
        pullForm_congr_form _ (H' := fun _ => 0) (hDd _ hm)]
      ext v
      simp [pullForm]
    · show β₁ c v - D (rayUnit c) (fun i => fderiv ℝ rayUnit c (v i)) = 0
      rw [hval c hc hc0, hD0 _ (rayUnit_mem hc) hc0 _ hv]
      exact sub_self _

end FieldTheoryResults.BV
