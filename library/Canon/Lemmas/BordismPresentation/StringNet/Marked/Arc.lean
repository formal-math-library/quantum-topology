import Canon.Lemmas.BordismPresentation.StringNet.Marked.Faces
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.FaceStar

/-!
# The edge from a marked point in its face

The straight path from the first corner of a face to its centre misses the thin bands round the
edges and enters the shrunk polygon at its first corner.

## Main results

* `BordismPresentation.StringNets.faceDisc_smul_squareCentre`: the path in the shrunk polygon.
* `BordismPresentation.StringNets.markedArc_notMem_bandDisc`: it misses the bands.
* `BordismPresentation.StringNets.markedArc_notMem_faceDisc`: its part outside the polygons.
* `BordismPresentation.StringNets.eq_zero_of_faceDisc_eq`: it meets the rim at the corner.
-/

namespace BordismPresentation.StringNets

open CategoryTheory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) {Φ : Set F}
  {η : ℝ}

/-- The first side of a face starts at the corner `0` of the square. -/
theorem sideStart_base (f : F) : sideStart base (base.1 f) = 0 := by
  have h := (sideStart_get (base := base) (f := f) (d := base.1 f) ⟨0, length_walk_pos f⟩
    (by simp [_root_.StringNet.walk, List.getElem_iterate])).1
  simpa using h

/-- The path starts at the marked point. -/
theorem markedArc_zero (f : Φ) : markedArc Δ f 0 = Δ.point (M.vert (base.1 f)) := by
  have h := cell_side Δ (base.1 f) (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [base.2, sideStart_base, mul_zero, add_zero, Δ.arc_zero] at h
  rw [markedArc, zero_smul, ← h]
  congr 1
  simp [rim, Complex.ext_iff]

/-- The path in the coordinates of the shrunk polygon. -/
theorem faceDisc_smul_squareCentre (f : Φ) (η s : ℝ) :
    faceDisc Δ η f (s • squareCentre) = markedArc Δ f (2 * η + (1 - 2 * η) * s) := by
  rw [faceDisc, Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, markedArc]
  congr 1
  module

/-- Near its start the path is a ray through the first corner. -/
theorem markedArc_eq_edgeKite (f : Φ) {v : ℝ} (hv : 0 ≤ v) :
    markedArc Δ f (2 * v) = edgeKite Δ (base.1 f) ⟨v, v⟩ := by
  have h := faceDisc_smul_squareCentre Δ f v 0
  rw [mul_zero, add_zero, zero_smul] at h
  rw [edgeKite_eq_faceDisc Δ _ hv, base.2, ← h, sideLinePoint, sideStart_base]
  congr 1
  simp [rim, Complex.ext_iff]

/-- The path misses the bands. -/
theorem markedArc_notMem_bandDisc (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (f : Φ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (1 / 2)) (d : D) : markedArc Δ f t ∉ bandDisc Δ η d '' unitSquare := by
  rintro ⟨w, hw, e⟩
  have h0 : 0 ≤ t / 2 := div_nonneg ht.1 zero_le_two
  have h := markedArc_eq_edgeKite Δ f h0
  rw [mul_div_cancel₀ t two_ne_zero] at h
  exact edgeKite_ray_ne Δ (d := base.1 f) ⟨h0, by linarith [ht.2]⟩ (.inl rfl)
    (bandAffine_mem hη hw) ((abs_bandAffine_im_le hη.1.le hw).trans_lt hη.2) (h.symm.trans e.symm)

theorem smul_squareCentre_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 2) :
    s • squareCentre ∈ openUnitSquare := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hs.1, hs.2]

/-- A point of the path in a shrunk polygon lies on its diagonal. -/
theorem eq_smul_of_faceDisc_eq (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {f : Φ} {g : F} {w : ℂ}
    (hw : w ∈ unitSquare) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (e : faceDisc Δ η g w = markedArc Δ f t) :
    g = f ∧ w = ((t - 2 * η) / (1 - 2 * η)) • squareCentre := by
  have hm := homothety_mem_openUnitSquare (r := 1 - 2 * η)
    ⟨by linarith [hη.2], by linarith [hη.1]⟩ hw
  rcases ht.1.eq_or_lt with rfl | h0
  · refine absurd (.inl ?_) (Δ.cell_notMem g _ hm)
    exact ⟨_, (markedArc_zero Δ f).symm.trans e.symm⟩
  have hm' := smul_squareCentre_mem (s := t) ⟨h0, by linarith [ht.2]⟩
  obtain rfl : g = f := by
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ hm _ hm' e
  refine ⟨rfl, ?_⟩
  have h1 : 1 - 2 * η ≠ 0 := by linarith [hη.2]
  have e' := Δ.cell_injOn _ hm hm' e
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at e'
  refine smul_right_injective ℂ h1 ?_
  simp only [smul_smul, mul_div_cancel₀ _ h1]
  simp only [Complex.real_smul] at e' ⊢
  push_cast at e' ⊢
  linear_combination e'

/-- The path meets the rims of the shrunk polygons in the first corner of its face. -/
theorem eq_zero_of_faceDisc_eq (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {f : Φ} {g : F} {z : ℂ}
    (hz : z ∈ frontier unitSquare) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (e : faceDisc Δ η g z = markedArc Δ f t) : g = f ∧ z = 0 := by
  have hzm := frontier_unitSquare_subset hz
  obtain ⟨rfl, rfl⟩ := eq_smul_of_faceDisc_eq Δ hη hzm.1 ht e
  refine ⟨rfl, ?_⟩
  have hs1 : (t - 2 * η) / (1 - 2 * η) ≤ 1 :=
    (div_le_one (by linarith [hη.2])).2 (by linarith [ht.2])
  rcases lt_or_ge 0 ((t - 2 * η) / (1 - 2 * η)) with h | h
  · exact absurd (smul_squareCentre_mem ⟨h, by linarith⟩) hzm.2
  · have h' : 0 ≤ (t - 2 * η) / (1 - 2 * η) * (1 / 2) := by
      simpa only [Complex.smul_re, smul_eq_mul] using hzm.1.1.1
    rw [le_antisymm h (by linarith), zero_smul]

/-- Up to the rim of the shrunk polygon the path is outside all of them. -/
theorem markedArc_notMem_faceDisc (hη : η < 1 / 2) (f : Φ) {t : ℝ} (ht : t ∈ Ico 0 (2 * η))
    (g : F) : markedArc Δ f t ∉ faceDisc Δ η g '' unitSquare := by
  rintro ⟨w, hw, e⟩
  obtain ⟨-, rfl⟩ := eq_smul_of_faceDisc_eq Δ ⟨by linarith [ht.1, ht.2], hη⟩ hw
    ⟨ht.1, by linarith [ht.2]⟩ e
  have h1 : 0 ≤ (t - 2 * η) / (1 - 2 * η) * (1 / 2) := by
    simpa only [Complex.smul_re, smul_eq_mul] using hw.1.1
  linarith [div_neg_of_neg_of_pos (by linarith [ht.2] : t - 2 * η < 0)
    (by linarith : 0 < 1 - 2 * η)]

/-- Beyond the rim it is inside the shrunk polygon of its face. -/
theorem markedArc_mem_faceDisc (hη : η < 1 / 2) (f : Φ) {t : ℝ} (ht : t ∈ Ioc (2 * η) 1) :
    markedArc Δ f t ∈ faceDisc Δ η f '' openUnitSquare := by
  have h1 : 0 < 1 - 2 * η := by linarith
  refine ⟨((t - 2 * η) / (1 - 2 * η)) • squareCentre, smul_squareCentre_mem
    ⟨div_pos (by linarith [ht.1]) h1, ?_⟩, ?_⟩
  · linarith [(div_le_one h1).2 (by linarith [ht.2] : t - 2 * η ≤ 1 - 2 * η)]
  · rw [faceDisc_smul_squareCentre, mul_div_cancel₀ _ h1.ne', add_sub_cancel]

end BordismPresentation.StringNets
