/-
The homeomorphisms of the model with two holes read in the standard pair of pants.
-/
import Canon.BordismPresentation.GenusZero.Proofs.PairNode
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.PantsEmbedding
import Canon.Lemmas.Topology.IsotopyClassesConj

/-!
# The model with two holes and the standard pair of pants

The radial node map carries the standard pair of pants onto the model with two holes and is the
identity near the holes.  Conjugated by it, the half twist of the model is the half twist of the
pair of pants and the twist of a hole is the full turn in its collar, and a chart of a pair of
pants followed by a homeomorphism of the model read in this way is a chart again.

## Main definitions

* `BordismPresentation.Markings.pantsConj`: the conjugation.

## Main results

* `BordismPresentation.Markings.pantsConj_adjacentTwist`, `pantsConj_holeTwist`
* `BordismPresentation.Markings.isPieceChart_comp_pantsConj`
-/

open scoped Manifold ContDiff
open Metric Set
open Surface hiding holeCentre
open BordismPresentation.GenusZero

noncomputable section

namespace BordismPresentation.Markings

/-- The centres of the model with two holes are those of the standard pair of pants. -/
theorem holeCentres_two : holeCentres 2 = Planar.pantsHoles := by
  ext a
  rw [mem_holeCentres]
  simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> norm_num [holeCentre]
  · rintro (rfl | rfl)
    exacts [⟨0, by norm_num, by norm_num [holeCentre]⟩, ⟨1, by norm_num, by norm_num [holeCentre]⟩]

/-- The centre of a hole of the model with two holes has norm one. -/
theorem norm_holeCentre_two {i : ℕ} (hi : i < 2) : ‖holeCentre 2 i‖ = 1 := by
  interval_cases i <;> norm_num [holeCentre]

/-- Near a hole the radial node map is the identity, and only there does it come near the hole. -/
theorem radialMap_near_hole {c z : ℂ} (hc : ‖c‖ = 1) :
    (‖z - c‖ ≤ 3 / 5 → radialMap z = z) ∧ (‖radialMap z - c‖ ≤ 3 / 5 → radialMap z = z) := by
  have h : ∀ w : ℂ, ‖w - c‖ ≤ 3 / 5 → radialMap w = w := fun w hw => by
    refine radialMap_of_le ?_
    have := norm_le_norm_sub_add w c
    linarith
  exact ⟨h z, fun hz => radialMap.injective (h _ hz)⟩

/-- The radial node map takes radius `2` to `7/4` and less to less. -/
theorem norm_radialMap_cases (z : ℂ) :
    (‖z‖ < 2 → ‖radialMap z‖ < 7 / 4) ∧ (‖z‖ = 2 → ‖radialMap z‖ = 7 / 4) ∧
      (2 < ‖z‖ → 7 / 4 < ‖radialMap z‖) := by
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · rcases le_total ‖z‖ (8 / 5) with h | h
    · rw [radialMap_of_le h]
      linarith
    have hm := FusionWitness.stretchFactor_mul_of_mem (r₁ := 64 / 35) (s := 2)
      (by norm_num : (0 : ℝ) < 8 / 5) (by norm_num) h hz.le
    rw [radialMap_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_pos (by norm_num) (FusionWitness.stretchFactor_pos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) _)).le, mul_assoc, hm]
    ring_nf
    linarith
  all_goals
    rw [radialMap_of_ge (by linarith), norm_mul]
    norm_num
    linarith

/-- The radial node map carries the closed and the open pair of pants to the closed and open
model. -/
theorem radialMap_mem_iff (z : ℂ) :
    (radialMap z ∈ modelDisc 2 ↔ z ∈ Planar.holedDisc 2 Planar.pantsHoles) ∧
      (radialMap z ∈ modelRegion 2 ↔ z ∈ Planar.openHoledDisc 2 Planar.pantsHoles) := by
  obtain ⟨hlt, heq, hgt⟩ := norm_radialMap_cases z
  have hle : ‖radialMap z‖ ≤ 7 / 4 ↔ ‖z‖ ≤ 2 := by
    rcases lt_trichotomy ‖z‖ 2 with h | h | h
    · exact iff_of_true (hlt h).le h.le
    · exact iff_of_true (heq h).le h.le
    · exact iff_of_false (hgt h).not_ge h.not_ge
  have hlt' : ‖radialMap z‖ < 7 / 4 ↔ ‖z‖ < 2 := by
    rcases lt_trichotomy ‖z‖ 2 with h | h | h
    · exact iff_of_true (hlt h) h
    · exact iff_of_false (heq h).not_lt h.not_lt
    · exact iff_of_false (hgt h).le.not_gt h.le.not_gt
  have hhole : ∀ c ∈ Planar.pantsHoles, (‖radialMap z - c‖ < 1 / 2 ↔ ‖z - c‖ < 1 / 2) ∧
      (‖radialMap z - c‖ ≤ 1 / 2 ↔ ‖z - c‖ ≤ 1 / 2) := fun c hc => by
    have hc1 : ‖c‖ = 1 := by
      simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp
    obtain ⟨h1, h2⟩ := radialMap_near_hole (z := z) hc1
    constructor <;> constructor <;> intro h
    · rwa [h2 (by linarith)] at h
    · rwa [h1 (by linarith)]
    · rwa [h2 (by linarith)] at h
    · rwa [h1 (by linarith)]
  simp only [modelDisc, modelRegion, holeCentres_two, Planar.holedDisc, Planar.openHoledDisc,
    nodeRadius_two, Set.mem_sdiff, mem_iUnion, mem_closedBall, mem_ball, dist_eq_norm, sub_zero,
    exists_prop, not_exists, not_and, hle, hlt']
  exact ⟨and_congr_right fun _ => forall₂_congr fun c hc => not_congr (hhole c hc).1,
    and_congr_right fun _ => forall₂_congr fun c hc => not_congr (hhole c hc).2⟩

/-- Conjugation by the radial node map, from the model with two holes to the pair of pants. -/
def pantsConj : (ℂ ≃ₜ ℂ) →* (ℂ ≃ₜ ℂ) :=
  (MulAut.conj (radialMap⁻¹ : ℂ ≃ₜ ℂ)).toMonoidHom

/-- The conjugate applied to a point. -/
theorem pantsConj_apply (g : ℂ ≃ₜ ℂ) (z : ℂ) :
    pantsConj g z = radialMap.symm (g (radialMap z)) := by
  simp [pantsConj, Homeomorph.inv_def]

/-- The half twist of the model is the half twist of the pair of pants. -/
theorem pantsConj_adjacentTwist : pantsConj (adjacentTwist 2 0) = Planar.halfTwistHomeo := by
  ext z
  have h0 : nodeCentre 2 0 2 = 0 := nodeCentre_self 2
  have h := adjacentTwist_eq (k := 2) (i := 0) z
  rw [h0, zero_add, zero_add] at h
  rw [pantsConj_apply, h, radialMap.symm_apply_apply]
  rfl

/-- The twist of a hole of the model is the turn of the collar of the hole. -/
theorem pantsConj_holeTwist {j : ℕ} (hj : j < 2) :
    pantsConj (holeTwist 2 j) =
      Planar.turnHomeo (holeCentre 2 j) (2 * Real.pi) (1 / 2) (3 / 5) := by
  ext z
  rw [pantsConj_apply, radialMap.symm_apply_eq]
  show Planar.turn _ _ _ _ _ = radialMap (Planar.turn _ _ _ _ _)
  obtain ⟨h1, -⟩ := radialMap_near_hole (z := z) (norm_holeCentre_two hj)
  by_cases hz : ‖z - holeCentre 2 j‖ ≤ 3 / 5
  · rw [h1 hz, (radialMap_near_hole (norm_holeCentre_two hj)).1
      (by rw [Planar.norm_turn_sub]; exact hz)]
  · have hz' : ¬ ‖radialMap z - holeCentre 2 j‖ ≤ 3 / 5 := fun h =>
      hz (by rwa [(radialMap_near_hole (norm_holeCentre_two hj)).2 h] at h)
    rw [Planar.turn_of_ge (by norm_num) (not_le.1 hz').le,
      Planar.turn_of_ge (by norm_num) (not_le.1 hz).le]

/-- An isotopy of the model which fixes everything off its open part becomes an isotopy of the pair
of pants which does. -/
theorem isotopicThrough_pantsConj {g : ℂ ≃ₜ ℂ}
    (hg : Homeomorph.IsotopicThrough (Homeomorph.fixing (modelRegion 2)ᶜ) g 1) :
    Homeomorph.IsotopicThrough
      (Homeomorph.fixing (Planar.openHoledDisc 2 Planar.pantsHoles)ᶜ) (pantsConj g) 1 := by
  have := hg.conj_of_forall (radialMap⁻¹ : ℂ ≃ₜ ℂ)
    (G' := Homeomorph.fixing (Planar.openHoledDisc 2 Planar.pantsHoles)ᶜ) fun k hk z hz => by
      show radialMap.symm (k (radialMap z)) = z
      rw [hk _ fun h => hz ((radialMap_mem_iff z).2.1 h), radialMap.symm_apply_apply]
  simpa [pantsConj] using this

variable {g : ℂ ≃ₜ ℂ}

/-- A conjugate keeps the closed and the open pair of pants. -/
theorem pantsConj_mem_iff (hg : IsModelHomeo 2 g) (z : ℂ) :
    (pantsConj g z ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
      z ∈ Planar.holedDisc 2 Planar.pantsHoles) ∧
    (pantsConj g z ∈ Planar.openHoledDisc 2 Planar.pantsHoles ↔
      z ∈ Planar.openHoledDisc 2 Planar.pantsHoles) := by
  rw [← (radialMap_mem_iff (pantsConj g z)).1, ← (radialMap_mem_iff (pantsConj g z)).2,
    pantsConj_apply, radialMap.apply_symm_apply, hg.mem_modelDisc_iff, hg.mem_modelRegion_iff,
    (radialMap_mem_iff z).1, (radialMap_mem_iff z).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A conjugate fixes the outside of the pair of pants. -/
theorem pantsConj_of_ge (hg : IsModelHomeo 2 g) {z : ℂ} (hz : 2 ≤ ‖z‖) : pantsConj g z = z := by
  rw [pantsConj_apply, hg.fixed, radialMap.symm_apply_apply]
  rw [radialMap_of_ge hz, nodeRadius_two, norm_mul]
  norm_num
  linarith

/-- A conjugate translates each hole onto a hole. -/
theorem exists_pantsConj_translate (hg : IsModelHomeo 2 g) :
    ∃ π : Equiv.Perm (Fin 2), ∀ (i : Fin 2) z, ‖z - holeCentre 2 i‖ ≤ 1 / 2 →
      pantsConj g z = z + (holeCentre 2 (π i) - holeCentre 2 i) := by
  obtain ⟨π, hπ⟩ := hg.translate
  refine ⟨π, fun i z hz => ?_⟩
  rw [pantsConj_apply, (radialMap_near_hole (norm_holeCentre_two i.2)).1 (by linarith), hπ i z hz,
    radialMap.symm_apply_eq]
  refine ((radialMap_near_hole (norm_holeCentre_two (π i).2)).1 ?_).symm
  rw [show z + (holeCentre 2 (π i) - holeCentre 2 i) - holeCentre 2 (π i) =
    z - holeCentre 2 i by ring]
  linarith

/-- Each hole of the standard pair of pants is one of the model's. -/
theorem exists_fin_holeCentre {c : ℂ} (hc : c = -1 ∨ c = 1) : ∃ i : Fin 2, holeCentre 2 i = c := by
  obtain ⟨i, hi, h⟩ := mem_holeCentres.1
    (holeCentres_two.symm ▸ show c ∈ Planar.pantsHoles by simpa [Planar.pantsHoles] using hc)
  exact ⟨⟨i, hi⟩, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S} {φ : ℂ → S}

/-- A chart of a pair of pants after a symmetry of the standard pair of pants is a chart of the
same pair of pants. -/
theorem isPieceChart_comp_symmetry (hφ : IsPieceChart X D V 2 Planar.pantsHoles φ) {ρ : ℂ → ℂ}
    (hc : ContinuousOn ρ (Planar.holedDisc 2 Planar.pantsHoles))
    (hb : BijOn ρ (Planar.holedDisc 2 Planar.pantsHoles) (Planar.holedDisc 2 Planar.pantsHoles))
    (hbo : BijOn ρ (Planar.openHoledDisc 2 Planar.pantsHoles)
      (Planar.openHoledDisc 2 Planar.pantsHoles))
    (ho : ∀ z ∈ Planar.openHoledDisc 2 Planar.pantsHoles, IsOrientationPreservingAt ρ z)
    (hC : ∀ C ∈ Planar.circles 2 Planar.pantsHoles,
      ρ '' C ∈ Planar.circles 2 Planar.pantsHoles)
    (hv : MapsTo ρ (Planar.vertices 2 Planar.pantsHoles) (Planar.vertices 2 Planar.pantsHoles)) :
    IsPieceChart X D V 2 Planar.pantsHoles (φ ∘ ρ) ∧
      (φ ∘ ρ) '' Planar.openHoledDisc 2 Planar.pantsHoles =
        φ '' Planar.openHoledDisc 2 Planar.pantsHoles := by
  obtain ⟨hφc, hφi, hφU, hφo, hφC, hφv⟩ := hφ
  have he : (φ ∘ ρ) '' Planar.openHoledDisc 2 Planar.pantsHoles =
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles := by rw [image_comp, hbo.image_eq]
  refine ⟨⟨hφc.comp hc hb.mapsTo, hφi.comp hbo.injOn hbo.mapsTo, he.symm ▸ hφU,
    fun z hz => (hφo _ (hbo.mapsTo hz)).comp_right (ho z hz), fun C hCm => ⟨?_, ?_⟩,
    hφv.comp hv⟩, he⟩
  · exact (hφC _ (hC C hCm)).1.comp
      (hb.injOn.mono fun z hz => mem_pants_iff.2 (Or.inr ⟨C, hCm, hz⟩)) (mapsTo_image ρ C)
  · rw [image_comp]
    exact (hφC _ (hC C hCm)).2

/-- A chart of a pair of pants after a conjugate is a chart of the same pair of pants. -/
theorem isPieceChart_comp_pantsConj (hφ : IsPieceChart X D V 2 Planar.pantsHoles φ)
    (hg : IsModelHomeo 2 g) :
    IsPieceChart X D V 2 Planar.pantsHoles (φ ∘ pantsConj g) ∧
      (φ ∘ pantsConj g) '' Planar.openHoledDisc 2 Planar.pantsHoles =
        φ '' Planar.openHoledDisc 2 Planar.pantsHoles := by
  have hbij : ∀ {T : Set ℂ}, (∀ z, pantsConj g z ∈ T ↔ z ∈ T) → BijOn (pantsConj g) T T :=
    fun h => ⟨fun z hz => (h z).2 hz, (pantsConj g).injective.injOn, fun z hz =>
      ⟨(pantsConj g).symm z, (h _).1 (by rwa [(pantsConj g).apply_symm_apply]),
        (pantsConj g).apply_symm_apply z⟩⟩
  obtain ⟨π, hπ⟩ := exists_pantsConj_translate hg
  refine isPieceChart_comp_symmetry hφ (pantsConj g).continuous.continuousOn
    (hbij fun z => (pantsConj_mem_iff hg z).1) (hbij fun z => (pantsConj_mem_iff hg z).2)
    (fun z _ => isOrientationPreservingAt_of_eventuallyEq_id _ (p := 3) ?_ z) (fun C hC => ?_)
    (fun v hv => ?_)
  · filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds
      (show (2 : ℝ) < ‖(3 : ℂ)‖ by norm_num)] with w hw
    exact pantsConj_of_ge hg hw.le
  · obtain rfl | ⟨c, hc, rfl⟩ : C = sphere 0 2 ∨
        ∃ c, (c = -1 ∨ c = 1) ∧ C = sphere c (1 / 2) := by
      rcases mem_pantsCircles.1 hC with h | h | h
      exacts [Or.inl h, Or.inr ⟨_, Or.inl rfl, h⟩, Or.inr ⟨_, Or.inr rfl, h⟩]
    · exact ((image_congr fun z hz =>
        pantsConj_of_ge hg (mem_sphere_zero_iff_norm.1 hz).ge).trans (image_id' _)).symm ▸ hC
    · obtain ⟨i, rfl⟩ := exists_fin_holeCentre hc
      have he : pantsConj g '' sphere (holeCentre 2 i) (1 / 2) =
          sphere (holeCentre 2 (π i)) (1 / 2) := by
        rw [image_congr fun z hz => hπ i z (mem_sphere_iff_norm.1 hz).le]
        ext w
        simp only [image_add_right, mem_preimage, mem_sphere, dist_eq_norm]
        rw [show w + -(holeCentre 2 (π i) - holeCentre 2 i) - holeCentre 2 i =
          w - holeCentre 2 (π i) by ring]
      rw [he]
      refine mem_insert_of_mem _ (mem_image_of_mem _ ?_)
      exact holeCentres_two ▸ mem_holeCentres.2 ⟨(π i : ℕ), (π i).2, rfl⟩
  · rcases hv with rfl | ⟨c, hc, rfl⟩
    · exact Or.inl (pantsConj_of_ge hg (by simp))
    · obtain ⟨i, rfl⟩ := exists_fin_holeCentre (by simpa [Planar.pantsHoles] using hc)
      refine Or.inr ⟨holeCentre 2 (π i),
        holeCentres_two ▸ mem_holeCentres.2 ⟨(π i : ℕ), (π i).2, rfl⟩, ?_⟩
      show _ = pantsConj g (holeCentre 2 i - Complex.I / 2)
      rw [hπ i _ (by simp)]
      ring

end BordismPresentation.Markings
