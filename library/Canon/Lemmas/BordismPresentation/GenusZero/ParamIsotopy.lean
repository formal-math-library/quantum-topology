/-
Isotopies of the model give isotopies of markings in a parametrisation.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Isotopies of the model in a parametrised surface

A homeomorphism of the plane fixed off the open model, read in a parametrisation, is a
homeomorphism of the surface fixed on the boundary, and isotopies go to isotopies.  So the
markings of one bracketing in two parametrisations which differ by isotopic homeomorphisms of
the model have one class.

## Main results

* `BordismPresentation.GenusZero.exists_isotopicToOne_of_isotopicThrough`.
* `BordismPresentation.GenusZero.toClass_eq_of_modelIsotopic`.
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k : ℕ}

/-- A homeomorphism fixed off the open model keeps the closed model. -/
theorem mem_modelDisc_iff_of_mem_fixing {g : ℂ ≃ₜ ℂ}
    (hg : g ∈ Homeomorph.fixing (modelRegion k)ᶜ) (z : ℂ) :
    z ∈ modelDisc k ↔ g z ∈ modelDisc k := by
  by_cases hz : z ∈ modelRegion k
  · refine iff_of_true (modelRegion_subset_modelDisc hz) (modelRegion_subset_modelDisc ?_)
    by_contra h
    exact h ((g.injective (hg _ h)).symm ▸ hz)
  · rw [hg z hz]

/-- A homeomorphism fixed off the open model, restricted to the closed model. -/
def discRestrict {g : ℂ ≃ₜ ℂ} (hg : g ∈ Homeomorph.fixing (modelRegion k)ᶜ) :
    modelDisc k ≃ₜ modelDisc k :=
  g.subtype (mem_modelDisc_iff_of_mem_fixing hg)

/-- The restriction to the closed model has the values of the homeomorphism. -/
theorem coe_discRestrict {g : ℂ ≃ₜ ℂ} (hg : g ∈ Homeomorph.fixing (modelRegion k)ᶜ)
    (z : modelDisc k) : (discRestrict hg z : ℂ) = g z :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Ψ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- An isotopy of the model fixed off its interior, read in a parametrisation, is an isotopy of
the surface fixing the boundary. -/
theorem exists_isotopicToOne_of_isotopicThrough (hΨ : IsParam X k Ψ) {u : ℂ ≃ₜ ℂ}
    (hu : Homeomorph.IsotopicThrough (Homeomorph.fixing (modelRegion k)ᶜ) u 1) :
    ∃ K : Homeomorph.fixing (I.boundary S),
      K ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)) ∧
        ∀ z ∈ modelDisc k, (K : S ≃ₜ S) (Ψ z) = Ψ (u z) := by
  obtain ⟨e, he⟩ := hΨ.exists_homeomorph
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hu
  choose l hl hlF using hF
  -- a stage, read on the surface
  let T : ∀ {g : ℂ ≃ₜ ℂ}, g ∈ Homeomorph.fixing (modelRegion k)ᶜ → (S ≃ₜ S) :=
    fun {g} hg => (e.symm.trans (discRestrict hg)).trans e
  have hTfix : ∀ {g : ℂ ≃ₜ ℂ} (hg : g ∈ Homeomorph.fixing (modelRegion k)ᶜ),
      T hg ∈ Homeomorph.fixing (I.boundary S) := by
    intro g hg x hx
    obtain ⟨z, hz, rfl⟩ : ∃ z : modelDisc k, (z : ℂ) ∈ ⋃₀ modelCircles k ∧ e z = x := by
      obtain ⟨w, hw, rfl⟩ : x ∈ Ψ '' ⋃₀ modelCircles k := hΨ.boundary_eq ▸ hx
      have hwd : w ∈ modelDisc k := by
        obtain ⟨C, hC | hC, hwC⟩ := hw
        · subst hC
          refine mem_modelDisc.2 ⟨(mem_sphere_zero_iff_norm.1 hwC).le, fun i hi => ?_⟩
          have h1 := norm_holeCentre_le (k := k) hi
          have h2 := norm_sub_norm_le w (holeCentre k i)
          rw [mem_sphere_zero_iff_norm.1 hwC] at h2
          have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          have h4 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          simp only [nodeRadius] at h2
          linarith
        · obtain ⟨c, hc, rfl⟩ := hC
          obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hc
          rw [mem_sphere, dist_eq_norm] at hwC
          refine mem_modelDisc.2 ⟨?_, fun j hj => ?_⟩
          · have h1 := norm_holeCentre_le (k := k) hi
            have h2 := norm_le_norm_add_norm_sub (holeCentre k i) w
            rw [norm_sub_rev, hwC] at h2
            have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            have h4 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              linarith
            simp only [nodeRadius]
            linarith
          · by_cases hij : j = i
            · rw [hij, hwC]
            · have h1 := two_le_norm_holeCentre_sub (k := k) hij
              have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k j) w (holeCentre k i)
              rw [norm_sub_rev (holeCentre k j) w, hwC] at h2
              linarith
      exact ⟨⟨w, hwd⟩, hw, he _⟩
    have hzr : (z : ℂ) ∉ modelRegion k := fun h => by
      obtain ⟨C, hC | hC, hzC⟩ := hz
      · subst hC
        exact absurd (mem_modelRegion.1 h).1 (not_lt.2 (mem_sphere_zero_iff_norm.1 hzC).ge)
      · obtain ⟨c, hc, rfl⟩ := hC
        obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hc
        rw [mem_sphere, dist_eq_norm] at hzC
        exact absurd ((mem_modelRegion.1 h).2 i hi) (not_lt.2 hzC.le)
    show e (discRestrict hg (e.symm (e z))) = e z
    rw [e.symm_apply_apply]
    exact congrArg e (Subtype.ext (hg _ hzr))
  refine ⟨⟨T hu.mem_left, hTfix _⟩, ?_, fun z hz => ?_⟩
  · refine Homeomorph.mem_isotopicToOne.2 (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => T (hl p.1) p.2, ?_⟩, fun x => ?_, fun x => ?_,
        fun t => ⟨T (hl t), hTfix _, fun _ => rfl⟩⟩)
    · refine e.continuous.comp (continuous_induced_rng.2 ?_)
      have hval : Continuous fun p : unitInterval × S => F (p.1, (e.symm p.2 : ℂ)) :=
        F.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd)))
      exact hval.congr fun p => (hlF p.1 _).symm
    · refine congrArg e (Subtype.ext ?_)
      exact (hlF 0 _).trans (h0 _)
    · show e (discRestrict (hl 1) (e.symm x)) = x
      conv_rhs => rw [← e.apply_symm_apply x]
      exact congrArg e (Subtype.ext ((hlF 1 _).trans (h1 _)))
  · show e (discRestrict hu.mem_left (e.symm (Ψ z))) = Ψ (u z)
    rw [show Ψ z = e ⟨z, hz⟩ from (he ⟨z, hz⟩).symm, e.symm_apply_apply, he, coe_discRestrict]

omit [FiniteDimensional ℝ E] in
/-- The markings of a bracketing in parametrisations composed with isotopic homeomorphisms of the
model have one class. -/
theorem toClass_eq_of_modelIsotopic {Φ : ℂ → S} (hΦ : IsParam X k Φ) {g g' : ℂ ≃ₜ ℂ}
    (hg' : IsModelHomeo k g') (h : ModelIsotopic k g g') {t : Bracketing Unit} (ht : size t = k)
    {M M' : Marking X} (hM : IsTreeMarking X (Φ ∘ g) t M)
    (hM' : IsTreeMarking X (Φ ∘ g') t M') : M.toClass = M'.toClass := by
  obtain ⟨K, hK, hKz⟩ := exists_isotopicToOne_of_isotopicThrough (hΦ.comp_modelHomeo hg') h
  subst ht
  have himg : ∀ A, A ⊆ modelDisc (size t) → (K : S ≃ₜ S) '' ((Φ ∘ g') '' A) = (Φ ∘ g) '' A := by
    intro A hA
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [hKz z (hA hz)]
    show Φ (g' ((g'⁻¹ * g : ℂ ≃ₜ ℂ) z)) = Φ (g z)
    exact congrArg Φ (g'.apply_symm_apply _)
  refine ((Quotient.sound (s := Marking.setoid X) ⟨K, hK, ?_, ?_, ?_⟩ :
    M'.toClass = M.toClass)).symm
  · rw [hM.curves_eq, hM'.curves_eq, image_image]
    exact image_congr fun C hC =>
      (himg C ((treeCircle_subset hC).trans modelRegion_subset_modelDisc)).symm
  · rw [hM.points_eq, hM'.points_eq, himg _ (treePoints_subset.trans
      (sUnion_subset fun C hC => (treeCircle_subset hC).trans modelRegion_subset_modelDisc))]
  · rw [hM.seams_eq, hM'.seams_eq, image_image]
    exact image_congr fun A hA => (himg A (treeSeam_subset hA)).symm

/-- Isotopic homeomorphisms of the model give markings of a bracketing in one component of the
graph of moves. -/
theorem treeConnected_of_modelIsotopic {Φ : ℂ → S} (hΦ : IsParam X k Φ) {g g' : ℂ ≃ₜ ℂ}
    (hg' : IsModelHomeo k g') (h : ModelIsotopic k g g')
    {t : Bracketing Unit} (ht : size t = k) : TreeConnected X (Φ ∘ g) t (Φ ∘ g') t :=
  fun M M' hM hM' hT hT' => by
    rw [show stdVertex M hM = stdVertex M' hM' from
      Subtype.ext (toClass_eq_of_modelIsotopic hΦ hg' h ht hT hT')]

end BordismPresentation.GenusZero
