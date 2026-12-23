/-
Two sections of the planes of a contact form without common zeros.
-/
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.Manifold.FrameCoeff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Two sections without common zeros

On a closed three-manifold with a global frame the planes of a contact form have two sections that
do not vanish together: the projections of two fields with constant coefficients.  The first one can
be chosen without zeros on countably many closed orbits.

## Main result

* `EmbeddedContact.exists_two_sections`
-/

open Manifold3 Manifold3.Reeb Module Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The coefficients of a combination of the fields of a frame. -/
theorem coeff_sum_smul (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ) (a : Fin 3 → ℝ) (y : M) (j : Fin 3) :
    he.coeff j y (∑ i, a i • e i y) = a j := by
  rw [he.coeff_apply_of_mem (mem_univ y) fun _ => ∑ i, a i • e i y]
  have h := congrFun ((he.toBasisAt (mem_univ y)).repr_sum_self a) j
  simpa only [he.toBasisAt_coe] using h

/-- Fields with constant coefficients that are nowhere tangent to countably many closed orbits. -/
theorem exists_constant_field (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ)
    {S : Set (Set M)} (hS : S.Countable) (hSα : S ⊆ reebOrbits α) :
    ∃ a : Fin 3 → ℝ, a 0 ≠ 0 ∧ ∀ C ∈ S, ∀ y ∈ C, ∀ c : ℝ,
      ∑ i, a i • (show E3 from e i y) ≠ c • field hα y := by
  let r (y : M) (i : Fin 3) : ℝ := he.coeff i y (field hα y)
  let B (C : Set M) : Set (Fin 3 → ℝ) := {a | ∃ y ∈ C, ∃ c : ℝ, a = c • r y}
  have hB : dimH (⋃ C ∈ S, B C) < finrank ℝ (Fin 3 → ℝ) := by
    rw [dimH_bUnion hS, finrank_fin_fun]
    refine (iSup₂_le fun C hC => ?_).trans_lt (show (2 : ENNReal) < (3 : ℕ) by norm_num)
    obtain ⟨γ, T, hγ, rfl⟩ := hSα hC
    have hγ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := Manifold.contMDiff_of_isMIntegralCurve
      (isMIntegralCurve_field hα hγ.2.1) (contMDiff_reebField hα)
    have h1 : ContDiff ℝ ∞ fun t => r (γ t) := ((Manifold.contMDiff_frame_coeff_totalSpace he).comp
      ((contMDiff_reebField hα).comp hγ')).contDiff
    have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ => p.2 • r (γ p.1) :=
      (contDiff_snd.smul (h1.comp contDiff_fst)).of_le (by simp)
    refine (dimH_mono ?_).trans (h2.dimH_range_le.trans_eq (by simp))
    rintro a ⟨_, ⟨t, rfl⟩, c, rfl⟩
    exact ⟨(t, c), rfl⟩
  obtain ⟨a, ha0, ha⟩ := (dense_compl_of_dimH_lt_finrank hB).inter_open_nonempty
    {a : Fin 3 → ℝ | a 0 ≠ 0} (isOpen_ne_fun (continuous_apply 0) continuous_const)
    ⟨1, one_ne_zero⟩
  refine ⟨a, ha0, fun C hC y hy c h => ha (mem_biUnion hC ⟨y, hy, c, funext fun j => ?_⟩)⟩
  exact (coeff_sum_smul he a y j).symm.trans
    ((congrArg (he.coeff j y) h).trans (map_smul (he.coeff j y) c _))

/-- **Two sections without common zeros**, the first of which has no zeros on given closed
orbits. -/
theorem exists_two_sections [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ) {S : Set (Set M)} (hS : S.Countable)
    (hSα : S ⊆ reebOrbits α) :
    ∃ s t : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M)) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, t x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => s x) = 0) ∧ (∀ x, α x (fun _ => t x) = 0) ∧
      (∀ C ∈ S, ∀ y ∈ C, s y ≠ 0) ∧ ∀ x, s x = 0 → t x ≠ 0 := by
  obtain ⟨a, ha0, ha⟩ := exists_constant_field hα he hS hSα
  let V (x : M) : E3 := ∑ i, a i • (show E3 from e i x)
  -- the projections to the contact planes
  let P (X : M → E3) (x : M) : E3 := planePart (linearForm (α x)) (field hα x) (X x)
  have hP {X : M → E3} (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, P X x⟩ : TangentBundle (𝓡 3) M) := by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => linearForm (α x) (X x) :=
      (hα.1.contMDiff_apply_vectorField hX).congr fun x =>
        congrArg (α x) (funext fun i => by fin_cases i; rfl)
    exact hX.sub_section (h.smul_section (contMDiff_reebField hα))
  have hPα (X : M → E3) (x : M) : linearForm (α x) (P X x) = 0 :=
    apply_planePart (existsUnique_isReebVector hα x).choose_spec.1.1 _
  have he' (i : Fin 3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) M) := contMDiffOn_univ.1 (he.contMDiffOn i)
  refine ⟨P V, P (e 1), hP (ContMDiff.sum_section fun i _ => contMDiff_const.smul_section (he' i)),
    hP (he' 1), hPα V, hPα (e 1), fun C hC y hy h => ha C hC y hy _ (sub_eq_zero.1 h),
    fun x h h' => ?_⟩
  -- two fields of the frame are not parallel
  have h1 : a 0 = linearForm (α x) (V x) * he.coeff 0 x (field hα x) :=
    (coeff_sum_smul he a x 0).symm.trans ((congrArg (he.coeff 0 x) (sub_eq_zero.1 h)).trans
      (map_smul (he.coeff 0 x) _ _))
  have h2 : e 1 x = linearForm (α x) (e 1 x) • field hα x := sub_eq_zero.1 h'
  have h3 (i : Fin 3) : he.coeff i x (e 1 x) = if i = 1 then 1 else 0 := by
    simpa [ite_smul] using coeff_sum_smul he (fun i => if i = 1 then 1 else 0) x i
  have h4 := (h3 0).symm.trans ((congrArg (he.coeff 0 x) h2).trans (map_smul (he.coeff 0 x) _ _))
  rcases mul_eq_zero.1 h4.symm with h5 | h5
  · rw [h5, zero_smul] at h2
    simpa [h2] using h3 1
  · exact ha0 (by rw [h1, h5, mul_zero])

end EmbeddedContact
