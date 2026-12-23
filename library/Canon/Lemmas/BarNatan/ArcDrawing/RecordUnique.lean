/-
The planar arc diagram that a picture shows.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Squeeze
import Canon.Lemmas.BarNatan.ArcDrawing.Unique

/-!
# The planar arc diagram of a picture

A picture shows at most one planar arc diagram. Two pictures with the same marked points on the unit
circle show the same diagram exactly when they are isotopic in the disc.

## Main results

* `RefinedNotions.ArcPicture.Shows.iso`: two records of one picture differ by the numbering.
* `RefinedNotions.exists_isotopy_of_eq_self`: Alexander's trick in the plane.
* `RefinedNotions.ArcPicture.Shows.iff_isotopic`: isotopic pictures show the same diagram, and pictures
  that show the same diagram are isotopic.
-/

open Set Metric BarNatan Jordan
open scoped Topology unitInterval

noncomputable section

namespace RefinedNotions

/-- Two numberings of the same sets. -/
theorem exists_equiv_of_range_eq {α β γ : Type*} {f : α → γ} {g : β → γ} (hf : f.Injective)
    (hg : g.Injective) (h : range f = range g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a :=
  ⟨(Equiv.ofInjective f hf).trans ((Equiv.setCongr h).trans (Equiv.ofInjective g hg).symm),
    fun a => by simp [Equiv.apply_ofInjective_symm]⟩

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P P' : ArcPicture ks p}
  {D D' : PlanarArcCode (Fin d) ks k}

/-- **A picture shows one planar arc diagram only**: two records of it differ by the numbering of
the closed arcs and of the regions. -/
theorem ArcPicture.Shows.iso (h : P.Shows D) (h' : P.Shows D') : D.Iso D' := by
  obtain ⟨hD, C, L, hC, hCr, hL, hLr, h1, h2, h3, h4⟩ := h
  obtain ⟨hD', C', L', hC', hCr', hL', hLr', h1', h2', h3', h4'⟩ := h'
  obtain ⟨eR, hR⟩ := exists_equiv_of_range_eq hC hC' (hCr.trans hCr'.symm)
  obtain ⟨eL, hL⟩ := exists_equiv_of_range_eq hL hL' (hLr.trans hLr'.symm)
  have key : ∀ {z r r'}, z ∈ C r → z ∈ C' r' → r' = eR r := fun {z r r'} hr hr' => by
    obtain ⟨x, -, hx⟩ := hCr.subset (mem_range_self r)
    obtain ⟨y, -, hy⟩ := hCr'.subset (mem_range_self r')
    refine hC' ((hR r).trans ?_).symm
    rw [← hx] at hr ⊢
    rw [← hy] at hr' ⊢
    exact (connectedComponentIn_eq hr).trans (connectedComponentIn_eq hr').symm
  refine ⟨eL, eR, fun x => ?_, fun x => ?_, ?_, fun l => Sym2.ext fun a => ?_⟩
  · have h5 := (hD.mem_iff x _).1 ((hD'.mem_iff x _).2 (Or.inr rfl))
    exact h5.resolve_left (D'.toArcDiagram.pair_ne x)
  · obtain ⟨ε, h6, h7⟩ := ((h1 x).and (h1' x)).exists
    exact key h6 h7
  · rintro (_ | i)
    · obtain ⟨ε, h6, h7⟩ := (h2.and h2').exists
      exact key h6 h7
    · exact key (h3 i) (h3' i)
  · rw [h4', Sym2.mem_map, hL]
    constructor
    · intro h
      refine ⟨eR.symm a, (h4 _ _).2 ?_, eR.apply_symm_apply a⟩
      rwa [← hR, eR.apply_symm_apply]
    · rintro ⟨b, hb, rfl⟩
      rw [hR]
      exact (h4 _ _).1 hb

/-- A homeomorphism of the plane that keeps the points of the unit circle maps the disc onto
itself. -/
theorem norm_apply_le_one_iff {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (z : ℂ) :
    ‖e z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  have h1 : e '' sphere 0 1 = sphere 0 1 := by
    rw [image_congr fun z hz => he z (mem_sphere_zero_iff_norm.1 hz), image_id']
  have h2 := inside_image e (sphere 0 1)
  rw [h1, inside_sphere one_pos] at h2
  have h3 : e '' closedBall 0 1 = closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, h1, ← h2]
  rw [← mem_closedBall_zero_iff, ← h3, e.injective.mem_set_image, mem_closedBall_zero_iff]

/-- **Alexander's trick.** A homeomorphism of the plane that keeps the points of the unit circle is
joined to the identity, on the disc, by homeomorphisms that keep them. -/
theorem exists_isotopy_of_eq_self {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) :
    ∃ F : I → ℂ ≃ₜ ℂ, Continuous (fun x : I × ℂ => F x.1 x.2) ∧ (∀ t z, 1 ≤ ‖z‖ → F t z = z) ∧
      (∀ z, F 0 z = z) ∧ ∀ z, ‖z‖ ≤ 1 → F 1 z = e z := by
  have key : ∀ {e : ℂ ≃ₜ ℂ}, (∀ z, ‖z‖ = 1 → e z = z) →
      Continuous fun z => if ‖z‖ ≤ 1 then e z else z := fun {e} he =>
    Continuous.if_le e.continuous continuous_id continuous_norm continuous_const he
  have he' : ∀ z, ‖z‖ = 1 → e.symm z = z := fun z hz => e.symm_apply_eq.2 (he z hz).symm
  have inv : ∀ {e : ℂ ≃ₜ ℂ}, (∀ z, ‖z‖ = 1 → e z = z) → ∀ z,
      (if ‖if ‖z‖ ≤ 1 then e z else z‖ ≤ 1 then e.symm (if ‖z‖ ≤ 1 then e z else z)
        else if ‖z‖ ≤ 1 then e z else z) = z := fun {e} he z => by
    by_cases h : ‖z‖ ≤ 1
    · simp [h, (norm_apply_le_one_iff he z).2 h]
    · simp [h]
  let g : ℂ ≃ₜ ℂ :=
    { toFun := fun z => if ‖z‖ ≤ 1 then e z else z
      invFun := fun z => if ‖z‖ ≤ 1 then e.symm z else z
      left_inv := inv he
      right_inv := inv he'
      continuous_toFun := key he
      continuous_invFun := key he' }
  have hg : ∀ z, 1 ≤ ‖z‖ → g z = z := fun z hz => by
    rcases hz.eq_or_lt with h | h
    · exact (if_pos h.ge).trans (he z h.symm)
    · exact if_neg h.not_ge
  let F : I → ℂ ≃ₜ ℂ := fun t => if h : ((t : ℝ) : ℂ) = 0 then Homeomorph.refl ℂ else
    ((Homeomorph.mulLeft₀ _ h).symm.trans g).trans (Homeomorph.mulLeft₀ _ h)
  have hF0 : ∀ {t : I}, ((t : ℝ) : ℂ) = 0 → F t = Homeomorph.refl ℂ := fun h => dif_pos h
  have hF1 : ∀ {t : I} (_ : ((t : ℝ) : ℂ) ≠ 0) (z : ℂ),
      F t z = (t : ℝ) * g (((t : ℝ) : ℂ)⁻¹ * z) := fun {t} h z => by
    rw [show F t = _ from dif_neg h]
    rfl
  have hF : ∀ t z, F t z = z + (t : ℝ) *
      (g (((t : ℝ) : ℂ)⁻¹ * z) - ((t : ℝ) : ℂ)⁻¹ * z) := fun t z => by
    by_cases h : ((t : ℝ) : ℂ) = 0
    · rw [hF0 h, h, zero_mul, add_zero]
      rfl
    · rw [hF1 h]
      field_simp
      ring
  -- the displacement is bounded
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (g.continuous.sub continuous_id).continuousOn
  have hB' : ∀ z, ‖g z - z‖ ≤ max B 0 := fun z => by
    rcases le_total ‖z‖ 1 with h | h
    · exact (hB z (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
    · rw [hg z h, sub_self, norm_zero]
      exact le_max_right _ _
  refine ⟨F, continuous_iff_continuousAt.2 fun x => ?_, fun t z hz => ?_, fun z => ?_,
    fun z hz => ?_⟩
  · simp only [hF]
    refine continuousAt_snd.add ?_
    by_cases h : ((x.1 : ℝ) : ℂ) = 0
    · have h1 : Filter.Tendsto (fun y : I × ℂ => ‖((y.1 : ℝ) : ℂ)‖ * max B 0) (𝓝 x) (𝓝 0) := by
        have h2 : Continuous fun y : I × ℂ => ‖((y.1 : ℝ) : ℂ)‖ * max B 0 := by fun_prop
        simpa [h] using h2.tendsto x
      rw [ContinuousAt, h, zero_mul]
      refine squeeze_zero_norm (fun y => ?_) h1
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB' _) (norm_nonneg _)
    · have h1 : ContinuousAt (fun y : I × ℂ => ((y.1 : ℝ) : ℂ)⁻¹ * y.2) x :=
        ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) h) continuousAt_snd
      exact ContinuousAt.mul (by fun_prop) ((g.continuous.continuousAt.comp h1).sub h1)
  · rw [hF]
    by_cases h : ((t : ℝ) : ℂ) = 0
    · rw [h, zero_mul, add_zero]
    · rw [hg, sub_self, mul_zero, add_zero]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (t.2.1.lt_of_ne fun h' => h (by
        rw [← h', Complex.ofReal_zero]))).2 t.2.2) hz
  · rw [hF0 (by simp)]
    rfl
  · refine (hF1 (by simp) z).trans ?_
    rw [show ((1 : I) : ℝ) = 1 from rfl, Complex.ofReal_one, inv_one, one_mul, one_mul]
    exact if_pos hz

/-- **Pictures up to isotopy.** Let a picture show a planar arc diagram. Another picture with the
same marked points on the unit circle shows this diagram exactly if an isotopy of the disc that
keeps the points of the unit circle carries the first picture to it, hole to hole. -/
theorem ArcPicture.Shows.iff_isotopic (h : P.Shows D) :
    P'.Shows D ↔ ∃ F : I → ℂ ≃ₜ ℂ, Continuous (fun x : I × ℂ => F x.1 x.2) ∧
      (∀ t z, ‖z‖ = 1 → F t z = z) ∧ (∀ z, F 0 z = z) ∧
      (∀ i w, ‖w‖ ≤ 2 → F 1 (P.hole i w) = P'.hole i w) ∧ F 1 '' P.strands = P'.strands := by
  constructor
  · intro h'
    obtain ⟨e, he, hh, hs⟩ := h.exists_homeomorph h'
    obtain ⟨F, hF, hF1, hF0, hFe⟩ := exists_isotopy_of_eq_self he
    refine ⟨F, hF, fun t z hz => hF1 t z hz.ge, hF0, fun i w hw => ?_, ?_⟩
    · rw [hFe _ (P.norm_hole_lt_one i (by linarith)).le, hh i w hw]
    · rw [← hs]
      exact image_congr fun z hz => hFe z (mem_closedBall_zero_iff.1 (P.strands_subset hz))
  · rintro ⟨F, -, hF, -, hh, hs⟩
    refine h.map (F 1) (hF 1) ?_ hs hh
    ext z
    rw [← (F 1).apply_symm_apply z, (F 1).injective.mem_set_image, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, norm_apply_le_one_iff (hF 1)]

end RefinedNotions
