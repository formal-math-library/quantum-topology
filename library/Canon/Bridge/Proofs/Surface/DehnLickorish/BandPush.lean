/-
Pushing a point once round the core of a band.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Pushing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass

/-!
# Pushing a point once round the core of a band

The band is shifted along itself by a bump function of the height that is `1` on the core and `0`
from height `3 / 2` on. The end of this isotopy is the twist along the parallel band one below,
composed with the inverse twist along the parallel band one above.

* `Surface.DehnLickorish.exists_isotopy_core`: the isotopy.
* `Surface.DehnLickorish.core_mem_pushes_puncture`: the core of a band that misses a point is a
  push of the space without that point, for every group containing the two twists.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter
open FundamentalGroup (fromPath)

noncomputable section

namespace Surface.DehnLickorish

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold J ∞ X]
  {e : ℝ × ℝ → X}

/-- The bump of the height: `1` on the core, `0` far from it. -/
def bump (s : ℝ) : ℝ := Band.step (s + 1) - Band.step (s - 1)

/-- The bump is `1` at height zero. -/
theorem bump_zero : bump 0 = 1 := by
  simp only [bump, Band.step]
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

/-- The bump vanishes outside `[-3/2, 3/2]`. -/
theorem bump_of_notMem {s : ℝ} (h : s ∉ Icc (-(3 / 2) : ℝ) (3 / 2)) : bump s = 0 := by
  rcases lt_or_ge s (-(3 / 2)) with h' | h'
  · simp only [bump, Band.step]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · have : 3 / 2 < s := not_le.1 fun hs => h ⟨h', hs⟩
    simp only [bump, Band.step]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The band shifted by `t` times the bump, the identity off the band. -/
def shiftFun (e : ℝ × ℝ → X) (t : ℝ) : X → X :=
  extend e (fun q => e (q.1 + t * bump q.2, q.2)) id

omit [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space X] [IsManifold J ∞ X] in
/-- The shift read in the band. -/
theorem shiftFun_apply (he : IsAnnularBand J e) (t : ℝ) (q : ℝ × ℝ) :
    shiftFun e t (e q) = e (q.1 + t * bump q.2, q.2) :=
  (he.factorsThrough (g := fun q => e (q.1 + t * bump q.2, q.2)) fun x s m => by
    show e (x + m + t * bump s, s) = e (x + t * bump s, s)
    rw [add_right_comm, he.apply_add_int]).extend_apply _ q

omit [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space X] [IsManifold J ∞ X] in
/-- The shift fixes what is off the thick middle strip. -/
theorem shiftFun_of_notMem (he : IsAnnularBand J e) (t : ℝ) {z : X}
    (hz : z ∉ e '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))) : shiftFun e t z = z := by
  by_cases hr : z ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    rw [shiftFun_apply he, bump_of_notMem fun h => hz ⟨q, ⟨trivial, h⟩, rfl⟩, mul_zero, add_zero]
  · exact extend_apply' _ _ _ hr

omit [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space X] [IsManifold J ∞ X] in
/-- The shifts add up. -/
theorem shiftFun_add (he : IsAnnularBand J e) (s t : ℝ) (z : X) :
    shiftFun e s (shiftFun e t z) = shiftFun e (s + t) z := by
  by_cases hr : z ∈ e '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))
  · obtain ⟨q, -, rfl⟩ := hr
    simp only [shiftFun_apply he]
    congr 2
    ring
  · rw [shiftFun_of_notMem he t hr, shiftFun_of_notMem he s hr, shiftFun_of_notMem he _ hr]

omit [FiniteDimensional ℝ E] [IsManifold J ∞ X] in
/-- The shifts depend continuously on time and point together. -/
theorem continuous_shiftFun (he : IsAnnularBand J e) :
    Continuous fun p : ℝ × X => shiftFun e p.1 p.2 := by
  have hcl : IsClosed (e '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))) := by
    have : e '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) =
        e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) := by
      refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨(Int.fract u, s), ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩, ?_⟩
      rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, z⟩
  by_cases hz : z ∈ e '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))
  · obtain ⟨q, -, rfl⟩ := hz
    have ho : IsOpenMap (Prod.map (id : ℝ → ℝ) e) :=
      IsOpenMap.id.prodMap he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
    refine Tendsto.mono_left ?_ (ho.nhds_le (t, q))
    rw [tendsto_map'_iff]
    simp only [comp_def, Prod.map, id_eq, shiftFun_apply he]
    refine (he.contMDiff.continuous.comp (Continuous.prodMk ?_ ?_)).tendsto (t, q)
    · exact (continuous_fst.comp continuous_snd).add (continuous_fst.mul
        (((Band.contDiff_step.continuous.comp (continuous_id.add continuous_const)).sub
          (Band.contDiff_step.continuous.comp (continuous_id.sub continuous_const))).comp
            (continuous_snd.comp continuous_snd)))
    · exact continuous_snd.comp continuous_snd
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt (hcl.isOpen_compl.mem_nhds hz)] with p hp
    exact (shiftFun_of_notMem he p.1 hp).symm

/-- The shift as a homeomorphism. -/
def shift (he : IsAnnularBand J e) (t : ℝ) : X ≃ₜ X where
  toFun := shiftFun e t
  invFun := shiftFun e (-t)
  left_inv z := by
    rw [shiftFun_add he, neg_add_cancel]
    by_cases hr : z ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      rw [shiftFun_apply he, zero_mul, add_zero]
    · exact extend_apply' _ _ _ hr
  right_inv z := by
    rw [shiftFun_add he, add_neg_cancel]
    by_cases hr : z ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      rw [shiftFun_apply he, zero_mul, add_zero]
    · exact extend_apply' _ _ _ hr
  continuous_toFun := (continuous_shiftFun he).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_shiftFun he).comp (continuous_const.prodMk continuous_id)

omit [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space X] [IsManifold J ∞ X] in
/-- A band moved up by `c` is a band. -/
theorem isAnnularBand_parallel (he : IsAnnularBand J e) (c : ℝ) :
    IsAnnularBand J (e ∘ Prod.map id fun s => s + c) :=
  Band.isAnnularBand_comp_prod he contDiff_id (fun _ => rfl) (fun x => by simp [deriv_id])
    (contDiff_id.add contDiff_const) fun y => by simp

omit [FiniteDimensional ℝ E] [IsManifold J ∞ X] in
/-- **Pushing along the core.** There is an isotopy from the identity that fixes what is off the
band, carries the core along itself once, and ends in the twist along the lower parallel band
composed with the inverse twist along the upper one. -/
theorem exists_isotopy_core (he : IsAnnularBand J e) :
    ∃ F : I → X ≃ₜ X, Continuous (fun p : I × X => F p.1 p.2) ∧ F 0 = 1 ∧
      (∀ t z, z ∉ range e → F t z = z) ∧ (∀ (t : I) u, F t (e (u, 0)) = e (u + t, 0)) ∧
      F 1 = Band.twistHomeomorph (isAnnularBand_parallel he (-1)) 1 *
        Band.twistHomeomorph (isAnnularBand_parallel he 1) (-1) := by
  refine ⟨fun t => shift he t, ?_, ?_, fun t z hz => ?_, fun t u => ?_, ?_⟩
  · exact (continuous_shiftFun he).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · ext z
    change shiftFun e 0 z = z
    by_cases hr : z ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      rw [shiftFun_apply he, zero_mul, add_zero]
    · exact extend_apply' _ _ _ hr
  · change shiftFun e t z = z
    exact extend_apply' _ _ _ hz
  · change shiftFun e t (e (u, 0)) = _
    rw [shiftFun_apply he, bump_zero, mul_one]
  · ext z
    change shiftFun e 1 z = Band.twist (e ∘ Prod.map id fun s => s + -1) 1
      (Band.twist (e ∘ Prod.map id fun s => s + 1) (-1) z)
    have hval : ∀ (c : ℝ) (n : ℤ) (u s : ℝ),
        Band.twist (e ∘ Prod.map id fun s => s + c) n (e (u, s)) =
          e (u + n * Band.step (s - c), s) := fun c n u s => by
      have h := Band.twist_apply (isAnnularBand_parallel he c) n (u, s - c)
      simpa [Band.shear] using h
    by_cases hr : z ∈ range e
    · obtain ⟨⟨u, s⟩, rfl⟩ := hr
      rw [shiftFun_apply he, hval, hval]
      congr 2
      simp only [bump, sub_neg_eq_add]
      push_cast
      ring
    · have hc : ∀ c : ℝ, z ∉ range (e ∘ Prod.map id fun s => s + c) := fun c h =>
        hr (range_comp_subset_range _ _ h)
      rw [Band.twist_of_notMem (hc _), Band.twist_of_notMem (hc _)]
      exact extend_apply' _ _ _ hr

omit [FiniteDimensional ℝ E] [IsManifold J ∞ X] in
/-- The inverse of a twist is the twist the other way. -/
theorem twistHomeomorph_neg_one (he : IsAnnularBand J e) :
    Band.twistHomeomorph he (-1) = (Band.twistHomeomorph he 1)⁻¹ :=
  Homeomorph.ext fun _ => rfl

omit [FiniteDimensional ℝ E] [IsManifold J ∞ X] in
/-- The core of a band that misses `p` is a push of the space without `p`. -/
theorem core_mem_pushes_puncture (he : IsAnnularBand J e) {p : X} (hp : p ∉ range e)
    {Γ : Subgroup (X ≃ₜ X)}
    (h₁ : Band.twistHomeomorph (isAnnularBand_parallel he 1) 1 ∈ Γ)
    (h₂ : Band.twistHomeomorph (isAnnularBand_parallel he (-1)) 1 ∈ Γ)
    {y : puncturedAt p} {q : Path y y} (hy : (y : X) = e (0, 0))
    (hq : ∀ t, (q t : X) = e ((t : ℝ), 0)) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈ pushes (punctureGroup p Γ) y := by
  obtain ⟨F, hF, hF0, hFp, hFe, hF1⟩ := exists_isotopy_core he
  refine fromPath_mem_pushes_puncture hF (fun t => hFp t p hp) hF0 ?_
    fun t => ?_
  · rw [hF1, twistHomeomorph_neg_one]
    exact Γ.mul_mem h₂ (Γ.inv_mem h₁)
  · rw [hy, hFe, zero_add, hq]

end Surface.DehnLickorish
