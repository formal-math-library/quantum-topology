/-
Plane charts of a decomposed surface are thickened near the middle lines of the bands.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Germ
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.Manifold.SurfaceThickening

/-!
# Thickened plane charts

The plane charts of a decomposed surface in an oriented three-manifold extend to maps of
neighbourhoods in `ℝ × ℂ` that preserve orientation and agree near the bands.

## Main results

* `Clasper.IsPlaneAtlas.exists_thickening`: the extension.
-/

open Set Filter Function HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The map of the plane beneath the rotation to a slot preserves area and orientation. -/
theorem hasFDerivAt_slotRot (k : Fin 3) (ζ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun ζ => (slotRot k (0, ζ)).2) L ζ ∧ L.det = 1 := by
  refine ⟨slotDir k • ContinuousLinearMap.id ℝ ℂ, (hasFDerivAt_id ζ).const_mul (slotDir k), ?_⟩
  rw [clm_det_smul, Complex.normSq_eq_norm_sq, norm_slotDir, one_pow, one_mul]
  exact LinearMap.det_id

/-- The map of the plane beneath a half turn of the band, seen from a slot: its determinant is the
factor by which the half turn scales the height. -/
theorem hasFDerivAt_slotRot_stdFlip (k : Fin 3) (b : Bool) (ζ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun ζ => (slotRot k (stdFlip b (0, ζ))).2) L ζ ∧
      ∀ t : ℝ, L.det * t = (stdFlip b (t, ζ)).1 := by
  have h : ∀ L : ℂ →L[ℝ] ℂ, (slotDir k • L).det = L.det := fun L => by
    rw [clm_det_smul, Complex.normSq_eq_norm_sq, norm_slotDir, one_pow, one_mul]
  cases b
  · refine ⟨slotDir k • -ContinuousLinearMap.id ℝ ℂ,
      ((hasFDerivAt_id ζ).const_sub (26 / 5 : ℂ)).const_mul (slotDir k), fun t => ?_⟩
    rw [h, clm_det]
    norm_num [clmHol, clmAnti, stdFlip, Complex.normSq_apply]
  · refine ⟨slotDir k • -(Complex.conjCLE : ℂ →L[ℝ] ℂ),
      (Complex.conjCLE.hasFDerivAt.const_sub (26 / 5 : ℂ)).const_mul (slotDir k), fun t => ?_⟩
    rw [h, clm_det]
    simp [clmHol, clmAnti, stdFlip]

variable {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → M}

/-- **Thickened plane charts.**  The plane charts of a decomposed surface extend to maps that are
smooth and preserve orientation near the parts of the stars up to the middle lines of the bands, and
agree near the bands. -/
theorem IsPlaneAtlas.exists_thickening [T2Space M] (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M)
    (h : IsPlaneAtlas I γ leaf diskLeaf node edge ends twist φ) :
    ∃ ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
      (∀ c ζ, ψ c (0, ζ) = φ c ζ) ∧
      (∀ c, ∀ p ∈ halfStar c, (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ψ c) q) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o (ψ c) p) ∧
      ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → ∀ q ∈ stdBand, ∀ᶠ q' in 𝓝 q,
        ψ (endConstituent x) (slotRot (endSlot x) q') =
          ψ (endConstituent y) (slotRot (endSlot y) (stdFlip (twist (ends x).1) q')) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  let K : Set M := ⋃ c, (fun p : ℝ × ℂ => φ c p.2) '' halfStar c
  have hK : IsCompact K := isCompact_iUnion fun c => (isCompact_halfStar c).image_of_continuousOn
    fun p hp => ((h.contMDiffAt c p hp.1).self_of_nhds.continuousAt.comp
      continuousAt_snd).continuousWithinAt
  have hKi : K ⊆ I.interior M := iUnion_subset fun c => by
    rintro _ ⟨p, hp, rfl⟩
    exact h.mem_interior c p hp.1
  obtain ⟨T, hT0, hTs, hTo, hTe, hTg⟩ := Manifold.exists_thickening o hE hK hKi
  refine ⟨fun c => T (φ c), fun c ζ => hT0 _ _, fun c p hp => ⟨?_, ?_⟩, fun x y hxy he q hq => ?_⟩
  · filter_upwards [continuous_snd.continuousAt.eventually (h.contMDiffAt c p hp.1)] with q hq
    exact hTs _ _ hq q.1
  · have e : p = (0, p.2) := Prod.ext (fst_eq_zero_of_mem_stdStar hp.1) rfl
    have h1 := hTo (φ c) p.2 (h.contMDiffAt c p hp.1).self_of_nhds (h.injective_mfderiv c p hp.1)
      (mem_iUnion.2 ⟨c, p, hp, rfl⟩)
    rwa [← e] at h1
  · let gx : ℂ → ℂ := fun ζ => (slotRot (endSlot x) (0, ζ)).2
    let gy : ℂ → ℂ := fun ζ => (slotRot (endSlot y) (stdFlip (twist (ends x).1) (0, ζ))).2
    have hqx : slotRot (endSlot x) q ∈ stdStar (endConstituent x) :=
      Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, q, hq, rfl⟩)
    have hqy : slotRot (endSlot y) (stdFlip (twist (ends x).1) q) ∈ stdStar (endConstituent y) :=
      Or.inr (mem_iUnion.2 ⟨⟨y, rfl⟩, _, stdFlip_mem_stdBand _ hq, rfl⟩)
    have hgx : ContinuousAt gx q.2 :=
      (hasFDerivAt_slotRot (endSlot x) q.2).choose_spec.1.continuousAt
    have hgy : ContinuousAt gy q.2 :=
      (hasFDerivAt_slotRot_stdFlip (endSlot y) (twist (ends x).1) q.2).choose_spec.1.continuousAt
    have h0 : ∀ (b : Bool) (t : ℝ) (ζ : ℂ), (stdFlip b (t, ζ)).2 = (stdFlip b (0, ζ)).2 := by
      rintro (_ | _) t ζ <;> rfl
    have h1 : ∀ᶠ ζ in 𝓝 q.2, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (φ (endConstituent x)) (gx ζ) :=
      hgx.eventually (h.contMDiffAt _ (slotRot (endSlot x) q) hqx)
    have h2 : ∀ᶠ ζ in 𝓝 q.2, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (φ (endConstituent y)) (gy ζ) := by
      refine hgy.eventually ?_
      have e : gy q.2 = (slotRot (endSlot y) (stdFlip (twist (ends x).1) q)).2 :=
        congrArg (slotDir (endSlot y) * ·) (h0 _ q.1 q.2).symm
      rw [e]
      exact h.contMDiffAt _ _ hqy
    filter_upwards [continuous_snd.continuousAt.eventually (h1.and (h2.and
      (eventually_eventually_nhds.2 (h.eventually_eq x y hxy he q hq))))] with q' hq'
    obtain ⟨a1, a2, a3⟩ := hq'
    obtain ⟨L, hL, hJ⟩ := hasFDerivAt_slotRot (endSlot x) q'.2
    obtain ⟨L', hL', hJ'⟩ := hasFDerivAt_slotRot_stdFlip (endSlot y) (twist (ends x).1) q'.2
    have e1 := hTg (φ (endConstituent x)) gx L q'.2 hL a1 q'.1
    have e2 := hTg (φ (endConstituent y)) gy L' q'.2 hL' a2 q'.1
    rw [hJ, one_mul] at e1
    rw [hJ'] at e2
    exact e1.symm.trans ((hTe _ _ _ a3 _).trans (e2.trans (congrArg (T _) (Prod.ext rfl
      (congrArg (slotDir (endSlot y) * ·) (h0 _ q'.1 q'.2).symm)))))

end Clasper
