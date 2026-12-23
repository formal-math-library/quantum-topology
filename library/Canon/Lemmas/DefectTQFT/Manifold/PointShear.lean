/-
Isotopies which shear the tangent space at an interior point.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Shears at a point

At an interior point `p` of an oriented manifold every shear `u ↦ u + (s * ℓ u) • w` of the
tangent space, with `ℓ w = 0`, is the differential of the end of an isotopy which is supported
near `p`, fixes `p` and has shears in the same direction as differentials there.

## Main results

* `Manifold.exists_shear_isotopy`: the isotopy.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]

/-- **An isotopy which shears the tangent space at a point.**  It starts at the identity, is the
identity near every point outside `U`, fixes `p`, and its differentials at `p` are the shears of
the time change `τ`. -/
theorem exists_shear_isotopy (o : Orientation I M) {p : M} (hp : I.IsInteriorPoint p) {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) (ℓ : E →L[ℝ] ℝ) {w : E} (hℓ : ℓ w = 0) (s : ℝ) :
    ∃ (ψ : ℝ → M ≃ₘ⟮I, I⟯ M) (τ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ τ 1 = 1 ∧ (∀ t, o.Preserves o (ψ t)) ∧
      (∀ t, ∀ x ∉ U, ψ t =ᶠ[𝓝 x] id) ∧ (∀ t, ψ t p = p) ∧
      ∀ t (u : E), (mfderiv I I (ψ t) p u : E) = u + (τ t * s * ℓ u) • w := by
  set e := extChartAt I p with he
  set c : E := e p with hc
  have htarget : e.target ∈ 𝓝 c := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hp)] at h1
  have hpre : e.symm ⁻¹' U ∈ 𝓝 c :=
    (continuousAt_extChartAt_symm p).preimage_mem_nhds
      (hU.mem_nhds (by rwa [extChartAt_to_inv]))
  set W : Set E := interior (e.target ∩ e.symm ⁻¹' U) with hWdef
  have hcW : c ∈ W := mem_interior_iff_mem_nhds.2 (inter_mem htarget hpre)
  have hWt : W ⊆ e.target := interior_subset.trans inter_subset_left
  have hloc : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ e.symm z := fun z hz =>
    isLocalDiffeomorphAt_extChartAt_symm p (interior_mono inter_subset_left hz)
  have hinj : InjOn e.symm W := fun z hz z' hz' h => by
    rw [← e.right_inv (hWt hz), h, e.right_inv (hWt hz')]
  let f : ℝ → E → E := fun r y => y + (r * s * ℓ (y - c)) • w
  have hfd : ∀ r y, HasFDerivAt (f r)
      (ContinuousLinearMap.id ℝ E + ((r * s) • ℓ).smulRight w) y := fun r y =>
    (hasFDerivAt_id y).add ((((ℓ.hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const c)).const_mul
      (r * s)).smul_const w)
  have hbij : ∀ r, Bijective (ContinuousLinearMap.id ℝ E + ((r * s) • ℓ).smulRight w) := by
    intro r
    refine bijective_iff_has_inverse.2
      ⟨fun u => u - (r * s * ℓ u) • w, fun u => ?_, fun u => ?_⟩
    · simp [map_add, hℓ]
    · simp [map_sub, hℓ]
  obtain ⟨Θ, τ, hΘ, -, hτ, hτ0, hτ1, -, hnear⟩ := exists_supportedFamily_extending
    (K := {c}) (W := W) (O := W) (V := ∅) (f := f) isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 hcW) (by unfold Function.uncurry; fun_prop) (fun y _ => by simp [f])
    isOpen_interior isOpen_empty (fun _ y hy => hy.1.elim)
    (fun r _ => injOn_singleton _ _) (fun r _ y _ => (hfd r y).fderiv ▸ hbij r)
    fun r _ y hy => Or.inl (by rw [mem_singleton_iff.1 hy]; simpa [f] using hcW)
  obtain ⟨-, -, -, C, hC, hCW, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'W, hid'⟩ := id hΘ'
  have hs1 := contMDiff_implantOn (V := ℝ) isOpen_interior hloc hinj hC hCW hΘ.1 hid
    fun t z hz => hΘ.mapsTo t hz
  have hs2 := contMDiff_implantOn (V := ℝ) isOpen_interior hloc hinj hC' hC'W hΘ'.1 hid'
    fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → E → E} (t : ℝ), IsSupportedFamily W B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn e.symm W (A t) (implantOn e.symm W (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ e.symm '' W
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toFun := implantOn e.symm W (Θ t)
      invFun := implantOn e.symm W (Θ' t)
      left_inv := hinv' t hΘ fun z => (hinv t z).1
      right_inv := hinv' t hΘ' fun z => (hinv t z).2
      contMDiff_toFun := hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  have hψ0 : ψ 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext fun x =>
    implantOn_of_notMem_image hinj (C := ∅) (h := Θ 0) (fun z _ => hΘ.2.1 z) (by simp)
  have hqc : e.symm c = p := by rw [hc, extChartAt_to_inv]
  have hfix : ∀ t, ψ t p = p := fun t => by
    show implantOn e.symm W (Θ t) p = p
    rw [← hqc, implantOn_apply hinj _ hcW,
      (eventually_nhdsSet_iff_forall.1 hnear c rfl).self_of_nhds t]
    simp [f]
  refine ⟨ψ, τ, hs1, hψ0, hτ1, o.preserves_of_diffeomorph_family ψ hs1 hψ0, fun t x hx => ?_, hfix,
    fun t u => ?_⟩
  · have hcl : IsClosed (e.symm '' C) := isClosed_image_of_isLocalDiffeomorphAt hloc hC hCW
    have hmem : x ∉ e.symm '' C := by
      rintro ⟨z, hz, rfl⟩
      exact hx (interior_subset (hCW hz)).2
    filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with y hy
    exact implantOn_of_notMem_image hinj (hid t) hy
  · have heq : writtenInExtChartAt I I p (ψ t) =ᶠ[𝓝 c] f (τ t) := by
      have hnc := eventually_nhdsSet_iff_forall.1 hnear c rfl
      have hfc : f (τ t) c ∈ W := by simpa [f] using hcW
      filter_upwards [isOpen_interior.mem_nhds hcW, hnc,
        (hfd (τ t) c).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hfc)]
        with y hy hyt hfy
      show extChartAt I (ψ t p) (implantOn e.symm W (Θ t) (e.symm y)) = f (τ t) y
      rw [hfix t, implantOn_apply hinj _ hy, hyt t]
      exact e.right_inv (hWt hfy)
    have hd : HasMFDerivAt I I (ψ t) p
        (ContinuousLinearMap.id ℝ E + ((τ t * s) • ℓ).smulRight w) :=
      ⟨(ψ t).continuous.continuousAt,
        (((hfd (τ t) c).congr_of_eventuallyEq heq).hasFDerivWithinAt)⟩
    rw [hd.mfderiv]
    rfl

end Manifold

end
