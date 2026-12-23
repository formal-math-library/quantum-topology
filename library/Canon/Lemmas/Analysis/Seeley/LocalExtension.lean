/-
Local and global smooth extensions from regions with a smooth boundary.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth extension across a smooth boundary

A map of a finite-dimensional normed space that is smooth on the side `0 ≤ ρ` of a hypersurface
`ρ = 0` near a point, up to the hypersurface, agrees there near the point with a map that is
smooth on a whole neighbourhood.  This is Seeley's theorem on a box, read in coordinates in which
the hypersurface is flat.  Local extensions from a closed set are patched to a global one by a
partition of unity.

## Main results

* `SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds`: local extension across a
  hyperplane.
* `SeeleyExtension.exists_contDiffOn_extension_of_regular`: local extension across a hypersurface
  `ρ = 0` where `ρ` has non-zero differential.
* `SeeleyExtension.exists_contMDiff_eqOn_of_local`: local extensions from a closed subset of a
  manifold give a global one.
-/

open Set Filter
open scoped Manifold ContDiff Topology

universe u

namespace SeeleyExtension

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Extension across a hyperplane, locally.**  A map which is smooth on the part `a ≤ ℓ` of a
neighbourhood of `x` agrees there, near `x`, with a map which is smooth on an open set around
`x`. -/
theorem exists_contDiffOn_extension_halfSpace_nhds (ℓ : E →L[ℝ] ℝ) {e : E} (he : ℓ e = 1) {a : ℝ}
    {f : E → V} {U : Set E} (hf : ContDiffOn ℝ ∞ f (U ∩ {y | a ≤ ℓ y})) {x : E} (hU : U ∈ 𝓝 x) :
    ∃ (g : E → V) (O : Set E), IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ y ∈ O, a ≤ ℓ y → g y = f y := by
  rcases lt_trichotomy (ℓ x) a with hlt | heq | hgt
  · exact ⟨fun _ => 0, {y | ℓ y < a}, isOpen_lt ℓ.continuous continuous_const, hlt,
      contDiffOn_const, fun y hy h => absurd (show ℓ y < a from hy) (not_lt.2 h)⟩
  · let P := ↥(LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    let π : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ℓ.smulRight e
    have hπ : ∀ y, π y ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := fun y => by simp [π, he]
    let toP : E →L[ℝ] P := π.codRestrict _ hπ
    let emb : P × ℝ →L[ℝ] E :=
      ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL.comp (ContinuousLinearMap.fst ℝ P ℝ)) +
        (ContinuousLinearMap.snd ℝ P ℝ).smulRight e
    have hemb : ∀ y, emb (toP y, ℓ y) = y := fun y => by
      change (π y : E) + ℓ y • e = y
      simp [π]
    have hℓemb : ∀ q : P × ℝ, ℓ (emb q) = q.2 := fun q => by
      have hq : ℓ (q.1 : E) = 0 := q.1.2
      simp [emb, he, hq]
    have hne : emb (toP x, a) = x := by
      rw [← heq]
      exact hemb x
    have hpre : emb ⁻¹' U ∈ 𝓝 (toP x, a) := by
      refine emb.continuous.continuousAt.preimage_mem_nhds ?_
      rwa [hne]
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
    obtain ⟨g, hg, hgf⟩ := exists_contDiffOn_extension_strip_of_convex
      (S := Metric.closedBall (toP x) r) (convex_closedBall _ _)
      ⟨toP x, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
      Metric.isClosed_closedBall (show a < a + r by linarith) (f := f ∘ emb) (by
        refine hf.comp emb.contDiff.contDiffOn fun q hq => ?_
        refine ⟨hball ?_, ?_⟩
        · rw [Metric.mem_closedBall, Prod.dist_eq]
          refine max_le hq.1 ?_
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [hq.2.1, hq.2.2]
        · show a ≤ ℓ (emb q)
          rw [hℓemb]
          exact hq.2.1)
    refine ⟨fun y => g (toP y, ℓ y), (fun y => (toP y, ℓ y)) ⁻¹'
      (Metric.ball (toP x) r ×ˢ Ioo (a - r) (a + r)),
      (Metric.isOpen_ball.prod isOpen_Ioo).preimage (toP.continuous.prodMk ℓ.continuous),
      ⟨Metric.mem_ball_self hr, by constructor <;> linarith⟩,
      hg.comp (toP.contDiff.prodMk ℓ.contDiff).contDiffOn
        fun y hy => ⟨Metric.ball_subset_closedBall hy.1, mem_univ _⟩,
      fun y hy hay => ?_⟩
    show g (toP y, ℓ y) = f y
    rw [hgf _ (Metric.ball_subset_closedBall hy.1) _ ⟨hay, hy.2.2.le⟩, Function.comp_apply, hemb]
  · exact ⟨f, interior U ∩ {y | a < ℓ y},
      isOpen_interior.inter (isOpen_lt continuous_const ℓ.continuous),
      ⟨mem_interior_iff_mem_nhds.2 hU, hgt⟩,
      hf.mono fun y hy => ⟨interior_subset hy.1, le_of_lt (show a < ℓ y from hy.2)⟩,
      fun _ _ _ => rfl⟩

/-- **Extension across a hypersurface, locally.**  Let `ρ` be smooth near `x` with non-zero
differential at `x`.  A map which is smooth on the part `0 ≤ ρ` of a neighbourhood of `x`
agrees there, near `x`, with a map which is smooth on an open set around `x`. -/
theorem exists_contDiffOn_extension_of_regular {ρ : E → ℝ} {W : Set E} (hW : IsOpen W) {x : E}
    (hx : x ∈ W) (hρ : ContDiffOn ℝ ∞ ρ W) {v : E} (hv : fderiv ℝ ρ x v ≠ 0)
    {f : E → V} {U : Set E} (hU : U ∈ 𝓝 x) (hf : ContDiffOn ℝ ∞ f (U ∩ {y | 0 ≤ ρ y})) :
    ∃ (g : E → V) (O : Set E), IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ y ∈ O, 0 ≤ ρ y → g y = f y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set ℓ := fderiv ℝ ρ x with hℓ
  set e : E := (ℓ v)⁻¹ • v with he'
  have he : ℓ e = 1 := by rw [he', map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  -- coordinates in which the hypersurface is a hyperplane
  let G : E → E := fun y => y + (ρ y - (ℓ y - ℓ x)) • e
  have hG : ContDiffOn ℝ ∞ G W := contDiffOn_id.add
    ((hρ.sub (ℓ.contDiff.sub contDiff_const).contDiffOn).smul contDiffOn_const)
  have hd : HasFDerivAt G ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
    have h1 : HasFDerivAt ρ ℓ x :=
      ((hρ.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) x).add
      ((h1.sub (ℓ.hasFDerivAt.sub_const (ℓ x))).smul_const e)
    refine h2.congr_fderiv ?_
    ext w
    simp
  obtain ⟨Γ, hxΓ, hΓW, hΓG, hΓs, hΓs'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hW hx hG hd
  have hkey : ∀ y, ℓ (G y) = ρ y + ℓ x := fun y => by
    simp only [G, map_add, map_smul, smul_eq_mul, he]
    ring
  have hnhds : Γ.target ∩ Γ.symm ⁻¹' U ∈ 𝓝 (Γ x) :=
    inter_mem (Γ.open_target.mem_nhds (Γ.map_source hxΓ))
      ((Γ.symm.continuousAt (Γ.map_source hxΓ)).preimage_mem_nhds
        (by rwa [Γ.left_inv hxΓ]))
  obtain ⟨g, O, hO, hxO, hg, hgf⟩ := exists_contDiffOn_extension_halfSpace_nhds ℓ he
    (a := ℓ x) (f := f ∘ Γ.symm) (x := Γ x) (by
      refine hf.comp (hΓs'.mono fun z hz => hz.1.1) fun z hz => ⟨hz.1.2, ?_⟩
      have h := hz.2
      rw [← Γ.right_inv hz.1.1, hΓG] at h
      simp only [mem_ofPred_eq, hkey] at h
      show 0 ≤ ρ (Γ.symm z)
      linarith) hnhds
  refine ⟨g ∘ Γ, Γ.source ∩ Γ ⁻¹' O, Γ.isOpen_inter_preimage hO, ⟨hxΓ, hxO⟩,
    hg.comp (hΓs.mono inter_subset_left) fun y hy => hy.2, fun y hy hρy => ?_⟩
  show g (Γ y) = f y
  rw [hgf _ hy.2 (by rw [hΓG, hkey]; linarith), Function.comp_apply, Γ.left_inv hy.1]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **Local extensions give a global one.**  If near each point of a closed set a map agrees on
the set with a smooth map, then it agrees on the set with a smooth map defined everywhere. -/
theorem exists_contMDiff_eqOn_of_local {C : Set M} (hC : IsClosed C) {f : M → V'}
    (hloc : ∀ x ∈ C, ∃ U ∈ 𝓝 x, ∃ g : M → V', ContMDiffOn I 𝓘(ℝ, V') ∞ g U ∧ EqOn g f (U ∩ C)) :
    ∃ F : M → V', ContMDiff I 𝓘(ℝ, V') ∞ F ∧ EqOn F f C := by
  classical
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := I) (n := (⊤ : ℕ∞))
    (t := fun x => if x ∈ C then {f x} else univ)
    (fun x => by split_ifs; exacts [convex_singleton _, convex_univ])
    fun x => by
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, g, hg, hgf⟩ := hloc x hx
        refine ⟨U, hU, g, hg, fun y hy => ?_⟩
        split_ifs with h
        exacts [hgf ⟨hy, h⟩, mem_univ _]
      · exact ⟨Cᶜ, hC.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
          fun y hy => by rw [if_neg hy]; exact mem_univ _⟩
  refine ⟨F, F.contMDiff, fun x hx => ?_⟩
  simpa [hx] using hF x

end SeeleyExtension
