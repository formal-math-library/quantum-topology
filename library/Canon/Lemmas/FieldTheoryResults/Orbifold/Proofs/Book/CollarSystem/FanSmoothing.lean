/-
A motion of a surface that makes the triangles of a flag complex smooth.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.OpenCoverAtlas
import Canon.Lemmas.Port.Manifold.Surface.IsotopicDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing.Family

/-!
# Smoothing a flag complex

The fan charts of a flag complex on a closed surface form a smooth atlas in which every closed
triangle is smooth.  The identity is isotopic to a diffeomorphism from that structure to the
given one, and the isotopy carries the complex to one with smooth triangles.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.exists_smooth_motion`: the motion.
-/

open Set Function Filter
open scoped Manifold Topology ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

section Motion

variable {X S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [TopologicalSpace S]
  [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A homeomorphism of closed surfaces is moved by a motion of the source to one that carries
germs of local diffeomorphisms to such germs. -/
theorem exists_motion_germs (b : X ≃ₜ S) :
    ∃ T : I → X → X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ s, Bijective (T s)) ∧
      (∀ x, T 0 x = x) ∧ ∀ (g : ℝ × ℝ → X) (z : ℝ × ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g z →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (b ∘ T 1 ∘ g) z := by
  obtain ⟨T, hT, hTb, hT0, -, hTd⟩ := Port.exists_motion_localDiffeomorphAt (J := 𝓡 2) b
    (K := ∅) (C := univ) (U := univ) isClosed_empty (fun x hx => absurd hx (notMem_empty x))
    isCompact_univ
    (fun x _ => (Port.exists_complexChart x).imp fun _ h => ⟨h, subset_univ _⟩)
    (fun x _ => Port.exists_complexChart (b x))
  exact ⟨T, hT, hTb, hT0, fun g z hg =>
    hg.comp (K := 𝓡 2) (P := S) (hTd (g z) (.inr (mem_univ _)))⟩

end Motion

namespace FlagComplex

variable {F : Type} [Finite F] {S : BordismB.ClosedOrientedManifold 2}

/-- **Flag complexes are smoothed by isotopies.**  A motion of the surface from the identity
takes every closed triangle to the image of a germ, at each of its points, of a local
diffeomorphism of the plane of the weights at the colours `1` and `2`. -/
theorem exists_smooth_motion (K : FlagComplex S.carrier F) :
    ∃ H : C(I × S.carrier, S.carrier), (∀ x, H (0, x) = x) ∧
      (∀ t, Bijective fun x => H (t, x)) ∧
      ∀ (f : F) (y : stdSimplex ℝ (Fin 3)), ∃ g : ℝ × ℝ → S.carrier,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (y 1, y 2) ∧
          ∀ᶠ y' in 𝓝 y, g (y' 1, y' 2) = H (1, K.tri f y') := by
  rcases isEmpty_or_nonempty S.carrier with hS | hS
  · exact ⟨ContinuousMap.snd, fun x => rfl, fun t => bijective_id,
      fun f y => isEmptyElim (K.tri f y)⟩
  have hX : Port.HasPlaneCharts S.carrier :=
    Port.hasPlaneCharts_of_manifoldInterior_eq_univ Port.manifoldInterior_eq_univ_of_chartedSpace
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let U : {χ // K.IsFanChart χ} → Set (EuclideanSpace ℝ (Fin 2)) := fun i => r.symm ⁻¹' i.1.target
  let param : {χ // K.IsFanChart χ} → EuclideanSpace ℝ (Fin 2) → S.carrier :=
    fun i a => i.1.symm (r.symm a)
  have hat : Manifold.IsOpenCoverAtlas (𝓡 2) ∞ U param := by
    refine ⟨fun i => i.1.open_target.preimage r.symm.continuous,
      fun i a ha b hb h => r.symm.injective (i.1.symm.injOn ha hb h),
      fun i => i.1.continuousOn_symm.comp r.symm.continuous.continuousOn fun a ha => ha,
      fun i V hV => ?_, fun x => ?_, fun i j a ha b hb hab => ?_⟩
    · rw [domRestrict_eq, image_comp, show param i = i.1.symm ∘ r.symm from rfl, image_comp]
      exact i.1.isOpen_image_symm_of_subset_target
        (r.symm.toHomeomorph.isOpenMap _
          ((i.1.open_target.preimage r.symm.continuous).isOpenMap_subtype_val V hV))
        (image_subset_iff.2 (Subtype.coe_image_subset _ _))
    · obtain ⟨f, y, rfl⟩ := K.surjective x
      obtain ⟨B, hB, hy, -⟩ := K.exists_baseChart hX f y
      exact ⟨⟨B, hB⟩, r (B (K.tri f y)), by simp [U, B.map_source hy],
        by simp [param, B.left_inv hy]⟩
    · have hxi : param i a ∈ i.1.source := i.1.map_target ha
      have hxj : param i a ∈ j.1.source := hab ▸ j.1.map_target hb
      have hreg : Port.IsRegularAt (j.1 ∘ i.1.symm) (r.symm a) := by
        have := isRegularAt_change hX i.2 j.2 hxi hxj
        rwa [show i.1 (param i a) = r.symm a from i.1.right_inv ha] at this
      refine ⟨fun z => r (j.1 (param i z)), ?_, ?_, ?_⟩
      · rw [contMDiffAt_iff_contDiffAt]
        exact r.contDiff.contDiffAt.comp a (hreg.contDiffAt.comp a r.symm.contDiff.contDiffAt)
      · show r (j.1 (param i a)) = b
        rw [hab, show j.1 (param j b) = r.symm b from j.1.right_inv hb, r.apply_symm_apply]
      · have hc : ContinuousAt (param i) a :=
          (i.1.continuousAt_symm ha).comp r.symm.continuous.continuousAt
        filter_upwards [hc.eventually_mem (j.1.open_source.mem_nhds hxj)] with z hz
        simp only [U, param, mem_preimage, r.symm_apply_apply]
        exact ⟨j.1.map_source hz, j.1.left_inv hz⟩
  obtain ⟨T, hT, hTb, hT0, hTd⟩ := @exists_motion_germs S.carrier S.carrier _ _ _
    hat.chartedSpace hat.isManifold _ _ _ _ (Homeomorph.refl S.carrier)
  refine ⟨⟨fun p => T p.1 p.2, hT⟩, hT0, hTb, fun f y => ?_⟩
  obtain ⟨B, hB, hy, -⟩ := K.exists_baseChart hX f y
  obtain ⟨D, hD⟩ := hB.exists_formula
  have hyD : y ∈ D.domain f := (hD.mem_source f y).1 hy
  refine ⟨fun z => T 1 (param ⟨B, hB⟩ (r (D.germ f z))), ?_, ?_⟩
  · have hr : Port.IsRegularAt (fun z => r (D.germ f z)) (y 1, y 2) :=
      Port.IsRegularAt.comp (g := r) (f := D.germ f)
        (Port.IsRegularAt.of_hasFDerivAt r.contDiff.contDiffAt
          r.toContinuousLinearEquiv.hasFDerivAt r.bijective) (hD.isRegularAt_germ hyD)
    have hsmooth : ContDiff ℝ ∞ fun z => r (D.germ f z) := by
      have hc : ContDiff ℝ ∞ fun z => sideCoord D.colour (fanWeights z) :=
        contDiff_iff_contDiffAt.2 fun z => (isRegularAt_sideCoord D.colour z).contDiffAt
      exact r.contDiff.comp (contDiff_const.mul
        ((contDiff_edgeForm hD.contDiff_profile _).comp hc))
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun z => r (D.germ f z)) (y 1, y 2) :=
      Port.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
        (contMDiff_iff_contDiff.2 hsmooth).contMDiffOn (mem_univ _)
        (by rw [mfderiv_eq_fderiv]; exact hr.bijective)
    have hmem : r (D.germ f (y 1, y 2)) ∈ U ⟨B, hB⟩ := by
      show r.symm (r _) ∈ B.target
      rw [r.symm_apply_apply, SideFormula.germ, fanWeights_eq, ← hD.apply_eq f y hyD]
      exact B.map_source hy
    refine hTd (param ⟨B, hB⟩ ∘ fun z => r (D.germ f z)) (y 1, y 2) ?_
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier := hat.chartedSpace
    exact h1.comp (K := 𝓡 2) (P := S.carrier) (hat.isLocalDiffeomorphAt _ hmem)
  · filter_upwards [(hD.isOpen_domain f).mem_nhds hyD] with y' hy'
    show T 1 _ = T 1 _
    refine congrArg (T 1) ?_
    show B.symm (r.symm (r (D.germ f (y' 1, y' 2)))) = _
    rw [r.symm_apply_apply, SideFormula.germ, fanWeights_eq, ← hD.apply_eq f y' hy']
    exact B.left_inv ((hD.mem_source f y').2 hy')

end FlagComplex

end FieldTheoryResults.Orbifold
