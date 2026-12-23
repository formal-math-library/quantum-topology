import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.RelativeSmoothing
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# The orientation of a diffeomorphism isotopic to a piecewise differentiable homeomorphism

A diffeomorphism that is isotopic relative to the boundary to a homeomorphism preserves
orientation as soon as the homeomorphism, in every component, is differentiable at one interior
point with a differential that carries the one orientation to the other: both have one local
degree, and the local degree of the second is the sign of its differential there.

## Main results

* `DefectTQFT.RTDefect.preserves_of_isIsotopicToIdRel`
* `DefectTQFT.RTDefect.exists_diffeomorph_preserves_rel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace DefectTQFT.RTDefect

variable {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) N}

omit [T2Space N] in
/-- A diffeomorphism `d` preserves orientation if, for some isotopy `T` of the identity that
fixes the boundary, `d ∘ T⁻¹` has in every component an interior point at which its differential
carries the one orientation to the other. -/
theorem preserves_of_isIsotopicToIdRel (d : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N) {A : Set M}
    (hbd : (𝓡∂ 3).boundary M ⊆ A) (T : M ≃ₜ M) (hT : Canon.IsIsotopicToIdRel A T)
    (h : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (d ∘ T.symm) y ∧ o.PreservesAt o' (d ∘ T.symm) y) :
    o.Preserves o' d := by
  refine preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_
  obtain ⟨y, hy, hyint, hyd, hyo⟩ := h x
  -- the slices of the isotopy of the inverse
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hT.symm
  have hsymm : ∀ p, (F.symm p).1 = p.1 := fun p => by rw [← hF (F.symm p), F.apply_symm_apply]
  let Fs : I → M ≃ₜ M := fun s =>
    { toFun := fun z => (F (s, z)).2
      invFun := fun z => (F.symm (s, z)).2
      left_inv := fun z => by
        show (F.symm (s, (F (s, z)).2)).2 = z
        rw [show (s, (F (s, z)).2) = F (s, z) from Prod.ext (hF (s, z)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun z => by
        show (F (s, (F.symm (s, z)).2)).2 = z
        rw [show (s, (F.symm (s, z)).2) = F.symm (s, z) from Prod.ext (hsymm (s, z)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_right s))
      continuous_invFun :=
        continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right s)) }
  have hFs : Continuous fun p : I × M => Fs p.1 p.2 := continuous_snd.comp F.continuous
  have hfix : ∀ s, Fs s ∈ Homeomorph.fixing ((𝓡∂ 3).boundary M) := fun s z hz =>
    congrArg Prod.snd (hFA s z (hbd hz))
  have hint : ∀ s z, (𝓡∂ 3).IsInteriorPoint z → (𝓡∂ 3).IsInteriorPoint (Fs s z) := fun s z hz =>
    Surface.isInteriorPoint_of_mem_fixing_boundary (hfix s) hz
  have hT1 : ∀ z, Fs 1 z = T.symm z := fun z => congrArg Prod.snd (hF1 z)
  have hTsymm : o.HomeomorphPreserves o T.symm := by
    have h1 := Surface.homeomorphPreserves_of_isotopy (o := o) hFs
      (Homeomorph.ext fun z => congrArg Prod.snd (hF0 z)) hint 1
    rwa [show Fs 1 = T.symm from Homeomorph.ext hT1] at h1
  -- the orientation pushed along the diffeomorphism
  let o'' : Manifold.Orientation (𝓡∂ 3) N := o.comap d.symm (d.symm.contMDiff.of_le (by simp))
    fun z => (d.symm.mfderivToContinuousLinearEquiv (by simp) z).bijective
  have hd'' : ∀ z, o.PreservesAt o'' d z := fun z => by
    have h1 : o''.PreservesAt o d.symm (d z) := Manifold.Orientation.preserves_comap _ _ _ _ _
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right h1
      (show o''.PreservesAt o'' (d ∘ d.symm) (d z) from
        (o''.preservesAt_id (d z)).congr_of_eventuallyEq
          (Eventually.of_forall fun w => (d.apply_symm_apply w).symm))
      ((d.mdifferentiable (by simp)) _) ((d.symm.mdifferentiable (by simp)) _)
    rwa [d.symm_apply_apply] at h2
  have hh : o.HomeomorphPreserves o'' (T.symm.trans d.toHomeomorph) :=
    hTsymm.trans_of_isInteriorPoint (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun z _ => (d.mdifferentiable (by simp)) z) fun z _ => hd'' z)
      fun z hz => hT1 z ▸ hint 1 z hz
  obtain ⟨B, hB, hBo⟩ := hyo
  have hy'' : o.PreservesAt o'' (d ∘ T.symm) y :=
    BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves hh hyint hyd
      fun u v huv => B.injective ((hB u).trans (huv.trans (hB v).symm))
  obtain ⟨B', hB', hBo'⟩ := hy''
  have heq : o''.toFun (d (T.symm y)) = o'.toFun (d (T.symm y)) := by
    rw [show B' = B from LinearEquiv.ext fun v => (hB' v).trans (hB v).symm] at hBo'
    exact hBo'.symm.trans hBo
  -- the point of the component on which the diffeomorphism is compared
  refine ⟨T.symm y, ?_, ?_⟩
  · have hc : IsPreconnected (range fun s : I => Fs s y) :=
      isPreconnected_range (hFs.comp (Continuous.prodMk_left y))
    rw [connectedComponent_eq hy]
    exact hc.subset_connectedComponent ⟨0, congrArg Prod.snd (hF0 y)⟩ ⟨1, hT1 y⟩
  · obtain ⟨A', hA', hAo⟩ := hd'' (T.symm y)
    exact ⟨A', hA', hAo.trans heq⟩

variable [CompactSpace M] [CompactSpace N]

omit [CompactSpace N] in
/-- **Relative smoothing with orientations.**  A homeomorphism that is regular on a closed set
with the boundary inside and that has in every component an interior point at which its
differential carries the one orientation to the other is, after an isotopy fixing that set, an
orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_preserves_rel (e : M ≃ₜ N) {A : Set M} (hA : IsClosed A)
    (hbd : (𝓡∂ 3).boundary M ⊆ A)
    (hreg : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ e x)
    (h : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) e y ∧ o.PreservesAt o' e y) :
    ∃ (d : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N) (T : M ≃ₜ M),
      o.Preserves o' d ∧ Canon.IsIsotopicToIdRel A T ∧ (∀ x, d x = e (T x)) ∧
        ∀ x ∈ A, (d : M → N) =ᶠ[𝓝 x] e := by
  obtain ⟨d, T, hT, hdT, hde⟩ := exists_diffeomorph_rel e hA hbd hreg
  have he : (e : M → N) = d ∘ T.symm := funext fun z => by simp [hdT]
  refine ⟨d, T, preserves_of_isIsotopicToIdRel d hbd T hT fun x => ?_, hT, hdT, hde⟩
  obtain ⟨y, hy, hyint, hyd, hyo⟩ := h x
  exact ⟨y, hy, hyint, he ▸ hyd, he ▸ hyo⟩

end DefectTQFT.RTDefect

end
