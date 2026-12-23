/-
Local parametrisations and coordinates of the boundary of a surface.
-/
import Canon.Lemmas.Manifold.NeatCut.Chart
import Canon.Lemmas.OpenClosedTFT.Smoothing.CollarExtend

/-!
# Local parametrisations and coordinates of the boundary of a surface

## Main results

* `Manifold.isLocalDiffeomorphAt_boundary_of_velocity`: curves along the boundary.
* `Manifold.IsNeatAt.isLocalDiffeomorphAt_boundary`: neat functions.
-/

open Set Function Topology Manifold Filter Module OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

attribute [local instance] OpenClosedTFT.boundaryCurve OpenClosedTFT.isManifold_boundaryCurve

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N]

/-- A map of lines which is not zero is bijective. -/
theorem bijective_of_ne_zero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hV : finrank ℝ V = 1)
    (hW : finrank ℝ W = 1) {L : V →ₗ[ℝ] W} {v : V} (hv : L v ≠ 0) : Bijective L := by
  have h : Injective L := (injective_iff_map_eq_zero L).2 fun u hu => by
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV
      (show v ≠ 0 from fun h => hv (by simp [h])) u
    rw [map_smul, smul_eq_zero] at hu
    rw [hu.resolve_right hv, zero_smul]
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).1 h⟩

/-- A curve along the boundary of a surface whose velocity is not zero is a local parametrisation of
the boundary. -/
theorem isLocalDiffeomorphAt_boundary_of_velocity [T2Space N] [CompactSpace N]
    {γ : ℝ → (𝓡∂ 2).boundary N} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => (γ s).1) s)
    (hd : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => (γ s).1) t (1 : ℝ) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ t := by
  obtain ⟨c, hc, hci, hc0, -, -⟩ := exists_collar_boundary (F := N)
  have : Nonempty (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary N) := ⟨(halfLineMk 0, γ t)⟩
  have h1 : ∀ b : (𝓡∂ 2).boundary N, invFun c b.1 = (halfLineMk 0, b) := fun b => by
    conv_lhs => rw [← hc0 b]
    exact leftInverse_invFun hci _
  have hs : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ s := hγ.mono fun s hs => by
    have h2 := (isLocalDiffeomorphAt_invFun_apply hc hci (halfLineMk 0, γ s)).contMDiffAt
    rw [hc0] at h2
    have h3 := contMDiffAt_snd.comp s (h2.comp s hs)
    exact h3.congr_of_eventuallyEq (.of_forall fun s => (congrArg Prod.snd (h1 (γ s))).symm)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint hs
    ?_
  have h4 := mfderiv_comp t ((contMDiff_boundary_val (S := N)).mdifferentiableAt (by simp))
    (hs.self_of_nhds.mdifferentiableAt (by simp))
  refine bijective_of_ne_zero (V := ℝ) (W := EuclideanSpace ℝ (Fin 1)) (finrank_self ℝ)
    finrank_euclideanSpace_fin (L := (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).toLinearMap) (v := 1) fun h5 => hd ?_
  refine (DFunLike.congr_fun h4 (1 : ℝ)).trans ?_
  exact (congrArg (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary N → N) (γ t)) h5).trans
    (map_zero _)

/-- A neat function is a local coordinate of the boundary. -/
theorem IsNeatAt.isLocalDiffeomorphAt_boundary {h : N → ℝ} {b : (𝓡∂ 2).boundary N}
    (hb : IsNeatAt h b.1) (hh : ∀ᶠ y in 𝓝 b.1, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h y) :
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun b' : (𝓡∂ 2).boundary N => h b'.1) b := by
  have hs : ∀ᶠ b' : (𝓡∂ 2).boundary N in 𝓝 b,
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun b' : (𝓡∂ 2).boundary N => h b'.1) b' :=
    (continuous_subtype_val.continuousAt.eventually hh).mono fun b' hb' =>
      hb'.comp b' contMDiff_boundary_val.contMDiffAt
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint hs
    ?_
  obtain ⟨v, hv, hvh⟩ := hb
  let w : EuclideanSpace ℝ (Fin 1) := BoundaryStatement.dropZero 2 v
  have hw : (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary N → N) b w :
      EuclideanSpace ℝ (Fin 2)) = v :=
    (BoundaryChart.mfderiv_subtypeVal (n := 2) _
      (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 N) b w).trans
      (BoundaryChartChange.insertZero_dropZero_of_apply_zero (hv b.2))
  have h1 := mfderiv_comp b (hh.self_of_nhds.mdifferentiableAt (by simp))
    ((contMDiff_boundary_val (S := N)).mdifferentiableAt (x := b) (by simp))
  refine bijective_of_ne_zero (V := EuclideanSpace ℝ (Fin 1)) (W := ℝ) finrank_euclideanSpace_fin
    (finrank_self ℝ) (L := (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun b' : (𝓡∂ 2).boundary N => h b'.1) b :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap) (v := w) fun h2 => hvh ?_
  exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h b.1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) hw).symm.trans
    ((DFunLike.congr_fun h1 w).symm.trans h2)

end Manifold
