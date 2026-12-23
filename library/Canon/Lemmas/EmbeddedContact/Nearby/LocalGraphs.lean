/-
Surfaces that are nearly tangent to a holomorphic curve are locally graphs over it.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.EmbeddedContact.Nearby.TangentPlanes

/-!
# Local graphs

## Main results

* `EmbeddedContact.IsNearlyTangent.exists_localGraph`: a surface that is nearly tangent to a
  holomorphic curve is near the point the graph of a function.
-/

universe u

open FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {E : TangentBundle (𝓡 3) M → M} {u v : Parametrisation M} {f : u.Domain → ℝ × Space}
  {Y : u.Domain → ℂ} {ρ : ℝ} {z : u.Domain} {w : ℂ} {ζ : v.Domain}

/-- **Nearly tangent surfaces** are locally graphs. -/
theorem IsNearlyTangent.exists_localGraph (ht : IsNearlyTangent α J E u f Y v ρ z w ζ)
    (hG : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w))
    (hN : (normalDeriv α J E u f Y z w).IsInvertible) (hY : Y z ≠ 0)
    [IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain]
    (hv : ∀ᶠ ζ' in 𝓝 ζ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map ζ')
    (h : v.map ζ = (constantMove α J E u f w).map z) :
    ∃ s : u.Domain → v.Domain × ℂ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ s z ∧
      s z = (ζ, w) ∧ ∀ᶠ q : u.Domain × v.Domain × ℂ in 𝓝 (z, ζ, w),
        v.map q.2.1 = (constantMove α J E u f q.2.2).map q.1 ↔ q.2 = s q.1 := by
  set G := fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1
  have hvc := hv.self_of_nhds.continuousAt
  have hvs : ∀ᶠ ζ' in 𝓝 ζ, v.map ζ' ∈ hG.localInverse.source :=
    hvc.eventually_mem (h ▸ hG.localInverse.open_source.mem_nhds hG.localInverse_mem_source)
  -- the surface in the coordinates given by the curve and its normal discs
  let K : v.Domain → u.Domain × ℂ := fun ζ' => hG.localInverse (v.map ζ')
  have hKζ : K ζ = (z, w) := by
    dsimp only [K]
    rw [h]
    exact hG.localInverse_left_inv hG.localInverse_mem_target
  have hK : ∀ᶠ ζ' in 𝓝 ζ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ K ζ' := by
    filter_upwards [hv, hvs] with ζ' h1 h2
    exact (hG.localInverse_contMDiffOn.contMDiffAt
      (hG.localInverse.open_source.mem_nhds h2)).comp ζ' h1
  have hGK : G ∘ K =ᶠ[𝓝 ζ] v.map := hvs.mono fun ζ' h1 => hG.localInverse_right_inv h1
  have hKd := hK.self_of_nhds.mdifferentiableAt (by simp)
  obtain ⟨A, L, -, hA⟩ := ht
  let D : ℂ →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) K ζ
  have hd (a : ℂ) : (D a).1 = Y z * A a := by
    have h1 : (show ℂ × ℂ →L[ℝ] ℝ × Space from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, ℝ).prod (𝓡 3)) G (K ζ)) (D a) = curveDeriv v ζ a := by
      have h2 := (hKζ ▸ hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ hKd.hasMFDerivAt
      rw [← mfderiv_map (hv.self_of_nhds.mdifferentiableAt (by simp)), ← hGK.mfderiv_eq, h2.mfderiv]
      rfl
    rw [hKζ] at h1
    have h2 := mfderiv_constantMove (Y := Y) (hG.mdifferentiableAt (by simp)) ((D a).1 / Y z)
      (D a).2
    rw [mul_div_cancel₀ _ hY] at h2
    have h3 := congrArg Prod.fst (hN.injective (h2.symm.trans (h1.trans (hA a))))
    exact (div_eq_iff hY).1 h3 |>.trans (mul_comm _ _)
  let Z : v.Domain → u.Domain := fun ζ' => (K ζ').1
  have hZ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Z ζ := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (hK.mono fun ζ' h => h.fst) ?_
    have h1 := ((hasMFDerivAt_fst (K ζ)).comp ζ hKd.hasMFDerivAt).mfderiv
    exact (congrArg Bijective (funext fun a : ℂ => (DFunLike.congr_fun h1 a).trans (hd a))).mpr
      ((mulLeft_bijective₀ _ hY).comp A.bijective)
  have hZζ : Z ζ = z := congrArg Prod.fst hKζ
  have hiζ : hZ.localInverse z = ζ := hZζ ▸ hZ.localInverse_left_inv hZ.localInverse_mem_target
  have hi : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ hZ.localInverse z := hZζ ▸ hZ.localInverse_contMDiffAt
  refine ⟨fun z' => (hZ.localInverse z', (K (hZ.localInverse z')).2), hi.prodMk ?_, ?_, ?_⟩
  · exact ContMDiffAt.comp z (g := fun ζ' => (K ζ').2) (hiζ.symm ▸ hK.self_of_nhds.snd) hi
  · simp only [hiζ, hKζ]
  have h1 : ∀ᶠ q : u.Domain × v.Domain × ℂ in 𝓝 (z, ζ, w),
      v.map q.2.1 ∈ hG.localInverse.source ∧ q.2.1 ∈ hZ.localInverse.target :=
    ((continuous_fst.comp continuous_snd).tendsto (z, ζ, w)).eventually (p := fun ζ' =>
      v.map ζ' ∈ hG.localInverse.source ∧ ζ' ∈ hZ.localInverse.target)
        (hvs.and (hZ.localInverse.open_target.mem_nhds hZ.localInverse_mem_target))
  have h2 : ∀ᶠ q : u.Domain × v.Domain × ℂ in 𝓝 (z, ζ, w), q.1 ∈ hZ.localInverse.source :=
    continuous_fst.continuousAt.eventually_mem
      (hZ.localInverse.open_source.mem_nhds (hZζ ▸ hZ.localInverse_mem_source))
  have h3 : ∀ᶠ q : u.Domain × v.Domain × ℂ in 𝓝 (z, ζ, w), (q.1, q.2.2) ∈ hG.localInverse.target :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.eventually_mem
      (hG.localInverse.open_target.mem_nhds hG.localInverse_mem_target)
  filter_upwards [h1, h2, h3] with q ⟨h4, h1⟩ h2 h3
  refine ⟨fun h5 => ?_, fun h5 => ?_⟩
  · have h6 : K q.2.1 = (q.1, q.2.2) := by
      dsimp only [K]
      rw [h5]
      exact hG.localInverse_left_inv h3
    have h7 : hZ.localInverse q.1 = q.2.1 := by
      rw [← hZ.localInverse_left_inv h1]
      exact congrArg hZ.localInverse (congrArg Prod.fst h6).symm
    simp only [h7, h6]
  · have h6 : hZ.localInverse q.1 = q.2.1 := (congrArg Prod.fst h5).symm
    have h7 : K q.2.1 = (q.1, q.2.2) :=
      Prod.ext (h6 ▸ hZ.localInverse_right_inv h2) (h6 ▸ (congrArg Prod.snd h5).symm)
    exact (hG.localInverse_right_inv h4).symm.trans (congrArg G h7)

end EmbeddedContact
