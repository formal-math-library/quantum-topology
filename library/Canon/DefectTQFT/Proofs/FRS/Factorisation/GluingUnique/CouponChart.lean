/-
Flat charts round the coupons of a graph in a bordism.
-/
import Canon.DGGPR.Proofs.Operations.Basic
import Canon.Lemmas.DefectTQFT.Manifold.InverseNearCompact
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# Charts round coupons

A coupon of a graph in a bordism is the square `[0, 1]² × {0}` of a chart of the bordism, up to a
homeomorphism of the square that keeps its two bases.

## Main results

* `DefectTQFT.FRS.exists_couponChart`: the chart.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter Function
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {W : BordismB S.surface T.surface}

/-- The space round a smooth square, thickened along its normal. -/
def thicken (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  κ z.1 + z.2 • chartNormal κ z.1

theorem contDiff_thicken {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (thicken κ) :=
  (hκ.comp contDiff_fst).add (contDiff_snd.smul ((contDiff_chartNormal hκ).comp contDiff_fst))

theorem bijective_fderiv_thicken {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) {u : ℝ × ℝ}
    (hi : Injective (fderiv ℝ κ u)) : Bijective (fderiv ℝ (thicken κ) (u, 0)) := by
  have h1 : HasFDerivAt κ (fderiv ℝ κ u) u := (hκ.differentiable (by simp) u).hasFDerivAt
  have h2 : HasFDerivAt (chartNormal κ) (fderiv ℝ (chartNormal κ) u) u :=
    ((contDiff_chartNormal hκ).differentiable (by simp) u).hasFDerivAt
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (u, (0 : ℝ)) :=
    hasFDerivAt_fst
  have h := (h1.comp (u, (0 : ℝ)) hfst).add
    ((hasFDerivAt_snd (p := (u, (0 : ℝ)))).smul (h2.comp (u, (0 : ℝ)) hfst))
  have hinj : Injective (fderiv ℝ (thicken κ) (u, 0)) := by
    rw [show fderiv ℝ (thicken κ) (u, 0) = _ from h.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨⟨x, y⟩, n⟩ := v
    have e : fderiv ℝ κ u (x, y) + n • chartNormal κ u = 0 := by simpa using hv
    have hab : LinearIndependent ℝ ![fderiv ℝ κ u (1, 0), fderiv ℝ κ u (0, 1)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      rw [← map_smul, ← map_smul, ← map_add] at hst
      have := hi (hst.trans (map_zero _).symm)
      simpa using this
    have exy : fderiv ℝ κ u (x, y) = x • fderiv ℝ κ u (1, 0) + y • fderiv ℝ κ u (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hn : n = 0 := by
      have e' := congrArg (det3Last (fderiv ℝ κ u (1, 0)) (fderiv ℝ κ u (0, 1))) e
      rw [exy] at e'
      simp only [map_add, map_smul, det3Last_apply, det3_self_outer, det3_self_right, smul_eq_mul,
        mul_zero, zero_add, map_zero] at e'
      exact (mul_eq_zero.1 e').resolve_right (det3_cross3_pos hab).ne'
    rw [hn, zero_smul, add_zero] at e
    exact Prod.ext (hi (e.trans (map_zero _).symm)) hn
  exact ⟨hinj, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
    (show Injective (fderiv ℝ (thicken κ) (u, 0) : (ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) from hinj))⟩

/-- **The chart round a coupon.** -/
theorem exists_couponChart (G : CobordismGraph (S := S) (S' := T) W)
    {w : (unitSquare → W.carrier) × Arrow C} (hw : w ∈ G.figure.2) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ((ℝ × ℝ) × ℝ) W.carrier ∞)
      (ρ : unitSquare ≃ₜ unitSquare),
      (∀ u ∈ unitSquare, (u, (0 : ℝ)) ∈ Φ.source) ∧ (∀ a, w.1 a = Φ ((ρ a : ℝ × ℝ), 0)) ∧
      ∀ a, ((ρ a : ℝ × ℝ).2 = 0 ↔ (a : ℝ × ℝ).2 = 0) ∧
        ((ρ a : ℝ × ℝ).2 = 1 ↔ (a : ℝ × ℝ).2 = 1) := by
  obtain ⟨hne, w₀, ⟨c, rfl⟩, -, ρ, hρ, hbase, -⟩ := (G.mem_figure_snd_iff w).1 hw
  set κ := G.diagram.plaque c with hκdef
  have hκ : ContDiff ℝ ∞ κ := G.diagram.plaque_contDiff c
  set K : Set ((ℝ × ℝ) × ℝ) := (fun u => (u, (0 : ℝ))) '' unitSquare
  have hK : IsCompact K := by
    refine IsCompact.image ?_ (continuous_id.prodMk continuous_const)
    exact isCompact_Icc.prod isCompact_Icc
  have hnhd : ∀ u ∈ unitSquare, thicken κ (u, 0) ∈ G.nhd := fun u hu => by
    simp only [thicken, zero_smul, add_zero]
    exact G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, u, hu, rfl⟩),
      G.diagram.plaque_mem_openCube c u hu⟩
  set f := G.chart hne ∘ thicken κ
  set U := interior {z | thicken κ z ∈ G.nhd ∧ Bijective (fderiv ℝ (thicken κ) z)}
  have hKU : K ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)
    · exact (contDiff_thicken hκ).continuous.continuousAt.preimage_mem_nhds
        (G.isOpen_nhd.mem_nhds (hnhd u hu))
    · have hb : Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (thicken κ) (u, 0)) := by
        rw [mfderiv_eq_fderiv]
        exact bijective_fderiv_thicken hκ (G.diagram.plaque_immersion c u hu)
      exact (Manifold.eventually_bijective_mfderiv
        ((contDiff_thicken hκ).contMDiff.contMDiffAt.of_le (by simp)) hb).mono fun z hz => by
          rwa [mfderiv_eq_fderiv] at hz
  have hloc : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ∞ f z := by
    intro z hz
    have hd : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ∞ f y := fun y hy =>
      ((G.contMDiffOn_chart hne).contMDiffAt (G.isOpen_nhd.mem_nhds (interior_subset hy).1)).comp y
        (contDiff_thicken hκ).contMDiff.contMDiffAt
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ((isOpen_interior.eventually_mem hz).mono hd) ?_
    rw [mfderiv_comp z
      (((G.contMDiffOn_chart hne).contMDiffAt
        (G.isOpen_nhd.mem_nhds (interior_subset hz).1)).mdifferentiableAt (by simp))
      ((contDiff_thicken hκ).contMDiff.mdifferentiable (by simp) z)]
    refine (Manifold.Orientation.PreservesAt.bijective_mfderiv
      (G.preservesAt_chart hne _ (interior_subset hz).1)).comp ?_
    rw [mfderiv_eq_fderiv]
    exact (interior_subset hz).2
  have hinj : InjOn f K := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ e
    have e' := G.injOn_chart hne (hnhd u hu) (hnhd u' hu') e
    simp only [thicken, zero_smul, add_zero] at e'
    rw [(G.diagram.plaque_injective c c u u' hu hu' e').2]
  obtain ⟨Φ, hKΦ, -, hΦ⟩ :=
    exists_partialDiffeomorph_near_compact hK hinj isOpen_interior hKU hloc
  refine ⟨Φ, ρ, fun u hu => hKΦ ⟨u, hu, rfl⟩, fun a => ?_, hbase⟩
  rw [hρ, hΦ]
  simp [f, thicken, hκdef]

end DefectTQFT.FRS
