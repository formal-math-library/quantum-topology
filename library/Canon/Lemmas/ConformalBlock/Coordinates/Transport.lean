/-
Conformal blocks do not depend on the local coordinates.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Coordinates.Intertwiner

/-!
# Conformal blocks in other coordinates

Two systems of local coordinates at the same marked points differ at each point by a change of
variable of the Laurent series.  If every change of variable has an intertwiner on each module,
the tensor product of the intertwiners carries the relations of the first system to those of the
second, so the spaces of conformal blocks are isomorphic.

## Main results

* `CFT.exists_map_conformalRelations_eq`: the relations in two systems of coordinates.
* `CFT.nonempty_equiv_conformalBlocks_of_point_eq`: the spaces of conformal blocks are isomorphic.
* `CFT.nonempty_equiv_conformalBlocks_of_highestWeight`: the case of irreducible highest weight
  modules of non-critical level.
-/

open scoped TensorProduct Manifold ContDiff Topology
open Filter LieAlgebra LaurentSeries Module

noncomputable section

namespace CFT

namespace InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  (P P' : InsertionData X ι)

/-- A coordinate at a point vanishes there, so its inverse sends `0` to the point. -/
theorem coord_symm_zero (i : ι) : (P.coord i).symm 0 = P.point i := by
  conv_lhs => rw [← (P.2 i).2.2]
  exact (P.coord i).left_inv (P.2 i).2.1

/-- The change from one coordinate to another at the same point. -/
theorem analyticAt_coord_comp_coord_symm (hpt : ∀ i, P'.point i = P.point i) (i : ι) :
    AnalyticAt ℂ (P.coord i ∘ (P'.coord i).symm) 0 ∧
      (P.coord i ∘ (P'.coord i).symm) 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), (P'.coord i).symm s ∈ (P.coord i).source ∧ s ∈ (P'.coord i).target := by
  have h0 : (0 : ℂ) ∈ (P'.coord i).target := (P'.2 i).2.2 ▸ (P'.coord i).map_source (P'.2 i).2.1
  have hsymm : (P'.coord i).symm 0 = P.point i := (P'.coord_symm_zero i).trans (hpt i)
  have hcont := (P'.coord i).continuousAt_symm h0
  refine ⟨?_, by rw [Function.comp_apply, hsymm]; exact (P.2 i).2.2, ?_⟩
  · set e := chartAt ℂ (P.point i)
    have h1 := P.analyticAt_coord_chart_symm i
    have h2 : AnalyticAt ℂ (e ∘ (P'.coord i).symm) 0 := by
      have := P'.analyticAt_chart_coord_symm i
      rwa [hpt i] at this
    refine (h1.comp_of_eq h2 (by rw [Function.comp_apply, hsymm])).congr ?_
    filter_upwards [hcont.preimage_mem_nhds
      (e.open_source.mem_nhds (hsymm.symm ▸ mem_chart_source ℂ _))] with s hs
    exact congrArg (P.coord i) (e.left_inv hs)
  · filter_upwards [hcont.preimage_mem_nhds
      ((P.coord i).open_source.mem_nhds (hsymm.symm ▸ (P.2 i).2.1)),
      (P'.coord i).open_target.mem_nhds h0] with s hs ht
    exact ⟨hs, ht⟩

/-- The change from one coordinate to another is invertible to first order. -/
theorem deriv_coord_comp_coord_symm_ne_zero (hpt : ∀ i, P'.point i = P.point i) (i : ι) :
    deriv (P.coord i ∘ (P'.coord i).symm) 0 ≠ 0 := by
  obtain ⟨hφ, hφ0, hmem⟩ := P.analyticAt_coord_comp_coord_symm P' hpt i
  obtain ⟨hψ, hψ0, -⟩ := P'.analyticAt_coord_comp_coord_symm P (fun j => (hpt j).symm) i
  have hid : (P'.coord i ∘ (P.coord i).symm) ∘ (P.coord i ∘ (P'.coord i).symm) =ᶠ[𝓝 0] id := by
    filter_upwards [hmem] with s hs
    simp only [Function.comp_apply, id_eq, (P.coord i).left_inv hs.1, (P'.coord i).right_inv hs.2]
  have h1 := ((hφ0.symm ▸ hψ : AnalyticAt ℂ (P'.coord i ∘ (P.coord i).symm)
    ((P.coord i ∘ (P'.coord i).symm) 0)).differentiableAt.hasDerivAt.comp 0
      hφ.differentiableAt.hasDerivAt).deriv
  rw [hid.deriv_eq, deriv_id] at h1
  exact fun h => by simp [h] at h1

end InsertionData

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (P P' : InsertionData X ι) (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))

/-- **The relations of conformal blocks in two systems of coordinates** at the same points
correspond under the tensor product of intertwiners of the changes of variable. -/
theorem exists_map_conformalRelations_eq (hpt : ∀ i, P'.point i = P.point i)
    (hint : ∀ i, ∀ σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ,
      (∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N) →
      (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 →
      ∃ G : H i ≃ₗ[ℂ] H i, ∀ f x w,
        G (AffineLaurent.loopAction (ρ i) f x w) =
          AffineLaurent.loopAction (ρ i) (σ f) x (G w)) :
    ∃ Φ : (⨂[ℂ] i, H i) ≃ₗ[ℂ] ⨂[ℂ] i, H i,
      (conformalRelations P ρ).map Φ.toLinearMap = conformalRelations P' ρ := by
  choose σ hσ hσ1 hexp using fun i => exists_algHom_isExpansionAtZero
    (P.analyticAt_coord_comp_coord_symm P' hpt i).1
    (P.analyticAt_coord_comp_coord_symm P' hpt i).2.1
    (P.deriv_coord_comp_coord_symm_ne_zero P' hpt i)
  choose G hG using fun i => hint i (σ i) (hσ i) (hσ1 i)
  set Φ := PiTensorProduct.congr G
  have hrange : Set.range P'.point = Set.range P.point := congrArg Set.range (funext hpt)
  have hcomm : ∀ (i : ι) (f : LaurentSeries ℂ) (x : g),
      Φ.toLinearMap ∘ₗ PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
          ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)))) =
        PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
          ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (σ i f ⊗ₜ x)))) ∘ₗ Φ.toLinearMap := by
    intro i f x
    show PiTensorProduct.map (fun j => (G j).toLinearMap) ∘ₗ _ =
      _ ∘ₗ PiTensorProduct.map (fun j => (G j).toLinearMap)
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp only [Function.update_self]
      exact LinearMap.ext fun w => hG j f x w
    · simp [Function.update_of_ne h]
  have hexp' : ∀ (f : X → ℂ) (i : ι) (c : LaurentSeries ℂ),
      c.IsExpansionAtZero (f ∘ (P.coord i).symm) →
      (σ i c).IsExpansionAtZero (f ∘ (P'.coord i).symm) := by
    intro f i c hc
    refine (hexp i hc).of_eventuallyEq ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (P.analyticAt_coord_comp_coord_symm P' hpt i).2.2] with s hs
    exact congrArg f ((P.coord i).left_inv hs.1)
  refine ⟨Φ, le_antisymm ?_ ?_⟩
  · rw [conformalRelations, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨w, ⟨x, f, c, v, hf, hc, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨x, f, fun i => σ i (c i), Φ v, fun p hp => hf p (hrange ▸ hp),
      fun i => hexp' f i _ (hc i), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hcomm i (c i) x) v
  · rw [conformalRelations, Submodule.span_le]
    rintro w ⟨x, f, c', v, hf, hc', rfl⟩
    have hex : ∀ i, ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero (f ∘ (P.coord i).symm) := by
      intro i
      obtain ⟨hψ, hψ0, hmem⟩ :=
        P'.analyticAt_coord_comp_coord_symm P (fun j => (hpt j).symm) i
      refine exists_isExpansionAtZero_of_meromorphicAt (MeromorphicAt.congr
        ((show MeromorphicAt (f ∘ (P'.coord i).symm) ((P'.coord i ∘ (P.coord i).symm) 0) by
          rw [hψ0]; exact (hc' i).meromorphicAt).comp_analyticAt hψ) ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with s hs
      exact congrArg f ((P'.coord i).left_inv hs.1)
    choose c hc using hex
    have hσc : ∀ i, σ i (c i) = c' i := fun i => (hexp' f i _ (hc i)).eq_series (hc' i)
    refine ⟨∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
      ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (c i ⊗ₜ x)))) (Φ.symm v),
      Submodule.subset_span ⟨x, f, c, Φ.symm v, fun p hp => hf p (hrange.symm ▸ hp), hc, rfl⟩, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := LinearMap.congr_fun (hcomm i (c i) x) (Φ.symm v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      hσc] using h

variable [CompactSpace X] [ConnectedSpace X] [Nonempty ι]

/-- **Conformal blocks do not depend on the coordinates**, up to isomorphism. -/
theorem nonempty_equiv_conformalBlocks_of_point_eq (hpt : ∀ i, P'.point i = P.point i)
    (hint : ∀ i, ∀ σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ,
      (∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N) →
      (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 →
      ∃ G : H i ≃ₗ[ℂ] H i, ∀ f x w,
        G (AffineLaurent.loopAction (ρ i) f x w) =
          AffineLaurent.loopAction (ρ i) (σ f) x (G w)) :
    Nonempty (conformalBlocks P' ρ ≃ₗ[ℂ] conformalBlocks P ρ) := by
  obtain ⟨Φ, hΦ⟩ := exists_map_conformalRelations_eq P P' ρ hpt hint
  refine ⟨LinearEquiv.ofSubmodules Φ.dualMap (conformalBlocks P' ρ) (conformalBlocks P ρ) ?_⟩
  ext ψ
  simp only [conformalBlocks, ← hΦ, Submodule.mem_map, Submodule.mem_dualAnnihilator,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨φ, hφ, rfl⟩ w hw
    exact hφ _ ⟨w, hw, rfl⟩
  · intro hψ
    refine ⟨Φ.symm.dualMap ψ, ?_, LinearMap.ext fun w => by simp [LinearEquiv.dualMap_apply]⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa [LinearEquiv.dualMap_apply] using hψ w hw

/-- **Coordinates and highest weight modules**: for irreducible smooth highest weight modules of a
level `ℓ` with `ℓ + h ≠ 0`, the Casimir being `2h`, the conformal blocks in two systems of
coordinates are isomorphic. -/
theorem nonempty_equiv_conformalBlocks_of_highestWeight (hpt : ∀ i, P'.point i = P.point i)
    {β : Type*} [Fintype β] [DecidableEq β] (hnd : κ.Nondegenerate) (b : Basis β ℂ g) {h : ℂ}
    (hcas : ∀ y : g, ∑ j, ⁅b j, ⁅κ.dualBasis hnd b j, y⁆⁆ = (2 * h) • y) (hℓ : ℓ + h ≠ 0)
    (hsm : ∀ i, AffineLaurent.IsSmoothModule (ρ i)) (v : ∀ i, H i) (hv : ∀ i, v i ≠ 0)
    (np : Submodule ℂ g)
    (hv0 : ∀ i, ∀ x ∈ np, AffineLaurent.loopAction (ρ i) 1 x (v i) = 0)
    (hvpos : ∀ i, ∀ f ∈ orderFrom ℂ 1, ∀ x, AffineLaurent.loopAction (ρ i) f x (v i) = 0)
    (hsing : ∀ i w, (∀ x ∈ np, AffineLaurent.loopAction (ρ i) 1 x w = 0) →
      (∀ f ∈ orderFrom ℂ 1, ∀ x, AffineLaurent.loopAction (ρ i) f x w = 0) →
      ∃ a : ℂ, w = a • v i)
    (hirr : ∀ i, ∀ T : Submodule ℂ (H i), (∀ u, ∀ w ∈ T, (ρ i).toLieHom u w ∈ T) →
      T = ⊥ ∨ T = ⊤) :
    Nonempty (conformalBlocks P' ρ ≃ₗ[ℂ] conformalBlocks P ρ) :=
  nonempty_equiv_conformalBlocks_of_point_eq P P' ρ hpt fun i σ hσ hσ1 =>
    AffineLaurent.exists_intertwiner_of_highestWeight (hsm i) hnd b hcas hℓ (hv i) (hv0 i)
      (hvpos i) (hsing i) (hirr i) σ hσ hσ1

end CFT
