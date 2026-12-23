/-
Flat connections on a slab of a collar with one level tuple.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTuple
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatMatch

/-!
# Matching on a slab

The loops of a level of a collar generate the fundamental group of a slab of heights about it.  So
two connections flat on the slab with the same tuple at the level differ on it by a gauge
transformation with value one at the base point of the level.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabMatch`: the gauge of a slab.
-/

noncomputable section

open Set Filter Function InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion Topology unitInterval

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)

/-- The tuple of a transport determines its holonomy. -/
theorem holonomyHom_eq_of_levelTuple_eq {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (heq : C.levelTuple τ = C.levelTuple τ') :
    τ.holonomyHom C.base = τ'.holonomyHom C.base := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := C.isStandard_generators.surjective z
  have hgen : ∀ j, τ.holonomyHom C.base (C.generators j) = τ'.holonomyHom C.base (C.generators j) :=
    fun j => unitaryMatrix_injective (congrFun heq j)
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((τ.holonomyHom C.base).comp _)
    ((τ'.holonomyHom C.base).comp _) fun p => ?_) w
  obtain ⟨i, k⟩ := p
  fin_cases k <;> simpa using hgen _

/-- The loops of a level generate the group of a slab about it. -/
theorem exists_slabLoops {l m r : ℝ} (hlm : l < m) (hmr : m < r) :
    ∃ ι : C(C.surface, ↥(C.heights (Ioo l r))), (∀ p, (ι p : M) = C.collar (p, m)) ∧
      Surjective (FundamentalGroup.map ι C.base) := by
  have : LocallyPathConnectedSpace C.surface :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface
  have : PathConnectedSpace C.surface :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcont : Continuous C.collar := C.isLocalDiffeomorph.contMDiff.continuous
  let h : (C.surface × ℝ) ≃ₜ range C.collar := (C.isLocalDiffeomorph.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective C.injective).isEmbedding.toHomeomorph
  let back : C(↥(C.heights (Ioo l r)), C.surface × ℝ) :=
    ⟨fun x => h.symm ⟨x.1, image_subset_range _ _ x.2⟩, by fun_prop⟩
  have hback : ∀ x, C.collar (back x) = x.1 := fun x =>
    congrArg Subtype.val (h.apply_symm_apply ⟨x.1, image_subset_range _ _ x.2⟩)
  have hmem : ∀ x, (back x).2 ∈ Ioo l r := fun x => by
    rw [← C.collar_mem_heights (p := (back x).1) (J := Ioo l r), Prod.mk.eta, hback x]
    exact x.2
  let ι : C(C.surface, ↥(C.heights (Ioo l r))) :=
    ⟨fun p => ⟨C.collar (p, m), C.collar_mem_heights.2 ⟨hlm, hmr⟩⟩, by fun_prop⟩
  refine ⟨ι, fun p => rfl, surjective_map_of_rightHomotopyInverse (ι := ι)
    (r := (⟨Prod.fst, continuous_fst⟩ : C(C.surface × ℝ, C.surface)).comp back) ?_ C.base⟩
  exact
    { toFun := fun q => ⟨C.collar ((back q.2).1, (1 - (q.1 : ℝ)) * m + q.1 * (back q.2).2),
        C.collar_mem_heights.2 ((convex_Ioo l r) ⟨hlm, hmr⟩ (hmem q.2)
          (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel 1 _))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp [ι])
      map_one_left := fun x => Subtype.ext (by simpa using hback x) }

/-- **Matching on a slab**: connections flat between two heights with the same tuple at a height
between differ there by a gauge transformation, one at the base point of that height. -/
theorem exists_slabMatch {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o') {l m r : ℝ}
    (hlm : l < m) (hmr : m < r) {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
    (hAf : ∀ z ∈ C.heights (Ioo l r), ∀ c, starCurvature e A c z = 0)
    (hBf : ∀ z ∈ C.heights (Ioo l r), ∀ c, starCurvature e B c z = 0)
    {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, m)) τ)
    (hτ' : IsFlatTransport e B (fun p => C.collar (p, m)) τ')
    (heq : C.levelTuple τ = C.levelTuple τ') :
    ∃ h : M → ℍ[ℝ], IsMatchOn e (C.heights (Ioo l r)) B A h ∧
      h (C.collar (C.base, m)) = 1 := by
  have hU : IsOpen (C.heights (Ioo l r)) := C.isOpen_heights isOpen_Ioo
  obtain ⟨ι, hι, hsurj⟩ := C.exists_slabLoops hlm hmr
  have hev : ∀ {D : Form M}, (∀ z ∈ C.heights (Ioo l r), ∀ c, starCurvature e D c z = 0) →
      ∀ z : ↥(C.heights (Ioo l r)), ∀ᶠ y in 𝓝 (z : M), ∀ c, starCurvature e D c y = 0 :=
    fun hD z => eventually_of_mem (hU.mem_nhds z.2) hD
  obtain ⟨ρ, hρ⟩ := exists_isFlatTransport_of_flat (X := ↥(C.heights (Ioo l r))) hA
    continuous_subtype_val (hev hAf)
  obtain ⟨ρ', hρ'⟩ := exists_isFlatTransport_of_flat (X := ↥(C.heights (Ioo l r))) hB
    continuous_subtype_val (hev hBf)
  have hfun : (fun p => C.collar (p, m)) = Subtype.val ∘ ι := funext fun p => (hι p).symm
  rw [hfun] at hτ hτ'
  have h1 : τ = ρ.comap ι := hτ.unique hA (continuous_subtype_val.comp ι.continuous)
    (fun p => hev hAf (ι p)) (hρ.comap ι)
  have h2 : τ' = ρ'.comap ι := hτ'.unique hB (continuous_subtype_val.comp ι.continuous)
    (fun p => hev hBf (ι p)) (hρ'.comap ι)
  obtain ⟨k, hk1, hks, hke⟩ := exists_gaugeTransform_of_holonomyHom hB hA hU
    (C.isConnected_heights (isConnected_Ioo (hlm.trans hmr))) hBf hAf hρ' hρ
    (x₀ := ι C.base) 1 fun γ => by
      obtain ⟨z, rfl⟩ := hsurj γ
      rw [← holonomyHom_comap ρ ι, ← holonomyHom_comap ρ' ι, ← h1, ← h2,
        C.holonomyHom_eq_of_levelTuple_eq heq, inv_one, one_mul, mul_one]
  refine ⟨fun y => (k y : ℍ[ℝ]), ⟨hks, fun y _ => CStarRing.norm_coe_unitary _, hke⟩, ?_⟩
  simp [← hι, hk1]

end FarTopology.InstantonClosed.Casson.CollarLayers

end
