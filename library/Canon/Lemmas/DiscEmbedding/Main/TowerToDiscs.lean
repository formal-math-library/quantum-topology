/-
Flat discs from tower models placed on plumbed discs.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.TowerDiscs
import Canon.Lemmas.DiscEmbedding.Grope.Basic

/-!
# Flat discs from placed tower models

The first stages of collared discs lie in thin thickenings whose fibres may have been conjugated.
Tower models placed on them, continuing those thin thickenings over the circles, give flat
discs which over the boundary circles are the given thickenings squeezed in the fibres.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_placedModels`: the flat discs.
-/

open Set Metric Function OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]
  {f : ι → EuclideanSpace ℝ (Fin 2) → M}
  {F : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M} {δ : ℝ}

/-- The conjugation of a sign, as a reflection of the plane. -/
def planeFlip (b : Bool) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toPlane.symm.trans ((if b then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE).trans toPlane)

theorem planeFlip_toPlane (b : Bool) (w : ℂ) :
    planeFlip b (toPlane w) = toPlane (sheetFlip b w) := by
  cases b <;> simp [planeFlip, sheetFlip]

theorem planeFlip_planeFlip (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    planeFlip b (planeFlip b v) = v := by
  obtain ⟨w, rfl⟩ := toPlane.surjective v
  rw [planeFlip_toPlane, planeFlip_toPlane, sheetFlip_sheetFlip]

/-- **From placed models to flat discs.** Models of good first blocks, placed in the interior off
the half collars, over the circles on thin fibres of the shrunk discs, give disjoint flat discs
which over the boundary circles are squeezed thickenings and meet the half collars only in
fibres of radius at most `η`, being otherwise in the models. -/
theorem exists_flatDiscs_of_placedModels [T2Space M]
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (h : IsCollared F δ) (b : ι → Bool)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ δ / 2)
    {G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop} (hG : ∀ i, IsExtensionStep (G i))
    {R : ι → ∀ k, RootPiece k} (hR : ∀ i k, (R i k).IsGood (G i)) {κ : ι → ℂ × ℂ → M}
    (hκc : ∀ i, ContinuousOn (κ i) (R i rootChambers).model)
    (hκi : ∀ i, InjOn (κ i) (R i rootChambers).model)
    (hκint : ∀ i, MapsTo (κ i) (R i rootChambers).model ((𝓡∂ 4).interior M))
    (hκdisj : Pairwise fun i j =>
      Disjoint (κ i '' (R i rootChambers).model) (κ j '' (R j rootChambers).model))
    (hκrim : ∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 →
      κ i (z, w) = shrunkDisc (F i) δ (z, sheetFlip (b i) (η • w)))
    (hκoff : ∀ i, ∀ y ∈ (R i rootChambers).model, κ i y ∈ collarUnion F δ → ‖y.1‖ = 1) :
    ∃ e : ι → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → M,
      (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ i (s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : EuclideanSpace ℝ (Fin 2)),
        e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
          F i (s, (η / 2 * (3 / 8)) • univUnitBall v)) ∧
      ∀ i, range (e i) ⊆ (⋃ j, F j '' {p | p ∈ rimBlock (δ / 2) ∧ ‖p.2‖ ≤ η}) ∪
        κ i '' (R i rootChambers).model \ collarUnion F δ := by
  have hδ := h.pos
  set t : ℝ := 2 * η / δ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hδ]; linarith
  set β : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i v => t • planeFlip (b i) v with hβ
  set F' : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M :=
    fun i => F i ∘ Prod.map id (β i) with hF'
  have hβd : ∀ i v, HasFDerivAt (β i)
      (t • (planeFlip (b i)).toContinuousLinearEquiv.toContinuousLinearMap) v := fun i v =>
    (planeFlip (b i)).toContinuousLinearEquiv.hasFDerivAt.const_smul t
  have hF'n : ∀ i, Manifold.IsNormalThickening (f i) (F' i) := fun i =>
    isNormalThickening_comp_fibre (hF i)
      ((planeFlip (b i)).toContinuousLinearEquiv.contDiff.const_smul t)
      (fun v => by
        rw [(hβd i v).fderiv]
        show Bijective (t • ⇑(planeFlip (b i)))
        exact (MulAction.bijective (Units.mk0 t ht0.ne')).comp (planeFlip (b i)).bijective)
      (by simp [hβ])
  have hn : ∀ i v, ‖β i v‖ ≤ ‖v‖ := fun i v => by
    rw [hβ, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg ht0.le]
    exact mul_le_of_le_one_left (norm_nonneg v) ht1
  have hβinj : ∀ i, Injective (β i) := fun i =>
    (smul_right_injective _ ht0.ne').comp (planeFlip (b i)).injective
  have h' : IsCollared F' δ := by
    refine ⟨hδ, h.lt_one, fun i j p hp q hq hq' he => ?_⟩
    obtain ⟨rfl, hpq⟩ := h.eq_of_apply_eq i j (Prod.map id (β i) p)
      ⟨hp.1, hp.2.1, (hn i _).trans hp.2.2⟩ (Prod.map id (β j) q) hq ((hn j _).trans hq') he
    exact ⟨rfl, (injective_id.prodMap (hβinj i)) hpq⟩
  have hsubX : collarUnion F' δ ⊆ ⋃ j, F j '' {p | p ∈ rimBlock (δ / 2) ∧ ‖p.2‖ ≤ η} := by
    refine iUnion_mono fun i => ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨Prod.map id (β i) p, ⟨⟨hp.1, hp.2.1, (hn i _).trans hp.2.2⟩, ?_⟩, rfl⟩
    show ‖β i p.2‖ ≤ η
    rw [hβ, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left hp.2.2 ht0.le).trans_eq (by rw [ht]; field_simp)
  have hsubC : collarUnion F' δ ⊆ collarUnion F δ :=
    hsubX.trans (iUnion_mono fun _ => image_mono fun _ hp => hp.1)
  obtain ⟨e, he, hdisj, hes, hesub⟩ := exists_flatDiscs_of_towerModels hF'n h' hG hR hκc hκi hκint
    hκdisj (fun i z w hz hw => by
      rw [hκrim i z w hz hw]
      show F i (shrinkDisc δ z, toPlane (sheetFlip (b i) (η • w))) =
        F i (shrinkDisc δ z, t • planeFlip (b i) (toPlane ((δ / 2 : ℝ) • w)))
      rw [← map_smul (planeFlip (b i)), ← map_smul toPlane, planeFlip_toPlane, smul_smul,
        show t * (δ / 2) = η by rw [ht]; field_simp])
    fun i x hx hX => hκoff i x hx (hsubC hX)
  -- where a model meets the half collars, it is on the thin fibres over the inner edge
  have hthin : ∀ i, κ i '' (R i rootChambers).model ⊆
      (⋃ j, F j '' {p | p ∈ rimBlock (δ / 2) ∧ ‖p.2‖ ≤ η}) ∪
        κ i '' (R i rootChambers).model \ collarUnion F δ := by
    rintro i _ ⟨⟨z, w⟩, hy, rfl⟩
    by_cases hC : κ i (z, w) ∈ collarUnion F δ
    · have hz : ‖z‖ = 1 := hκoff i _ hy hC
      have hw : ‖w‖ ≤ 5 / 12 := (hR i rootChambers).norm_snd_le_of_mem_model hy hz
      have hn : ‖(toPlane (sheetFlip (b i) (η • w)) : EuclideanSpace ℝ (Fin 2))‖ ≤ η := by
        rw [← planeFlip_toPlane, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
          norm_smul, Real.norm_of_nonneg hη.le]
        nlinarith
      rw [hκrim i z w hz hw]
      refine Or.inl (mem_iUnion.2 ⟨i, shrinkMap δ (z, sheetFlip (b i) (η • w)),
        ⟨?_, hn⟩, rfl⟩)
      have h1 : ‖shrinkDisc δ z‖ = 1 - δ / 2 := by
        rw [shrinkDisc_of_norm_eq_one hδ h.lt_one hz, norm_smul, LinearIsometryEquiv.norm_map,
          hz, mul_one, Real.norm_of_nonneg (by linarith [h.lt_one])]
      exact ⟨h1.symm.le, h1.trans_le (by linarith), hn.trans hη'⟩
    · exact Or.inr ⟨mem_image_of_mem _ hy, hC⟩
  refine ⟨fun i => e i ∘ Prod.map id (planeFlip (b i)), fun i => ?_, fun i j hij => ?_,
    fun i s v => ?_, fun i => (range_comp_subset_range _ _).trans
      ((hesub i).trans (union_subset (hsubX.trans subset_union_left) (hthin i)))⟩
  · exact ⟨(he i).isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.id.prodMap (planeFlip (b i)).toHomeomorph.isOpenEmbedding),
      fun p => (he i).mem_boundary_iff _⟩
  · exact (hdisj hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · simp only [comp_apply, Prod.map_apply, id_eq, hes, hF', hβ]
    congr 2
    rw [map_smul, univUnitBall_apply, univUnitBall_apply, LinearIsometryEquiv.norm_map,
      map_smul, planeFlip_planeFlip, smul_smul, ht]
    congr 1
    field_simp

end DiscEmbedding
