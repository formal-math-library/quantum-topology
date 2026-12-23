/-
Disjoint unions of diffeomorphisms of decorated surfaces with identities.
-/
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.SumCylinder

/-!
# The disjoint union of a diffeomorphism of decorated surfaces and an identity

If a diffeomorphism `f` from `S` to `S'` carries the decorations, so does `f ⊔ id` from `S ⊔ T`
to `S' ⊔ T`.

## Main results

* `CGP.DecoratedSurface.map_sumCongr_refl_image_marks`: the marked points.
* `CGP.DecoratedSurface.sumCongr_refl_base_mem_range`: the base points.
* `CGP.DecoratedSurface.isPullbackOn_sumCongr_refl`: the class.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

namespace MarkedPoint

variable {S S' T : ClosedOrientedManifold 2}

/-- The diffeomorphism `f ⊔ id` carries a marked point of the first surface to its image. -/
theorem map_sumCongr_refl_inl (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (p : MarkedPoint r S) :
    MarkedPoint.map (ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.carrier ∞))
        (p.inl : MarkedPoint r (S.sum T)) =
      ((MarkedPoint.map f p).inl : MarkedPoint r (S'.sum T)) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.carrier ∞))) p.pt
  have h2 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := T.carrier) (⇑f) p.pt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
    (h1.symm.trans h2)

/-- The diffeomorphism `f ⊔ id` carries a marked point of the second surface to itself. -/
theorem map_sumCongr_refl_inr (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (p : MarkedPoint r T) :
    MarkedPoint.map (ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.carrier ∞))
        (p.inr : MarkedPoint r (S.sum T)) =
      (p.inr : MarkedPoint r (S'.sum T)) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.carrier ∞))) p.pt
  have h2 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S'.carrier)
    (id : T.carrier → T.carrier) p.pt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
    (h1.symm.trans (h2.trans mfderiv_id))

end MarkedPoint

namespace DecoratedSurface

variable {S S' : DecoratedSurface r} (T : DecoratedSurface r)
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}

/-- If `f` carries the marked points of `S` onto those of `S'`, so does `f ⊔ id`. -/
theorem map_sumCongr_refl_image_marks (hmarks : MarkedPoint.map f '' S.marks = S'.marks) :
    MarkedPoint.map (ClosedOrientedManifold.sumCongr f
      (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)) '' (S.sum T).marks = (S'.sum T).marks := by
  change MarkedPoint.map (ClosedOrientedManifold.sumCongr f
      (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)) ''
    (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' T.marks) =
    MarkedPoint.inl '' S'.marks ∪ MarkedPoint.inr '' T.marks
  rw [← hmarks]
  simp only [image_union, image_image, MarkedPoint.map_sumCongr_refl_inl,
    MarkedPoint.map_sumCongr_refl_inr]

/-- If `f` carries base points to base points, so does `f ⊔ id`. -/
theorem sumCongr_refl_base_mem_range (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (i : Fin (S.sum T).numComponentsB) :
    ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)
      ((S.sum T).base i) ∈ range (S'.sum T).base := by
  refine Fin.addCases (motive := fun i => ClosedOrientedManifold.sumCongr f
    (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) (S.sumBase T i) ∈ range (S'.sumBase T))
    (fun i => ?_) (fun j => ?_) i
  · rw [sumBase_castAdd]
    exact (S'.inl_mem_range_sumBase T _).2 (hbase i)
  · rw [sumBase_natAdd]
    exact (S'.inr_mem_range_sumBase T _).2 ⟨j, rfl⟩

/-- A point which `f` carries to a base point is a base point, if `f` carries base points to
base points: each component has one base point. -/
theorem mem_range_base_of_apply_mem (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    {x : S.surface.carrier} (hx : f x ∈ range S'.base) : x ∈ range S.base := by
  obtain ⟨i, hi, -⟩ := S.existsUnique_base x
  obtain ⟨k, hk⟩ := hbase i
  obtain ⟨j, hj⟩ := hx
  obtain ⟨l, -, hl⟩ := S'.existsUnique_base (f x)
  have hki : S'.base k ∈ connectedComponent (f x) :=
    hk.symm ▸ f.continuous.mapsTo_connectedComponent x hi
  have hjk : k = j := (hl k hki).trans (hl j (hj.symm ▸ mem_connectedComponent)).symm
  exact ⟨i, f.injective (hk.symm.trans ((congrArg S'.base hjk).trans hj))⟩

/-- If `f` pulls the class of `S'` back to the class of `S`, then `f ⊔ id` pulls the class of
`S' ⊔ T` back to the class of `S ⊔ T`. -/
theorem isPullbackOn_sumCongr_refl (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞))
      (S.sum T).cohomologyClass (S'.sum T).cohomologyClass := by
  obtain ⟨φ, hφ, hφf, hc⟩ := hclass
  have hm := map_sumCongr_refl_image_marks T hmarks
  -- the inverse of the map of the complements
  let φ' : C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
    ⟨fun y => ⟨f.symm y.1, fun h => y.2 (by
        have h' : f (f.symm y.1) ∈ MarkedPoint.pt '' (MarkedPoint.map f '' S.marks) := by
          rw [MarkedPoint.pt_image_map]
          exact mem_image_of_mem _ h
        rwa [f.apply_symm_apply, hmarks] at h')⟩,
      (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hφφ' : φ.comp φ' = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => Subtype.ext ((hφf (φ' y)).trans (f.apply_symm_apply y.1))
  have hφ'φ : φ'.comp φ = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext ((congrArg f.symm (hφf x)).trans (f.symm_apply_apply _))
  have hemb : Topology.IsEmbedding φ :=
    Topology.IsEmbedding.of_comp φ.continuous φ'.continuous (by
      rw [← ContinuousMap.coe_comp, hφ'φ]
      exact Topology.IsEmbedding.id)
  have hcl : IsClopen (range φ) := by
    rw [(show Function.Surjective φ from fun y =>
      ⟨φ' y, congrArg (fun g : C(_, _) => g y) hφφ'⟩).range_eq]
    exact isClopen_univ
  have hpre : φ ⁻¹' (Subtype.val ⁻¹' range S'.base) ⊆ Subtype.val ⁻¹' range S.base :=
    fun x hx => mem_range_base_of_apply_mem hbase (hφf x ▸ hx)
  have hφ' : MapsTo φ' (Subtype.val ⁻¹' range S'.base) (Subtype.val ⁻¹' range S.base) :=
    fun y hy => hpre (by
      show ((φ (φ' y)) : S'.surface.carrier) ∈ range S'.base
      rw [show φ (φ' y) = y from congrArg (fun g : C(_, _) => g y) hφφ']
      exact hy)
  have hgf : MapsTo (φ.comp φ') (Subtype.val ⁻¹' range S'.base) (Subtype.val ⁻¹' range S'.base) :=
    fun y hy => hφ (hφ' hy)
  have hid : MapsTo (ContinuousMap.id ↥(MarkedPoint.pt '' S'.marks)ᶜ)
      (Subtype.val ⁻¹' range S'.base) (Subtype.val ⁻¹' range S'.base) := fun _ hy => hy
  have hω : relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 φ hemb hcl hpre
      S.cohomologyClass = S'.cohomologyClass := by
    rw [← relativeCohomology.map_eq_extend_of_comp_eq_id 1 φ φ' hφ'φ hemb hcl hpre
      (fun a b h => Subtype.ext (f.symm.injective (congrArg Subtype.val h))) hφ', ← hc,
      relativeCohomology.map_map ℤ _ 1 φ φ' hφ hφ' _ hgf,
      relativeCohomology.map_congr ℤ _ 1 hgf hid hφφ',
      relativeCohomology.map_id, LinearMap.id_apply]
  have hι : MapsTo (complMap (S := S.sum T) (S' := S'.sum T) _ hm)
      (Subtype.val ⁻¹' range (S.sum T).base) (Subtype.val ⁻¹' range (S'.sum T).base) := by
    rintro z ⟨i, hi⟩
    have := sumCongr_refl_base_mem_range T hbase i
    rw [hi] at this
    exact this
  refine ⟨_, hι, fun _ => rfl, ?_⟩
  have hinj := complMap_injective (S := S.sum T) (S' := S'.sum T) _ hm
  rw [cohomologyClass_sum, cohomologyClass_sum]
  refine (LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · have e := relativeCohomology.extend_extend_comp 1 φ (S'.sumInl T) hemb hcl hpre
      (S'.isEmbedding_sumInl T) (S'.isClopen_range_sumInl T) (S'.sumInl_preimage_subset T)
      S.cohomologyClass
    rw [hω] at e
    refine (congrArg _ e).trans ?_
    exact relativeCohomology.map_extend_of_eq_comp 1 (S.sumInl T)
      (complMap (S := S.sum T) (S' := S'.sum T) _ hm) ((S'.sumInl T).comp φ)
      (ContinuousMap.ext fun z => Subtype.ext (congrArg Sum.inl (hφf z)))
      (S.isEmbedding_sumInl T) (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T) hinj hι
      _ _ _ _
  · exact relativeCohomology.map_extend_of_eq_comp 1 (S.sumInr T)
      (complMap (S := S.sum T) (S' := S'.sum T) _ hm) (S'.sumInr T)
      (ContinuousMap.ext fun z => Subtype.ext rfl)
      (S.isEmbedding_sumInr T) (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T) hinj hι
      _ _ _ _

end DecoratedSurface

end CGP
