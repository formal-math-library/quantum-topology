/-
Mapping cylinders of the exchange of the middle two of four summands.
-/
import Canon.Lemmas.CGP.SumCylinder

/-!
# Mapping cylinders of middle exchanges

A diffeomorphism `(S ⊔ A) ⊔ (T ⊔ B) ≃ (S ⊔ T) ⊔ (A ⊔ B)` which preserves orientation and is the
identity on each of the four summands carries the base points, the marked points and the
cohomology class of the first decorated surface to those of the second, so it has a mapping
cylinder.

## Main results

* `CGP.DecoratedCobordism.exists_isMappingCylinder_middleExchange`: the mapping cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

namespace MarkedPoint

variable {S A T B : ClosedOrientedManifold 2}
  (φ : ((S.sum A).sum (T.sum B)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ ((S.sum T).sum (A.sum B)).carrier)

/-- A middle exchange carries a marked point of the first summand to itself. -/
theorem map_middleExchange_inl_inl
    (h : ∀ x, φ (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x)) (p : MarkedPoint r S) :
    MarkedPoint.map φ ((p.inl : MarkedPoint r (S.sum A)).inl :
        MarkedPoint r ((S.sum A).sum (T.sum B))) =
      ((p.inl : MarkedPoint r (S.sum T)).inl : MarkedPoint r ((S.sum T).sum (A.sum B))) := by
  have hpt := h p.pt
  refine ext_of hpt rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑φ) (Sum.inl p.pt : S.carrier ⊕ A.carrier)
  have h2 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2) (⇑φ ∘ Sum.inl) p.pt
  have hfun : ((⇑φ ∘ Sum.inl) ∘ Sum.inl) = Sum.inl ∘ (Sum.inl ∘ id) := funext h
  have h3 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := A.carrier ⊕ B.carrier)
    ((Sum.inl : S.carrier → S.carrier ⊕ T.carrier) ∘ id) p.pt
  have h4 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := T.carrier)
    (id : S.carrier → S.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑φ) (Sum.inl (Sum.inl p.pt : S.carrier ⊕ A.carrier)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    exact h1.symm.trans (h2.symm.trans ((Filter.EventuallyEq.mfderiv_eq
      (Filter.EventuallyEq.of_eq hfun)).trans (h3.trans (h4.trans mfderiv_id))))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- A middle exchange carries a marked point of the second summand to itself. -/
theorem map_middleExchange_inl_inr
    (h : ∀ x, φ (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x)) (p : MarkedPoint r A) :
    MarkedPoint.map φ ((p.inr : MarkedPoint r (S.sum A)).inl :
        MarkedPoint r ((S.sum A).sum (T.sum B))) =
      ((p.inl : MarkedPoint r (A.sum B)).inr : MarkedPoint r ((S.sum T).sum (A.sum B))) := by
  have hpt := h p.pt
  refine ext_of hpt rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑φ) (Sum.inr p.pt : S.carrier ⊕ A.carrier)
  have h2 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2) (⇑φ ∘ Sum.inl) p.pt
  have hfun : ((⇑φ ∘ Sum.inl) ∘ Sum.inr) = Sum.inr ∘ (Sum.inl ∘ id) := funext h
  have h3 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.carrier ⊕ T.carrier)
    ((Sum.inl : A.carrier → A.carrier ⊕ B.carrier) ∘ id) p.pt
  have h4 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := B.carrier)
    (id : A.carrier → A.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑φ) (Sum.inl (Sum.inr p.pt : S.carrier ⊕ A.carrier)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    exact h1.symm.trans (h2.symm.trans ((Filter.EventuallyEq.mfderiv_eq
      (Filter.EventuallyEq.of_eq hfun)).trans (h3.trans (h4.trans mfderiv_id))))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- A middle exchange carries a marked point of the third summand to itself. -/
theorem map_middleExchange_inr_inl
    (h : ∀ x, φ (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x)) (p : MarkedPoint r T) :
    MarkedPoint.map φ ((p.inl : MarkedPoint r (T.sum B)).inr :
        MarkedPoint r ((S.sum A).sum (T.sum B))) =
      ((p.inr : MarkedPoint r (S.sum T)).inl : MarkedPoint r ((S.sum T).sum (A.sum B))) := by
  have hpt := h p.pt
  refine ext_of hpt rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑φ) (Sum.inl p.pt : T.carrier ⊕ B.carrier)
  have h2 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2) (⇑φ ∘ Sum.inr) p.pt
  have hfun : ((⇑φ ∘ Sum.inr) ∘ Sum.inl) = Sum.inl ∘ (Sum.inr ∘ id) := funext h
  have h3 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := A.carrier ⊕ B.carrier)
    ((Sum.inr : T.carrier → S.carrier ⊕ T.carrier) ∘ id) p.pt
  have h4 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.carrier)
    (id : T.carrier → T.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑φ) (Sum.inr (Sum.inl p.pt : T.carrier ⊕ B.carrier)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    exact h1.symm.trans (h2.symm.trans ((Filter.EventuallyEq.mfderiv_eq
      (Filter.EventuallyEq.of_eq hfun)).trans (h3.trans (h4.trans mfderiv_id))))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- A middle exchange carries a marked point of the fourth summand to itself. -/
theorem map_middleExchange_inr_inr
    (h : ∀ x, φ (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x)) (p : MarkedPoint r B) :
    MarkedPoint.map φ ((p.inr : MarkedPoint r (T.sum B)).inr :
        MarkedPoint r ((S.sum A).sum (T.sum B))) =
      ((p.inr : MarkedPoint r (A.sum B)).inr : MarkedPoint r ((S.sum T).sum (A.sum B))) := by
  have hpt := h p.pt
  refine ext_of hpt rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑φ) (Sum.inr p.pt : T.carrier ⊕ B.carrier)
  have h2 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2) (⇑φ ∘ Sum.inr) p.pt
  have hfun : ((⇑φ ∘ Sum.inr) ∘ Sum.inr) = Sum.inr ∘ (Sum.inr ∘ id) := funext h
  have h3 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.carrier ⊕ T.carrier)
    ((Sum.inr : B.carrier → A.carrier ⊕ B.carrier) ∘ id) p.pt
  have h4 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := A.carrier)
    (id : B.carrier → B.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑φ) (Sum.inr (Sum.inr p.pt : T.carrier ⊕ B.carrier)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    exact h1.symm.trans (h2.symm.trans ((Filter.EventuallyEq.mfderiv_eq
      (Filter.EventuallyEq.of_eq hfun)).trans (h3.trans (h4.trans mfderiv_id))))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

end MarkedPoint

namespace DecoratedSurface

variable {S A T B : DecoratedSurface r}
  {φ : ((S.sum A).sum (T.sum B)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    ((S.sum T).sum (A.sum B)).surface.carrier}
  (hS : ∀ x, φ (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
  (hA : ∀ x, φ (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
  (hT : ∀ x, φ (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
  (hB : ∀ x, φ (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x))

include hS hA hT hB

/-- A middle exchange carries the marked points onto the marked points. -/
theorem map_middleExchange_image_marks :
    MarkedPoint.map φ '' ((S.sum A).sum (T.sum B)).marks = ((S.sum T).sum (A.sum B)).marks := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, (MarkedPoint.map_middleExchange_inl_inl φ hS q).symm⟩
    · exact Or.inr ⟨_, Or.inl ⟨q, hq, rfl⟩, (MarkedPoint.map_middleExchange_inl_inr φ hA q).symm⟩
    · exact Or.inl ⟨_, Or.inr ⟨q, hq, rfl⟩, (MarkedPoint.map_middleExchange_inr_inl φ hT q).symm⟩
    · exact Or.inr ⟨_, Or.inr ⟨q, hq, rfl⟩, (MarkedPoint.map_middleExchange_inr_inr φ hB q).symm⟩
  · rintro _ (⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩, MarkedPoint.map_middleExchange_inl_inl φ hS q⟩
    · exact ⟨_, Or.inr ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩, MarkedPoint.map_middleExchange_inr_inl φ hT q⟩
    · exact ⟨_, Or.inl ⟨_, Or.inr ⟨q, hq, rfl⟩, rfl⟩, MarkedPoint.map_middleExchange_inl_inr φ hA q⟩
    · exact ⟨_, Or.inr ⟨_, Or.inr ⟨q, hq, rfl⟩, rfl⟩, MarkedPoint.map_middleExchange_inr_inr φ hB q⟩

/-- A middle exchange carries base points to base points. -/
theorem middleExchange_base_mem_range (i : Fin ((S.sum A).sum (T.sum B)).numComponentsB) :
    φ (((S.sum A).sum (T.sum B)).base i) ∈ range ((S.sum T).sum (A.sum B)).base := by
  refine Fin.addCases (motive := fun i => φ ((S.sum A).sumBase (T.sum B) i) ∈
    range ((S.sum T).sumBase (A.sum B))) (fun i => ?_) (fun k => ?_) i
  · rw [sumBase_castAdd]
    refine Fin.addCases (motive := fun i => φ (Sum.inl (S.sumBase A i)) ∈
      range ((S.sum T).sumBase (A.sum B))) (fun i => ?_) (fun j => ?_) i
    · rw [sumBase_castAdd, hS]
      exact ((S.sum T).inl_mem_range_sumBase (A.sum B) _).2
        ((S.inl_mem_range_sumBase T _).2 ⟨i, rfl⟩)
    · rw [sumBase_natAdd, hA]
      exact ((S.sum T).inr_mem_range_sumBase (A.sum B) _).2
        ((A.inl_mem_range_sumBase B _).2 ⟨j, rfl⟩)
  · rw [sumBase_natAdd]
    refine Fin.addCases (motive := fun k => φ (Sum.inr (T.sumBase B k)) ∈
      range ((S.sum T).sumBase (A.sum B))) (fun i => ?_) (fun j => ?_) k
    · rw [sumBase_castAdd, hT]
      exact ((S.sum T).inl_mem_range_sumBase (A.sum B) _).2
        ((S.inr_mem_range_sumBase T _).2 ⟨i, rfl⟩)
    · rw [sumBase_natAdd, hB]
      exact ((S.sum T).inr_mem_range_sumBase (A.sum B) _).2
        ((A.inr_mem_range_sumBase B _).2 ⟨j, rfl⟩)

/-- The pull-back by a middle exchange of the class of the target is the class of the source. -/
theorem isPullbackOn_middleExchange :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 φ
      ((S.sum A).sum (T.sum B)).cohomologyClass ((S.sum T).sum (A.sum B)).cohomologyClass := by
  let ι := complMap (S := (S.sum A).sum (T.sum B)) (S' := (S.sum T).sum (A.sum B)) φ
    (map_middleExchange_image_marks hS hA hT hB)
  have hι : MapsTo ι (Subtype.val ⁻¹' range ((S.sum A).sum (T.sum B)).base)
      (Subtype.val ⁻¹' range ((S.sum T).sum (A.sum B)).base) := by
    rintro z ⟨i, hi⟩
    have := middleExchange_base_mem_range hS hA hT hB i
    rw [hi] at this
    exact this
  have hinj : Function.Injective ι := complMap_injective _ _
  refine ⟨ι, hι, fun _ => rfl, ?_⟩
  rw [cohomologyClass_sum, cohomologyClass_sum, cohomologyClass_sum, cohomologyClass_sum,
    cohomologyClass_sum, cohomologyClass_sum]
  simp only [map_add]
  rw [add_add_add_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · exact (congrArg (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι)
      (relativeCohomology.extend_extend_comp 1 (S.sumInl T) ((S.sum T).sumInl (A.sum B))
        (S.isEmbedding_sumInl T) (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T)
        ((S.sum T).isEmbedding_sumInl (A.sum B)) ((S.sum T).isClopen_range_sumInl (A.sum B))
        ((S.sum T).sumInl_preimage_subset (A.sum B)) _)).trans
      ((relativeCohomology.map_extend_of_eq_comp 1
        (((S.sum A).sumInl (T.sum B)).comp (S.sumInl A)) ι
        (((S.sum T).sumInl (A.sum B)).comp (S.sumInl T))
        (ContinuousMap.ext fun z => Subtype.ext (hS z.1).symm) _ _ _ hinj hι _ _ _ _).trans
      (relativeCohomology.extend_extend_comp 1 (S.sumInl A) ((S.sum A).sumInl (T.sum B))
        (S.isEmbedding_sumInl A) (S.isClopen_range_sumInl A) (S.sumInl_preimage_subset A)
        ((S.sum A).isEmbedding_sumInl (T.sum B)) ((S.sum A).isClopen_range_sumInl (T.sum B))
        ((S.sum A).sumInl_preimage_subset (T.sum B)) _).symm)
  · exact (congrArg (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι)
      (relativeCohomology.extend_extend_comp 1 (A.sumInl B) ((S.sum T).sumInr (A.sum B))
        (A.isEmbedding_sumInl B) (A.isClopen_range_sumInl B) (A.sumInl_preimage_subset B)
        ((S.sum T).isEmbedding_sumInr (A.sum B)) ((S.sum T).isClopen_range_sumInr (A.sum B))
        ((S.sum T).sumInr_preimage_subset (A.sum B)) _)).trans
      ((relativeCohomology.map_extend_of_eq_comp 1
        (((S.sum A).sumInl (T.sum B)).comp (S.sumInr A)) ι
        (((S.sum T).sumInr (A.sum B)).comp (A.sumInl B))
        (ContinuousMap.ext fun z => Subtype.ext (hA z.1).symm) _ _ _ hinj hι _ _ _ _).trans
      (relativeCohomology.extend_extend_comp 1 (S.sumInr A) ((S.sum A).sumInl (T.sum B))
        (S.isEmbedding_sumInr A) (S.isClopen_range_sumInr A) (S.sumInr_preimage_subset A)
        ((S.sum A).isEmbedding_sumInl (T.sum B)) ((S.sum A).isClopen_range_sumInl (T.sum B))
        ((S.sum A).sumInl_preimage_subset (T.sum B)) _).symm)
  · exact (congrArg (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι)
      (relativeCohomology.extend_extend_comp 1 (S.sumInr T) ((S.sum T).sumInl (A.sum B))
        (S.isEmbedding_sumInr T) (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T)
        ((S.sum T).isEmbedding_sumInl (A.sum B)) ((S.sum T).isClopen_range_sumInl (A.sum B))
        ((S.sum T).sumInl_preimage_subset (A.sum B)) _)).trans
      ((relativeCohomology.map_extend_of_eq_comp 1
        (((S.sum A).sumInr (T.sum B)).comp (T.sumInl B)) ι
        (((S.sum T).sumInl (A.sum B)).comp (S.sumInr T))
        (ContinuousMap.ext fun z => Subtype.ext (hT z.1).symm) _ _ _ hinj hι _ _ _ _).trans
      (relativeCohomology.extend_extend_comp 1 (T.sumInl B) ((S.sum A).sumInr (T.sum B))
        (T.isEmbedding_sumInl B) (T.isClopen_range_sumInl B) (T.sumInl_preimage_subset B)
        ((S.sum A).isEmbedding_sumInr (T.sum B)) ((S.sum A).isClopen_range_sumInr (T.sum B))
        ((S.sum A).sumInr_preimage_subset (T.sum B)) _).symm)
  · exact (congrArg (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι)
      (relativeCohomology.extend_extend_comp 1 (A.sumInr B) ((S.sum T).sumInr (A.sum B))
        (A.isEmbedding_sumInr B) (A.isClopen_range_sumInr B) (A.sumInr_preimage_subset B)
        ((S.sum T).isEmbedding_sumInr (A.sum B)) ((S.sum T).isClopen_range_sumInr (A.sum B))
        ((S.sum T).sumInr_preimage_subset (A.sum B)) _)).trans
      ((relativeCohomology.map_extend_of_eq_comp 1
        (((S.sum A).sumInr (T.sum B)).comp (T.sumInr B)) ι
        (((S.sum T).sumInr (A.sum B)).comp (A.sumInr B))
        (ContinuousMap.ext fun z => Subtype.ext (hB z.1).symm) _ _ _ hinj hι _ _ _ _).trans
      (relativeCohomology.extend_extend_comp 1 (T.sumInr B) ((S.sum A).sumInr (T.sum B))
        (T.isEmbedding_sumInr B) (T.isClopen_range_sumInr B) (T.sumInr_preimage_subset B)
        ((S.sum A).isEmbedding_sumInr (T.sum B)) ((S.sum A).isClopen_range_sumInr (T.sum B))
        ((S.sum A).sumInr_preimage_subset (T.sum B)) _).symm)

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r] {S A T B : DecoratedSurface r}

/-- **Middle exchanges have mapping cylinders**: an orientation-preserving diffeomorphism
`(S ⊔ A) ⊔ (T ⊔ B) ≃ (S ⊔ T) ⊔ (A ⊔ B)` which is the identity on each of the four summands. -/
theorem exists_isMappingCylinder_middleExchange
    (φ : ((S.sum A).sum (T.sum B)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((S.sum T).sum (A.sum B)).surface.carrier)
    (hφ : ((S.sum A).sum (T.sum B)).surface.orientation.Preserves
      ((S.sum T).sum (A.sum B)).surface.orientation φ)
    (hS : ∀ x, φ (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (hA : ∀ x, φ (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
    (hT : ∀ x, φ (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
    (hB : ∀ x, φ (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x)) :
    ∃ R : DecoratedCobordism ((S.sum A).sum (T.sum B)) ((S.sum T).sum (A.sum B)),
      R.IsMappingCylinder φ :=
  exists_isMappingCylinder (S := (S.sum A).sum (T.sum B)) (S' := (S.sum T).sum (A.sum B)) φ hφ
    (DecoratedSurface.middleExchange_base_mem_range hS hA hT hB)
    (DecoratedSurface.map_middleExchange_image_marks hS hA hT hB)
    (DecoratedSurface.isPullbackOn_middleExchange hS hA hT hB)

end DecoratedCobordism

end CGP
