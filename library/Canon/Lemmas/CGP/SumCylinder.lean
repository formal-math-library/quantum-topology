/-
Mapping cylinders of the canonical diffeomorphisms between disjoint unions of decorated surfaces.
-/
import Canon.CGP.Cylinder
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.AlgebraicTopology.RelativeExtend
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.CGP.MappingCylinder

/-!
# Mapping cylinders of the canonical diffeomorphisms of disjoint unions

The canonical diffeomorphisms `(S ⊔ T) ⊔ U ≃ S ⊔ (T ⊔ U)`, `∅ ⊔ S ≃ S` and `S ⊔ ∅ ≃ S` carry the
base points, the marked points and the cohomology class of the first decorated surface to those
of the second, so they have mapping cylinders: the associators and the unitors of the disjoint
union of decorated surfaces exist.

## Main results

* `CGP.DecoratedCobordism.exists_isMappingCylinder_sumAssoc`: the re-bracketing
  `(S ⊔ T) ⊔ U ≃ S ⊔ (T ⊔ U)` has a mapping cylinder.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_emptySum`: `∅ ⊔ S ≃ S` has a mapping
  cylinder.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_sumEmpty`: `S ⊔ ∅ ≃ S` has a mapping
  cylinder.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_sumComm`: the exchange `S ⊔ T ≃ T ⊔ S` has a
  mapping cylinder.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_trans`: a composite of two diffeomorphisms
  which carry the decorations has a mapping cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

namespace MarkedPoint

variable {S S' : ClosedOrientedManifold 2}

/-- Two marked points with the same position, sign, framing vector, colour and degree are
equal. -/
theorem ext_of {p q : MarkedPoint r S} (hpt : p.pt = q.pt) (hpos : p.positive = q.positive)
    (hvec : HEq p.vec q.vec) (hcol : p.colour = q.colour) (hdeg : p.degree = q.degree) :
    p = q := by
  obtain ⟨pt, positive, vec, hvec', colour, degree, hdeg'⟩ := p
  obtain ⟨pt', positive', vec', hvec'', colour', degree', hdeg''⟩ := q
  simp only at hpt hpos hcol hdeg hvec
  subst hpt hpos hcol hdeg
  obtain rfl := eq_of_heq hvec
  rfl

/-- The position of the image of a marked point under a diffeomorphism. -/
theorem map_pt (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (p : MarkedPoint r S) :
    (MarkedPoint.map f p).pt = f p.pt :=
  rfl

/-- The positions of the images of a set of marked points under a diffeomorphism are the images
of their positions. -/
theorem pt_image_map (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (s : Set (MarkedPoint r S)) :
    MarkedPoint.pt '' (MarkedPoint.map f '' s) = f '' (MarkedPoint.pt '' s) := by
  rw [image_image, image_image]
  rfl

/-- The image of a marked point under a composite of two diffeomorphisms is the image of its
image. -/
theorem map_trans {S'' : ClosedOrientedManifold 2} (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (g : S'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.carrier) (p : MarkedPoint r S) :
    MarkedPoint.map (f.trans g) p = MarkedPoint.map g (MarkedPoint.map f p) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) g (f p.pt) := g.mdifferentiable (by simp) (f p.pt)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) f p.pt := f.mdifferentiable (by simp) p.pt
  have h3 := mfderiv_comp p.pt h1 h2
  exact congrArg (fun L : TangentSpace (𝓡 2) p.pt →L[ℝ] TangentSpace (𝓡 2) (g (f p.pt)) =>
    L p.vec) h3

section Sum

variable (S T U : ClosedOrientedManifold 2)

/-- The associativity diffeomorphism carries a marked point of the first surface to itself. -/
theorem map_sumAssoc_inl_inl (p : MarkedPoint r S) :
    MarkedPoint.map (ClosedOrientedManifold.sumAssoc S T U)
        ((p.inl : MarkedPoint r (S.sum T)).inl : MarkedPoint r ((S.sum T).sum U)) =
      (p.inl : MarkedPoint r (S.sum (T.sum U))) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumAssoc S T U)) (Sum.inl p.pt : S.carrier ⊕ T.carrier)
  have h2 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumAssoc S T U) ∘ Sum.inl) p.pt
  have h3 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := T.carrier ⊕ U.carrier)
    (id : S.carrier → S.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumAssoc S T U))
      (Sum.inl (Sum.inl p.pt : S.carrier ⊕ T.carrier)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans (h2.symm.trans (h3.trans mfderiv_id))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- The associativity diffeomorphism carries a marked point of the second surface to itself. -/
theorem map_sumAssoc_inl_inr (p : MarkedPoint r T) :
    MarkedPoint.map (ClosedOrientedManifold.sumAssoc S T U)
        ((p.inr : MarkedPoint r (S.sum T)).inl : MarkedPoint r ((S.sum T).sum U)) =
      ((p.inl : MarkedPoint r (T.sum U)).inr : MarkedPoint r (S.sum (T.sum U))) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumAssoc S T U)) (Sum.inr p.pt : S.carrier ⊕ T.carrier)
  have h2 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumAssoc S T U) ∘ Sum.inl) p.pt
  have h3 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.carrier)
    ((Sum.inl : T.carrier → T.carrier ⊕ U.carrier) ∘ id) p.pt
  have h4 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := U.carrier)
    (id : T.carrier → T.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumAssoc S T U))
      (Sum.inl (Sum.inr p.pt : S.carrier ⊕ T.carrier)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans (h2.symm.trans (h3.trans (h4.trans mfderiv_id)))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- The associativity diffeomorphism carries a marked point of the third surface to itself. -/
theorem map_sumAssoc_inr (p : MarkedPoint r U) :
    MarkedPoint.map (ClosedOrientedManifold.sumAssoc S T U)
        (p.inr : MarkedPoint r ((S.sum T).sum U)) =
      ((p.inr : MarkedPoint r (T.sum U)).inr : MarkedPoint r (S.sum (T.sum U))) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumAssoc S T U)) p.pt
  have h2 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.carrier)
    ((Sum.inr : U.carrier → T.carrier ⊕ U.carrier) ∘ id) p.pt
  have h3 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := T.carrier)
    (id : U.carrier → U.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumAssoc S T U))
      (Sum.inr p.pt : (S.carrier ⊕ T.carrier) ⊕ U.carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans (h2.trans (h3.trans mfderiv_id))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- The left unit diffeomorphism carries a marked point of the surface to itself. -/
theorem map_emptySum_inr (p : MarkedPoint r S) :
    MarkedPoint.map (ClosedOrientedManifold.emptySum S)
        (p.inr : MarkedPoint r ((ClosedOrientedManifold.empty 2).sum S)) = p := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.emptySum S)) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.emptySum S))
      (Sum.inr p.pt : (ClosedOrientedManifold.empty 2).carrier ⊕ S.carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans mfderiv_id
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- The right unit diffeomorphism carries a marked point of the surface to itself. -/
theorem map_sumEmpty_inl (p : MarkedPoint r S) :
    MarkedPoint.map (ClosedOrientedManifold.sumEmpty S)
        (p.inl : MarkedPoint r (S.sum (ClosedOrientedManifold.empty 2))) = p := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumEmpty S)) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumEmpty S))
      (Sum.inl p.pt : S.carrier ⊕ (ClosedOrientedManifold.empty 2).carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans mfderiv_id
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- The exchange diffeomorphism carries a marked point of the first surface to itself. -/
theorem map_sumComm_inl (p : MarkedPoint r S) :
    MarkedPoint.map (ClosedOrientedManifold.sumComm S T) (p.inl : MarkedPoint r (S.sum T)) =
      (p.inr : MarkedPoint r (T.sum S)) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumComm S T)) p.pt
  have h2 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := T.carrier)
    (id : S.carrier → S.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumComm S T))
      (Sum.inl p.pt : S.carrier ⊕ T.carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans (h2.trans mfderiv_id)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

/-- The exchange diffeomorphism carries a marked point of the second surface to itself. -/
theorem map_sumComm_inr (p : MarkedPoint r T) :
    MarkedPoint.map (ClosedOrientedManifold.sumComm S T) (p.inr : MarkedPoint r (S.sum T)) =
      (p.inl : MarkedPoint r (T.sum S)) := by
  refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
    (⇑(ClosedOrientedManifold.sumComm S T)) p.pt
  have h2 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := S.carrier)
    (id : T.carrier → T.carrier) p.pt
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumComm S T))
      (Sum.inr p.pt : S.carrier ⊕ T.carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    h1.symm.trans (h2.trans mfderiv_id)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

end Sum

end MarkedPoint

namespace DecoratedSurface

/-- The restriction to the complements of the marked points of a diffeomorphism which carries
the marked points of the first decorated surface onto those of the second. -/
def complMap {S S' : DecoratedSurface r}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks) :
    C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ) where
  toFun z := ⟨f z.1, fun h => z.2 (by
    rw [← hmarks, MarkedPoint.pt_image_map] at h
    exact (f.injective.mem_set_image).1 h)⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

/-- The map of the complements of the marked points induced by a diffeomorphism is
injective. -/
theorem complMap_injective {S S' : DecoratedSurface r}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks) :
    Function.Injective (complMap f hmarks) :=
  fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))

variable (S T U : DecoratedSurface r)

/-- The associativity diffeomorphism carries the marked points of `(S ⊔ T) ⊔ U` onto those of
`S ⊔ (T ⊔ U)`. -/
theorem map_sumAssoc_image_marks :
    MarkedPoint.map (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) ''
      ((S.sum T).sum U).marks = (S.sum (T.sum U)).marks := by
  change MarkedPoint.map (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) ''
    (MarkedPoint.inl '' (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' T.marks) ∪
      MarkedPoint.inr '' U.marks) =
    MarkedPoint.inl '' S.marks ∪
      MarkedPoint.inr '' (MarkedPoint.inl '' T.marks ∪ MarkedPoint.inr '' U.marks)
  simp only [image_union, image_image, MarkedPoint.map_sumAssoc_inl_inl,
    MarkedPoint.map_sumAssoc_inl_inr, MarkedPoint.map_sumAssoc_inr, union_assoc]

/-- The associativity diffeomorphism carries the base points of `(S ⊔ T) ⊔ U` to base points of
`S ⊔ (T ⊔ U)`. -/
theorem sumAssoc_base_mem_range (i : Fin ((S.sum T).sum U).numComponentsB) :
    ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface (((S.sum T).sum U).base i) ∈
      range (S.sum (T.sum U)).base := by
  refine Fin.addCases (motive := fun i => ClosedOrientedManifold.sumAssoc S.surface T.surface
    U.surface ((S.sum T).sumBase U i) ∈ range (S.sumBase (T.sum U))) (fun i => ?_) (fun k => ?_) i
  · rw [sumBase_castAdd]
    refine Fin.addCases (motive := fun i => ClosedOrientedManifold.sumAssoc S.surface T.surface
      U.surface (Sum.inl (S.sumBase T i)) ∈ range (S.sumBase (T.sum U))) (fun i => ?_)
      (fun j => ?_) i
    · rw [sumBase_castAdd]
      exact (S.inl_mem_range_sumBase (T.sum U) _).2 ⟨i, rfl⟩
    · rw [sumBase_natAdd]
      exact (S.inr_mem_range_sumBase (T.sum U) _).2
        ((T.inl_mem_range_sumBase U _).2 ⟨j, rfl⟩)
  · rw [sumBase_natAdd]
    exact (S.inr_mem_range_sumBase (T.sum U) _).2 ((T.inr_mem_range_sumBase U _).2 ⟨k, rfl⟩)

/-- The extension by zero of the classes of the first of two decorated surfaces to their
disjoint union. -/
def extendInl (S T : DecoratedSurface r) :
    relativeCohomology ℤ ↥(MarkedPoint.pt '' S.marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' range S.base) 1 →ₗ[ℤ]
      relativeCohomology ℤ ↥(MarkedPoint.pt '' (S.sum T).marks)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range (S.sum T).base) 1 :=
  relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInl T)
    (S.isEmbedding_sumInl T) (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T)

/-- The extension by zero of the classes of the second of two decorated surfaces to their
disjoint union. -/
def extendInr (S T : DecoratedSurface r) :
    relativeCohomology ℤ ↥(MarkedPoint.pt '' T.marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' range T.base) 1 →ₗ[ℤ]
      relativeCohomology ℤ ↥(MarkedPoint.pt '' (S.sum T).marks)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range (S.sum T).base) 1 :=
  relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInr T)
    (S.isEmbedding_sumInr T) (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T)

/-- The class of a disjoint union is the sum of the extensions by zero of the two classes. -/
theorem cohomologyClass_sum (S T : DecoratedSurface r) :
    (S.sum T).cohomologyClass =
      extendInl S T S.cohomologyClass + extendInr S T T.cohomologyClass :=
  rfl

/-- The pull-back of the class of `S ⊔ (T ⊔ U)` along a map of the complements of the marked
points which is given by the associativity diffeomorphism is the class of `(S ⊔ T) ⊔ U`. -/
theorem map_cohomologyClass_sumAssoc
    (ι : C(↥(MarkedPoint.pt '' ((S.sum T).sum U).marks)ᶜ,
      ↥(MarkedPoint.pt '' (S.sum (T.sum U)).marks)ᶜ))
    (hval : ∀ z, (ι z : (S.sum (T.sum U)).surface.carrier) =
      ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface z.1)
    (hι : MapsTo ι (Subtype.val ⁻¹' range ((S.sum T).sum U).base)
      (Subtype.val ⁻¹' range (S.sum (T.sum U)).base)) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι
      (S.sum (T.sum U)).cohomologyClass = ((S.sum T).sum U).cohomologyClass := by
  have hinj : Function.Injective ι := fun x y h => Subtype.ext
    ((ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface).injective
      ((hval x).symm.trans ((congrArg Subtype.val h).trans (hval y))))
  rw [cohomologyClass_sum, cohomologyClass_sum, cohomologyClass_sum, cohomologyClass_sum,
    map_add, map_add, map_add, map_add, add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · exact (relativeCohomology.map_extend_of_eq_comp 1
      (((S.sum T).sumInl U).comp (S.sumInl T)) ι (S.sumInl (T.sum U))
      (ContinuousMap.ext fun z => Subtype.ext
        (hval (((S.sum T).sumInl U) (S.sumInl T z))).symm) _ _ _ hinj hι _ _ _ _).trans
      (relativeCohomology.extend_extend_comp 1 (S.sumInl T) ((S.sum T).sumInl U)
        (S.isEmbedding_sumInl T) (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T)
        ((S.sum T).isEmbedding_sumInl U) ((S.sum T).isClopen_range_sumInl U)
        ((S.sum T).sumInl_preimage_subset U) _).symm
  · exact (congrArg (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι)
      (relativeCohomology.extend_extend_comp 1 (T.sumInl U) (S.sumInr (T.sum U))
        (T.isEmbedding_sumInl U) (T.isClopen_range_sumInl U) (T.sumInl_preimage_subset U)
        (S.isEmbedding_sumInr (T.sum U)) (S.isClopen_range_sumInr (T.sum U))
        (S.sumInr_preimage_subset (T.sum U)) _)).trans
      ((relativeCohomology.map_extend_of_eq_comp 1
        (((S.sum T).sumInl U).comp (S.sumInr T)) ι ((S.sumInr (T.sum U)).comp (T.sumInl U))
        (ContinuousMap.ext fun z => Subtype.ext
          (hval (((S.sum T).sumInl U) (S.sumInr T z))).symm) _ _ _ hinj hι _ _ _ _).trans
        (relativeCohomology.extend_extend_comp 1 (S.sumInr T) ((S.sum T).sumInl U)
          (S.isEmbedding_sumInr T) (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T)
          ((S.sum T).isEmbedding_sumInl U) ((S.sum T).isClopen_range_sumInl U)
          ((S.sum T).sumInl_preimage_subset U) _).symm)
  · exact (congrArg (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι)
      (relativeCohomology.extend_extend_comp 1 (T.sumInr U) (S.sumInr (T.sum U))
        (T.isEmbedding_sumInr U) (T.isClopen_range_sumInr U) (T.sumInr_preimage_subset U)
        (S.isEmbedding_sumInr (T.sum U)) (S.isClopen_range_sumInr (T.sum U))
        (S.sumInr_preimage_subset (T.sum U)) _)).trans
      (relativeCohomology.map_extend_of_eq_comp 1 ((S.sum T).sumInr U) ι
        ((S.sumInr (T.sum U)).comp (T.sumInr U))
        (ContinuousMap.ext fun z => Subtype.ext (hval ((S.sum T).sumInr U z)).symm)
        ((S.sum T).isEmbedding_sumInr U) ((S.sum T).isClopen_range_sumInr U)
        ((S.sum T).sumInr_preimage_subset U) hinj hι _ _ _ _)

/-- The pull-back by the associativity diffeomorphism of the class of `S ⊔ (T ⊔ U)` is the
class of `(S ⊔ T) ⊔ U`. -/
theorem isPullbackOn_sumAssoc :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface)
      ((S.sum T).sum U).cohomologyClass (S.sum (T.sum U)).cohomologyClass := by
  have hι : MapsTo (complMap (S := (S.sum T).sum U) (S' := S.sum (T.sum U)) _
        (map_sumAssoc_image_marks S T U))
      (Subtype.val ⁻¹' range ((S.sum T).sum U).base)
      (Subtype.val ⁻¹' range (S.sum (T.sum U)).base) := by
    rintro z ⟨i, hi⟩
    have := sumAssoc_base_mem_range S T U i
    rw [hi] at this
    exact this
  exact ⟨_, hι, fun _ => rfl, map_cohomologyClass_sumAssoc S T U _ (fun _ => rfl) hι⟩

/-- The left unit diffeomorphism carries the marked points of `∅ ⊔ S` onto those of `S`. -/
theorem map_emptySum_image_marks :
    MarkedPoint.map (ClosedOrientedManifold.emptySum S.surface) '' ((empty r).sum S).marks =
      S.marks := by
  change MarkedPoint.map (ClosedOrientedManifold.emptySum S.surface) ''
    (MarkedPoint.inl '' (∅ : Set (MarkedPoint r (ClosedOrientedManifold.empty 2))) ∪
      MarkedPoint.inr '' S.marks) = S.marks
  simp only [image_empty, empty_union, image_image, MarkedPoint.map_emptySum_inr, image_id']

/-- The right unit diffeomorphism carries the marked points of `S ⊔ ∅` onto those of `S`. -/
theorem map_sumEmpty_image_marks :
    MarkedPoint.map (ClosedOrientedManifold.sumEmpty S.surface) '' (S.sum (empty r)).marks =
      S.marks := by
  change MarkedPoint.map (ClosedOrientedManifold.sumEmpty S.surface) ''
    (MarkedPoint.inl '' S.marks ∪
      MarkedPoint.inr '' (∅ : Set (MarkedPoint r (ClosedOrientedManifold.empty 2)))) = S.marks
  simp only [image_empty, union_empty, image_image, MarkedPoint.map_sumEmpty_inl, image_id']

/-- The left unit diffeomorphism carries the base points of `∅ ⊔ S` to base points of `S`. -/
theorem emptySum_base_mem_range (i : Fin ((empty r).sum S).numComponentsB) :
    ClosedOrientedManifold.emptySum S.surface (((empty r).sum S).base i) ∈ range S.base := by
  refine Fin.addCases (motive := fun i => ClosedOrientedManifold.emptySum S.surface
    ((empty r).sumBase S i) ∈ range S.base) (fun i => i.elim0) (fun j => ?_) i
  rw [sumBase_natAdd]
  exact ⟨j, rfl⟩

/-- The right unit diffeomorphism carries the base points of `S ⊔ ∅` to base points of `S`. -/
theorem sumEmpty_base_mem_range (i : Fin (S.sum (empty r)).numComponentsB) :
    ClosedOrientedManifold.sumEmpty S.surface ((S.sum (empty r)).base i) ∈ range S.base := by
  refine Fin.addCases (motive := fun i => ClosedOrientedManifold.sumEmpty S.surface
    (S.sumBase (empty r) i) ∈ range S.base) (fun j => ?_) (fun i => i.elim0) i
  rw [sumBase_castAdd]
  exact ⟨j, rfl⟩

/-- The pull-back by the left unit diffeomorphism of the class of `S` is the class of
`∅ ⊔ S`. -/
theorem isPullbackOn_emptySum :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (ClosedOrientedManifold.emptySum S.surface)
      ((empty r).sum S).cohomologyClass S.cohomologyClass := by
  have hι : MapsTo (complMap (S := (empty r).sum S) (S' := S) _ (map_emptySum_image_marks S))
      (Subtype.val ⁻¹' range ((empty r).sum S).base) (Subtype.val ⁻¹' range S.base) := by
    rintro z ⟨i, hi⟩
    have := emptySum_base_mem_range S i
    rw [hi] at this
    exact this
  refine ⟨_, hι, fun _ => rfl, ?_⟩
  have h0 : (empty r).cohomologyClass = 0 := rfl
  rw [cohomologyClass_sum, h0, map_zero, zero_add]
  exact relativeCohomology.map_eq_extend_of_comp_eq_id 1 ((empty r).sumInr S) _
    (ContinuousMap.ext fun _ => Subtype.ext rfl) _ _ _
    (complMap_injective (S := (empty r).sum S) (S' := S) _ (map_emptySum_image_marks S)) hι _

/-- The pull-back by the right unit diffeomorphism of the class of `S` is the class of
`S ⊔ ∅`. -/
theorem isPullbackOn_sumEmpty :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (ClosedOrientedManifold.sumEmpty S.surface)
      (S.sum (empty r)).cohomologyClass S.cohomologyClass := by
  have hι : MapsTo (complMap (S := S.sum (empty r)) (S' := S) _ (map_sumEmpty_image_marks S))
      (Subtype.val ⁻¹' range (S.sum (empty r)).base) (Subtype.val ⁻¹' range S.base) := by
    rintro z ⟨i, hi⟩
    have := sumEmpty_base_mem_range S i
    rw [hi] at this
    exact this
  refine ⟨_, hι, fun _ => rfl, ?_⟩
  have h0 : (empty r).cohomologyClass = 0 := rfl
  rw [cohomologyClass_sum, h0, map_zero, add_zero]
  exact relativeCohomology.map_eq_extend_of_comp_eq_id 1 (S.sumInl (empty r)) _
    (ContinuousMap.ext fun _ => Subtype.ext rfl) _ _ _
    (complMap_injective (S := S.sum (empty r)) (S' := S) _ (map_sumEmpty_image_marks S)) hι _

/-- The exchange diffeomorphism carries the marked points of `S ⊔ T` onto those of `T ⊔ S`. -/
theorem map_sumComm_image_marks :
    MarkedPoint.map (ClosedOrientedManifold.sumComm S.surface T.surface) '' (S.sum T).marks =
      (T.sum S).marks := by
  change MarkedPoint.map (ClosedOrientedManifold.sumComm S.surface T.surface) ''
    (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' T.marks) =
    MarkedPoint.inl '' T.marks ∪ MarkedPoint.inr '' S.marks
  simp only [image_union, image_image, MarkedPoint.map_sumComm_inl, MarkedPoint.map_sumComm_inr,
    union_comm]

/-- The exchange diffeomorphism carries the base points of `S ⊔ T` to base points of
`T ⊔ S`. -/
theorem sumComm_base_mem_range (i : Fin (S.sum T).numComponentsB) :
    ClosedOrientedManifold.sumComm S.surface T.surface ((S.sum T).base i) ∈
      range (T.sum S).base := by
  refine Fin.addCases (motive := fun i => ClosedOrientedManifold.sumComm S.surface T.surface
    (S.sumBase T i) ∈ range (T.sumBase S)) (fun i => ?_) (fun j => ?_) i
  · rw [sumBase_castAdd]
    exact (T.inr_mem_range_sumBase S _).2 ⟨i, rfl⟩
  · rw [sumBase_natAdd]
    exact (T.inl_mem_range_sumBase S _).2 ⟨j, rfl⟩

/-- The pull-back of the class of `T ⊔ S` along a map of the complements of the marked points
which is given by the exchange diffeomorphism is the class of `S ⊔ T`. -/
theorem map_cohomologyClass_sumComm
    (ι : C(↥(MarkedPoint.pt '' (S.sum T).marks)ᶜ, ↥(MarkedPoint.pt '' (T.sum S).marks)ᶜ))
    (hval : ∀ z, (ι z : (T.sum S).surface.carrier) =
      ClosedOrientedManifold.sumComm S.surface T.surface z.1)
    (hι : MapsTo ι (Subtype.val ⁻¹' range (S.sum T).base)
      (Subtype.val ⁻¹' range (T.sum S).base)) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι
      (T.sum S).cohomologyClass = (S.sum T).cohomologyClass := by
  have hinj : Function.Injective ι := fun x y h => Subtype.ext
    ((ClosedOrientedManifold.sumComm S.surface T.surface).injective
      ((hval x).symm.trans ((congrArg Subtype.val h).trans (hval y))))
  rw [cohomologyClass_sum, cohomologyClass_sum, map_add, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact relativeCohomology.map_extend_of_eq_comp 1 (S.sumInl T) ι (T.sumInr S)
      (ContinuousMap.ext fun z => Subtype.ext (hval (S.sumInl T z)).symm)
      (S.isEmbedding_sumInl T) (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T) hinj hι
      _ _ _ _
  · exact relativeCohomology.map_extend_of_eq_comp 1 (S.sumInr T) ι (T.sumInl S)
      (ContinuousMap.ext fun z => Subtype.ext (hval (S.sumInr T z)).symm)
      (S.isEmbedding_sumInr T) (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T) hinj hι
      _ _ _ _

/-- The pull-back by the exchange diffeomorphism of the class of `T ⊔ S` is the class of
`S ⊔ T`. -/
theorem isPullbackOn_sumComm :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (ClosedOrientedManifold.sumComm S.surface T.surface)
      (S.sum T).cohomologyClass (T.sum S).cohomologyClass := by
  have hι : MapsTo (complMap (S := S.sum T) (S' := T.sum S) _ (map_sumComm_image_marks S T))
      (Subtype.val ⁻¹' range (S.sum T).base) (Subtype.val ⁻¹' range (T.sum S).base) := by
    rintro z ⟨i, hi⟩
    have := sumComm_base_mem_range S T i
    rw [hi] at this
    exact this
  exact ⟨_, hι, fun _ => rfl, map_cohomologyClass_sumComm S T _ (fun _ => rfl) hι⟩

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r]

/-- **Existence of associators**: the canonical diffeomorphism `(S ⊔ T) ⊔ U ≃ S ⊔ (T ⊔ U)` of
three decorated surfaces has a mapping cylinder. -/
theorem exists_isMappingCylinder_sumAssoc (S T U : DecoratedSurface r) :
    ∃ A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U)),
      A.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) :=
  exists_isMappingCylinder (S := (S.sum T).sum U) (S' := S.sum (T.sum U)) _
    (ClosedOrientedManifold.preserves_sumAssoc S.surface T.surface U.surface)
    (DecoratedSurface.sumAssoc_base_mem_range S T U)
    (DecoratedSurface.map_sumAssoc_image_marks S T U) (DecoratedSurface.isPullbackOn_sumAssoc S T U)

/-- **Existence of left unitors**: for every decorated surface `S` the canonical diffeomorphism
`∅ ⊔ S ≃ S` has a mapping cylinder. -/
theorem exists_isMappingCylinder_emptySum (S : DecoratedSurface r) :
    ∃ L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S,
      L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) :=
  exists_isMappingCylinder (S := (DecoratedSurface.empty r).sum S) (S' := S) _
    (ClosedOrientedManifold.preserves_emptySum S.surface)
    (DecoratedSurface.emptySum_base_mem_range S)
    (DecoratedSurface.map_emptySum_image_marks S) (DecoratedSurface.isPullbackOn_emptySum S)

/-- **Existence of right unitors**: for every decorated surface `S` the canonical
diffeomorphism `S ⊔ ∅ ≃ S` has a mapping cylinder. -/
theorem exists_isMappingCylinder_sumEmpty (S : DecoratedSurface r) :
    ∃ R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S,
      R.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface) :=
  exists_isMappingCylinder (S := S.sum (DecoratedSurface.empty r)) (S' := S) _
    (ClosedOrientedManifold.preserves_sumEmpty S.surface)
    (DecoratedSurface.sumEmpty_base_mem_range S)
    (DecoratedSurface.map_sumEmpty_image_marks S) (DecoratedSurface.isPullbackOn_sumEmpty S)

/-- The exchange diffeomorphism `S ⊔ T ≃ T ⊔ S` of two decorated surfaces has a mapping
cylinder. -/
theorem exists_isMappingCylinder_sumComm (S T : DecoratedSurface r) :
    ∃ X : DecoratedCobordism (S.sum T) (T.sum S),
      X.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) :=
  exists_isMappingCylinder (S := S.sum T) (S' := T.sum S) _
    (ClosedOrientedManifold.preserves_sumComm S.surface T.surface)
    (DecoratedSurface.sumComm_base_mem_range S T)
    (DecoratedSurface.map_sumComm_image_marks S T) (DecoratedSurface.isPullbackOn_sumComm S T)

/-- The composite of two diffeomorphisms of surfaces of decorated surfaces, each of which
preserves orientation and carries the base points, the marked points and the class of its source
to those of its target, has a mapping cylinder. -/
theorem exists_isMappingCylinder_trans {S S' S'' : DecoratedSurface r}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hfbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hfmarks : MarkedPoint.map f '' S.marks = S'.marks)
    (hfclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass)
    (hg : S'.surface.orientation.Preserves S''.surface.orientation g)
    (hgbase : ∀ i, g (S'.base i) ∈ range S''.base)
    (hgmarks : MarkedPoint.map g '' S'.marks = S''.marks)
    (hgclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S'.cohomologyClass S''.cohomologyClass) :
    ∃ X : DecoratedCobordism S S'', X.IsMappingCylinder (f.trans g) := by
  have hgf : S.surface.orientation.Preserves S''.surface.orientation (g ∘ f) :=
    Manifold.Orientation.Preserves.comp hg hf (g.mdifferentiable (by simp))
      (f.mdifferentiable (by simp))
  refine exists_isMappingCylinder (f.trans g) hgf (fun i => ?_) ?_ ?_
  · obtain ⟨j, hj⟩ := hfbase i
    obtain ⟨l, hl⟩ := hgbase j
    exact ⟨l, hl.trans (congrArg g hj)⟩
  · rw [← hgmarks, ← hfmarks, image_image]
    exact image_congr fun p _ => MarkedPoint.map_trans f g p
  · obtain ⟨ι, hι, hιf, hc⟩ := hfclass
    obtain ⟨κ, hκ, hκg, hc'⟩ := hgclass
    refine ⟨κ.comp ι, hκ.comp hι, fun x => ?_, ?_⟩
    · rw [ContinuousMap.comp_apply, hκg, hιf]
      rfl
    · rw [← hc, ← hc']
      exact (relativeCohomology.map_map ℤ _ 1 κ ι hκ hι _ _).symm

/-- A decorated cobordism from `∅ ⊔ (S ⊔ S)` to `S ⊔ S` which is a mapping cylinder of the left
unit diffeomorphism followed by the exchange of the two copies of `S`. -/
theorem exists_isMappingCylinder_emptySum_trans_sumComm (S : DecoratedSurface r) :
    ∃ X : DecoratedCobordism ((DecoratedSurface.empty r).sum (S.sum S)) (S.sum S),
      X.IsMappingCylinder ((ClosedOrientedManifold.emptySum (S.sum S).surface).trans
        (ClosedOrientedManifold.sumComm S.surface S.surface)) :=
  exists_isMappingCylinder_trans (S := (DecoratedSurface.empty r).sum (S.sum S))
    (S' := S.sum S) (S'' := S.sum S) _ _
    (ClosedOrientedManifold.preserves_emptySum (S.sum S).surface)
    (DecoratedSurface.emptySum_base_mem_range (S.sum S))
    (DecoratedSurface.map_emptySum_image_marks (S.sum S))
    (DecoratedSurface.isPullbackOn_emptySum (S.sum S))
    (ClosedOrientedManifold.preserves_sumComm S.surface S.surface)
    (DecoratedSurface.sumComm_base_mem_range S S)
    (DecoratedSurface.map_sumComm_image_marks S S) (DecoratedSurface.isPullbackOn_sumComm S S)

/-- A decorated cobordism from `(S ⊔ S) ⊔ ∅` to `S ⊔ S` which is a mapping cylinder of the right
unit diffeomorphism followed by the exchange of the two copies of `S`. -/
theorem exists_isMappingCylinder_sumEmpty_trans_sumComm (S : DecoratedSurface r) :
    ∃ X : DecoratedCobordism ((S.sum S).sum (DecoratedSurface.empty r)) (S.sum S),
      X.IsMappingCylinder ((ClosedOrientedManifold.sumEmpty (S.sum S).surface).trans
        (ClosedOrientedManifold.sumComm S.surface S.surface)) :=
  exists_isMappingCylinder_trans (S := (S.sum S).sum (DecoratedSurface.empty r))
    (S' := S.sum S) (S'' := S.sum S) _ _
    (ClosedOrientedManifold.preserves_sumEmpty (S.sum S).surface)
    (DecoratedSurface.sumEmpty_base_mem_range (S.sum S))
    (DecoratedSurface.map_sumEmpty_image_marks (S.sum S))
    (DecoratedSurface.isPullbackOn_sumEmpty (S.sum S))
    (ClosedOrientedManifold.preserves_sumComm S.surface S.surface)
    (DecoratedSurface.sumComm_base_mem_range S S)
    (DecoratedSurface.map_sumComm_image_marks S S) (DecoratedSurface.isPullbackOn_sumComm S S)

end DecoratedCobordism

end CGP
