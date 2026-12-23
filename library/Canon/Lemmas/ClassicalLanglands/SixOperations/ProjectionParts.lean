import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDimension

/-!
# A product split by the dimensions of its first factor

The part of dimension `n` of a smooth variety `X` is smooth of relative dimension `n`.  For a
second variety `Y` the products of these parts with `Y` are finitely many disjoint open and closed
subvarieties covering `X × Y`, over which the projection to `Y` is again a projection.

## Main results

* `ClassicalLanglands.ProperComparison.smoothOfRelativeDimension_dimensionPart`
* `ClassicalLanglands.ProperComparison.productPart`
* `ClassicalLanglands.ProperComparison.iSup_opensRange_productPart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] (X Y : SmoothVariety k)

/-- The dimensions of the parts of `X`. -/
abbrev PartIndex := {n : ℕ // dimensionLocus X.obj n ≠ ⊥}

instance : Finite (PartIndex X) :=
  haveI : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  finite_nonempty_of_cover (pairwise_disjoint_dimensionLocus X.obj) (iSup_dimensionLocus X.obj)

/-- The part of `X` of a given dimension. -/
abbrev dimensionPart (n : ℕ) : SmoothVariety k :=
  restrictOpen X (dimensionLocus X.obj n)

/-- The part of dimension `n` is smooth of relative dimension `n`. -/
instance smoothOfRelativeDimension_dimensionPart (n : ℕ) :
    SmoothOfRelativeDimension n (dimensionPart X n).obj.hom :=
  smoothOfRelativeDimension_dimensionLocus X.obj n

/-- The product with `Y` of an open subvariety of `X`, mapped to `X × Y`. -/
def productPart (n : ℕ) :
    pullbackVariety (toPoint (dimensionPart X n)) (toPoint Y) ⟶
      pullbackVariety (toPoint X) (toPoint Y) :=
  ObjectProperty.homMk (Over.homMk
    (pullback.map (toSchemeHom (toPoint (dimensionPart X n))) (toSchemeHom (toPoint Y))
      (toSchemeHom (toPoint X)) (toSchemeHom (toPoint Y)) (dimensionLocus X.obj n).ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans
      (congrArg (· ≫ Y.obj.hom) (Category.comp_id _))))

/-- On a part the projection is the projection. -/
theorem productPart_pullbackSnd (n : ℕ) :
    productPart X Y n ≫ pullbackSnd (toPoint X) (toPoint Y) =
      pullbackSnd (toPoint (dimensionPart X n)) (toPoint Y) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- The part is the preimage of the part of `X`. -/
theorem range_productPart (n : ℕ) :
    Set.range (toSchemeHom (productPart X Y n)) = fstDimensionLocus X Y n := by
  refine (Scheme.Pullback.range_map _ _ (toSchemeHom (toPoint X)) (toSchemeHom (toPoint Y))
    (dimensionLocus X.obj n).ι (𝟙 Y.obj.left) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).trans ?_
  rw [Scheme.Opens.range_ι]
  exact (congrArg (_ ∩ ·) ((congrArg _ Set.range_id).trans Set.preimage_univ)).trans
    (Set.inter_univ _)

instance (n : ℕ) : IsOpenImmersion (toSchemeHom (productPart X Y n)) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) (e₁ := rfl)
    (e₂ := (Category.id_comp _).symm) (inferInstanceAs (IsOpenImmersion (dimensionLocus X.obj n).ι))
    (inferInstanceAs (IsOpenImmersion (𝟙 Y.obj.left)))

/-- The parts are closed. -/
theorem isClosedImmersion_productPart (n : ℕ) :
    IsClosedImmersion (toSchemeHom (productPart X Y n)) :=
  IsClosedImmersion.of_isPreimmersion _ (by
    rw [range_productPart]
    exact isClosed_of_cover (pairwise_disjoint_fstDimensionLocus X Y)
      (iSup_fstDimensionLocus X Y) n)

theorem opensRange_productPart (n : ℕ) :
    (toSchemeHom (productPart X Y n)).opensRange = fstDimensionLocus X Y n :=
  Opens.ext (range_productPart X Y n)

theorem pairwise_disjoint_productPart : Pairwise fun i i' : PartIndex X =>
    (toSchemeHom (productPart X Y i)).opensRange ⊓ (toSchemeHom (productPart X Y i')).opensRange =
      ⊥ := fun i i' h => by
  show _ ⊓ _ = ⊥
  rw [opensRange_productPart, opensRange_productPart]
  exact pairwise_disjoint_fstDimensionLocus X Y (Subtype.coe_ne_coe.2 h)

theorem iSup_opensRange_productPart :
    ⨆ i : PartIndex X, (toSchemeHom (productPart X Y i)).opensRange = ⊤ := by
  simp only [opensRange_productPart]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1
    ((iSup_fstDimensionLocus X Y).ge (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨n, fun h => (h ▸ (show _ ∈ dimensionLocus X.obj n from hn) :
    _ ∈ (⊥ : X.obj.left.Opens))⟩, hn⟩

end ClassicalLanglands.ProperComparison
