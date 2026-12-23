import Canon.HigherFusion.GappedBoundary.Proofs.QuasicategoryColimits.Colimits
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeMaps
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# Colimits of the complete Segal space as initial objects of slices

A colimit of a diagram `p : K ⟶ C` in an infinity-category is an initial object of the slice
`C_{p/}`, whose objects are the extensions of `p` to a cone (Lurie, *Higher topos theory*,
Definition 1.2.13.4). These are the colimit cocones of `p` in the complete Segal space of `C`.

## Main definitions and results

* `HigherFusion.QuasicategoryDiagrams.exists_coneContraction`: a cone contracts onto its tip.
* `HigherFusion.QuasicategoryDiagrams.sliceCocone`: the cocone of an object of the slice.
* `HigherFusion.QuasicategoryDiagrams.isColimitCocone_coneDesc_iff`
* `HigherFusion.QuasicategoryDiagrams.isColimitCocone_sliceCocone_iff`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits HigherCat
  HigherFusion InfinityCat

namespace HigherFusion.QuasicategoryDiagrams

open ComparisonTheorems.CompositeAlgebra ComparisonTheorems.ColimitSlice

variable {C K : SSet.{0}}

/-- The later of two times, on a cylinder. -/
def later (K : SSet.{0}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
  (α_ K Δ[1] Δ[1]).hom ≫ K ◁ squareMax

/-- The later of a time and `0` is that time. -/
theorem ι₀_later : SSet.ι₀ ≫ later K = 𝟙 _ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨k, t⟩ => Prod.ext rfl ?_
  exact SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.zero_le _)

/-- The later of a time and `1` is `1`. -/
theorem ι₁_later : SSet.ι₁ ≫ later K = fst K Δ[1] ≫ SSet.ι₁ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨k, t⟩ => Prod.ext rfl ?_
  exact SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.le_last _)

/-- The later of `0` and a time is that time. -/
theorem ι₀_whiskerRight_later : SSet.ι₀ ▷ Δ[1] ≫ later K = 𝟙 _ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨k, t⟩ => Prod.ext rfl ?_
  exact SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.zero_le _)

/-- The later of `1` and a time is `1`. -/
theorem ι₁_whiskerRight_later : SSet.ι₁ ▷ Δ[1] ≫ later K = fst K Δ[1] ≫ SSet.ι₁ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨k, t⟩ => Prod.ext rfl ?_
  exact SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _)

/-- **A cone contracts onto its tip.** The contraction keeps the tip fixed and moves the base
through the cylinder. -/
theorem exists_coneContraction (K : SSet.{0}) : ∃ κ : cone K ⊗ Δ[1] ⟶ cone K,
    SSet.ι₀ ≫ κ = 𝟙 _ ∧ SSet.ι₁ ≫ κ = SSet.const (coneVertex K) ∧
      conePoint K ▷ Δ[1] ≫ κ = SSet.const (coneVertex K) ∧
        coneBase K ▷ Δ[1] ≫ κ = pushout.inl _ _ := by
  have sq := (IsPushout.of_hasPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1])
    (SSet.stdSimplex.isTerminalObj₀.from K)).map (tensorRight (Δ[1] : SSet.{0}))
  have cond : (tensorRight Δ[1]).map (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ later K ≫ pushout.inl _ _ =
      (tensorRight Δ[1]).map (SSet.stdSimplex.isTerminalObj₀.from K) ≫
        SSet.const (coneVertex K) := by
    rw [SSet.comp_const, ← Category.assoc]
    refine (congrArg (· ≫ pushout.inl _ _) ι₁_whiskerRight_later).trans ?_
    rw [Category.assoc, ι₁_inl, SSet.comp_const]
  let κ : cone K ⊗ Δ[1] ⟶ cone K := sq.desc _ _ cond
  have κl : pushout.inl _ _ ▷ Δ[1] ≫ κ = later K ≫ pushout.inl _ _ := sq.inl_desc _ _ cond
  have κr : conePoint K ▷ Δ[1] ≫ κ = SSet.const (coneVertex K) := sq.inr_desc _ _ cond
  have hv (g : cone K ⟶ cone K) (h : conePoint K ≫ g = SSet.const (coneVertex K)) :
      g.app _ (coneVertex K) = coneVertex K :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (SSet.const_app_vertex _ _)
  refine ⟨κ, cone_hom_ext ?_ ?_, cone_hom_ext ?_ ?_, κr, ?_⟩
  · rw [← SSet.ι₀_comp_assoc, κl, ← Category.assoc, ι₀_later, Category.id_comp, Category.comp_id]
  · exact hv _ (by rw [← SSet.ι₀_comp_assoc, κr, SSet.comp_const])
  · rw [← SSet.ι₁_comp_assoc, κl, ← Category.assoc, ι₁_later, Category.assoc, ι₁_inl,
      SSet.comp_const, SSet.comp_const]
  · exact (hv _ (by rw [← SSet.ι₁_comp_assoc, κr, SSet.comp_const])).trans
      (SSet.const_app_vertex _ _).symm
  · rw [coneBase, comp_whiskerRight, Category.assoc, κl, ← Category.assoc, ι₀_whiskerRight_later,
      Category.id_comp]

/-- The map out of the cone that belongs to a cocone `h` with cone point `x` is a colimit cocone in
the complete Segal space exactly when `h` is a colimit cocone in the infinity-category. -/
theorem isColimitCocone_coneDesc_iff [SSet.Quasicategory C] (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : SSet.ι₁ ≫ h = SSet.const x) :
    HigherFusion.IsColimitCocone (discreteSpace.map (coneBase K))
        (coherentDiagram (coneDesc h x hx)) ↔ InfinityCat.IsColimitCocone h x := by
  obtain ⟨κ, κ₀, κ₁, κt, κb⟩ := exists_coneContraction K
  have e : SSet.yonedaEquiv.symm (coneVertex K) = conePoint K := by
    rw [conePoint_eq_const, SSet.yonedaEquiv_symm_zero]
  rw [isColimitCocone_coherentDiagram_iff (coneBase K) κ₀ κ₁ (by rw [e, κt]), ← Category.assoc, κb,
    coneDesc, pushout.inl_desc]
  exact Iff.of_eq (congrArg _ (coneDesc_coneVertex h x hx))

variable {p : K ⟶ C}

/-- The natural transformation from `p` to the constant diagram at the tip that belongs to a vertex
of the slice `C_{p/}`, a map `K ⋆ Δ[0] ⟶ C`. -/
def sliceCocone (s : (SSet.sliceUnder p) _⦋0⦌) : K ⊗ Δ[1] ⟶ C :=
  lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ▷ Δ[1] ≫ cylinder s

/-- The cocone of an object of the slice starts at the diagram. -/
theorem ι₀_sliceCocone (s : (SSet.sliceUnder p) _⦋0⦌) : SSet.ι₀ ≫ sliceCocone s = p := by
  rw [sliceCocone, SSet.ι₀_comp_assoc]
  refine (congrArg (lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ ·)
    (ι₀_cylinder s)).trans ?_
  exact (lift_fst_assoc _ _ _).trans (Category.id_comp p)

/-- The cocone of an object of the slice ends at its cone point. -/
theorem ι₁_sliceCocone (s : (SSet.sliceUnder p) _⦋0⦌) :
    SSet.ι₁ ≫ sliceCocone s = SSet.const ((projection p).app _ s) := by
  rw [sliceCocone, SSet.ι₁_comp_assoc]
  refine (congrArg (lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ ·)
    (ι₁_cylinder s)).trans ((lift_snd_assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (SSet.yonedaEquiv_symm_zero _)).trans (SSet.comp_const _ _)

/-- The cocone of an object of the slice is its image in the alternative slice. -/
theorem coconeVertexOf_sliceCocone (s : (SSet.sliceUnder p) _⦋0⦌) :
    altSlice.coconeVertexOf (sliceCocone s) ((projection p).app _ s) (ι₀_sliceCocone s)
      (ι₁_sliceCocone s) = (comparison p).app _ s := by
  have e : fst K Δ[0] ≫ lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Subtype.ext (Prod.ext ?_ (SSet.yonedaEquiv_symm_zero _).symm)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ cylinder s) ((comp_whiskerRight _ _ _).symm.trans
    ((congrArg (· ▷ Δ[1]) e).trans (id_whiskerRight _ _)))).trans (Category.id_comp _)

/-- **The colimits of the complete Segal space are those of the infinity-category.** An object of
the slice `C_{p/}` under a diagram `p : K ⟶ C` is initial, which means that it is a colimit of `p`,
exactly when the diagram that it gives on the cone on `K` is a colimit cocone in the complete Segal
space of `C`. -/
theorem isColimitCocone_sliceCocone_iff [SSet.Quasicategory C] (s : (SSet.sliceUnder p) _⦋0⦌) :
    HigherFusion.IsColimitCocone (discreteSpace.map (coneBase K))
        (coherentDiagram (coneDesc (sliceCocone s) _ (ι₁_sliceCocone s))) ↔
      SSet.IsColimitVertex s := by
  rw [isColimitCocone_coneDesc_iff, isColimitVertex_iff_comparison, ← coconeVertexOf_sliceCocone]
  exact isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_sliceCocone s) _

end HigherFusion.QuasicategoryDiagrams
