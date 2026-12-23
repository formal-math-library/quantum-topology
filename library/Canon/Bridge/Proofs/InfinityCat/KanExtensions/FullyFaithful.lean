import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.FinalPoint
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.FibreHomSpace
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.Comparison
import Canon.Bridge.Proofs.InfinityCat.VertexFibre
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces

/-!
# Kan extension along a fully faithful functor

For a fully faithful functor `f : C ⟶ D` and an object `a` of `C` the identity of `f a` is a final
point of `C ×_D D_{/f a}`: the fibres of the slices are the mapping spaces, on which `f` is a
homotopy equivalence.  So the leg of a colimit cocone at this point is an equivalence, which makes
the unit of left Kan extension along `f` invertible.

See more: Lurie, *Higher topos theory*, Propositions 4.3.2.15 and 4.3.3.7.

## Main results

* `InfinityCat.KanExtensions.isHomEquivalence_of_isFullyFaithful`
* `InfinityCat.KanExtensions.isInvertibleEdge_leg`
* `InfinityCat.KanExtensions.isInvertibleEdge_leg_pullback`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}}

/-- The collapsing cylinder of the slice over a vertex commutes with maps. -/
theorem mapTo_slimCocone (f : C ⟶ D) (y : C _⦋0⦌) :
    overVertex.mapTo f y ▷ Δ[1] ≫ altSliceOver.slimCocone (f.app _ y) =
      altSliceOver.slimCocone y ≫ f := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  change D.map _ (D.map _ (f.app _ z.1.1)) = f.app _ (C.map _ (C.map _ z.1.1))
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  rfl

/-- The cylinder of a map to a mapping space followed by the map of mapping spaces of `f`. -/
theorem homSpaceCylinder_mapSpaceMap (f : C ⟶ D) {x y : C _⦋0⦌} {Z : SSet.{u}}
    (k : Z ⟶ homSpace C x y) :
    homSpaceCylinder (k ≫ mapSpaceMap f x y : Z ⟶ homSpace D (f.app _ x) (f.app _ y)) =
      homSpaceCylinder k ≫ f := by
  refine Eq.trans (congrArg uncurry ?_) (uncurry_natural_right _ _)
  exact (Category.assoc _ _ _).trans
    ((congrArg (k ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)

variable [Quasicategory C] [Quasicategory D]

variable {f : C ⟶ D}

/-- A fully faithful functor of quasicategories is a weak equivalence on the fibres of the slices
over vertices. -/
theorem isHomEquivalence_of_isFullyFaithful (hf : IsFullyFaithful f) : IsHomEquivalence f := by
  intro σ y
  obtain ⟨x, rfl⟩ : ∃ x, σ = const x :=
    ⟨yonedaEquiv σ, by rw [← altSliceOver.yonedaEquiv_symm_eq_const, Equiv.symm_apply_apply]⟩
  obtain ⟨φ, hφ, hφw⟩ := exists_fibre_toHomSpace x y rfl
  obtain ⟨ψ, hψ, hψw⟩ := exists_fibre_toHomSpace (f.app _ x) (f.app _ y) (const_comp x f)
  have he : (fibreMap f (const x) y ≫ ψ : _ ⟶ homSpace D (f.app _ x) (f.app _ y)) =
      φ ≫ mapSpaceMap f x y := by
    refine homSpaceCylinder_injective ?_
    rw [← cancel_epi (β_ _ Δ[1]).hom]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (homSpaceCylinder_mapSpaceMap f φ).symm)
    rw [reassoc_of% hφ,
      homSpaceCylinder_comp, ← BraidedCategory.braiding_naturality_left_assoc, hψ,
      ← mapTo_slimCocone, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, fibreMap]
    exact congrArg (· ▷ Δ[1] ≫ altSliceOver.slimCocone _) (Subcomplex.lift_ι _ _)
  have hm : Canon.IsWeakEquivalence (mapSpaceMap f x y) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (Export.isWeakEquivalence_of_isHomotopyEquivalence (isFullyFaithful_iff.1 hf x y))
  refine (Canon.IsWeakEquivalence.comp_iff_left hψw).1 ?_
  rw [he]
  exact hφw.comp hm

variable [Quasicategory E]

/-- For a fully faithful functor the leg of a colimit cocone on `C ×_D D_{/f a}` at the identity
of `f a` is an equivalence. -/
theorem isInvertibleEdge_leg (hf : IsFullyFaithful f) (a : C _⦋0⦌)
    {k : (baseChange.complex f (overVertex.forget (f.app _ a)) : SSet.{u}) ⊗ Δ[1] ⟶ E}
    {z : E _⦋0⦌} (hk : IsColimitCocone k z)
    (w : (baseChange.complex f (overVertex.forget (f.app _ a)) : SSet.{u}) _⦋0⦌)
    (hw : w.1 = (overVertex.idVertex (f.app _ a), a)) :
    IsInvertibleEdge (Edge.mk' (leg k w)) := by
  obtain ⟨Z, t, q, p, hZ, ht, hp, htq, hq⟩ :=
    exists_finalPoint_pullback (isHomEquivalence_of_isFullyFaithful hf) a
      (Edge.id (f.app _ a))
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Edge.id_edge _).symm (isEquivalenceEdge_σ _))
  obtain rfl : w = q.app _ (yonedaEquiv p) := by
    refine Subtype.ext (hw.trans (Eq.trans ?_ hq.symm))
    exact Prod.ext (Subtype.ext (Edge.id_edge _).symm) rfl
  refine (isInvertibleEdge_iff_isEquivalenceEdge _).2 ?_
  exact isEquivalenceEdge_leg_of_point stdSimplex.isTerminalObj₀ (yonedaEquiv (𝟙 _)) p hp t ht q
    htq (isColimitCocone_iff_isColimitCylinder.1 hk)

/-- The same for the slice over `f a` in join form, pulled back along `f`. -/
theorem isInvertibleEdge_leg_pullback (hf : IsFullyFaithful f) (a : C _⦋0⦌)
    {k : pullback f (Export.sliceOverVertexForget (f.app _ a)) ⊗ Δ[1] ⟶ E}
    {z : E _⦋0⦌} (hk : IsColimitCocone k z)
    (w : (pullback f (Export.sliceOverVertexForget (f.app _ a))) _⦋0⦌)
    (hw₁ : (pullback.fst _ _ : pullback f (Export.sliceOverVertexForget (f.app _ a)) ⟶ _).app _ w
      = a)
    (hw₂ : (Export.SliceOverVertexBridge.iso (f.app _ a)).hom.app _
      ((pullback.snd _ _ : pullback f (Export.sliceOverVertexForget (f.app _ a)) ⟶ _).app _ w) =
        overVertex.idVertex (f.app _ a)) :
    IsInvertibleEdge (Edge.mk' (leg k w)) := by
  let e := Export.SliceOverVertexBridge.iso (f.app _ a)
  have hP : IsPullback (pullback.fst f (Export.sliceOverVertexForget (f.app _ a)))
      (pullback.snd _ _ ≫ e.hom) f (overVertex.forget (f.app _ a)) :=
    (IsPullback.of_hasPullback f (Export.sliceOverVertexForget (f.app _ a))).of_iso
      (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [sliceOverVertexForget_eq, e])
  let j := (baseChange.isPullback f (overVertex.forget (f.app _ a))).isoIsPullback _ _ hP
  have : Mono j.hom := inferInstance
  have hj : IsColimitCocone (j.hom ▷ Δ[1] ≫ k) z := by
    rw [isColimitCocone_iff_isColimitCylinder,
      IsColimitCylinder.precomp_iff_rightAnodyne hk.choose j.hom (rightAnodyne.of_isIso _)]
    exact isColimitCocone_iff_isColimitCylinder.1 hk
  have h := isInvertibleEdge_leg hf a hj (j.inv.app _ w) (Prod.ext ?_ ?_)
  · rw [isInvertibleEdge_iff_isEquivalenceEdge] at h ⊢
    refine isEquivalenceEdge_of_edge_eq ?_ h
    show k.app _ (j.hom.app _ (_ : _ _⦋1⦌), _) = k.app _ (_, _)
    refine congrArg (k.app _) (Prod.ext ?_ rfl)
    exact (σ_naturality_apply j.hom 0 (j.inv.app _ w)).trans
      (congrArg _ (Iso.inv_hom_id_app_apply j _ w))
  · refine Eq.trans ?_ hw₂
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsPullback.isoIsPullback_inv_snd _ _
      (baseChange.isPullback f (overVertex.forget (f.app _ a))) hP) _) w
  · refine Eq.trans ?_ hw₁
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsPullback.isoIsPullback_inv_fst _ _
      (baseChange.isPullback f (overVertex.forget (f.app _ a))) hP) _) w

end InfinityCat.KanExtensions
