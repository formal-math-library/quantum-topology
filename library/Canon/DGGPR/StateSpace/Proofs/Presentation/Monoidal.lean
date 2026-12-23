/-
Products on the quotients by the minimal kernel over pointed surfaces.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.Finite

/-!
# Products of the quotients are bijective

For surfaces with projective points products are bijective when those of the universal
construction span.  A pair of sites in a component without projective points presents a surface
and its disjoint unions by surfaces that lack fewer, so products are bijective for all surfaces.

## Main results

* `FieldTheoryResults.DGGPR.bijective_join`: products are bijective.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory Set DGGPR DGGPR.Finger DGGPR.StateSpace
  DGGPR.Spanning DGGPR.Universal Canon Canon.SpinTQFT

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A disjoint union of surfaces with projective points has them. -/
theorem hasProjectivePoints_sum {S T : DecoratedSurface C} (hS : HasProjectivePoints S)
    (hT : HasProjectivePoints T) : HasProjectivePoints (S.sum T) := by
  rintro (x | x)
  · obtain ⟨p, hp, hpx, hP⟩ := hS x
    exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩,
      continuous_inl.image_connectedComponent_subset x ⟨p.pt, hpx, rfl⟩, hP⟩
  · obtain ⟨p, hp, hpx, hP⟩ := hT x
    exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩,
      continuous_inr.image_connectedComponent_subset x ⟨p.pt, hpx, rfl⟩, hP⟩

variable {L : CobordismLaws C} {k : Type w} [Field k]
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}

/-- The pairs of sites present every surface. -/
def HasPresentations (L : CobordismLaws C) : Prop :=
  ∀ (S : DecoratedSurface C) (P : SitePair S),
    IsPresented (fun T : Cob L => HasProjectivePoints T.surface) P.cap P.capSecond P.capFirst

/-- **Products with a surface of lower count.** If products with every surface that lacks fewer
projective points are bijective, so are those with the surface. -/
theorem bijective_join_step (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (hpres : HasPresentations L) (Y : Cob L) (S : DecoratedSurface C)
    (hpoint : ∀ R : DecoratedSurface C, HasProjectivePoints R → Function.Bijective
      (TensorProduct.lift
        (FillingKernel.join (K := pointedKernel τ) (X := (⟨R⟩ : Cob L)) (Y := Y)))) :
    Function.Bijective (TensorProduct.lift
      (FillingKernel.join (K := pointedKernel τ) (X := (⟨S⟩ : Cob L)) (Y := Y))) := by
  induction hn : lackingCount S using Nat.strong_induction_on generalizing S with | _ n ih => ?_
  by_cases hS : HasProjectivePoints S
  · exact hpoint S hS
  obtain ⟨c, hc⟩ := exists_lacking_point (mt hasProjectivePoints_iff.2 hS)
  obtain ⟨P, hP⟩ := hpair S c
  obtain ⟨m, ⟨D⟩⟩ := exists_markTubes Y.surface
  refine (hpres S P).bijective_join (fun z => isEmptyElim
    (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) z)
    (P.isPresented_whiskerRight D (hpres _ (P.sumLeft D))) (fun i => ?_) fun p => ?_
  · exact ih _ (hn ▸ P.lackingCount_under_lt i.1 i.2.property hc hP) _ rfl
  · exact (ih _ (hn ▸ (P.lackingCount_double_le false p.1.obj p.2.obj).trans_lt
      (P.lackingCount_under_lt false p.1.property hc hP)) _ rfl).2

/-- **Products are bijective** on the quotients. -/
theorem bijective_join (hmul : ∀ f g : 𝟙_ (Cob L) ⟶ 𝟙_ (Cob L), τ (f ≫ g) = τ f * τ g)
    (hspan : ∀ X Y : Cob L, Function.Surjective
      (TensorProduct.lift (Space.join (τ := τ) (X := X) (Y := Y))))
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (hpres : HasPresentations L) (X Y : Cob L) :
    Function.Bijective (TensorProduct.lift
      (FillingKernel.join (K := pointedKernel τ) (X := X) (Y := Y))) := by
  have hboth : ∀ Y : Cob L, HasProjectivePoints Y.surface → ∀ X : Cob L, Function.Bijective
      (TensorProduct.lift (FillingKernel.join (K := pointedKernel τ) (X := X) (Y := Y))) :=
    fun Y hY X => bijective_join_step hpair hpres Y X.surface fun S hS =>
      bijective_join_of_mem hmul hS hY (hasProjectivePoints_sum hS hY) (hspan _ _)
  refine bijective_join_step hpair hpres Y X.surface fun S hS => ?_
  have hswap : TensorProduct.lift
      (FillingKernel.join (K := pointedKernel τ) (X := (⟨S⟩ : Cob L)) (Y := Y)) =
      FillingKernel.map (β_ Y (⟨S⟩ : Cob L)).hom ∘ₗ TensorProduct.lift FillingKernel.join ∘ₗ
        (TensorProduct.comm k _ _).toLinearMap :=
    TensorProduct.ext' fun v w => (FillingKernel.map_braiding_join w v).symm
  rw [hswap, LinearMap.coe_comp, LinearMap.coe_comp]
  refine Function.Bijective.comp (?_ : Function.Bijective
    (FillingKernel.map (K := pointedKernel τ) (β_ Y (⟨S⟩ : Cob L)).hom))
    ((hboth ⟨S⟩ hS Y).comp (TensorProduct.comm k _ _).bijective)
  exact Function.bijective_iff_has_inverse.2 ⟨FillingKernel.map (β_ Y (⟨S⟩ : Cob L)).inv,
    fun v => by rw [FillingKernel.map_map, Iso.hom_inv_id, FillingKernel.map_id,
      LinearMap.id_apply],
    fun v => by rw [FillingKernel.map_map, Iso.inv_hom_id, FillingKernel.map_id,
      LinearMap.id_apply]⟩

end FieldTheoryResults.DGGPR

end
