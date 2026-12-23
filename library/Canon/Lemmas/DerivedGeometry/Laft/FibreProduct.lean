import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Fibre products of prestacks locally almost of finite type

Homotopy fibre products of spaces commute with limits and with filtered colimits. So fibre products
of prestacks keep convergence and preservation of filtered colimits of truncated algebras.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.4.

## Main results

* `DerivedGeometry.Prestack.preservesFilteredColimitsOfTruncated_fibreProduct`
* `DerivedGeometry.Prestack.isLocallyAlmostOfFiniteType_fibreProduct`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- **Fibre products keep preservation of filtered colimits of truncated algebras.** -/
theorem preservesFilteredColimitsOfTruncated_fibreProduct {n : ℕ}
    (hX : PreservesFilteredColimitsOfTruncated n X) (hU : PreservesFilteredColimitsOfTruncated n U)
    (hV : PreservesFilteredColimitsOfTruncated n V) :
    PreservesFilteredColimitsOfTruncated n (fibreProduct f g) := by
  intro J _ _ h x hh
  let K : SSet.{u + 1} := nerve (AsSmall.{u + 1} J)
  let h' : K ⊗ Δ[1] ⟶ animatedAlgebras k := h ≫ (animatedAlgebras.truncated n).ι
  let h₀ := snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h'
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  have hstart : ∀ W : Prestack k, PreservesFilteredColimitsOfTruncated n W →
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.proj h₀) ι₀) := fun W hW =>
    isWeakEquivalence_fst_of_pointsAtStart W h' rfl
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hW J h x hh))
  suffices key : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (fibreProduct f (g ≫ 𝟙 V)).proj h₀) ι₀) by
    rw [Category.comp_id] at key
    exact (Ulift.isWeakEquivalence_iff_higherCat _).2
      ((isWeakEquivalence_fst_iff_pointsAtStart _ h' rfl).1 key)
  let Q := fibreProduct f (𝟙 V)
  let π := Hom.points (fibreProduct.fst f (𝟙 V))
  have hπ : π ≫ X.proj = Q.proj := Hom.points_proj _
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp π :=
    (isPointwiseEquivalence_id V).rlp_monomorphisms_fst f
  have hQ : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Q.proj h₀) ι₀) := by
    refine Eventual.isWeakEquivalence_start_of_fibrewise Q.property X.property π hπ (fun b => ?_)
      (hstart X hX)
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
      (f' := pullback.fst Q.proj (SSet.const (X := Δ[0]) b))
      (f := pullback.fst X.proj (SSet.const (X := Δ[0]) b)) ?_ hrlp)
    refine IsPullback.of_bot ?_ (SSet.pullbackFibreMap_fst _ _ _).symm
      (IsPullback.of_hasPullback X.proj (SSet.const b))
    rw [SSet.pullbackFibreMap_snd, hπ]
    exact IsPullback.of_hasPullback Q.proj (SSet.const b)
  refine Eventual.isWeakEquivalence_start_of_isPullback
    (fibreProduct.isPullback_mapRight_snd f (𝟙 V) g) (Hom.points_proj _) (Hom.points_proj _)
    (Hom.points_proj _) (fibreProduct.leftFibrations_snd f (𝟙 V)) U.property V.property
    (x := (animatedAlgebras.truncated n).ι.app _ x) ?_ (fun A _ s =>
      exists_homotopy_const_nerve_of_isFiltered A s) hQ (hstart U hU) (hstart V hV)
  rw [show ι₁ ≫ h' = (ι₁ ≫ h) ≫ (animatedAlgebras.truncated n).ι from
    (Category.assoc _ _ _).symm, hh.1, const_comp]

/-- **Fibre products keep convergence.** -/
theorem isConvergent_fibreProduct (hX : IsConvergent X) (hU : IsConvergent U)
    (hV : IsConvergent V) : IsConvergent (fibreProduct f g) := fun T hT => by
  have : (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up :
      AsSmall.{u + 1} ℕᵒᵖ ⥤ AsSmall.{u + 1} (WithInitial ℕᵒᵖ)).Faithful :=
    ⟨fun {_ _} _ _ h => ULift.ext _ _ (WithInitial.incl.map_injective (congrArg ULift.down h))⟩
  have : Mono (animatedAlgebras.towerInclusion.{u}) :=
    mono_nerveMap_of_injective _ fun _ _ h =>
      ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))
  exact isLocalAlong_pathFibreProduct _ f.hom g.hom X.property U.property V.property (hX T hT)
    (hU T hT) (hV T hT)

/-- **Fibre products of prestacks locally almost of finite type** are locally almost of finite
type. -/
theorem isLocallyAlmostOfFiniteType_fibreProduct (hX : IsLocallyAlmostOfFiniteType X)
    (hU : IsLocallyAlmostOfFiniteType U) (hV : IsLocallyAlmostOfFiniteType V) :
    IsLocallyAlmostOfFiniteType (fibreProduct f g) :=
  ⟨isConvergent_fibreProduct f g hX.1 hU.1 hV.1, fun n =>
    preservesFilteredColimitsOfTruncated_fibreProduct f g (hX.2 n) (hU.2 n) (hV.2 n)⟩

end DerivedGeometry.Prestack

end
