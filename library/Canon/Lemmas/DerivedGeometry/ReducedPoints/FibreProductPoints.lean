import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ColimitPoints
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit

/-!
# Colimits of points of fibre products over reduced algebras

If the points of prestacks `Y`, `U` and `Z` over reduced algebras take the subalgebras of finite
type to colimits, so do those of the fibre product of maps `Y ⟶ Z` and `U ⟶ Z`: filtered
colimits commute with fibre products of spaces, and fibrewise equivalences keep the property.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `SSet.Eventual.isWeakEquivalence_start_of_fibrewise`: fibrewise equivalences.
* `ReducedPoints.isWeakEquivalence_start_fibreProduct`: fibre products.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace SSet

variable {Y Y' S T : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ S}

/-- A base change of a fibrewise equivalence is one. -/
theorem isWeakEquivalence_fibre_pullbackFibreMap (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) (c : T ⟶ S)
    (h : ∀ b : S _⦋0⦌,
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) b)))
    (t : T _⦋0⦌) :
    HigherCat.IsWeakEquivalence (pullbackFibreMap (pullbackFibreMap φ hφ c)
      (pullbackFibreMap_snd φ hφ c) (const (X := Δ[0]) t)) := by
  let ct : (Δ[0] : SSet.{u}) ⟶ T := const t
  let sq := (IsPullback.of_hasPullback (pullback.snd p c) ct).paste_horiz
    (IsPullback.of_hasPullback p c)
  let sq' := (IsPullback.of_hasPullback (pullback.snd p' c) ct).paste_horiz
    (IsPullback.of_hasPullback p' c)
  have e : pullbackFibreMap (pullbackFibreMap φ hφ c) (pullbackFibreMap_snd φ hφ c) ct =
      sq.isoPullback.hom ≫ pullbackFibreMap φ hφ (ct ≫ c) ≫ sq'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackFibreMap_fst, sq'.isoPullback_hom_fst,
        sq.isoPullback_hom_fst_assoc, pullbackFibreMap_fst_assoc, pullbackFibreMap_fst,
        Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have key : ∀ d, d = ct ≫ c → HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ d) →
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (ct ≫ c)) := by
    rintro d rfl hd
    exact hd
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((key _ (const_comp t c).symm (h _)).comp (HigherCat.isWeakEquivalence_of_isIso _))

namespace Eventual

/-- **A left fibration equivalent on fibres to one that takes a cocone to a colimit** does so. -/
theorem isWeakEquivalence_start_of_fibrewise {L : SSet.{u}} {h₀ : L ⊗ Δ[1] ⟶ S}
    (hp : leftFibrations p) (hp' : leftFibrations p') (φ : Y ⟶ Y') (hφ : φ ≫ p' = p)
    (h : ∀ b : S _⦋0⦌,
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) b)))
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₀) ι₀) := by
  have hz : leftFibrations (pullback.snd p h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p h₀) hp
  have hz' : leftFibrations (pullback.snd p' h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p' h₀) hp'
  let Φ := pullbackFibreMap φ hφ h₀
  have hΦ : Φ ≫ pullback.snd p' h₀ = pullback.snd p h₀ := pullbackFibreMap_snd φ hφ h₀
  have h₁ := isWeakEquivalence_fibre_pullbackFibreMap φ hφ h₀ h
  have hΦw : HigherCat.IsWeakEquivalence Φ :=
    leftFibrations.isWeakEquivalence_of_fibres hz hz' Φ hΦ h₁
  have h₀w : HigherCat.IsWeakEquivalence (pullbackFibreMap Φ hΦ ι₀) :=
    leftFibrations.isWeakEquivalence_of_fibres
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ ι₀) hz)
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ ι₀) hz') _ (pullbackFibreMap_snd Φ hΦ ι₀)
      (isWeakEquivalence_fibre_pullbackFibreMap Φ hΦ ι₀ h₁)
  refine HigherCat.IsWeakEquivalence.of_comp_right hΦw ?_
  rw [show pullback.fst _ _ ≫ Φ = pullbackFibreMap Φ hΦ ι₀ ≫ pullback.fst _ _ from
    (pullback.lift_fst _ _ _).symm]
  exact h₀w.comp hw

end Eventual

end SSet

namespace ReducedPoints

open DerivedGeometry

variable {k : Type u} [CommRing k] {X X' Y U Z : Prestack k}

/-- The map on points over reduced algebras of a map of prestacks. -/
abbrev redMap (φ : X ⟶ X') : redPoints X ⟶ redPoints X' :=
  Prestack.restrictedPointsMap φ _

/-- The map on points over reduced algebras keeps the algebra. -/
theorem redMap_redBase (φ : X ⟶ X') : redMap φ ≫ redBase X' = redBase X :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Maps on points over reduced algebras compose. -/
theorem redMap_comp (φ : X ⟶ X') (ψ : X' ⟶ Y) : redMap φ ≫ redMap ψ = redMap (φ ≫ ψ) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The points over reduced algebras of the source are a base change. -/
theorem isPullback_redMap (φ : X ⟶ X') :
    IsPullback (Prestack.restrictedPoints.point X _) (redMap φ) (Prestack.Hom.points φ)
      (Prestack.restrictedPoints.point X' _) := by
  refine IsPullback.of_bot ?_ rfl (isPullback_fibreProduct X'.proj _)
  exact (congrArg₂ (fun m n => IsPullback (Prestack.restrictedPoints.point X _) m n _)
    (redMap_redBase φ) (Prestack.Hom.points_proj φ)).mpr (isPullback_fibreProduct X.proj _)

/-- The fibre product along a map of the path replacement, on points over reduced algebras. -/
theorem isPullback_redMap_mapRight (f : Y ⟶ Z) (s : U ⟶ Z) :
    IsPullback (redMap (Prestack.fibreProduct.mapRight f s rfl :
        Prestack.fibreProduct f (s ≫ 𝟙 Z) ⟶ _))
      (redMap (Prestack.fibreProduct.snd f (s ≫ 𝟙 Z)))
      (redMap (Prestack.fibreProduct.snd f (𝟙 Z))) (redMap s) :=
  IsPullback.of_right ((isPullback_redMap _).paste_horiz
      (Prestack.fibreProduct.isPullback_mapRight_snd f (𝟙 Z) s))
    ((redMap_comp _ _).trans ((congrArg redMap
      (Prestack.fibreProduct.mapRight_snd (f := f) s rfl)).trans (redMap_comp _ _).symm))
    (isPullback_redMap _)

/-- **Fibre products keep the colimit property of points over reduced algebras.** -/
theorem isWeakEquivalence_start_fibreProduct (f : Y ⟶ Z) (s : U ⟶ Z) (A : CommAlgCat.{u} k)
    [IsReduced A]
    (hY : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (redBase Y)
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀))
    (hU : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (redBase U)
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀))
    (hZ : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (redBase Z)
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (redBase (Prestack.fibreProduct f s))
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) := by
  suffices h : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (redBase (Prestack.fibreProduct f (s ≫ 𝟙 Z)))
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) by
    rwa [Category.comp_id] at h
  let Q := Prestack.fibreProduct f (𝟙 Z)
  let π := redMap (Prestack.fibreProduct.fst f (𝟙 Z))
  have hπ : π ≫ redBase Y = redBase Q := redMap_redBase _
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp π :=
    MorphismProperty.of_isPullback (isPullback_redMap (Prestack.fibreProduct.fst f (𝟙 Z)))
      ((Prestack.isPointwiseEquivalence_id Z).rlp_monomorphisms_fst f)
  have hQ := SSet.Eventual.isWeakEquivalence_start_of_fibrewise
    (h₀ := snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A) (leftFibrations_redBase Q)
    (leftFibrations_redBase Y) π hπ (fun b => ?_) hY
  · exact SSet.Eventual.isWeakEquivalence_start_of_isPullback
      (isPullback_redMap_mapRight f s) (redMap_redBase _) (redMap_redBase _) (redMap_redBase _)
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (isPullback_redMap (Prestack.fibreProduct.snd f (𝟙 Z)))
        (Prestack.fibreProduct.leftFibrations_snd f (𝟙 Z)))
      (leftFibrations_redBase U) (leftFibrations_redBase Z) (ι₁_subCocone A)
      (exists_homotopy_const_sub A) hQ hU hZ
  · refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
      (f' := pullback.fst (redBase Q) (SSet.const (X := Δ[0]) b))
      (f := pullback.fst (redBase Y) (SSet.const (X := Δ[0]) b)) ?_ hrlp)
    refine IsPullback.of_bot ?_ (SSet.pullbackFibreMap_fst _ _ _).symm
      (IsPullback.of_hasPullback (redBase Y) (SSet.const b))
    rw [SSet.pullbackFibreMap_snd, hπ]
    exact IsPullback.of_hasPullback (redBase Q) (SSet.const b)

end ReducedPoints

end
