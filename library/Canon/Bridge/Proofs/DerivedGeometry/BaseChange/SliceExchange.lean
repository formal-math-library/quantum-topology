import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible

/-!
# Base change along a slice

Let `π : X ⟶ Y` be a map of prestacks, `u : U ⟶ Y` another, as the slice of `Y` under a point, and
`W` a strict fibre product with projections `v : W ⟶ X` and `π' : W ⟶ U`.  Let the sheaves on
`Y` and on `X` be compactly generated with dualisable compact objects and let pushforward along
`π` satisfy the projection formula.  If pushforwards along `u` and `v` preserve colimits, that
along `u` is conservative and commutes with pullback along `π`, then pushforward along `π`
commutes with pullback along `u`, although `U` and `W` need not be perfect (Ben-Zvi, Francis and
Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.satisfiesProjectionFormula_of_compactlyGenerated`: pullback from a
  prestack with enough dualisable sheaves to any other satisfies the projection formula.
* `DerivedGeometry.Prestack.isExchangeEquivalence_slice`: base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))

include hsm hmod hpres hst hadj in
/-- Pullback from a prestack with compactly generated sheaves and dualisable compact objects
satisfies the projection formula when a right adjoint preserves small colimits. -/
theorem satisfiesProjectionFormula_of_compactlyGenerated {W X : Prestack k} (f : W ⟶ X)
    (hX : InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1}))
    (hdual : ∀ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj X) x)
    {G : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq f)) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) :
    SatisfiesProjectionFormula (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
      (isSymMonFunctor_pullback hq f) adj := by
  intro M N
  refine ⟨Operators.exists_isProjectionMap _ adj M N, fun P Q d hd => ?_⟩
  have : Quasicategory (underlying (qcohMonoidal hq X).proj : SSet.{u + 1}) := hX.1
  have : Quasicategory (underlying (qcohMonoidal hq W).proj : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hq W)).property
  obtain ⟨-, hcol, hdet⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj W
  exact Operators.isInvertibleEdge_projectionMap_of_preservesColimits _ adj
    (isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hX)
    (fun _ hT => (qcohMonoidal hq W).preservesColimitsInEachVariable_of_compatible hcol
      (fun K hK => isCompatibleWithColimitsOfShape_qcohProj hq W K (fun R => hmod R K hK) hsm
        (hasColimitsOfShape_of_isCocomplete hcol hK) fun d x hx => hdet K hK d x hx) hT)
    hG hX (𝟙 _) ((preservesSmallColimits_iff _).2 fun _ _ _ _ hc => hc)
    (fun s hs => hdual s hs) M N hd

variable {X Y U W : Prestack k} {π : X ⟶ Y} {u : U ⟶ Y} {v : W ⟶ X} {π' : W ⟶ U}

omit [Quasicategory (DGAlgebra k)] in
/-- Pullbacks along a commutative square of prestacks commute. -/
theorem pullback_square (w : π' ≫ u = v ≫ π) :
    pullback u ≫ pullback π' = pullback π ≫ pullback v := by
  rw [← pullback_comp, ← pullback_comp, w]

include hsm hmod hpres hst hadj in
/-- **Base change along a slice.**  In a commutative square of prestacks the exchange map from
pushforward along `π` to that along `π'` is invertible if sheaves on `Y` and on `X` are compactly
generated with dualisable compact objects, pushforward along `π` satisfies the projection
formula, those along `u` and `v` preserve colimits, and that along `u` is conservative and
commutes with pullback along `π`. -/
theorem isExchangeEquivalence_slice (w : π' ≫ u = v ≫ π)
    (hY : InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}))
    (hYdual : ∀ y : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ y → IsDualisable (qcohProj Y) y)
    (hX : InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1}))
    (hXdual : ∀ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj X) x)
    {Gπ : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adjπ : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
        (isSymMonFunctor_pullback hq π)) Gπ)
    (hπ : SatisfiesProjectionFormula (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq π) adjπ)
    {Gu : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adju : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq U)
        (isSymMonFunctor_pullback hq u)) Gu)
    (hu : SSet.PreservesSmallColimits.{u} Gu.hom) (huc : IsConservative Gu.hom)
    {Gv : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adjv : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq v)) Gv)
    (hv : SSet.PreservesSmallColimits.{u} Gv.hom)
    {G' : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq U)}
    (adj' : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq π')) G')
    (he : IsExchangeEquivalence adju adjv (ObjectProperty.homMk (underlyingPullback π))
      (ObjectProperty.homMk (underlyingPullback π'))
      (fst _ Δ[1] ≫ underlyingPullback π ≫ underlyingPullback v)) :
    IsExchangeEquivalence adjπ adj' (ObjectProperty.homMk (underlyingPullback u))
      (ObjectProperty.homMk (underlyingPullback v))
      (fst _ Δ[1] ≫ underlyingPullback u ≫ underlyingPullback π') := by
  obtain ⟨F, hF⟩ := (qcohMonoidal hq U).isSymmetricMonoidal.isCoCartesianFibration
    |>.exists_isAssociatedFunctor (NFin.fold.{u + 1} 0)
  obtain ⟨-, -, -, -, T, -, -⟩ := (qcohMonoidal hq U).isSymmetricMonoidal.segal 0
  let z₀ := SSet.yonedaEquiv ((Limits.Pi.lift fun i : Fin 0 => i.elim0 :
    (Δ[0] : SSet.{u + 1}) ⟶ ∏ᶜ fun _ : Fin 0 =>
      (InfinityCat.fibre (qcohMonoidal hq U).proj (NFin.pt.{u + 1} 1) : SSet.{u + 1})) ≫ T)
  have he₀ : (qcohMonoidal hq U).IsUnitObject (F.app _ z₀) := ⟨F, _, hF, rfl⟩
  obtain ⟨d, hd, hdi⟩ := he
  exact Operators.isExchangeEquivalence_of_projectionFormula
    (Y := qcohMonoidal hq Y) (X₁ := qcohMonoidal hq X) (X₂ := qcohMonoidal hq U)
    (X := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π) (isSymMonFunctor_pullback hq u)
    (isSymMonFunctor_pullback hq v) (isSymMonFunctor_pullback hq π') adjπ adju adjv adj'
    (pullback_square w) hπ
    (satisfiesProjectionFormula_of_compactlyGenerated hq hsm hpres hst hmod hadj u hY hYdual
      adju hu)
    (satisfiesProjectionFormula_of_compactlyGenerated hq hsm hpres hst hmod hadj v hX hXdual
      adjv hv) huc hd he₀ (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (Eq.refl (SSet.yonedaEquiv _)) (hdi _))

end DerivedGeometry.Prestack
