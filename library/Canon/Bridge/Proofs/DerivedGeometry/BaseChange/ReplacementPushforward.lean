import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceExchange
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare

/-!
# Pushforward from a path replacement

Sheaves on the path replacement of a map of perfect Artin stacks are equivalent to sheaves on its
source by pullback along the constant paths and along the ends of the paths, so they are compactly
generated with dualisable compact objects.  Hence pullback along the projection of the path
replacement has a right adjoint, and every right adjoint preserves small colimits and satisfies
the projection formula (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.pathReplacement.isCompactlyGenerated_qcoh`,
  `DerivedGeometry.Prestack.pathReplacement.isDualisable_of_isCardinalCompact`.
* `DerivedGeometry.Prestack.pathReplacement.exists_pushforward_proj`: the pushforward.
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

variable {X Y : Prestack k} (f : X ⟶ Y) [InnerFibration (moduleFamilyProj k)]
  [Quasicategory (moduleFamily k)]

omit [Quasicategory (DGAlgebra k)] in
/-- Sheaves on the path replacement are compactly generated when those on the source are. -/
theorem pathReplacement.isCompactlyGenerated_qcoh
    (hX : InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1})) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh (pathReplacement f) : SSet.{u + 1}) := by
  have he := pathReplacement.isEquivalence_underlyingPullback_incl f
  exact ⟨he.1, (he.isPresentableRelativeTo_iff ℵ₀).2 hX.2⟩

include hq in
/-- Compact sheaves on the path replacement are dualisable when those on the source are. -/
theorem pathReplacement.isDualisable_of_isCardinalCompact
    (hdual : ∀ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj X) x)
    {x : (QCoh (pathReplacement f) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{u} ℵ₀ x) : IsDualisable (qcohProj (pathReplacement f)) x := by
  have he := pathReplacement.isEquivalence_underlyingPullback_incl f
  have := he.1
  have h₁ := Operators.isDualisable_map (C := qcohMonoidal hq X)
    (D := qcohMonoidal hq (pathReplacement f))
    (isSymMonFunctor_pullback hq (fibreProduct.snd (𝟙 Y) f))
    (hdual _ ((he.isCardinalCompact_iff ℵ₀ x).2 hx))
  obtain ⟨i⟩ := (pathReplacement.areNaturallyEquivalent_incl_snd f).nonempty_iso_hoFunctor
  obtain ⟨b, ⟨p⟩⟩ := Operators.isDualisable_iff_exactPairing.1 h₁
  exact Operators.isDualisable_iff_exactPairing.2
    ⟨b, ⟨@exactPairingCongrLeft _ _ _ _ _ _ p
      ((Operators.underlyingToColours (qcohMonoidal hq (pathReplacement f))).mapIso
        (i.app (Truncated.HomotopyCategory.mk x)).symm)⟩⟩

include hq hsm hpres hst hmod hadj in
/-- **Pushforward from the path replacement**: pullback along its projection has a right adjoint,
and every right adjoint preserves small colimits and satisfies the projection formula. -/
theorem pathReplacement.exists_pushforward_proj (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) :
    (∃ G, Nonempty (InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (pathReplacement f))
        (isSymMonFunctor_pullback hq (pathReplacement.proj f))) G)) ∧
    ∀ (G : underlyingQCat (qcohMonoidal hq (pathReplacement f)) ⟶
        underlyingQCat (qcohMonoidal hq Y))
      (adj : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (pathReplacement f))
          (isSymMonFunctor_pullback hq (pathReplacement.proj f))) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula (C := qcohMonoidal hq Y)
          (D := qcohMonoidal hq (pathReplacement f))
          (isSymMonFunctor_pullback hq (pathReplacement.proj f)) adj := by
  have he := pathReplacement.isEquivalence_underlyingPullback_incl f
  have hP := pathReplacement.isCompactlyGenerated_qcoh f hX.2.1
  have := hP.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := hY.2.1.1
  have hF := preservesSmallColimits_underlyingPullback hq (pathReplacement.proj f)
    fun Z => (qcoh_stable_cocomplete hq.1 hpres hst hadj Z).2.2
  refine ⟨exists_adjunction_of_overObjects _ fun d =>
    exists_isStronglyFinal_overObjects hY.2.1.isPresentable
      (hasSmallFillers_of_locallySmall hP.2.2.1) _
      ((preservesSmallColimits_iff _).1 hF) d, fun G adj => ?_⟩
  obtain ⟨S, -, hS, hSdet⟩ := hY.2.1.exists_detectsInvertible
  obtain ⟨T, _, hT, hTdet⟩ := hP.exists_detectsInvertible
  have hG : SSet.PreservesSmallColimits.{u} G.hom := adj.preservesSmallColimits_of_detectsInvertible
    (qcoh_stable_cocomplete hq.1 hpres hst hadj Y).1
    (qcoh_stable_cocomplete hq.1 hpres hst hadj (pathReplacement f)).1
    hY.2.1.2.1 hP.2.1 hY.2.1.2.2.1 hP.2.2.1 hS
    (fun s hs => (he.isCardinalCompact_iff ℵ₀ _).1 (by
      have h := isCardinalCompact_underlyingPullback hq f hX hY (hS s hs)
      rw [← pathReplacement.incl_proj f, underlyingPullback_comp] at h
      exact h))
    hSdet T hT hTdet
  exact ⟨hG, satisfiesProjectionFormula_of_compactlyGenerated hq hsm hpres hst hmod hadj
    (pathReplacement.proj f) hY.2.1 (fun s hs => (hY.2.2 s).1 hs) adj hG⟩

end DerivedGeometry.Prestack
