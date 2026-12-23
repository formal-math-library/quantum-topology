import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.PerfectInputs
import Canon.Bridge.Proofs.DerivedGeometry.PerfectFromGenerators
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.DetectionGenerates
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration

/-!
# The values of an exterior product of sheaves generate

On the fibre product of a map and the path replacement of another, let tensor products of
pullbacks of small detecting families of dualisable sheaves from the two factors detect zero
objects.  Then they do so on the fibre product of the two maps, and, when this is a perfect stack
and so are the two factors, the values of an exterior product generate its sheaves under small
colimits (Ben-Zvi, Francis and Nadler, Proposition 3.24 and proof of Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.fibreProduct.isZero_of_detection`: detection on the fibre product.
* `DerivedGeometry.Prestack.fibreProduct.generatesUnderColimits_values`: generation by values.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y)
  (g : X₂ ⟶ Y)
  (hdet : ∀ {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement g))))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X₁))),
    (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
    (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
    (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
    ∀ Z, (∀ i j, Subsingleton
      ((colourPullback hq (fibreProduct.fst (pathReplacement.proj g) f)).obj (m i) ⊗
        (colourPullback hq (fibreProduct.snd (pathReplacement.proj g) f)).obj (n j) ⟶ Z)) →
        Limits.IsZero Z)

include hdet in
/-- **Detection on the fibre product.**  Pullback along the comparison of the fibre product with
that of the path replacement is an equivalence, which carries the tensor products of pullbacks on
the one to those on the other, with the factors exchanged. -/
theorem isZero_of_detection {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X₁)))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement g))))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z)
    (hndet : ∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z)
    (Z : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f g))))
    (hZ : ∀ i j, Subsingleton
      ((colourPullback hq (fibreProduct.fst f g)).obj (m i) ⊗
        (colourPullback hq (fibreProduct.toPathReplacement f g)).obj (n j) ⟶ Z)) :
    Limits.IsZero Z := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  let e := fibreProduct.toFibreProductProj f g
  let E := colourPullback hq e
  have : E.IsEquivalence := isEquivalence_colourMap (isSymmetricMonoidalFunctor_pullback hq e)
    (fibreProduct.isEquivalence_underlyingPullback_toFibreProductProj f g)
  let c₁ := colourMapComp
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst (pathReplacement.proj g) f))
    (isSymmetricMonoidalFunctor_pullback hq e)
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement f g))
    ((pullback_comp _ _).symm.trans (congrArg pullback (fibreProduct.toFibreProductProj_fst f g)))
  let c₂ := colourMapComp
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (pathReplacement.proj g) f))
    (isSymmetricMonoidalFunctor_pullback hq e)
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst f g))
    ((pullback_comp _ _).symm.trans (congrArg pullback (fibreProduct.toFibreProductProj_snd f g)))
  refine Limits.IsZero.of_full_of_faithful_of_isZero E.inv Z ?_
  refine hdet n m hn hm hndet hmdet (E.inv.obj Z) fun j i => ?_
  let j' : E.obj
      ((colourPullback hq (fibreProduct.fst (pathReplacement.proj g) f)).obj (n j) ⊗
        (colourPullback hq (fibreProduct.snd (pathReplacement.proj g) f)).obj (m i)) ≅
      (colourPullback hq (fibreProduct.fst f g)).obj (m i) ⊗
        (colourPullback hq (fibreProduct.toPathReplacement f g)).obj (n j) :=
    (Functor.Monoidal.μIso E _ _).symm ≪≫ (c₁.app (n j) ⊗ᵢ c₂.app (m i)) ≪≫ β_ _ _
  exact @Equiv.subsingleton _ _ ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
    (j'.homCongr (E.asEquivalence.counitIso.app Z))) (hZ i j)

variable (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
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

include hdet hsm hpres hst hmod hadj in
/-- **The values of an exterior product generate** the sheaves on a perfect fibre product of
perfect stacks under small colimits. -/
theorem generatesUnderColimits_values (hX₁ : IsPerfectArtinStack X₁)
    (hX₂ : IsPerfectArtinStack (pathReplacement g)) (hW : IsPerfectArtinStack (fibreProduct f g))
    {P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {s | ∃ (k : (functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g))) _⦋0⦌)
        (e : Edge (P.app _ k) s), IsInvertibleEdge e} := by
  obtain ⟨ι, m, hm, hmdet⟩ := hX₁.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  obtain ⟨κ, n, hn, hndet⟩ := hX₂.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  have := isSymmetricMonoidal_qcohProj hq Y
  exact InfinityCat.IsExteriorProduct.generatesUnderColimits_values_of_detection
    (B := qcohMonoidal hq X₁) (C := qcohMonoidal hq (pathReplacement g))
    (E := qcohMonoidal hq (fibreProduct f g))
    (isDeltaMonoidal_associativeMonoidal (qcohProj Y)) hP
    (bf := pullback (fibreProduct.fst f g))
    (cf := pullback (fibreProduct.toPathReplacement f g))
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (isSymmetricMonoidalFunctor_pullback hq _) (isSymmetricMonoidalFunctor_pullback hq _)
    hW.2.1 (qcoh_stable_cocomplete hq.1 hpres hst hadj (fibreProduct f g)).1
    (fun x hx => (hW.2.2 x).2 hx) m n hm hn
    (fun Z hZ => isZero_of_detection hq f g hdet m n hm hn hmdet hndet Z hZ)

end DerivedGeometry.Prestack.fibreProduct
