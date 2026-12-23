import Canon.Bridge.Proofs.DerivedGeometry.FibreProductPerfect
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ValueGeneration

/-!
# Detection on a fibre product from detection on the path replacement

Sheaves on `X ×_V U` are those on the fibre product of the path replacement of `U` with `X`.  So
when exterior products of dualisable generators detect zero objects there, tensor products of
pullbacks along `X ×_V U ⟶ X` of dualisable sheaves and along the map to the path replacement of
any sheaves detect zero objects on `X ×_V U`, as the equivalence criterion for integral transforms
asks (Ben-Zvi, Francis and Nadler, proofs of Proposition 3.24 and Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.fibreProduct.isZero_of_exterior_products`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **Exterior products detect zero objects on a fibre product**, given that they do on the
fibre product of the path replacement. -/
theorem fibreProduct.isZero_of_exterior_products
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y)
    (g : X₂ ⟶ Y) (hX₁ : IsPerfectArtinStack X₁) (hX₂ : IsPerfectArtinStack X₂)
    (hY : IsPerfectArtinStack Y)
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
    (Z : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f g))))
    (hZ : ∀ (m : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X₁)))
      (n : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement g)))),
      (∃ d, Nonempty (ExactPairing m d)) →
        Subsingleton ((colourPullback hq (fibreProduct.fst f g)).obj m ⊗
          (colourPullback hq (fibreProduct.toPathReplacement f g)).obj n ⟶ Z)) :
    Limits.IsZero Z := by
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  obtain ⟨ι, m, hm, hmdet⟩ := hX₁.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  obtain ⟨κ, n, hn, hndet⟩ := (pathReplacement.isPerfectArtinStack hq hsm hpres hst hmod hadj g
    hX₂ hY).exists_dualisable_detecting hq hsm hpres hst hmod hadj
  exact fibreProduct.isZero_of_detection hq f g hdet m n hm hn hmdet hndet Z
    fun i j => hZ (m i) (n j) (hm i)

end DerivedGeometry.Prestack
