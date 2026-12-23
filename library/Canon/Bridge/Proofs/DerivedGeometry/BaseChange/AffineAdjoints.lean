import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineConservative
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.Presentable
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects

/-!
# The two adjoints of pushforward along an affine map

Let `j : U → X` be a map of prestacks whose map of dg points is affine and a left fibration, with
the sheaves on `X` presentable and those on `U` with small mapping spaces.  Pushforward along `j`
is conservative and preserves small colimits, so the sheaves on `U` are presentable and
pushforward has a right adjoint besides its left adjoint, pullback.  These are the adjoints that
the comparison of comonadic adjunctions asks of a forgetful functor, as from the sheaves on a
base times an affine derived scheme to those on the base (Ben-Zvi, Francis and Nadler,
Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.exists_adjoints_affinePushforward`: the adjunctions, conservativity,
  and presentability of the sheaves upstairs.
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat DerivedGeometry

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] {U X : Prestack k} (j : U ⟶ X)
  (hj : leftFibrations (dgPointsMap j))
  (haff : IsAffineMorphism (dgPointsMap j))

include hj haff in
/-- **Pushforward along an affine map has both adjoints** and is conservative, when the sheaves
on the target are presentable and those on the source have small mapping spaces; the latter then
are presentable too. -/
theorem exists_adjoints_affinePushforward
    [hX₀ : Quasicategory (QCoh X : SSet.{u + 1})] [hU₀ : Quasicategory (QCoh U : SSet.{u + 1})]
    (hX : InfinityCat.IsPresentable.{u} (QCoh X : SSet.{u + 1}))
    (hU : HasSmallFillers.{u} (QCoh U : SSet.{u + 1})) :
    InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}) ∧
      ∃ (G : (⟨_, hU₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩)
        (R : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hU₀⟩),
        Nonempty (Bicategory.Adjunction (a := (⟨_, hX₀⟩ : SSet.QCat.{u + 1})) (b := ⟨_, hU₀⟩)
          (ObjectProperty.homMk (underlyingPullback j)) G) ∧
        Nonempty (Bicategory.Adjunction G R) ∧ IsConservative G.hom := by
  have := quasicategory_dgAlgebra k
  obtain ⟨G, adj, -, -, hcol, -⟩ := exists_affinePushforward j hj haff hX₀ hU₀
  have hG : IsConservative G.hom := isConservative_affinePushforward j hj haff adj
  have hcolU := (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory
    (fun R => StableSheaves.isStableCategory_moduleCategory R)
    exists_adjunction_baseChange U).2.1
  have hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}) :=
    adj.isPresentable_of_conservative hX hG hU
      (fun _ hK _ => hasColimitsOfShape_of_isCocomplete hcolU hK)
      fun K hK _ => (preservesSmallColimits_iff _).1 hcol K hK
  obtain ⟨R, ⟨adjR⟩⟩ := exists_adjunction_of_overObjects G fun d =>
    exists_isStronglyFinal_overObjects hUp (hasSmallFillers_of_locallySmall hX.2.1) G.hom
      ((preservesSmallColimits_iff _).1 hcol) d
  exact ⟨hUp, G, R, (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩,
    (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjR⟩, hG⟩

end DerivedGeometry.Prestack

end
