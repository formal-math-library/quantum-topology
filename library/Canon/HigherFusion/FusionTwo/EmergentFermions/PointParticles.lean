import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.HigherFusion.FusionTwo.PointParticles
import Canon.HigherFusion.FusionTwo.Supergroup
import Canon.TensorCat.Centralizer.Subcategory

/-!
# Point particles of a finite supergroup

The category `ΩB` of point particles of a monoidal 2-category `B` is given by a finite supergroup
`(G, ε)` when it is `Rep(G, ε)`: the representations of `G` with the flip signed by `ε`.  A fusion
2-category has emergent fermions when the Müger centre of `ΩB`, which for a braided `B` is all of
`ΩB`, is `Rep(G, ε)` for some supergroup and is not Tannakian.

## Main definitions

* `HigherFusion.HasPointParticles k MB S`: the category `ΩB` is `Rep(G, ε)` for `S = (G, ε)`.
* `HigherFusion.HasFermionicPointParticles k MB`: the Müger centre of `ΩB` is super-Tannakian and
  not Tannakian.
* `HigherFusion.HasEmergentFermions k MB`: moreover `B` is a fusion 2-category.
-/

universe w w' v u

open CategoryTheory Bicategory MonoidalCategory

namespace HigherFusion

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The monoidal 2-category `B` **has point particles `Rep(G, ε)`**, for a finite supergroup
`S = (G, ε)`, when there is a linear monoidal equivalence from the category `ΩB` of endomorphisms
of its unit object to the representations of `G` that carries the braiding of `ΩB` by interchange
to the flip with the sign `-1` on two vectors that `ε` negates. One may as well ask for the category
of super vector spaces with an action of `G` by which `ε` is the parity:
`HigherFusion.hasPointParticles_iff`. Every identification `θ` of the two unitors at the unit gives
the same answer: `HigherFusion.hasPointParticles_iff_endSwap`. Over an algebraically closed field of
characteristic zero a braided monoidal 2-category whose unit has a fusion category of endomorphisms
has point particles for some finite supergroup
(`FurtherProofs.EmergentFermions.exists_hasPointParticles_of_isFusion`), which is unique up to
isomorphism (`FurtherProofs.EmergentFermions.nonempty_iso_of_hasPointParticles`).

See more: johnson-freyd-classification-topological-orders p.29
See more: dhjnppry-classification-fusion-2 p.6
Convention: super representations with `ε` acting as parity are representations of `G` with the signed flip; any identification `θ` of the unitors at the unit gives the same braiding; the field must have characteristic other than 2, as `ℂ` has, since the signed flip halves. -/
def HasPointParticles [NeZero (2 : k)] (MB : MonoidalBicategory B) (S : FiniteSupergroup.{w}) : Prop :=
  ∃ θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit,
    letI : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
      inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
    letI : Linear k (EndMonoidal MB.tensorUnit.unit) :=
      inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
    ∃ (e : EndMonoidal MB.tensorUnit.unit ≌ FDRep k S.carrier) (_ : e.functor.Monoidal),
      e.functor.Linear k ∧ ∀ X Y : EndMonoidal MB.tensorUnit.unit,
        Functor.LaxMonoidal.μ e.functor X Y ≫
            e.functor.map (MB.tensorUnit.endSwap θ X Y).hom =
          FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
            Functor.LaxMonoidal.μ e.functor Y X

/-- The monoidal 2-category `B` has fermionic point particles when the Müger centre `Z₂(ΩB)` of its
category of point particles, braided by interchange, is super-Tannakian but not Tannakian: it is
`Rep(G, ε)` for some finite supergroup `(G, ε)`, and it is not the category of representations of
a finite group with the plain flip. -/
def HasFermionicPointParticles [NeZero (2 : k)] (MB : MonoidalBicategory B) : Prop :=
  letI : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  letI : Linear k (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  ∃ (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (_ : BraidedCategory (EndMonoidal MB.tensorUnit.unit)),
    (∀ X Y : EndMonoidal MB.tensorUnit.unit, β_ X Y = MB.tensorUnit.endSwap θ X Y) ∧
      IsSuperTannakian k (TensorCat.mugerCenter (EndMonoidal MB.tensorUnit.unit)).FullSubcategory ∧
      ¬ IsTannakian k (TensorCat.mugerCenter (EndMonoidal MB.tensorUnit.unit)).FullSubcategory

/-- A fusion 2-category `B` **has emergent fermions** when the Müger centre `Z₂(ΩB)` of its category
of point particles is super-Tannakian but not Tannakian.  In characteristic zero the second condition
follows from the first (`HigherFusion.hasEmergentFermions_iff_isSuperTannakian`).

Convention: `B` may be given as the Drinfeld centre of a fusion 2-category over an algebraically closed field of characteristic zero, and is then fusion; a supergroup must exist; at the orders of p.29 the Müger centre is all of `ΩB` and this means `ε ≠ 1`; any identification `θ` of the unitors will do; `2 ≠ 0`. In full: over an algebraically closed field of characteristic zero the Drinfeld centre of a fusion 2-category is a fusion 2-category, so the second alternative adds none and only spares a proof for the orders of p.29, given as centres; there all point particles are transparent, the Müger centre is all of `ΩB = Rep(G, ε)`, and this means `ε ≠ 1`; here existence of such a supergroup is part of the condition; any identification `θ` of the unitors gives the same braiding; `2 ≠ 0`, as the signed flip halves.

Over an algebraically closed field of characteristic zero the Drinfeld centre of a fusion 2-category
is a fusion 2-category, so the second alternative adds no `B`
(`HigherFusion.hasEmergentFermions_iff`).  For a topological order the Müger centre is all of
`ΩB = Rep(G, ε)` (`FurtherProofs.EmergentFermions.exists_hasPointParticles`), and the condition
says that `ε ≠ 1` (`FurtherProofs.EmergentFermions.hasEmergentFermions_iff_isFermionic`).

See more: johnson-freyd-classification-topological-orders p.29
See more: dhjnppry-classification-fusion-2 p.6 -/
def HasEmergentFermions [NeZero (2 : k)] (MB : MonoidalBicategory B) : Prop :=
  (IsFusionTwoCategory k MB ∨ IsAlgClosed k ∧ CharZero k ∧
    ∃ (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
        MB.tensorUnit MB.twoUnitors)
      (C : Type u) (_ : Bicategory.{w', v} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear k (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory k MC ∧ IsLinearDrinfeldCentre Br k MC) ∧
    HasFermionicPointParticles k MB

end HigherFusion
