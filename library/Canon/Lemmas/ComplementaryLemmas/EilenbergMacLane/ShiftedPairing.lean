import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.CupPairing
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# The cup product of cocycles as a cup product of complexes

A pairing `A × B → D` of abelian groups is a pairing of the complexes with `A`, `B` and `D` in
cohomological degrees `-d`, `-e` and `-(d + e)`.  Its cup product of maps out of the chains of a
simplicial set is the cup product of cocycles, and so it is given by the map
`K(A, d) × K(B, e) → K(D, d + e)`.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.shiftedPairing`: the pairing of complexes.
* `ComplementaryLemmas.EilenbergMacLane.cocycle_cupPairing_shiftedPairing`: the cup product of cocycles.
* `ComplementaryLemmas.EilenbergMacLane.homEquiv_symm_lift_comp_cupMap`: the cup product of spaces.
-/

open CategoryTheory Simplicial MonoidalCategory AlgebraicTopology
open CochainComplex.HomComplex (Cochain δ)

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {A B D : AddCommGrpCat.{0}} {X : SSet.{0}} {d e : ℕ}

/-- A map of degree `-d` goes from degree `-e` to degree `-(d + e)`. -/
theorem shiftedDegree (d e : ℕ) : -(e : ℤ) + -(d : ℤ) = -((d + e : ℕ) : ℤ) := by
  push_cast
  ring

/-- The map of degree `-d` from `B` in degree `-e` to `D` in degree `-(d + e)` that a pairing gives
for an element of `A`. -/
def shiftedCochain (β : A →+ B →+ D) (d e : ℕ) :
    A →+ Cochain (shifted B e) (shifted D (d + e)) (-(d : ℤ)) :=
  (Cochain.toSingleEquiv (K := shifted B e) (X := D) (shiftedDegree d e)).symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun a => (HomologicalComplex.singleObjXSelf (.up ℤ) (-(e : ℤ)) B).hom ≫
      AddCommGrpCat.ofHom (β a)) fun a a' => by
        rw [← Preadditive.comp_add, map_add]
        rfl)

/-- This map commutes with the boundary, which is zero on both sides. -/
theorem δ_shiftedCochain (β : A →+ B →+ D) (a : A) (k : ℤ) :
    δ (-(d : ℤ)) k (shiftedCochain β d e a) = 0 := by
  have h (f : (shifted B e).X (-(e : ℤ)) ⟶ D) :
      δ (-(d : ℤ)) k (Cochain.toSingleMk f (shiftedDegree d e)) = 0 := by
    rw [Cochain.δ_toSingleMk f _ k (-((d + e : ℕ) : ℤ) - k) (sub_add_cancel _ _),
      HomologicalComplex.single_obj_d, Limits.zero_comp, Cochain.toSingleMk_zero, smul_zero]
  exact h _

/-- The pairing of complexes of a pairing of abelian groups. -/
def shiftedPairing (β : A →+ B →+ D) (d e : ℕ) :
    shifted A d ⟶ CochainComplex.HomComplex (shifted B e) (shifted D (d + e)) :=
  HomologicalComplex.mkHomFromSingle (AddCommGrpCat.ofHom (shiftedCochain β d e)) fun k _ => by
    ext a
    exact δ_shiftedCochain β a k

/-- The values of the pairing of complexes. -/
theorem pairing_shiftedPairing (β : A →+ B →+ D) (x : (shifted A d).X (-(d : ℤ)))
    (y : (shifted B e).X (-(e : ℤ))) :
    pairing (shiftedPairing β d e) (-(d : ℤ)) (-(e : ℤ)) x y =
      β ((HomologicalComplex.singleObjXSelf (.up ℤ) (-(d : ℤ)) A).hom x)
        ((HomologicalComplex.singleObjXSelf (.up ℤ) (-(e : ℤ)) B).hom y) := by
  have h : pairingCochain (shiftedPairing β d e) (-(d : ℤ)) x =
      shiftedCochain β d e ((HomologicalComplex.singleObjXSelf (.up ℤ) (-(d : ℤ)) A).hom x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.mkHomFromSingle_f _ _) x
  rw [pairing_of_eq _ (shiftedDegree d e), h]
  exact ConcreteCategory.congr_hom
    ((Cochain.toSingleEquiv (shiftedDegree d e)).apply_symm_apply _) y

/-- The cocycle of a map gives its values on simplices. -/
theorem cocycle_eq_chainValue (x : chains.obj X ⟶ shifted A d) (t : X _⦋d⦌) :
    cocycle x t =
      (HomologicalComplex.singleObjXSelf (.up ℤ) (-(d : ℤ)) A).hom (chainValue t x) := by
  rw [cocycle, ← Category.assoc]
  rfl

/-- The cup product for the pairing of complexes is the cup product of cocycles. -/
theorem cocycle_cupPairing_shiftedPairing (β : A →+ B →+ D) (x : chains.obj X ⟶ shifted A d)
    (y : chains.obj X ⟶ shifted B e) :
    cocycle (cupPairing (shiftedPairing β d e) X x y) =
      cochainCup (bilinear β) d e (cocycle x) (cocycle y) := by
  funext s
  rw [cocycle_cupPairing, Finset.sum_eq_single_of_mem (d, e) (Finset.mem_antidiagonal.2 rfl)]
  · rw [pairing_shiftedPairing, ← cocycle_eq_chainValue, ← cocycle_eq_chainValue]
    rfl
  · rintro ⟨i, j⟩ hij h
    have hi : -(i : ℤ) ≠ -(d : ℤ) := fun hi => h <| by
      have := Finset.mem_antidiagonal.1 hij
      ext <;> simp_all
    have h0 := HomologicalComplex.isZero_single_obj_X (.up ℤ) (-(d : ℤ)) A _ hi
    rw [chainValue_apply, h0.eq_of_tgt (simplexChain _ ≫ x.f _) 0, map_zero, map_zero,
      AddMonoidHom.zero_apply]

/-- The cup product for the pairing of complexes is given by the cup product
`K(A, d) × K(B, e) → K(D, d + e)` of spaces. -/
theorem homEquiv_symm_lift_comp_cupMap (β : A →+ B →+ D) (f : X ⟶ shiftedSpace A d)
    (g : X ⟶ shiftedSpace B e) :
    (adj.homEquiv X _).symm (CartesianMonoidalCategory.lift f g ≫ cupMap β d e) =
      cupPairing (shiftedPairing β d e) X ((adj.homEquiv X _).symm f)
        ((adj.homEquiv X _).symm g) := by
  refine cocycle_injective ?_
  funext s
  rw [cocycle_cupPairing_shiftedPairing, cocycle_homEquiv_symm]
  refine (universalCocycle_cupMap β d e _).trans (congrArg₂ (fun a b => β a b) ?_ ?_)
  · refine Eq.trans (congrArg (universalCocycle A d) ?_) (cocycle_homEquiv_symm f _).symm
    exact (NatTrans.naturality_apply f (frontFace d (d + e)).op s).symm
  · refine Eq.trans (congrArg (universalCocycle B e) ?_) (cocycle_homEquiv_symm g _).symm
    exact (NatTrans.naturality_apply g (backFace e (d + e)).op s).symm

end ComplementaryLemmas.EilenbergMacLane
