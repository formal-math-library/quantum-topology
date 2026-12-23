import Canon.Bridge.Proofs.KhovanovRozansky.GradedHom
import Canon.Bridge.Proofs.KhovanovRozansky.HomologyIso
import Canon.Lemmas.Algebra.GradedModuleProjCat
import Canon.Lemmas.Diagram.ExistsLink

/-!
# The isomorphism of the bigraded homologies

Every code is a diagram of a link, so the map from the homology of the translated code to the link
homology is an isomorphism in every bidegree.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.homologyEquiv`, `Canon.Bridge.KhovanovRozansky.totalEquiv`: the
  isomorphism in each bidegree and on the direct sums.
* `Canon.Bridge.KhovanovRozansky.homologyIso`: the isomorphism of bigraded spaces up to units.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open CategoryTheory DirectSum GradedModule
open _root_.KhovanovRozansky (linkHomology homologyObject)
open Canon.LinkHomology.KhovanovRozansky (homologyObj homologyFamily khovanovRozanskyHomology)

variable (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation)

/-- The homology of the translated code is the link homology. -/
def homologyEquiv (i j : ℤ) :
    khovanovRozanskyHomology n (X.1.toLinkDiagram X.2) i j ≃ₗ[ℚ] linkHomology n X.1 X.2 i j :=
  LinearEquiv.ofBijective (homologyMap n X i j) <| by
    obtain ⟨k, L, hL⟩ := X.1.exists_isDiagramOf X.2
    exact homologyMap_bijective hL i j

/-- The isomorphism of the direct sums of all bidegrees. -/
def totalEquiv :
    (⨁ a, homologyFamily n (X.1.toLinkDiagram X.2) a) ≃ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2) :=
  DFinsupp.mapRange.linearEquiv fun a => homologyEquiv n X a.1 a.2

theorem totalEquiv_lof (i j : ℤ) (x : khovanovRozanskyHomology n (X.1.toLinkDiagram X.2) i j) :
    totalEquiv n X (lof ℚ (ℤ × ℤ) (homologyFamily n (X.1.toLinkDiagram X.2) ·) (i, j) x) =
      lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j)
        (homologyMap n X i j x) :=
  DFinsupp.mapRange_single
    (β₁ := fun a => homologyFamily n (X.1.toLinkDiagram X.2) a)
    (β₂ := fun a : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
    (f := fun a => homologyEquiv n X a.1 a.2) (i := (i, j)) (b := x)
    (hf := fun a => map_zero (homologyEquiv n X a.1 a.2))

theorem isHomogeneous_totalEquiv : IsHomogeneous (totalEquiv n X).toLinearMap (0 : ℤ × ℤ) := by
  rintro ⟨i, j⟩ x
  rw [add_zero]
  exact ⟨_, totalEquiv_lof n X i j x⟩

theorem isHomogeneous_totalEquiv_symm :
    IsHomogeneous (totalEquiv n X).symm.toLinearMap (0 : ℤ × ℤ) := by
  rintro ⟨i, j⟩ x
  rw [add_zero]
  refine ⟨(homologyEquiv n X i j).symm x, ?_⟩
  refine (LinearEquiv.symm_apply_eq _).2 ((totalEquiv_lof n X i j _).trans ?_).symm
  exact congrArg _ ((homologyEquiv n X i j).apply_symm_apply x)

/-- The isomorphism of bigraded spaces up to units. -/
def homologyIso : homologyObj n (X.1.toLinkDiagram X.2) ≅ homologyObject n X where
  hom := Quot.mk _ ⟨(totalEquiv n X).toLinearMap, 0, isHomogeneous_totalEquiv n X⟩
  inv := Quot.mk _ ⟨(totalEquiv n X).symm.toLinearMap, 0, isHomogeneous_totalEquiv_symm n X⟩
  hom_inv_id := congrArg (Quot.mk _) (Subtype.ext (totalEquiv n X).symm_comp)
  inv_hom_id := congrArg (Quot.mk _) (Subtype.ext (totalEquiv n X).comp_symm)

theorem hasDegree_homologyIso : ProjCat.HasDegree (homologyIso n X).hom 0 :=
  ⟨_, isHomogeneous_totalEquiv n X, rfl⟩

end Canon.Bridge.KhovanovRozansky
