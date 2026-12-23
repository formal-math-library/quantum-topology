import Canon.CategoryTheory.Monoidal.TwoSidedBar

/-!
# Faces, degeneracies and recognition of the two-sided bar construction

For a monoid object `G` of a monoidal category, a right `G`-object `Y` and a left `G`-object
`X`:

* `MonObj.twoSidedBar_δ`, `MonObj.twoSidedBar_σ`: the faces and degeneracies of
  `MonObj.twoSidedBar Y G X` are the maps `twoSidedBarFace` and `twoSidedBarDegeneracy`;
* `MonObj.twoSidedBarIsoOfFaceDegeneracy`: a simplicial object whose objects of simplices are
  identified with the objects `Y ⊗ G^{⊗ q} ⊗ X`, compatibly with faces and degeneracies, is
  isomorphic to `MonObj.twoSidedBar Y G X`.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y G X : C) [MonObj G] [ModObj G X]
  [RightModObj G Y]

/-- The faces of the two-sided bar construction `B(Y, G, X)` are the maps
`twoSidedBarFace Y G X q i`. -/
theorem twoSidedBar_δ (q : ℕ) (i : Fin (q + 2)) :
    (twoSidedBar Y G X).δ i = twoSidedBarFace Y G X q i :=
  SimplicialObject.ofFaceDegeneracy_δ _ _ _ _ _ _ _ _ _ i

/-- The degeneracies of the two-sided bar construction `B(Y, G, X)` are the maps
`twoSidedBarDegeneracy Y G X q j`. -/
theorem twoSidedBar_σ (q : ℕ) (j : Fin (q + 1)) :
    (twoSidedBar Y G X).σ j = twoSidedBarDegeneracy Y G X q j :=
  SimplicialObject.ofFaceDegeneracy_σ _ _ _ _ _ _ _ _ _ j

variable {Y G X}

/-- A simplicial object `S` with isomorphisms `c q : S_q ≅ Y ⊗ G^{⊗ q} ⊗ X` that carry the faces
and degeneracies of `S` to those of the two-sided bar construction is isomorphic to
`B(Y, G, X)`, by the isomorphism with the components `c q`. -/
noncomputable def twoSidedBarIsoOfFaceDegeneracy {S : SimplicialObject C}
    (c : ∀ q : ℕ, S _⦋q⦌ ≅ Y ⊗ barTail G X q)
    (hδ : ∀ (q : ℕ) (i : Fin (q + 2)),
      S.δ i ≫ (c q).hom = (c (q + 1)).hom ≫ twoSidedBarFace Y G X q i)
    (hσ : ∀ (q : ℕ) (j : Fin (q + 1)),
      S.σ j ≫ (c (q + 1)).hom = (c q).hom ≫ twoSidedBarDegeneracy Y G X q j) :
    S ≅ twoSidedBar Y G X :=
  NatIso.ofComponents (fun k => c k.unop.len) fun θ =>
    SimplicialObject.map_comp_eq_of_δ_σ (T := twoSidedBar Y G X) (fun q => (c q).hom)
      (fun q i => (hδ q i).trans (congrArg ((c (q + 1)).hom ≫ ·) (twoSidedBar_δ Y G X q i).symm))
      (fun q j => (hσ q j).trans (congrArg ((c q).hom ≫ ·) (twoSidedBar_σ Y G X q j).symm))
      θ.unop

/-- The components of `twoSidedBarIsoOfFaceDegeneracy` are the given isomorphisms. -/
theorem twoSidedBarIsoOfFaceDegeneracy_app {S : SimplicialObject C}
    (c : ∀ q : ℕ, S _⦋q⦌ ≅ Y ⊗ barTail G X q)
    (hδ : ∀ (q : ℕ) (i : Fin (q + 2)),
      S.δ i ≫ (c q).hom = (c (q + 1)).hom ≫ twoSidedBarFace Y G X q i)
    (hσ : ∀ (q : ℕ) (j : Fin (q + 1)),
      S.σ j ≫ (c (q + 1)).hom = (c q).hom ≫ twoSidedBarDegeneracy Y G X q j) (q : ℕ) :
    (twoSidedBarIsoOfFaceDegeneracy c hδ hσ).app (op ⦋q⦌) = c q :=
  rfl

end CategoryTheory.MonObj
