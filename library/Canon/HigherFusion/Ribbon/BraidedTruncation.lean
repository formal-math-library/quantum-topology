import Canon.HigherCat.HoCat
import Canon.HigherFusion.Ribbon.TruncatedCategory
import Canon.Lemmas.HigherCat.HoCat
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The truncation of a braided monoidal `(∞, 1)`-category

A braided monoidal `(∞, 1)`-category is given by its twofold delooping, a triple simplicial
space `Y` whose levels `(1, 1, •)` are the category itself and whose first two directions are
the two compatible products.  Its truncation `τ≤1` is the homotopy category of those levels, and
it inherits a braided monoidal structure: the first direction gives the tensor product and the
interchange with the second direction gives the braiding, by the Eckmann–Hilton argument.

As that structure is determined up to isomorphism only, being it is recorded by comparisons
with the levels of `Y`, as for the symmetric case in `HigherCat.InducedComparisons`.

## Main definitions

* `HigherFusion.BraidedTruncationComparisons Y`: the comparisons that exhibit a braided monoidal
  structure on it as the one induced by `Y`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion

open HigherCat

/-- Two composites of operators that are equal send an object to equal images in the homotopy
categories. -/
theorem hoCatObj_map_map {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
    {a b b' c : SimplexCategory} {f : b ⟶ a} {g : c ⟶ b} {f' : b' ⟶ a} {g' : c ⟶ b'}
    (h : g ≫ f = g' ≫ f') (t : hoCat (X.obj (op a))) :
    (hoCat.map (X.map g.op)).obj ((hoCat.map (X.map f.op)).obj t) =
      (hoCat.map (X.map g'.op)).obj ((hoCat.map (X.map f'.op)).obj t) := by
  have e : X.map f.op ≫ X.map g.op = X.map f'.op ≫ X.map g'.op := by
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h]
  exact congrArg (fun φ => hoCat.mk (NUpleSimplicialSpace.objMap φ t.as)) e

/-- A composite of operators that is the identity fixes every object of the homotopy category. -/
theorem hoCatObj_map_id {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
    {a b : SimplexCategory} {f : b ⟶ a} {g : a ⟶ b}
    (h : g ≫ f = 𝟙 a) (t : hoCat (X.obj (op a))) :
    (hoCat.map (X.map g.op)).obj ((hoCat.map (X.map f.op)).obj t) = t := by
  have e : X.map f.op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, h, op_id, X.map_id]
  exact congrArg (fun φ => hoCat.mk (NUpleSimplicialSpace.objMap φ t.as)) e

section OneDirection

variable (X : SimplicialObject (NUpleSimplicialSpace.{u} 1)) [MonoidalCategory (hoCat (X _⦋1⦌))]

/-- A comparison of the tensor product with the composite edge of a simplicial object of
simplicial spaces: naturally in a point over `⦋2⦌`, an isomorphism from the tensor product of
its first and second edges to its composite edge. -/
abbrev EdgeProduct : Type u :=
  (hoCat.map (X.δ 2)).prod' (hoCat.map (X.δ 0)) ⋙ tensor (hoCat (X _⦋1⦌)) ≅ hoCat.map (X.δ 1)

/-- A comparison of the unit with the degenerate edges. -/
abbrev EdgeUnit : Type u :=
  (Functor.const (hoCat (X _⦋0⦌))).obj (𝟙_ (hoCat (X _⦋1⦌))) ≅ hoCat.map (X.σ (0 : Fin 1))

variable {X}

/-- The component at `t` of a comparison `τ` of the tensor product with the composite edge,
between the three edges of `t` named `a`, `b` and `c`. -/
def EdgeProduct.at (τ : EdgeProduct X) (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) : a ⊗ b ≅ c :=
  (eqToIso ha ⊗ᵢ eqToIso hb) ≪≫ τ.app t ≪≫ eqToIso hc

/-- The associator is the composite of the comparisons along the four faces of a point over
`⦋3⦌`. -/
def EdgeProduct.IsAssociator (τ : EdgeProduct X) : Prop :=
  ∀ t : hoCat (X _⦋3⦌),
    let face : Fin 4 → hoCat (X _⦋2⦌) := fun i => (hoCat.map (X.δ i)).obj t
    (α_ ((hoCat.map (X.δ 2)).obj (face 3)) ((hoCat.map (X.δ 0)).obj (face 3))
          ((hoCat.map (X.δ 0)).obj (face 1))).hom ≫
        ((hoCat.map (X.δ 2)).obj (face 3) ◁
          (τ.at (face 0) (a := (hoCat.map (X.δ 0)).obj (face 3))
            (b := (hoCat.map (X.δ 0)).obj (face 1)) (c := (hoCat.map (X.δ 0)).obj (face 2))
            (hoCatObj_map_map (by decide) t) (hoCatObj_map_map (by decide) t)
            (hoCatObj_map_map (by decide) t)).hom) ≫
        (τ.at (face 2) (a := (hoCat.map (X.δ 2)).obj (face 3))
          (hoCatObj_map_map (by decide) t) rfl rfl).hom =
      ((τ.at (face 3) rfl rfl rfl).hom ▷ (hoCat.map (X.δ 0)).obj (face 1)) ≫
        (τ.at (face 1) (a := (hoCat.map (X.δ 1)).obj (face 3))
          (c := (hoCat.map (X.δ 1)).obj (face 2))
          (hoCatObj_map_map (by decide) t) rfl (hoCatObj_map_map (by decide) t)).hom

/-- The left unitor is the comparison at the degenerate point over `⦋2⦌` of an edge. -/
def EdgeProduct.IsLeftUnitor (τ : EdgeProduct X) (ε : EdgeUnit X) : Prop :=
  ∀ w : hoCat (X _⦋1⦌),
    (λ_ w).hom = (ε.hom.app ((hoCat.map (X.δ 1)).obj w) ⊗ₘ 𝟙 w) ≫
      (τ.at ((hoCat.map (X.σ (0 : Fin 2))).obj w) (hoCatObj_map_map (by decide) w)
        (hoCatObj_map_id (by decide) w).symm (hoCatObj_map_id (by decide) w)).hom

/-- The right unitor is the comparison at the other degenerate point over `⦋2⦌` of an edge. -/
def EdgeProduct.IsRightUnitor (τ : EdgeProduct X) (ε : EdgeUnit X) : Prop :=
  ∀ w : hoCat (X _⦋1⦌),
    (ρ_ w).hom = (𝟙 w ⊗ₘ ε.hom.app ((hoCat.map (X.δ 0)).obj w)) ≫
      (τ.at ((hoCat.map (X.σ (1 : Fin 2))).obj w) (hoCatObj_map_id (by decide) w).symm
        (hoCatObj_map_map (by decide) w) (hoCatObj_map_id (by decide) w)).hom

end OneDirection

/-- Images of an object under the two orders of an operator of the first index and one of the
second are equal. -/
theorem hoCatObj_map_comm (Y : NUpleSimplicialSpace.{u} (2 + 1)) {a a' b b' : SimplexCategory}
    (f : a' ⟶ a) (g : b' ⟶ b) (t : hoCat ((firstDirection Y b).obj (op a))) :
    (hoCat.map ((secondDirection Y a').map g.op)).obj
        ((hoCat.map ((firstDirection Y b).map f.op)).obj t) =
      (hoCat.map ((firstDirection Y b').map f.op)).obj
        ((hoCat.map ((secondDirection Y a).map g.op)).obj t) :=
  congrArg (fun φ => hoCat.mk (NUpleSimplicialSpace.objMap φ t.as))
    (firstDirection_map_comm Y f g)

variable (Y : NUpleSimplicialSpace.{u} (2 + 1))

/-- On a square of four objects the composite along the first direction and then the second
differs from the composite in the other order by the exchange of the two middle factors. -/
def IsInterchange [m : MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] (τ : EdgeProduct (firstDirection Y ⦋1⦌))
    (υ : @EdgeProduct (secondDirection Y ⦋1⦌) m) : Prop :=
  ∀ t : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)),
    let row : Fin 3 → hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun i =>
      (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
    let column : Fin 3 → hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun i =>
      (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
    let edge : Fin 3 → Fin 3 → BraidedTruncation Y := fun i j =>
      (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj (row j)
    ((τ.at (row 2) (a := edge 2 2) (b := edge 0 2) (c := edge 1 2) rfl rfl rfl).hom ⊗ₘ
          (τ.at (row 0) (a := edge 2 0) (b := edge 0 0) (c := edge 1 0) rfl rfl rfl).hom) ≫
        (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ (column 1) (edge 1 2) (edge 1 0)
          ((hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj (column 1))
          (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm rfl).hom =
      tensorμ (edge 2 2) (edge 0 2) (edge 2 0) (edge 0 0) ≫
        ((@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ (column 2) (edge 2 2) (edge 2 0) (edge 2 1)
            (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm
            (hoCatObj_map_comm Y _ _ t)).hom ⊗ₘ
          (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ (column 0) (edge 0 2) (edge 0 0) (edge 0 1)
            (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm
            (hoCatObj_map_comm Y _ _ t)).hom) ≫
        (τ.at (row 1) (a := edge 2 1) (b := edge 0 1) rfl rfl
          (hoCatObj_map_comm Y _ _ t).symm).hom

/-- The braided monoidal structure induced on the truncation `τ≤1` of the levels `(1, 1, •)` of
`Y` by composition in its two delooping directions, recognised by comparisons: at a point of
level `(2, 1, 0)` the tensor product of the first two edges is compared with the composite edge,
naturally, and the unit with degenerate points; associator and unitors come from these on points
of level `(3, 1, 0)` and degenerate ones; likewise in the second direction; on squares of level
`(2, 2, 0)` the two orders of composing differ by `tensorμ`, which fixes the braiding as in
Eckmann–Hilton.  For the double delooping of a braided monoidal category `E` this structure gives
`E` back (`HigherFusion.exists_braided_gridValue`).  For a Segal space in the first universe that is
connected in the two delooping directions they exist
(`HigherFusion.exists_braidedTruncationComparisons`) and between any two structures with comparisons
the identity functor is braided monoidal
(`HigherFusion.BraidedTruncationComparisons.exists_braided_id`).

See more: lurie-ha p.769
See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: m, β are induced by Y's two compositions if comparisons exist (proved: exist, unique if Y is a double delooping; other Y: a default); only this step of 4.4.6. Direction 1 is the outer product ⊠, edge 01 left, 2 is ⊗; β : X⊗Y ⟶ Y⊗X is the middle of (W⊠X)⊗(Y⊠Z) ⟶ (W⊗Y)⊠(X⊗Z). -/
structure BraidedTruncationComparisons [m : MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] where
  /-- The tensor product of the two edges is the composite edge in the first direction. -/
  tensorIso : EdgeProduct (firstDirection Y ⦋1⦌)
  /-- The unit is the degenerate edge of the first direction. -/
  unitIso : EdgeUnit (firstDirection Y ⦋1⦌)
  /-- The tensor product of the two edges is the composite edge in the second direction. -/
  stackIso : @EdgeProduct (secondDirection Y ⦋1⦌) m
  /-- The unit is the degenerate edge of the second direction. -/
  stackUnitIso : @EdgeUnit (secondDirection Y ⦋1⦌) m
  /-- The associator compares the two ways to compose three edges. -/
  associator_eq : tensorIso.IsAssociator
  /-- The interchange of the two directions is the braiding of the middle factors. -/
  interchange_eq : IsInterchange Y tensorIso stackIso
  /-- The left unitor is the comparison at a degenerate triangle. -/
  leftUnitor_eq : tensorIso.IsLeftUnitor unitIso
  /-- The right unitor is the comparison at the other degenerate triangle. -/
  rightUnitor_eq : tensorIso.IsRightUnitor unitIso
  /-- The associator is also the comparison in the second direction. -/
  stackAssociator_eq : @EdgeProduct.IsAssociator (secondDirection Y ⦋1⦌) m stackIso
  /-- The left unitor is also the comparison in the second direction. -/
  stackLeftUnitor_eq : @EdgeProduct.IsLeftUnitor (secondDirection Y ⦋1⦌) m stackIso stackUnitIso
  /-- The right unitor is also the comparison in the second direction. -/
  stackRightUnitor_eq : @EdgeProduct.IsRightUnitor (secondDirection Y ⦋1⦌) m stackIso stackUnitIso
  /-- The two directions have the same unit: at doubly degenerate points the comparisons of the
  unit agree. -/
  unit_eq : ∀ v : hoCat ((firstDirection Y ⦋0⦌).obj (op ⦋0⦌)),
    unitIso.hom.app ((hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) =
      stackUnitIso.hom.app ((hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) ≫
        eqToHom (hoCatObj_map_comm Y _ _ v)

end HigherFusion

end
