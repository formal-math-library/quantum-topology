/-
Tests for spaces of chains and grids of endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.ChainSpaces
import Canon.HigherCat.LoopingAt
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.InducedIsos
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.MonoidEndomorphisms
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterComparisons

/-!
# Tests for spaces of chains and grids of endomorphisms

* Chains of length one are the arrows from the object to itself, every vertex of a chain lies in
  the path component of the object, and the simplex under the chain of identities is degenerate
  at the object.
* In a monoid as a category with one object the chains of every length are the simplices of its
  nerve, and those of length two are the pairs of elements.
* A single column of grids is the space of chains of endomorphisms of the identity, and grids of
  one cell are the twofold looping.
* In the double delooping of a bicharacter the grids have every configuration of cells.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.ChainSpacesTests

variable {n : ℕ}

/-- Chains of length one are the arrows from the object to itself. -/
theorem nonempty_endChainSpace_one_iso (Y : NUpleSimplicialSpace.{u} (n + 1)) (y : Y.Obj) :
    Nonempty (endChainSpace Y y ⦋1⦌ ≅ Y.homSpace y y) :=
  have := isIso_endChainsOneToHom y
  ⟨asIso (endChainsOneToHom y)⟩

/-- Every vertex of a chain of endomorphisms of an object, the inner ones too, lies in the path
component of the object. -/
theorem π₀_vertex_of_chain {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)
    (a : SimplexCategory) (T : (endChainSpace Y y a).Obj) (i : Fin (a.len + 1)) :
    SSet.π₀.mk (((hoPullbackFunctor.fst (chainVertices Y a) (Pi.lift fun _ => Y.objPoint y) ≫
        Y.curry.map (SimplexCategory.const ⦋0⦌ a i).op).app
        (op (zeroIndex n))).app (op ⦋0⦌) T) =
      SSet.π₀.mk (((Y.objPoint y).app (op (zeroIndex n))).app (op ⦋0⦌)
        ((hoPullback.snd ((chainVertices Y a).app (op (zeroIndex n)))
          ((Pi.lift fun _ => Y.objPoint y).app (op (zeroIndex n)))).app (op ⦋0⦌) T)) := by
  have h := congrArg (SSet.mapπ₀ ((Pi.π (fun _ : Fin (a.len + 1) => Y.curry.obj (op ⦋0⦌)) i).app
      (op (zeroIndex n))))
    (hoPullback.π₀_mk_app_fst_eq ((chainVertices Y a).app (op (zeroIndex n)))
      ((Pi.lift fun _ => Y.objPoint y).app (op (zeroIndex n))) T)
  simp only [SSet.mapπ₀_mk] at h
  have e₁ : chainVertices Y a ≫ Pi.π _ i = Y.curry.map (SimplexCategory.const ⦋0⦌ a i).op :=
    Pi.lift_π _ i
  have e₂ : (Pi.lift fun _ : Fin (a.len + 1) => Y.objPoint y) ≫ Pi.π _ i = Y.objPoint y :=
    Pi.lift_π _ i
  have key : ∀ {F : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {m m' : F ⟶ Y.curry.obj (op ⦋0⦌)}
      (_ : m = m') (z : (F.obj (op (zeroIndex n))) _⦋0⦌),
      SSet.π₀.mk ((m.app (op (zeroIndex n))).app (op ⦋0⦌) z) =
        SSet.π₀.mk ((m'.app (op (zeroIndex n))).app (op ⦋0⦌) z) := fun h z => h ▸ rfl
  exact ((key e₁ _).symm.trans h).trans (key e₂ _)

/-- The simplex under the chain of identities is the degenerate simplex at the object. -/
theorem fst_idChain (Y : NUpleSimplicialSpace.{u} (n + 1)) (y : Y.Obj) (a : SimplexCategory) :
    objMap (hoPullbackFunctor.fst (chainVertices Y a) (Pi.lift fun _ => Y.objPoint y))
        (idChain Y y a) =
      SSet.yonedaEquiv ((Y.objPoint y).app (op (zeroIndex n)) ≫
        (Y.curry.map (SimplexCategory.const a ⦋0⦌ 0).op).app (op (zeroIndex n))) := by
  unfold idChain
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((hoPullbackFunctor.fst (chainVertices Y a) (Pi.lift fun _ => Y.objPoint y)).app
      (op (zeroIndex n)))).symm.trans ?_
  congr 1
  exact hoPullback.lift_fst _

section Monoid

open MonoidEndomorphisms

/-- In a monoid as a category with one object the chains of every length are the simplices of the
nerve. -/
theorem nonempty_monoidChains_iso (M : Type u) [Monoid M] (a : SimplexCategory) :
    Nonempty (endChainSpace (space M) (point M) a ≅
      discreteSpace.obj (discrete.obj ((simplices M).obj (op a)))) := by
  have h : IsIso (hoPullbackFunctor.fst (chainVertices (space M) a)
      (Pi.lift fun _ => (space M).objPoint (point M))) :=
    isIso_hoPullbackFunctor_fst
      (fun j => IsTerminal.isTerminalObj ((evaluation _ SSet.{u}).obj j) _
        (isTerminalPi _ fun _ => isTerminalOfLevels (isTerminalFirst M))) _ _
  exact ⟨@asIso _ _ _ _ _ h ≪≫ levelIso M a⟩

/-- In a monoid as a category with one object the chains of two endomorphisms are the pairs of
elements. -/
theorem nonempty_monoidChains_two_equiv (M : Type u) [Monoid M] :
    Nonempty ((endChainSpace (space M) (point M) ⦋2⦌).Obj ≃ M × M) := by
  obtain ⟨e⟩ := nonempty_monoidChains_iso M ⦋2⦌
  refine ⟨(((e.app (op (zeroIndex 1))).app (op ⦋0⦌)).toEquiv).trans
    { toFun := fun F => (chainElement (a := ⦋2⦌) F 1 2 (by decide),
        chainElement (a := ⦋2⦌) F 0 1 (by decide))
      invFun := fun p => ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
        (X₂ := SingleObj.star M) p.2 p.1
      left_inv := fun F => ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)
      right_inv := fun p => rfl }⟩

end Monoid

section Grids

variable (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)

/-- A single column of grids is the space of chains of endomorphisms of the identity. -/
theorem nonempty_gridSpace_column_iso (b : SimplexCategory) :
    Nonempty (gridSpace X x ⦋1⦌ b ≅ endChainSpace (X.homSpace x x) (X.idHom x) b) :=
  have := isIso_gridColumn_id X x b
  ⟨asIso (gridColumn X x (b := b) (𝟙 ⦋1⦌))⟩

/-- The grids of one cell are the twofold looping. -/
theorem nonempty_gridSpace_one_iso :
    Nonempty (gridSpace X x ⦋1⦌ ⦋1⦌ ≅ iteratedLooping 2 (n := n + 1) X x) :=
  have := isIso_gridColumn_id X x ⦋1⦌
  ⟨asIso (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌)) ≪≫
    @asIso _ _ _ _ _ (isIso_endChainsOneToHom (X.idHom x))⟩

end Grids

section Bicharacter

open BicharacterLoops

/-- In the double delooping of a bicharacter the grids of every size are the configurations of
cells. -/
theorem nonempty_bicharacterGrids_iso {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ A →+ B) (a b : SimplexCategory) :
    Nonempty (gridSpace (space c) (point c) a b ≅ ofSimplicial.obj (isoNerve (Grid c a b))) :=
  ⟨@asIso _ _ _ _ _ (isIso_gridFst (c := c) a b)⟩

end Bicharacter

end HigherFusion.ChainSpacesTests

end
