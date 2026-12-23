/-
The inclusion of the chains of open surfaces in those of open–closed surfaces.
-/
import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenSurfaces
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedUnion
import Canon.StatementNotions.OpenModuli.ModuliUnion

/-!
# The inclusion of open surfaces in open–closed surfaces

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.openInclusion`: the inclusion `O^d_Λ → OC^d_Λ`.
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.closedCircles`: the objects with circles only.
-/

open CategoryTheory ChainFactorization ChainDGCategory StatementNotions.OpenModuli
open DGSymmetricMonoidalCategory (tensorObj tensorHom tensorHom_id associator braiding)

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

theorem tensorHom_id_comp {W : OpenClosedChains K d L} (X Y Z : OpenClosedChains K d L)
    (f : tensorObj (R := K) (tensorObj (R := K) X Y) Z ⟶ W) :
    tensorHom (R := K) (𝟙 (tensorObj (R := K) X Y)) (𝟙 Z) ≫ 𝟙 _ ≫ f = f := by
  rw [tensorHom_id, Category.id_comp, Category.id_comp]

theorem comp_tensorHom_id {W : OpenClosedChains K d L} (X Y Z : OpenClosedChains K d L)
    (f : W ⟶ tensorObj (R := K) X (tensorObj (R := K) Y Z)) :
    f ≫ tensorHom (R := K) (𝟙 X) (𝟙 (tensorObj (R := K) Y Z)) ≫ 𝟙 _ = f := by
  rw [tensorHom_id, Category.comp_id, Category.comp_id]

section Open

variable {X X' Y Y' Z : ModuliChains K d L}

/-- The chain that a morphism between boundary types without circles is. -/
def openChain : (X ⟶ Y) ≃ₗ[K]
    StatementNotions.OpenModuli.SurfaceChains (det K d X.boundary.1 Y.boundary.1) :=
  LinearEquiv.refl K _

theorem openChain_id : openChain (𝟙 X) = thin K d (.refl X.boundary.1) :=
  (thin_open K d (.refl X.boundary.1)).symm

theorem openChain_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    openChain (f ≫ g) = OpenClosedModuli.comp K d _ _ _ (openChain g) (openChain f) :=
  (LinearMap.congr_fun₂ (comp_open K d X.boundary Y.boundary Z.boundary) g f).symm

theorem openChain_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') : openChain (tensorHom (R := K) f g) =
    OpenClosedModuli.union K d _ _ _ _ (openChain f) (openChain g) :=
  (LinearMap.congr_fun₂ (union_open K d X.boundary X'.boundary Y.boundary Y'.boundary) f g).symm

theorem openChain_stripsIso (e : BoundaryIso X.boundary.1 Y.boundary.1) :
    openChain (ModuliChains.stripsIso e).hom = thin K d e := by
  dsimp only [ModuliChains.stripsIso]
  exact (thin_open K d e).symm

theorem openChain_associator (X Y Z : ModuliChains K d L) :
    openChain (associator (R := K) X Y Z).hom =
      thin K d (.assoc X.boundary.1 Y.boundary.1 Z.boundary.1) :=
  openChain_stripsIso _

theorem openChain_braiding (X Y : ModuliChains K d L) :
    openChain (braiding (R := K) X Y).hom = thin K d (.swap X.boundary.1 Y.boundary.1) :=
  openChain_stripsIso _

/-- A boundary type without circles as an object. -/
abbrev ofOpen (X : ModuliChains K d L) : OpenClosedChains K d L := ⟨X.boundary.1⟩

/-- A morphism between boundary types without circles. -/
abbrev ofOpenMap (f : X ⟶ Y) : ofOpen X ⟶ ofOpen Y := chain.symm (openChain f)

theorem ofOpenMap_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorHom (R := K) (ofOpenMap f) (ofOpenMap g) :
      tensorObj (R := K) (ofOpen X) (ofOpen Y) ⟶ tensorObj (R := K) (ofOpen X') (ofOpen Y')) =
        ofOpenMap (tensorHom (R := K) f g) :=
  chain.injective ((chain_tensorHom _ _).trans (openChain_tensorHom f g).symm)

theorem ofOpenMap_associator (X Y Z : ModuliChains K d L) :
    ofOpenMap (associator (R := K) X Y Z).hom =
      (associator (R := K) (ofOpen X) (ofOpen Y) (ofOpen Z)).hom :=
  chain.injective ((openChain_associator X Y Z).trans
    (chain_associator (ofOpen X) (ofOpen Y) (ofOpen Z)).symm)

theorem ofOpenMap_braiding (X Y : ModuliChains K d L) :
    ofOpenMap (braiding (R := K) X Y).hom = (braiding (R := K) (ofOpen X) (ofOpen Y)).hom :=
  chain.injective ((openChain_braiding X Y).trans (chain_braiding (ofOpen X) (ofOpen Y)).symm)

end Open

variable (K d L)

/-- The inclusion of the category `O^d_Λ` of chains on the moduli spaces of surfaces without closed
boundaries in `OC^d_Λ`, that of a full subcategory
(`FurtherNotions.OpenClosedModuli.OpenClosedChains.exists_equivalence_comp_ι_eq_openInclusion`): a
symmetric monoidal functor with identity comparison maps, which does not change chains.

See more: costello-tcft-calabi-yau p.28 -/
def openInclusion : DGSymmetricMonoidalFunctor K (ModuliChains K d L) (OpenClosedChains K d L) where
  obj := ofOpen
  map := ofOpenMap
  map_id _ := chain.injective openChain_id
  map_comp f g := chain.injective (openChain_comp f g)
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ X Y := 𝟙 (tensorObj (R := K) (ofOpen X) (ofOpen Y))
  μ_mem _ _ := ⟨thin_mem _, boundary_thin _⟩
  μ_natural f g := (Category.comp_id _).trans
    ((ofOpenMap_tensorHom f g).trans (Category.id_comp _).symm)
  associativity X Y Z := (tensorHom_id_comp (ofOpen X) (ofOpen Y) (ofOpen Z) _).trans
    ((ofOpenMap_associator X Y Z).trans
      (comp_tensorHom_id (ofOpen X) (ofOpen Y) (ofOpen Z) _).symm)
  symmetry X Y := (Category.comp_id _).trans
    ((ofOpenMap_braiding X Y).symm.trans (Category.id_comp _).symm)

/-- The inclusion is h-split. -/
theorem isHSplit_openInclusion : (openInclusion K d L).IsHSplit := fun X Y =>
  show IsIso ((CategoryTheory.Quotient.functor (zeroBoundaryRel (OpenClosedChains K d L))).map
      (𝟙 (⟨tensorObj (R := K) (ofOpen X) (ofOpen Y)⟩ :
        ZeroCycleCategory (OpenClosedChains K d L)))) by
    rw [CategoryTheory.Functor.map_id]
    infer_instance

omit [Field K] [CharZero K] in
/-- The object of `OC^d_Λ` with `C` closed boundaries and no open ones.

See more: costello-tcft-calabi-yau p.18 -/
def closedCircles (C : ℕ) : OpenClosedChains K d L := ⟨⟨C, 0, Fin.elim0, Fin.elim0⟩⟩

end FurtherNotions.OpenClosedModuli.OpenClosedChains

end
