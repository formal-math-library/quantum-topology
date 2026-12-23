import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechSplit
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

/-!
# The shift of the semisimplicial index

The injective maps of finite ordinals are closed under adjoining a least element, and the two
transformations into the shift are injective.  So the semisimplex category is an index category
with a shift for the tuples of a map.

## Main definitions

* `DerivedGeometry.semiSimplices`, `DerivedGeometry.semiShift`, `DerivedGeometry.semiShiftSucc`,
  `DerivedGeometry.semiShiftZero`, `DerivedGeometry.semiShiftComparison`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry

/-- The semisimplex category made small, mapping to the simplex category. -/
abbrev semiSimplices : AsSmall.{u} SemiSimplexCategory ⥤ SimplexCategory :=
  AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory

/-- A strictly monotone map of positions, as a map of the index. -/
def semiHom {i j : AsSmall.{u} SemiSimplexCategory}
    (f : Fin ((semiSimplices.obj i).len + 1) → Fin ((semiSimplices.obj j).len + 1))
    (hf : StrictMono f) : i ⟶ j :=
  ⟨SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono f hf)⟩

/-- The positions of a map given by its positions. -/
theorem semiHom_apply {i j : AsSmall.{u} SemiSimplexCategory}
    (f : Fin ((semiSimplices.obj i).len + 1) → Fin ((semiSimplices.obj j).len + 1))
    (hf : StrictMono f) (a : Fin ((semiSimplices.obj i).len + 1)) :
    (semiSimplices.map (semiHom f hf)).toOrderHom a = f a :=
  congrArg (fun φ => φ a) (SemiSimplexCategory.homEquiv.apply_symm_apply
    (OrderEmbedding.ofStrictMono f hf))

/-- The positions of a map increase strictly. -/
theorem strictMono_semiSimplices_map {i j : AsSmall.{u} SemiSimplexCategory} (g : i ⟶ j) :
    StrictMono (semiSimplices.map g).toOrderHom :=
  (SemiSimplexCategory.homEquiv g.down).strictMono

/-- Maps of the index are determined by their positions. -/
theorem semi_hom_ext {i j : AsSmall.{u} SemiSimplexCategory} {g g' : i ⟶ j}
    (h : ∀ a, (semiSimplices.map g).toOrderHom a = (semiSimplices.map g').toOrderHom a) :
    g = g' :=
  ULift.ext _ _ (SemiSimplexCategory.hom_ext (DFunLike.ext _ _ h))

/-- Adjoining a least element keeps maps strictly increasing. -/
theorem strictMono_shiftSimplex_map {m m' : SimplexCategory} (φ : m ⟶ m')
    (hφ : StrictMono φ.toOrderHom) : StrictMono (shiftSimplex.map φ).toOrderHom := by
  refine (shiftSimplex.map φ).toOrderHom.monotone.strictMono_of_injective ?_
  intro (a : Fin (m.len + 2)) (b : Fin (m.len + 2)) h
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b => exact absurd (show (φ.toOrderHom b).succ = 0 from h.symm) (Fin.succ_ne_zero _)
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd (show (φ.toOrderHom a).succ = 0 from h) (Fin.succ_ne_zero _)
    | succ b => exact congrArg Fin.succ (hφ.injective (Fin.succ_inj.1
        (show (φ.toOrderHom a).succ = (φ.toOrderHom b).succ from h)))

/-- The shifted index. -/
abbrev semiShiftObj (i : AsSmall.{u} SemiSimplexCategory) : AsSmall.{u} SemiSimplexCategory :=
  AsSmall.up.obj ⟨(semiSimplices.obj i).len + 1⟩

/-- A shifted map. -/
def semiShiftMap {i j : AsSmall.{u} SemiSimplexCategory} (g : i ⟶ j) :
    semiShiftObj i ⟶ semiShiftObj j :=
  semiHom (i := semiShiftObj i) (j := semiShiftObj j)
    (shiftSimplex.map (semiSimplices.map g)).toOrderHom
    (strictMono_shiftSimplex_map _ (strictMono_semiSimplices_map g))

/-- The positions of a shifted map. -/
theorem semiShiftMap_apply {i j : AsSmall.{u} SemiSimplexCategory} (g : i ⟶ j)
    (a : Fin ((semiSimplices.obj i).len + 2)) :
    (semiSimplices.map (semiShiftMap g)).toOrderHom a =
      (shiftSimplex.map (semiSimplices.map g)).toOrderHom a :=
  semiHom_apply (i := semiShiftObj i) (j := semiShiftObj j) _ _ a

/-- The shift on injective maps. -/
def semiShift : AsSmall.{u} SemiSimplexCategory ⥤ AsSmall.{u} SemiSimplexCategory where
  obj := semiShiftObj
  map := semiShiftMap
  map_id i := semi_hom_ext fun a => (semiShiftMap_apply (𝟙 i) a).trans
    ((congrArg (fun φ => (shiftSimplex.map φ).toOrderHom a) (semiSimplices.map_id i)).trans
      ((congrArg (fun φ => φ.toOrderHom a) (shiftSimplex.map_id _)).trans
        (congrArg (fun φ => φ.toOrderHom a) (semiSimplices.map_id (semiShiftObj i))).symm))
  map_comp g h := semi_hom_ext fun a => by
    refine (semiShiftMap_apply (g ≫ h) a).trans ?_
    rw [Functor.map_comp semiSimplices.{u}, Functor.map_comp semiSimplices.{u}, Functor.map_comp]
    change (shiftSimplex.map (semiSimplices.map h)).toOrderHom
      ((shiftSimplex.map (semiSimplices.map g)).toOrderHom a) =
      (semiSimplices.map (semiShiftMap h)).toOrderHom
        ((semiSimplices.map (semiShiftMap g)).toOrderHom a)
    exact ((semiShiftMap_apply h _).trans
      (congrArg (shiftSimplex.map (semiSimplices.map h)).toOrderHom (semiShiftMap_apply g a))).symm

/-- The shift lies over that of the simplex category. -/
def semiShiftComparison : semiShift.{u} ⋙ semiSimplices ⟶ semiSimplices ⋙ shiftSimplex where
  app _ := 𝟙 _
  naturality _ _ g := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a =>
    semiShiftMap_apply g a))

/-- The old elements, as a map into the shift. -/
def semiSucc (i : AsSmall.{u} SemiSimplexCategory) : i ⟶ semiShift.obj i :=
  semiHom (j := semiShift.obj i) (shiftSimplexSucc.app (semiSimplices.obj i)).toOrderHom
    Fin.strictMono_succ

/-- The positions of the old elements. -/
theorem semiSucc_apply (i : AsSmall.{u} SemiSimplexCategory)
    (a : Fin ((semiSimplices.obj i).len + 1)) :
    (semiSimplices.map (semiSucc i)).toOrderHom a =
      (shiftSimplexSucc.app (semiSimplices.obj i)).toOrderHom a :=
  semiHom_apply (j := semiShift.obj i) _ _ a

/-- The inclusion into the shift. -/
def semiShiftSucc : 𝟭 (AsSmall.{u} SemiSimplexCategory) ⟶ semiShift where
  app := semiSucc
  naturality {i j} g := semi_hom_ext fun a => by
    rw [Functor.map_comp semiSimplices.{u}, Functor.map_comp semiSimplices.{u}]
    change (semiSimplices.map (semiSucc j)).toOrderHom ((semiSimplices.map g).toOrderHom a) =
      (semiSimplices.map (semiShiftMap g)).toOrderHom ((semiSimplices.map (semiSucc i)).toOrderHom a)
    exact (semiSucc_apply j _).trans ((semiShiftMap_apply g _).trans
      (congrArg (shiftSimplex.map (semiSimplices.map g)).toOrderHom (semiSucc_apply i a))).symm

/-- The least element, as a map into the shift. -/
def semiZero (i : AsSmall.{u} SemiSimplexCategory) : AsSmall.up.obj ⟨0⟩ ⟶ semiShift.obj i :=
  semiHom (i := AsSmall.up.obj ⟨0⟩) (j := semiShift.obj i)
    (shiftSimplexZero.app (semiSimplices.obj i)).toOrderHom
    (fun a b h => absurd h (Subsingleton.elim (α := Fin 1) a b ▸ lt_irrefl b))

/-- The position of the least element. -/
theorem semiZero_apply (i : AsSmall.{u} SemiSimplexCategory) (a : Fin 1) :
    (semiSimplices.map (semiZero i)).toOrderHom a = 0 :=
  semiHom_apply (i := AsSmall.up.obj ⟨0⟩) (j := semiShift.obj i) _ _ a

/-- The new least element of the shift. -/
def semiShiftZero :
    (Functor.const (AsSmall.{u} SemiSimplexCategory)).obj (AsSmall.up.obj ⟨0⟩) ⟶ semiShift where
  app := semiZero
  naturality {i j} g := semi_hom_ext fun a => by
    rw [Functor.map_comp semiSimplices.{u}, Functor.map_comp semiSimplices.{u}]
    change (semiSimplices.map (semiZero j)).toOrderHom _ =
      (semiSimplices.map (semiShiftMap g)).toOrderHom ((semiSimplices.map (semiZero i)).toOrderHom a)
    exact (semiZero_apply j _).trans ((semiShiftMap_apply g _).trans
      (congrArg (shiftSimplex.map (semiSimplices.map g)).toOrderHom (semiZero_apply i a))).symm

/-- The inclusion into the shift is that of the simplex category. -/
theorem semiShiftSucc_comparison (i : AsSmall.{u} SemiSimplexCategory) :
    semiSimplices.map (semiShiftSucc.app i) ≫ semiShiftComparison.app i =
      shiftSimplexSucc.app (semiSimplices.obj i) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => semiSucc_apply i a))

/-- The new element is the least one. -/
theorem semiShiftZero_comparison (i : AsSmall.{u} SemiSimplexCategory) (a : Fin 1) :
    (semiSimplices.map (semiShiftZero.app i) ≫ semiShiftComparison.app i).toOrderHom a = 0 :=
  semiZero_apply i a

end DerivedGeometry

end
