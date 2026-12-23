/-
Restricting the total simplicial space at a join to the rectangle on its two parts.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Restrict
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Diagonal
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex

/-!
# The rectangle of a join

The rectangle `(a, b)` is the largest one in the triangle on the join of `b` and `a` whose second
side lies in `b` and whose first lies in `a`. So restriction to it is natural in the rectangle, and
turns families in the total simplicial space into families in the cells, strictly.

## Main definitions

* `FusionFieldTheory.Codiagonal.joinIndex`: the index of the join.
* `FusionFieldTheory.Codiagonal.joinRight`: the first side in it.
* `FusionFieldTheory.Codiagonal.joinRestrict C`: restriction to the rectangle.

## Main results

* `FusionFieldTheory.Codiagonal.diagramMap_joinRestrict`: it is natural in the functor.
* `FusionFieldTheory.Codiagonal.square_joinRestrict`: a square is restricted along the two sides.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index part corep corepMap model vertexIndex evalModel Sub)
open CobordismLow.Slices (forgetLast)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The join of two simplices, the second one first. -/
abbrev join (a b : SimplexCategory) : SimplexCategory := ⦋b.len + a.len + 1⦌

/-- The second simplex in the join. -/
def inLeft (a b : SimplexCategory) : b ⟶ join a b :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨i.val, by
      change i.val < b.len + a.len + 1 + 1
      have := i.isLt
      omega⟩, fun _ _ h ↦ h⟩

/-- The first simplex in the join. -/
def inRight (a b : SimplexCategory) : a ⟶ join a b :=
  SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨b.len + 1 + j.val, by
      change b.len + 1 + j.val < b.len + a.len + 1 + 1
      have := j.isLt
      omega⟩, fun _ _ h ↦ Nat.add_le_add_left h _⟩

/-- In the join the second simplex is below the first. -/
theorem isBelow_join (a b : SimplexCategory) : IsBelow (inRight a b) (inLeft a b) := fun x _ ↦ by
  change x.val ≤ b.len + 1 + _
  have := x.isLt
  omega

/-- A map out of a join is given on its two parts. -/
theorem join_hom_ext {a b n : SimplexCategory} {φ ψ : join a b ⟶ n}
    (h₀ : inRight a b ≫ φ = inRight a b ≫ ψ) (h₁ : inLeft a b ≫ φ = inLeft a b ≫ ψ) : φ = ψ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
  by_cases hk : k.val ≤ b.len
  · exact congrArg (fun f : b ⟶ n ↦ f.toOrderHom ⟨k.val, Nat.lt_succ_of_le hk⟩) h₁
  · have hk' : k.val < b.len + a.len + 1 + 1 := k.isLt
    have e : (inRight a b).toOrderHom ⟨k.val - (b.len + 1), by omega⟩ = k :=
      Fin.ext (by change b.len + 1 + (k.val - (b.len + 1)) = k.val; omega)
    rw [← e]
    exact congrArg (fun f : a ⟶ n ↦ f.toOrderHom ⟨k.val - (b.len + 1), by omega⟩) h₀

/-- The join of two maps. -/
def joinMap {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') : join a b ⟶ join a' b' :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ if hk : k.val ≤ b.len then (inLeft a' b').toOrderHom (g.toOrderHom ⟨k.val, by omega⟩)
      else (inRight a' b').toOrderHom (f.toOrderHom ⟨k.val - (b.len + 1), by
        have : k.val < b.len + a.len + 1 + 1 := k.isLt
        omega⟩), fun k l (h : k.val ≤ l.val) ↦ by
      dsimp only
      split_ifs with hk hl
      · exact (inLeft a' b').toOrderHom.monotone (g.toOrderHom.monotone h)
      · exact isBelow_join a' b' _ _
      · omega
      · exact (inRight a' b').toOrderHom.monotone (f.toOrderHom.monotone
          (show k.val - (b.len + 1) ≤ l.val - (b.len + 1) by omega))⟩

/-- The join of two maps on the first simplex. -/
@[reassoc]
theorem inRight_joinMap {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    inRight a b ≫ joinMap f g = f ≫ inRight a' b' := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  refine (dif_neg (by change ¬b.len + 1 + j.val ≤ b.len; omega)).trans ?_
  exact congrArg (fun i ↦ (inRight a' b').toOrderHom (f.toOrderHom i))
    (Fin.ext (by change b.len + 1 + j.val - (b.len + 1) = j.val; omega))

/-- The join of two maps on the second simplex. -/
@[reassoc]
theorem inLeft_joinMap {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    inLeft a b ≫ joinMap f g = g ≫ inLeft a' b' := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  exact dif_pos (show i.val ≤ b.len by have := i.isLt; omega)

/-- The index of the join. -/
def joinIndex : Index 2 ⥤ SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ where
  obj d := (d.1, op (lineFunctor.obj (join (d.2.unop 0) (d.2.unop 1))))
  map u := (u.1, (lineFunctor.map (joinMap (u.2.unop 0) (u.2.unop 1))).op)
  map_id _ := Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦ join_hom_ext
    ((inRight_joinMap _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
    ((inLeft_joinMap _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))))
  map_comp _ _ := Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦ join_hom_ext
    ((inRight_joinMap _ _).trans ((Category.assoc _ _ _).trans
      ((inRight_joinMap_assoc _ _ _).trans (congrArg (_ ≫ ·) (inRight_joinMap _ _))).symm))
    ((inLeft_joinMap _ _).trans ((Category.assoc _ _ _).trans
      ((inLeft_joinMap_assoc _ _ _).trans (congrArg (_ ≫ ·) (inLeft_joinMap _ _))).symm))))

/-- The first side of the rectangle in the join. -/
def joinRight : joinIndex ⟶ forgetLast where
  app d := (𝟙 d.1, Quiver.Hom.op fun i ↦ match i with
    | 0 => inRight (d.2.unop 0) (d.2.unop 1))
  naturality _ _ u := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ match i with
      | 0 => (inRight_joinMap (u.2.unop 0) (u.2.unop 1))))

/-- The two sides of the rectangle in the square of the join. -/
def joinSides (d : Index 2) : planeFunctor.obj (joinIndex.obj d) ⟶ d :=
  (𝟙 d.1, Quiver.Hom.op fun i ↦ match i with
    | 0 => inRight (d.2.unop 0) (d.2.unop 1)
    | 1 => inLeft (d.2.unop 0) (d.2.unop 1))

/-- The rectangle in the triangle of the join. -/
def joinLift (d : Index 2) : corep d ⟶ shapeObj (joinIndex.obj d) :=
  Sub.lift (corepMap (joinSides d)) (part (triangle _ _)) fun {e _} _ ↦
    (mem_triangle_iff (d := e) _).2 fun _ _ ↦ isBelow_join _ _ _ _

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- Restriction of the total simplicial space at a join to the rectangle of its parts. -/
def joinRestrict : joinIndex ⋙ diagram C ⟶ model C where
  app d := Canon.mapSpace.precomp (joinLift d) (model C) ≫ (evalModel C d).hom
  naturality d d' u := by
    have e : corepMap u ≫ joinLift d = joinLift d' ≫ shapeMap (joinIndex.map u) := by
      refine (cancel_mono (part (triangle _ _)).ι).1 ?_
      change corepMap u ≫ corepMap (joinSides d) =
        corepMap (joinSides d') ≫ corepMap (planeIndex (joinIndex.map u))
      refine (CobordismLow.Local.corepMap_comp _ _).trans
        (Eq.trans ?_ (CobordismLow.Local.corepMap_comp _ _).symm)
      refine congrArg corepMap (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
      fin_cases i
      · exact (inRight_joinMap (u.2.unop 0) (u.2.unop 1)).symm
      · exact (inLeft_joinMap (u.2.unop 0) (u.2.unop 1)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (Canon.mapSpace.precomp (joinLift d) (model C) ≫ ·)
      (CobordismLow.Local.precomp_evalModel u))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ (evalModel C d').hom) ((Canon.mapSpace.precomp_comp _ _
        (model C)).symm.trans
      ((congrArg (Canon.mapSpace.precomp · (model C)) e.symm).trans
        (Canon.mapSpace.precomp_comp _ _ (model C))))

variable {C}

/-- **Restriction is natural in the functor.** -/
theorem diagramMap_joinRestrict {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ C') :
    Functor.whiskerLeft joinIndex (diagramMap α) ≫ joinRestrict C' =
      joinRestrict C ≫ modelMap α := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change Canon.mapSpace.postcomp (shapeObj (joinIndex.obj d)) (modelMap α) ≫
      Canon.mapSpace.precomp (joinLift d) (model C') ≫ (evalModel C' d).hom = _
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (Canon.mapSpace.precomp (joinLift d) (model C) ≫ ·)
    (Canon.mapSpace.postcomp_evalCorep d (modelMap α)))
  rfl

/-- **A square is restricted along the two sides.** -/
theorem square_joinRestrict (d : Index 2) :
    (evalModel C (planeFunctor.obj (joinIndex.obj d))).inv ≫
        Canon.mapSpace.precomp (part (triangle _ _)).ι (model C) ≫ (joinRestrict C).app d =
      (model C).map (joinSides d) := by
  refine Eq.trans ?_ (Iso.inv_hom_id_assoc (evalModel C (planeFunctor.obj (joinIndex.obj d)))
    ((model C).map (joinSides d)))
  refine congrArg ((evalModel C (planeFunctor.obj (joinIndex.obj d))).inv ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (evalModel C d).hom)
    (Canon.mapSpace.precomp_comp _ _ (model C)).symm).trans ?_)
  exact CobordismLow.Local.precomp_evalModel (joinSides d)

end FusionFieldTheory.Codiagonal
