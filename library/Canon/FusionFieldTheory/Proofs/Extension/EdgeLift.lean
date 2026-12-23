/-
Cells with degenerate ends as cells of a space of arrows.
-/
import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Cells with degenerate ends as arrows

A vertex of a level over an edge of the first direction whose two ends are the degenerate images
of two objects is, given paths of these objects to two others, a vertex of the space of arrows
between the others, with the images of the paths at its ends. This is natural in the level and
forgets to the given vertex.

* `FusionFieldTheory.Extension.degenerateLift`: the vertex of the space of arrows.
* `FusionFieldTheory.Extension.map_degenerateLift`: it is natural.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ} {M : NUpleSimplicialSpace.{u} (n + 1)}

variable (x y : M.Obj) in
/-- Two ends as a map to the pairs of ends are degenerate at two objects. -/
def HasDegenerateEnds (k : (Fin n → SimplexCategory)ᵒᵖ)
    (a : ((M.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌) : Prop :=
  SSet.const (X := Δ[0]) a ≫ (lift (M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k =
    𝟙 _ ≫ (lift (M.objPoint x) (M.objPoint y)).app k

variable {x y : M.Obj} {k k' : (Fin n → SimplexCategory)ᵒᵖ}

/-- The ends of a cell are degenerate when its two faces of the first direction are the images of
the objects. -/
theorem hasDegenerateEnds_of_map {a : ((M.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌}
    (h₀ : ((M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app (op ⦋0⦌) a =
      (M.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
    (h₁ : ((M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k).app (op ⦋0⦌) a =
      (M.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) y) :
    HasDegenerateEnds x y k a := by
  have e₀ : SSet.const (X := Δ[0]) a ≫
      (M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k = (M.objPoint x).app k :=
    (SSet.const_comp _ _).trans (congrArg SSet.const h₀)
  have e₁ : SSet.const (X := Δ[0]) a ≫
      (M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k = (M.objPoint y).app k :=
    (SSet.const_comp _ _).trans (congrArg SSet.const h₁)
  have hl : ∀ {A B C : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B) (g : A ⟶ C),
      (lift f g).app k = lift (f.app k) (g.app k) := fun _ _ ↦ rfl
  rw [HasDegenerateEnds, hl, hl]
  exact (comp_lift _ _ _).trans ((congrArg₂ lift e₀ e₁).trans (Category.id_comp _).symm)

/-- The pairs of objects read in a level over a vertex of the first direction. -/
def endsMap (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (M.obj (op (zeroIndex (n + 1))) ⊗ M.obj (op (zeroIndex (n + 1))) : SSet.{u}) ⟶
      (M.curry.obj (op ⦋0⦌)).obj k ⊗ (M.curry.obj (op ⦋0⦌)).obj k :=
  M.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op ⊗ₘ
    M.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op

variable {x' y' : M.Obj} (εx : SSet.Edge x x') (εy : SSet.Edge y y')

/-- Two paths of objects, as one path of pairs. -/
def endsPath : Δ[1] ⟶ M.obj (op (zeroIndex (n + 1))) ⊗ M.obj (op (zeroIndex (n + 1))) :=
  lift (SSet.yonedaEquiv.symm εx.edge) (SSet.yonedaEquiv.symm εy.edge)

/-- The paths of the degenerate images, from the first objects. -/
theorem endsPath_ev_zero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (pathSpace.ofHom (endsPath εx εy) ≫ (ihom Δ[1]).map (endsMap k)) ≫ pathSpace.ev _ 0 =
      𝟙 _ ≫ (lift (M.objPoint x) (M.objPoint y)).app k := by
  rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, pathSpace.ofHom_ev, endsPath, comp_lift]
  have hx := intervalVertex_zero_comp_edge εx
  have hy := intervalVertex_zero_comp_edge εy
  refine ((congrArg (· ≫ endsMap k) (congrArg₂ lift hx hy)).trans (lift_map _ _ _ _)).trans ?_
  exact (congrArg₂ lift (SSet.const_comp _ _) (SSet.const_comp _ _)).trans
    (Category.id_comp _).symm

/-- The paths of the degenerate images, to the last objects. -/
theorem endsPath_ev_one (k : (Fin n → SimplexCategory)ᵒᵖ) :
    𝟙 _ ≫ (lift (M.objPoint x') (M.objPoint y')).app k =
      (pathSpace.ofHom (endsPath εx εy) ≫ (ihom Δ[1]).map (endsMap k)) ≫ pathSpace.ev _ 1 := by
  rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, pathSpace.ofHom_ev, endsPath, comp_lift]
  have hx := intervalVertex_one_comp_edge εx
  have hy := intervalVertex_one_comp_edge εy
  refine Eq.symm (((congrArg (· ≫ endsMap k) (congrArg₂ lift hx hy)).trans
    (lift_map _ _ _ _)).trans ?_)
  exact (congrArg₂ lift (SSet.const_comp _ _) (SSet.const_comp _ _)).trans
    (Category.id_comp _).symm

/-- **A cell with degenerate ends as an arrow.** Paths of the two objects serve as its paths at
the ends. -/
def degenerateLift {a : ((M.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌} (h : HasDegenerateEnds x y k a) :
    ((M.homSpace x' y').obj k) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (𝟙 Δ[0])
    (pathSpace.ofHom (endsPath εx εy) ≫ (ihom Δ[1]).map (endsMap k))
    (h.trans (endsPath_ev_zero εx εy k).symm) (endsPath_ev_one εx εy k))

/-- It forgets to the given cell. -/
theorem fst_degenerateLift {a : ((M.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌}
    (h : HasDegenerateEnds x y k a) :
    ((hoPullbackFunctor.fst _ _).app k).app (op ⦋0⦌) (degenerateLift εx εy h) = a := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  exact (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const a)

/-- The pairs of objects are read naturally. -/
theorem endsMap_comp (φ : k ⟶ k') :
    endsMap (M := M) k ≫ (M.curry.obj (op ⦋0⦌) ⊗ M.curry.obj (op ⦋0⦌)).map φ = endsMap k' := by
  have h : M.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op ≫
      (M.curry.obj (op ⦋0⦌)).map φ = M.map (toZero ((consFunctor n).obj (⦋0⦌, k'.unop))).op :=
    (M.map_comp _ _).symm.trans (congrArg M.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
  exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) h h)

/-- **It is natural.** -/
theorem map_degenerateLift {a : ((M.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌}
    (h : HasDegenerateEnds x y k a) (φ : k ⟶ k')
    {a' : ((M.curry.obj (op ⦋1⦌)).obj k') _⦋0⦌} (h' : HasDegenerateEnds x y k' a')
    (e : ((M.curry.obj (op ⦋1⦌)).map φ).app (op ⦋0⦌) a = a') :
    ((M.homSpace x' y').map φ).app (op ⦋0⦌) (degenerateLift εx εy h) =
      degenerateLift εx εy h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [homSpace, hoPullbackFunctor]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.map_fst, ← Category.assoc]
    refine (congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _)).trans
      (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm)
    exact (SSet.const_comp _ _).trans (congrArg SSet.const e)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, hoPullback.map_path, ← Category.assoc]
    refine (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans
      (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map (endsMap_comp φ))))

/-- A cell with degenerate ends has faces with degenerate ends. -/
theorem HasDegenerateEnds.map {a : ((M.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌}
    (h : HasDegenerateEnds x y k a) (φ : k ⟶ k') :
    HasDegenerateEnds x y k' (((M.curry.obj (op ⦋1⦌)).map φ).app (op ⦋0⦌) a) := by
  rw [HasDegenerateEnds, ← SSet.const_comp, Category.assoc, NatTrans.naturality, ← Category.assoc,
    h, Category.assoc, ← NatTrans.naturality, ← Category.assoc]
  rfl

end FusionFieldTheory.Extension
