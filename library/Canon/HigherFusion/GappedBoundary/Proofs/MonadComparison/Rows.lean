import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.VertexPowerSegal

/-!
# The vertices in a direction

A simplex has its vertices in one direction: a simplex at the index with `0` there for every
vertex of its entry. Relative to the vertices in two directions, one after the other, the simplices
between two given ones have no loops coming from the objects.

## Main definitions

* `HigherFusion.monadRowDiagram i X`, `HigherFusion.rowsMap i X`: the vertices in a direction.

## Main results

* `HigherFusion.isIso_rowsMap_app`
* `HigherFusion.comp_rowsMap_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {n : ℕ} (i : Fin n)

/-- A multi-index with the entry in the direction replaced by `0`. -/
def rowIndex : (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun l => if l = i then (Functor.const _).obj ⦋0⦌ else Pi.eval _ l

theorem rowIndex_obj_self (k : Fin n → SimplexCategory) : (rowIndex i).obj k i = ⦋0⦌ :=
  congrArg (fun F : (Fin n → SimplexCategory) ⥤ SimplexCategory => F.obj k) (if_pos rfl)

theorem rowIndex_obj_of_ne {l : Fin n} (h : l ≠ i) (k : Fin n → SimplexCategory) :
    (rowIndex i).obj k l = k l :=
  congrArg (fun F : (Fin n → SimplexCategory) ⥤ SimplexCategory => F.obj k) (if_neg h)

/-- A vertex of the entry in the direction. -/
def rowVertex (k : Fin n → SimplexCategory) (v : Fin ((k i).len + 1)) :
    (rowIndex i).obj k ⟶ k :=
  fun l => if h : l = i then
      eqToHom ((congrArg _ h).trans (rowIndex_obj_self i k)) ≫
        SimplexCategory.const ⦋0⦌ (k i) v ≫ eqToHom (congrArg k h.symm)
    else eqToHom (rowIndex_obj_of_ne i h k)

theorem rowVertex_comp {k k' : Fin n → SimplexCategory} (u : k' ⟶ k)
    (v : Fin ((k' i).len + 1)) :
    rowVertex i k' v ≫ u = (rowIndex i).map u ≫ rowVertex i k ((u i).toOrderHom v) := by
  funext l
  change dite _ _ _ ≫ u l = _ ≫ dite _ _ _
  by_cases h : l = i
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc, SimplexCategory.const_comp]
    rw [← Category.assoc ((rowIndex l).map u l)]
    congr 1
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  · rw [dif_neg h, dif_neg h]
    have e : (rowIndex i).map u l = _ :=
      Functor.congr_hom (if_neg h : (if l = i then (Functor.const (Fin n → SimplexCategory)).obj
        ⦋0⦌ else Pi.eval _ l) = Pi.eval _ l) u
    rw [e]
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl

variable (X : NUpleSimplicialSpace.{u} n)

/-- The vertices in a direction: at a multi-index, a simplex at the multi-index with `0` there
for every vertex of its entry. -/
def monadRowDiagram : NUpleSimplicialSpace.{u} n :=
  Functor.prod' (Pi.eval _ i).op ((rowIndex i).op ⋙ X) ⋙ Functor.uncurry.obj vertexPower

/-- The vertices of a simplex in a direction. -/
def rowsMap : X ⟶ monadRowDiagram i X where
  app k := vertexPower.lift (op (k.unop i)) fun v => X.map (rowVertex i k.unop v).op
  naturality k k' u := vertexPower.hom_ext (a := op (k'.unop i)) fun v => by
    change X.map u ≫ X.map (rowVertex i k'.unop v).op =
      X.map (rowVertex i k.unop ((u.unop i).toOrderHom v)).op ≫ X.map ((rowIndex i).map u.unop).op
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← rowVertex_comp]
    rfl

variable {X}

/-- The vertices of a map. -/
def rowDiagramMap {Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    monadRowDiagram i X ⟶ monadRowDiagram i Y where
  app k := (vertexPower.obj (op (k.unop i))).map (f.app ((rowIndex i).op.obj k))
  naturality k k' u := vertexPower.hom_ext (a := op (k'.unop i)) fun v =>
    congrArg (vertexPower.π (op (k.unop i)) _ ((u.unop i).toOrderHom v) ≫ ·)
      (f.naturality ((rowIndex i).op.map u))

/-- Taking vertices is natural. -/
theorem rowsMap_naturality {Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    rowsMap i X ≫ rowDiagramMap i f = f ≫ rowsMap i Y :=
  NatTrans.ext (funext fun k => vertexPower.hom_ext (a := op (k.unop i)) fun v =>
    f.naturality (rowVertex i k.unop v).op)

theorem kanComplex_rowDiagram (hX : ∀ k, SSet.KanComplex (X.obj k))
    (k : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((monadRowDiagram i X).obj k) :=
  @kanComplex_vertexPower _ _ (hX ((rowIndex i).op.obj k))

/-- With a single vertex in the direction, taking the vertices is invertible. -/
theorem isIso_rowsMap_app {k : (Fin n → SimplexCategory)ᵒᵖ} (hk : k.unop i = ⦋0⦌) :
    IsIso ((rowsMap i X).app k) := by
  have hU : ∀ v w : Fin ((k.unop i).len + 1), v = w := by
    rw [hk]
    exact fun v w => Subsingleton.elim (α := Fin 1) v w
  let v₀ : Fin ((k.unop i).len + 1) := 0
  have : ∀ l, IsIso (rowVertex i k.unop v₀ l) := fun l => by
    change IsIso (dite _ _ _)
    split
    · have : IsIso (SimplexCategory.const ⦋0⦌ (k.unop i) v₀) := by
        revert v₀
        rw [hk]
        intro v₀
        rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ v₀) (𝟙 _)]
        infer_instance
      infer_instance
    · infer_instance
  have : IsIso (rowVertex i k.unop v₀) := (CategoryTheory.isIso_pi_iff _).2 this
  refine ⟨vertexPower.π (op (k.unop i)) _ v₀ ≫ X.map (inv (rowVertex i k.unop v₀)).op, ?_, ?_⟩
  · refine (X.map_comp _ _).symm.trans
      ((congrArg X.map (Quiver.Hom.unop_inj (IsIso.inv_hom_id _))).trans (X.map_id _))
  · refine vertexPower.hom_ext fun v => ?_
    obtain rfl := hU v v₀
    refine (Category.assoc _ _ _).trans ((congrArg (vertexPower.π (op (k.unop i)) _ v₀ ≫ ·)
      ((X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj
        (IsIso.hom_inv_id (rowVertex i k.unop v₀)))).trans (X.map_id _)))).trans ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Two maps that agree where the entry in the direction is `0` have the same vertices. -/
theorem comp_rowsMap_eq {F : NUpleSimplicialSpace.{u} n} (f g : F ⟶ X)
    (h : ∀ k, k.unop i = ⦋0⦌ → f.app k = g.app k) : f ≫ rowsMap i X = g ≫ rowsMap i X :=
  NatTrans.ext (funext fun k => vertexPower.hom_ext (a := op (k.unop i)) fun v => by
    refine (f.naturality (rowVertex i k.unop v).op).symm.trans (Eq.trans ?_
      (g.naturality (rowVertex i k.unop v).op))
    rw [h _ (rowIndex_obj_self i k.unop)])

end HigherFusion
