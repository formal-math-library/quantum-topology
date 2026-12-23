import Canon.HigherFusion.Condensation.Proofs.Fibration.Slice
import Canon.HigherFusion.Condensation.Proofs.Presheaves.Enrichment

/-!
# Simplices with a constant last vertex and their degenerate extension to slices

A simplex of `B` whose faces landing on its last vertex in the first index are degenerate at an
object `y` extends to the slice over `y` by repeating the last vertex. Its projection is the
simplex itself, and the extension commutes with the operators preserving the last vertex and with
maps of bases.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ}

/-- A map of multi-indices given in the first index and in the later ones. -/
def indexHom {K K' : MultiSimplex (n + 1)} (g : K 0 ⟶ K' 0)
    (h : ∀ j : Fin n, K j.succ ⟶ K' j.succ) : K ⟶ K' :=
  Fin.cases g h

/-- A map of multi-indices which keeps the last vertex of the first index. -/
def PreservesTop {K K' : MultiSimplex (n + 1)} (g : K ⟶ K') : Prop :=
  (g 0).toOrderHom (Fin.last (K 0).len) = Fin.last (K' 0).len

/-- A map of multi-indices whose values in the first index are all the last vertex. -/
def IsOnTop {K c : MultiSimplex (n + 1)} (g : c ⟶ K) : Prop :=
  ∀ i, (g 0).toOrderHom i = Fin.last (K 0).len

/-- An operator on top stays on top after an operator that preserves the top. -/
theorem IsOnTop.comp {K K' c : MultiSimplex (n + 1)} {g : c ⟶ K} (hg : IsOnTop g) {h : K ⟶ K'}
    (hh : PreservesTop h) : IsOnTop (g ≫ h) := fun i => by
  change (h 0).toOrderHom ((g 0).toOrderHom i) = _
  rw [hg i]
  exact hh

/-- The collapse of the new last vertex onto the old one. -/
def collapseTop (K : MultiSimplex (n + 1)) : shiftFirst.obj K ⟶ K :=
  Fin.cases (extendTop OrderHom.id) fun j => 𝟙 (K j.succ)

/-- The collapse of the top preserves the top. -/
theorem preservesTop_collapseTop (K : MultiSimplex (n + 1)) : PreservesTop (collapseTop K) :=
  extendTop_last _

/-- The collapse of the top is a retraction of the front. -/
theorem frontFirst_collapseTop (K : MultiSimplex (n + 1)) :
    frontFirst K ≫ collapseTop K = 𝟙 K := by
  funext j
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      extendTop_castSucc OrderHom.id i))
  | succ j => exact Category.id_comp (𝟙 (K j.succ))

/-- The collapse of the top is natural in operators that preserve the top. -/
theorem collapseTop_naturality {K K' : MultiSimplex (n + 1)} {h : K ⟶ K'} (hh : PreservesTop h) :
    shiftFirst.map h ≫ collapseTop K' = collapseTop K ≫ h := by
  funext j
  induction j using Fin.cases with
  | zero =>
    refine hom_ext_top ?_ fun i => ?_
    · change (extendTop OrderHom.id).toOrderHom ((shiftTop.map (h 0)).toOrderHom (Fin.last _)) =
        (h 0).toOrderHom ((extendTop OrderHom.id).toOrderHom (Fin.last _))
      exact ((congrArg _ (shiftTop_map_last (h 0))).trans (extendTop_last _)).trans
        (hh.symm.trans (congrArg _ (extendTop_last OrderHom.id)).symm)
    · change (extendTop OrderHom.id).toOrderHom ((shiftTop.map (h 0)).toOrderHom i.castSucc) =
        (h 0).toOrderHom ((extendTop OrderHom.id).toOrderHom i.castSucc)
      exact ((congrArg _ (shiftTop_map_castSucc (h 0) i)).trans (extendTop_castSucc _ _)).trans
        (congrArg (h 0).toOrderHom (extendTop_castSucc OrderHom.id i)).symm
  | succ j => exact (Category.comp_id (h j.succ)).trans (Category.id_comp (h j.succ)).symm

variable (B : MultiSimplicialSpace.{u} (n + 1))

/-- The action of a map of multi-indices on simplices. -/
abbrev act {K K' : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ} (g : K' ⟶ K)
    (u : (B.obj (op K)).obj m) : (B.obj (op K')).obj m :=
  (B.map g.op).app m u

/-- A composite of operators acts by the composite. -/
theorem act_comp {K K' K'' : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ} (g : K' ⟶ K)
    (g' : K'' ⟶ K') (u : (B.obj (op K)).obj m) : act B g' (act B g u) = act B (g' ≫ g) u :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp g.op g'.op) m) u).symm

/-- The identity acts as the identity. -/
theorem act_id {K : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ} (u : (B.obj (op K)).obj m) :
    act B (𝟙 K) u = u :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id (op K)) m) u

/-- The action of the operators commutes with the simplicial operators. -/
theorem act_simplexMap {K K' : MultiSimplex (n + 1)} {m m' : SimplexCategoryᵒᵖ} (g : K' ⟶ K)
    (ψ : m ⟶ m') (u : (B.obj (op K)).obj m) :
    act B g ((B.obj (op K)).map ψ u) = (B.obj (op K')).map ψ (act B g u) :=
  NatTrans.naturality_apply (B.map g.op) ψ u

variable (y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

/-- A simplex whose last vertex in the first index is degenerate at `y`. -/
def TopAt {K : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ} (u : (B.obj (op K)).obj m) : Prop :=
  ∀ (c : MultiSimplex (n + 1)) (g : c ⟶ K), IsOnTop g → act B g u = degenerateAt B y (op c) m

/-- A degenerate simplex has the object on top. -/
theorem topAt_degenerateAt (K : MultiSimplex (n + 1)) (m : SimplexCategoryᵒᵖ) :
    TopAt B y (degenerateAt B y (op K) m) :=
  fun _ g _ => degenerateAt_map B y g.op m

variable {B y}

/-- Operators that preserve the top keep the object on top. -/
theorem TopAt.act {K K' : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ}
    {u : (B.obj (op K)).obj m} (hu : TopAt B y u) {h : K' ⟶ K} (hh : PreservesTop h) :
    TopAt B y (act B h u) := fun c g hg =>
  (act_comp B h g u).trans (hu c _ (hg.comp hh))

/-- Simplicial operators keep the object on top. -/
theorem TopAt.simplexMap {K : MultiSimplex (n + 1)} {m m' : SimplexCategoryᵒᵖ}
    {u : (B.obj (op K)).obj m} (hu : TopAt B y u) (ψ : m ⟶ m') :
    TopAt B y ((B.obj (op K)).map ψ u) := fun c g hg => by
  rw [act_simplexMap, hu c g hg]
  exact degenerateAt_simplexMap B y (op c) ψ

/-- An operator on top sends a simplex with the object on top to a degenerate one. -/
theorem TopAt.act_of_isOnTop {K c : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ}
    {u : (B.obj (op K)).obj m} (hu : TopAt B y u) (g : c ⟶ K) (hg : IsOnTop g) :
    Condensation.act B g u = degenerateAt B y (op c) m :=
  hu c g hg

/-- The extension of a simplex to the slice over its last vertex. -/
def extend {K : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ} (u : (B.obj (op K)).obj m)
    (hu : TopAt B y u) : ((slice B y).obj (op K)).obj m :=
  ⟨Condensation.act B (collapseTop K) u, hu.act (preservesTop_collapseTop K)⟩

/-- The projection of an extension is the simplex. -/
theorem sliceProj_extend {K : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ}
    (u : (B.obj (op K)).obj m) (hu : TopAt B y u) :
    ((sliceProj B y).app (op K)).app m (extend u hu) = u :=
  (act_comp B (collapseTop K) (frontFirst K) u).trans
    ((congrArg (fun g => Condensation.act B g u) (frontFirst_collapseTop K)).trans (act_id B u))

/-- Extensions commute with the operators keeping the last vertex. -/
theorem extend_act {K K' : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ}
    (u : (B.obj (op K)).obj m) (hu : TopAt B y u) {h : K' ⟶ K} (hh : PreservesTop h) :
    extend (Condensation.act B h u) (hu.act hh) =
      ((slice B y).map h.op).app m (extend u hu) := by
  refine Subtype.ext ?_
  refine (act_comp B h (collapseTop K') u).trans ?_
  refine Eq.trans ?_ (act_comp B (collapseTop K) (shiftFirst.map h) u).symm
  exact congrArg (fun g => Condensation.act B g u) (collapseTop_naturality hh).symm

/-- Extensions commute with the simplicial operators. -/
theorem extend_simplexMap {K : MultiSimplex (n + 1)} {m m' : SimplexCategoryᵒᵖ}
    (u : (B.obj (op K)).obj m) (hu : TopAt B y u) (ψ : m ⟶ m') :
    extend ((B.obj (op K)).map ψ u) (hu.simplexMap ψ) =
      ((slice B y).obj (op K)).map ψ (extend u hu) :=
  Subtype.ext (act_simplexMap B (collapseTop K) ψ u)

/-- The extensions of equal simplices are equal. -/
theorem extend_congr {K : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ}
    {u u' : (B.obj (op K)).obj m} (e : u = u') (hu : TopAt B y u) :
    extend u hu = extend u' (e ▸ hu) := by
  subst e
  rfl

end HigherFusion.Condensation
