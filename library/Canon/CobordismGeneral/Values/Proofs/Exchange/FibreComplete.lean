import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Exchange.Chain
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# The fibres over chains in a complete threefold Segal space

A threefold Segal space read with its first direction as parameter is a trisimplicial Segal space.
When it is complete in the last direction the fibres over chains of objects have complete rows,
and when it is globular their row at a point is essentially constant: over an edge they are the
complete 2-fold Segal spaces of morphisms between two objects. A point of a level whose vertices
are the degenerate ones on the objects of a chain is a point of the fibre, by constant paths.

## Main definitions and results

* `CobordismGeneral.Exchange.tripleCells`: the trisimplicial space, `isTripleSegal_tripleCells`.
* `CobordismGeneral.Exchange.isCompleteSegalSpace_chainFibre_row`
* `CobordismGeneral.Exchange.isWeakEquivalence_chainFibre_map_zero`
* `CobordismGeneral.Exchange.strictPoint`: points by constant paths, with `strictPoint_map`.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace CobordismGeneral.Exchange

/-- A threefold space with its first direction as parameter: the trisimplicial space. -/
abbrev tripleCells (X : NUpleSimplicialSpace.{w} 3) :
    SimplicialObject (SimplicialObject (SimplicialObject SSet.{w})) :=
  DualPart.cellsAt 2 0 X

/-- A threefold Segal space is Segal in its three directions. -/
theorem isTripleSegal_tripleCells {X : NUpleSimplicialSpace.{w} 3} (hX : IsNUpleSegal X) :
    IsTripleSegal (tripleCells X) where
  row := DualPart.isSegalSpace_cellsAt_row (by omega) (by omega) hX
  column := DualPart.isSegalSpace_cellsAt_column (by omega) (by omega) hX
  depth := DualPart.isSegalSpace_cellsAt (0 : Fin 3) hX

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))}

/-- The rows of the fibres over chains are complete when those of the space are. -/
theorem isCompleteSegalSpace_chainFibre_row
    (hc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a)) (c : ChainShape (Objects W))
    (p : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace (((chainFibre W).obj c).obj p) :=
  isCompleteSegalSpace_hoPullbackFunctor ((objectLeg W (op ⦋c.len⦌)).app p)
    ((pointRows (chainPoint c)).app p) (hc _ p)
    (isCompleteSegalSpace_comp_vertexPower_obj (hc _ p) (op ⦋c.len⦌))
    ((isCompleteSegalSpace_const_iff Δ[0]).2 kanComplex_stdSimplex_zero)

/-- The row at a point of a fibre is essentially constant when those of the space and of its
objects are. -/
theorem isWeakEquivalence_chainFibre_map_zero (hW : IsTripleSegal W)
    (c : ChainShape (Objects W))
    (hc : ∀ {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
      IsWeakEquivalence (((W.obj (op ⦋c.len⦌)) _⦋0⦌).map ψ))
    (h0 : ∀ {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
      IsWeakEquivalence (((W _⦋0⦌) _⦋0⦌).map ψ))
    {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q') :
    IsWeakEquivalence ((((chainFibre W).obj c) _⦋0⦌).map ψ) := by
  have hA : ∀ r, SSet.KanComplex (((W.obj (op ⦋c.len⦌)) _⦋0⦌).obj r) :=
    fun r => (hW.row _ _).kanComplex_obj r
  have hB : ∀ r, SSet.KanComplex (((W _⦋0⦌) _⦋0⦌).obj r) :=
    fun r => (hW.row _ _).kanComplex_obj r
  have : ∀ r, SSet.KanComplex ((vertexPower.obj (op ⦋c.len⦌)).obj (((W _⦋0⦌) _⦋0⦌).obj r)) :=
    fun r => kanComplex_vertexPower _ _
  have : SSet.KanComplex (Δ[0] : SSet.{w}) := kanComplex_stdSimplex_zero
  have : ∀ r, SSet.KanComplex ((terminalRows.{w} _⦋0⦌).obj r) := fun r => kanComplex_stdSimplex_zero
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hc ψ)
    (isWeakEquivalence_id _) ((h0 ψ).vertexPower_map _)
    (((objectLeg W (op ⦋c.len⦌)).app (op ⦋0⦌)).naturality ψ).symm
    (((pointRows (chainPoint c)).app (op ⦋0⦌)).naturality ψ).symm

section Target

variable {X : NUpleSimplicialSpace.{w} 3}

/-- The fibres over chains of a threefold Segal space are essentially constant at a point. -/
theorem isWeakEquivalence_tripleCells_map_zero (hX : IsNFoldSegal X)
    (c : ChainShape (Objects (tripleCells X))) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q') :
    IsWeakEquivalence ((((chainFibre (tripleCells X)).obj c) _⦋0⦌).map ψ) := by
  have key : ∀ (a : SimplexCategoryᵒᵖ) {r r' : SimplexCategoryᵒᵖ} (φ : r ⟶ r'),
      IsWeakEquivalence (((((tripleCells X).obj a) _⦋0⦌)).map φ) := fun a r r' φ => by
    refine DualPart.isWeakEquivalence_map_of_globular (hX.2 (1 : Fin 3)) _ (fun m hm => ?_) ?_ ?_
    · obtain rfl : m = 0 := Fin.ext (by have := Fin.lt_def.1 hm; simp at this; omega)
      exact inferInstanceAs (IsIso (𝟙 a.unop))
    · rfl
    · rfl
  exact isWeakEquivalence_chainFibre_map_zero (isTripleSegal_tripleCells hX.1) c (key _) (key _) ψ

end Target

section Strict

variable {c d : ChainShape (Objects W)} {p q : SimplexCategoryᵒᵖ}

/-- A point of a level has the degenerate vertices on the objects of a sequence. -/
def HasVertices (c : ChainShape (Objects W))
    (z : (((W.obj (op ⦋c.len⦌)).obj p).obj q) _⦋0⦌) : Prop :=
  (((objectLeg W (op ⦋c.len⦌)).app p).app q).app (op ⦋0⦌) z =
    (((pointRows (chainPoint c)).app p).app q).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))

/-- The maps from a point with the vertices of a sequence agree. -/
theorem HasVertices.comm {z : (((W.obj (op ⦋c.len⦌)).obj p).obj q) _⦋0⦌} (h : HasVertices c z) :
    (SSet.yonedaEquiv.symm z : Δ[0] ⟶ _) ≫ ((objectLeg W (op ⦋c.len⦌)).app p).app q =
      𝟙 Δ[0] ≫ ((pointRows (chainPoint c)).app p).app q :=
  SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact h)

/-- The point of the fibre of a point with the vertices of a sequence, by constant paths. -/
def strictPoint (z : (((W.obj (op ⦋c.len⦌)).obj p).obj q) _⦋0⦌) (h : HasVertices c z) :
    ((((chainFibre W).obj c).obj p).obj q) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift h.comm)

/-- Images of points with given vertices have the vertices of the restriction. -/
theorem HasVertices.map {z : (((W.obj (op ⦋c.len⦌)).obj p).obj q) _⦋0⦌} (h : HasVertices c z)
    (f : c ⟶ d) :
    HasVertices d ((((W.map f.index.op).app p).app q).app (op ⦋0⦌) z) := by
  have e₁ := congrArg (fun t : W.obj (op ⦋c.len⦌) ⟶ objectPower W (op ⦋d.len⦌) =>
    (t.app p).app q) (objectLeg_naturality f.index.op)
  have e₂ := congrArg (fun t : terminalRows ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
    (pointRows_chainPoint f)
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) z).symm.trans ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋0⦌)) _)
  exact congrArg (((objectPowerMap W f.index.op).app p).app q |>.app (op ⦋0⦌)) h

/-- The strict point goes to the strict point of the image. -/
theorem strictPoint_map (z : (((W.obj (op ⦋c.len⦌)).obj p).obj q) _⦋0⦌) (h : HasVertices c z)
    (f : c ⟶ d) :
    ((((chainFibre W).map f).app p).app q).app (op ⦋0⦌) (strictPoint z h) =
      strictPoint ((((W.map f.index.op).app p).app q).app (op ⦋0⦌) z) (h.map f) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.lift_map h.comm _ _ _
    (congrArg (fun t : W.obj (op ⦋c.len⦌) ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
      (objectLeg_naturality f.index.op))
    (congrArg (fun t : terminalRows ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
      (pointRows_chainPoint f))).trans (hoPullback.lift_congr _ ?_ ?_)
  · exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  · exact Category.comp_id _

end Strict

end CobordismGeneral.Exchange
