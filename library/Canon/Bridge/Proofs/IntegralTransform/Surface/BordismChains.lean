import Canon.Bridge.Proofs.IntegralTransform.Surface.DiagonalBordisms
import Canon.Lemmas.IntegralTransform.Surface.Chains
import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Elements

/-!
# Chains of simplices of the diagonal bordisms

A simplex of the diagonal simplicial set of the bordisms of surfaces and a chain of operators
out of its dimension give a chain of simplices of bordisms: the simplices pulled back along the
operators.  It depends only on the pulled back simplices, so a chain in the category of simplices
of the diagonal bordisms gives one compatibly with every operator on the chain.

## Main definitions

* `DerivedGeometry.SurfaceTFT.cellVertices`, `DerivedGeometry.SurfaceTFT.cellChain`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The simplices of the diagonal bordisms at a dimension. -/
abbrev DiagonalCell (d : SimplexCategoryᵒᵖ) : Type (u + 2) :=
  FirstVertexCell (gammaDiagonalDiagram (bordisms.{u} E)) d

/-- The underlying tuple of embedded bordisms of a diagonal element. -/
def cellTuple {d : SimplexCategoryᵒᵖ} {a : FinPtd.{u + 2}}
    (z : ((gammaDiagonalDiagram (bordisms.{u} E)).obj a).obj d) :
    StablePBordTuple (1 + 1) 1 a.card (fun _ => d.unop.len) d.unop.len :=
  StableStrTuple.forget (ULift.down z)

/-- Pulling back and pushing forward a diagonal element acts so on its tuple. -/
theorem cellTuple_map {d d' : SimplexCategoryᵒᵖ} {a a' : FinPtd.{u + 2}} (g : a ⟶ a')
    (θ : d ⟶ d') (z : ((gammaDiagonalDiagram (bordisms.{u} E)).obj a).obj d) :
    cellTuple E (((gammaDiagonalDiagram (bordisms.{u} E)).map g).app d'
        (((gammaDiagonalDiagram (bordisms.{u} E)).obj a).map θ z)) =
      (((cellTuple E z).reindex fun _ => θ.unop.toOrderHom).spatial θ.unop.toOrderHom).gamma
        (pointedFun g) := by
  obtain ⟨z⟩ := z
  refine (StableStrTuple.forget_gamma _ _).trans (congrArg (StablePBordTuple.gamma _) ?_)
  exact (StableStrTuple.forget_spatial _ _).trans
    (congrArg (StablePBordTuple.spatial _) (StableStrTuple.forget_reindex _ _))

variable {E} {N : ℕ} {d : SimplexCategoryᵒᵖ} (x : DiagonalCell.{u} E d)
  {cells : Fin (N + 1) ⥤ SimplexCategoryᵒᵖ} (ψ : (Functor.const _).obj d ⟶ cells)

/-- The first vertices of the pulled back simplices, in the given one. -/
def firstVertices : Fin (N + 1) →o Fin (d.unop.len + 1) where
  toFun i := (ψ.app i).unop.toOrderHom 0
  monotone' i j h := by
    have e : ψ.app j = ψ.app i ≫ cells.map (homOfLE h) :=
      (Category.id_comp _).symm.trans (ψ.naturality (homOfLE h))
    show (ψ.app i).unop.toOrderHom 0 ≤ (ψ.app j).unop.toOrderHom 0
    rw [e]
    exact (ψ.app i).unop.toOrderHom.monotone (Fin.zero_le _)

/-- The pointed sets of the pulled back simplices. -/
abbrev cellVertices : Fin (N + 1) ⥤ FinPtd.{u + 2} :=
  (firstVertices ψ).monotone.functor ⋙ x.1

/-- **The chain of the simplices pulled back along a chain of operators.** -/
def cellChain : BordChain (1 + 1) (cellVertices x ψ) where
  cells := cells
  tuple i := cellTuple E (x.map (ψ.app i)).2
  compat {i j} h := by
    refine Eq.trans ?_ (cellTuple_map E ((cellVertices x ψ).map (homOfLE h))
      (cells.map (homOfLE h)) (x.map (ψ.app i)).2)
    refine congrArg (cellTuple E) (Eq.symm ?_)
    refine (push_map_push _ _ _ (x.1.map (homOfLE (Fin.zero_le _))) ?_ _ _).trans ?_
    · exact (x.1.map_comp _ _).symm.trans (congrArg x.1.map (Subsingleton.elim _ _))
    · refine congrArg (((gammaDiagonalDiagram (bordisms.{u} E)).map _).app _) ?_
      refine (Functor.map_comp_apply _ _ _ _).symm.trans ?_
      exact congrArg (fun φ => ((gammaDiagonalDiagram (bordisms.{u} E)).obj (x.1.obj 0)).map φ x.2)
        ((ψ.naturality (homOfLE h)).symm.trans (Category.id_comp _))

/-- Chains of bordisms with the same operators and simplices agree. -/
theorem bordChain_ext {n M : ℕ} {V : Fin (M + 1) ⥤ FinPtd.{u + 2}} {cells}
    {t t' : ∀ i, StablePBordTuple n 1 (V.obj i).card _ _} {h h'} (e : t = t') :
    (⟨cells, t, h⟩ : BordChain n V) = ⟨cells, t', h'⟩ := by
  subst e
  rfl

/-- **The chain depends only on the pulled back simplices.** -/
theorem cellChain_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (ψ' : (Functor.const _).obj d' ⟶ cells) :
    cellChain (x.map θ) ψ' = cellChain x ((Functor.const _).map θ ≫ ψ') :=
  bordChain_ext (funext fun i =>
    congr_arg_heq (fun z : DiagonalCell.{u} E (cells.obj i) => cellTuple E z.2)
      (FirstVertexCell.map_comp _ θ (ψ'.app i) x).symm |> eq_of_heq)

/-- Selected operators give the selected chain. -/
theorem cellChain_select {M : ℕ} (h : Fin (M + 1) →o Fin (N + 1)) :
    cellChain x (cells := h.monotone.functor ⋙ cells)
        ((Functor.whiskerLeft h.monotone.functor ψ :)) = (cellChain x ψ).select h :=
  rfl

end DerivedGeometry.SurfaceTFT
