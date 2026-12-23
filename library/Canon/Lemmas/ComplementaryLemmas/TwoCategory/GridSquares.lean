import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquaresHomotopy

/-!
# Commutative squares

A monotone map `f` from the grid with rows `0, …, m` and columns `0, …, n` to `{0, …, k}` and a
string `x` of `k` composable 1-morphisms of `S` give a square in `S` with identities as 2-morphisms.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

variable {m n k p : SimplexCategory}

/-- The string in `{0, …, k}` of a string in the grid. -/
def gridIndex (f : Fin (m.len + 1) × Fin (n.len + 1) →o Fin (k.len + 1)) (r : p ⟶ m) (c : p ⟶ n) :
    p ⟶ k :=
  SimplexCategory.Hom.mk ⟨fun a => f (r.toOrderHom a, c.toOrderHom a),
    fun _ _ h => f.monotone ⟨r.toOrderHom.monotone h, c.toOrderHom.monotone h⟩⟩

variable (S : SimplicialObject SSet.{u})
  (f : Fin (m.len + 1) × Fin (n.len + 1) →o Fin (k.len + 1)) (x : (S.obj (op k)) _⦋0⦌)

/-- The functor `[m] ⊛ [n] ⟶ [k] ⟶ S`. -/
def gridMap : gray.obj (m, n) ⟶ S where
  app p :=
    { app q := TypeCat.ofHom fun s => (S.obj p).map (SimplexCategory.const q.unop ⦋0⦌ 0).op
        ((S.map (gridIndex f s.down.row s.down.col).op).app (op ⦋0⦌) x)
      naturality q q' θ := by
        ext s
        exact ConcreteCategory.congr_hom ((S.obj p).map_comp
          (SimplexCategory.const q.unop ⦋0⦌ 0).op θ) _ }
  naturality p p' θ := by
    ext q s
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (S.map_comp (gridIndex f s.down.row s.down.col).op θ) (op ⦋0⦌)) x
    exact (congrArg ((S.obj p').map (SimplexCategory.const q.unop ⦋0⦌ 0).op) h).trans
      (NatTrans.naturality_apply (S.map θ) (SimplexCategory.const q.unop ⦋0⦌ 0).op _).symm

theorem vertex_mem_isoCore {X : SSet.{u}} (v : X _⦋0⦌) : v ∈ X.isoCore.obj (op ⦋0⦌) := fun _ =>
  ⟨trivial, ⟨(SSet.Edge.InvStruct.invStructId v).ofEq (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => X.map g.op v)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))))⟩⟩

/-- The square of a string of 1-morphisms and a monotone map from the grid. -/
noncomputable def gridSquare : ((squares.obj S).obj (op m, op n)) _⦋0⦌ :=
  ⟨(Enriched.FunctorCategory.homEquiv SSet.{u} (gridMap S f x)).app (op ⦋0⦌) PUnit.unit,
    vertex_mem_isoCore _⟩

/-- Its values on strings of 1-morphisms. -/
theorem squareValue_gridSquare (s : GraySimplex m n p ⦋0⦌) :
    (squareValue S s).app (op ⦋0⦌) (gridSquare S f x) =
      (S.map (gridIndex f s.row s.col).op).app (op ⦋0⦌) x := by
  have h : Enriched.FunctorCategory.homEquiv SSet.{u} (gridMap S f x) ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m, n)) S (op p) =
        eHomEquiv SSet.{u} ((gridMap S f x).app (op p)) :=
    Enriched.FunctorCategory.homEquiv_apply_π SSet.{u} (gridMap S f x) (op p)
  have h' := congrArg (fun φ => (φ ≫ SSet.evalAt (K := (gray.obj (m, n)).obj (op p)) (S.obj (op p))
    ⟨s⟩).app (op ⦋0⦌) PUnit.unit) h
  refine h'.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app (curry_evalAt
    ((ρ_ ((gray.obj (m, n)).obj (op p))).hom ≫ (gridMap S f x).app (op p)) ⟨s⟩) (op ⦋0⦌))
      PUnit.unit).trans ?_)
  have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (S.obj (op p)).map g.op
    ((S.map (gridIndex f s.row s.col).op).app (op ⦋0⦌) x)) hc).trans
      (ConcreteCategory.congr_hom ((S.obj (op p)).map_id (op ⦋0⦌)) _)

theorem homEquiv_comp_preInner {A A' : SimplicialObject SSet.{u}} (g : A' ⟶ A) (τ : A ⟶ S) :
    Enriched.FunctorCategory.homEquiv SSet.{u} τ ≫ preInner g S =
      Enriched.FunctorCategory.homEquiv SSet.{u} (g ≫ τ) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u})
    (J := SimplexCategoryᵒᵖ)
  have h := eHomEquiv_comp SSet.{u} g τ
  change eHomEquiv SSet.{u} τ ≫ eHomWhiskerRight SSet.{u} g S = eHomEquiv SSet.{u} (g ≫ τ)
  rw [h, eHomWhiskerRight, tensorHom_def'_assoc]
  exact leftUnitor_inv_naturality_assoc _ _

/-- Commutative squares are natural in the grid. -/
theorem map_gridSquare {m' n' : SimplexCategory} (α : m' ⟶ m) (β : n' ⟶ n) :
    ((squares.obj S).map (X := (op m, op n)) (Y := (op m', op n')) (α.op, β.op)).app (op ⦋0⦌)
        (gridSquare S f x) =
      gridSquare S (f.comp (α.toOrderHom.prodMap β.toOrderHom)) x := by
  have h : gray.map (X := (m', n')) (Y := (m, n)) (α, β) ≫ gridMap S f x =
      gridMap S (f.comp (α.toOrderHom.prodMap β.toOrderHom)) x := by
    ext p q s
    rfl
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) PUnit.unit) ((homEquiv_comp_preInner S
    (gray.map (X := (m', n')) (Y := (m, n)) (α, β)) (gridMap S f x)).trans
      (congrArg (Enriched.FunctorCategory.homEquiv SSet.{u}) h))
  exact Subtype.ext h₁

end ComplementaryLemmas.TwoCategory
