import Canon.CobordismGeneral.Values.Proofs.Exchange.Chain

/-!
# Points of fibres over chains

A point of a level with paths from its vertices to the degenerate points on the objects of a
sequence is a point of the fibre over the sequence.  This commutes with maps of sequences and
with the operators of the other two directions.

## Main definitions and results

* `CobordismGeneral.Exchange.VertexPaths`, `VertexPaths.point`: points by paths.
* `CobordismGeneral.Exchange.VertexPaths.map_point`, `VertexPaths.level_point`,
  `VertexPaths.last_point`: naturality.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace CobordismGeneral.Exchange

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))}

/-- The degenerate point on an object at a level. -/
abbrev objectValue (x : Objects W) (p q : SimplexCategoryᵒᵖ) :
    Δ[0] ⟶ ((W _⦋0⦌).obj p).obj q :=
  ((pointRows x).app p).app q

/-- The value at a vertex of the first direction. -/
abbrev vertexValue {a : SimplexCategoryᵒᵖ} (v : Fin (a.unop.len + 1)) (p q : SimplexCategoryᵒᵖ) :
    ((W.obj a).obj p).obj q ⟶ ((W _⦋0⦌).obj p).obj q :=
  ((W.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app p).app q

/-- The degenerate points of the objects of a sequence are those at the vertices. -/
theorem pointRows_chainPoint_π (c : ChainShape (Objects W)) (p q : SimplexCategoryᵒᵖ)
    (v : Fin (c.len + 1)) :
    ((pointRows (chainPoint c)).app p).app q ≫ vertexPower.π (op ⦋c.len⦌) _ v =
      objectValue (c.mark v) p q := by
  let π : objectPower W (op ⦋c.len⦌) ⟶ W _⦋0⦌ :=
    { app := fun p =>
        { app := fun q => vertexPower.π (op ⦋c.len⦌) (((W _⦋0⦌).obj p).obj q) v
          naturality := fun _ _ ψ => vertexPower.map_π _ _ }
      naturality := fun _ _ φ => NatTrans.ext (funext fun _ => vertexPower.map_π _ _) }
  have h : pointRows (chainPoint c) ≫ π = pointRows (c.mark v) := by
    refine terminalRows_hom_ext ?_
    rw [mapPoint_pointRows]
    exact congrArg (mapPoint π) (mapPoint_pointRows (chainPoint c))
  exact congrArg (fun t => (t.app p).app q) h

/-- Paths from the vertices of a point of a level to the objects of a sequence. -/
@[ext]
structure VertexPaths (c : ChainShape (Objects W)) {p q : SimplexCategoryᵒᵖ}
    (z : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q) where
  /-- The path at a vertex. -/
  path : Fin (c.len + 1) → (Δ[1] ⟶ ((W _⦋0⦌).obj p).obj q)
  start : ∀ v, intervalVertex 0 ≫ path v = z ≫ vertexValue (a := op ⦋c.len⦌) v p q
  finish : ∀ v, intervalVertex 1 ≫ path v = objectValue (c.mark v) p q

namespace VertexPaths

variable {c d : ChainShape (Objects W)} {p p' q q' : SimplexCategoryᵒᵖ}
  {z : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q} (P : VertexPaths c z)

/-- The point of the fibre of a point of a level and paths at its vertices. -/
def point : Δ[0] ⟶ (((chainFibre W).obj c).obj p).obj q :=
  hoPullback.mk z (𝟙 Δ[0]) (pathSpace.ofHom (vertexPower.lift _ P.path))
    (vertexPower.hom_ext fun v => by
      rw [pathSpace.ofHom_ev, Category.assoc, Category.assoc]
      erw [vertexPower.lift_π, vertexPower.lift_π]
      exact (P.start v).symm)
    (vertexPower.hom_ext fun v => by
      rw [pathSpace.ofHom_ev, Category.assoc, Category.assoc, Category.id_comp]
      rw [vertexPower.lift_π]
      exact (pointRows_chainPoint_π c p q v).trans (P.finish v).symm)

/-- The point lies over the point of the level. -/
theorem point_fst : P.point ≫ hoPullback.fst _ _ = z :=
  hoPullback.mk_fst _ _ _ _ _

/-- The paths along a map of sequences. -/
def map (f : c ⟶ d) {z' : Δ[0] ⟶ ((W.obj (op ⦋d.len⦌)).obj p).obj q}
    (hz : z ≫ ((W.map (ChainShape.Hom.index f).op).app p).app q = z') : VertexPaths d z' where
  path v := P.path ((ChainShape.Hom.index f).toOrderHom v)
  start v := by
    rw [P.start, ← hz, Category.assoc]
    refine congrArg (z ≫ ·) ?_
    change _ = _ ≫ ((W.map (SimplexCategory.const ⦋0⦌ ⦋d.len⦌ v).op).app p).app q
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← W.map_comp, ← op_comp,
      SimplexCategory.const_comp]
  finish v := by rw [P.finish, ChainShape.Hom.mark_eq f v]

/-- The point goes to the point of the paths along a map of sequences. -/
theorem map_point (f : c ⟶ d) {z' : Δ[0] ⟶ ((W.obj (op ⦋d.len⦌)).obj p).obj q}
    (hz : z ≫ ((W.map (ChainShape.Hom.index f).op).app p).app q = z') :
    P.point ≫ (((chainFibre W).map f).app p).app q = (P.map f hz).point := by
  have h₁ := congrArg (fun t : W.obj (op ⦋c.len⦌) ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
    (objectLeg_naturality (ChainShape.Hom.index f).op)
  have h₂ := congrArg (fun t : terminalRows ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
    (pointRows_chainPoint f)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (P.point ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) P.point_fst)).trans ?_
    exact hz.trans (P.map f hz).point_fst.symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (P.point ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom
      (vertexPower.hom_ext fun v => ?_))
    rw [Category.assoc]
    erw [vertexPower.lift_π]

/-- The paths under an operator of the middle direction. -/
def level (φ : p ⟶ p') {z' : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p').obj q}
    (hz : z ≫ ((W.obj (op ⦋c.len⦌)).map φ).app q = z') : VertexPaths c z' where
  path v := P.path v ≫ ((W _⦋0⦌).map φ).app q
  start v := by
    rw [← Category.assoc, P.start, ← hz, Category.assoc, Category.assoc]
    exact congrArg (z ≫ ·) (congrArg (fun t => t.app q)
      ((W.map (SimplexCategory.const ⦋0⦌ ⦋c.len⦌ v).op).naturality φ)).symm
  finish v := by
    rw [← Category.assoc, P.finish]
    exact (congrArg (fun t => t.app q) ((pointRows (c.mark v)).naturality φ)).symm.trans
      (Category.id_comp _)

/-- The point goes to the point of the paths under an operator of the middle direction. -/
theorem level_point (φ : p ⟶ p') {z' : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p').obj q}
    (hz : z ≫ ((W.obj (op ⦋c.len⦌)).map φ).app q = z') :
    P.point ≫ (((chainFibre W).obj c).map φ).app q = (P.level φ hz).point := by
  have h₁ := congrArg (fun t => t.app q)
    ((objectLeg W (op ⦋c.len⦌)).naturality φ).symm
  have h₂ := congrArg (fun t => t.app q) ((pointRows (chainPoint c)).naturality φ).symm
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (P.point ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) P.point_fst)).trans ?_
    exact hz.trans (P.level φ hz).point_fst.symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (P.point ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom
      (vertexPower.hom_ext fun v => ?_))
    rw [Category.assoc]
    erw [vertexPower.map_π, vertexPower.lift_π]
    rw [← Category.assoc]
    rw [vertexPower.lift_π]
    rfl

/-- The paths under an operator of the last direction. -/
def last (φ : q ⟶ q') {z' : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q'}
    (hz : z ≫ ((W.obj (op ⦋c.len⦌)).obj p).map φ = z') : VertexPaths c z' where
  path v := P.path v ≫ ((W _⦋0⦌).obj p).map φ
  start v := by
    rw [← Category.assoc, P.start, ← hz, Category.assoc, Category.assoc]
    exact congrArg (z ≫ ·)
      (((W.map (SimplexCategory.const ⦋0⦌ ⦋c.len⦌ v).op).app p).naturality φ).symm
  finish v := by
    rw [← Category.assoc, P.finish]
    exact (((pointRows (c.mark v)).app p).naturality φ).symm.trans (Category.id_comp _)

/-- The point goes to the point of the paths under an operator of the last direction. -/
theorem last_point (φ : q ⟶ q') {z' : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q'}
    (hz : z ≫ ((W.obj (op ⦋c.len⦌)).obj p).map φ = z') :
    P.point ≫ (((chainFibre W).obj c).obj p).map φ = (P.last φ hz).point := by
  have h₁ := (((objectLeg W (op ⦋c.len⦌)).app p).naturality φ).symm
  have h₂ := (((pointRows (chainPoint c)).app p).naturality φ).symm
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (P.point ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) P.point_fst)).trans ?_
    exact hz.trans (P.last φ hz).point_fst.symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (P.point ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom
      (vertexPower.hom_ext fun v => ?_))
    rw [Category.assoc]
    erw [vertexPower.map_π, vertexPower.lift_π]
    rw [← Category.assoc]
    rw [vertexPower.lift_π]
    rfl

end VertexPaths

end CobordismGeneral.Exchange
