import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Lift
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PathPins

/-!
# Points of fibres over a path of a level

Two points of a level joined by a path give points of one component of the fibre over a sequence
when, at each vertex, the path, the two paths to the object and a path between their ends over the
object come from one contractible space.
For the values of a theory on members this is the space of the slices at a cut: they may be
interpolated linearly.

## Main definitions

* `CobordismGeneral.Exchange.VertexSquares`, `VertexSquares.path`: paths of fibres by squares.

## Main results

* `CobordismGeneral.Exchange.VertexPaths.π₀_point_eq_of_squares`, `π₀_point_eq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge

noncomputable section

namespace CobordismGeneral.Exchange

/-- Paths of families of maps are equal when their components are. -/
theorem pathSpace_power_hom_ext {a : SimplexCategoryᵒᵖ} {Z T : SSet.{0}}
    {φ ψ : T ⟶ pathSpace ((vertexPower.obj a).obj Z)}
    (h : ∀ v, φ ≫ (ihom Δ[1]).map (vertexPower.π a Z v) =
      ψ ≫ (ihom Δ[1]).map (vertexPower.π a Z v)) : φ = ψ := by
  have h' : φ ≫ vertexPower.ofPathSpace a Z = ψ ≫ vertexPower.ofPathSpace a Z :=
    vertexPower.hom_ext fun v => by
      rw [Category.assoc, Category.assoc, vertexPower.ofPathSpace, vertexPower.lift_π]
      exact h v
  simpa using congrArg (· ≫ vertexPower.toPathSpace a Z) h'

/-- Squares at the vertices of a path of a level, constant at the objects of a sequence. -/
structure VertexSquares {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
    (c : ChainShape (Objects W)) {p q : SimplexCategoryᵒᵖ}
    (Γ : Δ[1] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q) where
  /-- The square at a vertex. -/
  square : Fin (c.len + 1) → (Δ[1] ⟶ pathSpace (((W _⦋0⦌).obj p).obj q))
  square_fst : ∀ v, square v ≫ pathSpace.ev _ 0 = Γ ≫ vertexValue (a := op ⦋c.len⦌) v p q
  square_snd : ∀ v, square v ≫ pathSpace.ev _ 1 =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ objectValue (c.mark v) p q

namespace VertexSquares

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  {c d : ChainShape (Objects W)} {p p' q : SimplexCategoryᵒᵖ}
  {Γ : Δ[1] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q} (Q : VertexSquares c Γ)

/-- The squares as a path of paths at all vertices. -/
abbrev paths : Δ[1] ⟶ pathSpace ((vertexPower.obj (op ⦋c.len⦌)).obj (((W _⦋0⦌).obj p).obj q)) :=
  vertexPower.lift (op ⦋c.len⦌) Q.square ≫ vertexPower.toPathSpace _ _

/-- Its components are the squares. -/
theorem paths_π (v : Fin (c.len + 1)) :
    Q.paths ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋c.len⦌) _ v) = Q.square v := by
  rw [Category.assoc, vertexPower.toPathSpace_map_π]
  exact vertexPower.lift_π _ _

/-- The path of the fibre of a path of a level and squares at its vertices. -/
def path : Δ[1] ⟶ (((chainFibre W).obj c).obj p).obj q :=
  hoPullback.mk Γ (SSet.stdSimplex.isTerminalObj₀.from _) Q.paths
    (vertexPower.hom_ext fun v => by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (Q.paths ≫ ·)
        (pathSpace.map_ev _ 0).symm).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Q.paths_π v))))).symm
      exact ((Category.assoc _ _ _).trans (congrArg (Γ ≫ ·) (vertexPower.lift_π _ _))).trans
        (Q.square_fst v).symm)
    (vertexPower.hom_ext fun v => by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (Q.paths ≫ ·)
        (pathSpace.map_ev _ 1).symm).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Q.paths_π v))))).symm
      exact ((Category.assoc _ _ _).trans (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
        (pointRows_chainPoint_π c p q v))).trans (Q.square_snd v).symm)

/-- An end of the path is the point of the paths at that end. -/
theorem path_vertex (k : Fin 2) {z : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q}
    (P : VertexPaths c z) (h : intervalVertex k ≫ Γ = z)
    (hQ : ∀ v, intervalVertex k ≫ Q.square v = pathSpace.ofHom (P.path v)) :
    intervalVertex k ≫ Q.path = P.point := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans
      h)).trans P.point_fst.symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (hoPullback.mk_path _ _ _ _ _)).trans ?_)).trans (hoPullback.mk_path _ _ _ _ _).symm
    refine pathSpace_power_hom_ext fun v => ?_
    rw [Category.assoc, paths_π, hQ, pathSpace.ofHom_map, vertexPower.lift_π]

/-- **The path along a map of sequences** is that of the squares at the vertices it takes. -/
theorem path_map (f : c ⟶ d) {Γ' : Δ[1] ⟶ ((W.obj (op ⦋d.len⦌)).obj p).obj q}
    (Q' : VertexSquares d Γ')
    (hΓ : Γ ≫ ((W.map (ChainShape.Hom.index f).op).app p).app q = Γ')
    (hQ : ∀ u, Q.square ((ChainShape.Hom.index f).toOrderHom u) = Q'.square u) :
    Q.path ≫ (((chainFibre W).map f).app p).app q = Q'.path := by
  have h₁ := congrArg (fun t : W.obj (op ⦋c.len⦌) ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
    (objectLeg_naturality (ChainShape.Hom.index f).op)
  have h₂ := congrArg (fun t : terminalRows ⟶ objectPower W (op ⦋d.len⦌) => (t.app p).app q)
    (pointRows_chainPoint f)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (Q.path ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_fst _ _ _ _ _))).trans hΓ).trans (hoPullback.mk_fst _ _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (Q.path ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine pathSpace_power_hom_ext fun u => ?_
    rw [Category.assoc, ← Functor.map_comp, paths_π, ← hQ]
    exact Q.paths_π _

/-- **The path under an operator of the middle direction** is that of the squares under it. -/
theorem path_level (φ : p ⟶ p') {Γ' : Δ[1] ⟶ ((W.obj (op ⦋c.len⦌)).obj p').obj q}
    (Q' : VertexSquares c Γ') (hΓ : Γ ≫ ((W.obj (op ⦋c.len⦌)).map φ).app q = Γ')
    (hQ : ∀ v, Q.square v ≫ (ihom Δ[1]).map (((W _⦋0⦌).map φ).app q) = Q'.square v) :
    Q.path ≫ (((chainFibre W).obj c).map φ).app q = Q'.path := by
  have h₁ := congrArg (fun t => t.app q)
    ((objectLeg W (op ⦋c.len⦌)).naturality φ).symm
  have h₂ := congrArg (fun t => t.app q) ((pointRows (chainPoint c)).naturality φ).symm
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (Q.path ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_fst _ _ _ _ _))).trans hΓ).trans (hoPullback.mk_fst _ _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (Q.path ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine pathSpace_power_hom_ext fun u => ?_
    rw [paths_π, ← hQ, Category.assoc, ← Functor.map_comp]
    refine (congrArg (fun t => Q.paths ≫ (ihom Δ[1]).map t) (vertexPower.map_π _ _)).trans ?_
    rw [Functor.map_comp, ← Category.assoc, paths_π]

/-- The path as an edge between points of paths at its ends. -/
def edge {z z' : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q} (P : VertexPaths c z)
    (P' : VertexPaths c z') (h₀ : intervalVertex 0 ≫ Γ = z) (h₁ : intervalVertex 1 ≫ Γ = z')
    (hQ : ∀ v k, intervalVertex k ≫ Q.square v = pathSpace.ofHom (![P.path v, P'.path v] k)) :
    SSet.Edge (SSet.yonedaEquiv P.point) (SSet.yonedaEquiv P'.point) :=
  SSet.Edge.mk (SSet.yonedaEquiv Q.path)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv ((congrArg (· ≫ Q.path)
        SSet.stdSimplex.δ_one_eq_const).trans (Q.path_vertex 0 P h₀ (hQ · 0))))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv ((congrArg (· ≫ Q.path)
        SSet.stdSimplex.δ_zero_eq_const).trans (Q.path_vertex 1 P' h₁ (hQ · 1))))

end VertexSquares

namespace VertexPaths

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  {c : ChainShape (Objects W)} {p q : SimplexCategoryᵒᵖ}
  {z z' : Δ[0] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q} (P : VertexPaths c z) (P' : VertexPaths c z')

/-- **Points over a path filled at the vertices.** A path of the level with, at each vertex, a
square between the two paths to the object and constant there joins the two points of the fibre. -/
theorem π₀_point_eq_of_squares (Γ : Δ[1] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q)
    (h₀ : intervalVertex 0 ≫ Γ = z) (h₁ : intervalVertex 1 ≫ Γ = z')
    (Q : Fin (c.len + 1) → (Δ[1] ⟶ pathSpace (((W _⦋0⦌).obj p).obj q)))
    (hQ₀ : ∀ v, Q v ≫ pathSpace.ev _ 0 = Γ ≫ vertexValue (a := op ⦋c.len⦌) v p q)
    (hQ₁ : ∀ v, Q v ≫ pathSpace.ev _ 1 =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ objectValue (c.mark v) p q)
    (hQ : ∀ v k, intervalVertex k ≫ Q v = pathSpace.ofHom (![P.path v, P'.path v] k)) :
    SSet.π₀.mk (SSet.yonedaEquiv P.point) = SSet.π₀.mk (SSet.yonedaEquiv P'.point) :=
  SSet.π₀.sound ((VertexSquares.mk Q hQ₀ hQ₁).edge P P' h₀ h₁ hQ)

/-- **Points over a path in one component.** A path of the level whose vertices, with the paths to
the objects at both ends and paths between their ends constant at the objects, come from
contractible spaces joins the two points of the fibre. -/
theorem π₀_point_eq (Γ : Δ[1] ⟶ ((W.obj (op ⦋c.len⦌)).obj p).obj q)
    (h₀ : intervalVertex 0 ≫ Γ = z) (h₁ : intervalVertex 1 ≫ Γ = z')
    (U : Fin (c.len + 1) → SSet.{0})
    (hU : ∀ v, (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit (U v)))
    (κ : ∀ v, U v ⟶ ((W _⦋0⦌).obj p).obj q) (a b b' r : ∀ v, Δ[1] ⟶ U v)
    (ha : ∀ v, a v ≫ κ v = Γ ≫ vertexValue (a := op ⦋c.len⦌) v p q)
    (hb : ∀ v, b v ≫ κ v = P.path v) (hb' : ∀ v, b' v ≫ κ v = P'.path v)
    (hab : ∀ v, intervalVertex 0 ≫ a v = intervalVertex 0 ≫ b v)
    (hab' : ∀ v, intervalVertex 1 ≫ a v = intervalVertex 0 ≫ b' v)
    (hr : ∀ v, r v ≫ κ v =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ objectValue (c.mark v) p q)
    (hbr : ∀ v, intervalVertex 0 ≫ r v = intervalVertex 1 ≫ b v)
    (hbr' : ∀ v, intervalVertex 1 ≫ r v = intervalVertex 1 ≫ b' v) :
    SSet.π₀.mk (SSet.yonedaEquiv P.point) = SSet.π₀.mk (SSet.yonedaEquiv P'.point) := by
  let t : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have ht : ∀ k, intervalVertex k ≫ t = 𝟙 (Δ[0] : SSet.{0}) := fun _ =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  -- the squares at the vertices
  have sq : ∀ v, ∃ Q : Δ[1] ⟶ pathSpace (U v),
      (∀ i, Q ≫ pathSpace.ev _ i = ![a v, r v] i) ∧
        ∀ k, intervalVertex k ≫ Q = pathSpace.ofHom (![b v, b' v] k) := fun v => by
    refine CobordismLow.DimensionTwo.DualPart.exists_square_of_rlp (hU v) _ _
      (t ≫ pathSpace.ofHom (toUnit _)) (fun i => toUnit_unique _ _) (fun k => ?_) fun i k => ?_
    · rw [reassoc_of% ht k]
      exact congrArg pathSpace.ofHom (toUnit_unique _ _)
    · fin_cases i <;> fin_cases k
      · exact hab v
      · exact hab' v
      · exact hbr v
      · exact hbr' v
  choose Q hQ hQ' using sq
  refine P.π₀_point_eq_of_squares P' Γ h₀ h₁ (fun v => Q v ≫ (ihom Δ[1]).map (κ v))
    (fun v => ?_) (fun v => ?_) fun v k => ?_
  · rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hQ]
    exact ha v
  · rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hQ]
    exact hr v
  · rw [← Category.assoc, hQ', pathSpace.ofHom_map]
    fin_cases k
    exacts [congrArg pathSpace.ofHom (hb v), congrArg pathSpace.ofHom (hb' v)]

end VertexPaths

end CobordismGeneral.Exchange
