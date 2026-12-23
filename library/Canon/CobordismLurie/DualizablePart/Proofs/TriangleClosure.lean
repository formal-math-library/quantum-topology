import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Lifting
import Canon.CobordismLurie.DualizablePart.Proofs.FibreCells
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents

/-!
# Cells with adjoints are closed under composition in every direction

In an n-fold Segal space complete in the direction `k`, a `k`-morphism which is the composite of
two `k`-morphisms with adjoint cells, in any direction below `k`, has adjoint cells.  In the
direction `k - 1` adjunctions compose.  In a lower direction the two morphisms move into the fibres
over their ends, the fibre over the three objects is the product of these two, and composition is
a map out of it.

## Main results

* `CobordismLurie.DualizablePart.hasAdjointCells_face_one`: composites in a lower direction.
* `CobordismLurie.DualizablePart.exists_pointSimplex_cellsAt`: globularity.
* `CobordismLurie.DualizablePart.hasAdjointCells_triangleEdge`: **closure under composition.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DimensionTwo.DualPart CobordismGeneral.Exchange
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (directionFunctor)
open Canon.MultiSimplicialSpace.ClosedComponents (triangleEdge)

noncomputable section

namespace CobordismLurie.DualizablePart

/-- Forgetting the second factor and the paths commutes with maps of homotopy fibre products. -/
theorem mapPoint_fst_map {A B C A' B' C' : SimplicialObject (SimplicialObject SSet.{0})}
    {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C')
    (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') {N : ℕ}
    (z : levelPoint (hoPullbackRows f g) N) :
    mapPoint (hoPullbackRows.fst f' g') (mapPoint (hoPullbackRows.map α β γ h₁ h₂) z) =
      mapPoint α (mapPoint (hoPullbackRows.fst f g) z) := by
  have key := hoPullback.map_fst (f := (f.app (op ⦋N⦌)).app (op ⦋0⦌))
    (g := (g.app (op ⦋N⦌)).app (op ⦋0⦌)) (f' := (f'.app (op ⦋N⦌)).app (op ⦋0⦌))
    (g' := (g'.app (op ⦋N⦌)).app (op ⦋0⦌)) ((α.app (op ⦋N⦌)).app (op ⦋0⦌))
    ((β.app (op ⦋N⦌)).app (op ⦋0⦌)) ((γ.app (op ⦋N⦌)).app (op ⦋0⦌))
    (congrArg (fun t => (t.app (op ⦋N⦌)).app (op ⦋0⦌)) h₁)
    (congrArg (fun t => (t.app (op ⦋N⦌)).app (op ⦋0⦌)) h₂)
  exact congrArg (fun t : hoPullback ((f.app (op ⦋N⦌)).app (op ⦋0⦌))
    ((g.app (op ⦋N⦌)).app (op ⦋0⦌)) ⟶ (A'.obj (op ⦋N⦌)).obj (op ⦋0⦌) => t.app (op ⦋0⦌) z) key

section Triple

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) (hc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a))

include hW hc in
/-- In a trisimplicial space with complete rows whose edges between objects are degenerate up to
paths, a composite in the first direction of two morphisms with adjoint cells has adjoint cells. -/
theorem hasAdjointCells_face_one
    (hobj : ∀ u : levelPoint (W _⦋0⦌) 1, ∃ o : Objects W,
      SSet.π₀.mk u = SSet.π₀.mk (pointSimplex 1 o))
    (s : levelPoint (W.obj (op ⦋2⦌)) 1)
    (h₂ : HasAdjointCells (W.obj (op ⦋1⦌))
      (mapPoint (W.map (SimplexCategory.δ (2 : Fin 3)).op) s))
    (h₀ : HasAdjointCells (W.obj (op ⦋1⦌))
      (mapPoint (W.map (SimplexCategory.δ (0 : Fin 3)).op) s)) :
    HasAdjointCells (W.obj (op ⦋1⦌))
      (mapPoint (W.map (SimplexCategory.δ (1 : Fin 3)).op) s) := by
  choose o ho using fun v : Fin 3 =>
    hobj (mapPoint (W.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op) s)
  let c : ChainShape (Objects W) := ⟨1 + 1, o⟩
  have := (hW.row (op ⦋0⦌) (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have := kanComplex_vertexPower (op ⦋1 + 1⦌) (((W _⦋0⦌) _⦋1⦌) _⦋0⦌)
  have e : ∀ v : Fin 3, Nonempty (SSet.Edge
      (mapPoint (W.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op) s) (pointSimplex 1 (o v))) :=
    fun v => nonempty_edge_of_π₀_mk_eq _ (ho v)
  have path : Nonempty (SSet.Edge (mapPoint (objectLeg W (op ⦋1 + 1⦌)) s)
      (pointSimplex 1 (chainPoint c))) :=
    ⟨SSet.Edge.mk (fun v => (e v).some.edge) (funext fun v => (e v).some.src_eq)
      (funext fun v => (e v).some.tgt_eq)⟩
  obtain ⟨γ, hγ₀, hγ₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge
    (mapPoint (objectLeg W (op ⦋1 + 1⦌)) s) (pointSimplex 1 (chainPoint c))).2 path
  let g : levelPoint ((chainFibre W).obj c) 1 := SSet.yonedaEquiv (hoPullback.mk
    (SSet.const s) (𝟙 Δ[0]) γ (by rw [SSet.const_comp]; exact hγ₀.symm)
    (by
      refine Eq.trans ?_ hγ₁.symm
      rw [Category.id_comp]
      exact SSet.yonedaEquiv.injective ((basePoint_app_zero (chainPoint c) 1 _).trans
        (SSet.yonedaEquiv_const _).symm)))
  have hg : mapPoint (chainForget c) g = s := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans ?_
    exact SSet.yonedaEquiv_const s
  have forget : ∀ {d : ChainShape (Objects W)} (f : c ⟶ d),
      mapPoint (chainForget d) (mapPoint ((chainFibre W).map f) g) =
        mapPoint (W.map f.index.op) s := fun {d} f => by
    refine (mapPoint_fst_map (W.map f.index.op) (𝟙 _) (objectPowerMap W f.index.op)
      (objectLeg_naturality f.index.op) (pointRows_chainPoint f) g).trans ?_
    exact congrArg (mapPoint (W.map f.index.op)) hg
  have descend : ∀ (d : ChainShape (Objects W)) (z : levelPoint ((chainFibre W).obj d) 1),
      HasAdjointCells (W.obj (op ⦋d.len⦌)) (mapPoint (chainForget d) z) →
        HasAdjointCells ((chainFibre W).obj d) z := fun d z h => by
    refine hasAdjointCells_pairFibre (s := objectLeg W (op ⦋d.len⦌)) (chainPoint d)
      (fun p => isCompleteSegalSpace_comp_vertexPower_obj (hc _ p) (op ⦋d.len⦌))
      (fun q => isSegalSpace_comp_vertexPower_obj (hW.column (op ⦋0⦌) q) (op ⦋d.len⦌))
      (hc _) (fun q => hW.column _ q) z ?_
    refine Eq.mpr (congrArg (HasAdjointCells _) ?_) h
    exact mapPoint_fst_map _ _ _ _ _ z
  let fL := c.toRestrict (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega))
  let fR := c.toRestrict (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl)
  have eL : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) =
      SimplexCategory.δ (2 : Fin 3) := by decide
  have eR : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl =
      SimplexCategory.δ (0 : Fin 3) := by decide
  have side : ∀ {θ θ' : ⦋1⦌ ⟶ ⦋2⦌}, θ = θ' →
      HasAdjointCells (W.obj (op ⦋1⦌)) (mapPoint (W.map θ'.op) s) →
      HasAdjointCells ((chainFibre W).obj (c.restrict θ))
        (mapPoint ((chainFibre W).map (c.toRestrict θ)) g) := by
    rintro θ _ rfl h
    exact descend _ _ ((forget (c.toRestrict θ)).symm ▸ h)
  have hF := isSegalFamily_chainFibre hW
  have key : HasAdjointCells ((chainFibre W).obj c) g :=
    hasAdjointCells_of_components (hF.row c) (hF.column c)
      (isCompleteSegalSpace_chainFibre_row hc c _) (isCompleteSegalSpace_chainFibre_row hc c _)
      ((chainFibre W).map fL) ((chainFibre W).map fR)
      (fun a b => (hF.row c a).kanComplex_obj b) (fun a b => (hF.row _ a).kanComplex_obj b)
      (fun a b => (hF.row _ a).kanComplex_obj b)
      (fun a b => isWeakEquivalence_lift_cut (m := 1) (n := 1) hW o a b) (side eL h₂) (side eR h₀)
  have out := key.map (chainForget c ≫ W.map (SimplexCategory.δ (1 : Fin 3)).op)
  exact Eq.mpr (congrArg (HasAdjointCells _)
    (congrArg (mapPoint (W.map (SimplexCategory.δ (1 : Fin 3)).op)) hg).symm) out

end Triple

section Cells

variable {n k : ℕ} {X : NUpleSimplicialSpace.{0} n}

/-- A simplex at the place `i` of the index of cells is one at the place of the first direction of
the cells, when this is `i`. -/
theorem directionFunctor_eq_cellIndex (i : Fin n) (hi : (i : ℕ) + 1 = k) :
    directionFunctor i (MultiSimplex.cell k n) =
      Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor k n := by
  refine Functor.pi_ext _ _ fun j => ?_
  rw [Functor.assoc, cellIndexFunctor, Functor.pi'_eval, Functor.pi'_eval]
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl, if_neg (by omega), if_pos hi]
    rfl
  · have hj' : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    rw [if_neg hj, ← cell_eq_cellIndex k n j]
    simp only [cellIndexFunctor, Functor.pi'_obj]
    split_ifs <;> first | rfl | omega

/-- A simplex at a place `i` below the first direction of the cells, as a value of the cells with
a simplex at that place. -/
theorem directionFunctor_eq_replace (i : Fin n) :
    directionFunctor i (MultiSimplex.cell k n) =
      Prod.sectL SimplexCategory ((cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌)) ⋙
        CobordismGeneral.DualPart.replaceFunctor i n := by
  rw [CobordismGeneral.DualPart.sectL_comp_replaceFunctor]
  refine Functor.pi_ext _ _ fun j => ?_
  rw [sliceFunctor, Functor.pi'_eval, Functor.pi'_eval]
  split_ifs with hj
  · rfl
  · rw [cell_eq_cellIndex]

/-- An edge of a triangle in a direction, through an equal functor. -/
theorem cellMor_triangleEdge {i : Fin n} (h : MultiSimplex.cell k n i = ⦋1⦌) (e : Fin 3)
    {G : SimplexCategory ⥤ MultiSimplex n} (H : directionFunctor i (MultiSimplex.cell k n) = G)
    (h' : (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌) = G.obj ⦋1⦌) :
    cellMor k n ≫ triangleEdge h e = eqToHom h' ≫ G.map (SimplexCategory.δ e) ≫
      eqToHom (Functor.congr_obj H ⦋2⦌).symm := by
  subst H
  have hm : cellMor k n = eqToHom (funext (cell_eq_cellIndex k n)) :=
    funext fun j => (Functor.eqToHom_proj (funext (cell_eq_cellIndex k n)) j).symm
  rw [hm, triangleEdge, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- The point of an edge of a triangle in a direction, through an equal functor. -/
theorem cellPoint_triangleEdge {i : Fin n} (h : MultiSimplex.cell k n i = ⦋1⦌) (e : Fin 3)
    {G : SimplexCategory ⥤ MultiSimplex n} (H : directionFunctor i (MultiSimplex.cell k n) = G)
    (h' : (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌) = G.obj ⦋1⦌)
    (d : (X.obj (op ((directionFunctor i (MultiSimplex.cell k n)).obj ⦋2⦌))) _⦋0⦌) :
    cellPoint ((X.map (triangleEdge h e).op).app (op ⦋0⦌) d) =
      (X.map (eqToHom h').op).app (op ⦋0⦌) ((X.map (G.map (SimplexCategory.δ e)).op).app (op ⦋0⦌)
        ((X.map (eqToHom (Functor.congr_obj H ⦋2⦌).symm).op).app (op ⦋0⦌) d)) := by
  rw [cellPoint, map_map_app, map_map_app, map_map_app, cellMor_triangleEdge h e H h',
    Category.assoc]

/-- Cells of indices which agree. -/
def cellsCongr {F G : SimplexCategory × SimplexCategory ⥤ MultiSimplex n} (e : F = G)
    (X : NUpleSimplicialSpace.{0} n) :
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ G.op ⋙ X) ⟶
      Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X) :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerRight (NatTrans.op (eqToHom e)) X))

/-- The comparison of cells of indices which agree, on points. -/
theorem mapPoint_cellsCongr {F G : SimplexCategory × SimplexCategory ⥤ MultiSimplex n} (e : F = G)
    (x : (X.obj (op (G.obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌) :
    mapPoint (cellsCongr e X) (a := 1) x =
      (X.map (eqToHom (Functor.congr_obj e (⦋1⦌, ⦋0⦌))).op).app (op ⦋0⦌) x := by
  subst e
  rfl

/-- In the cells with a simplex in a direction `i` below the first direction of the cells, the
edges between objects are degenerate up to paths, by globularity. -/
theorem exists_pointSimplex_cellsAt (hX : IsNFoldSegal X) {i : Fin n} (hi : (i : ℕ) + 1 < k)
    (u : levelPoint ((CobordismGeneral.DualPart.cellsAt k i X) _⦋0⦌) 1) :
    ∃ o : Objects (CobordismGeneral.DualPart.cellsAt k i X),
      SSet.π₀.mk u = SSet.π₀.mk (pointSimplex 1 o) := by
  let G := CobordismGeneral.DualPart.replaceFunctor (i : ℕ) n
  let f : (G.obj (⦋0⦌, (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌))) ⟶
      G.obj (⦋0⦌, (cellIndexFunctor k n).obj (⦋0⦌, ⦋0⦌)) :=
    G.map (Prod.mkHom (𝟙 ⦋0⦌) ((cellIndexFunctor k n).map
      (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))))
  have hiso : ∀ m, m < i → IsIso (f m) := fun m hm => by
    have hm' : (m : ℕ) + 1 < k := by have := Fin.lt_def.1 hm; omega
    have hne : (m : ℕ) ≠ i := by have := Fin.lt_def.1 hm; omega
    have key : ∀ {A : Type} [Category A] {P Q : A ⥤ SimplexCategory} (_ : P = Q) {a b : A}
        (u : a ⟶ b), IsIso (Q.map u) → IsIso (P.map u) := by
      rintro _ _ P _ rfl a b u hu
      exact hu
    refine key (Functor.pi'_eval (fun m : Fin n => if (m : ℕ) = (i : ℕ)
      then CategoryTheory.Prod.fst _ _
      else CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) m) m) _ ?_
    refine key (if_neg hne) _ ?_
    refine key (Functor.pi'_eval (fun m : Fin n =>
      if (m : ℕ) + 1 < k then (Functor.const _).obj ⦋1⦌
      else if (m : ℕ) + 1 = k then CategoryTheory.Prod.fst _ _
      else if (m : ℕ) = k then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌) m) _ ?_
    refine key (if_pos hm') _ ?_
    exact inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))
  have hzero : ∀ x, G.obj (⦋0⦌, x) i = ⦋0⦌ := fun x => by
    simp [G, CobordismGeneral.DualPart.replaceFunctor]
  have hwe := CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.2 i) f hiso
    (hzero _) (hzero _)
  obtain ⟨b, hb⟩ := hwe.bijective_mapπ₀.2 (SSet.π₀.mk u)
  obtain ⟨o, rfl⟩ := b.mk_surjective
  rw [SSet.mapπ₀_mk] at hb
  exact ⟨o, hb.symm⟩

/-- In an n-fold Segal space complete in the direction `k`, a composite of two `k`-morphisms with
adjoint cells in any direction has adjoint cells. -/
theorem hasAdjointCells_triangleEdge (hX : IsNFoldSegal X) (hk : k < n)
    (hc : SatisfiesCSS X ⟨k, hk⟩) (i : Fin n) (h : MultiSimplex.cell k n i = ⦋1⦌)
    (d : (X.obj (op ((directionFunctor i (MultiSimplex.cell k n)).obj ⦋2⦌))) _⦋0⦌)
    (h₂ : HasAdjointCells (X.cells k) (cellPoint ((X.map (triangleEdge h 2).op).app (op ⦋0⦌) d)))
    (h₀ : HasAdjointCells (X.cells k) (cellPoint ((X.map (triangleEdge h 0).op).app (op ⦋0⦌) d))) :
    HasAdjointCells (X.cells k) (cellPoint ((X.map (triangleEdge h 1).op).app (op ⦋0⦌) d)) := by
  have hik : (i : ℕ) < k := by
    have h' := congrArg SimplexCategory.len h
    rw [MultiSimplex.cell_len] at h'
    split_ifs at h' with hik
    exact hik
  rcases Nat.lt_or_ge ((i : ℕ) + 1) k with hi | hi
  · -- a lower direction
    let W := CobordismGeneral.DualPart.cellsAt k i X
    have hW : IsTripleSegal W :=
      { row := CobordismGeneral.DualPart.isSegalSpace_cellsAt_row hik hk hX.1
        column := CobordismGeneral.DualPart.isSegalSpace_cellsAt_column hi hk hX.1
        depth := CobordismGeneral.DualPart.isSegalSpace_cellsAt i hX.1 }
    let H := directionFunctor_eq_replace (k := k) i
    let e₁ := CobordismGeneral.DualPart.cellIndexFunctor_replaceOne (N := n) (j := k) hi
    let Φ : W.obj (op ⦋1⦌) ⟶ X.cells k := cellsCongr e₁.symm X
    let Ψ : X.cells k ⟶ W.obj (op ⦋1⦌) := cellsCongr e₁ X
    let s : levelPoint (W.obj (op ⦋2⦌)) 1 :=
      (X.map (eqToHom (Functor.congr_obj H ⦋2⦌).symm).op).app (op ⦋0⦌) d
    have h' := Functor.congr_obj e₁.symm (⦋1⦌, ⦋0⦌)
    have point : ∀ e : Fin 3, cellPoint ((X.map (triangleEdge h e).op).app (op ⦋0⦌) d) =
        mapPoint Φ (mapPoint (W.map (SimplexCategory.δ e).op) s) := fun e =>
      (cellPoint_triangleEdge h e H h' d).trans (mapPoint_cellsCongr e₁.symm _).symm
    have back : ∀ x : levelPoint (W.obj (op ⦋1⦌)) 1, mapPoint Ψ (mapPoint Φ x) = x := fun x => by
      refine (congrArg (mapPoint Ψ) (mapPoint_cellsCongr e₁.symm x)).trans
        ((mapPoint_cellsCongr e₁ _).trans ?_)
      refine (map_map_app X _ _ _).trans ?_
      rw [eqToHom_trans, eqToHom_refl, op_id, X.map_id]
      rfl
    rw [point] at h₂ h₀ ⊢
    have g₂ := h₂.map Ψ
    have g₀ := h₀.map Ψ
    exact (hasAdjointCells_face_one hW
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cellsAt_row hik hk hc)
      (exists_pointSimplex_cellsAt hX hi) s
      (Eq.mp (congrArg (HasAdjointCells _) (back _)) g₂)
      (Eq.mp (congrArg (HasAdjointCells _) (back _)) g₀)).map Φ
  · -- the first direction of the cells
    have hi' : (i : ℕ) + 1 = k := by omega
    let H := directionFunctor_eq_cellIndex i hi'
    let s : levelPoint (X.cells k) 2 :=
      (X.map (eqToHom (Functor.congr_obj H ⦋2⦌).symm).op).app (op ⦋0⦌) d
    have point : ∀ e : Fin 3, cellPoint ((X.map (triangleEdge h e).op).app (op ⦋0⦌) d) =
        levelMap (SimplexCategory.δ e) s := fun e => by
      refine (cellPoint_triangleEdge h e H rfl d).trans ?_
      show (X.map (𝟙 _)).app (op ⦋0⦌) _ = _
      rw [X.map_id]
      rfl
    have edge : edgeOf (X.cells k) s 0 1 = levelMap (SimplexCategory.δ (2 : Fin 3)) s ∧
        edgeOf (X.cells k) s 1 2 = levelMap (SimplexCategory.δ (0 : Fin 3)) s ∧
        edgeOf (X.cells k) s 0 2 = levelMap (SimplexCategory.δ (1 : Fin 3)) s :=
      ⟨congrArg (levelMap · s) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left =
          SimplexCategory.δ (2 : Fin 3)),
        congrArg (levelMap · s) (by decide : SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left =
          SimplexCategory.δ (0 : Fin 3)),
        congrArg (levelMap · s) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left =
          SimplexCategory.δ (1 : Fin 3))⟩
    rw [point, ← edge.1] at h₂
    rw [point, ← edge.2.1] at h₀
    rw [point, ← edge.2.2]
    exact hasAdjointCells_composite (hX.1.isSegalSpace_cells_row hk)
      (hX.1.isSegalSpace_cells_column (by omega) hk)
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hk hc _)
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hk hc _) h₂ h₀

end Cells

end CobordismLurie.DualizablePart
