import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory

/-!
# Units of a marked space in degenerate simplices

A degenerate edge on any point with a given mark is isomorphic to the identity edge of the mark, by
the one degenerate cell between them.  A bracket in the image of a simplex is a bracket in the
simplex.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.unitIso`
* `CobordismLurie.HomotopyBicategory.bracket_levelMap`
* `CobordismLurie.HomotopyBicategory.degenerate_comp_unitIso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

section Pinned

variable (hW : IsPinned W) {a c : ℕ}

/-- The image of an identification of two points is their identification. -/
theorem face_eqToHom (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (e : x = y) :
    hW.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (hx.symm.trans ((congrArg _ e).trans hy))) := by
  subst e hx hy
  exact hW.face_id _ rfl

/-- Cells between degenerate edges compose to the degenerate cell. -/
theorem face_σ_comp_face_σ {x y z : levelPoint W 0} {x' y' z' : levelPoint W 1}
    (hx : levelMap (SimplexCategory.σ (0 : Fin 1)) x = x')
    (hy : levelMap (SimplexCategory.σ (0 : Fin 1)) y = y')
    (hz : levelMap (SimplexCategory.σ (0 : Fin 1)) z = z')
    (κ : hW.Cell x y) (κ' : hW.Cell y z) (κ'' : hW.Cell x z) :
    hW.face _ hx hy κ ≫ hW.face _ hy hz κ' = hW.face _ hx hz κ'' := by
  rw [← hW.face_comp, hW.cell_zero_eq (κ ≫ κ') κ'']

variable {N M : ℕ}

/-- An edge of the image of a simplex is an edge of the simplex. -/
theorem edgeOf_levelMap (θ : ⦋M⦌ ⟶ ⦋N⦌) (ω : levelPoint W N) {i j : Fin (M + 1)}
    (hij : i ≤ j) :
    edgeOf W (levelMap θ ω) i j = edgeOf W ω (θ.toOrderHom i) (θ.toOrderHom j) := by
  refine IsPinned.levelMap_levelMap ?_ ω
  ext q
  fin_cases q <;>
    simp [SimplexCategory.mkOfLe, sup_of_le_right hij,
      sup_of_le_right (θ.toOrderHom.monotone hij)]

/-- A triangle of the image of a simplex is a triangle of the simplex. -/
theorem triangleOf_levelMap (θ : ⦋M⦌ ⟶ ⦋N⦌) (ω : levelPoint W N) {i j k : Fin (M + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) :
    triangleOf W (levelMap θ ω) i j k =
      triangleOf W ω (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom k) := by
  refine IsPinned.levelMap_levelMap ?_ ω
  ext q
  fin_cases q <;>
    simp [SimplexCategory.mkOfLeComp, sup_of_le_right hij, sup_of_le_right hjk,
      sup_of_le_right (θ.toOrderHom.monotone hij),
      sup_of_le_right (θ.toOrderHom.monotone hjk)]

/-- Pasting identifications of equal edges gives an identification. -/
theorem paste_eqToHom_levelMap (θ : ⦋M⦌ ⟶ ⦋N⦌) (ω : levelPoint W N) {i j k : Fin (M + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) :
    paste hW (ω := levelMap θ ω) (ω' := ω) hij hjk (θ.toOrderHom.monotone hij)
        (θ.toOrderHom.monotone hjk)
        (eqToHom (congrArg HoPoint.mk (edgeOf_levelMap θ ω hij)))
        (eqToHom (congrArg HoPoint.mk (edgeOf_levelMap θ ω hjk))) =
      eqToHom (congrArg HoPoint.mk (edgeOf_levelMap θ ω (hij.trans hjk))) := by
  rw [paste_eq_face hW (eqToHom (congrArg HoPoint.mk (triangleOf_levelMap θ ω hij hjk)))
    (face_eqToHom hW _ _ _ (triangleOf_levelMap θ ω hij hjk))
    (face_eqToHom hW _ _ _ (triangleOf_levelMap θ ω hij hjk))]
  exact face_eqToHom hW _ _ _ (triangleOf_levelMap θ ω hij hjk)

end Pinned

section Marked

variable {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
  {a b c : MarkedBicat h} {f : MarkedArr h a b} {g : MarkedArr h b c} {N M : ℕ}

/-- A bracket in the image of a simplex is a bracket in the simplex. -/
theorem bracket_levelMap (θ : ⦋M⦌ ⟶ ⦋N⦌) (ω : levelPoint W N) {i j k : Fin (M + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (α : h.isPinned.Cell (edgeOf W (levelMap θ ω) i j) f.edge)
    (β : h.isPinned.Cell (edgeOf W (levelMap θ ω) j k) g.edge) :
    bracket hij hjk α β = eqToHom (congrArg HoPoint.mk (edgeOf_levelMap θ ω (hij.trans hjk))) ≫
      bracket (θ.toOrderHom.monotone hij) (θ.toOrderHom.monotone hjk)
        (eqToHom (congrArg HoPoint.mk (edgeOf_levelMap θ ω hij).symm) ≫ α)
        (eqToHom (congrArg HoPoint.mk (edgeOf_levelMap θ ω hjk).symm) ≫ β) := by
  rw [← paste_eqToHom_levelMap h.isPinned θ ω hij hjk, paste_bracket, ← Category.assoc,
    ← Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl, eqToHom_refl, Category.id_comp,
    Category.id_comp]

/-- The isomorphism from a degenerate edge on a point of a mark to the identity edge of the mark. -/
noncomputable def unitIso {e : MarkedArr h a a} {p : levelPoint W 0}
    (hp : levelMap (SimplexCategory.σ (0 : Fin 1)) p = e.edge) (hm : markOf σ p = a.mark) :
    e.point ≅ (idArr a).point :=
  let κ := (h.nonempty_iso_of_mark_eq (hm.trans ((markAt_basePoint a).symm))).some
  { hom := h.isPinned.face _ hp (levelMap_σ_vertex (basePoint a) 0) κ.hom
    inv := h.isPinned.face _ (levelMap_σ_vertex (basePoint a) 0) hp κ.inv
    hom_inv_id := (h.isPinned.face_comp _ _ _ _ _ _).symm.trans
      ((congrArg (h.isPinned.face _ _ _) κ.hom_inv_id).trans (h.isPinned.face_id _ _))
    inv_hom_id := (h.isPinned.face_comp _ _ _ _ _ _).symm.trans
      ((congrArg (h.isPinned.face _ _ _) κ.inv_hom_id).trans (h.isPinned.face_id _ _)) }

variable {e : MarkedArr h a a} {e' : MarkedArr h b b} {p p' : levelPoint W 0}
  {hp : levelMap (SimplexCategory.σ (0 : Fin 1)) p = e.edge} {hm : markOf σ p = a.mark}
  {hp' : levelMap (SimplexCategory.σ (0 : Fin 1)) p' = e'.edge} {hm' : markOf σ p' = b.mark}

/-- A degenerate cell to a degenerate edge followed by the unit isomorphism is the unit cell. -/
theorem degenerate_comp_unitIso {ω : levelPoint W N} {i : Fin (N + 1)} {x : levelPoint W 0}
    (hx : levelMap (SimplexCategory.σ (0 : Fin 1)) x = edgeOf W ω i i)
    (κ : h.isPinned.Cell x p) (hi : markAt σ ω i = a.mark) :
    h.isPinned.face _ hx hp κ ≫ (unitIso hp hm).hom = unitCell ω i hi := by
  obtain rfl : x = levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω := by
    have e := congrArg (levelMap (SimplexCategory.δ (1 : Fin 2))) hx
    rw [(IsPinned.levelMap_edge_vertex ω le_rfl).1, IsPinned.levelMap_levelMap
      (ψ := 𝟙 ⦋0⦌) (by ext q; fin_cases q; rfl)] at e
    refine Eq.trans ?_ e
    change x = ((W.map (𝟙 ⦋0⦌).op).app (op ⦋0⦌)).app (op ⦋0⦌) x
    rw [op_id, W.map_id]
    rfl
  exact face_σ_comp_face_σ (z := levelMap (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (basePoint a))
    h.isPinned hx hp (levelMap_σ_vertex _ _) κ _ _

end Marked

end CobordismLurie.HomotopyBicategory
