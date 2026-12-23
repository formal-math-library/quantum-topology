/-
Cells between pinned points given by paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Surfaces
import Canon.FusionFieldTheory.Proofs.Boundary.PathTriangle

/-!
# Cells of paths

A path of points of level zero of a Segal space gives one arrow between its ends.  Along a path
of edges these arrows commute with the edges, and in a pinned space they commute with the faces,
so paths of all the simplices of two families give cells between the families.

## Main definitions and results

* `HigherCat.HoPoint.pathCell`: the arrow of a path.
* `HigherCat.HoPoint.edgeHom_comp_pathCell`: **paths of edges give commutative squares.**
* `HigherCat.Bridge.face_pathCell`: faces.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {p q : HoPoint hZ}

/-- **The arrow of a path of points.** -/
def pathCell (γ : Δ[1] ⟶ Z _⦋0⦌) (h₀ : pathEnd γ 0 = p.point) (h₁ : pathEnd γ 1 = q.point) :
    p ⟶ q :=
  (exists_isPath (pathArrow γ) h₀ h₁).choose

/-- The class of the arrow of a path. -/
theorem arrow_pathCell (γ : Δ[1] ⟶ Z _⦋0⦌) (h₀ : pathEnd γ 0 = p.point)
    (h₁ : pathEnd γ 1 = q.point) :
    arrow (pathCell γ h₀ h₁) = (pathArrow γ).map (constMap Z) :=
  (exists_isPath (pathArrow γ) h₀ h₁).choose_spec.1

/-- The arrow of a path is a path arrow. -/
theorem isPath_pathCell (γ : Δ[1] ⟶ Z _⦋0⦌) (h₀ : pathEnd γ 0 = p.point)
    (h₁ : pathEnd γ 1 = q.point) : IsPath (pathCell γ h₀ h₁) :=
  (exists_isPath (pathArrow γ) h₀ h₁).choose_spec.2

/-- Equal paths give equal arrows. -/
theorem eqToHom_comp_pathCell {p' q' : HoPoint hZ} {γ γ' : Δ[1] ⟶ Z _⦋0⦌} (e : γ = γ')
    (ep : p = p') (eq : q = q') (h₀ : pathEnd γ 0 = p.point) (h₁ : pathEnd γ 1 = q.point)
    (h₀' : pathEnd γ' 0 = p'.point) (h₁' : pathEnd γ' 1 = q'.point) :
    eqToHom ep ≫ pathCell γ' h₀' h₁' = pathCell γ h₀ h₁ ≫ eqToHom eq := by
  subst e ep eq
  simp

/-- A constant path gives an identification. -/
theorem pathCell_eq_eqToHom {x : (Z _⦋0⦌) _⦋0⦌} {γ : Δ[1] ⟶ Z _⦋0⦌} (hγ : γ = SSet.const x)
    (e : p = q) (h₀ : pathEnd γ 0 = p.point) (h₁ : pathEnd γ 1 = q.point) :
    pathCell γ h₀ h₁ = eqToHom e := by
  subst hγ e
  have hx : p.point = x := h₀.symm.trans
    ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _))
  exact arrow_injective ((arrow_pathCell _ _ _).trans
    (((congrArg (HoArrow.map (constMap Z)) (pathArrow_const x)).trans
      ((HoArrow.map_id_arrow (constMap Z) x).trans (congrArg HoArrow.id
        ((constMap_app_zero_apply Z x).trans hx.symm)))).trans
      ((congrArg arrow (eqToHom_refl p rfl)).trans (arrow_id p)).symm))

/-- **Paths of edges give commutative squares.** -/
theorem edgeHom_comp_pathCell {p' q' : HoPoint hZ} (γ : Δ[1] ⟶ Z _⦋1⦌)
    {e e' : (Z _⦋1⦌) _⦋0⦌} (he : intervalVertex 0 ≫ γ = SSet.const e)
    (he' : intervalVertex 1 ≫ γ = SSet.const e') {P Q : Δ[1] ⟶ Z _⦋0⦌}
    (hP : γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = P)
    (hQ : γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = Q)
    (hp : edgeSource Z e = p.point) (hq : edgeTarget Z e = q.point)
    (hp' : edgeSource Z e' = p'.point) (hq' : edgeTarget Z e' = q'.point)
    (hP₀ : pathEnd P 0 = p.point) (hP₁ : pathEnd P 1 = p'.point)
    (hQ₀ : pathEnd Q 0 = q.point) (hQ₁ : pathEnd Q 1 = q'.point) :
    edgeHom e hp hq ≫ pathCell Q hQ₀ hQ₁ = pathCell P hP₀ hP₁ ≫ edgeHom e' hp' hq' :=
  comp_eq_comp_of_edgePath γ he he' P Q hP.symm hQ.symm _ (arrow_edgeHom _ _ _) _
    (arrow_edgeHom _ _ _) _ (arrow_pathCell _ _ _) _ (arrow_pathCell _ _ _)

end HigherCat.HoPoint

namespace HigherCat.Bridge

/-- The faces of the cell of a path are the cells of its faces. -/
theorem face_pathCell {W : SimplicialObject (SimplicialObject SSet.{0})} (hW : IsPinned W)
    {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') {γ : Δ[1] ⟶ (W _⦋a⦌) _⦋0⦌}
    {γ' : Δ[1] ⟶ (W _⦋c⦌) _⦋0⦌} (hγ : γ ≫ (W.map θ.op).app (op ⦋0⦌) = γ')
    (h₀ : pathEnd γ 0 = x) (h₁ : pathEnd γ 1 = y) (h₀' : pathEnd γ' 0 = x')
    (h₁' : pathEnd γ' 1 = y') :
    hW.face θ hx hy (HoPoint.pathCell (p := ⟨x⟩) (q := ⟨y⟩) γ h₀ h₁) =
      HoPoint.pathCell (p := ⟨x'⟩) (q := ⟨y'⟩) γ' h₀' h₁' := by
  refine HoPoint.arrow_injective ((IsPinned.arrow_face hW θ hx hy _).trans ?_)
  rw [HoPoint.arrow_pathCell, HoPoint.arrow_pathCell, HoArrow.map_map, ← constMap_naturality,
    ← HoArrow.map_map, pathArrow_map, hγ]

end HigherCat.Bridge
