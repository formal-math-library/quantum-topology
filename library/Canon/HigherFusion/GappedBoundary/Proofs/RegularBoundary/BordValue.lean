import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.TargetValue

/-!
# Values of symmetric monoidal functors at vertices of every level

## Main definitions

* `HigherFusion.bordValue`: the value at a vertex.

## Main results

* `HigherFusion.π₀_mk_bordValue_congr`, `HigherFusion.π₀_mk_bordValue_map`,
  `HigherFusion.π₀_mk_bordValue_push`: values respect paths and structure maps, up to paths.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram

noncomputable section

namespace HigherFusion

section Values

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The value of a symmetric monoidal functor at a vertex of any level. -/
def bordValue (Z : (symmMonoidalFun A B).Obj) {m : SegalGamma}
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (p : ((A.obj m).obj K) _⦋0⦌) : ((B.obj m).obj K) _⦋0⦌ :=
  (coherentNat.evalAt (F := objectsDiagram A) (G := Functor.uncurry.obj B)
    ((m, K) : SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) (withCell (A := A) (d := (m, K)) p)).app
      (op ⦋0⦌) Z

/-- Over `⟨1⟩` it is the evaluation. -/
theorem bordValue_one (Z : (symmMonoidalFun A B).Obj) {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    bordValue Z p = (symmMonoidalFun.evalAt B K p).app (op ⦋0⦌) Z :=
  rfl

/-- Vertices in one component have values in one component. -/
theorem π₀_mk_bordValue_congr (Z : (symmMonoidalFun A B).Obj) {m : SegalGamma}
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} {p q : ((A.obj m).obj K) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    SSet.π₀.mk (bordValue Z p) = SSet.π₀.mk (bordValue Z q) := by
  have hc := CobordismLow.DimensionOne.evalAt_eq_of_π₀_mk_eq
    (F := objectsDiagram A) (G := Functor.uncurry.obj B) ((m, K) : SegalGamma × _)
    (x := withCell (A := A) (d := (m, K)) p) (y := withCell (A := A) (d := (m, K)) q)
    (congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.lift (X := (A.obj m).obj K) (𝟙 _)
      (SSet.const (Y := ((NUpleSimplicialSpace.cell.{0} 3).obj (zeroIndex 3)).obj K)
        (ULift.up (Quot.mk _ (toZero K.unop)))))) h)
  exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hc) (SSet.π₀.mk Z)

/-- Values commute with the maps between levels, up to paths. -/
theorem π₀_mk_bordValue_map (Z : (symmMonoidalFun A B).Obj) {m : SegalGamma}
    {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K') (p : ((A.obj m).obj K) _⦋0⦌) :
    SSet.π₀.mk (bordValue Z (((A.obj m).map φ).app (op ⦋0⦌) p)) =
      SSet.π₀.mk (((B.obj m).map φ).app (op ⦋0⦌) (bordValue Z p)) := by
  let α : ((m, K) : SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ (m, K') := Prod.mkHom (𝟙 m) φ
  have hG : (Functor.uncurry.obj B).map α = (B.obj m).map φ := by
    show (B.map (𝟙 m)).app _ ≫ (B.obj m).map φ = _
    rw [B.map_id]
    exact Category.id_comp _
  have hx : ((objectsDiagram A).map α).app (op ⦋0⦌) (withCell (A := A) (d := (m, K)) p) =
      withCell (A := A) (d := (m, K')) (((A.obj m).map φ).app (op ⦋0⦌) p) := by
    refine Prod.ext ?_ (congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _))
    show ((A.map (𝟙 m)).app _ ≫ (A.obj m).map φ).app _ p = _
    rw [A.map_id]
    rfl
  have h := π₀_evalAt_map α (F := objectsDiagram A) (G := Functor.uncurry.obj B)
    (withCell (A := A) (d := (m, K)) p) Z
  rw [hx, hG] at h
  exact h.symm

/-- Values commute with the maps of `Γ`, up to paths. -/
theorem π₀_mk_bordValue_push (Z : (symmMonoidalFun A B).Obj) {m m' : SegalGamma} (g : m ⟶ m')
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (p : ((A.obj m).obj K) _⦋0⦌) :
    SSet.π₀.mk (bordValue Z (((A.map g).app K).app (op ⦋0⦌) p)) =
      SSet.π₀.mk (((B.map g).app K).app (op ⦋0⦌) (bordValue Z p)) := by
  let α : ((m, K) : SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ (m', K) := Prod.mkHom g (𝟙 K)
  have hG : (Functor.uncurry.obj B).map α = (B.map g).app K := by
    show (B.map g).app _ ≫ (B.obj m').map (𝟙 K) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hx : ((objectsDiagram A).map α).app (op ⦋0⦌) (withCell (A := A) (d := (m, K)) p) =
      withCell (A := A) (d := (m', K)) (((A.map g).app K).app (op ⦋0⦌) p) := by
    refine Prod.ext ?_ (congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _))
    show ((A.map g).app _ ≫ (A.obj m').map (𝟙 K)).app _ p = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  have h := π₀_evalAt_map α (F := objectsDiagram A) (G := Functor.uncurry.obj B)
    (withCell (A := A) (d := (m, K)) p) Z
  rw [hx, hG] at h
  exact h.symm

end Values

end HigherFusion
