import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Theories

/-!
# Edges of the diagonal under the theory of a map of diagonals

A simplex of the diagonal in degree one lies over the multi-index `(1, …, 1)`. The theory of a map
`β` of diagonals has a value at it over that multi-index, and a comparison at its last vertex along
the restriction to the last vertices. These two and the value of `β` bound a triangle.

## Main results

* `CobordismGeneral.diagonalFamily_app_mk₀`, `CobordismGeneral.diagonalFamily_app_mk₁`
* `CobordismGeneral.exists_triangle_diagonalFamily`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CobordismGeneral

open HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {G : SegalGamma ⥤ SSet.{u}}
  (β : A ⋙ classifyingDiagonalFunctor n ⟶ G) {K : SSet.{u}}

/-- On a chain of length zero the theory reads `β` at the first vertices. -/
theorem diagonalFamily_app_mk₀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    {q : SimplexCategoryᵒᵖ} (a : ((A.obj d.1).obj d.2).obj q) (t : (Δ[0] : SSet.{u}).obj q)
    (u : K.obj q) :
    (diagonalFamily β K 0 (ComposableArrows.mk₀ d)).app q (a, t, u) =
      (β.app d.1).app q (((A.obj d.1).map
        (Quiver.Hom.op fun i : Fin n => q.unop.const (d.2.unop i) 0)).app q a) := by
  refine (ConcreteCategory.congr_hom (congr_app (G.map_id d.1) q) _).trans ?_
  refine congrArg ((β.app d.1).app q) ?_
  refine congrArg (fun g : (fun _ : Fin n => q.unop) ⟶ d.2.unop =>
    ((A.obj d.1).map g.op).app q a) ?_
  funext i
  ext x : 3
  rfl

/-- On the restriction to the last vertices of `(1, …, 1)`, along the arrow of the chain, the
theory reads `β` at the simplex itself. -/
theorem diagonalFamily_app_mk₁ (j : SegalGamma)
    (a : ((A.obj j).obj (op fun _ : Fin n => ⦋1⦌)) _⦋1⦌) (u : K _⦋1⦌) :
    let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := (j, op fun _ => ⦋1⦌)
    let d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := (j, op (zeroIndex n))
    let f : d ⟶ d' := (𝟙 j, Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (diagonalFamily β K 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌)
        (a, SSet.stdSimplex.objEquiv.symm (𝟙 _), u) = (β.app j).app (op ⦋1⦌) a := by
  intro d d' f
  refine (ConcreteCategory.congr_hom (congr_app (G.map_id j) (op ⦋1⦌)) _).trans ?_
  refine congrArg ((β.app j).app (op ⦋1⦌)) ?_
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (congr_app ((A.obj j).map_id (op fun _ => ⦋1⦌)) (op ⦋1⦌)) a)
  refine congrArg (fun g : (fun _ : Fin n => ⦋1⦌) ⟶ (fun _ => ⦋1⦌) =>
    ((A.obj j).map g.op).app (op ⦋1⦌) a) ?_
  funext i
  ext x : 3
  fin_cases x <;> rfl

/-- The values of the theory at an edge of the diagonal bound a triangle with that of `β`: the
value over `(1, …, 1)`, then the comparison at the last vertex. -/
theorem exists_triangle_diagonalFamily (j : SegalGamma)
    (e : ((A.obj j).obj (op fun _ : Fin n => ⦋1⦌)) _⦋1⦌) (u : K _⦋1⦌) :
    let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := (j, op fun _ => ⦋1⦌)
    let d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := (j, op (zeroIndex n))
    let f : d ⟶ d' := (𝟙 j, Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    let B := (A.obj j).obj (op fun _ : Fin n => ⦋1⦌)
    ∃ s : (G.obj j) _⦋2⦌,
      (G.obj j).δ 2 s = (diagonalFamily β K 0 (ComposableArrows.mk₀ d)).app (op ⦋1⦌)
          (e, SSet.stdSimplex.const 0 0 _, u) ∧
        (G.obj j).δ 0 s = (diagonalFamily β K 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌)
          (B.σ 0 (B.δ 0 e), SSet.stdSimplex.objEquiv.symm (𝟙 _), u) ∧
        (G.obj j).δ 1 s = (β.app j).app (op ⦋1⦌) e := by
  intro d d' f B
  let p : (fun _ : Fin n => ⦋2⦌) ⟶ fun _ : Fin n => ⦋1⦌ :=
    fun _ => SimplexCategory.σ (0 : Fin 2)
  let s := (β.app j).app (op ⦋2⦌) (((A.obj j).map p.op).app (op ⦋2⦌) (B.σ 1 e))
  have key : ∀ i : Fin 3, (G.obj j).δ i s = (β.app j).app (op ⦋1⦌) (((A.obj j).map
      (Quiver.Hom.op fun _ : Fin n => SimplexCategory.δ i ≫ SimplexCategory.σ (0 : Fin 2))).app
        (op ⦋1⦌) (B.δ i (B.σ 1 e))) := by
    intro i
    refine (NatTrans.naturality_apply (β.app j) (SimplexCategory.δ i).op _).symm.trans
      (congrArg ((β.app j).app (op ⦋1⦌)) ?_)
    let M := (A.obj j).map
      (Quiver.Hom.op (X := fun _ : Fin n => ⦋1⦌) (Y := fun _ : Fin n => ⦋2⦌)
        fun _ => SimplexCategory.δ i)
    change ((A.obj j).obj (op fun _ : Fin n => ⦋1⦌)).map (SimplexCategory.δ i).op
      (M.app (op ⦋2⦌) (((A.obj j).map p.op).app (op ⦋2⦌) (B.σ 1 e))) = _
    refine (congrArg _ (ConcreteCategory.congr_hom
      (congr_app ((A.obj j).map_comp p.op _) (op ⦋2⦌)) _).symm).trans ?_
    exact (NatTrans.naturality_apply ((A.obj j).map (p.op ≫ Quiver.Hom.op
      (X := fun _ : Fin n => ⦋1⦌) (Y := fun _ : Fin n => ⦋2⦌) fun _ => SimplexCategory.δ i))
      (SimplexCategory.δ i).op (B.σ 1 e)).symm
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [key, diagonalFamily_app_mk₀]
    refine congrArg ((β.app j).app (op ⦋1⦌)) (congr_arg₂ (fun g x =>
      ((A.obj j).map (Quiver.Hom.op (X := fun _ : Fin n => ⦋1⦌) g)).app (op ⦋1⦌) x)
        (funext fun _ => ?_) (ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := 1)) e))
    ext x : 3; fin_cases x <;> rfl
  · rw [key, diagonalFamily_app_mk₁]
    refine congrArg ((β.app j).app (op ⦋1⦌)) ?_
    have h : (fun _ : Fin n => SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)) =
        fun _ => 𝟙 ⦋1⦌ := by
      funext _
      ext x : 3; fin_cases x <;> rfl
    rw [h]
    exact (ConcreteCategory.congr_hom (congr_app ((A.obj j).map_id _) (op ⦋1⦌)) _).trans
      (ConcreteCategory.congr_hom (B.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
        (Fin.zero_le _)) e)
  · rw [key]
    refine congrArg ((β.app j).app (op ⦋1⦌)) ?_
    have h : (fun _ : Fin n => SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)) =
        fun _ => 𝟙 ⦋1⦌ := by
      funext _
      ext x : 3; fin_cases x <;> rfl
    rw [h]
    exact (ConcreteCategory.congr_hom (congr_app ((A.obj j).map_id _) (op ⦋1⦌)) _).trans
      (ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := 1)) e)

end CobordismGeneral
