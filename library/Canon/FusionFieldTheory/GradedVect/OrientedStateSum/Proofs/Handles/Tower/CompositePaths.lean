/-
Paths of objects over paths of a base, concatenated with them.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathGroupoid
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathSquare
import Canon.Lemmas.FusionFieldTheory.FixedPoints.VertexLift

/-!
# Composite paths over composite paths

Two consecutive paths of objects over two consecutive paths of a Kan complex are composed
together: a triangle on the two paths below lifts, along the Kan fibration, to a triangle of
objects on the two paths above.  Its long side lies exactly over the long side below, its
morphism is the composite of the two morphisms, and the cells of the long side below are the
composites of the cells of the two sides.

## Main results

* `FusionFieldTheory.Handles.pathHom_comp_pathHom_of_triangle`: **triangles of objects.**
* `FusionFieldTheory.Handles.exists_compositePath`: **composite paths over composite paths.**
* `FusionFieldTheory.Handles.pathCell_eq_comp_of_triangle`: the cells of the long side below.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra HigherCat
  HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ}

/-- The long side of a triangle starts where the first side starts. -/
theorem intervalVertex_zero_comp_δ_one :
    intervalVertex 0 ≫ SSet.stdSimplex.δ (1 : Fin 3) =
      intervalVertex 0 ≫ (SSet.stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
  refine SSet.yonedaEquiv.injective ?_
  ext k
  fin_cases k
  rfl

/-- The long side of a triangle ends where the last side ends. -/
theorem intervalVertex_one_comp_δ_one :
    intervalVertex 1 ≫ SSet.stdSimplex.δ (1 : Fin 3) =
      intervalVertex 1 ≫ (SSet.stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
  refine SSet.yonedaEquiv.injective ?_
  ext k
  fin_cases k
  rfl

/-- The long side of a triangle has the ends of the two other sides. -/
theorem intervalVertex_comp_long {W : SSet.{0}} (T : Δ[2] ⟶ W) {γ₁ γ₂ : Δ[1] ⟶ W}
    (h₂ : SSet.stdSimplex.δ 2 ≫ T = γ₁) (h₀ : SSet.stdSimplex.δ 0 ≫ T = γ₂) :
    intervalVertex 0 ≫ SSet.stdSimplex.δ 1 ≫ T = intervalVertex 0 ≫ γ₁ ∧
      intervalVertex 1 ≫ SSet.stdSimplex.δ 1 ≫ T = intervalVertex 1 ≫ γ₂ := by
  refine ⟨?_, ?_⟩
  · rw [← h₂, ← Category.assoc, intervalVertex_zero_comp_δ_one, Category.assoc]
  · rw [← h₀, ← Category.assoc, intervalVertex_one_comp_δ_one, Category.assoc]

/-- **A triangle of objects composes the morphisms of its sides.** -/
theorem pathHom_comp_pathHom_of_triangle {X : NUpleSimplicialSpace.{0} (n + 1)} {a b c : X.Obj}
    (T : Δ[2] ⟶ X.obj (op (zeroIndex (n + 1))))
    {K₁ K₂ K : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))}
    (h₂ : SSet.stdSimplex.δ 2 ≫ T = K₁) (h₀ : SSet.stdSimplex.δ 0 ≫ T = K₂)
    (h₁ : SSet.stdSimplex.δ 1 ≫ T = K)
    (a₁ : intervalVertex 0 ≫ K₁ = SSet.const a) (b₁ : intervalVertex 1 ≫ K₁ = SSet.const b)
    (b₂ : intervalVertex 0 ≫ K₂ = SSet.const b) (c₂ : intervalVertex 1 ≫ K₂ = SSet.const c)
    (a₃ : intervalVertex 0 ≫ K = SSet.const a) (c₃ : intervalVertex 1 ≫ K = SSet.const c) :
    pathHom K₁ a₁ b₁ ≫ pathHom K₂ b₂ c₂ = pathHom K a₃ c₃ := by
  have h := pathHom_comp_pathHom_of_square (squareToTriangle ≫ T)
    (q := K₁) (r := K₂) (l := K) (t := SSet.const c) ?_ ?_ ?_ ?_
    a₃ c₃ (SSet.comp_const _ _) (SSet.comp_const _ _) a₁ b₁ b₂ c₂
  · have hid : pathHom (X := X) (a := c) (b := c) (SSet.const c) (SSet.comp_const _ _)
        (SSet.comp_const _ _) = 𝟙 _ := by
      refine Eq.trans ?_ (homMk_degenerateArrow_self (x := c) (SSet.const (X.objZero c))
        (SSet.comp_const _ _) (SSet.comp_const _ _))
      unfold pathHom
      congr 2
      exact SSet.const_comp _ _
    simpa only [hid, Category.comp_id] using h
  -- the sides of the square are the faces of the triangle
  · rw [← h₁, ← Category.assoc]
    refine congrArg (· ≫ T) (SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_))
    ext i : 3
    fin_cases i <;> rfl
  · rw [← Category.assoc, show lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ squareToTriangle =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex 1 ≫ SSet.stdSimplex.δ 0 from ?_,
      Category.assoc, Category.assoc, h₀, c₂, SSet.comp_const]
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_)
    ext i : 3
    fin_cases i <;> rfl
  · rw [← h₂, ← Category.assoc]
    refine congrArg (· ≫ T) (SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_))
    ext i : 3
    fin_cases i <;> rfl
  · rw [← h₀, ← Category.assoc]
    refine congrArg (· ≫ T) (SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_))
    ext i : 3
    fin_cases i <;> rfl

/-- **Composite paths over composite paths.** Consecutive paths of objects over consecutive paths
of a Kan complex have a composite over a composite of those paths, exactly, whose morphism is
the composite of the two morphisms. -/
theorem exists_compositePath {Y : NUpleSimplicialSpace.{0} (n + 1)} {F B : SSet.{0}}
    [SSet.KanComplex F] (q : Y.obj (op (zeroIndex (n + 1))) ⟶ B) [Fibration q] (f : F ⟶ B)
    {x y z : F _⦋0⦌} {a b c : Y.Obj} {γ₁ γ₂ : Δ[1] ⟶ F}
    {K₁ K₂ : Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1)))}
    (x₁ : intervalVertex 0 ≫ γ₁ = SSet.const x) (y₁ : intervalVertex 1 ≫ γ₁ = SSet.const y)
    (y₂ : intervalVertex 0 ≫ γ₂ = SSet.const y) (z₂ : intervalVertex 1 ≫ γ₂ = SSet.const z)
    (a₁ : intervalVertex 0 ≫ K₁ = SSet.const a) (b₁ : intervalVertex 1 ≫ K₁ = SSet.const b)
    (b₂ : intervalVertex 0 ≫ K₂ = SSet.const b) (c₂ : intervalVertex 1 ≫ K₂ = SSet.const c)
    (e₁ : K₁ ≫ q = γ₁ ≫ f) (e₂ : K₂ ≫ q = γ₂ ≫ f) :
    ∃ (U : Δ[2] ⟶ F) (K : Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1))))
      (a₃ : intervalVertex 0 ≫ K = SSet.const a) (c₃ : intervalVertex 1 ≫ K = SSet.const c),
      SSet.stdSimplex.δ 2 ≫ U = γ₁ ∧ SSet.stdSimplex.δ 0 ≫ U = γ₂ ∧
        intervalVertex 0 ≫ SSet.stdSimplex.δ 1 ≫ U = SSet.const x ∧
        intervalVertex 1 ≫ SSet.stdSimplex.δ 1 ≫ U = SSet.const z ∧
        K ≫ q = SSet.stdSimplex.δ 1 ≫ U ≫ f ∧
        pathHom K a₃ c₃ = pathHom K₁ a₁ b₁ ≫ pathHom K₂ b₂ c₂ := by
  -- a triangle below on the two paths
  let u : SSet.Edge x y := (edgeOfEndpoints γ₁ x₁ y₁).ofEq (SSet.yonedaEquiv_const _)
    (SSet.yonedaEquiv_const _)
  let v : SSet.Edge y z := (edgeOfEndpoints γ₂ y₂ z₂).ofEq (SSet.yonedaEquiv_const _)
    (SSet.yonedaEquiv_const _)
  obtain ⟨w, hw⟩ := Canon.PathGroupoid.cls_surjective
    (Canon.PathGroupoid.cls u ≫ Canon.PathGroupoid.cls v)
  obtain ⟨t⟩ := Canon.PathGroupoid.nonempty_compStruct (a := u) (b := v) (c := w) hw.symm
  let U : Δ[2] ⟶ F := SSet.yonedaEquiv.symm t.simplex
  have d₂ : SSet.stdSimplex.δ 2 ≫ U = γ₁ := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
    exact Equiv.symm_apply_apply _ _
  have d₀ : SSet.stdSimplex.δ 0 ≫ U = γ₂ := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
    exact Equiv.symm_apply_apply _ _
  -- lifted along the fibration
  have hB : ∀ j, B.δ j (SSet.yonedaEquiv (U ≫ f)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ U ≫ f) := fun j =>
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm
  obtain ⟨s, hs, hsq⟩ := exists_horn_filler_over q (1 : Fin 3) (SSet.yonedaEquiv (U ≫ f))
    ![SSet.yonedaEquiv K₂, SSet.yonedaEquiv K₂, SSet.yonedaEquiv K₁]
    (fun j hj => by
      rw [hB]
      fin_cases j
      · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
          (e₂.trans ((congrArg (· ≫ f) d₀.symm).trans (Category.assoc _ _ _))))
      · exact absurd rfl hj
      · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
          (e₁.trans ((congrArg (· ≫ f) d₂.symm).trans (Category.assoc _ _ _)))))
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      change SimplicialObject.δ (Y.obj (op (zeroIndex (n + 1)))) (1 : Fin 2) (SSet.yonedaEquiv K₂) =
        SimplicialObject.δ (Y.obj (op (zeroIndex (n + 1)))) (0 : Fin 2) (SSet.yonedaEquiv K₁)
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_zero_eq_const]
      exact congrArg SSet.yonedaEquiv (b₂.trans b₁.symm))
  let V := SSet.yonedaEquiv.symm s
  have V₂ : SSet.stdSimplex.δ 2 ≫ V = K₁ := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hs 2 (by decide)]
    exact Equiv.symm_apply_apply _ _
  have V₀ : SSet.stdSimplex.δ 0 ≫ V = K₂ := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hs 0 (by decide)]
    exact Equiv.symm_apply_apply _ _
  have a₃ : intervalVertex 0 ≫ SSet.stdSimplex.δ 1 ≫ V = SSet.const a :=
    (intervalVertex_comp_long V V₂ V₀).1.trans a₁
  have c₃ : intervalVertex 1 ≫ SSet.stdSimplex.δ 1 ≫ V = SSet.const c :=
    (intervalVertex_comp_long V V₂ V₀).2.trans c₂
  refine ⟨U, SSet.stdSimplex.δ 1 ≫ V, a₃, c₃, d₂, d₀, (intervalVertex_comp_long U d₂ d₀).1.trans x₁,
    (intervalVertex_comp_long U d₂ d₀).2.trans z₂, ?_,
    (pathHom_comp_pathHom_of_triangle V V₂ V₀ rfl a₁ b₁ b₂ c₂ a₃ c₃).symm⟩
  rw [Category.assoc]
  refine congrArg (SSet.stdSimplex.δ 1 ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hsq

/-- **The cells of the long side below** are the composites of those of the two other sides. -/
theorem pathCell_eq_comp_of_triangle {F : SSet.{0}} {Z : SimplicialObject SSet.{0}}
    {hZ : IsSegalSpace Z} (U : Δ[2] ⟶ F) {γ₁ γ₂ : Δ[1] ⟶ F}
    (h₂ : SSet.stdSimplex.δ 2 ≫ U = γ₁) (h₀ : SSet.stdSimplex.δ 0 ≫ U = γ₂) (g : F ⟶ Z _⦋0⦌)
    {p q r : HoPoint hZ} (p₁ : pathEnd (γ₁ ≫ g) 0 = p.point) (q₁ : pathEnd (γ₁ ≫ g) 1 = q.point)
    (q₂ : pathEnd (γ₂ ≫ g) 0 = q.point) (r₂ : pathEnd (γ₂ ≫ g) 1 = r.point)
    (p₃ : pathEnd (SSet.stdSimplex.δ 1 ≫ U ≫ g) 0 = p.point)
    (r₃ : pathEnd (SSet.stdSimplex.δ 1 ≫ U ≫ g) 1 = r.point) :
    HoPoint.pathCell (SSet.stdSimplex.δ 1 ≫ U ≫ g) p₃ r₃ =
      HoPoint.pathCell (γ₁ ≫ g) p₁ q₁ ≫ HoPoint.pathCell (γ₂ ≫ g) q₂ r₂ :=
  (HoPoint.comp_eq_of_pathTriangle (U ≫ g) _ _ _
    (by rw [HoPoint.arrow_pathCell, ← h₂, Category.assoc])
    (by rw [HoPoint.arrow_pathCell, ← h₀, Category.assoc])
    (HoPoint.arrow_pathCell _ _ _)).symm

end FusionFieldTheory.Handles
