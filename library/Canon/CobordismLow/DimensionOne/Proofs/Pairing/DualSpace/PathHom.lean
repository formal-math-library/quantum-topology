import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathClass
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SquareTriangle

/-!
# Composition of path morphisms

The morphisms of paths of objects compose along triangles, so they are isomorphisms.

## Main results

* `CobordismLow.DimensionOne.pathHom_comp`: composition along a triangle.
* `CobordismLow.DimensionOne.exists_pathHom_comp_eq_id`: inverses.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DimensionOne

/-- The bottom side of the square goes to the first edge of the triangle. -/
theorem lift_id_const_zero_squareToTriangle :
    lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
        SSet.squareToTriangle =
      SSet.stdSimplex.δ 2 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((if (x i : Fin 2) = 0 then 0 else (0 : Fin 2).succ) : Fin 3).val =
    ((2 : Fin 3).succAbove (x i : Fin 2)).val
  generalize (x i : Fin 2) = c
  fin_cases c <;> rfl

/-- The top side of the square goes to the long edge of the triangle. -/
theorem lift_id_const_one_squareToTriangle :
    lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
        SSet.squareToTriangle =
      SSet.stdSimplex.δ 1 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((if (x i : Fin 2) = 0 then 0 else (1 : Fin 2).succ) : Fin 3).val =
    ((1 : Fin 3).succAbove (x i : Fin 2)).val
  generalize (x i : Fin 2) = c
  fin_cases c <;> rfl

/-- The first side of the square goes to the first vertex of the triangle. -/
theorem lift_const_zero_id_squareToTriangle :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{0})) ≫
        SSet.squareToTriangle =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  rfl

/-- The last side of the square goes to the last edge of the triangle. -/
theorem lift_const_one_id_squareToTriangle :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{0})) ≫
        SSet.squareToTriangle =
      SSet.stdSimplex.δ 0 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((x i : Fin 2).succ : Fin 3).val = ((0 : Fin 3).succAbove (x i : Fin 2)).val
  generalize (x i : Fin 2) = c
  fin_cases c <;> rfl

/-- The first vertex of the first edge of the triangle is its first vertex. -/
theorem intervalVertex_zero_comp_δ_two :
    intervalVertex 0 ≫ SSet.stdSimplex.δ (2 : Fin 3) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[2]) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  rfl

/-- A point with a path moves, along a further path, to the point with a path that closes a
triangle with the two. -/
theorem pathEquiv_mk_of_triangle {A Z : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex Z]
    (f : A ⟶ Z) (a : A _⦋0⦌) (γ P P' : Δ[1] ⟶ Z) (T : Δ[2] ⟶ Z)
    (hP : SSet.stdSimplex.δ 2 ≫ T = P) (hγ : SSet.stdSimplex.δ 0 ≫ T = γ)
    (hP' : SSet.stdSimplex.δ 1 ≫ T = P') {g₀ g₁ : Δ[0] ⟶ Z}
    (h₀ : g₀ ≫ 𝟙 Z = intervalVertex 0 ≫ γ) (h₁ : g₁ ≫ 𝟙 Z = intervalVertex 1 ≫ γ)
    (c₀ : (SSet.const a : Δ[0] ⟶ A) ≫ f = pathSpace.ofHom P ≫ pathSpace.ev Z 0)
    (c₁ : 𝟙 Δ[0] ≫ g₀ = pathSpace.ofHom P ≫ pathSpace.ev Z 1)
    (d₀ : (SSet.const a : Δ[0] ⟶ A) ≫ f = pathSpace.ofHom P' ≫ pathSpace.ev Z 0)
    (d₁ : 𝟙 Δ[0] ≫ g₁ = pathSpace.ofHom P' ≫ pathSpace.ev Z 1) :
    hoPullback.pathEquiv f γ h₀ h₁
        (SSet.π₀.mk (SSet.yonedaEquiv
          (hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom P) c₀ c₁))) =
      SSet.π₀.mk (SSet.yonedaEquiv
        (hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom P') d₀ d₁)) := by
  have hv : (SSet.const a : Δ[0] ⟶ A) ≫ f =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[2]) ≫ T := by
    rw [c₀, pathSpace.ofHom_ev, ← hP, ← Category.assoc, intervalVertex_zero_comp_δ_two]
  have k₀ : (SSet.const a : Δ[1] ⟶ A) ≫ f =
      MonoidalClosed.curry (SSet.squareToTriangle ≫ T) ≫ pathSpace.ev Z 0 := by
    rw [curry_comp_ev, reassoc_of% lift_const_zero_id_squareToTriangle,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) a, Category.assoc, hv,
      ← Category.assoc, SSet.comp_const]
  have k₁ : 𝟙 Δ[1] ≫ γ = MonoidalClosed.curry (SSet.squareToTriangle ≫ T) ≫ pathSpace.ev Z 1 := by
    rw [curry_comp_ev, reassoc_of% lift_const_one_id_squareToTriangle, hγ, Category.id_comp]
  have e₀ : intervalVertex 0 ≫ hoPullback.mk (f := f) (g := γ) (SSet.const a) (𝟙 Δ[1])
        (MonoidalClosed.curry (SSet.squareToTriangle ≫ T)) k₀ k₁ =
      hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom P) c₀ c₁ ≫
        hoPullback.map (f := f) (g := g₀) (f' := f) (g' := γ) (𝟙 A)
          (intervalVertex 0) (𝟙 Z) (by simp) h₀ := by
    rw [hoPullback.mk_map]
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [SSet.comp_const, Category.comp_id]
    · rw [Category.comp_id, Category.id_comp]
    · rw [intervalVertex_comp_curry_ofHom, reassoc_of% lift_id_const_zero_squareToTriangle, hP,
        (ihom (Δ[1] : SSet.{0})).map_id, Category.comp_id]
  have e₁ : intervalVertex 1 ≫ hoPullback.mk (f := f) (g := γ) (SSet.const a) (𝟙 Δ[1])
        (MonoidalClosed.curry (SSet.squareToTriangle ≫ T)) k₀ k₁ =
      hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom P') d₀ d₁ ≫
        hoPullback.map (f := f) (g := g₁) (f' := f) (g' := γ) (𝟙 A)
          (intervalVertex 1) (𝟙 Z) (by simp) h₁ := by
    rw [hoPullback.mk_map]
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [SSet.comp_const, Category.comp_id]
    · rw [Category.comp_id, Category.id_comp]
    · rw [intervalVertex_comp_curry_ofHom, reassoc_of% lift_id_const_one_squareToTriangle, hP',
        (ihom (Δ[1] : SSet.{0})).map_id, Category.comp_id]
  rw [hoPullback.pathEquiv_eq_iff, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← e₀, ← e₁]
  exact π₀_mk_intervalVertex_comp _ 0 1

variable {X : NUpleSimplicialSpace.{0} 1} [SSet.KanComplex (X.zeroSlice _⦋1⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)]

/-- The morphism of a path is the class of a degenerate arrow with the path at its target. -/
theorem pathHom_eq {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) :
    pathHom p h₀ h₁ = classHom (SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) (SSet.const (X.objZero x)) p
      (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
      (by rw [h₀, mapSpace.edgeTarget_σ]) h₁))) :=
  congrArg classHom (HoPoint.pathEquiv_mk_point_eq _ (mapSpace.edgeSource_σ _ _)
    (mapSpace.edgeTarget_σ _ _) _ _ _ _ _ _)

variable [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))]

/-- The morphisms of the short sides of a triangle of objects compose to that of the long one. -/
theorem pathHom_comp (hX : IsSegalSpace X.zeroSlice) {x y z : X.Obj}
    (T : Δ[2] ⟶ X.zeroSlice _⦋0⦌) (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : SSet.stdSimplex.δ 2 ≫ T = p) (hq : SSet.stdSimplex.δ 0 ≫ T = q)
    (hr : SSet.stdSimplex.δ 1 ≫ T = r)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero z))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero x))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z)) :
    pathHom p hp₀ hp₁ ≫ pathHom q hq₀ hq₁ = pathHom r hr₀ hr₁ := by
  rw [pathHom_eq p hp₀ hp₁, pathHom_eq r hr₀ hr₁,
    ← pathHom_comp_classHom hX (SSet.const (X.objZero x)) q (SSet.comp_const _ _)
      (SSet.comp_const _ _) hq₀ hq₁, pathHom_const, Category.id_comp]
  exact congrArg classHom (pathEquiv_mk_of_triangle _ _ _ _ _ (lift (SSet.const (X.objZero x)) T)
    (by rw [comp_lift, hp, SSet.comp_const]) (by rw [comp_lift, hq, SSet.comp_const])
    (by rw [comp_lift, hr, SSet.comp_const]) _ _ _ _ _ _)

/-- The morphism of a path has the morphism of a path as right inverse. -/
theorem exists_pathHom_comp_eq_id (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) :
    ∃ (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (k₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y))
      (k₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero x)),
      pathHom p h₀ h₁ ≫ pathHom q k₀ k₁ = 𝟙 _ := by
  have := hX.1 0
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), Δ[1] ⟶ X.zeroSlice _⦋0⦌ := fun j _ =>
    if j = 1 then SSet.const (X.objZero x) else p
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change SSet.stdSimplex.δ 1 ≫ SSet.const (X.objZero x) = SSet.stdSimplex.δ 1 ≫ p
    rw [SSet.comp_const, SSet.stdSimplex.δ_one_eq_const]
    exact h₀.symm
  obtain ⟨T, hT⟩ := hf.exists_lift_of_kanComplex
  have t₁ : SSet.stdSimplex.δ 1 ≫ T = SSet.const (X.objZero x) := hT 1 (by decide)
  have t₂ : SSet.stdSimplex.δ 2 ≫ T = p := hT 2 (by decide)
  have k₀ : intervalVertex 0 ≫ SSet.stdSimplex.δ 0 ≫ T = SSet.const (X.objZero y) := by
    rw [← h₁, ← t₂]
    have := SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)
    rw [intervalVertex, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      ← SSet.stdSimplex.δ_zero_eq_const]
    exact ((reassoc_of% this) T).symm
  have k₁ : intervalVertex 1 ≫ SSet.stdSimplex.δ 0 ≫ T = SSet.const (X.objZero x) := by
    rw [← SSet.comp_const (intervalVertex 1) (X.objZero x), ← t₁]
    have := SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const]
    exact ((reassoc_of% this) T).symm
  exact ⟨_, k₀, k₁, (pathHom_comp hX T p _ _ t₂ rfl t₁ h₀ h₁ k₀ k₁ (SSet.comp_const _ _)
    (SSet.comp_const _ _)).trans (pathHom_const x)⟩

end CobordismLow.DimensionOne
