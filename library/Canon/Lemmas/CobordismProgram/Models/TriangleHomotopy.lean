import Canon.Lemmas.Quasicategory.MapSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Families of triangles with a constant last edge

A family of triangles of a simplicial set whose last edges are constant gives a homotopy between
the two maps into the mapping space given by the other edges.

## Main results

* `InfinityCat.ProductLocalization.exists_homotopy_of_triangle`: the homotopy.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace InfinityCat.ProductLocalization

/-- The map of the square to the triangle that collapses the edge over `0`: it sends `(i, j)` to
`0` if `i = 0` and to `j + 1` if `i = 1`. -/
def squareToTriangle : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun p => SSet.stdSimplex.objMk
    { toFun := fun t => if SSet.stdSimplex.asOrderHom p.1 t = 0 then 0
        else (SSet.stdSimplex.asOrderHom p.2 t).succ
      monotone' := fun a b hab => by
        have h₁ := (SSet.stdSimplex.asOrderHom p.1).monotone hab
        have h₂ := (SSet.stdSimplex.asOrderHom p.2).monotone hab
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (h₁.trans_eq hb) (Fin.zero_le _)) ha
        · exact Fin.succ_le_succ_iff.2 h₂ }
  naturality _ _ _ := rfl

/-- Restricted to an end of the second factor the collapse of the square is a face of the
triangle. -/
theorem lift_id_const_comp_squareToTriangle (j : Fin 2) :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫
      squareToTriangle = SSet.stdSimplex.δ j.rev.succ := by
  refine SSet.yonedaEquiv.injective ?_
  apply SSet.stdSimplex.ext
  intro t
  fin_cases j <;> fin_cases t <;> rfl

/-- Restricted to the end `0` of the first factor the collapse of the square is constant. -/
theorem lift_const_zero_id_comp_squareToTriangle :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫
      squareToTriangle = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine SSet.yonedaEquiv.injective ?_
  apply SSet.stdSimplex.ext
  intro t
  fin_cases t <;> rfl

/-- Restricted to the end `1` of the first factor the collapse of the square is the last edge. -/
theorem lift_const_one_id_comp_squareToTriangle :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫
      squareToTriangle = SSet.stdSimplex.δ 0 := by
  refine SSet.yonedaEquiv.injective ?_
  apply SSet.stdSimplex.ext
  intro t
  fin_cases t <;> rfl

/-- A family of triangles whose last edge is constant is a homotopy between the two families
of its other edges. -/
theorem exists_homotopy_of_triangle {X : SSet.{v}} {x y : X _⦋0⦌} {A : SSet.{v}}
    (φ φ' : A ⟶ X.mapSpace x y) (T : Δ[2] ⊗ A ⟶ X)
    (h2 : (SSet.stdSimplex.δ 2 ▷ A) ≫ T = SSet.mapSpace.arrows φ)
    (h1 : (SSet.stdSimplex.δ 1 ▷ A) ≫ T = SSet.mapSpace.arrows φ')
    (h0 : (SSet.stdSimplex.δ 0 ▷ A) ≫ T = snd _ _ ≫ SSet.const y) :
    ∃ h : A ⊗ Δ[1] ⟶ X.mapSpace x y, SSet.ι₀ ≫ h = φ ∧ SSet.ι₁ ≫ h = φ' := by
  let R : Δ[1] ⊗ (A ⊗ Δ[1]) ⟶ X :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ squareToTriangle) (snd _ _ ≫ fst _ _) ≫ T
  have hR : ∀ j : Fin 2, ∀ p : A ⟶ A ⊗ Δ[1], p ≫ fst _ _ = 𝟙 A →
      p ≫ snd _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) →
      (Δ[1] ◁ p) ≫ R = (SSet.stdSimplex.δ j.rev.succ ▷ A) ≫ T := fun j p hp₁ hp₂ => by
    rw [← Category.assoc]
    refine congrArg (· ≫ T) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, whiskerRight_fst, ← lift_id_const_comp_squareToTriangle,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ squareToTriangle) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, hp₂, SSet.comp_const, Category.assoc,
          lift_snd, SSet.comp_const]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, hp₁, Category.comp_id, whiskerRight_snd]
  have hends : ∀ (i : Fin 2) (d : (Δ[1] : SSet.{v}) ⟶ Δ[2]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ squareToTriangle = d →
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (A ⊗ Δ[1])) ≫ R =
        (β_ A Δ[1]).hom ≫ (d ▷ A) ≫ T := fun i d hd' => by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ T) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, ← hd', ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ squareToTriangle) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    · simp
  have hR₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A ⊗ Δ[1])) ≫ R =
      SSet.const x := by
    rw [hends 0 _ lift_const_zero_id_comp_squareToTriangle]
    have h := congrArg (fun t => lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      (𝟙 A) ≫ t) h2
    simp only [SSet.mapSpace.lift_const_zero_comp_arrows] at h
    rw [← SSet.comp_const (fst A Δ[1]) x, ← h, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ T) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const, SSet.const_comp]
      rfl
    · simp
  have hR₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A ⊗ Δ[1])) ≫ R =
      SSet.const y := by
    rw [hends 1 _ lift_const_one_id_comp_squareToTriangle, h0, SSet.comp_const, SSet.comp_const]
  refine ⟨SSet.mapSpace.ofArrows R hR₀ hR₁, SSet.mapSpace.hom_ext ?_, SSet.mapSpace.hom_ext ?_⟩
  · rw [SSet.mapSpace.arrows_comp, SSet.mapSpace.arrows_ofArrows,
      hR 0 _ (SSet.ι₀_fst A) (SSet.ι₀_snd A)]
    exact h2
  · rw [SSet.mapSpace.arrows_comp, SSet.mapSpace.arrows_ofArrows,
      hR 1 _ (SSet.ι₁_fst A) (SSet.ι₁_snd A)]
    exact h1

end InfinityCat.ProductLocalization

end
