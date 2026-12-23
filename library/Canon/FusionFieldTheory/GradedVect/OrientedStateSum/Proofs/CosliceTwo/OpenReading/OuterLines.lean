/-
Surfaces of any length with two given disjoint faces above given lines.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CutLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceFibration

/-!
# Surfaces with two given faces

Restriction of lines and of surfaces to two disjoint faces is a Kan fibration.  So two families
of surfaces of the length of the faces, lines of the whole length and homotopies between the lines
of the two families and the faces of the lines come from one family of surfaces with exactly
these faces.  With the outer edges of a string of four vertices as faces, two cut surfaces may so
be chosen with equal outer parts, and a line moves to one with given outer parts.

## Main results

* `FusionFieldTheory.CosliceTwo.fibration_lift_lines_maps`: **lines over two disjoint faces.**
* `FusionFieldTheory.CosliceTwo.exists_outerSurface`: **surfaces with two given faces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.Local (IsTarget)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
  {a b : SimplexCategory}

/-- **Restriction of lines along two disjoint maps is a Kan fibration.** -/
theorem fibration_lift_lines_maps (hT : ∀ n, IsTarget (T.obj n)) (c : Fin 2 → (a ⟶ b))
    [∀ e, IsSplitMono (c e)] (hc : ∀ x y, (c 0).toOrderHom x ≠ (c 1).toOrderHom y) :
    Fibration (lift ((relHom (familyObjUnit T)).map (lineHom (c 0)).op)
      ((relHom (familyObjUnit T)).map (lineHom (c 1)).op)) := by
  let v := fun e : Fin 2 ↦ (lineHom (c e)).op
  have h : ∀ (n : SimplexCategory) (m : ℕ),
      Fibration (lift ((((familyObj T).obj (m : SegalGamma)).curry.obj (op n)).map (v 0))
        ((((familyObj T).obj (m : SegalGamma)).curry.obj (op n)).map (v 1))) := fun n m ↦ by
    simp only [v]
    rw [← total_map m n (c 0), ← total_map m n (c 1)]
    exact Codiagonal.fibration_lift_total_maps (hT _) c hc
  let A := ((familyObj T).obj (1 : ℕ)).curry _⦋0⦌
  let B := ((familyObj T).obj (0 : ℕ)).curry _⦋0⦌
  have := h ⦋1⦌ 1
  have := h ⦋0⦌ 1
  have := h ⦋0⦌ 0
  have : Fibration (lift ((A ⊗ A).map (v 0)) ((A ⊗ A).map (v 1))) :=
    fibration_lift_tensor_map A (v 0) (v 1)
  have : Fibration (lift ((B ⊗ B).map (v 0)) ((B ⊗ B).map (v 1))) :=
    fibration_lift_tensor_map B (v 0) (v 1)
  exact fibration_lift_hoPullback_map _ _ _ _ _ _
    (((familyObj T).obj (1 : ℕ)).ends.naturality (v 0)).symm
    (((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (familyObjUnit T)).app (op ⦋0⦌)).naturality (v 0)).symm
    (((familyObj T).obj (1 : ℕ)).ends.naturality (v 1)).symm
    (((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (familyObjUnit T)).app (op ⦋0⦌)).naturality (v 1)).symm

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)
  {W : SSet.{0}}

/-- **Surfaces with two given faces above given lines**: two families of surfaces of the length of
two disjoint faces with retractions, lines of the whole length and homotopies between their faces
and the lines of the two families come from one family of surfaces with exactly these faces and
a homotopy to the lines with exactly the given ones as faces. -/
theorem exists_outerSurface (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (c : Fin 2 → (a ⟶ b)) [∀ e, IsSplitMono (c e)]
    (hc : ∀ x y, (c 0).toOrderHom x ≠ (c 1).toOrderHom y)
    (y : Fin 2 → (W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op a)))
    (x : W ⟶ (relHom (familyObjUnit (levels Z))).obj (op (lineLevel b)))
    (γ : Fin 2 → (W ⟶ pathSpace ((relHom (familyObjUnit (levels Z))).obj (op (lineLevel a)))))
    (h₀ : ∀ e, γ e ≫ pathSpace.ev _ 0 = y e ≫ lineOfSurface z₀ a)
    (h₁ : ∀ e, γ e ≫ pathSpace.ev _ 1 =
      x ≫ (relHom (familyObjUnit (levels Z))).map (lineHom (c e)).op) :
    ∃ (D : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op b))
      (δ : W ⟶ pathSpace ((relHom (familyObjUnit (levels Z))).obj (op (lineLevel b)))),
      (∀ e, D ≫ (surfaces Z 1 (totalUnitPoint z₀)).map (c e).op = y e) ∧
        δ ≫ pathSpace.ev _ 0 = D ≫ lineOfSurface z₀ b ∧ δ ≫ pathSpace.ev _ 1 = x ∧
          ∀ e, δ ≫ (ihom Δ[1]).map
            ((relHom (familyObjUnit (levels Z))).map (lineHom (c e)).op) = γ e := by
  have hT := fun n ↦ isTarget_levels hZ hZ' n
  let S := surfaces Z 1 (totalUnitPoint z₀)
  let L := relHom (familyObjUnit (levels Z))
  have kS : ∀ n, SSet.KanComplex (S.obj (op n)) := fun n ↦ kanComplex_pairs hT n
  have kL : ∀ n, SSet.KanComplex (L.obj (op (lineLevel n))) := fun n ↦ kanComplex_lines hT n
  have := kanComplex_tensor (S.obj (op a)) (S.obj (op a))
  have := kanComplex_tensor (L.obj (op (lineLevel a))) (L.obj (op (lineLevel a)))
  let p := lift (S.map (c 0).op) (S.map (c 1).op)
  let q := lift (L.map (lineHom (c 0)).op) (L.map (lineHom (c 1)).op)
  have : Fibration p := fibration_lift_surfaces_maps hT _ c hc
  have : Fibration q := fibration_lift_lines_maps hT c hc
  have hsq : ∀ e, S.map (c e).op ≫ lineOfSurface z₀ a =
      lineOfSurface z₀ b ≫ L.map (lineHom (c e)).op := fun e ↦
    lineOfPair_map (constantSimplex_unit z₀) (c e)
  let pc := CartesianMonoidalCategory.prodComparison (ihom (Δ[1] : SSet.{0}))
    (L.obj (op (lineLevel a))) (L.obj (op (lineLevel a)))
  let Γ := lift (γ 0) (γ 1) ≫ inv pc
  have hΓ₀ : Γ ≫ (ihom Δ[1]).map (fst _ _) = γ 0 := by
    have : inv pc ≫ (ihom Δ[1]).map (fst _ _) = fst _ _ := by
      rw [IsIso.inv_comp_eq]
      exact (CartesianMonoidalCategory.prodComparison_fst _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (lift (γ 0) (γ 1) ≫ ·) this).trans
      (CartesianMonoidalCategory.lift_fst _ _))
  have hΓ₁ : Γ ≫ (ihom Δ[1]).map (snd _ _) = γ 1 := by
    have : inv pc ≫ (ihom Δ[1]).map (snd _ _) = snd _ _ := by
      rw [IsIso.inv_comp_eq]
      exact (CartesianMonoidalCategory.prodComparison_snd _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (lift (γ 0) (γ 1) ≫ ·) this).trans
      (CartesianMonoidalCategory.lift_snd _ _))
  have hev : ∀ v, Γ ≫ pathSpace.ev _ v =
      lift (γ 0 ≫ pathSpace.ev _ v) (γ 1 ≫ pathSpace.ev _ v) := fun v ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, ← pathSpace.map_ev, reassoc_of% hΓ₀,
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, ← pathSpace.map_ev, reassoc_of% hΓ₁,
        CartesianMonoidalCategory.lift_snd]
  obtain ⟨D, δ, hD, hδ₀, hδ₁, hδ⟩ := exists_lift_of_square (p := p) (q := q)
    (a := lineOfSurface z₀ b) (a₁ := lineOfSurface z₀ a ⊗ₘ lineOfSurface z₀ a)
    (by simp only [p, q, CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift,
      hsq])
    (isWeakEquivalence_lineOfPair (constantSimplex_unit z₀) hT b)
    (isWeakEquivalence_tensorHom (isWeakEquivalence_lineOfPair (constantSimplex_unit z₀) hT a)
      (isWeakEquivalence_lineOfPair (constantSimplex_unit z₀) hT a))
    (lift (y 0) (y 1)) x Γ
    ((hev 0).trans (by rw [CartesianMonoidalCategory.lift_map, h₀, h₀]))
    ((hev 1).trans (by rw [CartesianMonoidalCategory.comp_lift, h₁, h₁]))
  refine ⟨D, δ, fun e ↦ ?_, hδ₀, hδ₁, fun e ↦ ?_⟩
  · have k₀ := congrArg (· ≫ fst _ _) hD
    have k₁ := congrArg (· ≫ snd _ _) hD
    simp only [p, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd] at k₀ k₁
    fin_cases e
    exacts [k₀, k₁]
  · have k₀ := congrArg (· ≫ (ihom Δ[1]).map (fst _ _)) hδ
    have k₁ := congrArg (· ≫ (ihom Δ[1]).map (snd _ _)) hδ
    simp only [Category.assoc, hΓ₀, hΓ₁, ← Functor.map_comp, q,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] at k₀ k₁
    fin_cases e
    exacts [k₀, k₁]

end FusionFieldTheory.CosliceTwo
