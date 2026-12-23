/-
Squares out of the long sides of triangles, as arrows out of their last sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.FusionFieldTheory.Proofs.Components.SpineLifting
import Canon.FusionFieldTheory.Proofs.RotationSphere.MiddleWitnesses
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Arrows out of the last sides of triangles

Let a family of triangles of an injectively fibrant diagram have a constant first side which is
joined to a degenerate one by a path fixing its last vertex, and let squares start at the long
sides and end at a constant row. Then the last sides, with any constant pins of their ends, carry
arrows of pinned rows into a pinned row over that constant one. The arrow is the square, moved
along a homotopy of triangles from the given ones to the degenerate ones on their last sides.

## Main results

* `FusionFieldTheory.RotationSphere.exists_triangleHomotopy`: the homotopy of triangles.
* `FusionFieldTheory.RotationSphere.exists_arrowsInto_of_triangle`: the arrows.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (diagramCells fibration_pinnedι_app)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {Z : Local.Diagram 2} {S : SSet.{0}}

/-- The degenerate triangle on an edge, with degenerate first side. -/
abbrev firstDegenerate (Z : Local.Diagram 2) :
    (diagramCells Z _⦋1⦌) _⦋0⦌ ⟶ (diagramCells Z _⦋2⦌) _⦋0⦌ :=
  ((diagramCells Z).map (SimplexCategory.σ (0 : Fin 2)).op).app (op ⦋0⦌)

/-- Faces of the degenerate triangle. -/
theorem firstDegenerate_sideFace (j : Fin 3) {θ : ⦋1⦌ ⟶ ⦋1⦌}
    (hθ : SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin 2) = θ) :
    firstDegenerate Z ≫ sideFace Z 1 j = ((diagramCells Z).map θ.op).app (op ⦋0⦌) := by
  rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, hθ]

/-- **Homotopies of triangles.** Triangles whose first side is constant, and joined to a
degenerate edge by a path fixing its last vertex, move to the degenerate triangles on their last
sides, which stay fixed. -/
theorem exists_triangleHomotopy (hF : Canon.IsInjectivelyFibrant Z)
    (hS : IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj (op ⦋0⦌)))
    (T : S ⟶ (diagramCells Z _⦋2⦌) _⦋0⦌) (γ : Δ[1] ⟶ (diagramCells Z _⦋1⦌) _⦋0⦌)
    {f : ((diagramCells Z _⦋1⦌) _⦋0⦌) _⦋0⦌} {z : ((diagramCells Z _⦋0⦌) _⦋0⦌) _⦋0⦌}
    (hT : T ≫ sideFace Z 1 2 = SSet.const f)
    (hTz : T ≫ sideFace Z 1 0 ≫ endMap Z 1 0 = SSet.const z)
    (hγ₀ : intervalVertex 0 ≫ γ = SSet.const f)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const
      ((((diagramCells Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app _ z))
    (hγv : γ ≫ endMap Z 1 1 = SSet.const z) :
    ∃ G : Δ[1] ⊗ S ⟶ (diagramCells Z _⦋2⦌) _⦋0⦌,
      pathSpace.incl S 0 ≫ G = T ∧
        pathSpace.incl S 1 ≫ G = T ≫ sideFace Z 1 0 ≫ firstDegenerate Z ∧
        G ≫ sideFace Z 1 2 = fst _ _ ≫ γ ∧
        G ≫ sideFace Z 1 0 = snd _ _ ≫ T ≫ sideFace Z 1 0 := by
  let τ := T ≫ sideFace Z 1 0
  let v : Δ[1] ⊗ S ⟶ pullback (endMap Z 1 1) (endMap Z 1 0) :=
    pullback.lift (fst _ _ ≫ γ) (snd _ _ ≫ τ) (by
      rw [Category.assoc, hγv, Category.assoc, Category.assoc, hTz, SSet.comp_const,
        SSet.comp_const])
  have hincl : ∀ (i : Fin 2) {B : SSet.{0}} (a : Δ[1] ⟶ B),
      pathSpace.incl S i ≫ fst Δ[1] S ≫ a =
        SSet.stdSimplex.isTerminalObj₀.from S ≫ intervalVertex i ≫ a := fun i B a => by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a) ((lift_fst _ _).trans (SSet.comp_const _ _).symm)
  have hsnd : ∀ (i : Fin 2) {B : SSet.{0}} (a : S ⟶ B),
      pathSpace.incl S i ≫ snd Δ[1] S ≫ a = a := fun i B a => by
    rw [← Category.assoc]
    exact (congrArg (· ≫ a) (lift_snd _ _)).trans (Category.id_comp a)
  let ends : Fin 2 → (S ⟶ (diagramCells Z _⦋2⦌) _⦋0⦌) := ![T, τ ≫ firstDegenerate Z]
  obtain ⟨G, hG, hGv⟩ := SSet.exists_lift_of_family (rlp_spineRestrict 1 hF hS)
    (fun i : Fin 2 => pathSpace.incl S i) ends v
    (fun i => by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, spineRestrict, pullback.lift_fst,
          hincl]
        fin_cases i
        · exact hT.trans ((congrArg (_ ≫ ·) hγ₀).trans (SSet.comp_const _ _)).symm
        · refine Eq.trans ?_ ((congrArg (_ ≫ ·) hγ₁).trans (SSet.comp_const _ _)).symm
          change (τ ≫ firstDegenerate Z) ≫ sideFace Z 1 2 = _
          have e : firstDegenerate Z ≫ sideFace Z 1 2 = endMap Z 1 0 ≫
              ((diagramCells Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) := by
            rw [firstDegenerate_sideFace 2 rfl, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp,
              show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
                SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
          rw [Category.assoc, e, ← Category.assoc, show τ ≫ endMap Z 1 0 = SSet.const z from
            (Category.assoc _ _ _).trans hTz, SSet.const_comp]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, spineRestrict, pullback.lift_snd,
          hsnd]
        fin_cases i
        · rfl
        · change (τ ≫ firstDegenerate Z) ≫ sideFace Z 1 0 = τ
          rw [Category.assoc, firstDegenerate_sideFace 0
            (show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by decide),
            op_id, CategoryTheory.Functor.map_id]
          exact Category.comp_id τ)
    (fun i j n w w' h => by
      obtain rfl : i = j := congrArg (fun r : (Δ[1] : SSet.{0}).obj n =>
        SSet.stdSimplex.asOrderHom r 0) (congrArg Prod.fst h)
      obtain rfl : w = w' := congrArg Prod.snd h
      rfl)
  refine ⟨G, hG 0, (hG 1).trans (Category.assoc _ _ _), ?_, ?_⟩
  · exact (congrArg (G ≫ ·) (pullback.lift_fst _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) hGv).trans (pullback.lift_fst _ _ _)))
  · exact (congrArg (G ≫ ·) (pullback.lift_snd _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd _ _) hGv).trans (pullback.lift_snd _ _ _)))

/-- **Arrows out of the last sides of triangles.** The squares `Q` from the long sides of the
triangles `T` to the constant row `e`, with degenerate sides, give arrows from pins `τ` of the
last sides into a pinned row over `e`: `Φ` has the square pinned by degeneracy and the path given
by the long sides along a homotopy of triangles. -/
theorem exists_arrowsInto_of_triangle (hF : Canon.IsInjectivelyFibrant Z)
    (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))
    (hS : IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj (op ⦋0⦌)))
    (T : S ⟶ (diagramCells Z _⦋2⦌) _⦋0⦌) (γ : Δ[1] ⟶ (diagramCells Z _⦋1⦌) _⦋0⦌)
    {f e : ((diagramCells Z _⦋1⦌) _⦋0⦌) _⦋0⦌} {x : ((diagramCells Z _⦋0⦌) _⦋0⦌) _⦋0⦌}
    (y : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋0⦌) _⦋0⦌)
    (hT : T ≫ sideFace Z 1 2 = SSet.const f) (hfx : (endMap Z 1 0).app _ f = x)
    (hγ₀ : intervalVertex 0 ≫ γ = SSet.const f)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const
      ((((diagramCells Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app _
        ((((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y 0))))
    (hγv : γ ≫ endMap Z 1 1 = SSet.const
      ((((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y 0)))
    (τ : S ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌)
    (hτ : τ ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) = T ≫ sideFace Z 1 0)
    (hτv : ∀ i : Fin 2,
      τ ≫ vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i = SSet.const (y i))
    (Q : S ⟶ (diagramCells Z _⦋1⦌) _⦋1⦌)
    (hQ₀ : Q ≫ (diagramCells Z _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = T ≫ sideFace Z 1 1)
    (hQ₁ : Q ≫ (diagramCells Z _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const e)
    (hQv : ∀ i : Fin 2, Q ≫ vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋1⦌) i = SSet.const
      (((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _
        (![x, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y 1)] i)))
    (he : ∀ i : Fin 2, (endMap Z 1 i).app _ e =
      ![x, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y 1)] i) :
    ∃ (q : ((pinned (diagramCells Z) _⦋0⦌) _⦋0⦌) _⦋0⦌)
      (d : ((pinned (diagramCells Z) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (Φ : S ⟶ arrowsInto (pinned (diagramCells Z) _⦋1⦌) d)
      (G : Δ[1] ⊗ S ⟶ (diagramCells Z _⦋2⦌) _⦋0⦌)
      (H : Δ[1] ⊗ S ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌),
      Φ ≫ hoPullback.snd _ _ = τ ∧
      (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d = e ∧
      (∀ i : Fin 2, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
        ![q, y 1] i) ∧
      Φ ≫ hoPullback.fst _ _ ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌) = Q ∧
      (∀ i : Fin 2,
        Φ ≫ hoPullback.fst _ _ ≫ vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i =
          SSet.const (((pinned (diagramCells Z) _⦋0⦌).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q, y 1] i))) ∧
      Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)) ∧
      H ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) = G ≫ sideFace Z 1 1 ∧
      pathSpace.incl S 0 ≫ G = T ∧
      pathSpace.incl S 1 ≫ G = T ≫ sideFace Z 1 0 ≫ firstDegenerate Z ∧
      G ≫ sideFace Z 1 2 = fst _ _ ≫ γ ∧
      G ≫ sideFace Z 1 0 = snd _ _ ≫ T ≫ sideFace Z 1 0 ∧
      H ≫ vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
        SSet.const (y 1) ∧
      SSet.π₀.mk q = SSet.π₀.mk (y 0) := by
  let P := pinned (diagramCells Z)
  have hci : ∀ {B : SSet.{0}} {a b : B _⦋0⦌}, (SSet.const a : Δ[0] ⟶ B) = SSet.const b → a = b :=
    fun {B a b} h => by
      simpa [const_app_vertex] using
        congrArg (fun k => k.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) h
  let ι₀ := ((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have : Fibration ι₀ := fibration_pinnedι_app hrows _ _
  have hend : ∀ i : Fin 2, T ≫ sideFace Z 1 0 ≫ endMap Z 1 i =
      SSet.const (ι₀.app _ (y i)) := fun i => by
    rw [← Category.assoc, ← hτ, Category.assoc, ← pinnedι_vertexApp, ← Category.assoc, hτv,
      SSet.const_comp]
  obtain ⟨G, hG₀, hG₁, hG₂, hGt⟩ := exists_triangleHomotopy hF hS T γ hT (hend 0) hγ₀ hγ₁ hγv
  -- the pins of the first vertex along the path
  obtain ⟨g, hg₁, hg⟩ := Canon.exists_lift_edgeHom ι₀ (SSet.const (y 0)) 0 (γ ≫ endMap Z 1 0) (by
    rw [SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc, hγ₁, SSet.const_comp, SSet.const_comp,
      ← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]
    rfl)
  rw [SSet.stdSimplex.δ_zero_eq_const] at hg₁
  let q := SSet.yonedaEquiv (intervalVertex 0 ≫ g)
  have hg₀ : intervalVertex 0 ≫ g = SSet.const q := eq_const_yonedaEquiv _
  have hqx : ι₀.app _ q = x := by
    refine hci ?_
    rw [← SSet.const_comp, ← hg₀, Category.assoc, hg, ← Category.assoc, hγ₀, SSet.const_comp, hfx]
  have hside : ∀ (j : Fin 3) (i : Fin 2) (v : Fin 3), (SimplexCategory.δ j).toOrderHom i = v →
      sideFace Z 1 j ≫ endMap Z 1 i = vertexApp (diagramCells Z) (op ⦋2⦌) (op ⦋0⦌) v :=
    fun j i v e => by
      subst e
      exact face_vertexApp (op ⦋2⦌) (op ⦋0⦌) (a' := op ⦋1⦌) (SimplexCategory.δ j) (diagramCells Z) i
  -- the pinned long sides along the homotopy
  obtain ⟨H, hH, hHv⟩ := exists_pinned_lift (Y := diagramCells Z) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (G ≫ sideFace Z 1 1) ![fst _ _ ≫ g, SSet.const (y 1)] fun v => by
    fin_cases v
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (G ≫ ·) (hside 1 0 0 rfl))).symm
      rw [← hside 2 0 0 rfl, ← Category.assoc G, hG₂, Category.assoc, ← hg]
      exact Category.assoc _ _ _
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (G ≫ ·) (hside 1 1 2 rfl))).symm
      rw [← hside 0 1 2 rfl, ← Category.assoc G, hGt, Category.assoc, Category.assoc, hend,
        SSet.comp_const]
      exact SSet.const_comp _ _
  have hincl : ∀ (i : Fin 2) {B : SSet.{0}} (a : Δ[1] ⟶ B),
      pathSpace.incl S i ≫ fst Δ[1] S ≫ a =
        SSet.stdSimplex.isTerminalObj₀.from S ≫ intervalVertex i ≫ a := fun i B a => by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a) ((lift_fst _ _).trans (SSet.comp_const _ _).symm)
  have hH₁ : pathSpace.incl S 1 ≫ H = τ := by
    refine pinned_hom_ext ?_ fun v => ?_
    · rw [Category.assoc, hH, ← Category.assoc, hG₁, hτ, Category.assoc, Category.assoc,
        firstDegenerate_sideFace 1
          (show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by decide),
        op_id, CategoryTheory.Functor.map_id]
      exact congrArg (T ≫ ·) (Category.comp_id _)
    · rw [Category.assoc, hHv, hτv]
      fin_cases v
      · exact (hincl 1 g).trans ((congrArg (_ ≫ ·) hg₁).trans (SSet.comp_const _ _))
      · exact SSet.comp_const _ _
  -- the pinned squares
  let deg := (P _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have hdeg : ∀ w : (P _⦋0⦌ _⦋0⦌) _⦋0⦌,
      (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ (deg.app _ w) =
        ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (ι₀.app _ w) :=
    fun w => congrArg (fun k => k.app _ w) (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).naturality
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
  obtain ⟨Q', hQ', hQ'v⟩ := exists_pinned_lift (Y := diagramCells Z) (a := op ⦋1⦌) (b := op ⦋1⦌)
    Q ![SSet.const (deg.app _ q), SSet.const (deg.app _ (y 1))] fun v => by
    fin_cases v
    · refine (SSet.const_comp _ _).trans (Eq.trans ?_ (hQv 0).symm)
      exact congrArg SSet.const ((hdeg q).trans (congrArg _ hqx))
    · exact (SSet.const_comp _ _).trans ((congrArg SSet.const (hdeg (y 1))).trans (hQv 1).symm)
  have hrow : ∀ i v : Fin 2, Q' ≫ (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
      vertexApp P (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (![q, y 1] v) := fun i v => by
    have e : (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
        vertexApp P (op ⦋1⦌) (op ⦋0⦌) v = vertexApp P (op ⦋1⦌) (op ⦋1⦌) v ≫
          (P _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op :=
      (P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).naturality _
    have h₁ : ∀ w : (P _⦋0⦌ _⦋0⦌) _⦋0⦌,
        ((P _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ (deg.app _ w) = w :=
      fun w => by
        rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
          Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
            (𝟙 _), op_id, CategoryTheory.Functor.map_id]
        rfl
    rw [e, ← Category.assoc, hQ'v]
    fin_cases v <;> exact (SSet.const_comp _ _).trans (congrArg SSet.const (h₁ _))
  obtain ⟨D, hD, hDv⟩ := exists_pinned_lift (Y := diagramCells Z) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (SSet.const e : Δ[0] ⟶ _) ![SSet.const q, SSet.const (y 1)] fun v => by
    rw [SSet.const_comp]
    fin_cases v
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const (hqx.trans (he 0).symm))
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const (he 1).symm)
  let d := SSet.yonedaEquiv D
  have hd : D = SSet.const d := eq_const_yonedaEquiv D
  have hdv : ∀ v : Fin 2, (vertexApp P (op ⦋1⦌) (op ⦋0⦌) v).app _ d = ![q, y 1] v := fun v => by
    refine hci ?_
    rw [← SSet.const_comp, ← hd, hDv]
    fin_cases v <;> rfl
  have hde : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d = e := by
    refine hci ?_
    rw [← SSet.const_comp, ← hd, hD]
  have hrow₀ : Q' ≫ (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      pathSpace.incl S 0 ≫ H := by
    refine pinned_hom_ext ?_ fun v => ?_
    · rw [Category.assoc, ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).naturality, ← Category.assoc,
        hQ', hQ₀, Category.assoc, hH, ← Category.assoc, hG₀]
    · rw [Category.assoc, hrow, Category.assoc, hHv]
      fin_cases v
      · exact ((hincl 0 g).trans ((congrArg (_ ≫ ·) hg₀).trans (SSet.comp_const _ _))).symm
      · exact (SSet.comp_const _ _).symm
  have hrow₁ : Q' ≫ (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const d := by
    refine pinned_hom_ext ?_ fun v => ?_
    · rw [Category.assoc, ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).naturality, ← Category.assoc,
        hQ', hQ₁, SSet.const_comp, hde]
    · rw [Category.assoc, hrow, SSet.const_comp, hdv]
  let p : S ⟶ pathSpace ((P _⦋1⦌) _⦋0⦌ ⊗ (P _⦋1⦌) _⦋0⦌) :=
    MonoidalClosed.curry (lift H (SSet.const d))
  have hp : ∀ i, p ≫ pathSpace.ev _ i = lift (pathSpace.incl S i ≫ H) (SSet.const d) := fun i => by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, SSet.comp_const]
  let Φ : S ⟶ arrowsInto (P _⦋1⦌) d := hoPullback.mk Q' τ p
    (by rw [hp, arrowEnds, comp_lift, hrow₀, hrow₁])
    (by rw [hp, hH₁, comp_lift, Category.comp_id, SSet.comp_const])
  refine ⟨q, d, Φ, G, H, hoPullback.mk_snd _ _ _ _ _, hde, hdv, ?_, fun i => ?_,
    hoPullback.mk_path _ _ _ _ _, hH, hG₀, hG₁, hG₂, hGt, hHv 1, ?_⟩
  · rw [← Category.assoc, hoPullback.mk_fst, hQ']
  · rw [← Category.assoc, hoPullback.mk_fst, hQ'v]
    fin_cases i <;> rfl
  · have h := SSet.π₀.sound (edgeOfEndpoints g hg₀ hg₁)
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h

end FusionFieldTheory.RotationSphere
