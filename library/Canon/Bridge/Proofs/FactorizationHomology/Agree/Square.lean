import Canon.Bridge.Proofs.FactorizationHomology.Agree.Triangle
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# Squares under two paths with a common start

Two paths of sections with a common start over an edge give two squares. If all sides of the one
are equivalences and so are two sides of the other, the fourth side of the other is one after it
is pushed along the edge.

## Main results

* `Canon.NerveSection.isEquivalenceEdge_side_of_commonSource`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The interval as an edge of itself. -/
abbrev wholeInterval : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

theorem σ_δ_wholeInterval (i j : Fin 2) (h : j ≠ i) :
    (Δ[1] : SSet.{0}).σ 0 ((Δ[1] : SSet.{0}).δ i wholeInterval) =
      SSet.stdSimplex.const 1 j _ :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun k ↦ by
      show (SimplexCategory.δ i).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k) = j
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact absurd rfl h)))

theorem σ_eq_map_const (x : X _⦋0⦌) :
    X.σ 0 x = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map f.op x) (Subsingleton.elim _ _)

/-- The side at the first vertex of a square, pushed along the edge, is an equivalence when the
paths start equally, all sides of the first square and two of the second are equivalences. -/
theorem isEquivalenceEdge_side_of_commonSource (hF : ∀ i, SSet.Quasicategory (F.obj i))
    {Es Et : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F} (e : X _⦋1⦌)
    (h₀ : Es.app (m := op ⦋1⦌) (e, SSet.stdSimplex.const 1 0 _) =
      Et.app (m := op ⦋1⦌) (e, SSet.stdSimplex.const 1 0 _))
    (hEt : ∀ x : X _⦋0⦌, InvertsPair Et (X.σ 0 x) wholeInterval)
    (ht : InvertsPair Et e (SSet.stdSimplex.const 1 1 _))
    (hs : InvertsPair Es e (SSet.stdSimplex.const 1 1 _))
    (hy : InvertsPair Es (X.σ 0 (X.δ 0 e)) wholeInterval)
    (ha : (chain p (X.σ 0 (X.δ 1 e))).right = (chain p e).obj 0) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (eqToHom ha ≫ (chain p e).hom)).app _
      (Es.app (m := op ⦋1⦌) (X.σ 0 (X.δ 1 e), wholeInterval)))) := by
  have hb : InvertsPair Et e (SSet.stdSimplex.const 1 0 _) :=
    InvertsPair.congr rfl (σ_δ_wholeInterval 1 0 (by decide))
      ((isEquivalenceEdge_atParam_iff hF hEt).2
        (InvertsPair.congr rfl (σ_δ_wholeInterval 0 1 (by decide)).symm ht))
  have hb' : InvertsPair Es e (SSet.stdSimplex.const 1 0 _) := by
    show SSet.IsEquivalenceEdge_o (SSet.Edge.mk' _)
    rw [h₀]
    exact hb
  have hd := (isEquivalenceEdge_diagonal_iff hF
    (InvertsPair.congr rfl (σ_δ_wholeInterval 1 0 (by decide)).symm hb')).2 hy
  let z : (X ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ := (X.σ 0 e, (Δ[1] : SSet.{0}).σ 1 wholeInterval)
  have h := (isEquivalenceEdge_δ_one_iff hF Es z (InvertsPair.congr
      (X.δ_comp_σ_self_apply (i := 0) e).symm
      ((Δ[1] : SSet.{0}).δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl wholeInterval).symm
      (InvertsPair.congr rfl (σ_δ_wholeInterval 0 1 (by decide)).symm hs))).1
    (InvertsPair.congr (X.δ_comp_σ_succ_apply (i := 0) e).symm
      ((Δ[1] : SSet.{0}).δ_comp_σ_self_apply (i := 1) wholeInterval).symm hd)
  have := isEquivalenceEdge_app (F.map (lastHom p (SimplexCategory.σ 0).op e)) h
  have key : ∀ (y : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌)
      (e₁ : (X ⊗ (Δ[1] : SSet.{0})).δ 2 z = y)
      (ψ : (chain p y.1).right ⟶ (chain p e).right),
      eqToHom (congrArg (fun w ↦ (chain p w.1).right) e₁) ≫ ψ =
        lastHom (fst X (Δ[1] : SSet.{0}) ≫ p) (SimplexCategory.δ (2 : Fin 3)).op z ≫
          lastHom p (SimplexCategory.σ 0).op e →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map ψ).app _ (Es.app (m := op ⦋1⦌) y))) := by
    rintro _ rfl ψ hψ
    rw [eqToHom_refl, Category.id_comp] at hψ
    exact (congrArg (fun f ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (f.app (op ⦋1⦌) (Es.app (m := op ⦋1⦌) ((X ⊗ (Δ[1] : SSet.{0})).δ 2 z)))))
      ((congrArg F.map hψ).trans (F.map_comp _ _))).mpr this
  refine key (X.σ 0 (X.δ 1 e), wholeInterval) (Prod.ext
    (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e)
    ((Δ[1] : SSet.{0}).δ_comp_σ_succ_apply (i := 1) wholeInterval)) _ ?_
  refine Eq.trans ?_ (lastHom_comp p (SimplexCategory.σ 0).op
    (SimplexCategory.δ (2 : Fin 3)).op e).symm
  exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm

end Canon.NerveSection
