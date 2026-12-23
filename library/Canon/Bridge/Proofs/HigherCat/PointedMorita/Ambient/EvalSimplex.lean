import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily

/-!
# Values of sections over a simplex of the base

A simplex of `X` sends sections over `X` to families over a simplex of values at its last object,
which at a vertex are the values at that vertex pushed along the arrow to the last object.

## Main definitions

* `Canon.NerveSection.evalSimplex`

## Main results

* `Canon.NerveSection.evalSimplex_vertex`
* `Canon.NerveSection.pushSpace_evalSpace`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

/-- Evaluation at a vertex is natural in the diagram. -/
theorem pushSpace_evalSpace (φ : F ⟶ G) (x : X _⦋0⦌) :
    pushSpace (p := p) φ ≫ evalSpace x = evalSpace x ≫ φ.app (chain p x).right := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun (s : NerveSection _ F) ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) k) _).symm

/-- The values of sections over a simplex of `X`. -/
def evalSimplex {n : ℕ} (e : X _⦋n⦌) : sectionSpace p F ⊗ Δ[n] ⟶ F.obj (chain p e).right where
  app k := ↾fun s ↦ (F.map (lastHom p (SSet.stdSimplex.objEquiv s.2).op e)).app k
    ((s.1 : NerveSection (fst X (SSet.stdSimplex.obj k.unop) ≫ p) F).app
      ((X.map (SSet.stdSimplex.objEquiv s.2).op e, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) :
        (X ⊗ SSet.stdSimplex.obj k.unop).obj k))
  naturality k k' g := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨(s : NerveSection _ F), θ⟩ ↦ ?_
    let t := (SSet.stdSimplex.objEquiv θ).op
    let q := fst X (SSet.stdSimplex.obj k.unop) ≫ p
    let z : (X ⊗ SSet.stdSimplex.obj k.unop).obj k :=
      (X.map t e, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
    let t' := (SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map g θ)).op
    have ht : t' = t ≫ g := rfl
    have hz : ((X.map t' e,
        (SSet.stdSimplex.map g.unop).app k' (SSet.stdSimplex.objEquiv.symm (𝟙 k'.unop))) :
        (X ⊗ SSet.stdSimplex.obj k.unop).obj k') = (X ⊗ SSet.stdSimplex.obj k.unop).map g z :=
      Prod.ext (X.map_comp_apply t g e)
        (SSet.stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
          (Category.comp_id g.unop).symm))
    have key : ∀ (y : (X ⊗ SSet.stdSimplex.obj k.unop).obj k')
        (hy : y = (X ⊗ SSet.stdSimplex.obj k.unop).map g z)
        (a : (chain q y).right ⟶ (chain p e).right),
        a = eqToHom (congrArg (fun w ↦ (chain q w).right) hy) ≫ lastHom q g z ≫ lastHom p t e →
        (F.map a).app k' (s.app y) =
          (F.obj _).map g ((F.map (lastHom p t e)).app k (s.app z)) := by
      rintro y rfl a rfl
      rw [eqToHom_refl, Category.id_comp]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) k') _).trans
        ((congrArg ((F.map _).app k') (s.compat g z)).trans
          (NatTrans.naturality_apply (F.map _) g _))
    refine key _ hz _ ?_
    have h := lastHom_comp p t g e
    have hq : lastHom q g z = eqToHom (congrArg (fun w ↦ (chain p w).right) rfl) ≫
        lastHom p g (X.map t e) := (eqToHom_trans_assoc _ _ _).symm
    have hl : ∀ {l : op ⦋n⦌ ⟶ k'} (he : l = t ≫ g),
        lastHom p l e = eqToHom (congrArg (fun l ↦ (chain p (X.map l e)).right) he) ≫
          lastHom p (t ≫ g) e := by
      rintro l rfl
      exact (Category.id_comp _).symm
    refine (hl ht).trans (Eq.trans ?_ (congrArg (eqToHom _ ≫ ·)
      ((((congrArg (· ≫ lastHom p t e) hq).trans (Category.assoc _ _ _)).trans
        (congrArg (eqToHom _ ≫ ·) h)).trans (eqToHom_trans_assoc _ _ _)).symm))
    exact (eqToHom_trans_assoc _ _ _).symm

/-- At a vertex of the simplex these are the values at that vertex pushed to the last object. -/
theorem evalSimplex_vertex {n : ℕ} (e : X _⦋n⦌) (i : Fin (n + 1)) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ evalSimplex (F := F) e =
      evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op e) ≫
        F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op e) := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun (s : NerveSection _ F) ↦ ?_
  let c := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  let b := (SimplexCategory.const k.unop ⦋0⦌ 0).op
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (F.map_comp (lastHom p b (X.map c e)) (lastHom p c e)) k) _)
  refine map_app_congr s (x := ((X.map (c ≫ b) e,
    SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) : (X ⊗ SSet.stdSimplex.obj k.unop).obj k))
    (y := ((X.map b (X.map c e),
    SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) : (X ⊗ SSet.stdSimplex.obj k.unop).obj k))
    (Prod.ext (X.map_comp_apply c b e) rfl) _ _ ?_
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (lastHom_comp p c b e)).symm
  exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _) |>.symm

end Canon.NerveSection
