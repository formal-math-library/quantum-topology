import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingRestriction
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.RestrictComposite

/-!
# Composite algebras of a shape in leading directions of length at most one

When the leading indices of a multi-simplex have length at most one, an algebra over the maps into
it is composite exactly when the section of algebras of the shape of the maps into the leading
block that it gives is, with good relative tensor products.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.leadingRestrict_push_unitLeadingGridIso`
* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_leadingAlgebra_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace SegalGamma

variable (r k : ℕ)

/-- Exchanging the blocks through the joined multi-simplex does not depend on their order. -/
theorem gridSplitSwapIso_inv_comp (j : SegalGamma) (b : (MultiSimplex r)ᵒᵖ)
    (x : (MultiSimplex k)ᵒᵖ) :
    (gridSplitSwapIso r k).inv.app (j, (b, x)) ≫ (gridSplitIso r k).hom.app (j, (b, x)) =
      (gridSplitIso k r).inv.app (j, (x, b)) ≫ (gridSplitSwapIso k r).hom.app (j, (x, b)) := by
  refine Hom.ext (funext fun y ↦ ?_)
  obtain ⟨⟨z, d⟩, rfl⟩ := (finProdFinEquiv (m := j.card * ∏ i, (x.unop i).len)
    (n := ∏ i, (b.unop i).len)).surjective y
  obtain ⟨⟨i, c⟩, rfl⟩ := (finProdFinEquiv (m := j.card) (n := ∏ i, (x.unop i).len)).surjective z
  show some (gridSplitEquiv r k j.card b.unop x.unop
      ((gridSplitSwapEquiv r k j.card b.unop x.unop).symm
        (finProdFinEquiv (finProdFinEquiv (i, c), d)))) =
    some (gridSplitSwapEquiv k r j.card x.unop b.unop
      ((gridSplitEquiv k r j.card x.unop b.unop).symm
        (finProdFinEquiv (finProdFinEquiv (i, c), d))))
  have h₁ : (gridSplitSwapEquiv r k j.card b.unop x.unop).symm
      (finProdFinEquiv (finProdFinEquiv (i, c), d)) =
        finProdFinEquiv (i, joinTupleEquiv b.unop x.unop (d, c)) :=
    (Equiv.symm_apply_eq _).2 (gridSplitSwapEquiv_apply r k j.card b.unop x.unop i (d, c)).symm
  have h₂ : (gridSplitEquiv k r j.card x.unop b.unop).symm
      (finProdFinEquiv (finProdFinEquiv (i, c), d)) =
        finProdFinEquiv (i, joinTupleEquiv x.unop b.unop (c, d)) :=
    (Equiv.symm_apply_eq _).2 (gridSplitEquiv_apply k r j.card x.unop b.unop i (c, d)).symm
  rw [h₁, h₂, gridSplitEquiv_apply, gridSplitSwapEquiv_apply]

end SegalGamma

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt gridSplitIso gridSplitSwapIso)

variable (S : SymmetricMonoidalQuasicategory.{u}) {r k : ℕ}

variable (r k) in
/-- Grids beside a unit cell in front are grids at the smash product with its tuples of edges. -/
noncomputable def unitLeadingGridIso (j : SegalGamma) :
    unitJoinLeadingOp r k ⋙ (S.gridDiagram (r + k)).obj j ≅ (S.gridDiagram k).obj
      (SegalGamma.smash.obj (j, (SegalGamma.ofSimplices r).obj (op (one r)))) :=
  NatIso.ofComponents
    (fun x ↦ S.diagram.mapIso ((gridSplitIso r k).app (j, (op (one r), x)))) fun {x x'} f ↦ by
      have h := congrArg S.diagram.map ((gridSplitIso r k).hom.naturality
        (CategoryTheory.Prod.mkHom (𝟙 j) (CategoryTheory.Prod.mkHom (𝟙 (op (one r))) f) :
          (j, (op (one r), x)) ⟶ (j, (op (one r), x'))))
      rw [S.diagram.map_comp, S.diagram.map_comp] at h
      refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·)
        (congrArg (fun a ↦ S.diagram.map (SegalGamma.smash.map a)) (Prod.ext ?_ rfl))))
      · rfl
      · refine Eq.trans (congrArg SegalGamma.smash.map ?_)
          (SegalGamma.smash.map_id (j, (SegalGamma.ofSimplices r).obj (op (one r))))
        exact Prod.ext rfl ((SegalGamma.ofSimplices r).map_id (op (one r)))

variable {j : SegalGamma} {a : MultiSimplex r} {v : MultiSimplex k}
  {T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
    ((S.gridDiagram (r + k)).obj j)}
  {s : NerveSection (nerveMap (Over.forget v).op)
    (((S.shapeAlgebras (leadingShape a)).gridDiagram k).obj j)}
  (hs : S.leadingJoin s = S.leadingBlocks T)

include hs

/-- Beside a unit cell in front a section over the multi-simplex is the value at the vertex over
it. -/
theorem leadingRestrict_push_unitLeadingGridIso (u : one r ⟶ a) :
    (T.leadingRestrict u).push (S.unitLeadingGridIso r k j).hom =
      s.push (S.evalTransform j (leadingShape a) (ComposableArrows.mk₀ (op (Over.mk u)))) := by
  refine NerveSection.ext (funext fun m ↦ funext fun σ ↦ ?_)
  let X := nerve (Over a)ᵒᵖ
  let e : X _⦋0⦌ := ComposableArrows.mk₀ (op (Over.mk u))
  let κ : X.obj m := X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op e
  let t := (s.app σ).1.app
    ((κ, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) : (X ⊗ SSet.stdSimplex.obj m.unop).obj m)
  let x := (NerveSection.chain (nerveMap (Over.forget v).op) σ).right
  have h₁ : (T.leadingRestrict u).app σ =
      ((S.diagram.map ((gridSplitSwapIso r k).inv.app (j, (op (one r), x)))).app m t :) :=
    congrArg (fun R : NerveSection (pairMap (nerveMap (Over.forget v).op) (leadingShape a) ≫
      nerveMap (joinLeadingOp k r)) ((S.gridDiagram (r + k)).obj j) ↦
        R.app ((σ, κ) : (nerve (Over v)ᵒᵖ ⊗ X).obj m)) hs.symm
  have hlast : lastHom (leadingShape a) (SimplexCategory.const m.unop ⦋0⦌ 0).op e =
      𝟙 (op (one r)) := by
    simp [NerveSection.lastHom, e]
    rfl
  refine (congrArg ((S.diagram.map ((gridSplitIso r k).hom.app (j, (op (one r), x)))).app m)
    h₁).trans ?_
  show _ = (S.diagram.map ((gridSwapIso k r).hom.app (j, (x, op (one r))))).app m
    ((((gridsAt k j ⋙ S.gridDiagram r).obj x).map
      (lastHom (leadingShape a) (SimplexCategory.const m.unop ⦋0⦌ 0).op e)).app m t)
  have hid : ∀ (b : op (one r) ⟶ op (one r)), b = 𝟙 _ →
      (((gridsAt k j ⋙ S.gridDiagram r).obj x).map b).app m t = t := by
    rintro b rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((gridsAt k j ⋙ S.gridDiagram r).obj x).map_id _) m) _
  refine Eq.trans ?_ (congrArg ((S.diagram.map ((gridSwapIso k r).hom.app
    (j, (x, op (one r))))).app m) (hid _ hlast)).symm
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) m) t).symm.trans
    ?_
  exact congrArg (fun f ↦ (S.diagram.map f).app m t)
    (SegalGamma.gridSplitSwapIso_inv_comp r k j (op (one r)) x)

/-- When the leading indices have length at most one an algebra over the whole is composite
exactly when the algebra of algebras of the shape is. -/
theorem isCompositeAlgebra_leadingJoin_iff (ha : ∀ i, (a i).len ≤ 1) (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k))
    (halg : s.PreservesCocartesian (inert k)) :
    IsCompositeAlgebra T ↔ IsCompositeAlgebra s := by
  have key : ∀ u : one r ⟶ a, IsCompositeAlgebra (T.leadingRestrict u) ↔ IsCompositeAlgebra
      (s.push (S.evalTransform j (leadingShape a) (ComposableArrows.mk₀ (op (Over.mk u))))) :=
    fun u ↦ (NerveSection.isCompositeAlgebra_push_iso_iff (T.leadingRestrict u)
      (S.unitLeadingGridIso r k j)).symm.trans
        (iff_of_eq (congrArg IsCompositeAlgebra (S.leadingRestrict_push_unitLeadingGridIso hs u)))
  refine (isCompositeAlgebra_iff_forall_leadingRestrict ha (fun _ ↦ S.isQuasicategory _) T).trans
    ⟨fun h ↦ ?_, fun h u ↦ (key u).2 (S.isCompositeAlgebra_push_evalTransform hk hgood halg h _)⟩
  have h' := fun u ↦ (key u).1 (h u)
  clear key h hs ha
  obtain ⟨w, rfl⟩ : ∃ w : MultiSimplex (k + r), (innerProj k r).obj w = a :=
    ⟨(joinIndex k r).obj (one k, a), innerProj_joinIndex _ _⟩
  exact S.isCompositeAlgebra_of_unitVertices hk hgood halg h'

omit hs in
/-- When the leading indices have length at most one an algebra is composite exactly when the
algebra of algebras of the shape of the leading block it gives is. -/
theorem isCompositeAlgebra_leadingAlgebra_iff (hT : T.PreservesCocartesian (inert (r + k)))
    (ha : ∀ i, (a i).len ≤ 1) (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k)) :
    IsCompositeAlgebra (S.leadingAlgebra T hT) ↔ IsCompositeAlgebra T :=
  (S.isCompositeAlgebra_leadingJoin_iff (S.leadingJoin_leadingAlgebra T hT) ha hk hgood
    (S.preservesCocartesian_leadingAlgebra T hT)).symm

end SymmetricMonoidalQuasicategory

end Canon
