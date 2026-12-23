import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.EvalTransform
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GridOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# Algebras of a shape over a point, at its unit cells

In a block of multi-simplices of length zero every map out of a multi-simplex is reached along an
inert edge from its unit cells. So a section of grids of the algebras of such a shape is composite
as soon as its values at the vertices over the unit cell are.

## Main results

* `Canon.SegalGamma.exists_cellMap_comp_proj`
* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_of_unitVertices`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace NerveSection

/-- The arrow from the last vertex of an edge to its end is an identification. -/
theorem eqToHom_lastHom_one {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I}
    (e : X _⦋1⦌) {c : I}
    (h : c = (chain p (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)).right)
    (h' : c = (chain p e).right) :
    eqToHom h ≫ lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = eqToHom h' := by
  have key : ∀ (i : Fin 2), i = Fin.last 1 →
      ∀ (e' : (chain p e).obj i = (chain p e).right),
        (chain p e).map (homOfLE (Fin.le_last i)) = eqToHom e' := by
    rintro i rfl e'
    exact (chain p e).map_id _
  refine (congrArg (fun a ↦ eqToHom h ≫ eqToHom _ ≫ a) (key _ rfl rfl)).trans ?_
  exact (congrArg (eqToHom h ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

end NerveSection

namespace SegalGamma

/-- Every projection of a smash product with the tuples of edges is one after the inclusion of a
unit cell. -/
theorem exists_cellMap_comp_proj {r : ℕ} (j : SegalGamma) (y : (MultiSimplex r)ᵒᵖ)
    (β : Fin (smash.obj (j, (ofSimplices r).obj y)).card) :
    ∃ (c : Cell y.unop) (γ : Fin (smash.obj (j, (ofSimplices r).obj (op (one r)))).card),
      smash.map (CategoryTheory.Prod.mkHom (𝟙 j) ((ofSimplices r).map (cellMap c).op) :
          (j, (ofSimplices r).obj y) ⟶ (j, (ofSimplices r).obj (op (one r)))) ≫ proj _ γ =
        proj _ β := by
  obtain ⟨⟨i, q⟩, rfl⟩ := (finProdFinEquiv (m := j.card)).surjective β
  obtain ⟨c, rfl⟩ := (finPiFinEquiv (n := fun t ↦ (y.unop t).len)).surjective q
  let d : Cell (one r) := fun _ ↦ (0 : Fin 1)
  refine ⟨c, finProdFinEquiv (i, finPiFinEquiv d), Hom.ext (funext fun x ↦ ?_)⟩
  obtain ⟨⟨i', q'⟩, rfl⟩ := (finProdFinEquiv (m := j.card)).surjective x
  obtain ⟨c', rfl⟩ := (finPiFinEquiv (n := fun t ↦ (y.unop t).len)).surjective q'
  let f := (smash.map (CategoryTheory.Prod.mkHom (𝟙 j) ((ofSimplices r).map (cellMap c).op) :
    (j, (ofSimplices r).obj y) ⟶ (j, (ofSimplices r).obj (op (one r))))).toFun
      (finProdFinEquiv (i', finPiFinEquiv c'))
  have hiff : f = some (finProdFinEquiv (i, finPiFinEquiv d)) ↔ i' = i ∧ c' = c := by
    refine (smashMap_pair_iff (p := (j, (ofSimplices r).obj y))
      (q := (j, (ofSimplices r).obj (op (one r)))) _ _ _ _ _).trans (and_congr ?_ ?_)
    · exact Option.some_inj
    · refine (ofSimplicesHom_eq_some_iff _ _ _).trans ?_
      simp only [Equiv.symm_apply_apply]
      exact ⟨fun h ↦ funext fun t ↦ (covers_cellMap_iff c t _ _).1 (h t),
        fun h t ↦ (covers_cellMap_iff c t _ _).2 (congrFun h t)⟩
  show f.bind _ = if finProdFinEquiv (i', finPiFinEquiv c') = finProdFinEquiv (i, finPiFinEquiv c)
    then some 0 else none
  by_cases h : i' = i ∧ c' = c
  · rw [hiff.2 h, if_pos (by rw [h.1, h.2])]
    exact if_pos rfl
  · rw [if_neg fun e ↦ h (by
      have e' := Prod.ext_iff.1 (finProdFinEquiv.injective e)
      exact ⟨e'.1, finPiFinEquiv.injective e'.2⟩)]
    rcases hf : f with _ | z
    · rfl
    · exact if_neg fun hz ↦ h (hiff.1 (hf.trans (congrArg some hz)))

end SegalGamma

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ} {j : SegalGamma} {a : MultiSimplex k}
  {w : MultiSimplex (k + r)}
  {s : NerveSection (nerveMap (Over.forget a).op)
    (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j)}

/-- The vertex of a shape of maps at a map. -/
abbrev overVertex {y : MultiSimplex r} (u : y ⟶ (innerProj k r).obj w) :
    (nerve (Over ((innerProj k r).obj w))ᵒᵖ) _⦋0⦌ :=
  ComposableArrows.mk₀ (op (Over.mk u))

/-- The bar cylinder of the values at a vertex, pushed along an arrow out of it and a map of
finite pointed sets. -/
theorem barMap_push_evalTransform {X : SSet.{0}} {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
    (t : NerveSection (nerveMap (Over.forget a).op) (((S.shapeAlgebras p).gridDiagram k).obj j))
    (v : X _⦋0⦌) {c : (MultiSimplex r)ᵒᵖ} (h : (chain p v).right ⟶ c) {m : SegalGamma}
    (g : SegalGamma.smash.obj (j, (SegalGamma.ofSimplices r).obj c) ⟶ m)
    (g' : SegalGamma.smash.obj (j, (SegalGamma.ofSimplices r).obj (chain p v).right) ⟶ m)
    (hg : SegalGamma.smash.map (CategoryTheory.Prod.mkHom (𝟙 j)
      ((SegalGamma.ofSimplices r).map h) :
        (j, (SegalGamma.ofSimplices r).obj (chain p v).right) ⟶ (j, _)) ≫ g = g')
    (φ : one k ⟶ a) :
    barMap ((t.push (S.evalTransform j p v)).push ((S.gridDiagram k).map g')) φ =
      barMap t φ ≫
        (invertingPart p ((gridsAt k j ⋙ S.gridDiagram r).obj (op (one k))) (inertEdges p)).ι ≫
          evalSpace v ≫ ((gridsAt k j ⋙ S.gridDiagram r).obj (op (one k))).map h ≫
            S.diagram.map ((gridSwapIso k r).hom.app (j, (op (one k), c))) ≫
              ((S.gridDiagram k).map g).app (op (one k)) := by
  subst hg
  refine (barMap_push _ _ φ).trans ((congrArg (· ≫ _) (barMap_push t _ φ)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (barMap t φ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) (congrArg (fun η ↦ NatTrans.app η (op (one k)))
    ((S.gridDiagram k).map_comp _ g))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (S.evalTransform_app_map v h (op (one k)))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- A section of grids of algebras of a shape is composite as soon as its values at the vertices
over the unit cell are. -/
theorem isCompositeAlgebra_of_unitVertices (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k))
    (halg : s.PreservesCocartesian (inert k))
    (hs : ∀ u : one r ⟶ (innerProj k r).obj w,
      IsCompositeAlgebra (s.push (S.evalTransform j (overShape w) (overVertex u)))) :
    IsCompositeAlgebra s := by
  refine S.isCompositeAlgebra_of_evalTransform hk hgood halg fun v ↦ ?_
  obtain ⟨⟨y⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
  obtain ⟨y, u, rfl⟩ := Over.mk_surjective y
  refine (S.isCompositeAlgebra_gridDiagram_iff _).2 fun β ↦ ?_
  obtain ⟨c, γ, hγ⟩ := SegalGamma.exists_cellMap_comp_proj j (op y) β
  let X := nerve (Over ((innerProj k r).obj w))ᵒᵖ
  let h : op y ⟶ op (one r) := (cellMap c).op
  let f := SegalGamma.smash.map (CategoryTheory.Prod.mkHom (𝟙 j)
    ((SegalGamma.ofSimplices r).map h) :
      (j, (SegalGamma.ofSimplices r).obj (op y)) ⟶ (j, _))
  have hc := S.isCompositeAlgebra_gridDiagram_map hk hgood (halg.push_map _)
    (hs (cellMap c ≫ u)) (SegalGamma.proj _ γ)
  refine (isCompositeAlgebra_iff_cylinder _).2 fun φ z hz ↦ ?_
  let G := (gridsAt k j ⋙ S.gridDiagram r).obj (op (one k))
  let I := invertingPart (overShape w) G (inertEdges (overShape w))
  let e : X _⦋1⦌ := ComposableArrows.mk₁ (show (op (Over.mk u) : (Over _)ᵒᵖ) ⟶
    op (Over.mk (cellMap c ≫ u)) from (Over.homMk (cellMap c) rfl).op)
  have he : e ∈ inertEdges (overShape w) := isInert_cellMap c
  let sw := S.diagram.map ((gridSwapIso k r).hom.app (j, (op (one k), op (one r))))
  let P := ((S.gridDiagram k).map (SegalGamma.proj (SegalGamma.smash.obj
    (j, (SegalGamma.ofSimplices r).obj (op (one r)))).card γ)).app (op (one k))
  obtain ⟨x, hx⟩ := exists_ι₁_barMap s φ
  have key : ∀ (v₀ v₁ : X _⦋0⦌) (h₀ : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = v₀)
      (h₁ : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = v₁)
      (a₀ : (chain (overShape w) v₀).right ⟶ (chain (overShape w) e).right)
      (a₁ : (chain (overShape w) v₁).right ⟶ (chain (overShape w) e).right),
      a₀ = eqToHom (congrArg (fun v ↦ (chain (overShape w) v).right) h₀.symm) ≫
        lastHom (overShape w) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e →
      a₁ = eqToHom (congrArg (fun v ↦ (chain (overShape w) v).right) h₁.symm) ≫
        lastHom (overShape w) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e →
      ∀ {Y : SSet.{u}} [SSet.Quasicategory Y] (g : G.obj (chain (overShape w) e).right ⟶ Y),
      SSet.IsColimitCylinder (barMap s φ ≫ I.ι ≫ evalSpace v₀ ≫ G.map a₀ ≫ g)
          ((I.ι ≫ evalSpace v₀ ≫ G.map a₀ ≫ g).app _ x) ↔
        SSet.IsColimitCylinder (barMap s φ ≫ I.ι ≫ evalSpace v₁ ≫ G.map a₁ ≫ g)
          ((I.ι ≫ evalSpace v₁ ≫ G.map a₁ ≫ g).app _ x) := by
    rintro v₀ v₁ rfl rfl a₀ a₁ rfl rfl Y _ g
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
    exact isColimitCylinder_evalSpace_iff (F := G) (fun _ ↦ S.isQuasicategory _) hx he g
  have : SSet.Quasicategory (((S.gridDiagram k).obj (SegalGamma.mk 1)).obj (op (one k))) :=
    S.isQuasicategory _
  have hiff := key (ComposableArrows.mk₀ (op (Over.mk u))) (overVertex (cellMap c ≫ u))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) h (𝟙 (op (one r)))
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm ?_ (sw ≫ P)
  rotate_left
  · exact (eqToHom_lastHom_one (p := overShape w) e _ rfl).symm
  have e₁ : barMap ((s.push (S.evalTransform j (overShape w)
      (overVertex (cellMap c ≫ u)))).push
        ((S.gridDiagram k).map (SegalGamma.proj _ γ))) φ =
      barMap s φ ≫ I.ι ≫ evalSpace (overVertex (cellMap c ≫ u)) ≫ G.map (𝟙 _) ≫ sw ≫ P := by
    refine (barMap_push _ _ φ).trans ((congrArg (· ≫ P) (barMap_push s _ φ)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (barMap s φ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (I.ι ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (evalSpace (overVertex (cellMap c ≫ u)) ≫ ·) ?_)))
    exact ((congrArg (· ≫ sw ≫ P) (G.map_id (op (one r)))).trans (Category.id_comp _)).symm
  have e₀ : barMap ((s.push (S.evalTransform j (overShape w)
      (ComposableArrows.mk₀ (op (Over.mk u))))).push
        ((S.gridDiagram k).map (SegalGamma.proj _ β))) φ =
      barMap s φ ≫ I.ι ≫ evalSpace (ComposableArrows.mk₀ (op (Over.mk u))) ≫ G.map h ≫ sw ≫ P := by
    exact S.barMap_push_evalTransform s (ComposableArrows.mk₀ (op (Over.mk u)) : X _⦋0⦌) h
      (SegalGamma.proj _ γ) (SegalGamma.proj _ β) hγ φ
  have hR : ∀ {Y : SSet.{u}}
      (R : (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j).obj (op (one k)) ⟶ Y),
      SSet.ι₁ ≫ barMap s φ ≫ R = SSet.const (R.app _ x) := fun R ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) hx).trans (SSet.const_comp _ _))
  obtain rfl : z = (I.ι ≫ evalSpace (ComposableArrows.mk₀ (op (Over.mk u))) ≫
      G.map h ≫ sw ≫ P).app _ x :=
    const_barIndex_injective (hz.symm.trans ((congrArg (SSet.ι₁ ≫ ·) e₀).trans (hR _)))
  have h₁ := (isCompositeAlgebra_iff_cylinder _).1 hc φ _
    ((congrArg (SSet.ι₁ ≫ ·) e₁).trans (hR _))
  refine Eq.mpr (congrArg (fun q ↦ SSet.IsColimitCylinder q _) e₀) (hiff.2 ?_)
  exact Eq.mp (congrArg (fun q ↦ SSet.IsColimitCylinder q _) e₁) h₁

end SymmetricMonoidalQuasicategory

end Canon
