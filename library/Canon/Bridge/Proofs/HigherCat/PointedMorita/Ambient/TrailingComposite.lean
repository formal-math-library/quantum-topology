import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.EvalCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Good
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PackUnpack
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CompositeExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineStable

/-!
# Composite algebras of a shape over trailing indices of length zero

When the last indices of a multi-simplex have length zero, a section of grids of algebras of the
shape of the maps into them is composite exactly when the algebra over the whole multi-simplex it
gives is, with good relative tensor products.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.overSection_trailingRestrict`
* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_overSection_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace MultiSimplex

variable {k r : ℕ} {w : MultiSimplex (k + r)}

/-- Joining a cellular map with a map into indices of length zero gives a cellular one. -/
def cellularJoin (hr : ∀ i, (w (Fin.natAdd k i)).len = 0) :
    CellularOver ((outerProj k r).obj w) × Over ((innerProj k r).obj w) ⥤ CellularOver w :=
  ObjectProperty.lift _ ((ObjectProperty.ι _).prod (𝟭 _) ⋙ joinOver w) fun x ↦
    isCellular_of_blocks
      (Eq.mpr (congrArg IsCellular (outerProj_map_joinOver x.1.obj x.2))
        (isCellular_iso_comp (joinIndexOuterIso.app _) x.1.property))
      (isCellular_of_len_eq_zero (fun i ↦ hr i) _)

end MultiSimplex

namespace NerveSection

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}

/-- Sections which agree on the cellular maps have the same bar diagrams. -/
theorem ι₀_barMap_congr {s s' : NerveSection (nerveMap (Over.forget k).op) F}
    (h : s.pullback (nerveMap (cellularOver k).ι.op) =
      s'.pullback (nerveMap (cellularOver k).ι.op)) (φ : one n ⟶ k) :
    SSet.ι₀ ≫ barMap s φ = SSet.ι₀ ≫ barMap s' φ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ⟩ ↦ ?_
  let x := ((nerveCylinder.{u} _).app m ((SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app m
    (⟨σ⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ)).obj m))).down
  let y : ComposableArrows (Over k)ᵒᵖ m.unop.len :=
    x ⋙ barCylinder φ ⋙ (wideSubcategoryInclusion (activeOver k)).op
  let ρ : ComposableArrows (CellularOver k)ᵒᵖ m.unop.len :=
    (show ComposableArrows (BarIndex φ)ᵒᵖ m.unop.len from σ) ⋙ (barInclusion φ).op
  have hx : x = Functor.prod' ((Functor.const _).obj 0)
      (show ComposableArrows (BarIndex φ)ᵒᵖ m.unop.len from σ) :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl)
      fun _ _ _ ↦ heq_of_eq (Prod.ext (Subsingleton.elim _ _) rfl)
  have hy : y = ρ ⋙ (cellularOver k).ι.op :=
    (congrArg (fun a ↦ a ⋙ barCylinder φ ⋙ (wideSubcategoryInclusion (activeOver k)).op) hx).trans
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b f ↦ by
        refine heq_of_eq (congrArg Quiver.Hom.op (Eq.trans ?_ (Category.comp_id _)))
        rfl)
  have key : ∀ (y : ComposableArrows (Over k)ᵒᵖ m.unop.len), y = ρ ⋙ (cellularOver k).ι.op →
      s.app (x := y) = s'.app (x := y) := by
    rintro y rfl
    exact congrArg (fun R : NerveSection (nerveMap (cellularOver k).ι.op ≫
      nerveMap (Over.forget k).op) F ↦ R.app (m := m) ρ) h
  exact congrArg ((F.map _).app m) (key y hy)

/-- Pushing along an isomorphism keeps and reflects composite algebras. -/
theorem isCompositeAlgebra_push_iso_iff {F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (s : NerveSection (nerveMap (Over.forget k).op) F) (α : F ≅ F') :
    IsCompositeAlgebra (s.push α.hom) ↔ IsCompositeAlgebra s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.push_iso α⟩
  have e : (s.push α.hom).push α.symm.hom = s := NerveSection.ext (funext fun m ↦ funext fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom_inv_id_app _) m) _)
  exact e ▸ h.push_iso α.symm

end NerveSection

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt gridSplitIso gridSplitSwapIso)

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ}

variable (k r) in
/-- Grids beside a unit cell are grids at the smash product with its tuples of edges. -/
noncomputable def unitGridIso (j : SegalGamma) :
    unitJoinOp k r ⋙ (S.gridDiagram (k + r)).obj j ≅ (S.gridDiagram k).obj
      (SegalGamma.smash.obj (j, (SegalGamma.ofSimplices r).obj (op (one r)))) :=
  NatIso.ofComponents
    (fun x ↦ S.diagram.mapIso ((gridSplitSwapIso k r).app (j, (x, op (one r))))) fun {x x'} f ↦ by
      have h := congrArg S.diagram.map ((gridSplitSwapIso k r).hom.naturality
        (CategoryTheory.Prod.mkHom (𝟙 j) (CategoryTheory.Prod.mkHom f (𝟙 (op (one r)))) :
          (j, (x, op (one r))) ⟶ (j, (x', op (one r)))))
      rw [S.diagram.map_comp, S.diagram.map_comp] at h
      refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·)
        (congrArg (fun a ↦ S.diagram.map (SegalGamma.smash.map a)) (Prod.ext ?_ rfl))))
      · rfl
      · refine Eq.trans (congrArg SegalGamma.smash.map ?_)
          (SegalGamma.smash.map_id (j, (SegalGamma.ofSimplices r).obj (op (one r))))
        exact Prod.ext rfl ((SegalGamma.ofSimplices r).map_id (op (one r)))

variable {j : SegalGamma} {w : MultiSimplex (k + r)}

/-- A joined section is the section over the multi-simplex, read at joined blocks. -/
theorem joinSection_eq_blockSection
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j))
    (hs : (S.overSection w s).PreservesCocartesian (inert (k + r))) :
    S.joinSection s = S.blockSection (S.overSection w s) :=
  (congrArg S.joinSection (S.splitOverSection_overSection s hs)).symm.trans
    (S.joinSection_splitOverSection _ hs)

/-- Beside a unit cell a section over the multi-simplex is the value at the vertex over it. -/
theorem overSection_trailingRestrict
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j))
    (u : one r ⟶ (innerProj k r).obj w) :
    ((S.overSection w s).trailingRestrict u).push (S.unitGridIso k r j).hom =
      s.push (S.evalTransform j (overShape w) (overVertex u)) := by
  refine NerveSection.ext (funext fun m ↦ funext fun σ ↦ ?_)
  let X := nerve (Over ((innerProj k r).obj w))ᵒᵖ
  let v : X _⦋0⦌ := overVertex u
  let κ : X.obj m := X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v
  let z : (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗ X).obj m := (σ, κ)
  let t := (s.app σ).1.app
    ((κ, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) : (X ⊗ SSet.stdSimplex.obj m.unop).obj m)
  let x := (NerveSection.chain (nerveMap (Over.forget ((outerProj k r).obj w)).op) σ).right
  have key : ∀ (z' : (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗ X).obj m) (hz : z' = z)
      (a : (joinOp k r).obj (chain (pairMap (nerveMap (Over.forget _).op) (overShape w)) z').right ⟶
        (joinOp k r).obj (x, op (one r))),
      a = eqToHom (congrArg (fun z ↦ (joinOp k r).obj
        (chain (pairMap (nerveMap (Over.forget _).op) (overShape w)) z).right) hz) →
      (((S.gridDiagram (k + r)).obj j).map a).app m ((S.joinSection s).app z') =
        ((S.diagram.map ((gridSplitIso k r).inv.app (j, (x, op (one r))))).app m t :) := by
    rintro z' rfl a rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((S.gridDiagram (k + r)).obj j).map_id _) m) _
  have hlast : lastHom (overShape w) (SimplexCategory.const m.unop ⦋0⦌ 0).op v =
      𝟙 (op (one r)) := by
    simp [NerveSection.lastHom, v]
    rfl
  have h₁ : ((S.overSection w s).trailingRestrict u).app σ =
      ((S.diagram.map ((gridSplitIso k r).inv.app (j, (x, op (one r))))).app m t :) := by
    refine (S.overSection_app w s ((nerveMap (unitBeside w u).op).app m σ)).trans ?_
    exact key _ (splitChains_joinChains_app w z) _ (joinSplitHom_app _)
  refine (congrArg ((S.diagram.map ((gridSplitSwapIso k r).hom.app (j, (x, op (one r))))).app m)
    h₁).trans ?_
  show _ = (S.diagram.map ((gridSwapIso k r).hom.app (j, (x, op (one r))))).app m
    ((((gridsAt k j ⋙ S.gridDiagram r).obj x).map
      (lastHom (overShape w) (SimplexCategory.const m.unop ⦋0⦌ 0).op v)).app m t)
  have hid : ∀ (a : op (one r) ⟶ op (one r)), a = 𝟙 _ →
      (((gridsAt k j ⋙ S.gridDiagram r).obj x).map a).app m t = t := by
    rintro a rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((gridsAt k j ⋙ S.gridDiagram r).obj x).map_id _) m) _
  refine Eq.trans ?_ (congrArg ((S.diagram.map ((gridSwapIso k r).hom.app
    (j, (x, op (one r))))).app m) (hid _ hlast)).symm
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) m) t).symm

variable (hr : ∀ i, (w (Fin.natAdd k i)).len = 0)

include hr

/-- The values at a unit vertex are composite exactly when the section over the multi-simplex
is. -/
theorem isCompositeAlgebra_evalTransform_iff
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j))
    (u : one r ⟶ (innerProj k r).obj w) :
    IsCompositeAlgebra (s.push (S.evalTransform j (overShape w) (overVertex u))) ↔
      IsCompositeAlgebra (S.overSection w s) := by
  rw [← S.overSection_trailingRestrict s u]
  exact (NerveSection.isCompositeAlgebra_push_iso_iff ((S.overSection w s).trailingRestrict u)
    (S.unitGridIso k r j)).trans
      (isCompositeAlgebra_trailingRestrict_iff hr (fun _ ↦ S.isQuasicategory _) _ u)

variable (hk : 1 ≤ k) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include hk hgood

/-- A section of algebras of a shape is composite when the algebra over the whole is. -/
theorem isCompositeAlgebra_of_overSection
    {s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j)}
    (halg : s.PreservesCocartesian (inert k)) (hs : IsCompositeAlgebra (S.overSection w s)) :
    IsCompositeAlgebra s :=
  S.isCompositeAlgebra_of_unitVertices hk (S.hasGoodEnRelativeTensorProducts_of_one hgood k) halg
    fun u ↦ (S.isCompositeAlgebra_evalTransform_iff hr s u).2 hs

/-- Composite algebras of a shape give composite algebras over the whole, at one point. -/
theorem isCompositeAlgebra_overSection_one
    {s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj (SegalGamma.mk 1))}
    (halg : s.PreservesCocartesian (inert k)) (hs : IsCompositeAlgebra s) :
    IsCompositeAlgebra (S.overSection w s) := by
  let C := S.underlyingEn (k + r)
  have hline : C.HasLineBarColimits :=
    EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits (hk.trans le_self_add) C
      (S.hasGoodEnRelativeTensorProducts_of_one hgood (k + r))
  let T : NerveSection (nerveMap (Over.forget w).op) C.diagram := S.overSection w s
  have hT : T.PreservesCocartesian (inert (k + r)) := S.preservesCocartesian_overSection s halg
  have hT₀ : NerveSection.IsCellularAlgebra (k := w)
      (T.pullback (nerveMap (cellularOver w).ι.op)) :=
    fun e _ he ↦ hT (e ⋙ (cellularOver w).ι.op) (isStronglyCocartesian_forget_op _ _) he
  obtain ⟨T', hext, hagree⟩ := NerveSection.exists_leftExtension_cellular hline hT₀
  have hcell : T'.pullback (nerveMap (cellularOver w).ι.op) =
      T.pullback (nerveMap (cellularOver w).ι.op) :=
    NerveSection.ext (funext fun _ ↦ funext fun x ↦ eq_of_heq (hagree x))
  have hT' := hext.isStablyComposite hline (hcell.symm ▸ hT₀)
  let s' := S.splitOverSection T' hT'.1
  have hs'T : S.overSection w s' = T' := S.overSection_splitOverSection T' hT'.1
  have halg' : s'.PreservesCocartesian (inert k) :=
    S.preservesCocartesian_splitOverSection T' hT'.1
  have hs' : IsCompositeAlgebra s' :=
    S.isCompositeAlgebra_of_overSection hr hk hgood halg' (hs'T.symm ▸ hT'.isCompositeAlgebra)
  have heq : s.pullback (nerveMap (cellularOver _).ι.op) =
      s'.pullback (nerveMap (cellularOver _).ι.op) := by
    refine S.joinSection_injective (NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_))
    rw [S.joinSection_pullback, S.joinSection_pullback, S.joinSection_eq_blockSection s hT,
      S.joinSection_splitOverSection T' hT'.1]
    let ρ : (nerve (CellularOver w)ᵒᵖ).obj m :=
      Functor.prod' z.1 z.2 ⋙ (prodOpEquiv _).inverse ⋙ (cellularJoin hr).op
    exact (congrArg (fun R : NerveSection (nerveMap (cellularOver w).ι.op ≫
      nerveMap (Over.forget w).op) C.diagram ↦ R.app (m := m) ρ) hcell).symm
  let u : one r ⟶ (innerProj k r).obj w := fun i ↦
    SimplexCategory.const _ _ (0 : Fin ((w (Fin.natAdd k i)).len + 1))
  refine (S.isCompositeAlgebra_evalTransform_iff hr s u).1
    ((isCompositeAlgebra_iff_cylinder _).2 fun φ z hz ↦ ?_)
  let e := S.evalTransform (k := k) (SegalGamma.mk 1) (overShape w) (overVertex u)
  obtain ⟨x, hx⟩ := exists_ι₁_barMap s φ
  obtain ⟨x', hx'⟩ := exists_ι₁_barMap s' φ
  have hc := (isCompositeAlgebra_iff_cylinder _).1 hs φ x hx
  have hc' := (isCompositeAlgebra_iff_cylinder _).1 hs' φ x' hx'
  have hend : ∀ {t : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj (SegalGamma.mk 1))} {y},
      SSet.ι₁ ≫ barMap t φ = SSet.const y →
      SSet.ι₁ ≫ barMap (t.push e) φ = SSet.const ((e.app (op (one k))).app _ y) := fun {t y} hy ↦
    (congrArg (SSet.ι₁ ≫ ·) (barMap_push t e φ)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hy).trans (SSet.const_comp _ _)))
  obtain rfl := const_barIndex_injective (hz.symm.trans (hend hx))
  have hg : IsCompositeAlgebra (s'.push e) :=
    (S.isCompositeAlgebra_evalTransform_iff hr s' u).2 (hs'T.symm ▸ hT'.isCompositeAlgebra)
  have := (isCompositeAlgebra_iff_cylinder _).1 hg φ _ (hend hx')
  rw [barMap_push] at this ⊢
  have : SSet.Quasicategory (((S.gridDiagram k).obj (SegalGamma.smash.obj (SegalGamma.mk 1,
      (SegalGamma.ofSimplices r).obj (chain (overShape w) (overVertex u)).right))).obj
        (op (one k))) := S.isQuasicategory _
  exact hc'.comp_of_ι₀_eq hc (ι₀_barMap_congr heq φ).symm _ ‹_›

/-- **Composite algebras of a shape over trailing indices of length zero are the sections which
give composite algebras over the whole.** -/
theorem isCompositeAlgebra_overSection_iff
    {s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j)}
    (halg : s.PreservesCocartesian (inert k)) :
    IsCompositeAlgebra (S.overSection w s) ↔ IsCompositeAlgebra s := by
  refine ⟨S.isCompositeAlgebra_of_overSection hr hk hgood halg, fun hs ↦ ?_⟩
  let W := S.shapeAlgebras (overShape w)
  refine (S.isCompositeAlgebra_gridDiagram_iff _).2 fun c ↦ ?_
  have hc := W.isCompositeAlgebra_gridDiagram_map hk
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood (overShape w) k) halg hs
    (SegalGamma.proj j.card c)
  have e : (S.overSection w s).push ((S.gridDiagram (k + r)).map (SegalGamma.proj j.card c)) =
      S.overSection w (s.push ((W.gridDiagram k).map (SegalGamma.proj j.card c))) := by
    refine NerveSection.ext (funext fun m ↦ funext fun σ ↦ ?_)
    refine Eq.trans ?_ (S.overSection_app w _ σ).symm
    rw [S.joinSection_push]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((S.gridDiagram (k + r)).map _).naturality _) m) _
  exact e ▸ S.isCompositeAlgebra_overSection_one hr hk hgood (halg.push_map _) hc

end SymmetricMonoidalQuasicategory

end Canon
