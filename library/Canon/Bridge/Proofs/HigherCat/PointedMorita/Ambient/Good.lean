import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Algebras
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.BarPreservation
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GridSplit
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionBarColimits

/-!
# Algebras of a shape have good relative tensor products

The line of the quasicategory of algebras of a shape is the line of sections of the powers at the
grids. These have bar colimits preserved by all maps of finite pointed sets, so bar colimits of
algebras of a shape exist, are pointwise and are kept by the tensor product.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.hasGoodEnRelativeTensorProducts_shapeAlgebras`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.SegalGamma

/-- A double smash product with `⟨1⟩` inside is the smash product the other way round. -/
def unitSmashSwapEquiv (x y : ℕ) : Fin (1 * x * y) ≃ Fin (y * x) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _))
    (Equiv.refl _)).trans ((Equiv.prodComm _ _).trans finProdFinEquiv))

theorem unitSmashSwapEquiv_apply (x y : ℕ) (a : Fin x) (b : Fin y) :
    unitSmashSwapEquiv x y (finProdFinEquiv (finProdFinEquiv ((0 : Fin 1), a), b)) =
      finProdFinEquiv (b, a) := by
  simp [unitSmashSwapEquiv]

/-- Exchanging the factors of a double smash product with `⟨1⟩` inside is natural. -/
theorem unitSmashSwap_natural {x x' y y' : SegalGamma} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (hf : f' = f) (hg : g' = g) {h : smash.obj (mk 1, x) ⟶ smash.obj (mk 1, x')}
    (hh : h = smash.map (CategoryTheory.Prod.mkHom (𝟙 (mk 1)) f : (mk 1, x) ⟶ (mk 1, x'))) :
    smash.map (CategoryTheory.Prod.mkHom h g :
        (smash.obj (mk 1, x), y) ⟶ (smash.obj (mk 1, x'), y')) ≫
      (isoOfEquiv (unitSmashSwapEquiv x'.card y'.card)).hom =
    (isoOfEquiv (unitSmashSwapEquiv x.card y.card)).hom ≫
      smash.map (CategoryTheory.Prod.mkHom g' f' : (y, x) ⟶ (y', x')) := by
  subst hf hg hh
  refine comp_isoOfEquiv _ _ _ _ fun i j ↦ ?_
  obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := 1 * x.card) (n := y.card)).surjective i
  obtain ⟨⟨o, a⟩, rfl⟩ := (finProdFinEquiv (m := 1) (n := x.card)).surjective i
  obtain ⟨⟨j, b'⟩, rfl⟩ := (finProdFinEquiv (m := 1 * x'.card) (n := y'.card)).surjective j
  obtain ⟨⟨o', a'⟩, rfl⟩ := (finProdFinEquiv (m := 1) (n := x'.card)).surjective j
  obtain rfl : o = 0 := Subsingleton.elim _ _
  obtain rfl : o' = 0 := Subsingleton.elim _ _
  refine Iff.trans ?_ (Iff.of_eq (congrArg₂
    (fun u v ↦ (smash.map (CategoryTheory.Prod.mkHom g' f' : (y, x) ⟶ (y', x'))).toFun u = some v)
    (unitSmashSwapEquiv_apply x.card y.card a b).symm
    (unitSmashSwapEquiv_apply x'.card y'.card a' b').symm))
  refine (smashMap_pair_iff (p := (smash.obj (mk 1, x), y)) (q := (smash.obj (mk 1, x'), y'))
    _ _ _ _ _).trans (Iff.trans ?_ (smashMap_pair_iff (p := (y, x)) (q := (y', x')) _ _ _ _ _).symm)
  refine Iff.trans (and_congr_left' (smashMap_pair_iff (p := (mk 1, x)) (q := (mk 1, x'))
    _ _ _ _ _)) ?_
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨rfl, h.2⟩, h.1⟩⟩

end Canon.SegalGamma

namespace Canon.SymmetricMonoidalQuasicategory

open MultiSimplex NerveSection

variable (S : SymmetricMonoidalQuasicategory.{u}) (r : ℕ)

/-- The line of the grids at the cells of multi-simplices in `r` directions, the cells outside. -/
noncomputable abbrev gridLine : (MultiSimplex 1)ᵒᵖ ⥤ (MultiSimplex r)ᵒᵖ ⥤ SSet.{u} :=
  ((lineThrough (0 : Fin 1)).op ⋙ CategoryTheory.Prod.sectR (SegalGamma.mk 1) _ ⋙
    (𝟭 SegalGamma).prod (SegalGamma.ofSimplices 1) ⋙ SegalGamma.smash) ⋙ S.gridDiagram r

/-- The line of the grids at the cells, the cells inside. -/
noncomputable abbrev gridLineSwap : (MultiSimplex 1)ᵒᵖ ⥤ (MultiSimplex r)ᵒᵖ ⥤ SSet.{u} :=
  (SegalGamma.ofSimplices r ⋙ S.gridDiagram 1 ⋙
    (Functor.whiskeringLeft _ _ _).obj (lineThrough (0 : Fin 1)).op).flip

/-- The two lines are isomorphic. -/
noncomputable def gridLineIso : S.gridLine r ≅ S.gridLineSwap r :=
  let X b := (SegalGamma.ofSimplices 1).obj ((lineThrough (0 : Fin 1)).op.obj b)
  let Y a := (SegalGamma.ofSimplices r).obj a
  NatIso.ofComponents
    (fun b ↦ NatIso.ofComponents
      (fun a ↦ S.diagram.mapIso
        (SegalGamma.isoOfEquiv (SegalGamma.unitSmashSwapEquiv (X b).card (Y a).card)))
      fun {_ _} _ ↦ (S.diagram.map_comp _ _).symm.trans ((congrArg S.diagram.map
        (SegalGamma.unitSmashSwap_natural (f := 𝟙 (X b))
          ((SegalGamma.ofSimplices 1).map_id _) rfl (SegalGamma.smash.map_id _).symm)).trans
            (S.diagram.map_comp _ _)))
    fun {_ _} g ↦ NatTrans.ext (funext fun a ↦ (S.diagram.map_comp _ _).symm.trans
      ((congrArg S.diagram.map (SegalGamma.unitSmashSwap_natural
        (f := (SegalGamma.ofSimplices 1).map ((lineThrough (0 : Fin 1)).op.map g)) (g' := 𝟙 (Y a))
          rfl ((SegalGamma.ofSimplices r).map_id _).symm rfl)).trans (S.diagram.map_comp _ _)))

variable {r} {X : SSet.{0}}

/-- Algebras of a shape in a symmetric monoidal quasicategory with good relative tensor products
have good relative tensor products. -/
theorem hasGoodEnRelativeTensorProducts_shapeAlgebras
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))
    (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ) (n : ℕ) :
    HasGoodEnRelativeTensorProducts ((S.shapeAlgebras p).underlyingEn n) := by
  refine (S.shapeAlgebras p).hasGoodEnRelativeTensorProducts_of_one (fun i ↦ ?_) n
  obtain rfl := Subsingleton.elim i 0
  let D := S.gridLine r
  let D' := S.gridLineSwap r
  have h : HasBarColimits (sectionDiagram p (inertEdges p) D') :=
    hasBarColimits_sectionDiagram (fun _ _ ↦ S.isQuasicategory _)
      (fun a ↦ S.hasBarColimits_gridDiagram_of_good hgood ((SegalGamma.ofSimplices r).obj a))
      fun {c c'} f s hs ↦
        S.preservesColimitOf_gridDiagram_map hgood ((SegalGamma.ofSimplices r).map f) s hs
  have hq : ∀ b, SSet.Quasicategory ((sectionDiagram p (inertEdges p) D).obj b) :=
    fun b ↦ quasicategory_sectionPart (F := D.obj b) (fun _ ↦ S.isQuasicategory _) _
  have hq' : ∀ b, SSet.Quasicategory ((sectionDiagram p (inertEdges p) D').obj b) :=
    fun b ↦ quasicategory_sectionPart (F := D'.obj b) (fun _ ↦ S.isQuasicategory _) _
  let φ : sectionDiagram p (inertEdges p) D ⟶ sectionDiagram p (inertEdges p) D' :=
    { app := fun b ↦ invertingMap (inertEdges p) ((S.gridLineIso r).hom.app b)
      naturality := fun b b' g ↦ by
        show invertingMap _ (D.map g) ≫ invertingMap _ _ =
          invertingMap _ _ ≫ invertingMap _ (D'.map g)
        rw [← invertingMap_comp, ← invertingMap_comp, (S.gridLineIso r).hom.naturality g] }
  refine (hasBarColimits_iff_of_isCategoricalEquivalence hq hq' φ fun b ↦ ?_).2 h
  have : IsIso (φ.app b) := ⟨invertingMap (inertEdges p) ((S.gridLineIso r).inv.app b),
    (invertingMap_comp _ _ _).symm.trans ((congrArg (invertingMap _)
      ((S.gridLineIso r).hom_inv_id_app b)).trans (invertingMap_id _ _ _)),
    (invertingMap_comp _ _ _).symm.trans ((congrArg (invertingMap _)
      ((S.gridLineIso r).inv_hom_id_app b)).trans (invertingMap_id _ _ _))⟩
  exact SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (φ.app b))

end Canon.SymmetricMonoidalQuasicategory
