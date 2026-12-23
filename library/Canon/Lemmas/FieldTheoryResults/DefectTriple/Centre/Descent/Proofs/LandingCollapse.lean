/-
The contraction of the simplices landing in one arrow.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsDeformation
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ChainContract

/-!
# The contraction of the simplices landing in one arrow

The contraction of the simplices of a slice landing in the image of one arrow of a growing family
stays among them, reads only the faces before a time and moves nothing twice.

## Main definitions and results

* `SSet.coneSlice.contractAt`: the contraction on one member of the family.
* `SSet.coneSlice.isCollapse_contractAt`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd)

universe w v

noncomputable section

namespace SSet.coneSlice

open overVertex (fullSlice)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {T : SSet.{max w v}} {G : T _⦋0⦌ → Arrow (point y)}
  {Q : (SimplicialNerve C) _⦋0⦌ → Prop} (hG : IsGrowing G)
  (hQ : ∀ t z, point z = (G t).obj → Q z) (t : T _⦋0⦌)

theorem arrowsAt_const (m : SimplexCategoryᵒᵖ) (b : Fin (m.unop.len + 1)) :
    arrowsAt G (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t) b = G t := by
  show G _ = G t
  rw [← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, T.map_id_apply]

theorem contraction_fibre_mem :
    Subcomplex.range (mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫ contraction hG hQ) ≤
      landingFamily G Q t := by
  rintro m - ⟨x, rfl⟩
  show ((contraction hG hQ).app m
    ((mappingSimplex.fibre (landingFamily G Q) t).app m x.1, x.2)).1 ∈
    (landing (factorPart (G t))).obj m
  rw [contraction_app_val]
  refine chainContract_mem_landing (hG.isArrowChain _)
    (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m x.1) x.2)
    (fun a L p _ ↦ x.1.2 a L p) fun a _ L ↦ ?_
  show constSimplex (arrowsAt G (T.map _ t) a).hom L ∈
    (factorPart (G t) (arrowsAt G (T.map _ t) a).obj).obj L
  rw [arrowsAt_const t m a]
  exact ⟨sId _ L, sId_comp _⟩

/-- The contraction of the simplices landing in one arrow. -/
def contractAt : (landingFamily G Q t : SSet.{max w v}) ⊗ Δ[1] ⟶
    (landingFamily G Q t : SSet.{max w v}) :=
  Subcomplex.lift (mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫ contraction hG hQ)
    (contraction_fibre_mem hG hQ t)

theorem contractAt_ι : contractAt hG hQ t ≫ (landingFamily G Q t).ι =
    mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫ contraction hG hQ :=
  Subcomplex.lift_ι _ _

theorem contractAt_app_val {m : SimplexCategoryᵒᵖ}
    (σ : (landingFamily G Q t : SSet.{max w v}).obj m) (e : (Δ[1] : SSet.{max w v}).obj m) :
    ((contractAt hG hQ t).app m (σ, e)).1.1 =
      chainContract (arrowsAt G (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t)) σ.1.1 e
        (hG.isArrowChain _)
        (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m σ) e) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (contractAt_ι hG hQ t) m)
    ((σ, e) : ((landingFamily G Q t : SSet.{max w v}) ⊗ Δ[1]).obj m)
  refine Eq.trans (congrArg Subtype.val h) ?_
  exact contraction_app_val hG hQ ((mappingSimplex.fibre (landingFamily G Q) t).app m σ) e

/-- The vertex of the arrow in its member. -/
abbrev arrowsPoint : (landingFamily G Q t : SSet.{max w v}) _⦋0⦌ :=
  ⟨(arrowsMap hG hQ).app _ t, arrowsMap_mem_landingFamily hG hQ t⟩

theorem arrowsPoint_map_val (m : SimplexCategoryᵒᵖ) :
    ((landingFamily G Q t : SSet.{max w v}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (arrowsPoint hG hQ t)).1.1 =
        arrowChain (arrowsAt G (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t))
          (hG.isArrowChain _) := by
  have h := arrowsMap_app_val hG hQ (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t)
  rw [NatTrans.naturality_apply (arrowsMap hG hQ)] at h
  exact h

/-- The contraction onto an arrow is a collapse. -/
theorem isCollapse_contractAt : IsCollapse (contractAt hG hQ t) (arrowsPoint hG hQ t) where
  ι₀_comp := by
    rw [← cancel_mono (landingFamily G Q t).ι, Category.assoc, contractAt_ι, ι₀_comp_assoc,
      ι₀_contraction, Category.id_comp]
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  ι₁_comp := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
      Subtype.ext (Subtype.ext ?_)
    refine (contractAt_app_val hG hQ t σ _).trans ?_
    refine Eq.trans ?_ (arrowsPoint_map_val hG hQ t m).symm
    refine (chainContract_one (hG.isArrowChain _) _ _ (factorsChain_oneTime _ _) fun a ↦ ?_).trans
      (by unfold arrowChain; rfl)
    show (stdSimplex.objEquiv _).toOrderHom a = 1
    rfl
  const_comp := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Subtype.ext (Subtype.ext ?_)
    refine (contractAt_app_val hG hQ t
      ((SSet.const (X := (landingFamily G Q t : SSet.{max w v})) (arrowsPoint hG hQ t)).app m z.1)
      z.2).trans ?_
    refine Eq.trans ?_ (arrowsPoint_map_val hG hQ t m).symm
    exact (chainContract_congr rfl (arrowsPoint_map_val hG hQ t m) rfl (hG.isArrowChain _)
      (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m
        ((SSet.const (X := (landingFamily G Q t : SSet.{max w v}))
          (arrowsPoint hG hQ t)).app m z.1)) z.2)).trans
      (chainContract_arrowChain (hG.isArrowChain _) _)
  congr_faces {m} σ σ' p h := by
    refine Subtype.ext (Subtype.ext ?_)
    refine (contractAt_app_val hG hQ t σ p).trans (Eq.trans ?_
      (contractAt_app_val hG hQ t σ' p).symm)
    exact chainContract_eq_of_faces (hG.isArrowChain _) _ _ fun {m'} g hg ↦
      congrArg (fun z : (landingFamily G Q t : SSet.{max w v}).obj m' ↦ z.1.1) (h g hg)
  idem {m} σ p r h := by
    refine Subtype.ext (Subtype.ext ?_)
    refine (contractAt_app_val hG hQ t _ r).trans ?_
    refine (chainContract_congr rfl (contractAt_app_val hG hQ t σ p) rfl (hG.isArrowChain _)
      (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m
        ((contractAt hG hQ t).app m (σ, p))) r)).trans ?_
    exact (chainContract_chainContract (hG.isArrowChain _) _ _ h).trans
      (contractAt_app_val hG hQ t σ p).symm

end SSet.coneSlice
