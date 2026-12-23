import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageCellular

/-!
# Families of cellular algebras in the image glue

Compatible families of cellular algebras in the image of a replete inclusion over the two halves
of a cut glue relative to boundaries: they glue in the target, and every vertex of the glued
family is in the image.

## Main results

* `Canon.exists_lift_imageCellular`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open Canon.MultiSimplex (IsInert cellularForget)
open Canon.SimplicialSpace (frontIncl backIncl)
open Canon.MultiSimplicialSpace (directionFunctor)

universe u

namespace Canon

variable {n : ℕ}

/-- Restriction along inert maps commutes with the maps of the simplicial spaces of cellular
levels. -/
theorem cellularRestrict_map {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k k' : MultiSimplex n}
    (h : k' ⟶ k) (hh : IsInert h) {b b' : SimplexCategory} (θ : b' ⟶ b) :
    cellularRestrict F h hh (𝟙 b) ≫ (cellularLevels F k').map θ.op =
      (cellularLevels F k).map θ.op ≫ cellularRestrict F h hh (𝟙 b') := by
  refine SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
  refine NerveSection.ext (funext fun _ ↦ funext fun x ↦ eq_of_heq
    (NerveSection.app_congr_heq t.1 (Prod.ext (Prod.ext rfl ?_) rfl)))
  exact SSet.stdSimplex.objEquiv.injective
    ((Category.comp_id (SSet.stdSimplex.objEquiv x.1.2 ≫ θ)).trans
      (congrArg (· ≫ θ) (Category.comp_id (SSet.stdSimplex.objEquiv x.1.2)).symm))

variable {R D : EnMonoidalQuasicategory.{u} n} {ι : R.diagram ⟶ D.diagram}

/-- The inclusions of the families in the image commute with the maps of the simplicial
spaces. -/
theorem imageCellularIncl_map (k : MultiSimplex n) {b b' : SimplexCategoryᵒᵖ} (θ : b ⟶ b') :
    (imageCellularLevels ι k).map θ ≫ imageCellularIncl ι k b' =
      imageCellularIncl ι k b ≫ (cellularLevels D.diagram k).map θ :=
  rfl

/-- Compatible families of cellular algebras in the image over the two halves of a cut glue
relative to boundaries. -/
theorem exists_lift_imageCellular (hι : IsRepleteInclusion ι) (i : Fin n) (k : MultiSimplex n)
    (b : SimplexCategory) (m l q : ℕ)
    (s : (∂Δ[q] : SSet.{u}) ⟶
      (imageCellularLevels ι ((directionFunctor i k).obj ⦋m + l⦌)).obj (op b))
    (a : Δ[q] ⟶ (imageCellularLevels ι ((directionFunctor i k).obj ⦋m⦌)).obj (op b))
    (c : Δ[q] ⟶ (imageCellularLevels ι ((directionFunctor i k).obj ⦋l⦌)).obj (op b))
    (hsa : s ≫ imageCellularRestrict ι b _ (MultiSimplex.isInert_frontIncl i k m l) =
      (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex).ι ≫ a)
    (hsc : s ≫ imageCellularRestrict ι b _ (MultiSimplex.isInert_backIncl i k m l) =
      (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex).ι ≫ c)
    (hac : a ≫ imageCellularRestrict ι b _
        (MultiSimplex.isInert_const i k ⦋m⦌ (Fin.last m)) =
      c ≫ imageCellularRestrict ι b _ (MultiSimplex.isInert_const i k ⦋l⦌ 0)) :
    ∃ t : Δ[q] ⟶ (imageCellularLevels ι ((directionFunctor i k).obj ⦋m + l⦌)).obj (op b),
      (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex).ι ≫ t = s ∧
        t ≫ imageCellularRestrict ι b _ (MultiSimplex.isInert_frontIncl i k m l) = a ∧
          t ≫ imageCellularRestrict ι b _ (MultiSimplex.isInert_backIncl i k m l) = c := by
  obtain ⟨t, hts, hta, htc⟩ := D.hasCellularGluing i k b m l q (s ≫ imageCellularIncl ι _ _)
    (a ≫ imageCellularIncl ι _ _) (c ≫ imageCellularIncl ι _ _)
    (by rw [Category.assoc, ← imageCellularRestrict_incl, ← Category.assoc, hsa, Category.assoc])
    (by rw [Category.assoc, ← imageCellularRestrict_incl, ← Category.assoc, hsc, Category.assoc])
    (by rw [Category.assoc, ← imageCellularRestrict_incl, ← Category.assoc, hac, Category.assoc,
      imageCellularRestrict_incl, Category.assoc])
  -- every vertex of the glued family is in the image
  have hv : ∀ (p : SimplexCategoryᵒᵖ) (z : (Δ[q] : SSet.{u}).obj p) r j,
      IsImageCellular ι (NerveSection.atParam
        (p := nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌)))
        ((t.app p z).1.atParam r) j) := by
    intro p z r j
    let r₀ : SSet.stdSimplex.{0}.obj ⦋0⦌ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    let θ : ⦋0⦌ ⟶ b := SimplexCategory.const ⦋0⦌ b (SSet.stdSimplex.obj₀Equiv j)
    let z₀ := (Δ[q] : SSet.{u}).map (SSet.stdSimplex.objEquiv r).op z
    let x := ((cellularLevels D.diagram _).map θ.op).app _ (t.app _ z₀)
    have hF : ∀ {k' : MultiSimplex n} (g : k' ⟶ _) (hg : IsInert g)
        (d : Δ[q] ⟶ (imageCellularLevels ι k').obj (op b)),
        t ≫ cellularRestrict D.diagram g hg (𝟙 b) = d ≫ imageCellularIncl ι _ _ →
        ∃ y, (imageCellularIncl ι _ _).app _ y =
          (cellularRestrict D.diagram g hg (𝟙 ⦋0⦌)).app _ x := fun g hg d hd ↦ by
      refine ⟨((imageCellularLevels ι _).map θ.op).app _ (d.app _ z₀), ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (imageCellularIncl_map _ θ.op) _)
        (d.app _ z₀)).trans ?_
      refine (congrArg (((cellularLevels D.diagram _).map θ.op).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hd _) z₀).symm).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (cellularRestrict_map g hg θ) _)
        (t.app _ z₀)
    have h := exists_imageCellular_glue hι i k m l x (hF _ _ a hta) (hF _ _ c htc) r₀ r₀
    have e : NerveSection.atParam
        (p := nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌)))
        (x.1.atParam r₀) r₀ = NerveSection.atParam
        (p := nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌)))
        ((t.app p z).1.atParam r) j := by
      rw [show x.1 = (((cellularLevels D.diagram _).map θ.op).app _
          (((cellularLevels D.diagram _).obj (op b)).map (SSet.stdSimplex.objEquiv r).op
            (t.app p z))).1 from congrArg (fun w ↦ ((((cellularLevels D.diagram _).map θ.op).app
              (op ⦋0⦌)) w).1) (NatTrans.naturality_apply t _ z)]
      refine NerveSection.ext (funext fun v ↦ funext fun w ↦ eq_of_heq
        (NerveSection.app_congr_heq (t.app p z).1 (Prod.ext (Prod.ext rfl ?_) ?_)))
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun _ ↦ congrArg (SSet.stdSimplex.objEquiv r).toOrderHom
            (Subsingleton.elim (α := Fin 1) ((SSet.stdSimplex.objEquiv r₀).toOrderHom 0) 0))))
    exact e ▸ h
  let t' : Δ[q] ⟶ (imageCellularLevels ι ((directionFunctor i k).obj ⦋m + l⦌)).obj (op b) :=
    { app := fun p ↦ ↾fun z ↦ ⟨(t.app p z).1, hv p z, (t.app p z).2.2⟩
      naturality := fun p p' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Subtype.ext ?_
        exact congrArg (fun w : ((cellularLevels D.diagram _).obj (op b)).obj p' ↦ w.1)
          (NatTrans.naturality_apply t g z) }
  have ht' : t' ≫ imageCellularIncl ι _ _ = t := rfl
  refine ⟨t', ?_, ?_, ?_⟩
  · rw [← cancel_mono (imageCellularIncl ι _ _), Category.assoc, ht', hts]
  · rw [← cancel_mono (imageCellularIncl ι _ _), Category.assoc, imageCellularRestrict_incl,
      reassoc_of% ht', hta]
  · rw [← cancel_mono (imageCellularIncl ι _ _), Category.assoc, imageCellularRestrict_incl,
      reassoc_of% ht', htc]

end Canon
