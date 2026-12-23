import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GoodDirections
import Canon.Bridge.Proofs.InfinityCat.Powers.BarProducts
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.GridStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation

/-!
# Bar colimits in the powers of a symmetric monoidal quasicategory

With good relative tensor products in dimension one every power has bar colimits, and the maps of
finite pointed sets preserve them.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.hasBarColimits_gridDiagram_of_good`
* `Canon.SymmetricMonoidalQuasicategory.preservesColimitOf_gridDiagram_map`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon.SymmetricMonoidalQuasicategory

open MultiSimplex EnMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u})
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include hgood

/-- Every power has bar colimits. -/
theorem hasBarColimits_gridDiagram_of_good (Y : SegalGamma) :
    HasBarColimits ((lineThrough (0 : Fin 1)).op ⋙ (S.gridDiagram 1).obj Y) :=
  hasBarColimits_of_isCategoricalEquivalence_pi (ι := Fin Y.card)
    (G := fun _ ↦ (lineThrough (0 : Fin 1)).op ⋙ (S.gridDiagram 1).obj (SegalGamma.mk 1))
    (fun _ _ ↦ S.isQuasicategory _)
    (fun β ↦ Functor.whiskerLeft _ ((S.gridDiagram 1).map (SegalGamma.proj Y.card β)))
    (fun _ ↦ S.isQuasicategory _) (fun _ ↦ S.segal_gridDiagram Y.card _) fun _ ↦ hgood 0

omit hgood in
/-- A map of finite pointed sets preserves the colimit of a diagram in a power whose components
have tensor stable colimits. -/
theorem preservesColimitOf_gridDiagram_map_of_stable {k₀ : MultiSimplex 1} (φ : one 1 ⟶ k₀)
    {v : MultiSimplex 1} (hv : v = one 1) {Y Y' : SegalGamma} (g : Y ⟶ Y')
    (d : SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ) ⟶
      ((S.gridDiagram 1).obj Y).obj (op v))
    (hd : ∀ β : Fin Y.card, ∃ K z, SSet.ι₀ ≫ K =
        (d ≫ ((S.gridDiagram 1).map (SegalGamma.proj Y.card β)).app (op v)) ≫
          eqToHom (congrArg (fun w ↦ (S.underlyingEn 1).diagram.obj (op w)) hv) ∧
      (S.underlyingEn 1).IsTensorStable K z) :
    SSet.PreservesColimitOf (((S.gridDiagram 1).map g).app (op v)) d := by
  subst hv
  intro k z hk₀ hk
  have : ∀ r, SSet.Quasicategory (((S.gridDiagram 1).obj r).obj (op (one 1))) :=
    fun _ ↦ S.isQuasicategory _
  have : SSet.Quasicategory (S.underlyingEn 1).underlying := S.isQuasicategory _
  obtain ⟨H, hH, -⟩ := hk.exists_homotopy
  have hk₁ : SSet.ι₁ ≫ k = SSet.const z := by rw [← hH]; exact H.h₁
  refine (SSet.isColimitCylinder_iff_pi (S.segal_gridDiagram Y'.card _)
    (by rw [← Category.assoc, hk₁, SSet.const_comp])).2 fun β' ↦ ?_
  let g' : Y ⟶ SegalGamma.mk 1 := g ≫ SegalGamma.proj Y'.card β'
  suffices h : SSet.IsColimitCylinder (k ≫ ((S.gridDiagram 1).map g').app (op (one 1)))
      ((((S.gridDiagram 1).map g').app (op (one 1))).app _ z) by
    rw [Functor.map_comp, NatTrans.comp_app] at h
    rw [Category.assoc]
    exact h
  obtain ⟨a, f, hg, hf⟩ := S.exists_isTensor_gridDiagram_map le_rfl g'
  refine (IsTensorStable.tensor (isWeakEquivalence_terminalFrom_nerve_barIndex φ)
    (isWeakEquivalence_nerve_diag_barIndex φ) ⟨_, H, hH⟩ hg fun c hc ↦ ?_).1
  obtain ⟨β, hβ⟩ := hf c hc
  rw [hβ]
  have hkβ := (SSet.isColimitCylinder_iff_pi (S.segal_gridDiagram Y.card _) hk₁).1 hk β
  obtain ⟨K, w, hK₀, hK⟩ := hd β
  replace hK₀ : SSet.ι₀ ≫ K =
      SSet.ι₀ ≫ k ≫ ((S.gridDiagram 1).map (SegalGamma.proj Y.card β)).app (op (one 1)) :=
    (hK₀.trans (Category.comp_id _)).trans (by rw [← hk₀, Category.assoc])
  exact ⟨hkβ, fun i x y G hG ↦ hK.1.comp_of_ι₀_eq hkβ hK₀ G (hK.2 i x y G hG)⟩

/-- The maps of finite pointed sets preserve bar colimits of algebras in the powers. -/
theorem preservesColimitOf_gridDiagram_map {Y Y' : SegalGamma} (g : Y ⟶ Y')
    (s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op)
        ((lineThrough (0 : Fin 1)).op ⋙ (S.gridDiagram 1).obj Y))
    (hs : s.PreservesCocartesian (MultiSimplex.inert 1)) :
    SSet.PreservesColimitOf
      (((S.gridDiagram 1).map g).app (op ((lineThrough (0 : Fin 1)).obj (one 1))))
      (barDiagram s) := by
  refine S.preservesColimitOf_gridDiagram_map_of_stable longEdge
    ((lineThrough_obj 0 _).trans (by simp)) g _ fun β ↦ ?_
  let π : (lineThrough (0 : Fin 1)).op ⋙ (S.gridDiagram 1).obj Y ⟶
      (lineThrough (0 : Fin 1)).op ⋙ (S.underlyingEn 1).diagram :=
    Functor.whiskerLeft _ ((S.gridDiagram 1).map (SegalGamma.proj Y.card β))
  obtain ⟨K, w, hK₀, hK⟩ := hasLineBarColimits_of_hasBarColimits le_rfl (S.underlyingEn 1) hgood 0
    (s.push π) (fun e h he ↦ SSet.isEquivalenceEdge_mk'_app (hs e h he) _)
  rw [barDiagram_push] at hK₀
  exact ⟨K, w, hK₀, hK⟩

end Canon.SymmetricMonoidalQuasicategory
