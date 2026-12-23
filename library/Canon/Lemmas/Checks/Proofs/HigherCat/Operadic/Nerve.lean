/-
Operadic colimits in the relative nerve of a monoidal quasicategory.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.OuterDiagram
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.CellularSections
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.Tensoring

/-!
# Operadic extensions in a relative nerve

In the relative nerve of a monoidal quasicategory tensoring with objects is tensoring on both sides
in the quasicategory.  So the bar constructions of a composite algebra have operadic colimits, and
every algebra over the cellular morphisms into `I` extends by operadic colimits to all morphisms.

## Main results

* `Checks.OperadicExtension.isOperadicAt_sectionAlg`
* `Checks.OperadicExtension.exists_operadicExtension_relativeNerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat.Bridge
open Canon (NerveSection MultiSimplex EnMonoidalQuasicategory)

namespace Checks.OperadicExtension

variable (D : EnMonoidalQuasicategory.{u} 1)

/-- Two cells with their long edge give the tensor product of their values. -/
theorem isBinaryTensor_of_cells {A : SSet.{u}} {L : A ⟶ D.diagram.obj (op MultiSimplex.two)}
    {x y g : A ⟶ D.underlying}
    (h₀ : AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => (0 : Fin 2)).op) x)
    (h₁ : AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => (1 : Fin 2)).op) y)
    (hg : AreEquivalentMaps (L ≫ D.diagram.map MultiSimplex.longEdge.op) g) :
    D.IsBinaryTensor 0 x y g := by
  unfold EnMonoidalQuasicategory.IsBinaryTensor
  rw [show MultiSimplex.twoIn (0 : Fin 1) = fun _ => 2 from
    funext fun i => by rw [Subsingleton.elim i 0]; exact Function.update_self _ _ _]
  refine ⟨L, fun c => ?_, hg⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, c = fun _ => i := ⟨c 0, funext fun j => by
    rw [Subsingleton.elim j 0]⟩
  fin_cases i
  · exact h₀
  · exact h₁

/-- Tensoring with objects in the relative nerve is tensoring on both sides with objects. -/
theorem IsTensoring.exists_isTwoSidedTensoring {T : nerveUnderlying D ⟶ nerveUnderlying D}
    (hT : IsTensoring (diagramBase D.diagram) T) : ∃ x y,
      D.IsTwoSidedTensoring 0 x y ((underlyingIso D).inv ≫ T ≫ (underlyingIso D).hom) := by
  have hy : ∀ y : (nerveUnderlying D) _⦋0⦌,
      (underlyingIso D).inv ≫ const y ≫ (underlyingIso D).hom =
        const ((underlyingIso D).hom.app _ y) := fun y => by rw [const_comp, comp_const]
  induction hT with
  | id =>
    obtain ⟨x, y, h⟩ := EnMonoidalQuasicategory.IsTwoSidedTensoring.exists_id D 0
    exact ⟨x, y, by rwa [Category.id_comp, Iso.inv_hom_id]⟩
  | right y _ hT ih =>
    obtain ⟨a, b, h⟩ := ih
    obtain ⟨L, h₀, h₁, hg⟩ := exists_lift_of_isBinaryTensor D hT
    rw [hy] at h₁
    obtain ⟨w, hw⟩ := h.cons_right (isBinaryTensor_of_cells D h₀ h₁ hg)
    exact ⟨a, w, hw⟩
  | left y _ hT ih =>
    obtain ⟨a, b, h⟩ := ih
    obtain ⟨L, h₀, h₁, hg⟩ := exists_lift_of_isBinaryTensor D hT
    rw [hy] at h₀
    obtain ⟨w, hw⟩ := h.cons_left (isBinaryTensor_of_cells D h₀ h₁ hg)
    exact ⟨w, b, hw⟩

variable {D} {I : Fin 1 → SimplexCategory}

/-- The values of a composite algebra in the relative nerve at the cellular morphisms below a
morphism have its value there as an operadic colimit. -/
theorem isOperadicAt_sectionAlg (hD : Canon.HasGoodEnRelativeTensorProducts D)
    {s : NerveSection (nerveMap (Over.forget (I : MultiSimplex 1)).op) D.diagram}
    (hs : Canon.IsCompositeAlgebra s) (halg : s.PreservesCocartesian (MultiSimplex.inert 1))
    (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I) :
    IsOperadicAt (diagramBase D.diagram) (sectionAlg s) ξ := by
  have : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  let e := underlyingIso D
  let i := (DeltaN.ActCell.nerveIso ξ).inv
  let h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ nerveUnderlying D :=
    Subcomplex.lift ((_ ◁ stdSimplex.δ 0) ≫ factorisation s ξ)
      (range_le_fibre _ _ _ (δ_zero_factorisation_diagramBase s ξ))
  have hh : h ≫ e.hom = pushedBar s ξ :=
    (pushToOne_fibre_ι h (hasActiveChains_δ_zero_factorisation s ξ)).symm.trans
      (pushToOne_δ_zero_factorisation s ξ)
  obtain ⟨z, hz⟩ := hs.exists_isTensorStable_barMap_of_good le_rfl hD halg
    (DeltaN.ActCell.corollaMap.{u} ξ)
  have hb : i ▷ Δ[1] ≫ h ≫ e.hom = Canon.barMap s (DeltaN.ActCell.corollaMap.{u} ξ) := by
    rw [hh]
    exact nerveIso_pushedBar s ξ
  have h₁ : ι₁ ≫ h ≫ e.hom = SSet.const z := by
    refine (cancel_epi i).1 ?_
    rw [← ι₁_comp_assoc, hb, hz.1.ι₁_eq_const, SSet.comp_const]
  refine ⟨factorisation s ξ, h, e.inv.app _ z, δ_one_factorisation s ξ,
    isActivePushforward_factorisation s ξ, rfl, fun T hT => ?_⟩
  obtain ⟨x, y, hxy⟩ := hT.exists_isTwoSidedTensoring
  have key := hz.2 0 x y _ hxy
  rw [← hb, Category.assoc] at key
  have key' := (IsColimitCylinder.precomp_iff_rightAnodyne (by
    rw [← Category.assoc, h₁, SSet.const_comp]) i (rightAnodyne.of_isIso i)).1 key
  refine (isColimitCocone_comp_iso_iff e.hom (h ≫ T) _).1
    (isColimitCocone_iff_isColimitCylinder.2 ?_)
  simpa using key'

/-- With good relative tensor products every algebra over the cellular morphisms has an operadic
extension in the relative nerve. -/
theorem exists_operadicExtension_relativeNerve (hD : Canon.HasGoodEnRelativeTensorProducts D)
    (A : NDelta.cellOver.{u} I ⟶ Canon.relativeNerve D.diagram)
    (hA : IsDeltaAlg (NDelta.cellOverProj I) (diagramBase D.diagram) A) :
    ∃ M : NDelta.over.{u} I ⟶ Canon.relativeNerve D.diagram,
      nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M = A ∧
        IsDeltaAlg (NDelta.overProj I) (diagramBase D.diagram) M ∧
          ∀ ξ, IsOperadicAt (diagramBase D.diagram) M ξ := by
  have : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  have hline := EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits le_rfl D hD
  obtain ⟨t, ht, hext⟩ := exists_cellularSection A hA
  obtain ⟨s, hs, hst⟩ := NerveSection.exists_leftExtension_cellular hline ht
  have e : s.pullback (nerveMap (MultiSimplex.cellularOver (I : MultiSimplex 1)).ι.op) = t :=
    NerveSection.ext (funext fun _ => funext fun x => eq_of_heq (hst x))
  have hcomp := hs.isStablyComposite hline (e.symm ▸ ht)
  exact ⟨sectionAlg s, hext s e, (isDeltaAlg_sectionAlg_iff s).2 hcomp.1,
    isOperadicAt_sectionAlg hD hcomp.isCompositeAlgebra hcomp.1⟩

end Checks.OperadicExtension
