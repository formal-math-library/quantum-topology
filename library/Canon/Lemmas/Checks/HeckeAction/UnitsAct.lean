import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Units act trivially on modules

In a module over a symmetric monoidal infinity-category a unit acts as it is forgotten: on diagrams
of pairs of a unit and an object, acting and forgetting are naturally equivalent.

## Main results

* `InfinityCat.IsCommutativeModule.areNaturallyEquivalent_act_unit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **A unit acts as it is forgotten.** -/
theorem IsCommutativeModule.areNaturallyEquivalent_act_unit (H : IsCommutativeModule q s r)
    {K : SSet.{u}} (i : K ⟶ fibre s (NMarked.pt 1)) {v : (underlying q : SSet.{u}) _⦋0⦌}
    (hv : IsUnitVertex q v.1)
    (hi : i ≫ fibreMapOver NMarked.collapse r H.comp_eq (NMarked.pt 1) = SSet.const v)
    {A B : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hA : IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) A)
    (hB : IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) B) :
    AreNaturallyEquivalent (i ≫ A) (i ≫ B) := by
  have hs := H.isCoCartesianFibration
  have hq := H.isSymmetricMonoidal.isCoCartesianFibration
  have := hs.1
  have := hq.1
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre s (NMarked.pt 1) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre (S := nerve (MarkedFin.{u} Unit)) s
    (nerveEquiv.symm (MarkedFin.of.{u} 0)) : SSet.{u}) := quasicategory_fibre s _
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  let j : MarkedFin.of.{u} (ι := Unit) 0 ⟶ MarkedFin.of 1 := fun a : Fin 0 => a.elim0
  obtain ⟨J, hJ⟩ : ∃ J : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 1),
    IsAssociatedFunctor s (nerve.edgeMk j) J :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hs _
  obtain ⟨I, hI⟩ : ∃ I : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
    IsAssociatedFunctor s (nerve.edgeMk (𝟙 (MarkedFin.of.{u} (ι := Unit) 0))) I :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hs _
  have hI' : AreNaturallyEquivalent I (𝟙 _) := hI.areNaturallyEquivalent_edgeMk_id hs
  have hJA : AreNaturallyEquivalent (J ≫ A) (𝟙 _) :=
    (hJ.areNaturallyEquivalent_comp hs (funext fun a : Fin 0 => a.elim0) hA hI).trans hI'
  have hJB : AreNaturallyEquivalent (J ≫ B) (𝟙 _) :=
    (hJ.areNaturallyEquivalent_comp hs (funext fun a : Fin 0 => a.elim0) hB hI).trans hI'
  obtain ⟨B', hB', hE⟩ := H.segal 1
  have hBB : AreNaturallyEquivalent B B' := hB.areNaturallyEquivalent hs rfl hB'
  obtain ⟨U, z, hU, hUv⟩ := hv.exists_transport H.isSymmetricMonoidal
  have hU' : IsAssociatedFunctor q ((nerve.edgeMk j).map NMarked.collapse) U := by
    obtain ⟨h, hh, h₀, h₁⟩ := hU
    have e : ((nerve.edgeMk j).map NMarked.collapse).edge = (NFin.fold 0).edge :=
      (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (funext fun a : Fin 0 => a.elim0))
    exact ⟨h, e ▸ hh, h₀, h₁⟩
  let R₀ : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre q (NFin.pt 0) :=
    fibreMapOver NMarked.collapse r H.comp_eq (NMarked.pt 0)
  let R₁ : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre q (NFin.pt 1) :=
    fibreMapOver NMarked.collapse r H.comp_eq (NMarked.pt 1)
  have hJR : AreNaturallyEquivalent (J ≫ R₁) (R₀ ≫ U) :=
    FurtherNotions.areNaturallyEquivalent_comp_fibreMapOver hq NMarked.collapse r H.comp_eq
      H.isCoCartesianEdge_map hJ hU'
  have hR : AreNaturallyEquivalent R₀ (SSet.const z) :=
    H.isSymmetricMonoidal.areNaturallyEquivalent_of_rho (G := fun i : Fin 0 => i.elim0)
      (fun i => i.elim0) fun i => i.elim0
  have h₁ : AreNaturallyEquivalent ((i ≫ B) ≫ J ≫ R₁) (SSet.const v) := by
    have := (hJR.trans (hR.comp_right U)).comp_left (i ≫ B)
    rw [const_comp, comp_const] at this
    exact this.trans (hUv K)
  have h₂ : AreNaturallyEquivalent ((i ≫ B) ≫ J ≫ B') (i ≫ B') := by
    have := ((hBB.symm.comp_left J).trans hJB).comp_left (i ≫ B)
    rw [Category.comp_id] at this
    exact this.trans (hBB.comp_left i)
  have key : AreNaturallyEquivalent ((i ≫ B) ≫ J) i := by
    refine hE.cancel_right ?_
    have := h₁.prod_lift h₂
    rw [← Category.assoc, ← Category.assoc, ← comp_lift] at this
    have e : lift (SSet.const v) (i ≫ B') = i ≫ lift R₁ B' :=
      (congrArg (fun k => lift k (i ≫ B')) hi.symm).trans (comp_lift i R₁ B').symm
    exact e ▸ this
  have := (key.symm.comp_right A).trans (by
    have := hJA.comp_left (i ≫ B)
    rwa [Category.comp_id, ← Category.assoc] at this)
  exact this

end InfinityCat

end
