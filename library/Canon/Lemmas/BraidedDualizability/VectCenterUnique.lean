/-
Monoidal functors from vector spaces to a Drinfeld centre are determined up to isomorphism.
-/
import Canon.Lemmas.BraidedDualizability.VectFunctorUnique
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Monoidal functors from vector spaces to a Drinfeld centre

Two monoidal functors from the vector spaces to the Drinfeld centre of a tensor category in the
presentable setting, cocontinuous and linear to the tensor category, are isomorphic by a
monoidal isomorphism: the isomorphism of the underlying functors commutes with the
half-braidings, since it does so at `k`, where it is a morphism of the centre.

* `BraidedDualizability.exists_monoidal_natIso_center`
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k] (T : TensCat k) (G G' : ModuleCat.{u} k ⥤ Center T.carrier)
  [G.Monoidal] [G'.Monoidal]

/-- Two monoidal functors from vector spaces to the centre of a tensor category, cocontinuous
and linear to the tensor category, are isomorphic by a monoidal isomorphism. -/
theorem exists_monoidal_natIso_center
    (hG : IsCocontinuousLinear k (G ⋙ Center.forget T.carrier))
    (hG' : IsCocontinuousLinear k (G' ⋙ Center.forget T.carrier)) :
    ∃ e : G ≅ G', NatTrans.IsMonoidal e.hom := by
  have := hG.1
  have := hG.2.1
  have := hG.2.2
  have := hG'.1
  have := hG'.2.1
  have := hG'.2.2
  have : ∀ x : T.carrier, PreservesColimitsOfSize.{u, u} (tensorRight x) := fun x =>
    T.isPrTensor.preservesColimits_tensorRight x
  obtain ⟨e, he⟩ := exists_monoidal_natIso_of_moduleCat (k := k)
    (G ⋙ Center.forget T.carrier) (G' ⋙ Center.forget T.carrier)
  have hε : ∀ (H : ModuleCat.{u} k ⥤ Center T.carrier) [H.Monoidal],
      ε (H ⋙ Center.forget T.carrier) = (ε H).f := fun H => Category.id_comp _
  have hμ : ∀ (H : ModuleCat.{u} k ⥤ Center T.carrier) [H.Monoidal] (V W : ModuleCat.{u} k),
      μ (H ⋙ Center.forget T.carrier) V W = (μ H V W).f := fun H _ V W => Category.id_comp _
  let c : G.obj (𝟙_ _) ⟶ G'.obj (𝟙_ _) := η G ≫ ε G'
  have hc : e.hom.app (𝟙_ _) = c.f := by
    refine (cancel_epi (ε (G ⋙ Center.forget T.carrier))).1 (he.unit.trans ?_)
    rw [hε G, hε G']
    exact congrArg Center.Hom.f (show ε G' = ε G ≫ c by simp [c])
  have hcomm : ∀ (V : ModuleCat.{u} k) (U : T.carrier),
      e.hom.app V ▷ U ≫ ((G'.obj V).2.β U).hom = ((G.obj V).2.β U).hom ≫ U ◁ e.hom.app V := by
    intro V U
    let L : (G ⋙ Center.forget T.carrier) ⋙ tensorRight U ⟶
        (G' ⋙ Center.forget T.carrier) ⋙ tensorLeft U :=
      { app := fun V => e.hom.app V ▷ U ≫ ((G'.obj V).2.β U).hom
        naturality := fun V V' f => by
          have h : (G.map f).f ≫ e.hom.app V' = e.hom.app V ≫ (G'.map f).f := e.hom.naturality f
          change (G.map f).f ▷ U ≫ e.hom.app V' ▷ U ≫ _ =
            (e.hom.app V ▷ U ≫ _) ≫ U ◁ (G'.map f).f
          refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
          rw [h]
          refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
          exact (congrArg (_ ≫ ·) ((G'.map f).comm U)).trans (Category.assoc _ _ _).symm }
    let R : (G ⋙ Center.forget T.carrier) ⋙ tensorRight U ⟶
        (G' ⋙ Center.forget T.carrier) ⋙ tensorLeft U :=
      { app := fun V => ((G.obj V).2.β U).hom ≫ U ◁ e.hom.app V
        naturality := fun V V' f => by
          have h : (G.map f).f ≫ e.hom.app V' = e.hom.app V ≫ (G'.map f).f := e.hom.naturality f
          change (G.map f).f ▷ U ≫ _ ≫ _ = (_ ≫ U ◁ e.hom.app V) ≫ U ◁ (G'.map f).f
          refine (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) ((G.map f).comm U)).trans ?_)
          refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine congrArg (_ ≫ ·) ?_
          exact ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U ◁ ·) h)).trans
            (MonoidalCategory.whiskerLeft_comp _ _ _) }
    have h : L = R := PrTensorLemmas.natTrans_ext_of_app_unit (by
      change e.hom.app (𝟙_ _) ▷ U ≫ _ = _ ≫ U ◁ e.hom.app (𝟙_ _)
      rw [hc]
      exact c.comm U)
    exact congr_app h V
  let a : ∀ V, G.obj V ⟶ G'.obj V := fun V => ⟨e.hom.app V, hcomm V⟩
  have : ∀ V, IsIso (a V).f := fun V => inferInstanceAs (IsIso (e.hom.app V))
  refine ⟨NatIso.ofComponents (fun V => Center.isoMk (a V))
    (fun f => Center.ext _ _ (e.hom.naturality f)), ?_, fun V W => ?_⟩
  · have h := he.unit
    rw [hε G, hε G'] at h
    exact Center.ext _ _ h
  · have h := he.tensor V W
    rw [hμ G, hμ G'] at h
    exact Center.ext _ _ h

end BraidedDualizability
