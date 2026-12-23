/-
The moment map of an object of a braided module category, through the left action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Action
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.TensorCat.BraidedPairing
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.MomentMap

/-!
# Moment maps for a right and for a left action

For the left action `a ⊙ₗ m = m ⊙ᵣ a` the internal endomorphisms are the braided opposite of
those of the right action, and the moment map of an object for the loops `E⁻¹` is its moment map
for `E`.

* `FactorizationHomology.Bridge.algIsoBraidedOpposite`: the two algebras.
* `FactorizationHomology.Bridge.exists_forall_isMomentMap_iff`: existence and uniqueness.
-/

universe v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction
open scoped MonObj

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] (E : TensorCat.BraidedModuleCategory A M)
  (N : M) [(actionLeft A N).IsLeftAdjoint]

attribute [local instance] leftActionOfRight

/-- Maps into the internal endomorphisms agree if their evaluations do. -/
theorem internalHomEv_ext {c : A} {f g : c ⟶ (internalEnd N).X}
    (h : N ⊴ᵣ f ≫ internalHomEv N N = N ⊴ᵣ g ≫ internalHomEv N N) : f = g :=
  Canon.InternalEnd.ext (adjunctionOfRight N) h

/-- The internal endomorphisms of the left action are the braided opposite of those of the
right one. -/
def algIsoBraidedOpposite :
    Canon.InternalEnd.alg (adjunctionOfRight N) ≅ Mon.braidedOpposite (internalEnd (A := A) N) :=
  Mon.mkIso (Iso.refl _)
    (by
      refine internalHomEv_ext N ?_
      change N ⊴ᵣ (Canon.InternalEnd.one (adjunctionOfRight N) ≫ 𝟙 _) ≫ _ =
        N ⊴ᵣ (η[(internalEnd (A := A) N).X]) ≫ _
      rw [Category.comp_id]
      exact (Canon.InternalEnd.one_ev (adjunctionOfRight N)).trans
        (Canon.InternalEnd.transpose_ev (adjunctionOfRight N) (ρᵣ N).hom).symm)
    (by
      refine internalHomEv_ext N ?_
      have hc : N ⊴ᵣ μ[(internalEnd (A := A) N).X] ≫ internalHomEv N N =
          (αᵣ N (internalEnd N).X (internalEnd N).X).hom ≫
            internalHomEv N N ⊵ᵣ (internalEnd N).X ≫ internalHomEv N N :=
        Canon.InternalEnd.transpose_ev (adjunctionOfRight N) (a := (internalEnd N).X ⊗ _) _
      change N ⊴ᵣ (Canon.InternalEnd.act (adjunctionOfRight N) N ≫ 𝟙 _) ≫ _ =
        N ⊴ᵣ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (β_ (internalEnd N).X (internalEnd N).X).hom ≫
          μ[(internalEnd (A := A) N).X]) ≫ _
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      refine Eq.trans ?_ (((congrArg (· ≫ _) (actionHomRight_comp N _ _)).trans
        (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) hc)).symm
      exact (Canon.InternalEnd.act_ev (adjunctionOfRight N) N).trans (Category.assoc _ _ _))

theorem hom_comp_algIsoBraidedOpposite {R : Mon A}
    (f : R ⟶ Canon.InternalEnd.alg (adjunctionOfRight (A := A) N)) :
    (f ≫ (algIsoBraidedOpposite N).hom).hom = f.hom :=
  Category.comp_id f.hom

variable (F : BraidedCategory.CoendAlgebra A)

/-- A map into the braided opposite is the moment map exactly when, on each pair, it evaluates
to the contracted loop of the left action. -/
theorem isMomentMap_iff (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)) :
    IsMomentMap F N E.aut ρ.hom ↔ ∀ (V : A) [HasRightDual V],
      N ⊴ᵣ (F.ι V ≫ ρ.hom) ≫ internalHomEv N N =
        letI := loopsOfRight E
        Canon.loopContraction N V := by
  let := loopsOfRight E
  unfold IsMomentMap
  rw [and_iff_right (fun {m m' a a'} f g => E.aut_naturality (m := m) (m' := m') (x := a) (x' := a') f g)]
  refine forall₂_congr fun V _ => Eq.congr_right (Eq.trans (b := N ⊴ᵣ (β_ (Vᘁ : A) V).hom ≫
    (αᵣ N V (Vᘁ : A)).hom ≫ (E.aut N V).inv ⊵ᵣ (Vᘁ : A) ≫ (αᵣ N V (Vᘁ : A)).inv ≫
      N ⊴ᵣ (β_ (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom) ?_ (Eq.symm ?_))
  · have h := congrArg (· ≫ (ρᵣ N).hom)
      (TensorCat.BraidedModuleCategory.conj_inv_comp_pairing E N (ε_ V (Vᘁ : A)))
    simp only [Category.assoc] at h
    exact h.symm
  change (((N ⊴ᵣ (β_ (Vᘁ : A) V).hom ≫ (αᵣ N V (Vᘁ : A)).hom) ≫
      (E.aut N V).inv ⊵ᵣ (Vᘁ : A) ≫ (αᵣ N V (Vᘁ : A)).inv ≫ N ⊴ᵣ (β_ (Vᘁ : A) V).inv) ≫
        N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom) = _
  simp only [Category.assoc]

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint]

/-- An object has exactly one moment map. -/
theorem exists_forall_isMomentMap_iff :
    ∃ ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
      ∀ ρ' : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
        IsMomentMap F N E.aut ρ'.hom ↔ ρ' = ρ := by
  let := loopsOfRight E
  obtain ⟨ρ, -, hρ⟩ :=
    Canon.InternalEnd.exists_momentMap (adjunctionOfRight (A := A) N) (coendToOther F)
  have hev : ∀ (V : A) [HasRightDual V],
      N ⊴ᵣ (F.ι V ≫ (ρ ≫ (algIsoBraidedOpposite N).hom).hom) ≫ internalHomEv N N =
        Canon.loopContraction N V := fun V _ => by
    rw [hom_comp_algIsoBraidedOpposite]
    exact hρ V
  refine ⟨ρ ≫ (algIsoBraidedOpposite N).hom, fun ρ' => ⟨fun h => ?_, ?_⟩⟩
  · exact Mon.Hom.ext ((coendToOther F).isUniversal.hom_ext fun V _ =>
      internalHomEv_ext N (((isMomentMap_iff E N F ρ').1 h V).trans (hev V).symm))
  · rintro rfl
    exact (isMomentMap_iff E N F _).2 hev

end FactorizationHomology.Bridge
