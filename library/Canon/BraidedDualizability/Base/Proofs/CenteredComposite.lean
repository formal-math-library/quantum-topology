import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.Lemmas.PrTensor.CenteredCompositeExistence

/-!
# Vertical composites of centered bimodule categories in the two parts of the library

A centered structure on a composite is fixed by its values at the pairs of the two factors on
the objects `m ⊠ n`, so composites of this library and of the other one agree.

* `BraidedDualizability.isComposite_centered`: a composite is one of the other part of the library.
* `BraidedDualizability.nonempty_centeredComposite_of_isComposite`,
  `BraidedDualizability.nonempty_centeredComposite_centeredBack`: and conversely.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open Canon.Bridge.PrTensorCells

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k}
  {C D E : PrTensor.CentralAlg A B}

/-- Centered bimodule categories on one bimodule category that agree at the pairs of the two
factors are equal. -/
theorem centeredBimod_ext {P : PrTensor.BimodCatB C.toTensCat D.toTensCat}
    {M N : PrTensor.CenteredBimod C D} (hM : M.toBimodCatB = P) (hN : N.toBimodCatB = P)
    (hl : ∀ a : A.carrier, HEq (M.centering (a, 𝟙_ B.bop.carrier))
      (N.centering (a, 𝟙_ B.bop.carrier)))
    (hr : ∀ b : B.bop.carrier, HEq (M.centering (𝟙_ A.carrier, b))
      (N.centering (𝟙_ A.carrier, b))) : M = N := by
  rw [← centeredBack_centered M, ← centeredBack_centered N]
  obtain ⟨PM, ηM, _, _, _, _⟩ := M
  obtain ⟨PN, ηN, _, _, _, _⟩ := N
  subst hM
  subst hN
  congr 1
  dsimp only [centered]
  congr 1
  · exact centeredStructure_ext (funext fun a => eq_of_heq (hl a))
  · exact centeredStructure_ext (funext fun b => eq_of_heq (hr b))

variable {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
  {Q : PrTensor.CenteredBimod C E}

/-- A composite is a composite of the other part of the library. -/
theorem isComposite_centered (c : PrTensor.CenteredBimod.Composite M N Q) :
    (centered M).IsComposite (centered N) (centered Q) := by
  refine ⟨bimodComposite c.toComposite,
    isBalancedDeligneKellyProduct_bimodComposite c.toComposite,
    fun (a : A.carrier) (m : M.carrier) (n : N.carrier) => ?_,
    fun (b : B.bop.carrier) (m : M.carrier) (n : N.carrier) => ?_⟩
  · refine (congrArg (· ≫ μᵣ (c.toComposite.functor.functor.obj m) n
      (E.functor.obj (a, 𝟙_ B.bop.carrier)).1) (c.centering_eq (a, 𝟙_ B.bop.carrier) m n)).trans ?_
    simp only [Category.assoc]
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    rfl
  · refine (congrArg (· ≫ μᵣ (c.toComposite.functor.functor.obj m) n
      (E.functor.obj (𝟙_ A.carrier, b)).1) (c.centering_eq (𝟙_ A.carrier, b) m n)).trans ?_
    simp only [Category.assoc]
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    rfl

/-- A composite of the other part of the library is a composite. -/
theorem nonempty_centeredComposite_of_isComposite
    (h : (centered M).IsComposite (centered N) (centered Q)) :
    Nonempty (PrTensor.CenteredBimod.Composite M N Q) := by
  obtain ⟨T, hT, hl, hr⟩ := h
  let c : PrTensor.BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB :=
    bimodCompositeBack T hT
  refine ⟨⟨c, centeredBimod_ext (P := Q.toBimodCatB) rfl rfl (fun a => ?_) fun b => ?_⟩⟩
  · refine heq_of_eq ((PrTensor.CenteredBimod.Composite.existsUnique_isCenteringExtension
      M N c (a, 𝟙_ B.bop.carrier)).choose_spec.2 (Q.centering (a, 𝟙_ B.bop.carrier))
      ⟨fun f => Q.actionHomRight_comp_centering _ f, fun m n => ?_⟩)
    rw [← cancel_mono (μᵣ (c.functor.functor.obj m) n (E.functor.obj (a, 𝟙_ B.bop.carrier)).1)]
    simp only [Category.assoc]
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    exact hl a m n
  · refine heq_of_eq ((PrTensor.CenteredBimod.Composite.existsUnique_isCenteringExtension
      M N c (𝟙_ A.carrier, b)).choose_spec.2 (Q.centering (𝟙_ A.carrier, b))
      ⟨fun f => Q.actionHomRight_comp_centering _ f, fun m n => ?_⟩)
    rw [← cancel_mono (μᵣ (c.functor.functor.obj m) n (E.functor.obj (𝟙_ A.carrier, b)).1)]
    simp only [Category.assoc]
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    exact hr b m n

/-- A vertical composite of the other part of the library gives one of this library. -/
theorem nonempty_centeredComposite_centeredBack {U : Canon.CenteredBimodule (alg C) (alg D)}
    {V : Canon.CenteredBimodule (alg D) (alg E)} {W : Canon.CenteredBimodule (alg C) (alg E)}
    (h : U.IsComposite V W) :
    Nonempty (PrTensor.CenteredBimod.Composite (centeredBack U) (centeredBack V)
      (centeredBack W)) := by
  refine nonempty_centeredComposite_of_isComposite ?_
  rwa [centered_centeredBack, centered_centeredBack, centered_centeredBack]

variable (M N) in
/-- Composable centered bimodule categories have a composite. -/
theorem exists_centeredComposite :
    ∃ Q : PrTensor.CenteredBimod C E, Nonempty (PrTensor.CenteredBimod.Composite M N Q) := by
  obtain ⟨P, ⟨c⟩⟩ := exists_bimodComposite M.toBimodCatB N.toBimodCatB
  exact ⟨_, ⟨PrTensor.CenteredBimod.Composite.ofBimodComposite M N c⟩⟩

end BraidedDualizability
