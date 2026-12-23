import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.BimoduleAdjoints
import Canon.PrTensor.SubBrTens

/-!
# Adjoints of the 2-morphisms of `BrFus`: the cells

In characteristic zero a finite semisimple centered bimodule category between multifusion
central algebras has a left and a right adjoint in which every cell is one of `BrFus`: the
adjoint, the two composites, the unit and the counit, together with the comparisons of the two
zigzags with identities on generators.

* `BraidedDualizability.BimoduleAdjoints.Data`: the cells of an adjunction with those comparisons.
* `BraidedDualizability.BimoduleAdjoints.exists_data_two`: they exist on both sides, in `BrFus`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Propositions 5.17 and 5.18 and Lemma 5.19.
-/

universe u

namespace BraidedDualizability.BimoduleAdjoints

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open Canon.Bridge.PrTensorCells

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- A balanced product of the other part of the library that carries the centered structures presents a
composite through the same balanced functor. -/
theorem exists_composite_eq {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E}
    (T : Canon.BimoduleBalancedFunctor k (alg C).carrier (alg D).carrier (alg E).carrier
      (centered M).carrier (centered N).carrier (centered Q).carrier)
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hl : T.CarriesCentering (centered M).centeredLeft (centered N).centeredLeft
      (centered Q).centeredLeft)
    (hr : T.CarriesCentering (centered M).centeredRight (centered N).centeredRight
      (centered Q).centeredRight) :
    ∃ c : CenteredBimod.Composite M N Q, bimodComposite c.toComposite = T := by
  let c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB := bimodCompositeBack T hT
  refine ⟨⟨c, centeredBimod_ext (P := Q.toBimodCatB) rfl rfl (fun a => ?_) fun b => ?_⟩, rfl⟩
  · refine heq_of_eq ((CenteredBimod.Composite.existsUnique_isCenteringExtension
      M N c (a, 𝟙_ B.bop.carrier)).choose_spec.2 (Q.centering (a, 𝟙_ B.bop.carrier))
      ⟨fun f => Q.actionHomRight_comp_centering _ f, fun m n => ?_⟩)
    rw [← cancel_mono (μᵣ (c.functor.functor.obj m) n (E.functor.obj (a, 𝟙_ B.bop.carrier)).1)]
    simp only [Category.assoc]
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    exact hl a m n
  · refine heq_of_eq ((CenteredBimod.Composite.existsUnique_isCenteringExtension
      M N c (𝟙_ A.carrier, b)).choose_spec.2 (Q.centering (𝟙_ A.carrier, b))
      ⟨fun f => Q.actionHomRight_comp_centering _ f, fun m n => ?_⟩)
    rw [← cancel_mono (μᵣ (c.functor.functor.obj m) n (E.functor.obj (𝟙_ A.carrier, b)).1)]
    simp only [Category.assoc]
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    exact hr b m n

/-- Every centered bimodule category of the other part of the library between translated central algebras
is a translation. -/
theorem exists_centered_eq (U : Canon.CenteredBimodule (alg C) (alg D)) :
    ∃ M : CenteredBimod C D, centered M = U :=
  ⟨centeredBack U, centered_centeredBack U⟩

attribute [local instance] preservesFiniteColimits_tensorLeft_tens
  preservesFiniteColimits_tensorRight_tens

variable (M : CenteredBimod C D) (N : CenteredBimod D C)

/-- The cells of an adjunction `M ⊣ N` of centered bimodule categories with the comparisons of
its two zigzags with identities: composites in both orders, a unit, a counit, and for each
zigzag a balanced functor that extends it and is compared with an action. -/
structure Data where
  /-- The composite of `M` followed by `N`. -/
  MN : CenteredBimod C C
  /-- Its presentation. -/
  compMN : CenteredBimod.Composite M N MN
  /-- The composite of `N` followed by `M`. -/
  NM : CenteredBimod D D
  /-- Its presentation. -/
  compNM : CenteredBimod.Composite N M NM
  /-- The unit. -/
  unit : CenteredBimod.regular C ⟶ MN
  /-- The counit. -/
  counit : NM ⟶ CenteredBimod.regular D
  /-- The zigzag at `M` on generators. -/
  left_triangle : ∃ z : Canon.BimoduleZigzagLeftData (bimodComposite compMN.toComposite)
      (bimodComposite compNM.toComposite) (bimodHom unit.toHom) (bimodHom counit.toHom),
    Canon.IsCocontinuousBilinear k z.1.toFunctor
  /-- The zigzag at `N` on generators. -/
  right_triangle : ∃ z : Canon.BimoduleZigzagRightData (bimodComposite compMN.toComposite)
      (bimodComposite compNM.toComposite) (bimodHom unit.toHom) (bimodHom counit.toHom),
    Canon.IsCocontinuousBilinear k z.1.toFunctor

variable {M N}

/-- The cells of the data are cells of a sub-4-category. -/
def Data.IsIn (h : Data M N) (S : SubBrTens k) : Prop :=
  S.two h.MN ∧ S.two h.NM ∧ S.three h.unit ∧ S.three h.counit

/-- In a sub-4-category that is `BrFus`, the cells of an adjunction inside the braided fusion
collection of the other part of the library are cells. -/
theorem exists_data_isIn {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {F G : S.One X Y}
    {M : S.Two F G} {N : CenteredBimod G.1 F.1}
    (h : Canon.CenteredBimoduleAdjunction (centered M.1) (centered N))
    (hh : (Canon.BraidedMoritaCells.braidedFusion k).ContainsBimoduleAdjunction h) :
    ∃ d : Data M.1 N, d.IsIn S := by
  obtain ⟨-, -, -, htwo, hthree⟩ := hS
  obtain ⟨P, Q, Bp, hBp, hBpl, hBpr, Bq, hBq, hBql, hBqr, η, ε, hl, hr⟩ := h
  obtain ⟨hP, hQ, hη, hε⟩ := hh
  obtain ⟨MN, rfl⟩ := exists_centered_eq P
  obtain ⟨NM, rfl⟩ := exists_centered_eq Q
  obtain ⟨c, rfl⟩ := exists_composite_eq Bp hBp hBpl hBpr
  obtain ⟨c', rfl⟩ := exists_composite_eq Bq hBq hBql hBqr
  have hMN : S.two MN :=
    (htwo (C := F) (D := F) MN).2 (Closure.isFiniteSemisimple_of_ind hP)
  have hNM : S.two NM :=
    (htwo (C := G) (D := G) NM).2 (Closure.isFiniteSemisimple_of_ind hQ)
  exact ⟨{ MN := MN, compMN := c, NM := NM, compNM := c', unit := centeredHomBack η,
           counit := centeredHomBack ε, left_triangle := hl, right_triangle := hr },
    hMN, hNM,
    (hthree (M := ⟨CenteredBimod.regular F.1, S.two_regular F.2⟩) (N := ⟨MN, hMN⟩)
      (centeredHomBack η)).2 hη,
    (hthree (M := ⟨NM, hNM⟩) (N := ⟨CenteredBimod.regular G.1, S.two_regular G.2⟩)
      (centeredHomBack ε)).2 hε⟩

/-- In `BrFus` over a field of characteristic zero every 2-morphism has a left and a right
adjoint all cells of which belong to `BrFus`. -/
theorem exists_data_two [CharZero k] {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj}
    {F G : S.One X Y} (M : S.Two F G) :
    (∃ (N : S.Two G F) (d : Data N.1 M.1), d.IsIn S) ∧
      ∃ (N : S.Two G F) (d : Data M.1 N.1), d.IsIn S := by
  have hS' := hS
  obtain ⟨-, hobj, hone, htwo, -⟩ := hS'
  obtain ⟨⟨L, hL, hLS, hLh⟩, R, hR, hRS, hRh⟩ := Canon.BraidedMoritaCells.exists_bimodule_adjoints
    ((Closure.isObj_iff X.1).1 ((hobj X.1).1 X.2)) ((Closure.isObj_iff Y.1).1 ((hobj Y.1).1 Y.2))
    ((Closure.isOne_iff F.1).1 ((hone F.1).1 F.2)) ((Closure.isOne_iff G.1).1 ((hone G.1).1 G.2))
    (centered M.1) (Closure.exists_isIndFiniteSemisimple ((htwo M.1).1 M.2))
  obtain ⟨L, rfl⟩ := exists_centered_eq L
  obtain ⟨R, rfl⟩ := exists_centered_eq R
  let L' : S.Two G F := ⟨L, (htwo (C := G) (D := F) L).2 (Closure.isFiniteSemisimple_of_ind hLS)⟩
  let R' : S.Two G F := ⟨R, (htwo (C := G) (D := F) R).2 (Closure.isFiniteSemisimple_of_ind hRS)⟩
  exact ⟨⟨L', exists_data_isIn (M := L') hS hL hLh⟩, ⟨R', exists_data_isIn (N := R) hS hR hRh⟩⟩

end BraidedDualizability.BimoduleAdjoints
