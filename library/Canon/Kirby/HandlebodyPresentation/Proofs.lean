/-
The object 1 of 2-handlebodies is a BP Hopf algebra.
-/
import Canon.Kirby.HandlebodyPresentation.Statements
import Canon.Lemmas.HandleCalculus.BPHopf.AdjointMonodromy
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon

/-!
# Algebraic presentations of 2-handlebodies: proofs

The proof of `Kirby.exists_bpHopfObj_one_isRibbonElement`: the morphisms of the handles
(`Kirby.exists_bpHopfObj_one_proved`) witness it.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Kirby

open HandlebodyCat StatementNotions

section Element

variable {C : Type*} [Category C] [MonoidalCategory C] {X : C} [MonObj X]

/-- An endomorphism linear for right multiplication is left multiplication by the image of the
unit. -/
theorem one_comp_mul_of_linear {r : X ⟶ X} (h : r ▷ X ≫ μ[X] = μ[X] ≫ r) :
    (λ_ X).inv ≫ (η[X] ≫ r) ▷ X ≫ μ[X] = r := by
  rw [comp_whiskerRight, Category.assoc, h, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- If the image of the unit under a linear automorphism is central, so is that under its
inverse, and both act from the right as the automorphism and its inverse. -/
theorem one_comp_inv_mul_of_central (r : X ≅ X) (h : r.hom ▷ X ≫ μ[X] = μ[X] ≫ r.hom)
    (hc : (λ_ X).inv ≫ (η[X] ≫ r.hom) ▷ X ≫ μ[X] = (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.hom) ≫ μ[X]) :
    (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.hom) ≫ μ[X] = r.hom ∧
      (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X] = r.inv := by
  have he : (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.hom) ≫ μ[X] = r.hom :=
    hc.symm.trans (one_comp_mul_of_linear h)
  refine ⟨he, ?_⟩
  have e : η[X] ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X] = η[X] ≫ r.inv := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
      leftUnitor_naturality, ← unitors_inv_equal, Iso.inv_hom_id_assoc]
  have hcomm : r.hom ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X] =
      ((ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X]) ≫ r.hom := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h]
    simp
  have key : r.hom ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X] = 𝟙 X := by
    calc r.hom ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X]
        = (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.hom) ≫ μ[X] ≫ (ρ_ X).inv ≫
            X ◁ (η[X] ≫ r.inv) ≫ μ[X] := by
          exact (congrArg (· ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X]) he.symm).trans
            (by simp only [Category.assoc])
      _ = (ρ_ X).inv ≫ X ◁ ((η[X] ≫ r.hom) ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X]) ≫
            μ[X] := by
          have hμ : μ[X] ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ r.inv) ≫ μ[X] =
              (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ (η[X] ≫ r.inv) ≫
                (α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X] := by
            rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonObj.mul_assoc]
          rw [hμ]
          monoidal
      _ = 𝟙 X := by
          rw [Category.assoc, hcomm, ← Category.assoc η[X], e, Category.assoc, r.inv_hom_id,
            Category.comp_id, MonObj.mul_one, Iso.inv_hom_id]
  exact (r.cancel_iso_hom_left _ _).1 (key.trans r.hom_inv_id.symm)

end Element

/-- The object `1` of the category of 4-dimensional 2-handlebodies is a BP Hopf algebra with the
structure morphisms of the handles.

Route: a closed component pierced once slides over its neighbours and cancels, so that a pair of
strands is determined by how it acts on bundles of strands through a dotted unknot; the product
acts as composition, the coproduct as the action on two bundles side by side
(`comulHandle_integral`), the antipode as the transpose, the ribbon morphism as the curl
(`ribbon_central`) and the copairing as the inverse double crossing (`copairingHandle_comul`), and
the axioms become identities in a braided category (`braidingComposite_eq`, all in
`Kirby.HandlebodyCat`); the centrality of the inverse of the ribbon element follows from that of
the element (`Kirby.one_comp_inv_mul_of_central`). -/
theorem exists_bpHopfObj_one_proved :
    ∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
      antipodeHandle ribbonHandle integralHandle cointegralHandle ∧
      (letI := H.hopf
      TensorCat.IsTwoSidedIntegral μ[one] ε[one] H.cointegral ∧
        IsHopfCopairing H.copairing ∧
        IsRibbonElement H.copairing (η[one] ≫ H.ribbon.inv) (η[one] ≫ H.ribbon.hom)) := by
  let := handleHopf
  let v : one ≅ one :=
    ⟨ribbonHandleSigned true, ribbonHandleSigned false, ribbonHandleSigned_comp true,
      ribbonHandleSigned_comp false⟩
  refine ⟨{
    hopf := handleHopf
    antipodeInv := antipodeInvHandle
    antipode_antipodeInv := antipodeHandle_comp_inv.1
    antipodeInv_antipode := antipodeHandle_comp_inv.2
    integral := integralHandle
    cointegral := cointegralHandle
    ribbon := v
    copairing := copairingHandle
    comul_integral := comulHandle_integral
    cointegral_mul := HopfPairing.integral_left cointegralHandle antipodeInvHandle
      antipodeHandle_comp_inv.2 cointegralHandle_antipode mul_cointegralHandle
    cointegral_integral := cointegralHandle_integral
    cointegral_antipode := cointegralHandle_antipode
    antipode_integral := antipodeHandle_integral
    ribbon_antipode := ribbonHandle_antipode
    ribbon_counit := ribbonHandleSigned_counit true
    ribbon_mul := ribbonHandleSigned_mul true
    copairing_eq := rfl
    copairing_comul := copairingHandle_comul
    ribbonInv_comul := ribbonInv_comul
    braiding_eq := braidingComposite_eq },
    ⟨rfl, rfl, rfl, rfl, rfl, ribbonHandle_eq.symm, rfl, rfl⟩,
    ⟨HopfPairing.integral_left cointegralHandle antipodeInvHandle antipodeHandle_comp_inv.2
      cointegralHandle_antipode mul_cointegralHandle, mul_cointegralHandle⟩,
    ⟨copairingHandle_comul.trans (by rw [BPHopfObj.insertCopairing, Category.assoc]; rfl),
      copairingHandle_comul_left, copairingHandle_counit_left, copairingHandle_counit_right⟩,
    ?_, ribbon_unit_mul false, ribbon_unit_mul true, ?_, ?_, ?_,
    copairingHandle_comul.trans (by rw [BPHopfObj.insertCopairing, Category.assoc]; rfl)⟩
  · exact (one_comp_mul_of_linear (X := one) (ribbonHandleSigned_mul false)).trans
      (one_comp_inv_mul_of_central (X := one) v (ribbonHandleSigned_mul true) ribbon_central).2.symm
  · exact (Category.assoc _ _ _).trans
      ((congrArg (η[one] ≫ ·) (ribbonHandleSigned_counit false)).trans unitHandle_counit)
  · refine (Category.assoc _ _ _).trans ((congrArg (η[one] ≫ ·) ?_).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ribbonHandleSigned false) (HopfObj.one_antipode one))))
    exact (Iso.inv_comp_eq v).2
      (((Iso.eq_comp_inv v).2 ribbonHandle_antipode.symm).trans (Category.assoc _ _ _))
  · change η[one] ≫ v.inv ≫ Δ[one] ≫ (v.hom ⊗ₘ v.hom) = (η[one] ≫ v.inv) ≫ Δ[one] ≫ _
    rw [one_comp_mul_of_linear (X := one) (r := v.hom) (ribbonHandleSigned_mul true),
      (one_comp_inv_mul_of_central (X := one) v (ribbonHandleSigned_mul true) ribbon_central).1,
      Category.assoc]

/-- There are morphisms that make the object `1` a BP Hopf algebra with a two-sided integral
element, its self-braiding expressed through the adjoint action, a Hopf copairing and a ribbon
element for it.

Route: the published proof checks the axioms on the Kirby tangles of the structure morphisms, by
isotopies, slides and cancelling pairs.  The one result that it takes from before is the braided
category of admissible Kirby tangles, which is `Kirby.HandlebodyCat`.  Departure: in
`Kirby.exists_bpHopfObj_one_proved`, whose morphisms are the witnesses, the axioms are read off the
action of the tangles on bundles of strands.  The copairing undoes the double crossing by the
adjoint action in every BP Hopf algebra
(`HandleCalculus.BP.braiding_inv_eq_copairing_adjointAction`). -/
theorem exists_bpHopfObj_one_isRibbonElement_proved :
    ∃ H : BPHopfObj one,
      letI := H.hopf
      letI ad : one ⊗ one ⟶ one := adjointAction one
      TensorCat.IsTwoSidedIntegral μ[one] ε[one] H.cointegral ∧
        (β_ one one).inv = (β_ one one).hom ≫ (λ_ (one ⊗ one)).inv ≫
          H.copairing ▷ (one ⊗ one) ≫ tensorμ one one one one ≫ (ad ⊗ₘ ad) ∧
        IsHopfCopairing H.copairing ∧
        IsRibbonElement H.copairing (η[one] ≫ H.ribbon.inv) (η[one] ≫ H.ribbon.hom) :=
  exists_bpHopfObj_one_proved.imp fun H h =>
    ⟨h.2.1, HandleCalculus.BP.braiding_inv_eq_copairing_adjointAction H, h.2.2⟩

end Kirby
