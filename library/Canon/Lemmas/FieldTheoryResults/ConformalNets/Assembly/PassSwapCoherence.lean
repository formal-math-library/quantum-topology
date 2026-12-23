/-
The coherence of the passes with swaps, flips and expansions at identity 2-cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskeredCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassBothIdentities
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.PassSwap
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.PassSwapRight

/-!
# Passes at identity 2-cells

For the choices, a pass at an identity 2-cell of its side is a flip, a swap and an expansion above
the identity, for every value of vertical composition on these three, and the passes at the
identity 2-cells of the other side differ by the expansions.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.leftPass_swap`, `FieldTheoryResults.ConformalNets.Choices.rightPass_swap`:
  [D3-23] and its variant.
* `FieldTheoryResults.ConformalNets.Choices.leftPass_rightPass`: [D3-24].
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (K : Choices) {A B : FiniteNet}

/-- **[D3-23]: the left pass at a left identity is a flip, a swap and an expansion.** -/
theorem leftPass_swap (D : Defect A B)
    (w : SectorHom.tgt (K.swapIso A).inv ≫ eqToHom (rfl : A = A) =
      eqToHom (rfl : A = A) ≫ DefectHom.src (𝟙 (⟨A, B, D⟩ : DefectObj)))
    {k₁ : (⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity A) (K.op.leftUnit D))
        (K.op.leftUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.whiskerRight (K.op.rightUnit (Defect.identity A)) D)
        (K.op.leftUnit D)⟩}
    (hk₁u : upperFunctor.map k₁ =
      (K.op.compAssociator (Defect.identity A) (Defect.identity A) D).inv)
    (hk₁l : lowerFunctor.map k₁ = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk₁ : K.op.IsVerticalValue (K.flipIso (Defect.identity A) D).inv
      (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩)
      (SectorHom.toCLM k₁))
    {k₂ : (⟨A, B, _, _, K.op.vertical (K.op.whiskerRight (K.op.rightUnit (Defect.identity A)) D)
        (K.op.leftUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.whiskerRight (K.op.leftUnit (Defect.identity A)) D)
        (K.op.leftUnit D)⟩}
    (hk₂u : upperFunctor.map k₂ =
      𝟙 (⟨A, B, K.op.comp (K.op.comp (Defect.identity A) (Defect.identity A)) D⟩ : DefectObj))
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue
      (K.op.whiskerRightMap (H := K.op.rightUnitObj ⟨A, A, Defect.identity A⟩)
        (H' := K.op.leftUnitObj ⟨A, A, Defect.identity A⟩)
        (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (K.swapIso A).inv (𝟙 _) w)
      (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩)
      (SectorHom.toCLM k₂))
    {k₃ : (⟨A, B, _, _, K.op.vertical (K.op.whiskerRight (K.op.leftUnit (Defect.identity A)) D)
        (K.op.leftUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.leftUnit (K.op.comp (Defect.identity A) D))
        (K.op.leftUnit D)⟩}
    (hk₃u : upperFunctor.map k₃ =
      (K.op.compAssociator (Defect.identity A) (Defect.identity A) D).hom)
    (hk₃l : lowerFunctor.map k₃ = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk₃ : K.op.IsVerticalValue (K.leftExpansionIso (Defect.identity A) D).hom
      (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩)
      (SectorHom.toCLM k₃)) :
    k₁ ≫ k₂ ≫ k₃ = (K.leftPassIso (K.op.leftUnit D)).hom := by
  obtain ⟨su, sl, hs⟩ := K.swapIso_spec A
  obtain ⟨su', sl'⟩ := map_inv_boundary _ su sl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.rightUnit (Defect.identity A)) (H' := K.op.leftUnit (Defect.identity A))
    (K.swapIso A).inv D su' sl' rfl w
  obtain ⟨fu, fl, hf⟩ := K.flipIso_spec (Defect.identity A) D
  obtain ⟨eu, el, he⟩ := K.leftExpansionIso_spec (Defect.identity A) D
  obtain ⟨pu, pl, -⟩ := K.leftPassIso_spec (K.op.leftUnit D)
  let sw := K.op.whiskerRightMap (H := K.op.rightUnitObj ⟨A, A, Defect.identity A⟩)
    (H' := K.op.leftUnitObj ⟨A, A, Defect.identity A⟩)
    (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (K.swapIso A).inv (𝟙 _) w
  let k := (K.flipIso (Defect.identity A) D).inv ≫ sw ≫
    (K.leftExpansionIso (Defect.identity A) D).hom
  have fl' : lowerFunctor.map (K.flipIso (Defect.identity A) D).inv =
      𝟙 (⟨A, B, K.op.comp (Defect.identity A) D⟩ : DefectObj) := by
    have h := congrArg lowerFunctor.map (K.flipIso (Defect.identity A) D).inv_hom_id
    rw [lowerFunctor.map_comp, fl] at h
    exact (Category.comp_id _).symm.trans (h.trans (lowerFunctor.map_id _))
  have kl : lowerFunctor.map k = 𝟙 (⟨A, B, K.op.comp (Defect.identity A) D⟩ : DefectObj) :=
    (lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) fl' ((lowerFunctor.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) h₂.eq_id el).trans (Category.id_comp _)))).trans (Category.id_comp _))
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun (Eq.symm ?_))
  · rw [Functor.map_comp, Functor.map_comp, hk₁u, hk₂u, hk₃u, pu]
    refine Eq.trans ?_ (K.op.compAssociator (Defect.identity A) (Defect.identity A) D).inv_hom_id
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  · rw [Functor.map_comp, Functor.map_comp, hk₁l, hk₂l, hk₃l, pl]
    exact (Category.id_comp _).trans (Category.id_comp _)
  refine K.leftPass_eq_flip_swap_expansion D hs hf h₃ he k
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) kl) (fun X => ?_)
    ?_ (K.leftPassIso_spec (K.op.leftUnit D))
  · exact congrArg (fun z => SectorHom.toCLM (K.leftExpansionIso (Defect.identity A) D).hom
      (SectorHom.toCLM sw z))
      (DFunLike.congr_fun (congrArg SectorHom.toCLM (K.flipIso (Defect.identity A) D).hom_inv_id) X)
  · exact K.op.isVerticalValue_comp (f := (K.flipIso (Defect.identity A) D).inv)
      (g := SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩) hk₁
      (K.op.isVerticalValue_comp (f := sw)
        (g := SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩) hk₂ hk₃)

/-- **[D3-23], the variant: the right pass at a right identity is a flip, a swap and an
expansion.** -/
theorem rightPass_swap (D : Defect A B)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (K.swapIso B).hom)
    {k₁ : (⟨A, B, _, _, K.op.vertical (K.op.whiskerRight (K.op.rightUnit D) (Defect.identity B))
        (K.op.rightUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.leftUnit (Defect.identity B)))
        (K.op.rightUnit D)⟩}
    (hk₁u : upperFunctor.map k₁ =
      (K.op.compAssociator D (Defect.identity B) (Defect.identity B)).hom)
    (hk₁l : lowerFunctor.map k₁ = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk₁ : K.op.IsVerticalValue (K.flipIso D (Defect.identity B)).hom
      (SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩)
      (SectorHom.toCLM k₁))
    {k₂ : (⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.leftUnit (Defect.identity B)))
        (K.op.rightUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.rightUnit (Defect.identity B)))
        (K.op.rightUnit D)⟩}
    (hk₂u : upperFunctor.map k₂ =
      𝟙 (⟨A, B, K.op.comp D (K.op.comp (Defect.identity B) (Defect.identity B))⟩ : DefectObj))
    (hk₂l : lowerFunctor.map k₂ = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk₂ : K.op.IsVerticalValue
      (K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
        (H := K.op.leftUnitObj ⟨B, B, Defect.identity B⟩)
        (H' := K.op.rightUnitObj ⟨B, B, Defect.identity B⟩) rfl rfl (𝟙 _) (K.swapIso B).hom w)
      (SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩)
      (SectorHom.toCLM k₂))
    {k₃ : (⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft D (K.op.rightUnit (Defect.identity B)))
        (K.op.rightUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.rightUnit (K.op.comp D (Defect.identity B)))
        (K.op.rightUnit D)⟩}
    (hk₃u : upperFunctor.map k₃ =
      (K.op.compAssociator D (Defect.identity B) (Defect.identity B)).inv)
    (hk₃l : lowerFunctor.map k₃ = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk₃ : K.op.IsVerticalValue (K.rightExpansionIso D (Defect.identity B)).hom
      (SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩)
      (SectorHom.toCLM k₃)) :
    k₁ ≫ k₂ ≫ k₃ = (K.rightPassIso (K.op.rightUnit D)).hom := by
  obtain ⟨su, sl, hs⟩ := K.swapIso_spec B
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.leftUnit (Defect.identity B)) (K' := K.op.rightUnit (Defect.identity B))
    (K.swapIso B).hom su sl rfl w
  obtain ⟨fu, fl, hf⟩ := K.flipIso_spec D (Defect.identity B)
  obtain ⟨eu, el, he⟩ := K.rightExpansionIso_spec D (Defect.identity B)
  obtain ⟨pu, pl, -⟩ := K.rightPassIso_spec (K.op.rightUnit D)
  let sw := K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
    (H := K.op.leftUnitObj ⟨B, B, Defect.identity B⟩)
    (H' := K.op.rightUnitObj ⟨B, B, Defect.identity B⟩) rfl rfl (𝟙 _) (K.swapIso B).hom w
  let k := (K.flipIso D (Defect.identity B)).hom ≫ sw ≫
    (K.rightExpansionIso D (Defect.identity B)).hom
  have kl : lowerFunctor.map k = 𝟙 (⟨A, B, K.op.comp D (Defect.identity B)⟩ : DefectObj) :=
    (lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) fl ((lowerFunctor.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) h₂.eq_id el).trans (Category.id_comp _)))).trans (Category.id_comp _))
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun (Eq.symm ?_))
  · rw [Functor.map_comp, Functor.map_comp, hk₁u, hk₂u, hk₃u, pu]
    refine Eq.trans ?_ (K.op.compAssociator D (Defect.identity B) (Defect.identity B)).hom_inv_id
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  · rw [Functor.map_comp, Functor.map_comp, hk₁l, hk₂l, hk₃l, pl]
    exact (Category.id_comp _).trans (Category.id_comp _)
  refine K.rightPass_eq_flip_swap_expansion D hs su hf h₃ he k
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) kl) (fun X => rfl)
    ?_ (K.rightPassIso_spec (K.op.rightUnit D))
  exact K.op.isVerticalValue_comp (f := (K.flipIso D (Defect.identity B)).hom)
    (g := SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩) hk₁
    (K.op.isVerticalValue_comp (f := sw)
      (g := SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩) hk₂ hk₃)

/-- **[D3-24]: the two passes at identity 2-cells of the other side differ by the expansions.** -/
theorem leftPass_rightPass (D : Defect A B)
    {kL : (⟨A, B, _, _, K.op.vertical (K.op.leftUnit (K.op.comp D (Defect.identity B)))
        (K.op.rightUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.whiskerRight (K.op.leftUnit D) (Defect.identity B))
        (K.op.rightUnit D)⟩}
    (hkLu : upperFunctor.map kL =
      (K.op.compAssociator (Defect.identity A) D (Defect.identity B)).inv)
    (hkLl : lowerFunctor.map kL = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hkL : K.op.IsVerticalValue (K.leftExpansionIso D (Defect.identity B)).inv
      (SectorHom.id ⟨A, B, K.op.comp D (Defect.identity B), D, K.op.rightUnit D⟩)
      (SectorHom.toCLM kL))
    {kR : (⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity A) (K.op.rightUnit D))
        (K.op.leftUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, K.op.vertical (K.op.rightUnit (K.op.comp (Defect.identity A) D))
        (K.op.leftUnit D)⟩}
    (hkRu : upperFunctor.map kR =
      (K.op.compAssociator (Defect.identity A) D (Defect.identity B)).inv)
    (hkRl : lowerFunctor.map kR = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hkR : K.op.IsVerticalValue (K.rightExpansionIso (Defect.identity A) D).hom
      (SectorHom.id ⟨A, B, K.op.comp (Defect.identity A) D, D, K.op.leftUnit D⟩)
      (SectorHom.toCLM kR)) :
    (K.leftPassIso (K.op.rightUnit D)).hom ≫ kL ≫ (K.rightPassIso (K.op.leftUnit D)).hom = kR :=
  IsLeftPassIso.comp_rightPass (K.isGapUnit A).1 K.isLeftPassTwist K.isRightPassTwist
    (K.leftPassIso_spec (K.op.rightUnit D)) (K.rightPassIso_spec (K.op.leftUnit D))
    (K.leftExpansionIso_spec D (Defect.identity B)).2.1
    (K.leftExpansionIso_pass D (Defect.identity B))
    (K.rightExpansionIso_spec (Defect.identity A) D).2.1
    (K.rightExpansionIso_pass (Defect.identity A) D) hkLu hkLl hkL hkRu hkRl hkR

end Choices

end FieldTheoryResults.ConformalNets

end
