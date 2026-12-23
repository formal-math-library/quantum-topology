import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NamedCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.TwoPairs
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitSplit

/-!
# The interchange of two different inserted pairs

Two pairs inserted by different 1-morphisms change places by the passages of the letters of one
past the other: in three layers, the exchange of the two units, of the two 1-morphisms and of
the letters.

## Main definitions

* `CobordismLow.twoStatesPass`: the passage of one inserted pair past another.

## Main results

* `CobordismLow.twoStatesPass_eq`: the passage in three layers.
* `CobordismLow.isCompatible_unitExchange_twice`: two exchanges of inserted units cancel.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

section Passage

variable {a b : M} (c d : unit ⟶ tensorObj a b)

/-- The passages of the letters of the second pair past the first, behind its insertion. -/
abbrev twoStatesPass (z : M) :
    BicatSquare (𝟙 z) (blockSwapHom a b z)
      (coevHead d z ≫ coevHead c (tensorObj a (tensorObj b z)))
      (coevHead c z ≫ coevHead d (tensorObj a (tensorObj b z))) :=
  BicatSquare.changeSides (coevHeadNat c (coevHead d z)).symm (Iso.refl _)
    (BicatSquare.comp (BicatSquare.id (coevHead c z))
      (whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
        BicatSquare.changeEdge (pairPass d z) (idTensorComp a (tensorObj b z))))

/-- The exchange of two 1-morphisms of pairs is one passing after the other. -/
theorem isNatural_swapHeadNat_comp_states (z : M) :
    BicatSquare.IsNatural (swapHeadNat c d (𝟙 z))
      (BicatSquare.comp (swapHeadNat c (𝟙 unit) (𝟙 z)) (coevPassSquare d (tensorObj a b) z))
      (tensorIso (ρ_ c).symm (tensorIso (λ_ d).symm (λ_ (𝟙 z)).symm) ≪≫
        tensorIso (Iso.refl _) (tensorComp (𝟙 unit) (𝟙 z) d (𝟙 z)).symm ≪≫
          (tensorComp c (tensorHom (𝟙 unit) (𝟙 z)) (𝟙 (tensorObj a b))
            (tensorHom d (𝟙 z))).symm).hom
      (tensorIso (λ_ d).symm (tensorIso (ρ_ c).symm (λ_ (𝟙 z)).symm) ≪≫
        tensorIso (Iso.refl _) (tensorComp c (𝟙 z) (𝟙 (tensorObj a b)) (𝟙 z)).symm ≪≫
          (tensorComp (𝟙 unit) (tensorHom c (𝟙 z)) d
            (tensorHom (𝟙 (tensorObj a b)) (𝟙 z))).symm ≪≫
          whiskerLeftIso _ (tensorIso (Iso.refl d) (tensorId (tensorObj a b) z))).hom := by
  have h₁ := swapHeadNat_natural (ρ_ c).inv (λ_ d).inv (λ_ (𝟙 z)).inv
  let A := tensorComp c (tensorHom (𝟙 unit) (𝟙 z)) (𝟙 (tensorObj a b)) (tensorHom d (𝟙 z)) ≪≫
    tensorIso (Iso.refl _) (tensorComp (𝟙 unit) (𝟙 z) d (𝟙 z))
  let B := tensorComp (𝟙 unit) (tensorHom c (𝟙 z)) d (tensorHom (𝟙 (tensorObj a b)) (𝟙 z)) ≪≫
    tensorIso (Iso.refl _) (tensorComp c (𝟙 z) (𝟙 (tensorObj a b)) (𝟙 z))
  have h₂ : BicatSquare.IsNatural (swapHeadNat (c ≫ 𝟙 _) (𝟙 _ ≫ d) (𝟙 z ≫ 𝟙 z))
      ((swapHeadNat c (𝟙 unit) (𝟙 z)).comp (swapHeadNat (𝟙 (tensorObj a b)) d (𝟙 z)))
      A.inv B.inv := by
    rw [swapHeadNat_comp]
    exact (BicatSquare.isNatural_changeSides _ A B).inv_cells
  have h₃ := (BicatSquare.isNatural_refl (swapHeadNat c (𝟙 unit) (𝟙 z))).comp
    (BicatSquare.isNatural_changeSides (swapHeadNat (𝟙 (tensorObj a b)) d (𝟙 z)) (Iso.refl _)
      (tensorIso (Iso.refl d) (tensorId (tensorObj a b) z)))
  rw [coevPassSquare_eq]
  convert h₁.trans (h₂.trans h₃) using 1
  all_goals simp [A, B]

/-- The exchange of the two 1-morphisms of pairs splits. -/
theorem isNatural_swapHeadNat_split_states (z : M) :
    BicatSquare.IsNatural (swapHeadNat c d (𝟙 z))
      (BicatSquare.comp (coevUnitSquare c z) (coevPassSquare d (tensorObj a b) z))
      (tensorSplit c (tensorHom d (𝟙 z))).hom (tensorSplit' d (tensorHom c (𝟙 z))).hom := by
  have h := (isNatural_swapHeadNat_comp_states c d z).trans
    ((BicatSquare.isNatural_changeSides (swapHeadNat c (𝟙 unit) (𝟙 z))
      (tensorIso (Iso.refl c) (tensorId unit z)) (Iso.refl _)).comp
      (BicatSquare.isNatural_refl (coevPassSquare d (tensorObj a b) z)))
  convert h using 1
  · have hl : tensor.map₂ (((λ_ d).inv ×ₘ (ρ_ (𝟙 z)).inv)) ≫
        (tensor.mapComp (𝟙 unit ×ₘ 𝟙 z) (d ×ₘ 𝟙 z)).hom ≫
          (tensorId unit z).hom ▷ tensorHom d (𝟙 z) = (λ_ (tensorHom d (𝟙 z))).inv := by
      rw [← unitors_inv_equal, ← cancel_mono (λ_ (tensorHom d (𝟙 z))).hom, Iso.inv_hom_id]
      simp only [Category.assoc]
      erw [← tensor.map₂_left_unitor (d ×ₘ 𝟙 z : (unit, z) ⟶ (tensorObj a b, z)),
        ← tensor.map₂_comp,
        show ((λ_ d).inv ×ₘ (λ_ (𝟙 z)).inv) ≫ (λ_ (d ×ₘ 𝟙 z)).hom = 𝟙 _ from
          Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)]
      exact tensor.map₂_id _
    have k := HomFunctor.tensorComp_natural (𝟙 c) (tensorId unit z).hom
      (𝟙 (𝟙 (tensorObj a b))) (𝟙 (tensorHom d (𝟙 z)))
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id, Iso.symm_hom] at k
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at k
    simp
    erw [k, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    refine Prod.hom_ext ?_ ?_
    · simp
    · simpa using hl.symm
  · have hr : tensor.map₂ (((ρ_ c).inv ×ₘ (ρ_ (𝟙 z)).inv)) ≫
        (tensor.mapComp (c ×ₘ 𝟙 z) (𝟙 (tensorObj a b) ×ₘ 𝟙 z)).hom ≫
          tensorHom c (𝟙 z) ◁ (tensorId (tensorObj a b) z).hom =
        (ρ_ (tensorHom c (𝟙 z))).inv := by
      rw [← cancel_mono (ρ_ (tensorHom c (𝟙 z))).hom, Iso.inv_hom_id]
      simp only [Category.assoc]
      erw [← tensor.map₂_right_unitor (c ×ₘ 𝟙 z : (unit, z) ⟶ (tensorObj a b, z)),
        ← tensor.map₂_comp,
        show ((ρ_ c).inv ×ₘ (ρ_ (𝟙 z)).inv) ≫ (ρ_ (c ×ₘ 𝟙 z)).hom = 𝟙 _ from
          Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)]
      exact tensor.map₂_id _
    have k := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M))) (𝟙 (tensorHom c (𝟙 z))) (𝟙 d)
      (tensorId (tensorObj a b) z).hom
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id, Iso.symm_hom] at k
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at k
    simp
    erw [k, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    refine Prod.hom_ext ?_ ?_
    · simp
    · simpa using hr.symm

/-- The first comparison of the layers: the 1-morphism of the second pair is moved behind the
bracketing of the first. -/
abbrev layersFirstStates (z : M) :
    (leftUnitor z).inv ≫ tensorHom (𝟙 unit) (leftUnitor z).inv ≫ tensorHom c (tensorHom d (𝟙 z)) ≫
        (associator a b (tensorObj (tensorObj a b) z)).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) ⟶
      coevHead c z ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom d (𝟙 z))) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) :=
  𝟙 _ ⊗≫ ((leftUnitor z).inv ≫ tensorHom (𝟙 unit) (leftUnitor z).inv) ◁
      (tensorSplit c (tensorHom d (𝟙 z))).hom ▷
        ((associator a b (tensorObj (tensorObj a b) z)).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) ⊗≫
    (leftUnitor z).inv ◁ (interchange c (leftUnitor z).inv).inv ▷
      (tensorHom (𝟙 (tensorObj a b)) (tensorHom d (𝟙 z)) ≫
        (associator a b (tensorObj (tensorObj a b) z)).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) ⊗≫
    ((leftUnitor z).inv ≫ tensorHom c (𝟙 z) ≫ tensorHom (𝟙 (tensorObj a b)) (leftUnitor z).inv) ◁
      (associatorNatThird a b (tensorHom d (𝟙 z))).hom ▷
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) ⊗≫
    ((leftUnitor z).inv ≫ tensorHom c (𝟙 z)) ◁
      (associatorNatThird a b (leftUnitor z).inv).hom ▷
        (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom d (𝟙 z))) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) ⊗≫ 𝟙 _

/-- The second comparison of the layers: the first pair is inserted last. -/
abbrev layersSecondStates (z : M) :
    ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv) ≫ tensorHom c (tensorHom d (𝟙 z)) ≫
        tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
          (associator a b (tensorObj a (tensorObj b z))).hom ≅
      coevHead d z ≫ coevHead c (tensorObj a (tensorObj b z)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv)
      (whiskerRightIso (tensorSplit' c (tensorHom d (𝟙 z)))
        (tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
          (associator a b (tensorObj a (tensorObj b z))).hom)) ≪⊗≫
    whiskerLeftIso (leftUnitor z).inv
      (whiskerRightIso (leftUnitorNat (tensorHom d (𝟙 z))).mate.symm
        (tensorHom c (𝟙 (tensorObj (tensorObj a b) z)) ≫
          tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
            (associator a b (tensorObj a (tensorObj b z))).hom)) ≪⊗≫
    whiskerLeftIso ((leftUnitor z).inv ≫ tensorHom d (𝟙 z) ≫
        (leftUnitor (tensorObj (tensorObj a b) z)).inv)
      (whiskerRightIso (interchange c (associator a b z).hom)
        (associator a b (tensorObj a (tensorObj b z))).hom) ≪⊗≫
    whiskerLeftIso ((leftUnitor z).inv ≫ tensorHom d (𝟙 z))
      (whiskerRightIso (leftUnitorNat (associator a b z).hom).mate.symm
        (tensorHom c (𝟙 (tensorObj a (tensorObj b z))) ≫
          (associator a b (tensorObj a (tensorObj b z))).hom)) ≪⊗≫ Iso.refl _

/-- The layers between the unit and the bracketings turn into those of the passages. -/
theorem isNatural_layers_states (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.id (leftUnitor z).inv)
        (BicatSquare.comp (unitInsertSquare unit z)
          (BicatSquare.comp (swapHeadNat c d (𝟙 z))
            (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z)))))
      (BicatSquare.comp (BicatSquare.id (coevHead c z))
        (BicatSquare.comp (unitPullSquare a b z)
          (BicatSquare.comp (coevPullSquare d a b z) (pairSplit a b z))))
      (layersFirstStates c d z) ((α_ _ _ _).inv ≫ (layersSecondStates d c z).hom) := by
  have hU := unitPassSplits a b z
  have ha := isNatural_swapHeadNat_split_states c d z
  have hb := isNatural_unitInsertSquare_coev c z
  have hk := blockPull_coevPull d a b z
  let U := BicatSquare.id (leftUnitor z).inv
  let C := BicatSquare.id (tensorHom c (𝟙 z))
  let L := unitInsertSquare (unit : M) z
  let W := coevPassSquare d (tensorObj a b) z
  let P := blockPull (tensorObj a b) a b z
  let BS := BicatSquare.comp P (pairSplit a b z)
  let MS := BicatSquare.comp (coevPullSquare d a b z) (pairSplit a b z)
  let T := unitPullSquare a b z
  let A := BicatSquare.id (associator a b z).hom
  have s₁ := (isNatural_refl L).comp (ha.comp (isNatural_refl BS))
  have s₂ := (isNatural_refl L).comp (isNatural_comp_assoc (coevUnitSquare c z) W BS)
  have s₃ := (isNatural_comp_assoc L (coevUnitSquare c z) (BicatSquare.comp W BS)).inv_cells
  have s₄ := hb.comp (((isNatural_comp_assoc W P (pairSplit a b z)).inv_cells).trans
    ((hk.comp (isNatural_refl (pairSplit a b z))).trans
      (isNatural_comp_assoc (blockPull unit a b z) (coevPullSquare d a b z) (pairSplit a b z))))
  have s₅ := isNatural_comp_assoc C (unitInsertSquare (tensorObj a b) z)
    (BicatSquare.comp (blockPull unit a b z) MS)
  have s₆ := (isNatural_refl C).comp
    ((isNatural_comp_assoc (unitInsertSquare (tensorObj a b) z) (blockPull unit a b z) MS
      ).inv_cells.trans ((hU.comp (isNatural_refl MS)).trans (isNatural_comp_assoc A T MS)))
  have s₇ := (isNatural_comp_assoc C A (BicatSquare.comp T MS)).inv_cells
  have t := ((isNatural_refl U).comp
    (s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans s₇))))))).trans
    (isNatural_comp_assoc U (BicatSquare.comp C A) (BicatSquare.comp T MS)).inv_cells
  rw [BicatSquare.id_comp, BicatSquare.id_comp] at t
  convert t using 1
  · unfold layersFirstStates
    generalize (tensorSplit c (tensorHom d (𝟙 z))).hom = S,
      (interchange c (leftUnitor z).inv).inv = I,
      (associatorNatThird a b (tensorHom d (𝟙 z))).hom = A₁,
      (associatorNatThird a b (leftUnitor z).inv).hom = A₂
    bicategory
  · unfold layersSecondStates
    generalize tensorSplit' d (tensorHom c (𝟙 z)) = S,
      interchange d (associator a b z).hom = I,
      (leftUnitorNat (tensorHom c (𝟙 z))).mate = L₁,
      (leftUnitorNat (associator a b z).hom).mate = L₂
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory

/-- The passages of one inserted pair past another are the exchange in three layers. -/
theorem twoStatesPass_eq (z : M) :
    twoStatesPass c d z =
      BicatSquare.changeSides (layersSecondStates c d z) (layersSecondStates d c z)
        (BicatSquare.comp (unitExchange z)
          (BicatSquare.comp (swapHeadNat c d (𝟙 z)) (pairExchange a b z))) := by
  have h := isNatural_changeEdge_snd (passesBlockSwap a b z).symm (isNatural_layers_states c d z)
  let P : _ ≅ ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv) ≫
      tensorHom c (tensorHom d (𝟙 z)) ≫ tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
        (associator a b (tensorObj a (tensorObj b z))).hom :=
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (leftUnitorNat (leftUnitor z).inv).mate.symm _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (associatorNatThird a b _).symm)
  let Q : _ ≅ coevHead d z ≫ coevHead c (tensorObj a (tensorObj b z)) :=
    whiskerLeftIso (coevHead c z) (coevHeadTensorTwice d z) ≪≫
      (coevHeadNat c (coevHead d z)).symm
  have e₁ : BicatSquare.comp (unitExchange z)
      (BicatSquare.comp (swapHeadNat c d (𝟙 z)) (pairExchange a b z)) =
      BicatSquare.changeSides P (α_ _ _ _).symm
        (whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
          BicatSquare.comp (BicatSquare.id (leftUnitor z).inv)
            (BicatSquare.comp (unitInsertSquare unit z)
              (BicatSquare.comp (swapHeadNat c d (𝟙 z))
                (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z))))) := by
    refine (comp_regroup (leftUnitorNat (leftUnitor z).inv).mate.symm
      (associatorNatThird a b (associator a b z).hom).symm (passesBlockSwap a b z).symm
      (unitInsertSquare unit z) (swapHeadNat c d (𝟙 z))
      (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z))).trans ?_
    rfl
  have e₂ : twoStatesPass c d z =
      BicatSquare.changeSides Q (Iso.refl _)
        (whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
          BicatSquare.comp (BicatSquare.id (coevHead c z))
            (BicatSquare.comp (unitPullSquare a b z)
              (BicatSquare.comp (coevPullSquare d a b z) (pairSplit a b z)))) := by
    simp only [twoStatesPass, pairPass_eq]
    exact comp_regroup' (coevHeadNat c (coevHead d z)) (coevHeadTensorTwice d z)
      (passesBlockSwap a b z).symm (idTensorComp a (tensorObj b z)) (unitPass a b z)
      (BicatSquare.comp (coevPullSquare d a b z) (pairSplit a b z))
  have hp : P.hom ≫ (layersSecondStates c d z).hom = layersFirstStates c d z ≫ Q.hom := by
    have hK := coevHeadNat_comp₃ c (leftUnitor z).inv (tensorHom d (𝟙 z)) (associator a b z).hom
    simp only [coevHeadNat_eq c (leftUnitor z).inv, coevHeadNat_eq c (tensorHom d (𝟙 z)),
      coevHeadNat_eq c (associator a b z).hom] at hK
    exact grid_layers (leftUnitorNat (leftUnitor z).inv).mate
      (leftUnitorNat (tensorHom d (𝟙 z))).mate (leftUnitorNat (associator a b z).hom).mate
      (interchange c (leftUnitor z).inv).symm (interchange c (tensorHom d (𝟙 z))).symm
      (interchange c (associator a b z).hom).symm
      (associatorNatThird a b (leftUnitor z).inv) (associatorNatThird a b (tensorHom d (𝟙 z)))
      (associatorNatThird a b (associator a b z).hom) (tensorSplit c (tensorHom d (𝟙 z)))
      (tensorSplit' c (tensorHom d (𝟙 z))) (by simp; erw [← tensor.map₂_comp_assoc]; simp)
      (coevHeadTensorTwice d z) (coevHeadNat c (coevHead d z)) (by simp [hK])
  rw [e₁, e₂]
  exact (h.changeSides hp (by simp)).changeSides_eq.symm

end Passage

/-- Two inserted units exchanged twice stay. -/
theorem isCompatible_unitExchange_twice (z : M) :
    IsCompatible (BicatSquare.paste (unitExchange z) (unitExchange z))
      (BicatSquare.id ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv))
      (λ_ (𝟙 z)) (swapHeadInvolution unit unit z) := by
  let z' := Named.letter (fun _ : Unit => z) ()
  have h : IsCompatible (BicatSquare.paste (unitExchange z') (unitExchange z'))
      (BicatSquare.id ((leftUnitor z').inv ≫ (leftUnitor (tensorObj unit z')).inv))
      (λ_ (𝟙 z')) (swapHeadInvolution unit unit z') := Named.cell_eq _ _
  exact Eq.mp (by rfl) (congrArg Named.Cell.val h)
end CobordismLow
