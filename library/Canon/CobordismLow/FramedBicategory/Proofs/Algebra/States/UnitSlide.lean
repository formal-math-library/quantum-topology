import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Interchange

/-!
# The unit slides past an inserted pair as the left unitor moves

A unit slides past an inserted pair by the naturality of the left unitor, once the exchanges of
the unit with the letters of the pair are undone.

## Main definitions

* `CobordismLow.unitPassedSquare`: a removed unit behind the exchange with a pair.

## Main results

* `CobordismLow.leftUnitorNat_coevHeadNat`: the interchanges of the left unitor with an inserted
  pair go through the slide of the unit.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- The exchange of the unit with a factor, before the removal of the unit behind that factor. -/
abbrev unitExchangeRemove (x z : M) :
    swapHead unit x z ≫ tensorHom (𝟙 x) (leftUnitor z).hom ≅
      (leftUnitor (tensorObj x z)).hom :=
  whiskerLeftIso _ (swapHeadLeftUnitor x z).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (swapHeadInvolution unit x z) _ ≪≫ λ_ _

/-- That cell as a square ending with an identity. -/
abbrev unitRemoveBack (x z : M) :
    BicatSquare (swapHead unit x z) (𝟙 (tensorObj x z)) (leftUnitor (tensorObj x z)).hom
      (tensorHom (𝟙 x) (leftUnitor z).hom) :=
  ρ_ _ ≪≫ (unitExchangeRemove x z).symm

/-- The exchange before the removal of a unit is natural. -/
theorem unitExchangeRemove_natural {x x' z z' : M} (f : x ⟶ x') (k : z ⟶ z') :
    IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 unit) f k)
        (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat k)))
      (leftUnitorNat (tensorHom f k))
      (unitExchangeRemove x z) (unitExchangeRemove x' z') := by
  dsimp only [unitExchangeRemove]
  repeat' with_reducible first
    | apply IsCompatible.pasteLeft
    | apply IsCompatible.pasteRight
    | exact (swapHeadLeftUnitor_natural _ _).symm
    | exact swapHeadInvolution_natural _ _ _
    | apply IsCompatible.trans
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_id_paste _

/-- The square at an identity is the interchange. -/
theorem tensor_id_leftUnitorNat_id {p : M} (d : unit ⟶ p) (z : M) :
    (tensorIso (Iso.refl d) (tensorId unit z)).inv ▷ tensorHom (𝟙 p) (leftUnitor z).hom ≫
        (BicatSquare.tensor (BicatSquare.id d) (leftUnitorNat (𝟙 z))).hom =
      (interchange d (leftUnitor z).hom).hom := by
  have k := HomFunctor.tensorComp_natural (𝟙 d) (tensorId unit z).inv (𝟙 (𝟙 p))
    (𝟙 (leftUnitor z).hom)
  rw [isTransformation.leftUnitorNat_id']
  simp only [BicatSquare.tensor]
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom] at k
  simp [whiskerLeftIso, whiskerRightIso]
  erw [reassoc_of% k, ← tensor.map₂_comp_assoc]
  congr 3
  refine Prod.hom_ext ?_ ?_
  · simp
  · simp [← comp_whiskerRight_assoc]

/-- The removal of a unit past an exchange commutes with a 1-morphism from the unit. -/
theorem isNatural_coevPass_remove {p : M} (d : unit ⟶ p) (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (coevPassSquare d unit z) (unitRemoveBack p z))
      (BicatSquare.comp (unitRemoveBack unit z) (BicatSquare.id (tensorHom d (𝟙 z))))
      (leftUnitorNat (tensorHom d (𝟙 z))).hom (interchange d (leftUnitor z).hom).hom := by
  have h := unitExchangeRemove_natural d (𝟙 z)
  simp only [IsCompatible] at h
  rw [← tensor_id_leftUnitorNat_id, coevPassSquare_eq]
  simp only [BicatSquare.IsNatural, unitRemoveBack]
  generalize unitExchangeRemove p z = Rp, unitExchangeRemove (unit : M) z = R₁,
    leftUnitorNat (tensorHom d (𝟙 z)) = C,
    BicatSquare.tensor (BicatSquare.id d) (leftUnitorNat (𝟙 z)) = B at h ⊢
  generalize swapHeadNat (𝟙 unit) d (𝟙 z) = S,
    tensorIso (Iso.refl d) (tensorId unit z) = τ at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  have hC : C.hom = tensorHom (𝟙 unit) (tensorHom d (𝟙 z)) ◁ Rp.inv ≫
      ((α_ _ _ _).inv ≫ S.hom ▷ tensorHom (𝟙 p) (leftUnitor z).hom ≫ (α_ _ _ _).hom ≫
        swapHead unit unit z ◁ B.hom ≫
        (α_ _ _ _).inv) ≫ R₁.hom ▷ tensorHom d (𝟙 z) := by
    rw [← cancel_epi (tensorHom (𝟙 unit) (tensorHom d (𝟙 z)) ◁ Rp.hom)]
    refine h.trans ?_
    simp
  calc
    _ = 𝟙 _ ⊗≫ (C.hom ≫ R₁.inv ▷ tensorHom d (𝟙 z)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) (tensorHom d (𝟙 z)) ◁ Rp.inv ⊗≫
          S.hom ▷ tensorHom (𝟙 p) (leftUnitor z).hom ⊗≫
          swapHead unit unit z ◁ B.hom ⊗≫ (R₁.hom ≫ R₁.inv) ▷ tensorHom d (𝟙 z) ⊗≫ 𝟙 _ := by
      rw [hC]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) (tensorHom d (𝟙 z)) ◁ Rp.inv ⊗≫
          S.hom ▷ tensorHom (𝟙 p) (leftUnitor z).hom ⊗≫
          swapHead unit unit z ◁ ((τ.hom ≫ τ.inv) ▷ tensorHom (𝟙 p) (leftUnitor z).hom ≫
            B.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- A removed unit behind the exchange with a pair. -/
abbrev unitPassedSquare (a b z : M) :
    BicatSquare (swapPair unit a b z) (𝟙 (tensorObj a (tensorObj b z)))
      (leftUnitor (tensorObj a (tensorObj b z))).hom
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).hom)) :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (swapPairInverse unit a b z).unit _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((unitRemovePull a b z).symm ≪≫ ρ_ _)

/-- Behind an inserted unit, the removal of a unit past the exchange is nothing. -/
theorem isNatural_unitInsert_back (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (unitInsertSquare unit z) (unitRemoveBack unit z))
      (BicatSquare.id ((leftUnitor z).hom ≫ (leftUnitor z).inv))
      (leftUnitorNat (leftUnitor z).inv).hom (leftUnitorNat (leftUnitor z).hom).mate.inv := by
  let z' := Named.letter (fun _ : Unit => z) ()
  have h : BicatSquare.IsNatural
      (BicatSquare.comp (unitInsertSquare unit z') (unitRemoveBack unit z'))
      (BicatSquare.id ((leftUnitor z').hom ≫ (leftUnitor z').inv))
      (leftUnitorNat (leftUnitor z').inv).hom (leftUnitorNat (leftUnitor z').hom).mate.inv :=
    Named.cell_eq _ _
  exact Eq.mp (by rfl) (congrArg Named.Cell.val h)

/-- Behind the bracketing of a product, its exchange with the unit is that of its letters. -/
theorem isNatural_pairInsert_unitPassed (a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (pairInsertSquare unit a b z) (unitPassedSquare a b z))
      (BicatSquare.comp (unitRemoveBack (tensorObj a b) z) (BicatSquare.id (associator a b z).hom))
      (leftUnitorNat (associator a b z).hom).hom
      (associatorNatThird a b (leftUnitor z).hom).inv := by
  let l := Named.letter fun o : Option Bool => o.elim z fun i => cond i b a
  let z' := l none
  let a' := l (some false)
  let b' := l (some true)
  have h : BicatSquare.IsNatural
      (BicatSquare.comp (pairInsertSquare unit a' b' z') (unitPassedSquare a' b' z'))
      (BicatSquare.comp (unitRemoveBack (tensorObj a' b') z')
        (BicatSquare.id (associator a' b' z').hom))
      (leftUnitorNat (associator a' b' z').hom).hom
      (associatorNatThird a' b' (leftUnitor z').hom).inv :=
    Named.cell_eq _ _
  exact Eq.mp (by rfl) (congrArg Named.Cell.val h)

/-- The slide of the unit past an inserted pair, followed by the removal of the unit. -/
theorem isNatural_slide_unit (d : unit ⟶ tensorObj a b) (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (slideSquare d unit z) (unitPassedSquare a b z))
      (BicatSquare.id ((leftUnitor z).hom ≫ coevHead d z))
      (leftUnitorNat (coevHead d z)).hom (coevHeadNat d (leftUnitor z).hom).inv := by
  have hS : slideSquare d (unit : M) z = BicatSquare.changeSides (comp₃TensorLeft unit
      (leftUnitor z).inv (tensorHom d (𝟙 z)) (associator a b z).hom) (Iso.refl _)
      (slideLayers d unit z) := by
    ext
    simp [coevHeadSlide_eq]
  let L₀ := unitInsertSquare (unit : M) z
  let L₁ := coevPassSquare d (unit : M) z
  let L₂ := pairInsertSquare (unit : M) a b z
  let U := unitPassedSquare a b z
  let R₁ := unitRemoveBack (unit : M) z
  let Rp := unitRemoveBack (tensorObj a b) z
  let D := BicatSquare.id (tensorHom d (𝟙 z))
  let A := BicatSquare.id (associator a b z).hom
  have s₁ := (isNatural_changeSides (slideLayers d (unit : M) z) (comp₃TensorLeft unit
      (leftUnitor z).inv (tensorHom d (𝟙 z)) (associator a b z).hom) (Iso.refl _)).inv_cells.comp
    (isNatural_refl U)
  rw [← hS] at s₁
  have s₂ := (isNatural_comp_assoc L₀ (BicatSquare.comp L₁ L₂) U).trans
    ((isNatural_refl L₀).comp ((isNatural_comp_assoc L₁ L₂ U).trans
      (((isNatural_refl L₁).comp (isNatural_pairInsert_unitPassed a b z)).trans
        (((isNatural_comp_assoc L₁ Rp A).inv_cells.trans
          ((isNatural_coevPass_remove d z).comp (isNatural_refl A))).trans
            (isNatural_comp_assoc R₁ D A)))))
  have s₃ := (isNatural_comp_assoc L₀ R₁ (BicatSquare.comp D A)).inv_cells.trans
    ((isNatural_unitInsert_back z).comp (isNatural_refl (BicatSquare.comp D A)))
  have h := (s₁.trans s₂).trans s₃
  rw [BicatSquare.id_comp, BicatSquare.id_comp] at h
  have h' := h.trans (BicatSquare.isNatural_id (α_ (leftUnitor z).hom (leftUnitor z).inv
    (tensorHom d (𝟙 z) ≫ (associator a b z).hom)).hom)
  convert h' using 1
  · rw [isTransformation.leftUnitorNat_comp', isTransformation.leftUnitorNat_comp',
      BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
    simp only [comp₃TensorLeft]
    generalize leftUnitorNat (leftUnitor z).inv = N₀, leftUnitorNat (tensorHom d (𝟙 z)) = N₁,
      leftUnitorNat (associator a b z).hom = N₂,
      compTensorLeft (unit : M) (tensorHom d (𝟙 z)) (associator a b z).hom = J₁,
      compTensorLeft (unit : M) (leftUnitor z).inv
        (tensorHom d (𝟙 z) ≫ (associator a b z).hom) = J₀
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  · rw [coevHeadNat_eq]
    generalize (leftUnitorNat (leftUnitor z).hom).mate = N₀,
      interchange d (leftUnitor z).hom = I, associatorNatThird a b (leftUnitor z).hom = N₂
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory

/-- A passage natural to nothing, solved for the interchanges. -/
theorem unit_slide_step {B : Type u} [Bicategory.{w, v} B] {x y x' y' q : B} {T : x ⟶ x'}
    {l' : x' ⟶ y'} {l : x ⟶ y} {D₀ : y ⟶ y'} {D : x ⟶ q} {g : q ⟶ y'} {P : x' ⟶ q}
    (C : T ≫ l' ≅ l ≫ D₀) (N : l ≫ D₀ ≅ D ≫ g) (S : T ≫ P ≅ D) (X : l' ≅ P ≫ g)
    (h : BicatSquare.IsNatural
      (BicatSquare.comp (u := 𝟙 x) (v := P) (f := T) (g := D) (w := 𝟙 y') (f' := l') (g' := g)
        (S ≪≫ (λ_ D).symm) (ρ_ l' ≪≫ X))
      (BicatSquare.id (l ≫ D₀)) C.hom N.inv) :
    C ≪≫ N = whiskerLeftIso T X ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S g := by
  simp only [BicatSquare.IsNatural] at h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (C.hom ▷ 𝟙 y' ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ N.hom := by bicategory
    _ = 𝟙 _ ⊗≫ T ◁ X.hom ⊗≫ S.hom ▷ g ⊗≫ (N.inv ≫ N.hom) := by rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The interchanges of the unitor with an inserted pair go through the slide of the unit. -/
theorem leftUnitorNat_coevHeadNat (d : unit ⟶ tensorObj a b) (z : M) :
    leftUnitorNat (coevHead d z) ≪≫ coevHeadNat d (leftUnitor z).hom =
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (swapPairInverse unit a b z).unit _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _
            (secondFirst a (swapUnitSquare b z) (swapUnitSquare a (tensorObj b z)) ≪≫
              whiskerLeftIso _ (whiskerRightIso (tensorId a (tensorObj b z)) _ ≪≫ λ_ _) ≪≫ ρ_ _))
        ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadSlide d unit z) _ := by
  have h := isNatural_slide_unit d z
  have e : (unitRemovePull a b z).symm ≪≫ ρ_ _ =
      secondFirst a (swapUnitSquare b z) (swapUnitSquare a (tensorObj b z)) ≪≫
        whiskerLeftIso _ (whiskerRightIso (tensorId a (tensorObj b z)) _ ≪≫ λ_ _) ≪≫ ρ_ _ := by
    ext
    simp
  unfold unitPassedSquare at h
  rw [e] at h
  exact unit_slide_step _ _ _ _ h

end CobordismLow
