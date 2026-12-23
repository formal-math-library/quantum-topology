import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Left

/-!
# The braiding of another object with the unit object

In a braided monoidal category the braiding of `y` with the unit object `I`, followed by the left
unitor, is the right unitor.  In a braided monoidal bicategory there is a canonical invertible
2-morphism between the two, determined by a hexagonator with `I` in two places.  We show that it is
natural in `y` and compatible with tensor products.

## Main results

* `exists_isRight`, `IsRight.unique`: there is exactly one canonical 2-morphism.
* `IsRight.natural`, `IsRight.hexS`: it is natural and compatible with tensor products.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.UnitCentre

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}
  {H : Hexagonators β} {U : TensorUnit S} {ν : TwoUnitors U} {π : Pentagonator S}

/-- There is a canonical 2-morphism. -/
theorem exists_isRight (H : Hexagonators β) (ν : TwoUnitors U) (y : M) :
    ∃ v : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y, IsRight H ν v := by
  obtain ⟨χ, hχ⟩ := exists_triComp_right (SymBicatGeneral.isEquivalence_tensorHom S
      (isEquivalence_bApp β y U.unit) (isEquivalence_id U.unit)) (U.rNat (β.bApp y U.unit))
    (whiskerRightIso (H.hexR y U.unit U.unit).symm _ ≪≫
      triComp (triPost (ν.rightApp y U.unit) (β.bApp y U.unit))
        (triComp (β.bNat (𝟙 y) (U.rApp U.unit)).symm (ν.middleApp U.unit y)))
  obtain ⟨χ', rfl⟩ := exists_triComp_right (isEquivalence_assocApp S U.unit y U.unit)
    (ν.rightApp U.unit y) χ
  obtain ⟨v, rfl⟩ := exists_tensorTri U χ'
  refine ⟨v, ?_⟩
  unfold IsRight
  rw [hχ]
  simp [Respects]

/-- There is only one canonical 2-morphism. -/
theorem IsRight.unique {y : M} {v v' : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y} (h : IsRight H ν v)
    (h' : IsRight H ν v') : v = v' :=
  tensorTri_injective U (triComp_right_injective (isEquivalence_assocApp S _ _ _)
    (triComp_right_injective (SymBicatGeneral.isEquivalence_tensorHom S
      (isEquivalence_bApp β y U.unit) (isEquivalence_id U.unit)) (target_eq h h' rfl)))

/-- The canonical 2-morphism tensored with an object on the right. -/
theorem IsRight.tensorRight {x : M} {v : β.bApp x U.unit ≫ U.lApp x ≅ U.rApp x}
    (hv : IsRight H ν v) (y : M) :
    Respects
      (triComp (S.tensorNat (U.rNat (β.bApp x U.unit)) (idNat (𝟙 y)))
        (triComp (tensorTri S (ν.rightApp U.unit x) (λ_ (𝟙 y)))
          (tensorTri S (tensorTri S (λ_ (𝟙 U.unit)) v) (λ_ (𝟙 y)))))
      (triComp (triPost (tensorTri S (ν.rightApp x U.unit) (λ_ (𝟙 y)))
          (S.tensorHom (β.bApp x U.unit) (𝟙 y)))
        (triComp (S.tensorNat (β.bNat (𝟙 x) (U.rApp U.unit)) (idNat (𝟙 y))).symm
          (tensorTri S (ν.middleApp U.unit x) (λ_ (𝟙 y)))))
      (S.tensorRightIso3 (H.hexR x U.unit U.unit).symm y).hom := by
  refine (respects_tensorRightIso3 hv.inverse (θ₁ := idNat (𝟙 y)) (θ₂ := λ_ (𝟙 y))
    (θ₃ := λ_ (𝟙 y)) (ζ₁ := triPost (λ_ (𝟙 y)) (𝟙 y)) (ζ₂ := (idNat (𝟙 y)).symm) (ζ₃ := λ_ (𝟙 y))
    ?_).of_carries ((carries_tensorTri_square S _ _).comp (Carries.refl _))
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
  ext
  simp only [triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The canonical 2-morphism tensored with an object on the left. -/
theorem IsRight.tensorLeft (x : M) {y : M} {v : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y}
    (hv : IsRight H ν v) :
    Respects
      (triComp (S.tensorNat (idNat (𝟙 x)) (U.rNat (β.bApp y U.unit)))
        (triComp (tensorTri S (λ_ (𝟙 x)) (ν.rightApp U.unit y))
          (tensorTri S (λ_ (𝟙 x)) (tensorTri S (λ_ (𝟙 U.unit)) v))))
      (triComp (triPost (tensorTri S (λ_ (𝟙 x)) (ν.rightApp y U.unit))
          (S.tensorHom (𝟙 x) (β.bApp y U.unit)))
        (triComp (S.tensorNat (idNat (𝟙 x)) (β.bNat (𝟙 y) (U.rApp U.unit))).symm
          (tensorTri S (λ_ (𝟙 x)) (ν.middleApp U.unit y))))
      (S.tensorLeftIso3 x (H.hexR y U.unit U.unit).symm).hom := by
  refine (respects_tensorLeftIso3 hv.inverse (θ₁ := idNat (𝟙 x)) (θ₂ := λ_ (𝟙 x))
    (θ₃ := λ_ (𝟙 x)) (ζ₁ := triPost (λ_ (𝟙 x)) (𝟙 x)) (ζ₂ := (idNat (𝟙 x)).symm) (ζ₃ := λ_ (𝟙 x))
    ?_).of_carries ((carries_tensorTri_square S _ _).comp (Carries.refl _))
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
  ext
  simp only [triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

section Tensor

variable {x y T : M} {q₁ : S.tensorObj x (S.tensorObj y U.unit) ⟶ T}
  {q₂ : S.tensorObj (S.tensorObj x y) U.unit ⟶ T} {q₃ : S.tensorObj U.unit (S.tensorObj x y) ⟶ T}
  {q₄ : S.tensorObj (S.tensorObj U.unit x) y ⟶ T} {q₅ : S.tensorObj x (S.tensorObj U.unit y) ⟶ T}
  {q₆ : S.tensorObj (S.tensorObj x U.unit) y ⟶ T} {k₁ : S.assocApp x y U.unit ≫ q₁ ≅ q₂}
  {k₂ : β.bApp (S.tensorObj x y) U.unit ≫ q₃ ≅ q₂} {k₃ : S.assocApp U.unit x y ≫ q₃ ≅ q₄}
  {m₁ : S.tensorHom (𝟙 x) (β.bApp y U.unit) ≫ q₅ ≅ q₁} {m₂ : S.assocApp x U.unit y ≫ q₅ ≅ q₆}
  {m₃ : S.tensorHom (β.bApp x U.unit) (𝟙 y) ≫ q₄ ≅ q₆}

/-- Let the hexagonator `S` at `x`, `y`, `I` respect triangles over `T`. Then both sides of the
shuffle equation at `x`, `y`, `I`, `I` respect triangles over `T`, and the canonical 2-morphism at
`x ⊗ y` agrees with any for which `S` respects the triangles of the unit. -/
theorem tensorTri_eq_right (p₂ : ν.UnitPrism₂ π) (p₃ : ν.UnitPrism₃ π) (p₄ : ν.UnitPrism₄ π)
    (hsh : H.ShuffleTwoTwo π) (hh : IsEquivalence q₃)
    (hH : Respects
      (triComp (invTri (assocE S x y U.unit) k₁) (triComp k₂ (invTri (assocE S U.unit x y) k₃)))
      (triComp m₁ (triComp (invTri (assocE S x U.unit y) m₂) m₃)) (H.hexS x y U.unit).hom)
    {v₁ : β.bApp x U.unit ≫ U.lApp _ ≅ U.rApp _} (hv₁ : IsRight H ν v₁)
    {v₂ : β.bApp y U.unit ≫ U.lApp _ ≅ U.rApp _} (hv₂ : IsRight H ν v₂)
    {v θ : β.bApp (S.tensorObj x y) U.unit ≫ U.lApp _ ≅ U.rApp _} (hv : IsRight H ν v)
    (hθ : Respects (triComp (invTri (assocE S x y U.unit) (ν.rightApp x y))
        (triComp θ (invTri (assocE S U.unit x y) (ν.leftApp x y))))
      (triComp (tensorTri S (λ_ (𝟙 x)) v₂) (triComp (invTri (assocE S x U.unit y) (ν.middleApp x y))
        (tensorTri S v₁ (λ_ (𝟙 y)))))
      (H.hexS x y U.unit).hom) :
    tensorTri S (λ_ (𝟙 U.unit)) v = tensorTri S (λ_ (𝟙 U.unit)) θ := by
  have hS := respects_of_squareComm (hexS_last H x y (U.rApp U.unit)) hH
  have hS' := (respects_tensorRightIso3 hH (θ₁ := λ_ (𝟙 _)) (θ₂ := λ_ (𝟙 _)) (θ₃ := λ_ (𝟙 _))
    (ζ₁ := λ_ (𝟙 _)) (ζ₂ := λ_ (𝟙 _)) (ζ₃ := λ_ (𝟙 _)) rfl).post (U.rApp T)
  have hθ' := (respects_tensorLeftIso3 hθ (θ₁ := λ_ (𝟙 _)) (θ₂ := λ_ (𝟙 _)) (θ₃ := λ_ (𝟙 _))
    (ζ₁ := λ_ (𝟙 _)) (ζ₂ := λ_ (𝟙 _)) (ζ₃ := λ_ (𝟙 _)) rfl).post q₃
  have e₁ := respects_overEdge k₂ hv
  have e₂ := respects_overEdge m₃ (hv₁.tensorRight y)
  have e₃ := respects_overEdge m₁ (hv₂.tensorLeft x)
  have e₄ := respects_overEdge k₃ (unitPrism₂_respects p₂ U.unit x y)
  have e₅ := respects_overEdge k₃ (unitPrism₃_respects p₃ U.unit x y)
  have e₆ := respects_overEdge m₂ (unitPrism₃_respects p₃ x U.unit y)
  have e₇ := respects_overEdge k₁ (unitPrism₄_respects p₄ x y U.unit)
  have e₈ := respects_overEdge k₃ (unitPrism₄_respects p₄ U.unit x y)
  have e₉ := respects_overEdge m₂ (unitPrism₄_respects p₄ x U.unit y)
  have n₁ := respects_overEdge k₃ (respects_lastNat S v₂ U.unit x)
  have n₂ := respects_overEdge m₃ (respects_right_first (ν := ν) (β.bApp x U.unit) y)
  have n₃ := respects_overEdge m₃ (respects_interchange (β.bApp x U.unit) v₂)
  have n₄ := respects_overEdge m₂ (respects_lastNat S v₂ x U.unit)
  have n₅ := respects_overEdge m₁ (respects_right_second (ν := ν) x (β.bApp y U.unit))
  have n₆ := respects_overEdge k₃ (respects_assocNat S (λ_ (𝟙 U.unit)) v₁ (λ_ (𝟙 y)))
  have n₇ := respects_overEdge m₃ (respects_middle_first (ν := ν) (β.bApp x U.unit) y)
  simp only [overEdge_pasteNat] at hS
  rw [overEdge_inverse (isInverseSquare_lastNat x y (U.rApp U.unit)),
    overEdge_inverse (isInverseSquare_firstNat (U.rApp U.unit) x y),
    overEdge_inverse (E := assocE S x (S.tensorObj U.unit U.unit) y) (E' := assocE S x U.unit y)
      (S.assocUnitIso_squareComm (𝟙 x) (U.rApp U.unit) (𝟙 y))] at hS
  simp only [triPost_triComp, tensorTri_invTri_right, tensorTri_invTri_left,
    invTri_triPost] at hS' hθ'
  simp only [overEdge_triPost] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ n₁ n₂ n₃ n₄ n₅ n₆ n₇
  simp only [overEdge_triComp, triPost_triComp] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ n₁ n₂ n₃ n₄ n₅ n₆ n₇
  have hS'' := hS'.of_carries
    ((carries_invTri (E := tensorRightE S (assocE S x y U.unit) U.unit) (carries_rNat U k₁)).comp
      ((carries_rNat U _).comp (carries_invTri (E := tensorRightE S (assocE S U.unit x y) U.unit)
        (carries_rNat U k₃))))
    ((carries_rNat U _).comp ((carries_invTri (E := tensorRightE S (assocE S x U.unit y) U.unit)
      (carries_rNat U m₂)).comp (carries_rNat U _)))
  have hA := Slice.Hom₂.respects (sideA (cell₃₃ e₁.inverse)
    (cell₂₃ (respects_mateL e₇
      (respects_counit (tensorRightE S (assocE S x y U.unit) U.unit) _).inverse
      (respects_unit (assocE S x y (S.tensorObj U.unit U.unit)) _)))
    (cell₂₃ (respects_mateR e₄ (respects_counit (assocE S (S.tensorObj U.unit U.unit) x y) _)
      (respects_unit (tensorLeftE S U.unit (assocE S U.unit x y)) _))) (cell₃₃ hS))
  have hB := Slice.Hom₂.respects (sideB
    (cell₀₂ (respects_counit (tensorRightE S (assocE S U.unit x y) U.unit) _).inverse)
    (cell₃₃ hS'')
    (cell₀₂ (respects_unit (tensorLeftE S U.unit (assocE S x y U.unit)) _))
    (cell₃₂ e₈) (cell₃₃ hθ') (cell₂₂ n₁.inverse) (cell₂₂ n₂) (cell₂₂ n₃)
    (cell₂₃ (respects_mateL e₉
      (respects_counit (tensorRightE S (assocE S x U.unit y) U.unit) _).inverse
      (respects_unit (assocE S x U.unit (S.tensorObj y U.unit)) _)))
    (cell₂₂ (Respects.inverse
      (respects_inverseSquare (isInverseSquare_lastNat x U.unit (β.bApp y U.unit)) n₄)))
    (cell₂₂ n₅)
    (cell₂₃ (respects_mateR e₅ (respects_counit (assocE S (S.tensorObj U.unit x) U.unit y) _)
      (respects_unit (tensorLeftE S U.unit (assocE S x U.unit y)) _)))
    (cell₂₂ n₆.inverse)
    (cell₂₂ (respects_inverseSquare (isInverseSquare_firstNat (β.bApp x U.unit) U.unit y) n₇))
    (cell₂₃' (respects_conjApp x U.unit U.unit y e₆)) (cell₃₃ e₂)
    (cell₂₀ (respects_counit (tensorRightE S (assocE S x U.unit U.unit) y) _)) (cell₃₃ e₃)
    (cell₂₀ (respects_unit (tensorLeftE S x (assocE S U.unit U.unit y)) _).inverse))
  let E := tensorRightE S (assocE S x y U.unit) U.unit
  exact triPost_injective hh (triComp_left_injective (triComp_right_injective
    (isEquivalence_assocApp S _ _ _) (triComp_right_injective
      (SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_bApp β (S.tensorObj x y) U.unit)
        (isEquivalence_id U.unit)) (triComp_right_injective (f := E.inv)
          ⟨E.hom, ⟨E.counit.symm⟩, ⟨E.unit.symm⟩⟩ (source_eq hA hB (hsh x y U.unit U.unit))))))

end Tensor

/-- The triangle at an equivalence whose last side is a 1-cell after its inverse. -/
def fwdTri {B : Type u} [Bicategory.{w, v} B] {a b t : B} (E : a ≌ b) (p : a ⟶ t) :
    E.hom ≫ E.inv ≫ p ≅ p :=
  (α_ E.hom E.inv p).symm ≪≫ whiskerRightIso E.unit.symm p ≪≫ λ_ p

/-- The canonical 2-morphisms are compatible with tensor products: the hexagonator `S` at `x`, `y`,
`I` respects the triangles over `x ⊗ y` that they and the 2-unitors give. -/
theorem IsRight.hexS (p₂ : ν.UnitPrism₂ π) (p₃ : ν.UnitPrism₃ π) (p₄ : ν.UnitPrism₄ π)
    (hsh : H.ShuffleTwoTwo π) {x y : M} {v₁ : β.bApp x U.unit ≫ U.lApp _ ≅ U.rApp _}
    (hv₁ : IsRight H ν v₁) {v₂ : β.bApp y U.unit ≫ U.lApp _ ≅ U.rApp _} (hv₂ : IsRight H ν v₂)
    {v : β.bApp (S.tensorObj x y) U.unit ≫ U.lApp _ ≅ U.rApp _} (hv : IsRight H ν v) :
    Respects (triComp (invTri (assocE S x y U.unit) (ν.rightApp x y))
        (triComp v (invTri (assocE S U.unit x y) (ν.leftApp x y))))
      (triComp (tensorTri S (λ_ (𝟙 x)) v₂) (triComp (invTri (assocE S x U.unit y) (ν.middleApp x y))
        (tensorTri S v₁ (λ_ (𝟙 y)))))
      (H.hexS x y U.unit).hom := by
  let E := assocE S x y U.unit
  obtain ⟨ψ, hψ⟩ := exists_triComp_right (f := E.inv) ⟨E.hom, ⟨E.counit.symm⟩, ⟨E.unit.symm⟩⟩
    (invTri E (ν.rightApp x y))
    (whiskerRightIso (H.hexS x y U.unit) _ ≪≫ triComp (tensorTri S (λ_ (𝟙 x)) v₂)
      (triComp (invTri (assocE S x U.unit y) (ν.middleApp x y)) (tensorTri S v₁ (λ_ (𝟙 y)))))
  obtain ⟨θ, rfl⟩ := exists_triComp_left (invTri (assocE S U.unit x y) (ν.leftApp x y)) ψ
  obtain ⟨m, hm⟩ := exists_triComp_left
    (triComp (invTri (assocE S x U.unit y) (fwdTri (assocE S x U.unit y) _)) (Iso.refl _))
    (whiskerRightIso (H.hexS x y U.unit).symm (S.assocApp U.unit x y) ≪≫
      triComp (invTri E (fwdTri E _)) (triComp (ρ_ _) (invTri (assocE S U.unit x y) (ρ_ _))))
  have hH : Respects
      (triComp (invTri E (fwdTri E _)) (triComp (ρ_ _) (invTri (assocE S U.unit x y) (ρ_ _))))
      (triComp m (triComp (invTri (assocE S x U.unit y) (fwdTri (assocE S x U.unit y) _))
        (Iso.refl _))) (H.hexS x y U.unit).hom := by
    rw [hm]
    simp [Respects]
  have h := tensorTri_eq_right p₂ p₃ p₄ hsh (isEquivalence_id _) hH hv₁ hv₂ hv (θ := θ)
    (by rw [hψ]; simp [Respects])
  rw [tensorTri_injective U h, hψ]
  simp [Respects]

/-- The canonical 2-morphisms are natural. -/
theorem IsRight.natural {y y' : M} (g : y ⟶ y') {v : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y}
    (hv : IsRight H ν v) {v' : β.bApp y' U.unit ≫ U.lApp y' ≅ U.rApp y'} (hv' : IsRight H ν v') :
    Respects (triComp (U.rNat g) v') (triComp (triPost v g) (U.lNat g))
      (β.bNat g (𝟙 U.unit)).hom := by
  obtain ⟨l, hl⟩ := exists_triComp_right (isEquivalence_bApp β y U.unit) (triPost v g)
    (whiskerRightIso (β.bNat g (𝟙 U.unit)).symm _ ≪≫ triComp (U.rNat g) v')
  have hl' : Respects (triComp (U.rNat g) v') (triComp (triPost v g) l)
      (β.bNat g (𝟙 U.unit)).hom := by
    rw [hl]
    simp [Respects]
  obtain ⟨t, ht⟩ := exists_triComp_left (ρ_ (S.tensorHom (𝟙 U.unit) g))
    (whiskerRightIso (β.bNat g (𝟙 U.unit)).symm (𝟙 _) ≪≫
      triComp (Iso.refl (S.tensorHom g (𝟙 U.unit) ≫ β.bApp y' U.unit)) (ρ_ (β.bApp y' U.unit)))
  have hB : Respects
      (triComp (Iso.refl (S.tensorHom g (𝟙 U.unit) ≫ β.bApp y' U.unit)) (ρ_ (β.bApp y' U.unit)))
      (triComp t (ρ_ (S.tensorHom (𝟙 U.unit) g))) (β.bNat g (𝟙 U.unit)).hom := by
    rw [ht]
    simp [Respects]
  have e₁ := respects_overEdge t hv
  have e₂ := respects_overEdge (ρ_ (β.bApp y' U.unit)) hv'
  have n₁ := respects_overEdge (Iso.refl (S.tensorHom g (𝟙 U.unit) ≫ β.bApp y' U.unit))
    (respects_right_first (ν := ν) g U.unit)
  have n₂ := respects_of_squareComm (bNat_squareComm β (idNat g).symm (idNat (U.rApp U.unit))) hB
  have n₃ := respects_overEdge (ρ_ (S.tensorHom (𝟙 U.unit) g))
    (respects_middle_second (ν := ν) U.unit g).inverse
  have n₄ := respects_overEdge (ρ_ (S.tensorHom (𝟙 U.unit) g))
    (respects_right_second (ν := ν) U.unit g)
  have n₅ := respects_overEdge (ρ_ (S.tensorHom (𝟙 U.unit) g)) (respects_tensorNat_left U.unit hl')
  simp only [overEdge_pasteNat, tensorNat_symm, Iso.symm_symm_eq] at n₂
  simp only [overEdge_triPost] at e₁ e₂ n₁ n₃ n₄ n₅
  simp only [overEdge_triComp, triPost_triComp] at e₁ e₂ n₁ n₃ n₄ n₅
  have e : l = U.lNat g := tensorNat_injective U (overEdge_injective (isEquivalence_id _)
    (last_eq_of_squareComm ((SymBicatGeneral.isEquivalence_tensorHom S
        (isEquivalence_bApp β y U.unit) (isEquivalence_id _)).comp
      ((isEquivalence_assocApp S _ _ _).comp (SymBicatGeneral.isEquivalence_tensorHom S
        (isEquivalence_id _) (isEquivalence_bApp β y U.unit)))) (hexR_first H g U.unit U.unit)
      (respects_pasteNat n₁ (respects_pasteNat n₂ n₃))
      (respects_pasteNat (respects_tensorNat_unit U hB) (respects_pasteNat n₄ n₅)) e₁ e₂))
  rwa [e] at hl'

end Supplements.UnitCentre
