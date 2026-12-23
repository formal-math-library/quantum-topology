import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Cancellation
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Cells

/-!
# The braiding of the unit object with another object

In a braided monoidal category the braiding of the unit object `I` with `y`, followed by the right
unitor, is the left unitor.  In a braided monoidal bicategory there is a canonical invertible
2-morphism between the two, determined by a hexagonator with `I` in two places.  We show that it is
natural in `y` and compatible with tensor products.

## Main results

* `exists_isLeft`, `IsLeft.unique`: there is exactly one canonical 2-morphism.
* `IsLeft.natural`, `IsLeft.hexR`: it is natural and compatible with tensor products.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.UnitCentre

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}
  {H : Hexagonators β} {U : TensorUnit S} {ν : TwoUnitors U} {π : Pentagonator S}

/-- The associator is an equivalence. -/
theorem isEquivalence_assocApp (S : TensorAssociator M) (X Y Z : M) :
    IsEquivalence (S.assocApp X Y Z) :=
  isEquivalence_app S.associator ((X, Y), Z)

/-- The braiding is an equivalence. -/
theorem isEquivalence_bApp (β : Braiding S) (X Y : M) : IsEquivalence (β.bApp X Y) :=
  isEquivalence_app β (X, Y)

/-- There is a canonical 2-morphism. -/
theorem exists_isLeft (H : Hexagonators β) (ν : TwoUnitors U) (y : M) :
    ∃ u : β.bApp U.unit y ≫ U.rApp y ≅ U.lApp y, IsLeft H ν u := by
  obtain ⟨χ, hχ⟩ := exists_triComp_left
    (triComp (triPost (invTri (assocE S U.unit y U.unit) (ν.rightApp U.unit y)) (β.bApp U.unit y))
      (U.rNat (β.bApp U.unit y)))
    (whiskerRightIso (H.hexS U.unit U.unit y).symm _ ≪≫
      triComp (triPost (invTri (assocE S U.unit U.unit y) (ν.middleApp U.unit y))
        (β.bApp U.unit y)) (triComp (β.bNat (U.rApp U.unit) (𝟙 y)).symm
          (invTri (assocE S y U.unit U.unit) (ν.rightApp y U.unit))))
  obtain ⟨χ', rfl⟩ := exists_triPost (isEquivalence_bApp β U.unit y) χ
  obtain ⟨u, rfl⟩ := exists_tensorTri U χ'
  refine ⟨u, ?_⟩
  unfold IsLeft
  rw [hχ]
  simp [Respects]

/-- There is only one canonical 2-morphism. -/
theorem IsLeft.unique {y : M} {u u' : β.bApp U.unit y ≫ U.rApp y ≅ U.lApp y} (h : IsLeft H ν u)
    (h' : IsLeft H ν u') : u = u' :=
  tensorTri_injective U (triPost_injective (isEquivalence_bApp β U.unit y)
    (triComp_left_injective (target_eq h h' rfl)))

/-- The canonical 2-morphism tensored with an object on the right. -/
theorem IsLeft.tensorRight {x : M} {u : β.bApp U.unit x ≫ U.rApp x ≅ U.lApp x} (hu : IsLeft H ν u)
    (y : M) :
    Respects
      (triComp (triPost (tensorTri S (invTri (assocE S U.unit U.unit x) (ν.middleApp U.unit x))
          (λ_ (𝟙 y))) (S.tensorHom (β.bApp U.unit x) (𝟙 y)))
        (triComp (S.tensorNat (β.bNat (U.rApp U.unit) (𝟙 x)) (idNat (𝟙 y))).symm
          (tensorTri S (invTri (assocE S x U.unit U.unit) (ν.rightApp x U.unit)) (λ_ (𝟙 y)))))
      (triComp (triPost (tensorTri S (tensorTri S (λ_ (𝟙 U.unit)) u) (λ_ (𝟙 y)))
          (S.tensorHom (β.bApp U.unit x) (𝟙 y)))
        (triComp (triPost (tensorTri S (invTri (assocE S U.unit x U.unit) (ν.rightApp U.unit x))
            (λ_ (𝟙 y))) (S.tensorHom (β.bApp U.unit x) (𝟙 y)))
          (S.tensorNat (U.rNat (β.bApp U.unit x)) (idNat (𝟙 y)))))
      (S.tensorRightIso3 (H.hexS U.unit U.unit x) y).hom := by
  refine (respects_tensorRightIso3 hu (θ₁ := triPost (λ_ (𝟙 y)) (𝟙 y)) (θ₂ := (idNat (𝟙 y)).symm)
    (θ₃ := λ_ (𝟙 y)) (ζ₁ := triPost (λ_ (𝟙 y)) (𝟙 y)) (ζ₂ := triPost (λ_ (𝟙 y)) (𝟙 y))
    (ζ₃ := idNat (𝟙 y)) ?_).of_carries ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
    ((carries_tensorTri_triPost S _ _ _ _).comp ((carries_tensorTri_triPost S _ _ _ _).comp
      (carries_tensorTri_square S _ _)))
  ext
  simp only [triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The canonical 2-morphism tensored with an object on the left. -/
theorem IsLeft.tensorLeft (x : M) {y : M} {u : β.bApp U.unit y ≫ U.rApp y ≅ U.lApp y}
    (hu : IsLeft H ν u) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 x)) (invTri (assocE S U.unit U.unit y)
          (ν.middleApp U.unit y))) (S.tensorHom (𝟙 x) (β.bApp U.unit y)))
        (triComp (S.tensorNat (idNat (𝟙 x)) (β.bNat (U.rApp U.unit) (𝟙 y))).symm
          (tensorTri S (λ_ (𝟙 x)) (invTri (assocE S y U.unit U.unit) (ν.rightApp y U.unit)))))
      (triComp (triPost (tensorTri S (λ_ (𝟙 x)) (tensorTri S (λ_ (𝟙 U.unit)) u))
          (S.tensorHom (𝟙 x) (β.bApp U.unit y)))
        (triComp (triPost (tensorTri S (λ_ (𝟙 x)) (invTri (assocE S U.unit y U.unit)
            (ν.rightApp U.unit y))) (S.tensorHom (𝟙 x) (β.bApp U.unit y)))
          (S.tensorNat (idNat (𝟙 x)) (U.rNat (β.bApp U.unit y)))))
      (S.tensorLeftIso3 x (H.hexS U.unit U.unit y)).hom := by
  refine (respects_tensorLeftIso3 hu (θ₁ := triPost (λ_ (𝟙 x)) (𝟙 x)) (θ₂ := (idNat (𝟙 x)).symm)
    (θ₃ := λ_ (𝟙 x)) (ζ₁ := triPost (λ_ (𝟙 x)) (𝟙 x)) (ζ₂ := triPost (λ_ (𝟙 x)) (𝟙 x))
    (ζ₃ := idNat (𝟙 x)) ?_).of_carries ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
    ((carries_tensorTri_triPost S _ _ _ _).comp ((carries_tensorTri_triPost S _ _ _ _).comp
      (carries_tensorTri_square S _ _)))
  ext
  simp only [triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

section Tensor

variable {x y T : M} {h₁ : S.tensorObj (S.tensorObj U.unit x) y ⟶ T}
  {h₂ : S.tensorObj U.unit (S.tensorObj x y) ⟶ T} {h₃ : S.tensorObj (S.tensorObj x y) U.unit ⟶ T}
  {h₄ : S.tensorObj x (S.tensorObj y U.unit) ⟶ T} {g₂ : S.tensorObj (S.tensorObj x U.unit) y ⟶ T}
  {g₃ : S.tensorObj x (S.tensorObj U.unit y) ⟶ T} {k₁ : S.assocApp U.unit x y ≫ h₂ ≅ h₁}
  {k₂ : β.bApp U.unit (S.tensorObj x y) ≫ h₃ ≅ h₂} {k₃ : S.assocApp x y U.unit ≫ h₄ ≅ h₃}
  {m₁ : S.tensorHom (β.bApp U.unit x) (𝟙 y) ≫ g₂ ≅ h₁} {m₂ : S.assocApp x U.unit y ≫ g₃ ≅ g₂}
  {m₃ : S.tensorHom (𝟙 x) (β.bApp U.unit y) ≫ h₄ ≅ g₃}

/-- Let the hexagonator `R` at `I`, `x`, `y` respect triangles over `T`. Then both sides of the
shuffle equation at `I`, `I`, `x`, `y` respect triangles over `T`, and the canonical 2-morphism at
`x ⊗ y` agrees with any for which `R` respects the triangles of the unit. -/
theorem tensorTri_eq_left (p₂ : ν.UnitPrism₂ π) (p₃ : ν.UnitPrism₃ π) (p₄ : ν.UnitPrism₄ π)
    (hsh : H.ShuffleTwoTwo π) (hh : IsEquivalence h₂)
    (hH : Respects (triComp k₁ (triComp k₂ k₃)) (triComp m₁ (triComp m₂ m₃))
      (H.hexR U.unit x y).hom) {u₁ : β.bApp U.unit x ≫ U.rApp _ ≅ U.lApp _} (hu₁ : IsLeft H ν u₁)
    {u₂ : β.bApp U.unit y ≫ U.rApp _ ≅ U.lApp _} (hu₂ : IsLeft H ν u₂)
    {u θ : β.bApp U.unit (S.tensorObj x y) ≫ U.rApp _ ≅ U.lApp _} (hu : IsLeft H ν u)
    (hθ : Respects (triComp (ν.leftApp x y) (triComp θ (ν.rightApp x y)))
      (triComp (tensorTri S u₁ (λ_ (𝟙 y))) (triComp (ν.middleApp x y) (tensorTri S (λ_ (𝟙 x)) u₂)))
      (H.hexR U.unit x y).hom) :
    tensorTri S (λ_ (𝟙 U.unit)) u = tensorTri S (λ_ (𝟙 U.unit)) θ := by
  have hR := respects_of_squareComm (hexR_first H (U.rApp U.unit) x y) hH
  have hR' := (respects_tensorRightIso3 hH.inverse (θ₁ := λ_ (𝟙 _)) (θ₂ := λ_ (𝟙 _))
    (θ₃ := λ_ (𝟙 _)) (ζ₁ := λ_ (𝟙 _)) (ζ₂ := λ_ (𝟙 _)) (ζ₃ := λ_ (𝟙 _)) rfl).post (U.rApp T)
  have hθ' := (respects_tensorLeftIso3 hθ.inverse (θ₁ := λ_ (𝟙 _)) (θ₂ := λ_ (𝟙 _))
    (θ₃ := λ_ (𝟙 _)) (ζ₁ := λ_ (𝟙 _)) (ζ₂ := λ_ (𝟙 _)) (ζ₃ := λ_ (𝟙 _)) rfl).post h₂
  have e₁ := respects_overEdge k₂ hu
  have e₂ := respects_overEdge m₁ (hu₁.tensorRight y)
  have e₃ := respects_overEdge m₃ (hu₂.tensorLeft x)
  have e₄ := respects_overEdge k₁ (unitPrism₂_respects p₂ U.unit x y)
  have e₅ := respects_overEdge m₂ (unitPrism₃_respects p₃ x U.unit y)
  have e₆ := respects_overEdge k₁ (unitPrism₃_respects p₃ U.unit x y)
  have e₇ := respects_overEdge k₃ (unitPrism₄_respects p₄ x y U.unit)
  have e₈ := respects_overEdge m₂ (unitPrism₄_respects p₄ x U.unit y)
  have e₉ := respects_overEdge k₁ (unitPrism₄_respects p₄ U.unit x y)
  have n₁ := respects_overEdge m₂ (respects_lastNat S u₂ x U.unit)
  have n₂ := respects_overEdge m₁ (respects_middle_first (ν := ν) (β.bApp U.unit x) y)
  have n₃ := respects_overEdge m₁ (respects_interchange (β.bApp U.unit x) u₂)
  have n₄ := respects_overEdge k₁ (respects_lastNat S u₂ U.unit x)
  have n₅ := respects_overEdge k₁ (respects_assocNat S (λ_ (𝟙 U.unit)) u₁ (λ_ (𝟙 y)))
  have n₆ := respects_overEdge m₃ (respects_right_second (ν := ν) x (β.bApp U.unit y))
  have n₇ := respects_overEdge m₁ (respects_right_first (ν := ν) (β.bApp U.unit x) y)
  simp only [overEdge_pasteNat, triPost_triComp] at hR hR' hθ'
  simp only [overEdge_triPost] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ n₁ n₂ n₃ n₄ n₅ n₆ n₇
  simp only [overEdge_triComp, triPost_triComp, tensorTri_invTri_right, tensorTri_invTri_left,
    invTri_triPost] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ n₁ n₂ n₃ n₄ n₅ n₆ n₇
  have hR'' := hR'.of_carries ((carries_rNat U _).comp ((carries_rNat U _).comp (carries_rNat U _)))
    ((carries_rNat U _).comp ((carries_rNat U _).comp (carries_rNat U _)))
  have hA := Slice.Hom₂.respects (sideA (cell₃₃ hR.inverse)
    (cell₂₃ (respects_mateL e₄
      (respects_counit (tensorRightE S (assocE S U.unit U.unit x) y) _).inverse
      (respects_unit (assocE S U.unit U.unit (S.tensorObj x y)) _)))
    (cell₂₃ (respects_mateR e₇ (respects_counit (assocE S (S.tensorObj x y) U.unit U.unit) _)
      (respects_unit (tensorLeftE S x (assocE S y U.unit U.unit)) _))) (cell₃₃ e₁))
  have hB := Slice.Hom₂.respects (sideB
    (cell₀₂ (respects_counit (tensorRightE S (assocE S x U.unit U.unit) y) _).inverse)
    (cell₃₃ e₂)
    (cell₀₂ (respects_unit (tensorLeftE S x (assocE S U.unit U.unit y)) _))
    (cell₃₂ e₅) (cell₃₃ e₃) (cell₂₂ n₁.inverse) (cell₂₂ n₂) (cell₂₂ n₃)
    (cell₂₃ (respects_mateL e₆
      (respects_counit (tensorRightE S (assocE S U.unit x U.unit) y) _).inverse
      (respects_unit (assocE S U.unit x (S.tensorObj U.unit y)) _)))
    (cell₂₂ (Respects.inverse
      (respects_inverseSquare (isInverseSquare_lastNat U.unit x (β.bApp U.unit y)) n₄)))
    (cell₂₂ n₅)
    (cell₂₃ (respects_mateR e₈ (respects_counit (assocE S (S.tensorObj x U.unit) y U.unit) _)
      (respects_unit (tensorLeftE S x (assocE S U.unit y U.unit)) _)))
    (cell₂₂ n₆.inverse)
    (cell₂₂ (respects_inverseSquare (isInverseSquare_firstNat (β.bApp U.unit x) y U.unit) n₇))
    (cell₂₃' (respects_conjApp U.unit x y U.unit e₉))
    (cell₃₃ hR'')
    (cell₂₀ (respects_counit (tensorRightE S (assocE S U.unit x y) U.unit) _)) (cell₃₃ hθ')
    (cell₂₀ (respects_unit (tensorLeftE S U.unit (assocE S x y U.unit)) _).inverse))
  exact triPost_injective hh (triComp_left_injective (triComp_right_injective
    (SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_id _)
      (isEquivalence_assocApp S _ _ _)) (triComp_right_injective (isEquivalence_assocApp S _ _ _)
        (target_eq hA hB (hsh U.unit U.unit x y)))))

end Tensor

/-- The canonical 2-morphisms are compatible with tensor products: the hexagonator `R` at `I`, `x`,
`y` respects the triangles over `x ⊗ y` that they and the 2-unitors give. -/
theorem IsLeft.hexR (p₂ : ν.UnitPrism₂ π) (p₃ : ν.UnitPrism₃ π) (p₄ : ν.UnitPrism₄ π)
    (hsh : H.ShuffleTwoTwo π) {x y : M} {u₁ : β.bApp U.unit x ≫ U.rApp _ ≅ U.lApp _}
    (hu₁ : IsLeft H ν u₁) {u₂ : β.bApp U.unit y ≫ U.rApp _ ≅ U.lApp _} (hu₂ : IsLeft H ν u₂)
    {u : β.bApp U.unit (S.tensorObj x y) ≫ U.rApp _ ≅ U.lApp _} (hu : IsLeft H ν u) :
    Respects (triComp (ν.leftApp x y) (triComp u (ν.rightApp x y)))
      (triComp (tensorTri S u₁ (λ_ (𝟙 y))) (triComp (ν.middleApp x y) (tensorTri S (λ_ (𝟙 x)) u₂)))
      (H.hexR U.unit x y).hom := by
  obtain ⟨ψ, hψ⟩ := exists_triComp_right (isEquivalence_assocApp S U.unit x y) (ν.leftApp x y)
    (whiskerRightIso (H.hexR U.unit x y) _ ≪≫ triComp (tensorTri S u₁ (λ_ (𝟙 y)))
      (triComp (ν.middleApp x y) (tensorTri S (λ_ (𝟙 x)) u₂)))
  obtain ⟨θ, rfl⟩ := exists_triComp_left (ν.rightApp x y) ψ
  obtain ⟨m, hm⟩ := exists_triComp_left (triComp (Iso.refl _) (ρ_ _))
    (whiskerRightIso (H.hexR U.unit x y).symm (𝟙 _) ≪≫
      triComp (Iso.refl _) (triComp (Iso.refl _) (ρ_ _)))
  have hH : Respects (triComp (Iso.refl _) (triComp (Iso.refl _) (ρ_ _)))
      (triComp m (triComp (Iso.refl _) (ρ_ _))) (H.hexR U.unit x y).hom := by
    rw [hm]
    simp [Respects]
  have h := tensorTri_eq_left p₂ p₃ p₄ hsh ((isEquivalence_bApp β U.unit (S.tensorObj x y)).comp
    (isEquivalence_assocApp S x y U.unit)) hH hu₁ hu₂ hu (θ := θ) (by rw [hψ]; simp [Respects])
  rw [tensorTri_injective U h, hψ]
  simp [Respects]

/-- The canonical 2-morphisms are natural. -/
theorem IsLeft.natural {y y' : M} (g : y ⟶ y') {u : β.bApp U.unit y ≫ U.rApp y ≅ U.lApp y}
    (hu : IsLeft H ν u) {u' : β.bApp U.unit y' ≫ U.rApp y' ≅ U.lApp y'} (hu' : IsLeft H ν u') :
    Respects (triComp (U.lNat g) u') (triComp (triPost u g) (U.rNat g))
      (β.bNat (𝟙 U.unit) g).hom := by
  obtain ⟨l, hl⟩ := exists_triComp_left u' (whiskerRightIso (β.bNat (𝟙 U.unit) g) _ ≪≫
    triComp (triPost u g) (U.rNat g))
  have hl' : Respects (triComp l u') (triComp (triPost u g) (U.rNat g))
      (β.bNat (𝟙 U.unit) g).hom := by
    rw [hl]
    simp [Respects]
  obtain ⟨q, ⟨η⟩, -⟩ := isEquivalence_bApp β U.unit y'
  obtain ⟨t, ht⟩ := exists_triComp_left (Iso.refl (S.tensorHom g (𝟙 U.unit) ≫ q))
    (whiskerRightIso (β.bNat (𝟙 U.unit) g).symm q ≪≫
      triComp (ρ_ (S.tensorHom (𝟙 U.unit) g)) η.symm)
  have hB : Respects (triComp (ρ_ (S.tensorHom (𝟙 U.unit) g)) η.symm)
      (triComp t (Iso.refl (S.tensorHom g (𝟙 U.unit) ≫ q))) (β.bNat (𝟙 U.unit) g).hom := by
    rw [ht]
    simp [Respects]
  have e₁ := respects_overEdge t hu
  have e₂ := respects_overEdge η.symm hu'
  have n₁ := respects_overEdge (ρ_ (S.tensorHom (𝟙 U.unit) g))
    (respects_middle_second (ν := ν) U.unit g).inverse
  have n₂ := respects_of_squareComm (bNat_squareComm β (idNat (U.rApp U.unit)) (idNat g).symm) hB
  have n₃ := respects_overEdge (Iso.refl (S.tensorHom g (𝟙 U.unit) ≫ q))
    (respects_right_first (ν := ν) g U.unit)
  have n₄ := respects_overEdge (ρ_ (S.tensorHom (𝟙 U.unit) g)) (respects_tensorNat_left U.unit hl')
  have n₅ := respects_overEdge (ρ_ (S.tensorHom (𝟙 U.unit) g))
    (respects_right_second (ν := ν) U.unit g)
  simp only [overEdge_pasteNat, tensorNat_symm, Iso.symm_symm_eq] at n₂
  simp only [overEdge_triPost] at e₁ e₂ n₁ n₃ n₄ n₅
  simp only [overEdge_triComp, invTri_triPost] at e₁ e₂ n₁ n₃ n₄ n₅
  have e : l = U.lNat g := tensorNat_injective U (overEdge_injective (isEquivalence_id _)
    (first_eq_of_squareComm (hexS_last H U.unit U.unit g)
      (respects_pasteNat (respects_inverseSquare (isInverseSquare_lastNat U.unit U.unit g) n₁)
        (respects_pasteNat n₂
          (respects_inverseSquare (isInverseSquare_firstNat g U.unit U.unit) n₃)))
      (respects_pasteNat n₄ (respects_pasteNat
        (respects_inverseSquare (E := assocE S U.unit y U.unit) (E' := assocE S U.unit y' U.unit)
          (S.assocUnitIso_squareComm (𝟙 U.unit) g (𝟙 U.unit)) n₅) (respects_tensorNat_unit U hB)))
      e₁ e₂))
  rwa [e] at hl'

end Supplements.UnitCentre
