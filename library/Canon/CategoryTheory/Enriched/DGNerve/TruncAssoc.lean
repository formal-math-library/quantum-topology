import Canon.CategoryTheory.Enriched.DGNerve.TruncLaws

open CategoryTheory Limits HomologicalComplex MonoidalCategory

noncomputable section

namespace DGNerve

/-- The associator of `Ch(ℤ)` on the summand `(p, q, r)`. -/
theorem ι_associatorZ (K L M : ChainComplex A ℤ) (p q r pq qr n : ℤ) (h₁ : p + q = pq)
    (h₂ : pq + r = n) (h₃ : q + r = qr) (h₄ : p + qr = n) :
    (ιMapBifunctor K L (curriedTensor A) (ComplexShape.down ℤ) p q pq h₁ ▷ M.X r) ≫
      ιMapBifunctor (K ⊗ L) M (curriedTensor A) (ComplexShape.down ℤ) pq r n h₂ ≫
        (α_ K L M).hom.f n =
    (α_ (K.X p) (L.X q) (M.X r)).hom ≫
      (K.X p ◁ ιMapBifunctor L M (curriedTensor A) (ComplexShape.down ℤ) q r qr h₃) ≫
        ιMapBifunctor K (L ⊗ M) (curriedTensor A) (ComplexShape.down ℤ) p qr n h₄ := by
  have e1 := mapBifunctor₁₂.ι_eq (curriedTensor A) (curriedTensor A) K L M
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) p q r pq n h₁ h₂
  have e2 := mapBifunctor₂₃.ι_eq (curriedTensor A) (curriedTensor A) K L M
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) p q r qr n h₃ h₄
  have e3 := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso A) K L M
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) p q r n
    (by rw [← h₂, ← h₁]; rfl)
  simp only [curriedTensor_map_app, curriedTensor_obj_map,
    curriedAssociatorNatIso_hom_app_app_app] at e1 e2 e3
  rw [← Category.assoc]
  erw [← e1]
  change _ ≫ (mapBifunctorAssociatorX (curriedAssociatorNatIso A) K L M
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) n).hom = _
  erw [e3, e2]
  rfl

/-- The associativity of `truncData`. -/
theorem truncData_assoc (K L M : ChainComplex A ℤ) :
    truncData.μ K L ▷ τ.obj M ≫ truncData.μ (K ⊗ L) M ≫ τ.map (α_ K L M).hom =
      (α_ (τ.obj K) (τ.obj L) (τ.obj M)).hom ≫ τ.obj K ◁ truncData.μ L M ≫
        truncData.μ K (L ⊗ M) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  have := ιτ_mono (K ⊗ (L ⊗ M)) n
  rw [← cancel_mono (ιτ (K ⊗ (L ⊗ M)) n)]
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [ιτ_nat]
  change _ ≫ muF (K ⊗ L) M n ≫ ιτ _ n ≫ _ = _ ≫ _ ≫ muF K (L ⊗ M) n ≫ ιτ _ n
  rw [muF_ιτ_assoc, muF_ιτ]
  refine mapBifunctor₁₂.hom_ext (fun a b c h ↦ ?_)
  have hn : a + b + c = n := h
  have hα : (α_ (τ.obj K) (τ.obj L) (τ.obj M)).hom.f n =
      (mapBifunctorAssociatorX (curriedAssociatorNatIso A) (τ.obj K) (τ.obj L) (τ.obj M)
        (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n).hom := rfl
  rw [hα, ι_mapBifunctorAssociatorX_hom_assoc]
  have hn2 : a + (b + c) = n := by omega
  conv_lhs => rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ a b c (a + b) n rfl hn]
  rw [mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ a b c (b + c) n rfl hn2]
  simp only [Category.assoc]
  erw [ι_mapBifunctorMap_assoc (f₁ := truncData.μ K L) (f₂ := 𝟙 (τ.obj M))]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, curriedAssociatorNatIso_hom_app_app_app,
    HomologicalComplex.id_f, MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp, ι_muOut_assoc]
  simp only [muSum, Category.assoc]
  rw [whiskerRight_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc]
  erw [ι_muF_ιτ]
  simp only [muSum]
  rw [← tensorHom_comp_whiskerRight_assoc]
  rw [ι_associatorZ K L M (-(0 - (a : ℤ))) (-(0 - (b : ℤ))) (-(0 - (c : ℤ)))
    (-(0 - ((a + b : ℕ) : ℤ))) (-(0 - ((b + c : ℕ) : ℤ))) (-(0 - (n : ℤ)))
    (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)]
  rw [associator_naturality_assoc]
  erw [Category.assoc]
  erw [ι_whiskerLeft_mu_assoc K L M a (b + c) n hn2, ι_muOut]
  simp only [muSum]
  rw [whiskerLeft_comp_tensorHom_assoc]
  erw [whiskerLeft_comp_tensorHom_assoc (ιτ K a)
    (ιMapBifunctor (τ.obj L) (τ.obj M) (curriedTensor A) (ComplexShape.down ℕ) b c (b + c) rfl)
    (muF L M (b + c) ≫ ιτ (L ⊗ M) (b + c))]
  erw [ι_muF_ιτ]
  simp only [muSum]
  rw [← tensorHom_comp_whiskerLeft_assoc]
  rfl

/-- `TruncLaws truncData`: every law of the lax structure of `τ≥0`. -/
theorem truncLaws : TruncLaws truncData := truncLaws_of_assoc truncData_assoc

end DGNerve

end
