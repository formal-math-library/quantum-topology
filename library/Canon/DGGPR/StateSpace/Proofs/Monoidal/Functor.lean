import Canon.Lemmas.DGGPR.Bichrome.BlueOperations
import Canon.Lemmas.DGGPR.Bichrome.Vectors
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The state spaces are a symmetric monoidal functor

When the state spaces are a symmetric monoidal functor on the admissible cobordisms with blue graphs
and the vectors of blue fillings span them, they are one on all admissible bichrome cobordisms.

## Main results

* `DGGPR.isBichromeTQFT_of_blue`
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

universe w v u

noncomputable section

namespace DGGPR

open SkeinStructure.GraphBasis GraphCob BichromeCobordism StateSpace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S T : DecoratedSurface C}
  {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {obj : DecoratedSurface C → FGModuleCat.{w} k}
  {map₀ : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {e : ∀ S, StateSpace k θ hF Λ t D δ S ≃ₗ[k] obj S}
  (hmap : ∀ {S T : DecoratedSurface C} {M : DecoratedCobordism S T} (hM : M.IsAdmissible) x,
    (map₀ M hM).hom.hom (e S x) =
      e T (map k θ hF Λ t D δ (ofBlue i M) (isAdmissible_ofBlue_iff.2 hM) x))
  (h : IsAdmissibleTQFT obj map₀ μ u)
  (hspan : ∀ {S : DecoratedSurface C} {N : BichromeCobordism i DecoratedSurface.empty S}
    (hN : N.IsAdmissible), ∃ (c : k) (Q : DecoratedCobordism DecoratedSurface.empty S)
      (hQ : Q.IsAdmissible), vector k θ hF Λ t D δ N hN =
        c • vector k θ hF Λ t D δ (ofBlue i Q) (isAdmissible_ofBlue_iff.2 hQ))

include hmap

/-- The map of a **mapping cylinder** is that of one with a blue graph. -/
theorem exists_map_eq_of_isMappingCylinder (g : SurfaceIso S T) {A : BichromeCobordism i S T}
    (hA : A.IsAdmissible) (hc : A.IsMappingCylinder g.toDiffeomorph) :
    ∃ (B : DecoratedCobordism S T) (hB : B.IsAdmissible), B.IsMappingCylinder g.toDiffeomorph ∧
      FGModuleCat.ofHom ((e T).toLinearMap ∘ₗ map k θ hF Λ t D δ A hA ∘ₗ
        (e S).symm.toLinearMap) = map₀ B hB := by
  obtain ⟨B, hB, hBc, hBh⟩ := exists_hom_eq_ofIso i g
  have hAB : A.hom = (ofBlue i B).hom :=
    (ofIso_eq_homMk (S := blueObj S) (T := blueObj T) g.blue hc).symm.trans hBh.symm
  refine ⟨B, hB, hBc, FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := (e S).surjective x
  rw [hmap, ← map_congr hAB hA]
  exact congrArg (fun y => e T (map k θ hF Λ t D δ A hA y)) ((e S).symm_apply_apply x)

include h

/-- The product of the vectors of blue fillings. -/
theorem exists_mul_vector :
    ∃ c : k, ∀ {S T : DecoratedSurface C} {Q : DecoratedCobordism DecoratedSurface.empty S}
      (hQ : Q.IsAdmissible) {R : DecoratedCobordism DecoratedSurface.empty T} (hR : R.IsAdmissible),
      ∃ (P : BichromeCobordism i DecoratedSurface.empty (S.sum T)) (hP : P.IsAdmissible),
        P.hom = beside (ofBlue i Q).hom (ofBlue i R).hom ≫ (blueSumIso S T).inv ∧
          (μ S T).hom.hom.hom
              (e S (vector k θ hF Λ t D δ (ofBlue i Q) (isAdmissible_ofBlue_iff.2 hQ)) ⊗ₜ[k]
                e T (vector k θ hF Λ t D δ (ofBlue i R) (isAdmissible_ofBlue_iff.2 hR))) =
            c • e _ (vector k θ hF Λ t D δ P hP) := by
  let O : DecoratedSurface C := DecoratedSurface.empty
  obtain ⟨A, hA, -, hAh⟩ := exists_hom_eq_ofIso i (SurfaceIso.refl O)
  obtain ⟨B, hB, hBc, hBh⟩ := exists_hom_eq_ofIso i (SurfaceIso.sumEmpty O).symm
  obtain ⟨B', hB', hBc', -⟩ := exists_hom_eq_ofIso i (SurfaceIso.sumEmpty O)
  let x : obj O := e O (vector k θ hF Λ t D δ (ofBlue i A) (isAdmissible_ofBlue_iff.2 hA))
  let y : obj O := u.hom.hom.hom (1 : k)
  let c : k := u.inv.hom.hom x
  have hx : x = c • y := by
    have h₁ : u.hom.hom.hom (u.inv.hom.hom x) = x :=
      congrArg (fun f : obj O ⟶ obj O => f.hom.hom x) u.inv_hom_id
    rw [← h₁]
    exact (congrArg u.hom.hom.hom (mul_one c).symm).trans (map_smul u.hom.hom.hom c (1 : k))
  have hvec : ∀ {S : DecoratedSurface C} {Q : DecoratedCobordism O S} (hQ : Q.IsAdmissible),
      e S (vector k θ hF Λ t D δ (ofBlue i Q) (isAdmissible_ofBlue_iff.2 hQ)) =
        c • (map₀ Q hQ).hom.hom y := fun {S Q} hQ => by
    rw [← map_smul, ← hx]
    refine ((hmap hQ _).trans (congrArg (e S) (map_vector _ _ _ ?_))).symm
    rw [hAh]
    exact Category.id_comp _
  have hy : (map₀ B hB).hom.hom y = (μ O O).hom.hom.hom (y ⊗ₜ[k] y) := by
    obtain ⟨Z, hZ⟩ := B'.exists_isGluing B
    obtain ⟨I, hI, hIc⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl (O.sum O))
    have hZa := hZ.isAdmissible hB' hB
    have h₁ : map₀ B' hB' ≫ map₀ B hB = 𝟙 _ := by
      rw [← h.map_comp B' B Z hB' hB hZa hZ, ← h.map_id _ I hI hIc]
      refine h.map_congr _ _ _ _ ((cobordismLaws C).cylinder_gluing _ _ _ _ _ _ hBc' hBc hZ ?_)
      rw [SurfaceIso.trans_symm]
      exact hIc
    have h₂ : y = (map₀ B' hB').hom.hom ((μ O O).hom.hom.hom (y ⊗ₜ[k] y)) := by
      refine (one_smul k y).symm.trans ?_
      exact congrArg (fun f => f.hom.hom (y ⊗ₜ[k] (1 : k))) (h.right_unitality O B' hB' hBc')
    conv_lhs => rw [h₂]
    exact congrArg (fun f => f.hom.hom ((μ O O).hom.hom.hom (y ⊗ₜ[k] y))) h₁
  refine ⟨c, fun {S T Q} hQ {R} hR => ?_⟩
  obtain ⟨U, hUa, hU⟩ := Q.exists_isDisjointUnion R
  obtain ⟨P, hP⟩ := B.exists_isGluing U
  have hUa := hUa hQ hR
  have hPa := hP.isAdmissible hB hUa
  refine ⟨ofBlue i P, isAdmissible_ofBlue_iff.2 hPa, ?_, ?_⟩
  · have h₁ : (ofBlue i B).hom ≫ (ofBlue i U).hom = (ofBlue i P).hom := hom_comp hP.blue
    have h₂ := hom_eq_of_isDisjointUnion (M := ofBlue i Q) (M' := ofBlue i R) (X := ofBlue i U)
      hU.blue
    rw [← h₁, h₂, hBh, beside, Category.assoc, blueSumIso, isoMk_hom, ← Category.assoc, ofIso_comp]
  · rw [hvec hQ, hvec hR, hvec hPa, h.map_comp B U P hB hUa hPa hP]
    have h₁ : (μ S T).hom.hom.hom ((map₀ Q hQ).hom.hom y ⊗ₜ[k] (map₀ R hR).hom.hom y) =
        (map₀ U hUa).hom.hom ((map₀ B hB).hom.hom y) :=
      (congrArg (fun f => f.hom.hom (y ⊗ₜ[k] y)) (h.μ_natural Q R U hQ hR hUa hU)).trans
        (congrArg (map₀ U hUa).hom.hom hy.symm)
    rw [TensorProduct.smul_tmul_smul, map_smul, h₁, mul_smul]
    rfl

include hspan

/-- The product of the vectors of two fillings. -/
theorem exists_mul_vector_of_span :
    ∃ c : k, ∀ {S T : DecoratedSurface C} {N : BichromeCobordism i DecoratedSurface.empty S}
      (hN : N.IsAdmissible) {N' : BichromeCobordism i DecoratedSurface.empty T}
      (hN' : N'.IsAdmissible),
      ∃ (P : BichromeCobordism i DecoratedSurface.empty (S.sum T)) (hP : P.IsAdmissible),
        P.hom = beside N.hom N'.hom ≫ (blueSumIso S T).inv ∧
          (μ S T).hom.hom.hom (e S (vector k θ hF Λ t D δ N hN) ⊗ₜ[k]
              e T (vector k θ hF Λ t D δ N' hN')) =
            c • e _ (vector k θ hF Λ t D δ P hP) := by
  obtain ⟨c, hc⟩ := exists_mul_vector hmap h
  refine ⟨c, fun {S T N} hN {N'} hN' => ?_⟩
  obtain ⟨a, Q, hQ, hNQ⟩ := hspan hN
  obtain ⟨a', Q', hQ', hNQ'⟩ := hspan hN'
  obtain ⟨P₀, hP₀, hP₀h, hμ⟩ := hc hQ hQ'
  obtain ⟨W, hW, hWh⟩ := exists_comp_eq_beside_left (S := S) hN'
  obtain ⟨W', hW', hWh'⟩ :=
    exists_comp_eq_beside_right (T := T) (isAdmissible_ofBlue_iff (i := i).2 hQ)
  obtain ⟨P, hP⟩ := N.exists_isGluing W
  obtain ⟨P₁, hP₁⟩ := (ofBlue i Q).exists_isGluing W
  have hPa := hN.of_isGluing hW hP
  have hP₁a := (isAdmissible_ofBlue_iff.2 hQ).of_isGluing hW hP₁
  refine ⟨P, hPa, (hom_comp hP).symm.trans (hWh _), ?_⟩
  have h₁ : vector k θ hF Λ t D δ P hPa = a • vector k θ hF Λ t D δ P₁ hP₁a := by
    rw [← map_vector hW hN hPa (hom_comp hP), hNQ, map_smul, map_vector hW _ hP₁a (hom_comp hP₁)]
  have h₂ : vector k θ hF Λ t D δ P₁ hP₁a = a' • vector k θ hF Λ t D δ P₀ hP₀ := by
    rw [← map_vector hW' hN' hP₁a ((hWh' _).trans ((hWh _).symm.trans (hom_comp hP₁))), hNQ',
      map_smul, map_vector hW' _ hP₀ ((hWh' _).trans hP₀h.symm)]
  rw [h₁, h₂, hNQ, hNQ', map_smul, map_smul, TensorProduct.smul_tmul_smul, map_smul, hμ, map_smul,
    map_smul, smul_smul, smul_smul, smul_smul]
  ring_nf

/-- **The state spaces are a symmetric monoidal functor** on all admissible bichrome cobordisms when
they are one on those with blue graphs and the vectors of blue fillings span. -/
theorem isBichromeTQFT_of_blue :
    IsBichromeTQFT obj (fun {S T} (M : BichromeCobordism i S T) hM => FGModuleCat.ofHom
      ((e T).toLinearMap ∘ₗ map k θ hF Λ t D δ M hM ∘ₗ (e S).symm.toLinearMap)) μ u where
  map_congr M M' hM hM' hd := by rw [map_congr (homMk_congr hd) hM hM']
  map_id S I hI hIc := by
    have hI₁ : I.hom = 𝟙 _ :=
      (ofIso_eq_homMk (S := blueObj S) (T := blueObj S) (.refl _) hIc).symm.trans (ofIso_refl _)
    have hI₂ : map k θ hF Λ t D δ I hI = LinearMap.id := StateSpace.hom_ext fun N hN =>
      map_vector hI hN hN (by rw [hI₁, Category.comp_id])
    rw [hI₂]
    exact FGModuleCat.hom_ext (LinearMap.ext (e S).apply_symm_apply)
  map_comp {S T U} M N X hM hN hX hg := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => congrArg (e U) ?_)
    refine (map_comp (hom_comp hg) hM hN hX _).trans (congrArg (map k θ hF Λ t D δ N hN) ?_)
    exact ((e T).symm_apply_apply _).symm
  μ_natural {S T S' T'} M M' X hM hM' hX hU := by
    obtain ⟨c, hc⟩ := exists_mul_vector_of_span hmap h hspan
    rw [BichromeCobordism.cast_eq_relabel] at hU
    let G {S T : DecoratedSurface C} (M : BichromeCobordism i S T) (hM : M.IsAdmissible) :
        obj S →ₗ[k] obj T :=
      (e T).toLinearMap ∘ₗ map k θ hF Λ t D δ M hM ∘ₗ (e S).symm.toLinearMap
    have hG : ∀ {S T : DecoratedSurface C} {M : BichromeCobordism i S T} (hM : M.IsAdmissible) x,
        G M hM (e S x) = e T (map k θ hF Λ t D δ M hM x) := fun {S T M} hM x =>
      congrArg (fun y => e T (map k θ hF Λ t D δ M hM y)) ((e S).symm_apply_apply x)
    refine FGModuleCat.hom_ext (TensorProduct.ext ?_)
    have key : ∀ {f g : obj S →ₗ[k] obj S' →ₗ[k] obj (T.sum T')},
        (∀ N hN N' hN', f (e S (vector k θ hF Λ t D δ N hN)) (e S' (vector k θ hF Λ t D δ N' hN')) =
          g (e S (vector k θ hF Λ t D δ N hN)) (e S' (vector k θ hF Λ t D δ N' hN'))) → f = g :=
      fun {f g} hfg => by
        have h₁ : f.compl₁₂ (e S).toLinearMap (e S').toLinearMap =
            g.compl₁₂ (e S).toLinearMap (e S').toLinearMap :=
          StateSpace.hom_ext fun N hN => StateSpace.hom_ext fun N' hN' => hfg N hN N' hN'
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        obtain ⟨x, rfl⟩ := (e S).surjective x
        obtain ⟨y, rfl⟩ := (e S').surjective y
        exact LinearMap.congr_fun (LinearMap.congr_fun h₁ x) y
    refine key fun N hN N' hN' => ?_
    show (μ T T').hom.hom.hom (G M hM (e S _) ⊗ₜ[k] G M' hM' (e S' _)) =
      G X hX ((μ S S').hom.hom.hom (e S _ ⊗ₜ[k] e S' _))
    obtain ⟨P, hP, hPh, hμ⟩ := hc hN hN'
    obtain ⟨NM, hNM⟩ := N.exists_isGluing M
    obtain ⟨NM', hNM'⟩ := N'.exists_isGluing M'
    have hNMa := hN.of_isGluing hM hNM
    have hNMa' := hN'.of_isGluing hM' hNM'
    obtain ⟨Q, hQ, hQh, hμ'⟩ := hc hNMa hNMa'
    rw [hμ, hG, hG, map_vector hM hN hNMa (hom_comp hNM), map_vector hM' hN' hNMa' (hom_comp hNM'),
      hμ', map_smul, hG, map_vector hX hP hQ]
    rw [hPh, hQh, hom_eq_of_isDisjointUnion hU, ← hom_comp hNM, ← hom_comp hNM', ← beside_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  associativity S T U A hA hc := by
    obtain ⟨B, hB, hBc, e₁⟩ :=
      exists_map_eq_of_isMappingCylinder hmap (SurfaceIso.sumAssoc S T U) hA hc
    rw [e₁, h.associativity S T U B hB hBc]
  left_unitality S A hA hc := by
    obtain ⟨B, hB, hBc, e₁⟩ := exists_map_eq_of_isMappingCylinder hmap (SurfaceIso.emptySum S) hA hc
    rw [e₁, h.left_unitality S B hB hBc]
  right_unitality S A hA hc := by
    obtain ⟨B, hB, hBc, e₁⟩ := exists_map_eq_of_isMappingCylinder hmap (SurfaceIso.sumEmpty S) hA hc
    rw [e₁, h.right_unitality S B hB hBc]
  braided S T A hA hc := by
    obtain ⟨B, hB, hBc, e₁⟩ :=
      exists_map_eq_of_isMappingCylinder hmap (SurfaceIso.sumComm S T) hA hc
    rw [e₁, h.braided S T B hB hBc]

end DGGPR

end
