import Canon.AlgebraicGeometry.Morphisms.Etale
import Canon.AlgebraicGeometry.Morphisms.Normalization

universe u

open CategoryTheory Limits Opposite TensorProduct AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

section NormalizationIn

variable (X : Scheme.{u}) [IsIntegral X]

/-- The normalization of `X` in the zero algebra is the empty scheme (no point of `Spec 0` to
be dense in it). Checks `nt-con-normalization`. -/
theorem normalizationIn_punit_isEmpty : IsEmpty (X.normalizationInAlgebra PUnit.{u + 1}).left := by
  have hd := (X.fromSpecOverFunctionField PUnit.{u + 1}).toNormalization.denseRange
  have : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{u + 1}))
  exact not_nonempty_iff.mp fun h => (hd.nonempty_iff.mpr h).elim isEmptyElim

variable (L : Type u) [CommRing L] [Algebra X.functionField L]

/-- Milne's gluing description: over an affine open `U = Spec A` of `X`, the sections of the
normalization of `X` in `L` are the integral closure of `A` in `Γ(Spec L, U)` (which is `L` for
`U` nonempty). Checks `nt-con-normalization`. -/
theorem normalizationIn_sections_affine {U : X.Opens} (hU : IsAffineOpen U) :
    letI := ((X.fromSpecOverFunctionField L).app U).hom.toAlgebra
    Nonempty (Γ((X.normalizationInAlgebra L).left, (X.normalizationInAlgebra L).hom ⁻¹ᵁ U) ≅
      CommRingCat.of
        (integralClosure Γ(X, U) Γ(Spec (.of L), X.fromSpecOverFunctionField L ⁻¹ᵁ U))) :=
  ⟨(X.fromSpecOverFunctionField L).normalizationObjIso hU⟩

/-- The morphism `ν` from the normalization of `X` in `L` to `X` is integral.
Checks `nt-con-normalization`. -/
theorem normalizationIn_hom_isIntegralHom : IsIntegralHom (X.normalizationInAlgebra L).hom :=
  inferInstanceAs (IsIntegralHom (X.fromSpecOverFunctionField L).fromNormalization)

/-- Agreement with the library's earlier declaration: for a field `K'` over `K(X)`, the morphism
`ν` of the normalization of `X` in `K'` is `Scheme.normalizationIn` of
`Canon.AlgebraicGeometry.Morphisms.Etale`. Checks `nt-con-normalization`. -/
theorem normalizationInAlgebra_hom_eq_normalizationIn (K' : Type u) [Field K']
    [Algebra X.functionField K'] : (X.normalizationInAlgebra K').hom = X.normalizationIn K' :=
  rfl

end NormalizationIn

section IntRat

/-- `ℚ` is an algebra over the function field of `Spec ℤ` (the fraction field of `ℤ`), so the
example below is not vacuous. -/
theorem nonempty_algebra_functionField_int_rat :
    Nonempty (Algebra (Spec (.of ℤ)).functionField ℚ) :=
  ⟨(@IsFractionRing.lift (CommRingCat.of ℤ) _ (Spec (.of ℤ)).functionField _ ℚ _
    (instAlgebraCarrierFunctionFieldSpec _) (functionField_isFractionRing_of_affine _)
    (Int.castRingHom ℚ) Int.cast_injective).toAlgebra⟩

/-- Every element of `Γ(Spec ℤ, ⊤)` is an integer. -/
theorem intCast_surjective_Γ_spec_int :
    Function.Surjective (Int.cast : ℤ → Γ(Spec (.of ℤ), ⊤)) := fun y => by
  refine ⟨(ΓSpecIso (.of ℤ)).hom.hom y, ?_⟩
  rw [← map_intCast (ΓSpecIso (.of ℤ)).inv.hom, Int.cast_id, ← CommRingCat.comp_apply,
    Iso.hom_inv_id]
  rfl

variable [Algebra (Spec (.of ℤ)).functionField ℚ]

/-- The integral closure of `Γ(Spec ℤ, ⊤) = ℤ` in `Γ(Spec ℚ, ⊤) = ℚ` is `ℤ`. -/
theorem integralClosure_int_rat_eq_bot :
    letI := (((Spec (.of ℤ)).fromSpecOverFunctionField ℚ).app ⊤).hom.toAlgebra
    integralClosure Γ(Spec (.of ℤ), ⊤)
      Γ(Spec (.of ℚ), (Spec (.of ℤ)).fromSpecOverFunctionField ℚ ⁻¹ᵁ ⊤) = ⊥ := by
  let := (((Spec (.of ℤ)).fromSpecOverFunctionField ℚ).app ⊤).hom.toAlgebra
  have : Algebra.IsIntegral ℤ Γ(Spec (.of ℤ), ⊤) :=
    Algebra.IsIntegral.of_surjective (Algebra.ofId ℤ _) intCast_surjective_Γ_spec_int
  refine eq_bot_iff.mpr fun x hx => ?_
  have hx' : _root_.IsIntegral ℤ x := isIntegral_trans x hx
  let e := (ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (map_isIntegral_int e hx')
  rw [Algebra.mem_bot]
  refine ⟨(n : Γ(Spec (.of ℤ), ⊤)), ?_⟩
  rw [map_intCast]
  refine e.injective (a₁ := (n : Γ(Spec (.of ℚ), ⊤))) ?_
  rw [map_intCast, ← hn]
  rfl

/-- Test (Milne's example): the normalization of `Spec ℤ` in `ℚ` has ring of sections `ℤ`,
the integral closure of `ℤ` in `ℚ` (so it is `Spec ℤ` again). Checks `nt-con-normalization`. -/
theorem normalizationInAlgebra_int_rat_sections :
    Nonempty (Γ(((Spec (.of ℤ)).normalizationInAlgebra ℚ).left,
      ((Spec (.of ℤ)).normalizationInAlgebra ℚ).hom ⁻¹ᵁ ⊤) ≃+* ℤ) := by
  let := (((Spec (.of ℤ)).fromSpecOverFunctionField ℚ).app ⊤).hom.toAlgebra
  have hinj : Function.Injective (algebraMap Γ(Spec (.of ℤ), ⊤)
      Γ(Spec (.of ℚ), (Spec (.of ℤ)).fromSpecOverFunctionField ℚ ⁻¹ᵁ ⊤)) := by
    intro a b hab
    obtain ⟨m, rfl⟩ := intCast_surjective_Γ_spec_int a
    obtain ⟨n, rfl⟩ := intCast_surjective_Γ_spec_int b
    rw [map_intCast, map_intCast] at hab
    have h := congrArg (ΓSpecIso (.of ℚ)).hom.hom
      (show ((m : Γ(Spec (.of ℚ), ⊤))) = n from hab)
    rw [map_intCast, map_intCast] at h
    rw [Int.cast_injective h]
  exact ⟨((Spec (.of ℤ)).fromSpecOverFunctionField ℚ).normalizationObjIso
    (isAffineOpen_top _) |>.commRingCatIsoToRingEquiv
    |>.trans (Subalgebra.equivOfEq _ _ integralClosure_int_rat_eq_bot).toRingEquiv
    |>.trans (Algebra.botEquivOfInjective hinj).toRingEquiv
    |>.trans (ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv⟩

end IntRat

/-- The generic norm along a ring isomorphism `φ : A ≅ B` is the identity: `N(φ(x)) = x` (rank
one). Checks `nt-con-norm-map-for-the-multiplicative-group-sheaf`. -/
theorem _root_.RingHom.genericNorm_apply_of_bijective {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] (φ : A →+* B) (hφ : Function.Bijective φ) (x : A) :
    φ.genericNorm (φ x) = algebraMap A (FractionRing A) x := by
  let := φ.toAlgebra
  have hx : (1 : FractionRing A) ⊗ₜ[A] φ x =
      algebraMap (FractionRing A) (FractionRing A ⊗[A] B) (algebraMap A (FractionRing A) x) := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
    rfl
  let e : A ≃ₗ[A] B := (AlgEquiv.ofBijective (Algebra.ofId A B) hφ).toLinearEquiv
  have : Module.Free A B := Module.Free.of_equiv e
  rw [RingHom.genericNorm, hx, Algebra.norm_algebraMap, Module.finrank_baseChange,
    ← e.finrank_eq, Module.finrank_self, pow_one]

section UnitsNorm

variable (K : Type u) [Field K]

/-- The étale `Spec K`-scheme `Spec K` (the identity).
Catalogue: nt-con-norm-map-for-the-multiplicative-group-sheaf. -/
noncomputable abbrev specSelf : (Spec (.of K)).Etale := Etale.mk (𝟙 (Spec (.of K)))

/-- Rank one: for `ν = 𝟙_{Spec K}`, any norm map `ν_* G_m → G_m` sends (the image of) a unit
`a ∈ K^×` over `Spec K ×_{Spec K} Spec K` to `a` over `Spec K`: `N_{K/K}(a) = a`.
Checks `nt-con-norm-map-for-the-multiplicative-group-sheaf`. -/
theorem Hom.UnitsNorm.hom_app_specSelf (N : Hom.UnitsNorm (𝟙 (Spec (.of K)))) (a : Kˣ) :
    (Additive.toMul ((N.hom.app (op (specSelf K))).hom (Additive.ofMul
      (Units.map ((pullback.fst (specSelf K).hom (𝟙 (Spec (.of K)))).appTop.hom.comp
        (ΓSpecIso (.of K)).inv.hom).toMonoidHom a))) : Γ((specSelf K).left, ⊤)ˣ) =
      Units.map (ΓSpecIso (.of K)).inv.hom.toMonoidHom a := by
  have : IsAffine (specSelf K).left := inferInstanceAs (IsAffine (Spec (.of K)))
  have : IsDomain Γ((specSelf K).left, ⊤) := inferInstanceAs (IsDomain Γ(Spec (.of K), ⊤))
  apply Units.ext
  apply IsFractionRing.injective Γ((specSelf K).left, ⊤) (FractionRing Γ((specSelf K).left, ⊤))
  refine (N.algebraMap_hom_app (specSelf K) _).trans ?_
  have hiso : IsIso (pullback.fst (specSelf K).hom (𝟙 (Spec (.of K)))) :=
    @pullback_fst_iso_of_right_iso _ _ _ _ _ (specSelf K).hom (𝟙 (Spec (.of K))) (IsIso.id _)
  have : IsIso (pullback.fst (specSelf K).hom (𝟙 (Spec (.of K)))).appTop :=
    inferInstanceAs (IsIso ((pullback.fst (specSelf K).hom (𝟙 (Spec (.of K)))).app ⊤))
  have hψ : Function.Bijective (pullback.fst (specSelf K).hom (𝟙 (Spec (.of K)))).appTop.hom :=
    ConcreteCategory.bijective_of_isIso (pullback.fst (specSelf K).hom (𝟙 (Spec (.of K)))).appTop
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  exact RingHom.genericNorm_apply_of_bijective (A := Γ((specSelf K).left, ⊤))
    (B := Γ(pullback (specSelf K).hom (𝟙 (Spec (.of K))), ⊤)) _ hψ
    ((ΓSpecIso (.of K)).inv.hom a)

/-- The zero morphism `ν_* G_m → G_m` (every unit to `1`) is not a norm map for
`ν = 𝟙_{Spec ℚ}`: it would send `2` to `1`. Checks
`nt-con-norm-map-for-the-multiplicative-group-sheaf`. -/
theorem Hom.UnitsNorm.hom_ne_zero (N : Hom.UnitsNorm (𝟙 (Spec (.of ℚ)))) : N.hom ≠ 0 := by
  intro h0
  have h := N.hom_app_specSelf ℚ (Units.mk0 2 two_ne_zero)
  have hz : (N.hom.app (op (specSelf ℚ))).hom = 0 := by rw [h0]; rfl
  rw [hz] at h
  replace h : (1 : Γ((specSelf ℚ).left, ⊤)ˣ) =
      Units.map (ΓSpecIso (.of ℚ)).inv.hom.toMonoidHom (Units.mk0 2 two_ne_zero) := h
  have hinj : Function.Injective (ΓSpecIso (.of ℚ)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of ℚ)).inv).1
  have h3 : (ΓSpecIso (.of ℚ)).inv.hom 1 = (ΓSpecIso (.of ℚ)).inv.hom 2 := by
    rw [map_one]
    have h4 := congrArg Units.val h
    simp only [Units.val_one, RingHom.toMonoidHom_eq_coe, Units.coe_map, Units.val_mk0,
      MonoidHom.coe_coe] at h4
    exact h4
  exact absurd (hinj h3) (by norm_num)

end UnitsNorm

namespace Hom.UnitsNorm

/-- The multiplicative group of global sections, `X ↦ Γ(X, O_X)^×` written additively, as a
presheaf on all schemes (a helper; `etaleUnits` is its restriction to the étale site). -/
noncomputable abbrev unitsΓ : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

section Sections

variable {U U' : Scheme.{u}} (ν : U' ⟶ U) (ι : U ⟶ U') (hι : ι ≫ ν = 𝟙 U)

/-- For a section `ι` of `ν` and `a : X ⟶ U`, the section `x ↦ (x, ι(a(x)))` of
`X ×_U U' → X`. -/
noncomputable def pullbackSection {X : Scheme.{u}} (a : X ⟶ U) : X ⟶ pullback a ν :=
  pullback.lift (𝟙 X) (a ≫ ι) (by rw [Category.assoc, hι, Category.comp_id, Category.id_comp])

/-- The section `X → X ×_U U'` given by `ι` is a section of the first projection. -/
@[reassoc (attr := simp)]
theorem pullbackSection_fst {X : Scheme.{u}} (a : X ⟶ U) :
    pullbackSection ν ι hι a ≫ pullback.fst a ν = 𝟙 X :=
  pullback.lift_fst _ _ _

/-- The section `X → X ×_U U'` given by `ι`, followed by the second projection, is `a ≫ ι`. -/
@[reassoc (attr := simp)]
theorem pullbackSection_snd {X : Scheme.{u}} (a : X ⟶ U) :
    pullbackSection ν ι hι a ≫ pullback.snd a ν = a ≫ ι :=
  pullback.lift_snd _ _ _

/-- The sections given by `ι` are natural in the base `a : X ⟶ U`: for `g : X ⟶ Y` over `U`,
they commute with the induced map `X ×_U U' → Y ×_U U'`. -/
theorem pullbackSection_naturality {X Y : Scheme.{u}} (a : X ⟶ U) (b : Y ⟶ U) (g : X ⟶ Y)
    (hg : g ≫ b = a) :
    pullbackSection ν ι hι a ≫
        pullback.lift (pullback.fst a ν ≫ g) (pullback.snd a ν)
          (by rw [Category.assoc, hg, pullback.condition]) =
      g ≫ pullbackSection ν ι hι b := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullbackSection_fst_assoc, Category.assoc,
      pullbackSection_fst, Category.comp_id]
  · simp only [Category.assoc, pullback.lift_snd, pullbackSection_snd]
    rw [← Category.assoc, hg]

/-- The sections `V → V ×_U U'` given by `ι`, as a natural transformation of functors
`U_et ⥤ Sch`. -/
noncomputable def baseChangeSection :
    Etale.forget U ⋙ Over.forget U ⟶
      ν.etaleBaseChange ⋙ Etale.forget U' ⋙ Over.forget U' where
  app V := pullbackSection ν ι hι V.hom
  naturality V W f :=
    (pullbackSection_naturality ν ι hι V.hom W.hom ((Etale.forget U ⋙ Over.forget U).map f)
      (Over.w ((Etale.forget U).map f))).symm

/-- Pullback of units along the sections `V → V ×_U U'` given by `ι`: a morphism
`ν_* G_{m,U'} → G_{m,U}`. -/
noncomputable def unitsPullbackSection :
    (ν.etaleDirectImage AddCommGrpCat.{u}).obj U'.etaleUnits ⟶ U.etaleUnits :=
  Functor.whiskerRight (NatTrans.op (baseChangeSection ν ι hι)) unitsΓ

/-- On sections over `V`, `unitsPullbackSection` pulls a unit `s` of `Γ(V ×_U U')` back along
the section `V → V ×_U U'` given by `ι`. -/
theorem unitsPullbackSection_app (V : U.Etale) (s : Γ(pullback V.hom ν, ⊤)ˣ) :
    ((Additive.toMul (((unitsPullbackSection ν ι hι).app (op V)).hom (Additive.ofMul s)) :
        Γ(V.left, ⊤)ˣ) : Γ(V.left, ⊤)) =
      (pullbackSection ν ι hι V.hom).appTop.hom (s : Γ(pullback V.hom ν, ⊤)) :=
  rfl

/-- Pulling a global section of `X` back to `X ×_U U'` and then along the section given by `ι`
returns it. -/
theorem pullbackSection_appTop_fst {X : Scheme.{u}} (a : X ⟶ U) (x : Γ(X, ⊤)) :
    (pullbackSection ν ι hι a).appTop.hom ((pullback.fst a ν).appTop.hom x) = x := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullbackSection_fst]
  simp only [id_app, CommRingCat.hom_id, RingHom.id_apply]

end Sections

section OfIsIso

variable {U U' : Scheme.{u}} (ν : U' ⟶ U) [IsIso ν]

/-- Milne's norm map along an isomorphism `ν : U' ⟶ U` (rank one, `Nm_{K/K} = id`): pullback of
units along the section `V → V ×_U U'`; the law is `genericNorm_apply_of_bijective`. -/
noncomputable def ofIsIso : Hom.UnitsNorm ν where
  hom := unitsPullbackSection ν (inv ν) (IsIso.inv_hom_id ν)
  algebraMap_hom_app V _ _ s := by
    have : IsIso (pullback.fst V.hom ν).appTop :=
      inferInstanceAs (IsIso ((pullback.fst V.hom ν).app ⊤))
    have hψ : Function.Bijective (pullback.fst V.hom ν).appTop.hom :=
      ConcreteCategory.bijective_of_isIso (pullback.fst V.hom ν).appTop
    obtain ⟨y, hy⟩ := hψ.2 (s : Γ(pullback V.hom ν, ⊤))
    rw [unitsPullbackSection_app, ← hy, pullbackSection_appTop_fst]
    exact (RingHom.genericNorm_apply_of_bijective (A := Γ(V.left, ⊤))
      (B := Γ(pullback V.hom ν, ⊤)) _ hψ y).symm

/-- Milne's norm map `ν_* G_m → G_m` for the trivial extension `ℚ / ℚ`, i.e. along
`ν = 𝟙_{Spec ℚ}`: `Nm_{ℚ/ℚ}(a) = a` on units.
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181. -/
noncomputable def specRatId : Hom.UnitsNorm (𝟙 (Spec (.of ℚ))) :=
  ofIsIso (𝟙 (Spec (.of ℚ)))

end OfIsIso

section Split

/-- The norm from `F × F` down to `F` is the product of the coordinates. -/
theorem norm_prod_self (F : Type*) [Field F] (x y : F) :
    Algebra.norm F ((x, y) : F × F) = x * y := by
  have h : Algebra.lmul F (F × F) (x, y) =
      (Algebra.lmul F F x).prodMap (Algebra.lmul F F y) := by
    ext <;> simp only [Algebra.coe_lmul_eq_mul, LinearMap.coe_comp, LinearMap.coe_inl,
      LinearMap.coe_inr, Function.comp_apply, LinearMap.mul_apply_apply, Prod.mk_mul_mk, mul_one,
      mul_zero, LinearMap.prodMap_apply]
  rw [Algebra.norm_apply, h, LinearMap.det_prodMap, ← Algebra.norm_apply, ← Algebra.norm_apply,
    Algebra.norm_self]
  rfl

variable (U : Scheme.{u})

/-- The split double cover `U ⨿ U → U`, the fold map. -/
noncomputable abbrev fold : U ⨿ U ⟶ U := coprod.desc (𝟙 U) (𝟙 U)

/-- The first summand `U → U ⨿ U` is a section of the fold map. -/
theorem inl_fold : coprod.inl ≫ fold U = 𝟙 U := coprod.inl_desc _ _

/-- The second summand `U → U ⨿ U` is a section of the fold map. -/
theorem inr_fold : coprod.inr ≫ fold U = 𝟙 U := coprod.inr_desc _ _

variable {U}

/-- The first sheet `V → V ×_U (U ⨿ U)`. -/
noncomputable abbrev sheet₁ {X : Scheme.{u}} (a : X ⟶ U) : X ⟶ pullback a (fold U) :=
  pullbackSection (fold U) coprod.inl (inl_fold U) a

/-- The second sheet `V → V ×_U (U ⨿ U)`. -/
noncomputable abbrev sheet₂ {X : Scheme.{u}} (a : X ⟶ U) : X ⟶ pullback a (fold U) :=
  pullbackSection (fold U) coprod.inr (inr_fold U) a

/-- A sheet `X → X ×_U (U ⨿ U)` is the pullback of the corresponding summand. -/
theorem sheet_isPullback (ι : U ⟶ U ⨿ U) (hι : ι ≫ fold U = 𝟙 U) {X : Scheme.{u}}
    (a : X ⟶ U) : IsPullback (pullbackSection (fold U) ι hι a) a (pullback.snd a (fold U)) ι :=
  IsPullback.of_right (by rw [pullbackSection_fst, hι]; exact IsPullback.id_horiz a)
    (pullbackSection_snd (fold U) ι hι a) (IsPullback.of_hasPullback a (fold U))

/-- The two sheets exhibit `X ×_U (U ⨿ U)` as `X ⨿ X`. -/
noncomputable def sheetsIsColimit {X : Scheme.{u}} (a : X ⟶ U) :
    IsColimit (BinaryCofan.mk (sheet₁ a) (sheet₂ a)) :=
  have hVK : IsVanKampenColimit (BinaryCofan.mk (coprod.inl : U ⟶ U ⨿ U) coprod.inr) :=
    FinitaryExtensive.van_kampen' _ (coprodIsCoprod U U)
  Nonempty.some (((BinaryCofan.isVanKampen_iff _).mp hVK (BinaryCofan.mk (sheet₁ a)
    (sheet₂ a)) a a (pullback.snd a (fold U))
    (pullbackSection_snd (fold U) coprod.inl (inl_fold U) a).symm
    (pullbackSection_snd (fold U) coprod.inr (inr_fold U) a).symm).mpr
    ⟨sheet_isPullback coprod.inl (inl_fold U) a, sheet_isPullback coprod.inr (inr_fold U) a⟩)

/-- The sections of `X ⨿ Y` are the pairs of sections. -/
theorem coprod_appTop_bijective (X Y : Scheme.{u}) :
    Function.Bijective fun c : Γ(X ⨿ Y, ⊤) =>
      (((coprod.inl : X ⟶ X ⨿ Y).appTop.hom c, (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom c) :
        Γ(X, ⊤) × Γ(Y, ⊤)) := by
  let P₁ := Γ(X, (coprod.inl : X ⟶ X ⨿ Y) ⁻¹ᵁ ⊤)
  let P₂ := Γ(Y, (coprod.inr : Y ⟶ X ⨿ Y) ⁻¹ᵁ ⊤)
  let L : P₁ ⨯ P₂ ≅ CommRingCat.of (P₁ × P₂) :=
    (limit.isLimit _).conePointUniqueUpToIso (CommRingCat.prodFanIsLimit P₁ P₂)
  let q := coprodPresheafObjIso (X := X) (Y := Y) ⊤ ≪≫ L
  have hq : Function.Bijective q.hom.hom := ConcreteCategory.bijective_of_isIso q.hom
  have hL₁ : L.hom ≫ (CommRingCat.prodFan P₁ P₂).fst = prod.fst :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.left)
  have hL₂ : L.hom ≫ (CommRingCat.prodFan P₁ P₂).snd = prod.snd :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.right)
  have hf : (coprodPresheafObjIso (X := X) (Y := Y) ⊤).hom ≫ L.hom ≫
      (CommRingCat.prodFan P₁ P₂).fst = (coprod.inl : X ⟶ X ⨿ Y).app ⊤ := by
    rw [hL₁]
    exact coprodPresheafObjIso_hom_fst ⊤
  have hs : (coprodPresheafObjIso (X := X) (Y := Y) ⊤).hom ≫ L.hom ≫
      (CommRingCat.prodFan P₁ P₂).snd = (coprod.inr : Y ⟶ X ⨿ Y).app ⊤ := by
    rw [hL₂]
    exact coprodPresheafObjIso_hom_snd ⊤
  have hfun : (fun c : Γ(X ⨿ Y, ⊤) =>
      (((coprod.inl : X ⟶ X ⨿ Y).appTop.hom c, (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom c) :
        Γ(X, ⊤) × Γ(Y, ⊤))) = q.hom.hom := by
    funext c
    exact Prod.ext (congrArg (fun g => g.hom c) hf).symm (congrArg (fun g => g.hom c) hs).symm
  rw [hfun]
  exact hq

/-- The sections of `X ×_U (U ⨿ U)` are the pairs of their restrictions to the two sheets. -/
theorem sheets_appTop_bijective {X : Scheme.{u}} (a : X ⟶ U) :
    Function.Bijective fun b : Γ(pullback a (fold U), ⊤) =>
      (((sheet₁ a).appTop.hom b, (sheet₂ a).appTop.hom b) : Γ(X, ⊤) × Γ(X, ⊤)) := by
  let I : X ⨿ X ≅ pullback a (fold U) :=
    (coprodIsCoprod X X).coconePointUniqueUpToIso (sheetsIsColimit a)
  have h₁ : (coprod.inl : X ⟶ X ⨿ X) ≫ I.hom = sheet₁ a :=
    (coprodIsCoprod X X).comp_coconePointUniqueUpToIso_hom (sheetsIsColimit a)
      ⟨WalkingPair.left⟩
  have h₂ : (coprod.inr : X ⟶ X ⨿ X) ≫ I.hom = sheet₂ a :=
    (coprodIsCoprod X X).comp_coconePointUniqueUpToIso_hom (sheetsIsColimit a)
      ⟨WalkingPair.right⟩
  have : IsIso I.hom.appTop := inferInstanceAs (IsIso (I.hom.app ⊤))
  have hI : Function.Bijective I.hom.appTop.hom :=
    ConcreteCategory.bijective_of_isIso I.hom.appTop
  have hfun : (fun b : Γ(pullback a (fold U), ⊤) =>
      (((sheet₁ a).appTop.hom b, (sheet₂ a).appTop.hom b) : Γ(X, ⊤) × Γ(X, ⊤))) =
      (fun c : Γ(X ⨿ X, ⊤) =>
        (((coprod.inl : X ⟶ X ⨿ X).appTop.hom c, (coprod.inr : X ⟶ X ⨿ X).appTop.hom c) :
          Γ(X, ⊤) × Γ(X, ⊤))) ∘ I.hom.appTop.hom := by
    funext b
    rw [← h₁, ← h₂, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    rfl
  rw [hfun]
  exact (coprod_appTop_bijective X X).comp hI

/-- The generic norm of `b` along `φ : A → B`, when `b ↦ (f b, g b)` identifies `B` with
`A × A` as `A`-algebras, is `f b · g b` (rank two: the norm from `F × F` to `F`; the trace would
give `f b + g b`). Checks `nt-con-norm-map-for-the-multiplicative-group-sheaf`. -/
theorem genericNorm_of_bijective_prod {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B) (f g : B →+* A) (hf : ∀ x, f (φ x) = x) (hg : ∀ x, g (φ x) = x)
    (hbij : Function.Bijective fun b => ((f b, g b) : A × A)) (b : B) :
    φ.genericNorm b = algebraMap A (FractionRing A) (f b * g b) := by
  let _ : Algebra A B := φ.toAlgebra
  let F := FractionRing A
  let ψ : B →ₐ[A] A × A :=
    { toRingHom := f.prod g
      commutes' := fun x => by
        change ((f (φ x), g (φ x)) : A × A) = (x, x)
        rw [hf, hg] }
  let e : B ≃ₐ[A] A × A := AlgEquiv.ofBijective ψ hbij
  let E : F ⊗[A] B ≃ₐ[F] F × F :=
    (Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      ((Algebra.TensorProduct.prodRight A F F A A).trans
        (AlgEquiv.prodCongr (Algebra.TensorProduct.rid A F F)
          (Algebra.TensorProduct.rid A F F)))
  have hE : E ((1 : F) ⊗ₜ[A] b) = (algebraMap A F (f b), algebraMap A F (g b)) := by
    simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.prodRight_tmul, AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply,
      EquivLike.coe_coe, Prod.map_apply, Algebra.TensorProduct.rid_tmul,
      Algebra.algebraMap_eq_smul_one, Prod.mk.injEq, E, e, ψ]
    exact ⟨rfl, rfl⟩
  rw [RingHom.genericNorm, ← Algebra.norm_eq_of_algEquiv E, hE, norm_prod_self, map_mul]

/-- Rank two, where norm and trace differ: the generic norm of `(2, 3)` along the diagonal
`ℤ → ℤ × ℤ` is `2 · 3 = 6` (the trace would give `5`). Checks
`nt-con-norm-map-for-the-multiplicative-group-sheaf`. -/
theorem _root_.RingHom.genericNorm_int_prod_two_three :
    ((RingHom.id ℤ).prod (RingHom.id ℤ)).genericNorm ((2, 3) : ℤ × ℤ) = 6 := by
  rw [genericNorm_of_bijective_prod _ (RingHom.fst ℤ ℤ) (RingHom.snd ℤ ℤ) (fun _ => rfl)
    (fun _ => rfl) Function.bijective_id]
  norm_num

/-- The morphism `ν_* G_m → G_m` for the split double cover: the product of the pullbacks of
units along the two sheets. -/
noncomputable def splitHom :
    ((fold U).etaleDirectImage AddCommGrpCat.{u}).obj (U ⨿ U).etaleUnits ⟶ U.etaleUnits :=
  unitsPullbackSection (fold U) coprod.inl (inl_fold U) +
    unitsPullbackSection (fold U) coprod.inr (inr_fold U)

/-- On sections over `V`, `splitHom` sends a unit `s` of `Γ(V ×_U (U ⨿ U))` to the product of its
restrictions to the two sheets. -/
theorem splitHom_app (V : U.Etale) (s : Γ(pullback V.hom (fold U), ⊤)ˣ) :
    ((Additive.toMul ((splitHom.app (op V)).hom (Additive.ofMul s)) :
        Γ(V.left, ⊤)ˣ) : Γ(V.left, ⊤)) =
      (sheet₁ V.hom).appTop.hom (s : Γ(pullback V.hom (fold U), ⊤)) *
        (sheet₂ V.hom).appTop.hom (s : Γ(pullback V.hom (fold U), ⊤)) :=
  rfl

/-- Milne's norm map for the split double cover `ν : U ⨿ U → U` (the normalization of `U` in
`K × K`): `Nm(s) = s₁ · s₂`, the product of the restrictions of `s` to the two sheets of
`V ×_U (U ⨿ U) = V ⨿ V`. -/
noncomputable def split : Hom.UnitsNorm (fold U) where
  hom := splitHom
  algebraMap_hom_app V _ _ s := by
    rw [splitHom_app]
    exact (genericNorm_of_bijective_prod (A := Γ(V.left, ⊤))
      (B := Γ(pullback V.hom (fold U), ⊤)) _ (sheet₁ V.hom).appTop.hom
      (sheet₂ V.hom).appTop.hom (pullbackSection_appTop_fst _ _ _ V.hom)
      (pullbackSection_appTop_fst _ _ _ V.hom) (sheets_appTop_bijective V.hom) _).symm

/-- Rank two at the split double cover: for every norm map `N` of `ν : U ⨿ U → U`, pullback then
norm is squaring, `Nm(ν^* a) = a ^ 2`, at every affine `V` étale over `U` with `Γ(V)` a domain
(`[K' : K] = 2`; the trace would give `2a`). Proved from the law `algebraMap_hom_app`. Checks
`nt-con-norm-map-for-the-multiplicative-group-sheaf`. -/
theorem split_hom_app_pullback (N : Hom.UnitsNorm (fold U)) (V : U.Etale) [IsAffine V.left]
    [IsDomain Γ(V.left, ⊤)] (a : Γ(V.left, ⊤)ˣ) :
    (Additive.toMul ((N.hom.app (op V)).hom
      (Additive.ofMul (Units.map (pullback.fst V.hom (fold U)).appTop.hom.toMonoidHom a))) :
        Γ(V.left, ⊤)ˣ) = a ^ 2 := by
  apply Units.ext
  apply IsFractionRing.injective Γ(V.left, ⊤) (FractionRing Γ(V.left, ⊤))
  refine (N.algebraMap_hom_app V _).trans ?_
  refine (genericNorm_of_bijective_prod (A := Γ(V.left, ⊤))
    (B := Γ(pullback V.hom (fold U), ⊤)) _ (sheet₁ V.hom).appTop.hom
    (sheet₂ V.hom).appTop.hom (pullbackSection_appTop_fst _ _ _ V.hom)
    (pullbackSection_appTop_fst _ _ _ V.hom) (sheets_appTop_bijective V.hom) _).trans ?_
  congr 1
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, pow_two]
  exact congrArg₂ (· * ·)
    (pullbackSection_appTop_fst _ coprod.inl (inl_fold U) V.hom _)
    (pullbackSection_appTop_fst _ coprod.inr (inr_fold U) V.hom _)

/-- Milne's norm map `ν_* G_m → G_m` for the split double cover
`ν : Spec ℚ ⨿ Spec ℚ → Spec ℚ`, the normalization of `Spec ℚ` in the étale algebra `ℚ × ℚ`
(Galois with group `ℤ/2`): on `V` étale over `Spec ℚ`, `Nm(s) = s₁ · s₂` on the two sheets of
`V ×_{Spec ℚ} (Spec ℚ ⨿ Spec ℚ) = V ⨿ V`, the norm `N_{(F × F)/F}` at the generic point.
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181.
Catalogue: nt-con-norm-map-for-the-multiplicative-group-sheaf. -/
noncomputable def specRatSplit :
    Hom.UnitsNorm (coprod.desc (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ)))) :=
  split

end Split

end Hom.UnitsNorm

end AlgebraicGeometry.Scheme
