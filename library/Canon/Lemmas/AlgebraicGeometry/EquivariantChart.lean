import Canon.Lemmas.AlgebraicGeometry.TransIso
import Canon.Lemmas.AlgebraicGeometry.StandardTorusAtlas
import Canon.Lemmas.AlgebraicGeometry.FieldPoint
import Mathlib.Algebra.Order.Positive.Field

/-!
# Charts of a positive atlas under automorphisms

The coordinates of a chart `ψ` of a positive atlas followed by an automorphism `φ` of the scheme
are the coordinates of `ψ` carried over by `φ` (`Scheme.PartialIso.coordinates_trans_ofIso`).
So an atlas is equivariant for a group of automorphisms exactly when each of them carries the
coordinate functions of every chart to monomials in the coordinate functions of the chart it is
sent to (`PositiveAtlas.isEquivariant_iff`).

On the standard torus a ring automorphism of the Laurent polynomials gives an automorphism of
the scheme (`StandardTorusAtlas.specAut`). The one-chart atlas is equivariant for the group
`GL(ℤⁿ)` acting by monomial maps and, for `𝔾_m`, is not equivariant for the translations by the
positive rational numbers; the atlas of all translated charts (`translationAtlas`) is
equivariant for the translations, which permute its charts, and is not when no chart is moved.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

variable {n : ℕ} {Y Z : Scheme.{0}} [IrreducibleSpace Y] [IrreducibleSpace Z]

/-- The coordinates of a chart `ψ` followed by an isomorphism `φ` are the coordinates of `ψ`,
carried over by `φ`. -/
theorem Scheme.PartialIso.coordinates_trans_ofIso (ψ : (standardTorus n).PartialIso Y)
    (φ : Y ≅ Z) :
    (ψ.trans (.ofIso φ)).coordinates = (Scheme.functionFieldMap φ).hom.comp ψ.coordinates := by
  rw [Scheme.PartialIso.coordinates, Scheme.PartialIso.fromFunctionField_trans_ofIso_symm,
    Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

/-- The Laurent polynomials are read at the generic point of the standard torus by the
inclusion of `ℚ[x₁^±¹, …, xₙ^±¹]` into its field of fractions. -/
theorem standardTorus.appTop_fromSpecStalk_genericPoint (n : ℕ) :
    ((Scheme.ΓSpecIso _).inv ≫ ((standardTorus n).fromSpecStalk (genericPoint _)).appTop ≫
      (Scheme.ΓSpecIso (standardTorus n).functionField).hom).hom =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField := by
  rw [Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_appTop_hom _)

/-- The coordinates of the chart of an isomorphism `φ` from the standard torus: a Laurent
polynomial, as a rational function on the torus, is carried over by `φ`. -/
theorem Scheme.PartialIso.coordinates_ofIso (φ : standardTorus n ≅ Z) :
    (Scheme.PartialIso.ofIso φ).coordinates =
      (Scheme.functionFieldMap φ).hom.comp
        (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField) := by
  have h : (Scheme.PartialIso.ofIso φ).symm.toRationalMap.fromFunctionField =
      Spec.map (Scheme.functionFieldMap φ) ≫ (standardTorus n).fromSpecStalk (genericPoint _) := by
    rw [Scheme.PartialIso.toRationalMap_ofIso_symm,
      Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.specMap_functionFieldMap_fromSpecStalk]
    exact Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap _ _
  have h2 : (Scheme.ΓSpecIso _).inv ≫ ((standardTorus n).fromSpecStalk (genericPoint _)).appTop ≫
      (Scheme.ΓSpecIso (standardTorus n).functionField).hom ≫ Scheme.functionFieldMap φ =
      ((Scheme.ΓSpecIso _).inv ≫ ((standardTorus n).fromSpecStalk (genericPoint _)).appTop ≫
      (Scheme.ΓSpecIso (standardTorus n).functionField).hom) ≫ Scheme.functionFieldMap φ := by
    simp only [Category.assoc]
  rw [Scheme.PartialIso.coordinates, h, Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, h2, CommRingCat.hom_comp,
    standardTorus.appTop_fromSpecStalk_genericPoint]

/-- The ring automorphism of the rational functions of the standard torus given by an
automorphism `φ` of the torus extends the ring homomorphism `e` of the Laurent polynomials with
`φ⁻¹ = Spec e`. -/
theorem standardTorus.functionFieldMap_algebraMap (φ : standardTorus n ≅ standardTorus n)
    (e : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))
    (he : φ.inv = Spec.map (CommRingCat.ofHom e)) (a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    (Scheme.functionFieldMap φ).hom
        (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField a) =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField (e a) := by
  have h := congrArg (fun q => (Scheme.ΓSpecIso _).inv ≫ q.appTop ≫
    (Scheme.ΓSpecIso (standardTorus n).functionField).hom)
    (Scheme.specMap_functionFieldMap_fromSpecStalk φ)
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, he] at h
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc] at h
  rw [← standardTorus.appTop_fromSpecStalk_genericPoint n]
  exact congrArg (fun q => q.hom a) h

/-- Two ring homomorphisms from the Laurent polynomials over `ℚ` are equal when they agree on
the monomials. -/
theorem standardTorus.ringHom_ext_single {K : Type*} [Semiring K]
    {f g : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K}
    (h : ∀ m : Fin n →₀ ℤ, f (AddMonoidAlgebra.single m 1) = g (AddMonoidAlgebra.single m 1)) :
    f = g := by
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) h
  exact congrArg (fun φ : ℚ →+* K => φ r)
    (RingHom.ext_rat (f.comp AddMonoidAlgebra.singleZeroRingHom)
      (g.comp AddMonoidAlgebra.singleZeroRingHom))

/-- Two monomials which are equal have the same coefficient. -/
theorem standardTorus.single_eq_single_right {m m' : Fin n →₀ ℤ} {r r' : ℚ}
    (h : (AddMonoidAlgebra.single m r : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) =
      AddMonoidAlgebra.single m' r') : r = r' := by
  have h2 := congrArg (fun a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => a.coeff.sum fun _ r => r) h
  simpa [AddMonoidAlgebra.coeff_single] using h2

/-- A positive atlas is equivariant for a group `Γ` of automorphisms exactly when every `γ`
carries the coordinate functions of every chart `α`, as rational functions on `X`, to monomials
in the coordinate functions of the chart `γ • α`, by an automorphism of the character lattice. -/
theorem PositiveAtlas.isEquivariant_iff {X : Scheme.{0}} [IrreducibleSpace X]
    (A : PositiveAtlas X n) (Γ : Type*) [Group Γ] [MulAction Γ A.Index] (ρ : Γ →* Aut X) :
    A.IsEquivariant Γ ρ ↔ ∀ (γ : Γ) (α : A.Index), ∃ e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ),
      ∀ m : Fin n →₀ ℤ, (Scheme.functionFieldMap (ρ γ)).hom
          ((A.chart α).coordinates (AddMonoidAlgebra.single m 1)) =
        (A.chart (γ • α)).coordinates (AddMonoidAlgebra.single (e m) 1) := by
  refine forall₂_congr fun γ α => exists_congr fun e => ?_
  have key := Scheme.PartialIso.coordinates_trans_ofIso (A.chart α) (ρ γ : X ≅ X)
  constructor
  · intro h m
    simpa using congrArg (fun f : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* X.functionField =>
      f (AddMonoidAlgebra.single m 1))
      (key.symm.trans h)
  · intro h
    exact key.trans (standardTorus.ringHom_ext_single fun m => by simpa using h m)

/-- A positive atlas is equivariant for a group which acts trivially on the scheme and moves no
chart. -/
theorem PositiveAtlas.isEquivariant_of_forall_eq_one {X : Scheme.{0}} [IrreducibleSpace X]
    (A : PositiveAtlas X n) (Γ : Type*) [Group Γ] [MulAction Γ A.Index] (ρ : Γ →* Aut X)
    (hρ : ∀ γ : Γ, ρ γ = 1) (h : ∀ (γ : Γ) (α : A.Index), γ • α = α) :
    A.IsEquivariant Γ ρ := by
  rw [PositiveAtlas.isEquivariant_iff]
  intro γ α
  refine ⟨AddEquiv.refl _, fun m => ?_⟩
  rw [h, hρ]
  exact congrArg (fun f : X.functionField ⟶ X.functionField =>
    f.hom ((A.chart α).coordinates (AddMonoidAlgebra.single m 1))) Scheme.functionFieldMap_refl

end AlgebraicGeometry

namespace StandardTorusAtlas

open AlgebraicGeometry

variable {n : ℕ}

/-- The automorphism of the standard torus which acts on the Laurent polynomials, and so on
the rational functions, by the ring automorphism `E`. -/
def specIso (E : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    standardTorus n ≅ standardTorus n :=
  Scheme.Spec.mapIso E.symm.toCommRingCatIso.op

/-- The inverse of `specIso E` is the map of spectra induced by the ring homomorphism `E`. -/
theorem specIso_inv (E : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    (specIso E).inv = Spec.map (CommRingCat.ofHom
      (E : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :=
  rfl

/-- The morphism `specIso E` is the map of spectra induced by the inverse `E.symm` of `E`. -/
theorem specIso_hom (E : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    (specIso E).hom = Spec.map (CommRingCat.ofHom
      (E.symm : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :=
  rfl

/-- The group of ring automorphisms of the Laurent polynomials acts on the standard torus. -/
def specAut : RingAut (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) →* Aut (standardTorus n) where
  toFun E := specIso E
  map_one' := by
    apply Iso.ext
    rw [specIso_hom]
    exact Spec.map_id _
  map_mul' E F := by
    apply Iso.ext
    rw [specIso_hom]
    change _ = (specIso F).hom ≫ (specIso E).hom
    rw [specIso_hom, specIso_hom, ← Spec.map_comp]
    rfl

/-- The automorphism of the torus given by a ring automorphism `E` acts on the rational
functions by `E`. -/
theorem functionFieldMap_specAut (E : RingAut (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))
    (a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    (Scheme.functionFieldMap (specAut E)).hom
        (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField a) =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField (E a) :=
  standardTorus.functionFieldMap_algebraMap _ _ (specIso_inv E) a

/-- The one-chart atlas of the standard torus is equivariant for a group acting through ring
automorphisms of the Laurent polynomials exactly when every element of the group carries each
monomial to a monomial, by an automorphism of the lattice of exponents. -/
theorem isEquivariant_tautAtlas_iff {Γ : Type*} [Group Γ] [MulAction Γ (tautAtlas n).Index]
    (E : Γ →* RingAut (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :
    (tautAtlas n).IsEquivariant Γ (specAut.comp E) ↔
      ∀ γ : Γ, ∃ e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ), ∀ m : Fin n →₀ ℤ,
        E γ (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single (e m) 1 := by
  rw [PositiveAtlas.isEquivariant_iff]
  have hinj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField) :=
    IsFractionRing.injective _ _
  have key : ∀ (γ : Γ) (α : (tautAtlas n).Index) (e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ))
      (m : Fin n →₀ ℤ),
      ((Scheme.functionFieldMap ((specAut.comp E) γ)).hom
          (((tautAtlas n).chart α).coordinates (AddMonoidAlgebra.single m 1)) =
        ((tautAtlas n).chart (γ • α)).coordinates (AddMonoidAlgebra.single (e m) 1)) ↔
      E γ (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single (e m) 1 := by
    intro γ α e m
    change (Scheme.functionFieldMap (specAut (E γ))).hom
        ((Scheme.PartialIso.refl (standardTorus n)).coordinates (AddMonoidAlgebra.single m 1)) =
      (Scheme.PartialIso.refl (standardTorus n)).coordinates
        (AddMonoidAlgebra.single (e m) 1) ↔ _
    rw [coordinates_refl, functionFieldMap_specAut, hinj.eq_iff]
  constructor
  · intro h γ
    obtain ⟨e, he⟩ := h γ (show (tautAtlas n).Index from ())
    exact ⟨e, fun m => (key γ _ e m).1 (he m)⟩
  · intro h γ α
    obtain ⟨e, he⟩ := h γ
    exact ⟨e, fun m => (key γ α e m).2 (he m)⟩

/-- The automorphisms of the lattice of exponents act on the Laurent polynomials:
`x^m ↦ x^(e m)`. -/
def monomialRingAut :
    ((Fin n →₀ ℤ) ≃ₗ[ℤ] (Fin n →₀ ℤ)) →* RingAut (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :=
  MonoidHom.mk' (fun e => (AddMonoidAlgebra.domCongr ℚ ℚ e.toAddEquiv).toRingEquiv) fun e f =>
    RingEquiv.ext fun a => congrArg
      (fun φ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => φ a)
      (standardTorus.ringHom_ext_single
        (f := ((AddMonoidAlgebra.domCongr ℚ ℚ (e * f).toAddEquiv).toRingEquiv :
          AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))
        (g := (((AddMonoidAlgebra.domCongr ℚ ℚ e.toAddEquiv).toRingEquiv :
          AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))).comp
          ((AddMonoidAlgebra.domCongr ℚ ℚ f.toAddEquiv).toRingEquiv :
            AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))
        fun m => by simp [AddMonoidAlgebra.domCongr_single])

/-- The automorphism `monomialRingAut e` sends the monomial `r x^m` to `r x^(e m)`. -/
theorem monomialRingAut_single (e : (Fin n →₀ ℤ) ≃ₗ[ℤ] (Fin n →₀ ℤ)) (m : Fin n →₀ ℤ) (r : ℚ) :
    monomialRingAut e (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (e m) r :=
  AddMonoidAlgebra.domCongr_single (R := ℚ) e.toAddEquiv m r

/-- The one-chart atlas of the standard torus `𝔾_mⁿ` is equivariant for the group `GL(ℤⁿ)` of
automorphisms of the lattice of exponents, which acts on the torus by monomial maps. -/
theorem isEquivariant_tautAtlas_monomial
    [MulAction ((Fin n →₀ ℤ) ≃ₗ[ℤ] (Fin n →₀ ℤ)) (tautAtlas n).Index] :
    (tautAtlas n).IsEquivariant ((Fin n →₀ ℤ) ≃ₗ[ℤ] (Fin n →₀ ℤ))
      (specAut.comp monomialRingAut) :=
  (isEquivariant_tautAtlas_iff monomialRingAut).2 fun e =>
    ⟨e.toAddEquiv, fun m => monomialRingAut_single e m 1⟩

/-! ### Translations of the multiplicative group -/

/-- The translation of `𝔾_m` by a positive rational number `c`, on functions:
`x^k ↦ c^k x^k`. -/
def translationHom (c : {c : ℚ // 0 < c}) :
    AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →ₐ[ℚ] AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  AddMonoidAlgebra.lift ℚ (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (Fin 1 →₀ ℤ)
    { toFun := fun m => AddMonoidAlgebra.single m.toAdd ((c : ℚ) ^ (m.toAdd 0))
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun v w => by
        simp [AddMonoidAlgebra.single_mul_single, zpow_add₀ c.2.ne'] }

/-- The translation by `c` sends the monomial `r x^m` to `c^(m 0) r x^m`. -/
theorem translationHom_single (c : {c : ℚ // 0 < c}) (m : Fin 1 →₀ ℤ) (r : ℚ) :
    translationHom c (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m ((c : ℚ) ^ m 0 * r) := by
  simp [translationHom, AddMonoidAlgebra.lift_single, mul_comm]

/-- The translation by `c` composed with the translation by `d` is the translation by `c * d`. -/
theorem translationHom_comp (c d : {c : ℚ // 0 < c}) :
    (translationHom c).comp (translationHom d) = translationHom (c * d) := by
  ext m
  simp [translationHom_single, mul_zpow, mul_comm]

/-- The translation by `1` is the identity. -/
theorem translationHom_one : translationHom 1 = AlgHom.id ℚ (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) := by
  ext m
  simp [translationHom_single]

/-- The positive rational numbers act on the Laurent polynomials in one variable by
translations: `c` sends `x^k` to `c^k x^k`. -/
def translationRingAut : {c : ℚ // 0 < c} →* RingAut (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) :=
  MonoidHom.mk' (fun c => (AlgEquiv.ofAlgHom (translationHom c) (translationHom c⁻¹)
      (by rw [translationHom_comp, mul_inv_cancel, translationHom_one])
      (by rw [translationHom_comp, inv_mul_cancel, translationHom_one])).toRingEquiv)
    fun c d => RingEquiv.ext fun a =>
      (congrArg
        (fun φ : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →ₐ[ℚ] AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) => φ a)
        (translationHom_comp c d)).symm

/-- The ring automorphism `translationRingAut c` sends the monomial `r x^m` to `c^(m 0) r x^m`. -/
theorem translationRingAut_single (c : {c : ℚ // 0 < c}) (m : Fin 1 →₀ ℤ) (r : ℚ) :
    translationRingAut c (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m ((c : ℚ) ^ m 0 * r) :=
  translationHom_single c m r

/-- The one-chart atlas of `𝔾_m` is not equivariant for the translations by the positive
rational numbers: the translation by `2` carries the coordinate `x` to `2x`, which is not a
monomial. -/
theorem not_isEquivariant_tautAtlas_translation
    [MulAction {c : ℚ // 0 < c} (tautAtlas 1).Index] :
    ¬ (tautAtlas 1).IsEquivariant {c : ℚ // 0 < c} (specAut.comp translationRingAut) := by
  rw [isEquivariant_tautAtlas_iff]
  intro h
  obtain ⟨e, he⟩ := h ⟨2, two_pos⟩
  have h1 := he (Finsupp.single 0 1)
  rw [translationRingAut_single] at h1
  have h2 := standardTorus.single_eq_single_right h1
  norm_num at h2

/-- In the chart of the torus given by a ring automorphism `E` of the Laurent polynomials, a
Laurent polynomial `a` is read as the rational function `E a`. -/
theorem coordinates_ofIso_specIso
    (E : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))
    (a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    (Scheme.PartialIso.ofIso (specIso E)).coordinates a =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField (E a) := by
  rw [Scheme.PartialIso.coordinates_ofIso]
  exact standardTorus.functionFieldMap_algebraMap _ _ (specIso_inv E) a

/-- The atlas of `𝔾_m` whose charts are the translations `x ↦ c x` by the positive rational
numbers `c`. -/
def translationAtlas : PositiveAtlas (standardTorus 1) 1 where
  Index := {c : ℚ // 0 < c}
  nonempty := ⟨1⟩
  chart c := .ofIso (specIso (translationRingAut c))
  isPositiveFraction_coordinates α β j := by
    have hpos : 0 < (((α⁻¹ * β : {c : ℚ // 0 < c}) : ℚ) ^ (Finsupp.single j (1 : ℤ)) 0 * 1) := by
      have := (α⁻¹ * β).2
      positivity
    refine ⟨translationRingAut (α⁻¹ * β)
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)), 1, ?_, one_ne_zero,
      fun m => ?_, fun m => ?_, by rw [map_one]; exact isUnit_one, ?_⟩
    · rw [translationRingAut_single]
      intro h0
      have := standardTorus.single_eq_single_right (h0.trans (AddMonoidAlgebra.single_zero 0).symm)
      exact hpos.ne' this
    · rw [translationRingAut_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hpos.le
      · exact le_rfl
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [coordinates_ofIso_specIso, coordinates_ofIso_specIso, coordinates_ofIso_specIso, map_one,
        map_one, mul_one, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  exists_positive_basicOpen_le_domain α := ⟨1, one_ne_zero, fun m => by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.ofIso _).toPartialMap.le_domain_toRationalMap⟩

/-- The positive rational numbers act on the index set of `translationAtlas` by
multiplication. -/
instance translationAtlas.mulAction : MulAction {c : ℚ // 0 < c} translationAtlas.Index :=
  inferInstanceAs (MulAction {c : ℚ // 0 < c} {c : ℚ // 0 < c})

/-- The translation by `γ` carries the coordinate functions of the chart `α` of
`translationAtlas` to those of the chart `β` exactly when `γ α = β`; no other monomial of the
chart `β` is met. -/
theorem functionFieldMap_coordinates_translationAtlas (γ α β : {c : ℚ // 0 < c})
    (m m' : Fin 1 →₀ ℤ) :
    (Scheme.functionFieldMap ((specAut.comp translationRingAut) γ)).hom
        ((translationAtlas.chart α).coordinates (AddMonoidAlgebra.single m 1)) =
      (translationAtlas.chart β).coordinates (AddMonoidAlgebra.single m' 1) ↔
    (AddMonoidAlgebra.single m (((γ * α : {c : ℚ // 0 < c}) : ℚ) ^ m 0) :
        AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) =
      AddMonoidAlgebra.single m' ((β : ℚ) ^ m' 0) := by
  have hinj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (standardTorus 1).functionField) :=
    IsFractionRing.injective _ _
  change (Scheme.functionFieldMap (specAut (translationRingAut γ))).hom
      ((Scheme.PartialIso.ofIso (specIso (translationRingAut α))).coordinates
        (AddMonoidAlgebra.single m 1)) =
    (Scheme.PartialIso.ofIso (specIso (translationRingAut β))).coordinates
      (AddMonoidAlgebra.single m' 1) ↔ _
  rw [coordinates_ofIso_specIso, coordinates_ofIso_specIso, functionFieldMap_specAut,
    hinj.eq_iff, ← RingAut.mul_apply, ← map_mul, translationRingAut_single,
    translationRingAut_single, mul_one, mul_one]

/-- The atlas of all translated charts of `𝔾_m` is equivariant for the translations by the
positive rational numbers, which permute its charts. -/
theorem isEquivariant_translationAtlas :
    translationAtlas.IsEquivariant {c : ℚ // 0 < c} (specAut.comp translationRingAut) := by
  rw [PositiveAtlas.isEquivariant_iff]
  intro γ α
  exact ⟨AddEquiv.refl _, fun m =>
    (functionFieldMap_coordinates_translationAtlas γ α (γ • α) m m).2 rfl⟩

/-- With an action on the index set that moves no chart, the atlas of all translated charts of
`𝔾_m` is not equivariant for the translations: a translation carries a chart to another one. -/
theorem not_isEquivariant_translationAtlas_of_smul_eq
    [MulAction {c : ℚ // 0 < c} translationAtlas.Index]
    (h : ∀ (γ : {c : ℚ // 0 < c}) (α : translationAtlas.Index), γ • α = α) :
    ¬ translationAtlas.IsEquivariant {c : ℚ // 0 < c} (specAut.comp translationRingAut) := by
  rw [PositiveAtlas.isEquivariant_iff]
  intro H
  obtain ⟨e, he⟩ := H ⟨2, two_pos⟩ (1 : {c : ℚ // 0 < c})
  have h1 := standardTorus.single_eq_single_right
    ((functionFieldMap_coordinates_translationAtlas ⟨2, two_pos⟩ 1 _ _ _).1
      (he (Finsupp.single 0 1)))
  have h2 := (congrArg (fun β : {c : ℚ // 0 < c} =>
    (((⟨2, two_pos⟩ : {c : ℚ // 0 < c}) * 1 : {c : ℚ // 0 < c}) : ℚ) ^
        (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = (β : ℚ) ^ (e (Finsupp.single 0 1)) 0)
    (h ⟨2, two_pos⟩ (1 : {c : ℚ // 0 < c}))).mp h1
  norm_num at h2

end StandardTorusAtlas

end
