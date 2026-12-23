import Canon.AlgebraicTopology.ComplexOriented.Real

universe u v u' v'

open CategoryTheory MonoidalCategory
open scoped PowerSeries

noncomputable section

namespace PointedC2Space

/-- The generator of `C₂` acts on `ofInvolution X c …` by `c`. Catches a trivial action (or the
generator acting by the identity) in the construction of a pointed `C₂`-space.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem ofInvolution_ρ_gen (X : Type) [TopologicalSpace X] (c : C(X, X))
    (hc : ∀ x, c (c x) = x) (x₀ : X) (h₀ : c x₀ = x₀) (x : X) :
    TopCat.Hom.hom ((ofInvolution X c hc x₀ h₀).right.ρ (Multiplicative.ofAdd 1)) x = c x := by
  show (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then ContinuousMap.id X else c) x = c x
  rw [if_neg (by decide)]

end PointedC2Space

namespace ComplexProjectiveSpace

/-- Real points `[r₀ : ⋯ : rₙ]` of `CPⁿ` are fixed by conjugation (`RPⁿ ⊆ (CPⁿ)^{C₂}`). Catches
an involution that is not coordinatewise conjugation (negating a coordinate, the quaternionic
involution).
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem conj_real (n : ℕ) (r : Fin (n + 1) → ℝ) (h : (fun i => (r i : ℂ)) ≠ 0) :
    ComplexProjectiveSpaceC2.conj n (Projectivization.mk ℂ (fun i => (r i : ℂ)) h) =
      Projectivization.mk ℂ (fun i => (r i : ℂ)) h :=
  (Projectivization.mk_eq_mk_iff ℂ _ _ _ h).2 ⟨1, by ext i; simp⟩

/-- The point `[1 : i]` of `CP¹` is not fixed: the `C₂`-action is not trivial. Catches
`conj = id`.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem conj_one_I (h : (![1, Complex.I] : Fin 2 → ℂ) ≠ 0) :
    ComplexProjectiveSpaceC2.conj 1 (Projectivization.mk ℂ ![1, Complex.I] h) ≠
      Projectivization.mk ℂ ![1, Complex.I] h := by
  intro h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h'
  have h0 : (a : ℂ) * 1 = starRingEnd ℂ 1 := congrFun ha 0
  have h1 : (a : ℂ) * Complex.I = starRingEnd ℂ Complex.I := congrFun ha 1
  rw [mul_one, map_one] at h0
  rw [h0, one_mul, Complex.conj_I] at h1
  have := congrArg Complex.im h1
  norm_num at this

/-- The basepoint of `CPⁿ` is `CP⁰ = [1 : 0 : ⋯ : 0]`.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem pointed_basepoint (n : ℕ) :
    TopCat.Hom.hom (ComplexProjectiveSpaceC2.pointed n).hom.hom PUnit.unit =
      Projectivization.mk ℂ (Pi.single 0 1 : Fin (n + 1) → ℂ) (by simp) :=
  rfl

/-- The inclusion `CP¹ ⊆ CP∞` is extension by zero: `[1 : i] ↦ [1 : i : 0 : ⋯]`. Catches an
inclusion into other coordinates (e.g. the even ones).
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem incl_one_I (h : (![1, Complex.I] : Fin 2 → ℂ) ≠ 0)
    (h' : (Finsupp.single 0 1 + Finsupp.single 1 Complex.I : ℕ →₀ ℂ) ≠ 0) :
    ComplexProjectiveSpaceC2.incl 1 (Projectivization.mk ℂ ![1, Complex.I] h) =
      Projectivization.mk ℂ _ h' := by
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ h').2 ⟨1, ?_⟩
  rw [one_smul]
  have hv : (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 2)).symm ![1, Complex.I] =
      Finsupp.single 0 1 + Finsupp.single 1 Complex.I := by
    ext i; fin_cases i <;> simp
  simp [hv, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

end ComplexProjectiveSpace

namespace ComplexProjectiveInfinity

/-- `CP∞` has the colimit topology: a map out of `CP∞` is continuous once its restrictions to
all `CPⁿ` are. Catches a topology coarser than the colimit topology (e.g. the indiscrete one).
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem continuous_of_continuous_comp_incl {Y : Type*} [TopologicalSpace Y]
    (f : ComplexProjectiveInfinity → Y)
    (h : ∀ n, Continuous (f ∘ ComplexProjectiveSpaceC2.incl n)) :
    Continuous f :=
  continuous_iSup_dom.2 fun n => continuous_coinduced_dom.2 (h n)

/-- The point `[1 : i : 0 : ⋯]` of `CP∞` is moved by conjugation. Catches a trivial action on
`CP∞`.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem conj_one_I (h : (Finsupp.single 0 1 + Finsupp.single 1 Complex.I : ℕ →₀ ℂ) ≠ 0) :
    conj (Projectivization.mk ℂ _ h) ≠ Projectivization.mk ℂ _ h := by
  intro h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h'
  have h0 := DFunLike.congr_fun ha 0
  have h1 := DFunLike.congr_fun ha 1
  simp only [Finsupp.coe_add, Pi.add_apply, Units.smul_def, Finsupp.smul_apply] at h0 h1
  simp at h0 h1
  rw [h0, Units.val_one, one_mul] at h1
  have := congrArg Complex.im h1
  norm_num at this

/-- The basepoint of `CP∞` is `CP⁰ = [1 : 0 : ⋯]`.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
theorem pointed_basepoint :
    TopCat.Hom.hom pointed.hom.hom PUnit.unit =
      Projectivization.mk ℂ (Finsupp.single 0 1 : ℕ →₀ ℂ) (by simp) :=
  rfl

end ComplexProjectiveInfinity

namespace CategoryTheory.RealOrientation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasShift C (ℤ × ℤ)] {S : PointedC2Space ⥤ C}
  {θ : S.obj (ComplexProjectiveSpaceC2.pointed 1) ≅ (𝟙_ C)⟦((1, 1) : ℤ × ℤ)⟧} {E : C} [MonObj E]
  [IsCommMonObj E]

/-- Any two real orientations of `E` agree on `CP¹`. Catches a missing unit condition.
Catalogue: ht-def-complex-orientation-real-c2-equivariant-analogue. -/
theorem restrict_eq (x y : RealOrientation S θ E) :
    S.map (ComplexProjectiveSpaceC2.toInfinity 1) ≫ x.cls =
      S.map (ComplexProjectiveSpaceC2.toInfinity 1) ≫ y.cls := by
  rw [x.restrict_cls, y.restrict_cls]

/-- A real orientation pushes forward along a unital map `f : E → E'` (HHR Prop. 5.7, easiest
case). Catches a condition not natural in unital maps, or a missing one.
Catalogue: ht-def-complex-orientation-real-c2-equivariant-analogue. -/
theorem exists_pushforward (x : RealOrientation S θ E) {E' : C} [MonObj E'] [IsCommMonObj E']
    (f : E ⟶ E') (hf : (MonObj.one : 𝟙_ C ⟶ E) ≫ f = MonObj.one) :
    ∃ y : RealOrientation S θ E', y.cls = x.cls ≫ f⟦((1, 1) : ℤ × ℤ)⟧' :=
  ⟨⟨x.cls ≫ f⟦((1, 1) : ℤ × ℤ)⟧', by
    rw [← Category.assoc, x.restrict_cls, Category.assoc, ← Functor.map_comp, hf]⟩, rfl⟩

variable [Preadditive C]

/-- The zero class is not a real orientation unless the unit of `E` vanishes on `S^{ρ₂}`.
Catches a missing unit condition (then `0` would orient every `E`).
Catalogue: ht-def-complex-orientation-real-c2-equivariant-analogue. -/
theorem unit_eq_zero_of_cls_eq_zero (x : RealOrientation S θ E) (h : x.cls = 0) :
    θ.hom ≫ (MonObj.one : 𝟙_ C ⟶ E)⟦((1, 1) : ℤ × ℤ)⟧' = 0 := by
  rw [← x.restrict_cls, h, Limits.comp_zero]

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  (Φ : SphereFunctor (R := ℤ × ℤ) (D := PullbackShift D (AddMonoidHom.fst ℤ ℤ)) (𝟙_ C) (𝟙_ D))

/-- On `Φ^{C₂}S(CP¹)` (the bottom cell `RP¹ = S¹` of `MO(1)`) the MO Euler class `a` is the
suspended unit `Φ^{C₂}(1)⟦1⟧` of `MO`. Catches a sign flip or a class not built from `x̄`.
Catalogue: ht-con-euler-class-of-the-tautological-line-bundle-unoriented-cobor. -/
theorem moEulerClass_restrict (x : RealOrientation S θ E) {MO : D}
    (ψ : (show D from Φ.functor.obj E) ≅ MO) :
    (show (show D from Φ.functor.obj (S.obj (ComplexProjectiveSpaceC2.pointed 1))) ⟶
        (show D from Φ.functor.obj (S.obj ComplexProjectiveInfinity.pointed)) from
      Φ.functor.map (S.map (ComplexProjectiveSpaceC2.toInfinity 1))) ≫ x.moEulerClass Φ ψ =
    (show (show D from Φ.functor.obj (S.obj (ComplexProjectiveSpaceC2.pointed 1))) ⟶
        (show D from (shiftFunctor (PullbackShift D (AddMonoidHom.fst ℤ ℤ)) ((1, 1) : ℤ × ℤ)).obj
          (Φ.functor.obj E)) from
      Φ.functor.map (θ.hom ≫ (MonObj.one : 𝟙_ C ⟶ E)⟦((1, 1) : ℤ × ℤ)⟧') ≫
        (Φ.functor.commShiftIso (self := Φ.commShift) ((1, 1) : ℤ × ℤ)).hom.app E) ≫
      (pullbackShiftIso D (AddMonoidHom.fst ℤ ℤ) ((1, 1) : ℤ × ℤ) 1 rfl).hom.app _ ≫
        (shiftFunctor D (1 : ℤ)).map ψ.hom := by
  have key : Φ.functor.map (S.map (ComplexProjectiveSpaceC2.toInfinity 1)) ≫ Φ.functor.map x.cls =
      Φ.functor.map (θ.hom ≫ (MonObj.one : 𝟙_ C ⟶ E)⟦((1, 1) : ℤ × ℤ)⟧') := by
    rw [← Functor.map_comp, x.restrict_cls]
  rw [← key]
  exact (Category.assoc (obj := D) _ _ _).symm.trans
    (congrArg (· ≫ _) (Category.assoc (obj := PullbackShift D (AddMonoidHom.fst ℤ ℤ)) _ _ _).symm)

/-- On the bottom cell the `HZ/2` Euler class `e` is the image of the unit under `u`. Catches a
sign flip or a class not of the form `u_*(a)`.
Catalogue: ht-con-the-hz-2-euler-class-e-and-the-logarithm-a-relating-it-to-a. -/
theorem eulerClassModTwo_restrict (x : RealOrientation S θ E) {MO HZ : D}
    (ψ : (show D from Φ.functor.obj E) ≅ MO) (u : MO ⟶ HZ) :
    (show (show D from Φ.functor.obj (S.obj (ComplexProjectiveSpaceC2.pointed 1))) ⟶
        (show D from Φ.functor.obj (S.obj ComplexProjectiveInfinity.pointed)) from
      Φ.functor.map (S.map (ComplexProjectiveSpaceC2.toInfinity 1))) ≫ x.eulerClassModTwo Φ ψ u =
    (show (show D from Φ.functor.obj (S.obj (ComplexProjectiveSpaceC2.pointed 1))) ⟶
        (show D from (shiftFunctor (PullbackShift D (AddMonoidHom.fst ℤ ℤ)) ((1, 1) : ℤ × ℤ)).obj
          (Φ.functor.obj E)) from
      Φ.functor.map (θ.hom ≫ (MonObj.one : 𝟙_ C ⟶ E)⟦((1, 1) : ℤ × ℤ)⟧') ≫
        (Φ.functor.commShiftIso (self := Φ.commShift) ((1, 1) : ℤ × ℤ)).hom.app E) ≫
      (pullbackShiftIso D (AddMonoidHom.fst ℤ ℤ) ((1, 1) : ℤ × ℤ) 1 rfl).hom.app _ ≫
        (shiftFunctor D (1 : ℤ)).map (ψ.hom ≫ u) := by
  have h := congrArg (· ≫ (shiftFunctor D (1 : ℤ)).map u) (moEulerClass_restrict Φ x ψ)
  refine (Category.assoc (obj := D) _ _ _).symm.trans (h.trans ?_)
  refine (Category.assoc (obj := D) _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc (obj := D) _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)

end CategoryTheory.RealOrientation

namespace PowerSeries

/-- Degenerate case: if `e = a` (`e = φ X`), then `ℓ = X`, so `α₀ = 1` and `αₙ₊₁ = 0`. Catches
`αₙ` read as the coefficient of `aⁿ`, and `ℓ` recording only the tail `Σ αₙ aⁿ⁺¹`.
Catalogue: ht-con-the-hz-2-euler-class-e-and-the-logarithm-a-relating-it-to-a. -/
theorem quillenCoeff_of_eq_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (φ : R⟦X⟧ ≃ₐ[R] A) [Nontrivial R] :
    quillenCoeff φ (φ X) 0 = 1 ∧ ∀ n, quillenCoeff φ (φ X) (n + 1) = 0 :=
  ⟨by simp [quillenCoeff, quillenLogarithm], fun n => by
    simp [quillenCoeff, quillenLogarithm, coeff_X]⟩

/-- Concrete case over `𝔽₂`: for `e = a + a³` (`φ = id`), `α₂ = 1` (coefficient of `a³`).
Catches an off-by-one coefficient index.
Catalogue: ht-con-the-hz-2-euler-class-e-and-the-logarithm-a-relating-it-to-a. -/
theorem quillenCoeff_two_X_add_X_pow_three :
    quillenCoeff (AlgEquiv.refl : (ZMod 2)⟦X⟧ ≃ₐ[ZMod 2] (ZMod 2)⟦X⟧) (X + X ^ 3) 2 = 1 := by
  simp [quillenCoeff, quillenLogarithm, coeff_X, coeff_X_pow]

end PowerSeries
