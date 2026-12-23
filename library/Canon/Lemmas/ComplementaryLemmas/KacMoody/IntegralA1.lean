import Canon.Lemmas.ComplementaryLemmas.KacMoody.RegularA1

/-!
# The integral Kac–Moody group of type `A₁`

The functor `R ↦ SL₂(R)` is an integral Kac–Moody group of type `A₁`.
-/

open ComplementaryLemmas.IntegralKacMoody ComplementaryLemmas.MinimalKacMoody ComplementaryLemmas.PolynomialSL2
  CategoryTheory KacMoodyRootDatum MatrixGroups MvPolynomial

noncomputable section

universe u

namespace ComplementaryLemmas.TypeA1

theorem regularFunctions_eq : regularFunctions datum = polynomialFunction.range := by
  refine le_antisymm (Subring.closure_le.2 ?_) ?_
  · rintro _ ⟨M, b, b', rfl⟩
    exact entry_mem M b b'
  · rintro _ ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C n =>
      rw [show (C n : MvPolynomial (Fin 4) ℤ) = (n : MvPolynomial (Fin 4) ℤ) from map_intCast C n,
        map_intCast]
      exact intCast_mem _ n
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul, polynomialFunction_X]
      refine mul_mem hP (Subring.subset_closure ⟨standard, ![0, 1, 0, 1] i, ![0, 0, 1, 1] i, ?_⟩)
      funext g
      fin_cases i <;> exact matrixRep_apply ℚ g _ _

/-- Every polynomial in the entries is a regular function. -/
def toRegular : MvPolynomial (Fin 4) ℤ →+* regularFunctions datum :=
  polynomialFunction.codRestrict (regularFunctions datum) fun P ↦
    regularFunctions_eq ▸ ⟨P, rfl⟩

theorem toRegular_surjective : Function.Surjective toRegular := by
  rintro ⟨f, hf⟩
  obtain ⟨P, rfl⟩ := regularFunctions_eq ▸ hf
  exact ⟨P, rfl⟩

/-- The entries of a matrix of determinant one over `ℚ` are those of an element of the minimal
group. -/
theorem exists_matrixRep {a b c d : ℚ} (h : a * d - b * c = 1) : ∃ g, matrixRep ℚ g 0 0 = a ∧
    matrixRep ℚ g 0 1 = b ∧ matrixRep ℚ g 1 0 = c ∧ matrixRep ℚ g 1 1 = d := by
  obtain ⟨g, hg⟩ := (equivSL ℚ).surjective (SL2Presentation.mat a b c d h)
  have hg : matrixRep ℚ g = !![a, b; c, d] := congrArg Subtype.val hg
  exact ⟨g, by simp [hg]⟩

variable {R : Type*} [CommRing R]

/-- The value of an integral polynomial at a matrix. -/
def polyValue (g : SL(2, R)) : MvPolynomial (Fin 4) ℤ →+* R :=
  evalAt (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1)

theorem ker_toRegular_le (g : SL(2, R)) : RingHom.ker toRegular ≤ RingHom.ker (polyValue g) := by
  intro P hP
  have hg := g.2
  rw [Matrix.det_fin_two] at hg
  refine evalAt_eq_zero (fun a b c d h ↦ ?_) hg
  obtain ⟨γ, rfl, rfl, rfl, rfl⟩ := exists_matrixRep h
  exact congrFun (congrArg Subtype.val hP) γ

/-- The value of a regular function at a matrix. -/
def regularValue (g : SL(2, R)) : regularFunctions datum →+* R :=
  toRegular.liftOfSurjective toRegular_surjective ⟨polyValue g, ker_toRegular_le g⟩

theorem regularValue_toRegular (g : SL(2, R)) (P : MvPolynomial (Fin 4) ℤ) :
    regularValue g (toRegular P) = polyValue g P :=
  toRegular.liftOfRightInverse_comp_apply _ _ _ P

theorem polyValue_X (g : SL(2, R)) (i : Fin 4) :
    polyValue g (X i) = ![g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1] i := by
  simp [polyValue, evalAt]

theorem regularValue_map {S : Type*} [CommRing S] (φ : R →+* S) (g : SL(2, R)) :
    regularValue (Matrix.SpecialLinearGroup.map φ g) = φ.comp (regularValue g) := by
  refine RingHom.ext fun f ↦ ?_
  obtain ⟨P, rfl⟩ := toRegular_surjective f
  rw [RingHom.comp_apply, regularValue_toRegular, regularValue_toRegular]
  refine DFunLike.congr_fun (f := polyValue _) (g := φ.comp (polyValue g)) ?_ P
  refine MvPolynomial.ringHom_ext (fun n ↦ by simp [polyValue, evalAt]) fun i ↦ ?_
  rw [polyValue_X, RingHom.comp_apply, polyValue_X]
  fin_cases i <;> simp

theorem regularValue_injective : Function.Injective (regularValue (R := R)) := by
  intro g h hgh
  have key (i : Fin 4) : polyValue g (X i) = polyValue h (X i) := by
    rw [← regularValue_toRegular, hgh, regularValue_toRegular]
  simp only [polyValue_X] at key
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  exacts [key 0, key 1, key 2, key 3]

theorem exists_regularValue_eq (χ : regularFunctions datum →+* R) : ∃ g, regularValue g = χ := by
  have hd : χ (toRegular (X 0)) * χ (toRegular (X 3)) -
      χ (toRegular (X 1)) * χ (toRegular (X 2)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub, ← map_one χ]
    congr 1
    refine Subtype.ext (funext fun g ↦ ?_)
    have hd := det_matrixRep ℚ g
    rw [Matrix.det_fin_two] at hd
    change polynomialFunction (X 0 * X 3 - X 1 * X 2) g = 1
    rw [map_sub, map_mul, map_mul]
    simpa [polynomialFunction_X] using hd
  let g : SL(2, R) := ⟨!![χ (toRegular (X 0)), χ (toRegular (X 1));
    χ (toRegular (X 2)), χ (toRegular (X 3))], (Matrix.det_fin_two_of _ _ _ _).trans hd⟩
  refine ⟨g, RingHom.ext fun f ↦ ?_⟩
  obtain ⟨P, rfl⟩ := toRegular_surjective f
  rw [regularValue_toRegular]
  refine DFunLike.congr_fun (f := polyValue _) (g := χ.comp toRegular) ?_ P
  refine MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ ?_
  rw [polyValue_X]
  fin_cases i <;> rfl

/-- The parahoric subgroup of the only simple root is the whole group. -/
theorem schubertPiece_singleton : schubertPiece datum [()] = Set.univ := by
  have htop (g : datum.MinimalKacMoodyGroup ℚ) :
      g ∈ borel datum ℚ ⊔ (rootHom datum ℚ (-1) ()).range := by
    induction g using MinimalKacMoody.induction_on with
    | torus t => exact Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨t, rfl⟩)
    | rootHom s i a =>
      obtain rfl | rfl := Int.units_eq_one_or s
      · refine Subgroup.mem_sup_left (Subgroup.mem_sup_right ?_)
        rw [unipotentRadical, realRootGroup_eq]
        exact ⟨a, rfl⟩
      · exact Subgroup.mem_sup_right ⟨a, rfl⟩
    | mul g h hg hh => exact mul_mem hg hh
  exact Set.eq_univ_of_forall fun g ↦ ⟨g, htop g, 1, one_mem _, (mul_one g).symm⟩

/-- The upper triangular matrices. -/
def upperTriangular (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := {g | g.1 1 0 = 0}
  one_mem' := by simp
  mul_mem' {g h} (hg : _ = _) (hh : _ = _) := by
    change (g * h).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh, zero_mul,
      mul_zero, add_zero]
  inv_mem' {g} (hg : _ = _) := by
    change (g⁻¹).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [hg]

/-- The unipotent upper triangular matrices. -/
def upperUnipotent (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := {g | g.1 0 0 = 1 ∧ g.1 1 0 = 0 ∧ g.1 1 1 = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    obtain ⟨h0, h1, h2⟩ := hg
    obtain ⟨h0', h1', h2'⟩ := hh
    change (g * h).1 0 0 = 1 ∧ (g * h).1 1 0 = 0 ∧ (g * h).1 1 1 = 1
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, *]
  inv_mem' {g} hg := by
    obtain ⟨h0, h1, h2⟩ := hg
    change (g⁻¹).1 0 0 = 1 ∧ (g⁻¹).1 1 0 = 0 ∧ (g⁻¹).1 1 1 = 1
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [*]

/-- A matrix is upper triangular if and only if all regular functions that vanish on the Borel
subgroup vanish at it. -/
theorem mem_upperTriangular_iff (g : SL(2, R)) : g ∈ upperTriangular R ↔
    ∀ f : regularFunctions datum, (∀ b ∈ borel datum ℚ, f.1 b = 0) → regularValue g f = 0 := by
  constructor
  · intro (hg : _ = _) f hf
    obtain ⟨P, rfl⟩ := toRegular_surjective f
    have hd := g.2
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
    rw [regularValue_toRegular, polyValue, hg]
    refine evalAt_upper_eq_zero (fun a b d h ↦ ?_) hd
    obtain ⟨γ, rfl, rfl, h0, rfl⟩ := exists_matrixRep (a := a) (b := b) (c := 0) (d := d)
      (by rw [h, mul_zero, sub_zero])
    have := hf γ ((mem_borel ℚ).2 h0)
    change polynomialFunction P γ = 0 at this
    rwa [polynomialFunction_apply, h0] at this
  · intro h
    have := h (toRegular (X 2)) fun b hb ↦ (congrFun (polynomialFunction_X 2) b).trans
      ((mem_borel ℚ).1 hb)
    rwa [regularValue_toRegular, polyValue_X] at this

/-- A matrix is unipotent and upper triangular if and only if all regular functions that vanish on
the unipotent radical vanish at it. -/
theorem mem_upperUnipotent_iff (g : SL(2, R)) : g ∈ upperUnipotent R ↔
    ∀ f : regularFunctions datum, (∀ b ∈ unipotentRadical datum ℚ, f.1 b = 0) →
      regularValue g f = 0 := by
  constructor
  · intro hg f hf
    obtain ⟨h0, h1, h2⟩ := hg
    obtain ⟨P, rfl⟩ := toRegular_surjective f
    rw [regularValue_toRegular, polyValue, h0, h1, h2]
    refine evalAt_unipotent_eq_zero (fun b ↦ ?_) _
    obtain ⟨γ, h0, rfl, h1, h2⟩ := exists_matrixRep (a := 1) (b := b) (c := 0) (d := 1) (by simp)
    have := hf γ ((mem_unipotentRadical ℚ).2 ⟨h0, h1, h2⟩)
    change polynomialFunction P γ = 0 at this
    rwa [polynomialFunction_apply, h0, h1, h2] at this
  · intro h
    have h0 (i : Fin 4) (n : ℤ) (hi : ∀ b ∈ unipotentRadical datum ℚ,
        ![matrixRep ℚ b 0 0, matrixRep ℚ b 0 1, matrixRep ℚ b 1 0, matrixRep ℚ b 1 1] i = n) :
        ![g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1] i = n := by
      have := h (toRegular (X i) - n) fun b hb ↦ by
        change polynomialFunction (X i) b - (n : datum.MinimalKacMoodyGroup ℚ → ℚ) b = 0
        rw [polynomialFunction_X]
        exact sub_eq_zero.2 (hi b hb)
      rwa [map_sub, map_intCast, regularValue_toRegular, polyValue_X, sub_eq_zero] at this
    refine ⟨?_, ?_, ?_⟩
    · simpa using h0 0 1 fun b hb ↦ by simpa using ((mem_unipotentRadical ℚ).1 hb).1
    · simpa using h0 2 0 fun b hb ↦ by simpa using ((mem_unipotentRadical ℚ).1 hb).2.1
    · simpa using h0 3 1 fun b hb ↦ by simpa using ((mem_unipotentRadical ℚ).1 hb).2.2

/-- The value of a regular function at a rational point. -/
theorem regularValue_toSL (g : datum.MinimalKacMoodyGroup ℚ) (f : regularFunctions datum) :
    regularValue (toSL ℚ g) f = f.1 g := by
  obtain ⟨P, rfl⟩ := toRegular_surjective f
  exact (regularValue_toRegular (toSL ℚ g) P).trans (polynomialFunction_apply P g).symm

/-- The minimal group, with the rational numbers in another universe. -/
def toSLLift : datum.MinimalKacMoodyGroup ℚ →* SL(2, ULift.{u} ℚ) :=
  (Matrix.SpecialLinearGroup.map (ULift.ringEquiv.{0, u} (R := ℚ)).symm.toRingHom).comp (toSL ℚ)

theorem regularValue_toSLLift (g : datum.MinimalKacMoodyGroup ℚ) (f : regularFunctions datum) :
    regularValue (toSLLift.{u} g) f = ⟨f.1 g⟩ := by
  rw [toSLLift, MonoidHom.comp_apply, regularValue_map, RingHom.comp_apply, regularValue_toSL]
  rfl

/-- The functor `R ↦ SL₂(R)`. -/
def functorSL : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := .of SL(2, R)
  map φ := GrpCat.ofHom (Matrix.SpecialLinearGroup.map φ.hom)

/-- `SL₂` is an integral Kac–Moody group of type `A₁`. -/
def integral : IntegralKacMoodyGroup.{u} datum where
  functor := functorSL
  value g := regularValue g
  value_map φ g := regularValue_map φ.hom g
  value_injective R := regularValue_injective
  mem_range_value {R} χ := by
    refine ⟨fun _ ↦ ⟨[()], fun f hf ↦ ?_⟩, fun _ ↦ exists_regularValue_eq χ⟩
    rw [schubertPiece_singleton] at hf
    rw [show f = 0 from Subtype.ext (funext fun g ↦ hf g (Set.mem_univ g)), map_zero]
  ofMinimal := toSLLift
  value_ofMinimal := regularValue_toSLLift
  borel R := upperTriangular R
  mem_borel g := mem_upperTriangular_iff g
  unipotentRadical R := upperUnipotent R
  mem_unipotentRadical g := mem_upperUnipotent_iff g

end ComplementaryLemmas.TypeA1
