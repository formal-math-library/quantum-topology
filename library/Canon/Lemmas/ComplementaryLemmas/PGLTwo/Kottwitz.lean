/-
Kottwitz's homomorphism for `PGL₂`.
-/
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Parity
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Rational
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.UniversalCocharacter
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Valuation
import Canon.Lemmas.ComplementaryLemmas.PGLTwo.Descent

/-!
# Kottwitz's homomorphism for `PGL₂`

It is the valuation of the determinant modulo two: this is a homomorphism with the required values,
and the only one.

* `ComplementaryLemmas.PGLTwo.splitting`: the splitting of `PGL₂` by the diagonal torus.
* `ComplementaryLemmas.PGLTwo.isKottwitzHom_detValuation`: existence.
* `ComplementaryLemmas.PGLTwo.eq_detValuation`: uniqueness.
-/

noncomputable section

namespace ComplementaryLemmas.PGLTwo

open CategoryTheory HopfAlgebra Kottwitz Matrix MatrixGroups TensorProduct

variable (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]

/-- The group functor `PGL₂` over `F`. -/
abbrev group : CommAlgCat.{0} F ⥤ GrpCat.{0} := convPointsFunctor F (Coord F)

/-- The splitting of `PGL₂` by the diagonal torus. -/
def splitting : GeometricSplitting (group F) Ω (Fin 2) ℤ ℤ where
  isCorepresentable := (corepresentableBy F (Coord F)).isCorepresentable
  coord := Coord Ω
  split := splitReductiveGroup Ω
  points R := baseChange F Ω R
  points_map R _ _ _ _ _ _ _ _ _ φ x :=
    baseChange_pointsMap F Ω R (φ.restrictScalars F) φ (fun _ => rfl) x

/-- The cocharacter `y` is `z ↦ diag(z ^ y, 1)`. -/
theorem ptMat_cocharacterValue (y : ℤ) (z : Ωˣ) :
    ptMat Ω ((splitting F Ω).cocharacterValue y z) = glSquare (PGLTwo.diagonal (z ^ y)) := by
  refine (ptMat_baseChange Ω F Ω _).trans ?_
  refine Eq.trans ?_ (ptMat_ofGL Ω (PGLTwo.diagonal (z ^ y)))
  exact congrArg (ptMat Ω) (torusPoint_cocharacterPoint Ω y z)

/-- The class of the cocharacter `z ↦ diag(z, 1)`. -/
abbrev generator : (splitting F Ω).FundamentalCoinvariants :=
  (splitting F Ω).split.rootDatum.cocharacterImage (splitting F Ω).cocharacterGaloisRep 1

section Induced

variable {F Ω} {L E : Type} [Field L] [Algebra F L] [Algebra L Ω] [IsScalarTower F L Ω] [Field E]
  [Algebra L E] [FiniteDimensional L E] [IsGalois L E] [Algebra E Ω] [IsScalarTower L E Ω]
  [Infinite E] {μ : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra E R] [IsScalarTower L E R],
    Rˣ →* (E ⊗[L] R)ˣ}

/-- A homomorphism from an induced torus to `PGL₂` whose cocharacter over `Ω` is `y` sends `x` to
the class of a matrix whose determinant is the norm of `x ^ y`. -/
theorem exists_ofGL_eq_app (f : InducedTorusHom (group F) L E)
    (hμ : AlgebraicTorus.IsUniversalCocharacter μ) {y : ℤ}
    (hy : (splitting F Ω).IsConjCocharacter (fun z => f.app Ω (μ Ω z)) y) (x : Eˣ) :
    ∃ m : GL (Fin 2) L, ofGL F m = f.app L (Units.map
        ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] L) : E →* E ⊗[L] L) x) ∧
      (m.det : L) = Algebra.norm L ((x ^ y : Eˣ) : E) := by
  let : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨p, hp⟩ := hy
  obtain ⟨g, hg⟩ := (isSquare_ptMat Ω p).exists_glSquare
  obtain rfl : ofGL F g = p := ptMat_injective Ω ((ptMat_ofGL F g).trans hg)
  let φ : (E ⊗[L] E)ˣ →* Matrix Pair Pair E := (ptMat E).comp (f.app E)
  let t (σ : E ≃ₐ[L] E) (z : Eˣ) : (E ⊗[L] E)ˣ :=
    Units.map (Algebra.TensorProduct.map (AlgHom.id L E) σ.toAlgHom : E ⊗[L] E →* E ⊗[L] E) (μ E z)
  have ht₁ (z : Eˣ) : t 1 z = μ E z :=
    Units.ext (congrArg (fun f : E ⊗[L] E →ₐ[L] E ⊗[L] E => f (μ E z : E ⊗[L] E))
      Algebra.TensorProduct.map_id)
  have ht (σ : E ≃ₐ[L] E) (z : Eˣ) : φ (t σ z) = (φ (t 1 z)).map σ := by
    rw [ht₁]
    exact (congrArg (ptMat E) (f.natural E E σ.toAlgHom (μ E z)).symm).trans
      (ptMat_pointsMap E _ _)
  have h (z : Eˣ) : (φ (t 1 z)).map (algebraMap E Ω) =
      glSquare (g * PGLTwo.diagonal (Units.map (algebraMap E Ω) (z ^ y)) * g⁻¹) := by
    have h₁ := (f.natural E Ω (IsScalarTower.toAlgHom L E Ω) (μ E z)).trans
      (congrArg (f.app Ω) (map_universal hμ (Algebra.ofId E Ω) z))
    rw [ht₁, map_zpow]
    refine (congrArg (ptMat Ω) (h₁.trans (hp _))).trans ((map_mul (ptMat Ω) _ _).trans ?_)
    refine (congrArg₂ (· * ·) (map_mul (ptMat Ω) _ _)
      (congrArg (ptMat Ω) (map_inv (ofGL F) g).symm)).trans ?_
    rw [ptMat_ofGL, ptMat_ofGL, map_mul, map_mul]
    exact congrArg (glSquare g * · * glSquare g⁻¹) (ptMat_cocharacterValue F Ω y _)
  obtain ⟨m, hm, hd⟩ := exists_glSquare_eq_prod φ t (fun x => isSquare_ptMat E _) ht g y h x
  refine ⟨m, ptMat_injective L ?_, hd⟩
  rw [ptMat_ofGL]
  refine Matrix.map_injective (algebraMap L E).injective (hm.trans ?_)
  have h₁ := f.natural L E (Algebra.ofId L E) (Units.map
    ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] L) : E →* E ⊗[L] L) x)
  refine (congrArg φ ((includeLeft_eq_prod hμ x).symm.trans ?_)).trans
    (congrArg (ptMat E) h₁.symm)
  exact Units.ext ((Algebra.TensorProduct.map_tmul (AlgHom.id L E) (Algebra.ofId L E) (x : E)
    1).trans (congrArg _ (map_one (Algebra.ofId L E)))).symm

end Induced

/-- The class of the cocharacter `y` is `y` times the generator. -/
theorem cocharacterImage_eq (y : ℤ) : (splitting F Ω).split.rootDatum.cocharacterImage
    (splitting F Ω).cocharacterGaloisRep y = y • generator F Ω :=
  (congrArg (Submodule.mkQ _) (mul_one y).symm).trans (map_smul (Submodule.mkQ _) y 1)

/-- The coroots are even. -/
theorem even_coroot (i : Fin 2) : Even ((splitting F Ω).split.rootDatum.coroot i) := by
  fin_cases i
  · exact (even_two : Even (2 : ℤ))
  · exact (even_two : Even (2 : ℤ)).neg

/-- The group `π₁(PGL₂)_Γ` is not zero. -/
theorem generator_ne_zero : generator F Ω ≠ 0 :=
  cocharacterImage_ne_zero (splitting F Ω) (even_coroot F Ω) odd_one

/-- The group `π₁(PGL₂)_Γ` has two elements. -/
theorem two_smul_generator : (2 : ℤ) • generator F Ω = 0 :=
  (map_smul (Submodule.mkQ _) (2 : ℤ) (1 : ℤ)).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)))

/-- The fraction field of a discrete valuation ring is infinite. -/
theorem infinite_fractionField (A L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field L] [Algebra A L] [IsFractionRing A L] : Infinite L :=
  have : Infinite A := not_finite_iff_infinite.1 fun _ =>
    IsDiscreteValuationRing.not_isField A (Finite.isField_of_domain A)
  .of_injective _ (IsFractionRing.injective A L)

section Valuation

variable {F} (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {L : Type} [Field L]
  [Algebra A L] [IsFractionRing A L]

/-- The valuation of the determinant of an invertible matrix modulo two. -/
def glValuation : GL (Fin 2) L →* Multiplicative (splitting F Ω).FundamentalCoinvariants :=
  ((zmultiplesHom _ (generator F Ω)).toMultiplicative.comp (valuation A L)).comp
    GeneralLinearGroup.det

/-- It is zero on scalar matrices. -/
theorem glValuation_scalar (u : Lˣ) :
    glValuation (F := F) Ω A (GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  have h : glValuation (F := F) Ω A (GeneralLinearGroup.scalar (Fin 2) u) =
      .ofAdd ((valuation A L (u ^ 2)).toAdd • generator F Ω) :=
    congrArg (fun z => Multiplicative.ofAdd ((valuation A L z).toAdd • generator F Ω))
      ((GeneralLinearGroup.det_scalar u).trans (congrArg (u ^ ·) (Fintype.card_fin 2)))
  rw [h, map_pow, toAdd_pow, nsmul_eq_mul, mul_comm, mul_smul, Nat.cast_ofNat,
    two_smul_generator, smul_zero, ofAdd_zero]

variable [Algebra F L]

/-- The valuation of the determinant modulo two, on the points of `PGL₂`. -/
def detValuation :
    (group F).obj (.of F L) →* Multiplicative (splitting F Ω).FundamentalCoinvariants :=
  (ProjGenLinGroup.lift (glValuation Ω A) (MonoidHom.ext (glValuation_scalar Ω A))).comp
    (ofPGL F (R := L)).symm.toMonoidHom

/-- Its value at the class of an invertible matrix. -/
theorem detValuation_ofGL (g : GL (Fin 2) L) : (detValuation Ω A (ofGL F g)).toAdd =
    (valuation A L g.det).toAdd • generator F Ω :=
  congrArg (fun p => (ProjGenLinGroup.lift (glValuation Ω A)
    (MonoidHom.ext (glValuation_scalar Ω A)) p).toAdd)
      ((ofPGL F).symm_apply_apply (ProjGenLinGroup.mk g))

variable [Algebra L Ω] [IsScalarTower F L Ω]

/-- The valuation of the determinant modulo two is Kottwitz's homomorphism for `PGL₂`. -/
theorem isKottwitzHom_detValuation : (splitting F Ω).IsKottwitzHom A
    fun g : (group F).obj (.of F L) => (detValuation Ω A g).toAdd where
  map_mul g h := congrArg Multiplicative.toAdd (map_mul (detValuation Ω A) g h)
  map_induced E _ _ _ _ _ _ f μ hμ y hy x ϖ n u hϖ hx := by
    have : Infinite L := infinite_fractionField A L
    have : Infinite E := .of_injective _ (algebraMap L E).injective
    obtain ⟨m, hm, hd⟩ := exists_ofGL_eq_app f hμ hy x
    have hd' : m.det = Units.map (Algebra.norm L : E →* L) x ^ y :=
      Units.ext (hd.trans (congrArg Units.val (map_zpow (Units.map (Algebra.norm L : E →* L)) x y)))
    rw [← hm, detValuation_ofGL, hd', map_zpow, valuation_eq hϖ hx, toAdd_zpow, toAdd_ofAdd,
      smul_eq_mul, mul_comm, mul_smul]
    exact congrArg (n • ·) (cocharacterImage_eq F Ω y).symm

end Valuation

section Unique

/-- A homomorphism from `GL₂` to a commutative group depends only on the determinant. -/
theorem map_eq_map_diagonal {L M : Type} [Field L] [Infinite L] [CommGroup M]
    (φ : GL (Fin 2) L →* M) (g : GL (Fin 2) L) : φ g = φ (PGLTwo.diagonal g.det) := by
  obtain ⟨a, ha⟩ := exists_zpow_sq_ne_one (E := L) one_ne_zero
  rw [zpow_one] at ha
  have h : (g * (PGLTwo.diagonal g.det)⁻¹).det = 1 := by
    rw [map_mul, map_inv, det_diagonal, mul_inv_cancel]
  have h₁ : φ (SpecialLinearGroup.toGL ⟨(g * (PGLTwo.diagonal g.det)⁻¹).val,
      congrArg Units.val h⟩) = 1 :=
    Abelianization.commutator_subset_ker (φ.comp SpecialLinearGroup.toGL)
      (SL2.commutator_eq_top a.ne_zero (fun e => ha (Units.ext e)) ▸ Subgroup.mem_top _)
  have h₂ : SpecialLinearGroup.toGL ⟨(g * (PGLTwo.diagonal g.det)⁻¹).val, congrArg Units.val h⟩ =
      g * (PGLTwo.diagonal g.det)⁻¹ := Units.ext rfl
  rwa [h₂, map_mul, map_inv, mul_inv_eq_one] at h₁

variable {F Ω} {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {L : Type} [Field L]
  [Algebra A L] [IsFractionRing A L] [Algebra F L] [Algebra L Ω] [IsScalarTower F L Ω]
  {κ : (group F).obj (.of F L) → (splitting F Ω).FundamentalCoinvariants}

/-- The image of `diag(x, 1)`. -/
theorem map_diagonal {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Rˣ) :
    GeneralLinearGroup.map φ (PGLTwo.diagonal x) = PGLTwo.diagonal (Units.map φ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PGLTwo.diagonal]

/-- **Kottwitz's homomorphism for `PGL₂` is the valuation of the determinant modulo two.** -/
theorem eq_detValuation (hκ : (splitting F Ω).IsKottwitzHom A κ) (g : GL (Fin 2) L) :
    κ (ofGL F g) = (valuation A L g.det).toAdd • generator F Ω := by
  have : Infinite L := infinite_fractionField A L
  let φ : GL (Fin 2) L →* Multiplicative (splitting F Ω).FundamentalCoinvariants :=
    MonoidHom.mk' (fun g => .ofAdd (κ (ofGL F g))) fun g h =>
      congrArg Multiplicative.ofAdd ((congrArg κ (map_mul (ofGL F) g h)).trans (hκ.map_mul _ _))
  refine (congrArg Multiplicative.toAdd (map_eq_map_diagonal φ g)).trans ?_
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, hz⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ
    g.det.ne_zero
  rw [valuation_eq hϖ hz]
  refine map_cocharacter hκ (fun R _ _ _ _ => (ofGL F).comp PGLTwo.diagonal) ?_
    ⟨1, fun z => ?_⟩ hϖ hz
  · intro R S _ _ _ _ _ _ _ _ φ x
    exact (pointsMap_ofGL F (φ.restrictScalars F) (PGLTwo.diagonal x)).trans
      (congrArg (ofGL F) (map_diagonal _ x))
  · rw [one_mul, inv_one, mul_one]
    refine ptMat_injective Ω (Eq.trans ?_ (ptMat_cocharacterValue F Ω 1 z).symm)
    rw [zpow_one]
    exact ptMat_ofGL F (PGLTwo.diagonal z)

end Unique

end ComplementaryLemmas.PGLTwo
