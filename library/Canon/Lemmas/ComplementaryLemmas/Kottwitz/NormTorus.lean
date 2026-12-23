import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant

/-!
# The torus of elements of norm one in a quadratic extension

For `d` in a field `F`, the elements of norm one in `R[√d]`, for the `F`-algebras `R`, form a torus
of dimension one; over a field with a square root of `d` it is `𝔾_m`.
-/

open CategoryTheory HopfAlgebra TensorProduct

noncomputable section

namespace ComplementaryLemmas.Kottwitz.NormTorus

/-- The quadratic algebra `R[√d]`. -/
abbrev Quadratic {F : Type} [CommRing F] (d : F) (R : Type) [CommRing R] [Algebra F R] : Type :=
  QuadraticAlgebra R (algebraMap F R d) 0

section Map

variable {F : Type} [CommRing F] (d : F) {R S : Type} [CommRing R] [Algebra F R] [CommRing S]
  [Algebra F S]

/-- The map `R[√d] → S[√d]`. -/
def map (φ : R →ₐ[F] S) : Quadratic d R →+* Quadratic d S where
  toFun z := ⟨φ z.re, φ z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one φ) (map_zero φ)
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

theorem norm_map (φ : R →ₐ[F] S) (z : Quadratic d R) :
    (map d φ z).norm = φ z.norm := by
  simp [map, QuadraticAlgebra.norm_def]

end Map

variable {F : Type} [Field F] (d : F)

/-- The torus of elements of norm one in `F(√d)`. -/
def group : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Units.map (QuadraticAlgebra.norm : Quadratic d R →* R)).ker
  map {R S} f := GrpCat.ofHom (((Units.map (map d f.hom : Quadratic d R →* Quadratic d S)).comp
    (Subgroup.subtype _)).codRestrict _ fun z => Units.ext (by
      have h := congrArg Units.val z.2
      exact (norm_map d f.hom _).trans ((congrArg f.hom h).trans (map_one _))))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))

/-- The point of the torus given by an element of norm one. -/
def ofNorm {R : Type} [CommRing R] [Algebra F R] (z : Quadratic d R) (h : z.norm = 1) :
    (Units.map (QuadraticAlgebra.norm : Quadratic d R →* R)).ker :=
  ⟨⟨z, star z, by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one], by
    rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]⟩, Units.ext h⟩

/-- The point `-1` of the torus. -/
def negOne (R : Type) [CommRing R] [Algebra F R] :
    (Units.map (QuadraticAlgebra.norm : Quadratic d R →* R)).ker :=
  ofNorm d (-1) (by rw [QuadraticAlgebra.norm_neg, map_one])

section Universal

open MvPolynomial in
/-- The equation `x² - d y² = 1` of the torus. -/
def equation : MvPolynomial (Fin 2) F := X 0 * X 0 - C d * X 1 * X 1 - 1

/-- The functions on the torus. -/
abbrev Coord : Type := MvPolynomial (Fin 2) F ⧸ Ideal.span {equation d}

/-- The class of a polynomial. -/
abbrev mk : MvPolynomial (Fin 2) F →ₐ[F] Coord d := Ideal.Quotient.mkₐ F _

/-- The pair of the coordinates is the universal point of the torus. -/
def universalPoint : CommAlgCat.UniversalPoint (group d) (Coord d) where
  point := ofNorm d ⟨mk d (.X 0), mk d (.X 1)⟩ <| by
    have h : mk d (.X 0 * .X 0 - .C d * .X 1 * .X 1 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [map_sub, map_one, sub_eq_zero, map_sub, map_mul, map_mul, map_mul] at h
    refine Eq.trans ?_ h
    rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero]
    rfl
  bijective C := by
    constructor
    · intro f g h
      have h' := congrArg (fun z : (Units.map (QuadraticAlgebra.norm : Quadratic d C →* C)).ker =>
        (z.1.1 : Quadratic d C)) h
      refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_))
      fin_cases i
      · exact congrArg QuadraticAlgebra.re h'
      · exact congrArg QuadraticAlgebra.im h'
    · intro g
      let z : Quadratic d C := (show (Units.map (QuadraticAlgebra.norm :
        Quadratic d C →* C)).ker from g).1.1
      have hz : z.norm = 1 := congrArg Units.val (show (Units.map (QuadraticAlgebra.norm :
        Quadratic d C →* C)).ker from g).2
      rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero] at hz
      refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![z.re, z.im]) ?_), ?_⟩
      · intro a ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        have h : MvPolynomial.aeval ![z.re, z.im] (equation d) = 0 := by
          simp only [equation, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
            MvPolynomial.algHom_C, Matrix.cons_val_zero, Matrix.cons_val_one, hz, sub_self]
        rw [map_mul, h, mul_zero]
      · refine Subtype.ext (Units.ext (QuadraticAlgebra.ext ?_ ?_))
        · exact MvPolynomial.aeval_X _ 0
        · exact MvPolynomial.aeval_X _ 1

end Universal

section Splitting

variable {Ω : Type} [Field Ω] [Algebra F Ω] {s : Ω}

section Equiv

variable (R : Type) [CommRing R] [Algebra F R] [Algebra Ω R] [IsScalarTower F Ω R]

/-- The map `x + y √d ↦ x + y s`. -/
def evalRoot (hs : s * s = algebraMap F Ω d) : Quadratic d R →ₐ[R] R :=
  QuadraticAlgebra.lift ⟨algebraMap Ω R s, by
    rw [← map_mul, hs, ← IsScalarTower.algebraMap_apply, zero_smul, add_zero, smul_eq_mul, mul_one]⟩

variable (hs : s * s = algebraMap F Ω d)

theorem evalRoot_apply (z : Quadratic d R) :
    evalRoot d R hs z = z.re + z.im * algebraMap Ω R s := by
  simp [evalRoot]

/-- Over `Ω ∋ √d` the torus is `𝔾_m`. -/
def torusEquiv (h : (2 : Ω) * s ≠ 0) :
    (Units.map (QuadraticAlgebra.norm : Quadratic d R →* R)).ker ≃* Rˣ :=
  MulEquiv.ofBijective ((Units.map (evalRoot d R hs : Quadratic d R →* R)).comp
    (Subgroup.subtype _)) <| by
    obtain ⟨q, h2⟩ : ∃ q, q * (2 * algebraMap Ω R s) = 1 := ⟨algebraMap Ω R (2 * s)⁻¹, by
      rw [← map_ofNat (algebraMap Ω R) 2, ← map_mul, ← map_mul, inv_mul_cancel₀ h, map_one]⟩
    have hd : algebraMap Ω R s * algebraMap Ω R s = algebraMap F R d := by
      rw [← map_mul, hs, ← IsScalarTower.algebraMap_apply]
    constructor
    · intro z w e
      have hz : (z.1.1 : Quadratic d R).norm = 1 := congrArg Units.val z.2
      have hw : (w.1.1 : Quadratic d R).norm = 1 := congrArg Units.val w.2
      have e' : evalRoot d R hs z.1.1 = evalRoot d R hs w.1.1 := congrArg Units.val e
      rw [evalRoot_apply, evalRoot_apply] at e'
      rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero] at hz hw
      have h3 : z.1.1.re - z.1.1.im * algebraMap Ω R s =
          w.1.1.re - w.1.1.im * algebraMap Ω R s := by
        linear_combination (w.1.1.re - w.1.1.im * algebraMap Ω R s) *
            (hz - z.1.1.im * z.1.1.im * hd) - (z.1.1.re - z.1.1.im * algebraMap Ω R s) *
            (hw - w.1.1.im * w.1.1.im * hd) - (z.1.1.re - z.1.1.im * algebraMap Ω R s) *
            (w.1.1.re - w.1.1.im * algebraMap Ω R s) * e'
      have him : z.1.1.im = w.1.1.im := by
        linear_combination q * (e' - h3) - (z.1.1.im - w.1.1.im) * h2
      refine Subtype.ext (Units.ext (QuadraticAlgebra.ext ?_ him))
      rw [him] at e'
      exact add_right_cancel e'
    · intro u
      refine ⟨ofNorm d ⟨algebraMap Ω R s * q * (u + (u⁻¹ : Rˣ)), q * (u - (u⁻¹ : Rˣ))⟩ ?_,
        Units.ext ((evalRoot_apply d R hs _).trans (?_ : algebraMap Ω R s * q * (u + (u⁻¹ : Rˣ)) +
          q * (u - (u⁻¹ : Rˣ)) * algebraMap Ω R s = u))⟩
      · rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero, ← hd]
        linear_combination (4 * (algebraMap Ω R s * q) ^ 2) * u.mul_inv +
          (q * (2 * algebraMap Ω R s) + 1) * h2
      · linear_combination (u : R) * h2

theorem torusEquiv_apply (h : (2 : Ω) * s ≠ 0)
    (z : (Units.map (QuadraticAlgebra.norm : Quadratic d R →* R)).ker) :
    (torusEquiv d R hs h z : R) = z.1.1.re + z.1.1.im * algebraMap Ω R s :=
  evalRoot_apply d R hs z.1.1

end Equiv

variable (hs : s * s = algebraMap F Ω d) (h : (2 : Ω) * s ≠ 0)

theorem torusEquiv_map {R S : Type} [CommRing R] [Algebra F R] [Algebra Ω R] [IsScalarTower F Ω R]
    [CommRing S] [Algebra F S] [Algebra Ω S] [IsScalarTower F Ω S] (φ : R →ₐ[Ω] S)
    (g : (group d).obj (.of F R)) :
    torusEquiv d S hs h (((group d).map (CommAlgCat.ofHom (φ.restrictScalars F))).hom g) =
      Units.map (φ : R →* S) (torusEquiv d R hs h g) := by
  refine Units.ext ((torusEquiv_apply d S hs h _).trans ?_)
  refine Eq.trans ?_ (congrArg φ (torusEquiv_apply d R hs h g)).symm
  rw [map_add, map_mul, φ.commutes]
  rfl

end Splitting

end ComplementaryLemmas.Kottwitz.NormTorus
