import Canon.Lemmas.BMW.BaseChange
import Canon.Lemmas.BMW.MarkovTrace
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Markov families over the field of rational functions in the two parameters

## Descent from specialisations of the parameters

Let `K` be the fraction field of a domain `A` and let `φ m : A →+* F`, for `m : ℕ`, be ring
homomorphisms into a field such that every nonzero element of `A` is killed by only finitely many
of them.  `BMWAlgebraB.IsMarkovFamily.exists_of_specialisations` shows that Markov families on
the Birman–Murakami–Wenzl algebras over `F`, one for the image of the parameters under each
`φ m`, give a Markov family over `K`.

The proof uses no linear system.  The families over `F` assemble over the product ring `ℕ → F`;
pushing the values to the ring `L` of germs at the cofinite filter and extending scalars gives a
family over `L`; every nonzero element of `A` becomes a unit of `L`, so `K` maps to `L` and the
family pulls back to `K` with values in `L`; finally a `K`-linear retraction of `L` onto `K`
brings the values back to `K`.

`BMWAlgebraB.finite_setOf_eval₂_eq_zero` is the density statement used to check the hypothesis
for points `(a m, z₀)` with `z₀` fixed and `a m` pairwise distinct.

## The field of rational functions

Let `K` be a field of fractions of the polynomial ring in two variables over `ℚ` and let `a`, `z`
be the images of the variables.

* `BMWAlgebraB.exists_isMarkovFamily_fractionRing`: the Birman–Murakami–Wenzl algebras over `K`
  with parameters `a`, `z` have a Markov family.  It is obtained from the Markov families over the
  complex numbers of `Canon.Lemmas.BMW.MarkovTrace` by the descent theorem: the points
  `(a m, z₀)` of the complex plane at which those families live have pairwise distinct first
  coordinates and a transcendental second coordinate, so a nonzero polynomial vanishes at only
  finitely many of them.
* `BMWAlgebraB.delta_ne_zero_of_fractionRing`: the loop value is not zero in `K`.
-/

section DescentOfFamilies

open scoped TensorProduct
open Filter

namespace BMWAlgebraB

universe u v

section Germ

variable {α : Type*} {F : Type*} [Field F] {l : Filter α}

/-- The germ of a function into a field that is eventually nonzero is a unit of the ring of
germs. -/
theorem isUnit_germ_of_eventually_ne (f : α → F) (h : ∀ᶠ x in l, f x ≠ 0) :
    IsUnit (f : l.Germ F) := by
  refine IsUnit.of_mul_eq_one (b := ((fun x => (f x)⁻¹ : α → F) : l.Germ F)) ?_
  rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [h] with x hx
  simp [hx]

/-- A family of ring homomorphisms from a domain `A` into a field `F`, such that every nonzero
element is eventually sent to a nonzero element, induces a ring homomorphism from the fraction
field of `A` to the ring of germs, sending `d` in `A` to the germ of its images. -/
theorem exists_ringHom_germ {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (φ : α → A →+* F)
    (h : ∀ d : A, d ≠ 0 → ∀ᶠ x in l, φ x d ≠ 0) :
    ∃ ι : K →+* l.Germ F,
      ∀ d : A, ι (algebraMap A K d) = ((fun x => φ x d : α → F) : l.Germ F) := by
  let Φ : A →+* l.Germ F := (Germ.coeRingHom l).comp (RingHom.pi φ)
  have hΦ : ∀ y : nonZeroDivisors A, IsUnit (Φ y) := fun y =>
    isUnit_germ_of_eventually_ne _ (h y (nonZeroDivisors.ne_zero y.2))
  exact ⟨IsLocalization.lift hΦ, fun d => IsLocalization.lift_eq hΦ d⟩

/-- Over a field, a nontrivial algebra has a linear retraction onto the scalars that sends `1`
to `1`. -/
theorem exists_linear_retraction (K L : Type*) [Field K] [Ring L] [Algebra K L] [Nontrivial L] :
    ∃ r : L →ₗ[K] K, r 1 = 1 := by
  obtain ⟨g, hg⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

/-- A nonzero polynomial over a field vanishes at only finitely many terms of an injective
sequence in an extension field. -/
theorem finite_setOf_eval₂_eq_zero {k F : Type*} [Field k] [Field F] (j : k →+* F) (a : ℕ → F)
    (ha : Function.Injective a) (d : Polynomial k) (hd : d ≠ 0) :
    {m | Polynomial.eval₂ j (a m) d = 0}.Finite := by
  have hd' : d.map j ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).2 hd
  have hfin : {x : F | (d.map j).IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hd'
  refine (hfin.preimage ha.injOn).subset ?_
  intro m hm
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using hm

end Germ

section Descent

variable {A : Type*} {K : Type u} {F : Type v} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field F]

/-- Descent of Markov families from specialisations.  Let `K` be the fraction field of a domain
`A`, with parameters `a`, `z` coming from elements `a₀`, `z₀` of `A`, and let `φ m : A →+* F` be
ring homomorphisms to a field such that every nonzero element of `A` is sent to zero by only
finitely many of them.  If the Birman–Murakami–Wenzl algebras over `F` have a Markov family for
the images of the parameters under every `φ m`, then those over `K` have a Markov family for `a`
and `z`. -/
theorem IsMarkovFamily.exists_of_specialisations (a z : Kˣ) (a₀ z₀ : A)
    (ha : algebraMap A K a₀ = a) (hz : algebraMap A K z₀ = z)
    (φ : ℕ → A →+* F) (am zm : ℕ → Fˣ) (hφa : ∀ m, φ m a₀ = am m) (hφz : ∀ m, φ m z₀ = zm m)
    (hdense : ∀ d : A, d ≠ 0 → ∀ᶠ m in cofinite, φ m d ≠ 0)
    (h : ∀ m, ∃ τ : ∀ n, BMWAlgebraB F (am m) (zm m) n →ₗ[F] F, IsMarkovFamily (am m) (zm m) τ) :
    ∃ τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K, IsMarkovFamily a z τ := by
  obtain ⟨τP, hτP⟩ := IsMarkovFamily.exists_pi am zm h
  let L := Germ (cofinite : Filter ℕ) F
  let π : (ℕ → F) →+* L := Germ.coeRingHom _
  let _ : Algebra (ℕ → F) L := π.toAlgebra
  have h1 := hτP.comp_linearMap (Algebra.linearMap (ℕ → F) L)
    (by rw [Algebra.linearMap_apply, map_one])
  obtain ⟨τL, hτL⟩ := h1.exists_baseChange (S := L)
  obtain ⟨ι, hι⟩ := exists_ringHom_germ (K := K) (l := cofinite) φ hdense
  let _ : Algebra K L := ι.toAlgebra
  have haL : Units.map (algebraMap (ℕ → F) L : (ℕ → F) →* L) (MulEquiv.piUnits.symm am) =
      Units.map (ι : K →* L) a := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_coe]
    rw [← ha, hι]
    exact congrArg (fun f : ℕ → F => (f : L)) (funext fun m => (hφa m).symm)
  have hzL : Units.map (algebraMap (ℕ → F) L : (ℕ → F) →* L) (MulEquiv.piUnits.symm zm) =
      Units.map (ι : K →* L) z := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_coe]
    rw [← hz, hι]
    exact congrArg (fun f : ℕ → F => (f : L)) (funext fun m => (hφz m).symm)
  have h2 : ∃ τ' : ∀ n, BMWAlgebraB L (Units.map (ι : K →* L) a) (Units.map (ι : K →* L) z) n →ₗ[L]
      L, IsMarkovFamily _ _ τ' := by
    rw [← haL, ← hzL]; exact ⟨τL, hτL⟩
  obtain ⟨τL', hτL'⟩ := h2
  obtain ⟨τK, hτK⟩ := hτL'.exists_of_ringHom ι a z (fun r m => by rw [Algebra.smul_def]; rfl)
  obtain ⟨r, hr⟩ := exists_linear_retraction K L
  exact ⟨_, hτK.comp_linearMap r hr⟩

end Descent

end BMWAlgebraB

end DescentOfFamilies

section RationalFunctions

open MvPolynomial

namespace BMWAlgebraB

/-- Evaluation of a polynomial in two variables at a point, as evaluation of a polynomial in the
first variable whose coefficients are evaluated at the second coordinate. -/
theorem eval₂_pair_eq (x y : ℂ) (d : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![x, y] d =
      Polynomial.eval x ((finSuccEquiv ℚ 1 d).map
        (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun _ : Fin 1 => y))) := by
  have h : (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![x, y]) =
      ((Polynomial.evalRingHom x).comp
        (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun _ : Fin 1 => y)))).comp
          (finSuccEquiv ℚ 1 : MvPolynomial (Fin 2) ℚ →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 : (finSuccEquiv ℚ 1) (C r) = Polynomial.C (C r) := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      simp [h1]
    · intro i
      fin_cases i
      · have h0 : (finSuccEquiv ℚ 1) (X 0) = Polynomial.X := finSuccEquiv_X_zero
        simp [h0]
      · have h1 : (finSuccEquiv ℚ 1) (X 1) = Polynomial.C (X 0) :=
          finSuccEquiv_X_succ (j := (0 : Fin 1))
        simp [h1]
  exact congrArg (fun f => f d) h

/-- Evaluation of polynomials in one variable, written with one-variable multivariate
polynomials, at a transcendental complex number is injective. -/
theorem eval₂Hom_injective_of_transcendental {y : ℂ} (hy : Transcendental ℚ y) :
    Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun _ : Fin 1 => y)) := by
  have h : AlgebraicIndependent ℚ (fun _ : Fin 1 => y) := by
    rw [algebraicIndependent_unique_type_iff]
    exact hy
  exact h

open Filter

/-- Over a field of fractions `K` of the polynomial ring in two variables over `ℚ`, with `a` and
`z` the images of the variables, the Birman–Murakami–Wenzl algebras have a Markov family. -/
theorem exists_isMarkovFamily_fractionRing (K : Type*) [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (a z : Kˣ) (ha : (a : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hz : (z : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) :
    ∃ τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K, IsMarkovFamily a z τ := by
  obtain ⟨am, z₀, hinj, htr, h⟩ := BMW.exists_isMarkovFamily_complex
  refine IsMarkovFamily.exists_of_specialisations a z (X 0) (X 1) ha.symm hz.symm
    (fun m => MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![(am m : ℂ), (z₀ : ℂ)]) am (fun _ => z₀)
    (fun m => by simp) (fun m => by simp) ?_ h
  intro d hd
  rw [eventually_cofinite]
  set p : Polynomial ℂ := (finSuccEquiv ℚ 1 d).map
    (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun _ : Fin 1 => (z₀ : ℂ))) with hp
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, Polynomial.map_eq_zero_iff (eval₂Hom_injective_of_transcendental htr)]
    simpa using hd
  have hfin := finite_setOf_eval₂_eq_zero (RingHom.id ℂ) (fun m => (am m : ℂ)) hinj p hp0
  refine hfin.subset fun m hm => ?_
  simp only [Set.mem_ofPred_eq, not_not] at hm ⊢
  rw [Polynomial.eval₂_id, hp, ← eval₂_pair_eq]
  exact hm

section LoopValue

variable {K : Type*} [Field K] {a z : Kˣ}

/-- Over a field of fractions of the polynomial ring in two variables over `ℚ`, with `a` and `z`
the images of the variables, the loop value is not zero. -/
theorem delta_ne_zero_of_fractionRing [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (ha : (a : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hz : (z : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) : delta a z ≠ 0 := by
  intro h
  have h1 : (a : K) * (a : K) + 1 - (a : K) * (z : K) = 0 := by
    have ha0 : (a : K) ≠ 0 := a.ne_zero
    have hz0 : (z : K) ≠ 0 := z.ne_zero
    rw [delta_eq_div] at h
    field_simp at h
    linear_combination h
  have h2 : algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0 * X 0 + 1 - X 0 * X 1) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, map_one, ← ha, ← hz]
    exact h1
  have h3 : (X 0 * X 0 + 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K) (by rw [h2, map_zero])
  have h4 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h3
  simp at h4

end LoopValue

end BMWAlgebraB

end RationalFunctions
