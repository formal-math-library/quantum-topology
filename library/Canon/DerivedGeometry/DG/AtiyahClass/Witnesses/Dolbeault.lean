import Canon.DerivedGeometry.DG.Connection
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# A holomorphic bundle on a complex torus times a line

For the complex torus `T = ℂ / (ℤ + i ℤ)` the forms of type `(0, q)` on `T × ℂ`, smooth along `T`
and polynomial along `ℂ`, with the operator `∂̄`, are a commutative dg algebra. Its cohomology is
that of the structure sheaf of `T × ℂ`, and the constant form `dz̄` is not a boundary. For the
coordinate `w` of the line and a nilpotent matrix `N` of rank one, the operator `∂̄ + w dz̄ N` makes
the trivial bundle of rank two a holomorphic bundle, which has no connection along the line.

## Main definitions and results

* `DerivedGeometry.DG.AtiyahWitness.torusFunctions`: the smooth functions on `T`.
* `DerivedGeometry.DG.AtiyahWitness.dbar_ne_one`: no function has `∂̄ f = 1`.
* `DerivedGeometry.DG.AtiyahWitness.torusLine`: the dg algebra, with the vector field `lineField`.
* `DerivedGeometry.DG.AtiyahWitness.torusBundle`: the bundle.
* `DerivedGeometry.DG.AtiyahWitness.torusBundle_ne`: it has no connection along the line.
-/

universe u

open CategoryTheory TrivSqZeroExt Polynomial
open scoped ContDiff

namespace DerivedGeometry.DG.AtiyahWitness

section Torus

open Complex

/-- The smooth functions on the complex torus `ℂ / (ℤ + i ℤ)`. -/
def torusFunctions : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ z, f (z + 1) = f z ∧ f (z + I) = f z}
  mul_mem' {f g} hf hg := ⟨hf.1.mul hg.1, fun z =>
    ⟨by simp [hf.2 z, hg.2 z], by simp [hf.2 z, hg.2 z]⟩⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun z =>
    ⟨by simp [hf.2 z, hg.2 z], by simp [hf.2 z, hg.2 z]⟩⟩
  algebraMap_mem' c := ⟨contDiff_const, fun z => ⟨rfl, rfl⟩⟩

/-- The operator `∂̄`. -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

theorem dbar_mem {f : ℂ → ℂ} (hf : f ∈ torusFunctions) : dbar f ∈ torusFunctions := by
  refine ⟨?_, fun z => ⟨?_, ?_⟩⟩
  · have h : ∀ v : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ f z v := fun v =>
      (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((h 1).add (contDiff_const.mul (h I))).div_const 2
  · have h : fderiv ℝ f (z + 1) = fderiv ℝ f z := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun g => fderiv ℝ g z) (funext fun w => (hf.2 w).1)
    simp [dbar, h]
  · have h : fderiv ℝ f (z + I) = fderiv ℝ f z := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun g => fderiv ℝ g z) (funext fun w => (hf.2 w).2)
    simp [dbar, h]

theorem differentiableAt_torusFunction {f : ℂ → ℂ} (hf : f ∈ torusFunctions) (z : ℂ) :
    DifferentiableAt ℝ f z :=
  hf.1.differentiable (by simp) z

/-- The operator `∂̄`, as a derivation of the smooth functions. -/
noncomputable def dbarDerivation : Derivation ℂ torusFunctions torusFunctions :=
  Derivation.mk'
    { toFun := fun f => ⟨dbar f.1, dbar_mem f.2⟩
      map_add' := fun f g => Subtype.ext (funext fun z => by
        change dbar (f.1 + g.1) z = dbar f.1 z + dbar g.1 z
        rw [dbar, fderiv_add (differentiableAt_torusFunction f.2 z)
          (differentiableAt_torusFunction g.2 z)]
        simp only [dbar, add_apply]
        ring)
      map_smul' := fun c f => Subtype.ext (funext fun z => by
        change dbar (c • f.1) z = c * dbar f.1 z
        rw [dbar, fderiv_const_smul (differentiableAt_torusFunction f.2 z)]
        simp only [dbar, smul_apply, smul_eq_mul]
        ring) }
    fun f g => Subtype.ext (funext fun z => by
      change dbar (f.1 * g.1) z = f.1 z * dbar g.1 z + g.1 z * dbar f.1 z
      rw [dbar, fderiv_mul (differentiableAt_torusFunction f.2 z)
        (differentiableAt_torusFunction g.2 z)]
      simp only [dbar, add_apply, smul_apply, smul_eq_mul]
      ring)

/-- No smooth function on the torus has `∂̄ f = 1`: the integral of `∂̄ f` over the torus
vanishes. -/
theorem dbar_ne_one {f : ℂ → ℂ} (hf : f ∈ torusFunctions) : dbar f ≠ 1 := fun h => by
  have h1 : ∀ z, I • fderiv ℝ f z 1 - fderiv ℝ f z I = 2 * I := fun z => by
    have := congrFun h z
    simp only [dbar, Pi.one_apply] at this
    rw [div_eq_one_iff_eq two_ne_zero] at this
    rw [← this, smul_eq_mul]
    linear_combination (-fderiv ℝ f z I) * I_sq
  have h2 := integral_boundary_rect_of_differentiableOn_real f 0 (1 + I)
    (fun z _ => (differentiableAt_torusFunction hf z).differentiableWithinAt) (by
      simp only [h1]
      exact continuousOn_const.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc))
  have h3 : ∀ x : ℝ, f (x + I) = f x := fun x => (hf.2 _).2
  have h4 : ∀ y : ℝ, f (1 + y * I) = f (y * I) := fun y => by
    rw [add_comm]
    exact (hf.2 _).1
  simp only [h1] at h2
  simp [h3, h4] at h2

end Torus

section Leaf

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]

/-- The differential `a + b θ ↦ D(a) θ`. -/
noncomputable def leafDifferential (D : Derivation k S S) :
    TrivSqZeroExt S S →ₗ[k] TrivSqZeroExt S S :=
  (inrHom S S).restrictScalars k ∘ₗ D.toLinearMap ∘ₗ (fstHom k S S).toLinearMap

theorem leafDifferential_apply (D : Derivation k S S) (x : TrivSqZeroExt S S) :
    leafDifferential D x = inr (D x.fst) :=
  rfl

/-- For a derivation `D` of a commutative algebra `S`, the dg algebra `S ⊕ S θ` with `θ` in
cohomological degree one and `d a = D(a) θ`. -/
noncomputable def leafAlgebra (D : Derivation k S S) : CommDGAlgCat.{u} k where
  obj :=
    { carrier := TrivSqZeroExt S S
      deg := shiftDeg k S S (-1)
      d := leafDifferential D
      d_mem := fun {n x} hx => ⟨fun _ => rfl, fun h => by
        rw [leafDifferential_apply, snd_inr, hx.1 (by omega), map_zero]⟩
      d_d := fun x => by
        rw [leafDifferential_apply, leafDifferential_apply, fst_inr, map_zero, inr_zero]
      d_mul := fun {m x} y hx => by
        rw [leafDifferential_apply, leafDifferential_apply, leafDifferential_apply, fst_mul,
          D.leibniz]
        by_cases hm : m = 0
        · subst hm
          ext
          · simp
          · simp [add_comm, mul_comm]
        · rw [hx.1 hm]
          ext
          · simp
          · simp [hx.1 hm] }
  property := (squareZeroShift k S S (-1)).property

/-- The map `a + b θ ↦ E(a) + E(b) θ`. -/
noncomputable def leafMap (E : Derivation k S S) : TrivSqZeroExt S S →ₗ[k] TrivSqZeroExt S S :=
  LinearMap.prodMap E.toLinearMap E.toLinearMap

theorem fst_leafMap (E : Derivation k S S) (x : TrivSqZeroExt S S) :
    (leafMap E x).fst = E x.fst :=
  rfl

theorem snd_leafMap (E : Derivation k S S) (x : TrivSqZeroExt S S) :
    (leafMap E x).snd = E x.snd :=
  rfl

theorem leafMap_mul (E : Derivation k S S) (x y : TrivSqZeroExt S S) :
    leafMap E (x * y) = leafMap E x * y + x * leafMap E y := by
  ext
  · simp only [fst_leafMap, fst_mul, fst_add, E.leibniz, smul_eq_mul]
    ring
  · simp only [fst_leafMap, snd_leafMap, snd_mul, snd_add, map_add, E.leibniz, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

/-- A derivation that commutes with `D`, as a derivation of the dg algebra. -/
noncomputable def leafDerivation (D E : Derivation k S S) (h : ∀ a, E (D a) = D (E a)) :
    DGDerivation (leafAlgebra D) where
  toLinearMap := leafMap E
  map_mem hx := ⟨fun hn => (congrArg E (hx.1 hn)).trans (map_zero E),
    fun hn => (congrArg E (hx.2 hn)).trans (map_zero E)⟩
  map_mul := leafMap_mul E
  map_d _ := TrivSqZeroExt.ext (map_zero E) (h _)

end Leaf

section Product

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- A derivation applied to the coefficients of a polynomial. -/
noncomputable def coeffsDerivation (D : Derivation k A A) : Derivation k A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

theorem coeff_coeffsDerivation (D : Derivation k A A) (p : A[X]) (n : ℕ) :
    (coeffsDerivation D p).coeff n = D (p.coeff n) :=
  rfl

variable (k A) in
/-- The derivative of a polynomial, as a derivation over the ground ring. -/
noncomputable def lineDerivative : Derivation k A[X] A[X] :=
  (derivative' : Derivation A A[X] A[X]).restrictScalars k

theorem lineDerivative_coeffsDerivation (D : Derivation k A A) (p : A[X]) :
    lineDerivative k A (coeffsDerivation D p) = coeffsDerivation D (lineDerivative k A p) := by
  refine Polynomial.ext fun n => ?_
  change (derivative (coeffsDerivation D p)).coeff n = D ((derivative p).coeff n)
  rw [coeff_derivative, coeff_derivative, coeff_coeffsDerivation, D.leibniz, map_add,
    D.map_natCast, D.map_one_eq_zero, add_zero, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- For the operator `∂̄` on the smooth functions `A` on a complex curve with a form `dz̄` without
zeros: the Dolbeault algebra of the product of the curve and a line, of forms that are polynomial
along the line. -/
noncomputable abbrev productAlgebra (D : Derivation k A A) : CommDGAlgCat.{u} k :=
  leafAlgebra (coeffsDerivation D)

/-- The vector field along the line. -/
noncomputable def lineField (D : Derivation k A A) : DGDerivation (productAlgebra D) :=
  leafDerivation _ (lineDerivative k A) (lineDerivative_coeffsDerivation D)

end Product

section Extension

variable {k : Type} [CommRing k] {R : CommDGAlgCat.{0} k} {f : R.obj.carrier}

/-- The extension of the structure sheaf by itself with the class of a cycle `f` of cohomological
degree one: two generators `e₀` and `e₁` of degree zero with `d e₁ = f e₀`. -/
noncomputable def extension (hf : f ∈ R.obj.deg (-1)) (hd : R.obj.d f = 0) :
    SemifreeModule R.obj where
  basis := Fin 2
  degree _ := 0
  rank i := i.val
  differential := ![0, Finsupp.single 0 f]
  differential_mem i j := by
    fin_cases i
    · simp
    · fin_cases j
      · simpa using hf
      · simp
  rank_lt i j h := by
    fin_cases i
    · simp at h
    · fin_cases j
      · simp
      · simp at h
  differential_sq i := by
    fin_cases i
    · simp
    · simp [SemifreeModule.extendD_single, hd]

/-- If the extension by `f` has a connection along a derivation, the derivation carries `f` to the
sum of a multiple of `f` and a boundary. -/
theorem exists_eq_mul_add_d {δ : DGDerivation R} {hf : f ∈ R.obj.deg (-1)} {hd : R.obj.d f = 0}
    (h : ∃ M : ConnectionModule δ, M.toSemifree = extension hf hd) :
    ∃ b c, δ.toLinearMap f = b * f + R.obj.d c := by
  obtain ⟨⟨F, D, hD, hl, hDd⟩, hF⟩ := h
  change F = extension hf hd at hF
  subst hF
  let D' : (Fin 2 →₀ R.obj.carrier) →+ (Fin 2 →₀ R.obj.carrier) := D
  let d : (Fin 2 →₀ R.obj.carrier) →+ (Fin 2 →₀ R.obj.carrier) :=
    SemifreeModule.extendD R.obj ![0, Finsupp.single 0 f]
  have hdeg : ∀ i j : Fin 2, D' (Finsupp.single i 1) j ∈ R.obj.deg 0 := fun i j =>
    hD (n := 0) ((extension hf hd).gen i).mem j
  have h0 : d (Finsupp.single 1 1) = f • Finsupp.single 0 1 := by
    simp [d, SemifreeModule.extendD_single, DGAlgCat.d_unit,
      Twist.twist_apply (SetLike.one_mem_graded R.obj.deg)]
  have h1 : ∀ y : Fin 2 →₀ R.obj.carrier, y 1 ∈ R.obj.deg 0 →
      d y 0 = R.obj.d (y 0) + y 1 * f := fun y hy => by
    have hy' : y = Finsupp.single 0 (y 0) + Finsupp.single 1 (y 1) := by
      ext i
      fin_cases i <;> simp
    rw [hy', map_add]
    simp [d, SemifreeModule.extendD_single, Twist.twist_apply hy]
  have h2 : D' (d (Finsupp.single 1 1)) = d (D' (Finsupp.single 1 1)) := hDd _
  have h3 : D' (f • Finsupp.single 0 1) =
      δ.toLinearMap f • Finsupp.single 0 1 + f • D' (Finsupp.single 0 1) := hl _ _
  have h4 := DFunLike.congr_fun h2 0
  rw [h0, h3, h1 _ (hdeg 1 1), Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, smul_eq_mul] at h4
  refine ⟨D' (Finsupp.single 1 1) 1 - D' (Finsupp.single 0 1) 0, D' (Finsupp.single 1 1) 0, ?_⟩
  have h5 : D' (Finsupp.single 0 1) 0 * f = f * D' (Finsupp.single 0 1) 0 := by
    rw [R.property (hdeg 0 0) hf, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  rw [sub_mul, h5, ← sub_eq_iff_eq_add.2 h4.symm]
  abel

end Extension

/-- The Dolbeault algebra of the product of the complex torus `ℂ / (ℤ + i ℤ)` and a line. -/
noncomputable abbrev torusLine : CommDGAlgCat.{0} ℂ :=
  productAlgebra dbarDerivation

/-- The form `w dz̄`, for the coordinate `w` of the line. -/
noncomputable def twistForm : torusLine.obj.carrier :=
  (inr X : TrivSqZeroExt torusFunctions[X] torusFunctions[X])

/-- The bundle of rank two on the product of the torus and the line with the operator
`∂̄ e₀ = 0`, `∂̄ e₁ = w dz̄ e₀`. -/
noncomputable def torusBundle : SemifreeModule torusLine.obj :=
  extension (f := twistForm) ⟨fun _ => rfl, fun h => absurd rfl h⟩
    (congrArg inr (map_zero (coeffsDerivation dbarDerivation)))

/-- The bundle has no connection along the line. -/
theorem torusBundle_ne (M : ConnectionModule (lineField dbarDerivation)) :
    M.toSemifree ≠ torusBundle := fun hM => by
  obtain ⟨b, c, h⟩ := exists_eq_mul_add_d ⟨M, hM⟩
  let b' : TrivSqZeroExt torusFunctions[X] torusFunctions[X] := b
  let c' : TrivSqZeroExt torusFunctions[X] torusFunctions[X] := c
  have h1 : (leafMap (lineDerivative ℂ torusFunctions) (inr X)).snd =
      (b' * inr X + leafDifferential (coeffsDerivation dbarDerivation) c').snd :=
    congrArg TrivSqZeroExt.snd h
  have h2 : 1 = dbarDerivation (c'.fst.coeff 0) := by
    simpa [snd_leafMap, leafDifferential_apply, coeff_coeffsDerivation, lineDerivative] using
      congrArg (fun p => coeff p 0) h1
  exact dbar_ne_one (c'.fst.coeff 0).2 (congrArg Subtype.val h2.symm)

end DerivedGeometry.DG.AtiyahWitness
