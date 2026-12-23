import Canon.AlgebraicGeometry.Prestack.Conventions
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.ReesAlgebra

universe u

open Polynomial CategoryTheory

namespace Ideal

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The grading of the Rees algebra `⨁ₙ Iⁿ` of `I`: the `n`-th piece is the set of elements of
`reesAlgebra I ⊆ A[X]` that are monomials `a·Xⁿ` (then `a ∈ Iⁿ`), a copy of `Iⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (`Bl_V(Z)`, the blow-up, named there, not defined).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesGrading (n : ℕ) : Submodule A (reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap (LinearMap.range (monomial n : A →ₗ[A] A[X]))

variable {I}

/-- An element of the `n`-th piece of the Rees grading is a monomial `a·Xⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem mem_reesGrading_iff {n : ℕ} {p : reesAlgebra I} :
    p ∈ I.reesGrading n ↔ ∃ a : A, monomial n a = (p : A[X]) :=
  Iff.rfl

/-- The coefficients of an element of the `n`-th piece vanish away from degree `n`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem coeff_eq_zero_of_mem_reesGrading {n m : ℕ} {p : reesAlgebra I}
    (hp : p ∈ I.reesGrading n) (h : n ≠ m) : (p : A[X]).coeff m = 0 := by
  obtain ⟨a, ha⟩ := mem_reesGrading_iff.mp hp
  rw [← ha, coeff_monomial, if_neg h]

/-- The monomial `a·Xⁿ`, `a ∈ Iⁿ`, as an element of the `n`-th piece of the Rees grading.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem monomial_mem_reesGrading {n : ℕ} {a : A} (ha : a ∈ I ^ n) :
    (⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) ∈ I.reesGrading n :=
  ⟨a, rfl⟩

variable (I)

/-- The pieces of the Rees grading multiply as a grading: `1` has degree `0` and
`(a·Xⁱ)(b·Xʲ) = ab·Xⁱ⁺ʲ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
instance reesGrading.gradedMonoid : SetLike.GradedMonoid I.reesGrading where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    intro i j p q hp hq
    obtain ⟨a, ha⟩ := mem_reesGrading_iff.mp hp
    obtain ⟨b, hb⟩ := mem_reesGrading_iff.mp hq
    refine ⟨a * b, ?_⟩
    change _ = ((p * q : reesAlgebra I) : A[X])
    rw [MulMemClass.coe_mul, ← ha, ← hb, monomial_mul_monomial]

/-- The `m`-th coefficient of a sum of homogeneous pieces is the `m`-th coefficient of its
degree-`m` piece.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem coeff_coeAddMonoidHom_reesGrading (x : DirectSum ℕ fun n => I.reesGrading n) (m : ℕ) :
    ((DirectSum.coeAddMonoidHom I.reesGrading x : reesAlgebra I) : A[X]).coeff m =
      ((x m : reesAlgebra I) : A[X]).coeff m := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : i = m
    · subst h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), coeff_eq_zero_of_mem_reesGrading y.2 h]
      simp
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, AddMemClass.coe_add, coeff_add, hx, hy,
      AddMemClass.coe_add, AddMemClass.coe_add, coeff_add]

/-- The Rees algebra is the internal direct sum of the pieces of its grading:
`reesAlgebra I = ⨁ₙ Iⁿ·Xⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesGrading_isInternal : DirectSum.IsInternal I.reesGrading := by
  classical
  constructor
  · intro x y hxy
    ext m : 1
    obtain ⟨a, ha⟩ := mem_reesGrading_iff.mp (x m).2
    obtain ⟨b, hb⟩ := mem_reesGrading_iff.mp (y m).2
    have h := congrArg (fun p : reesAlgebra I => (p : A[X]).coeff m) hxy
    simp only [coeff_coeAddMonoidHom_reesGrading] at h
    rw [← ha, ← hb, coeff_monomial, coeff_monomial, if_pos rfl, if_pos rfl] at h
    refine Subtype.ext (Subtype.ext ?_)
    rw [← ha, ← hb, h]
  · intro p
    refine ⟨∑ n ∈ (p : A[X]).support, DirectSum.of (fun n => I.reesGrading n) n
      ⟨⟨monomial n ((p : A[X]).coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
        monomial_mem_reesGrading (p.2 n)⟩, ?_⟩
    rw [map_sum]
    refine Subtype.ext ?_
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (as_sum_support (p : A[X])).symm

/-- The Rees algebra `⨁ₙ Iⁿ`, graded by degree in `X`, as a graded `A`-algebra.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable instance reesGrading.gradedAlgebra : GradedAlgebra I.reesGrading :=
  { reesGrading.gradedMonoid I, (reesGrading_isInternal I).chooseDecomposition with }

variable {I} {f : A}

/-- The element `f·X` of degree one of the Rees algebra of `I`, for `f ∈ I`; its basic open
`D₊(f·X)` in `Proj (⨁ₙ Iⁿ)` is the chart of the blow-up where `f` generates the pulled-back ideal
`I·𝒪`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesElem (hf : f ∈ I) : reesAlgebra I :=
  ⟨monomial 1 f, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩

/-- `f·X` has degree one.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesElem_mem_reesGrading (hf : f ∈ I) : reesElem hf ∈ I.reesGrading 1 :=
  ⟨f, rfl⟩

variable (I) in
/-- Evaluation at `X = 1` on the Rees algebra, `⨁ₙ Iⁿ → A`, `a·Xⁿ ↦ a`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesEval : reesAlgebra I →+* A :=
  (Polynomial.evalRingHom 1).comp (reesAlgebra I).val.toRingHom

/-- `reesEval` is evaluation of the polynomial at `1`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesEval_apply (p : reesAlgebra I) : I.reesEval p = (p : A[X]).eval 1 :=
  rfl

/-- An element of degree `n` is `a·Xⁿ` with `a` its value at `X = 1`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem coe_eq_monomial_reesEval {n : ℕ} {p : reesAlgebra I} (hp : p ∈ I.reesGrading n) :
    (p : A[X]) = monomial n (I.reesEval p) := by
  obtain ⟨a, ha⟩ := mem_reesGrading_iff.mp hp
  rw [reesEval_apply, ← ha, eval_monomial, one_pow, mul_one]

/-- The value at `X = 1` of an element of degree `n` lies in `Iⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesEval_mem_pow {n : ℕ} {p : reesAlgebra I} (hp : p ∈ I.reesGrading n) :
    I.reesEval p ∈ I ^ n := by
  have h := p.2 n
  change (p : A[X]).coeff n ∈ I ^ n at h
  rwa [coe_eq_monomial_reesEval hp, coeff_monomial, if_pos rfl] at h

/-- `f·X` evaluates to `f`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesEval_reesElem (hf : f ∈ I) : I.reesEval (reesElem hf) = f := by
  rw [reesEval_apply, reesElem, eval_monomial, one_pow, mul_one]

/-- Evaluation at `X = 1`, localised: `(⨁ₙ Iⁿ)_{f·X} → A_f`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesChartLift (hf : f ∈ I) :
    Localization.Away (reesElem hf) →+* Localization.Away f :=
  IsLocalization.Away.lift (reesElem hf) (g := (algebraMap A (Localization.Away f)).comp I.reesEval)
    (by
      rw [RingHom.comp_apply, reesEval_reesElem]
      exact IsLocalization.Away.algebraMap_isUnit f)

/-- The ring map of the chart: `((⨁ₙ Iⁿ)_{f·X})₀ → A_f`, `a·Xⁿ / (f·X)ⁿ ↦ a / fⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def dilatationChartHom (hf : f ∈ I) :
    HomogeneousLocalization.Away I.reesGrading (reesElem hf) →+* Localization.Away f :=
  (reesChartLift hf).comp (algebraMap _ (Localization.Away (reesElem hf)))

/-- The chart map sends `x / (f·X)ⁿ`, `x` of degree `n`, to `x(1) / fⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationChartHom_mk (hf : f ∈ I) (n : ℕ) (x : reesAlgebra I)
    (hx : x ∈ I.reesGrading (n • 1)) :
    dilatationChartHom hf
        (HomogeneousLocalization.Away.mk I.reesGrading (reesElem_mem_reesGrading hf) n x hx) =
      algebraMap A (Localization.Away f) (I.reesEval x) * IsLocalization.Away.invSelf f ^ n := by
  have h1 : (Localization.mk x ⟨reesElem hf ^ n, n, rfl⟩ : Localization.Away (reesElem hf)) *
      algebraMap _ _ (reesElem hf ^ n) = algebraMap _ _ x := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have h2 := congrArg (reesChartLift hf) h1
  rw [map_mul, reesChartLift, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← reesChartLift, RingHom.comp_apply, RingHom.comp_apply, map_pow, reesEval_reesElem] at h2
  rw [map_pow] at h2
  have hk : algebraMap A (Localization.Away f) f ^ n * IsLocalization.Away.invSelf f ^ n = 1 := by
    rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  change reesChartLift hf (Localization.mk x ⟨reesElem hf ^ n, n, rfl⟩) = _
  linear_combination IsLocalization.Away.invSelf f ^ n * h2 -
    reesChartLift hf (Localization.mk x ⟨reesElem hf ^ n, n, rfl⟩) * hk

/-- `a / fⁿ`, `a ∈ Iⁿ`, lies in `A[I/f]`: the local sections `f⁻ⁿ·a₁⋯aₙ` of §E.12.5.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem algebraMap_mul_invSelf_pow_mem_dilatation {n : ℕ} {a : A} (ha : a ∈ I ^ n) :
    algebraMap A (Localization.Away f) a * IsLocalization.Away.invSelf f ^ n ∈ I.dilatation f := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ a
  | succ n ih =>
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, pow_succ', mul_mul_mul_comm]
      exact mul_mem (Algebra.subset_adjoin ⟨x, hx, rfl⟩) (ih hy)
    · rw [map_add, add_mul]
      exact add_mem hx hy

/-- For `f ∈ I` the image of the chart map is the affine blow-up algebra `A[I/f]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem mem_dilatation_iff_exists_dilatationChartHom (hf : f ∈ I) (y : Localization.Away f) :
    y ∈ I.dilatation f ↔ ∃ z, dilatationChartHom hf z = y := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have hx : (⟨monomial 1 a, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩ :
          reesAlgebra I) ∈ I.reesGrading (1 • 1) := ⟨a, rfl⟩
      refine ⟨HomogeneousLocalization.Away.mk I.reesGrading (reesElem_mem_reesGrading hf) 1 _ hx,
        ?_⟩
      rw [dilatationChartHom_mk, reesEval_apply]
      simp
    | algebraMap r =>
      have hx : algebraMap A (reesAlgebra I) r ∈ I.reesGrading (0 • 1) :=
        ⟨r, by simp⟩
      refine ⟨HomogeneousLocalization.Away.mk I.reesGrading (reesElem_mem_reesGrading hf) 0 _ hx,
        ?_⟩
      rw [dilatationChartHom_mk, pow_zero, mul_one, reesEval_apply]
      simp
    | add y w _ _ hy hw =>
      obtain ⟨z, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hw
      exact ⟨z + v, map_add _ _ _⟩
    | mul y w _ _ hy hw =>
      obtain ⟨z, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hw
      exact ⟨z * v, map_mul _ _ _⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨n, x, hx, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective I.reesGrading (reesElem_mem_reesGrading hf) z
    rw [dilatationChartHom_mk]
    have hx' : x ∈ I.reesGrading n := by rwa [smul_eq_mul, mul_one] at hx
    exact algebraMap_mul_invSelf_pow_mem_dilatation (reesEval_mem_pow hx')

/-- The chart map is injective (for `f ∈ I`; no hypothesis on `f` being a non-zero-divisor).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationChartHom_injective (hf : f ∈ I) :
    Function.Injective (dilatationChartHom hf) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, x, hx, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective I.reesGrading (reesElem_mem_reesGrading hf) z
  rw [dilatationChartHom_mk] at hz
  have hk : algebraMap A (Localization.Away f) f ^ n * IsLocalization.Away.invSelf f ^ n = 1 := by
    rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  have h0 : algebraMap A (Localization.Away f) (I.reesEval x) = 0 := by
    linear_combination algebraMap A (Localization.Away f) f ^ n * hz -
      algebraMap A (Localization.Away f) (I.reesEval x) * hk
  obtain ⟨⟨_, k, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).mp h0
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨reesElem hf ^ k, k, rfl⟩, ?_⟩
  apply Subtype.ext
  change ((reesElem hf : A[X]) ^ k * (x : A[X])) = 0
  rw [coe_eq_monomial_reesEval hx]
  change (monomial 1 f) ^ k * monomial (n • 1) (I.reesEval x) = 0
  rw [monomial_pow, monomial_mul_monomial, hm, map_zero]

/-- For `f ∈ I`: `((⨁ₙ Iⁿ)_{f·X})₀ ≃ A[I/f]`, the ring of the chart `D₊(f·X)` of the blow-up of
`Spec A` along `V(I)` is the affine blow-up algebra.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def dilatationChartEquiv (hf : f ∈ I) :
    HomogeneousLocalization.Away I.reesGrading (reesElem hf) ≃+* I.dilatation f :=
  RingEquiv.ofBijective ((dilatationChartHom hf).codRestrict (I.dilatation f)
      fun z => (mem_dilatation_iff_exists_dilatationChartHom hf _).mpr ⟨z, rfl⟩)
    ⟨fun _ _ h => dilatationChartHom_injective hf (congrArg Subtype.val h), fun y =>
      let ⟨z, hz⟩ := (mem_dilatation_iff_exists_dilatationChartHom hf y).mp y.2
      ⟨z, Subtype.ext hz⟩⟩

end Ideal

namespace AlgebraicGeometry

/-- The blow-up `Bl_V(Z) → Z` of the affine scheme `Z = Spec A` with centre the closed subscheme
`V = V(I)`: `Proj (⨁ₙ Iⁿ) → Spec A`, the structure map of `Proj` through `Spec` of the
degree-zero piece `I⁰ = A`. Total in `I`: for `I = 0` it is the empty scheme.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (`Bl_V(Z)` is named there, not defined; the `Proj` of the Rees
algebra is the standard construction).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowup {A : Type u} [CommRing A] (I : Ideal A) :
    Proj I.reesGrading ⟶ Spec (CommRingCat.of A) :=
  Proj.toSpecZero I.reesGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (I.reesGrading 0)))

open Ideal

/-- For `f ∈ I`, `Spec A[I/f]` is the basic open `D₊(f·X)` of the blow-up `Proj (⨁ₙ Iⁿ)` of
`Spec A` along `V(I)`: the affine blow-up `Spec A[I/f]` is a chart of the blow-up.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def dilatationChartIso {A : Type u} [CommRing A] {I : Ideal A} {f : A}
    (hf : f ∈ I) :
    Spec (CommRingCat.of (I.dilatation f)) ≅
      (Proj.basicOpen I.reesGrading (reesElem hf)).toScheme :=
  Scheme.Spec.mapIso (dilatationChartEquiv hf).toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec I.reesGrading (reesElem hf) (reesElem_mem_reesGrading hf)
      one_pos).symm

/-- The chart commutes with the blow-downs: `Spec A[I/f] ≅ D₊(f·X) ⊆ Proj (⨁ₙ Iⁿ) → Spec A` is
the affine blow-up `affineBlowup I f`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationChartIso_hom_ι_reesBlowup {A : Type u} [CommRing A] {I : Ideal A} {f : A}
    (hf : f ∈ I) :
    (dilatationChartIso hf).hom ≫ (Proj.basicOpen I.reesGrading (reesElem hf)).ι ≫
      reesBlowup I = affineBlowup I f := by
  have h : (dilatationChartIso hf).hom ≫ (Proj.basicOpen I.reesGrading (reesElem hf)).ι =
      Spec.map (CommRingCat.ofHom (dilatationChartEquiv hf).toRingHom) ≫
        Proj.awayι I.reesGrading (reesElem hf) (reesElem_mem_reesGrading hf) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    rfl
  rw [← Category.assoc, h, Category.assoc, reesBlowup, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, affineBlowup]
  congr 1
  ext a
  change dilatationChartHom hf
      (HomogeneousLocalization.fromZeroRingHom _ _ (algebraMap A (I.reesGrading 0) a)) =
    algebraMap A (Localization.Away f) a
  rw [dilatationChartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  change reesChartLift hf (Localization.mk _ 1) = _
  rw [Localization.mk_one_eq_algebraMap, reesChartLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, SetLike.GradeZero.coe_algebraMap, reesEval_apply]
  simp

end AlgebraicGeometry
