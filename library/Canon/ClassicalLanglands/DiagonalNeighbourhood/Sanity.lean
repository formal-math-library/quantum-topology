/-
Tests for infinitesimal neighbourhoods of the diagonal.
-/
import Canon.ClassicalLanglands.DiagonalNeighbourhood
import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.KaehlerKernel
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Operators
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for infinitesimal neighbourhoods of the diagonal

* every morphism, separated or not, has its diagonal in each neighbourhood, as a closed subscheme
  with the same points, and the neighbourhoods of an open subscheme are its inverse images;
* the order-zero neighbourhood is the diagonal; a monomorphism has trivial neighbourhoods;
* over affines the neighbourhood is cut out by the power of the kernel of multiplication, so that
  its functions are the principal parts, and the functions on the first neighbourhood that vanish
  on the diagonal are the Kähler differentials;
* over affines the functions on one neighbourhood that vanish on the one before are sums of
  products of functions that vanish on the diagonal, and the linear maps from the functions on a
  neighbourhood to a module are the differential operators;
* for the affine line the two projections of the first neighbourhood differ, and the pair of
  points `(0, t)` modulo `t ^ 3` lies in the second neighbourhood but not in the first.
-/

namespace AlgebraicGeometry.Scheme.diagonalNeighbourhood.Sanity

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

section Affine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The structure morphism of the affine scheme of an algebra. -/
abbrev str : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- Over affines, `Spec B` maps into the neighbourhood of order `n` exactly when the
`(n + 1)`-st power of the kernel of multiplication dies in `B`. -/
theorem factors_iff (n : ℕ) (B : Type u) [CommRing B] (φ : A ⊗[R] A →+* B) :
    (∃ l, l ≫ ι (str R A) n = Spec.map (CommRingCat.ofHom φ) ≫ (pullbackSpecIso R A A).inv) ↔
      KaehlerDifferential.ideal R A ^ (n + 1) ≤ RingHom.ker φ := by
  have : IsAffine (pullback (str R A) (str R A)) := .of_isIso (pullbackSpecIso R A A).hom
  let σ : Γ(pullback (str R A) (str R A), ⊤) →+* A ⊗[R] A :=
    ((pullbackSpecIso R A A).inv.appTop ≫ (ΓSpecIso (.of (A ⊗[R] A))).hom).hom
  have hσ : Function.Bijective σ :=
    haveI : IsIso (pullbackSpecIso R A A).inv.appTop :=
      inferInstanceAs (IsIso (Scheme.Γ.map (pullbackSpecIso R A A).inv.op))
    ConcreteCategory.bijective_of_isIso
      ((pullbackSpecIso R A A).inv.appTop ≫ (ΓSpecIso (.of (A ⊗[R] A))).hom)
  have key : ∀ (C : Type u) [CommRing C] (ψ : A ⊗[R] A →+* C),
      (Spec.map (CommRingCat.ofHom ψ) ≫ (pullbackSpecIso R A A).inv).ker.ideal
        ⟨⊤, isAffineOpen_top _⟩ = (RingHom.ker ψ).comap σ := by
    intro C _ ψ
    rw [Hom.ker_apply]
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    have h := ΓSpecIso_naturality (CommRingCat.ofHom ψ)
    have e : (Spec.map (CommRingCat.ofHom ψ) ≫ (pullbackSpecIso R A A).inv).appTop ≫
        (ΓSpecIso (.of C)).hom = CommRingCat.ofHom (ψ.comp σ) := by
      rw [Hom.comp_appTop, Category.assoc, h, ← Category.assoc]
      rfl
    have ha := congrArg (fun t => t.hom a) e
    change (ΓSpecIso (.of C)).hom
      ((Spec.map (CommRingCat.ofHom ψ) ≫ (pullbackSpecIso R A A).inv).appTop a) = ψ (σ a) at ha
    rw [← ha, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of C)).hom).1]
    rfl
  have hpow : ∀ I : Ideal (A ⊗[R] A), (I.comap σ) ^ (n + 1) = (I ^ (n + 1)).comap σ := by
    intro I
    show (I.comap (RingEquiv.ofBijective σ hσ)) ^ (n + 1) =
      (I ^ (n + 1)).comap (RingEquiv.ofBijective σ hσ)
    rw [← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]
  rw [exists_comp_ι_eq_iff]
  have hd := key A (Algebra.TensorProduct.lmul' R : A ⊗[R] A →ₐ[R] A).toRingHom
  rw [← diagonal_SpecMap] at hd
  constructor
  · intro h
    have h' := h ⟨⊤, isAffineOpen_top _⟩
    rw [IdealSheafData.ideal_pow, Pi.pow_apply, hd, key B φ, hpow] at h'
    exact (Ideal.comap_le_comap_iff_of_surjective σ hσ.2 _ _).1 h'
  · intro h
    refine IdealSheafData.le_of_isAffine ?_
    rw [IdealSheafData.ideal_pow, Pi.pow_apply, hd, key B φ, hpow]
    exact Ideal.comap_mono h

/-- Elements of a ring as functions on its affine scheme. -/
abbrev fn (a : A) : Γ(Spec (CommRingCat.of A), ⊤) :=
  (ΓSpecIso (CommRingCat.of A)).inv a

/-- The functions on the square of an affine scheme are the tensor square of its ring. -/
def squareFn : A ⊗[R] A →+* Γ(pullback (str R A) (str R A), ⊤) :=
  ((ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (pullbackSpecIso R A A).hom.appTop).hom

theorem squareFn_bijective : Function.Bijective (squareFn R A) :=
  haveI : IsIso (pullbackSpecIso R A A).hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (pullbackSpecIso R A A).hom.op))
  ConcreteCategory.bijective_of_isIso
    ((ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (pullbackSpecIso R A A).hom.appTop)

theorem squareFn_left (a : A) :
    squareFn R A (a ⊗ₜ 1) = (pullback.fst (str R A) (str R A)).appTop (fn A a) := by
  have h := ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A))
  have e : pullback.fst (str R A) (str R A) = (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    simp
  rw [e, Hom.comp_appTop]
  exact congrArg (fun t => (pullbackSpecIso R A A).hom.appTop (t.hom a)) h

theorem squareFn_right (a : A) :
    squareFn R A (1 ⊗ₜ a) = (pullback.snd (str R A) (str R A)).appTop (fn A a) := by
  have h := ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom)
  have e : pullback.snd (str R A) (str R A) = (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom) := by
    simp
  rw [e, Hom.comp_appTop]
  exact congrArg (fun t => (pullbackSpecIso R A A).hom.appTop (t.hom a)) h

theorem diagonal_squareFn (x : A ⊗[R] A) :
    (pullback.diagonal (str R A)).appTop (squareFn R A x) =
      fn A (Algebra.TensorProduct.lmul' R x) := by
  have h : ∀ (a : A) (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A)), g = 𝟙 _ →
      g.appTop (fn A a) = fn A a := by
    rintro a g rfl
    simp
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul,
      map_mul, squareFn_left, squareFn_right]
    refine (congrArg₂ (· * ·) (h a _ (pullback.diagonal_fst (str R A)))
      (h b _ (pullback.diagonal_snd (str R A)))).trans ?_
    rw [← map_mul (ΓSpecIso (.of A)).inv.hom]
    simp

/-- **Principal parts.** The functions on the neighbourhood of order `n` of the diagonal of an
affine scheme are the tensor square of its ring modulo the `(n + 1)`-st power of the kernel of
multiplication, `a ⊗ 1` and `1 ⊗ a` being the inverse images of `a` along the projections. -/
theorem exists_principalParts (n : ℕ) :
    ∃ π : A ⊗[R] A →+* Γ(diagonalNeighbourhood (str R A) n, ⊤), Function.Surjective π ∧
      RingHom.ker π = KaehlerDifferential.ideal R A ^ (n + 1) ∧
      (∀ a, π (a ⊗ₜ 1) = (fst (str R A) n).appTop (fn A a)) ∧
      (∀ a, π (1 ⊗ₜ a) = (snd (str R A) n).appTop (fn A a)) ∧
      ∀ x, (diag (str R A) n).appTop (π x) = fn A (Algebra.TensorProduct.lmul' R x) := by
  have : IsAffine (pullback (str R A) (str R A)) := .of_isIso (pullbackSpecIso R A A).hom
  have hQ := isAffineOpen_top (pullback (str R A) (str R A))
  refine ⟨(ι (str R A) n).appTop.hom.comp (squareFn R A),
    ((ι (str R A) n).app_surjective _ hQ).comp (squareFn_bijective R A).2, ?_, fun a => ?_,
    fun a => ?_, fun x => ?_⟩
  · have h₁ : RingHom.ker (ι (str R A) n).appTop.hom =
        RingHom.ker (pullback.diagonal (str R A)).appTop.hom ^ (n + 1) := by
      refine (Hom.ker_apply (ι (str R A) n) ⟨_, hQ⟩).symm.trans ?_
      rw [ker_ι, IdealSheafData.ideal_pow, Pi.pow_apply, Hom.ker_apply]
      rfl
    have h₂ : (RingHom.ker (pullback.diagonal (str R A)).appTop.hom).comap (squareFn R A) =
        KaehlerDifferential.ideal R A := by
      ext x
      refine (iff_of_eq (congrArg (· = 0) (diagonal_squareFn R A x))).trans ?_
      exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of A)).inv).1
    rw [← h₂, ← RingHom.comap_ker, h₁]
    conv_lhs => rw [← Ideal.map_comap_of_surjective _ (squareFn_bijective R A).2
      (RingHom.ker (pullback.diagonal (str R A)).appTop.hom)]
    rw [← Ideal.map_pow, Ideal.comap_map_of_bijective _ (squareFn_bijective R A)]
  · rw [RingHom.comp_apply, squareFn_left, fst, Hom.comp_appTop]
    rfl
  · rw [RingHom.comp_apply, squareFn_right, snd, Hom.comp_appTop]
    rfl
  · rw [← diagonal_squareFn, ← diag_ι (str R A) n, Hom.comp_appTop]
    rfl

/-- **Differentials.** The functions on the first neighbourhood that vanish on the diagonal are
the Kähler differentials, the differential of `a` being the difference of its two inverse
images. -/
theorem exists_differentials :
    ∃ θ : Ω[A⁄R] →+ Γ(diagonalNeighbourhood (str R A) 1, ⊤), Function.Injective θ ∧
      (∀ x, (diag (str R A) 1).appTop x = 0 ↔ ∃ ω, θ ω = x) ∧
      ∀ a, θ (KaehlerDifferential.D R A a) =
        (snd (str R A) 1).appTop (fn A a) - (fst (str R A) 1).appTop (fn A a) := by
  obtain ⟨π, hs, hk, h₁, h₂, hd⟩ := exists_principalParts R A 1
  obtain ⟨θ, hi, h0, hx, -, -, hD⟩ := KaehlerDifferential.exists_kernelHom π hs hk
    ((ΓSpecIso (.of A)).hom.hom.comp (diag (str R A) 1).appTop.hom) fun x => by
      rw [RingHom.comp_apply]
      exact (congrArg (ΓSpecIso (.of A)).hom (hd x)).trans (by simp)
  have hz : ∀ y : Γ(Spec (CommRingCat.of A), ⊤), (ΓSpecIso (.of A)).hom y = 0 ↔ y = 0 := fun y =>
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of A)).hom).1
  refine ⟨θ, hi, fun x => ⟨fun h => hx x ((hz _).2 h), ?_⟩, fun a => ?_⟩
  · rintro ⟨ω, rfl⟩
    exact (hz _).1 (h0 ω)
  · rw [hD, h₁, h₂]

/-- **Graded pieces.** The functions on the neighbourhood of order `n + 1` that vanish on the one
of order `n` are the sums of products of `n + 1` functions that vanish on the diagonal. -/
theorem exists_ker_eq_pow (n : ℕ) :
    ∃ j : diagonalNeighbourhood (str R A) n ⟶ diagonalNeighbourhood (str R A) (n + 1),
      j ≫ ι (str R A) (n + 1) = ι (str R A) n ∧
      RingHom.ker j.appTop.hom = RingHom.ker (diag (str R A) (n + 1)).appTop.hom ^ (n + 1) := by
  have hle : (pullback.diagonal (str R A)).ker ^ (n + 1 + 1) ≤ (ι (str R A) n).ker := fun U => by
    rw [ker_ι, IdealSheafData.ideal_pow, IdealSheafData.ideal_pow]
    exact Ideal.pow_le_pow_right (Nat.le_succ _)
  let j := lift (str R A) (n + 1) (ι (str R A) n) hle
  have hj : j ≫ ι (str R A) (n + 1) = ι (str R A) n := lift_ι _ _ _ _
  obtain ⟨π, hs, -, h₁, h₂, hd⟩ := exists_principalParts R A (n + 1)
  obtain ⟨ρ, -, hρ, k₁, k₂, -⟩ := exists_principalParts R A n
  have h : j.appTop.hom.comp π = ρ := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul, k₁, k₂,
        RingHom.comp_apply, RingHom.comp_apply, h₁, h₂, fst, fst, snd, snd, ← hj, Category.assoc,
        Category.assoc, Hom.comp_appTop j, Hom.comp_appTop j]
      rfl
  have hI : RingHom.ker ((diag (str R A) (n + 1)).appTop.hom.comp π) =
      KaehlerDifferential.ideal R A := by
    ext x
    refine (iff_of_eq (congrArg (· = 0) (hd x))).trans ?_
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of A)).inv).1
  refine ⟨j, hj, ?_⟩
  rw [← Ideal.map_comap_of_surjective π hs (RingHom.ker j.appTop.hom),
    ← Ideal.map_comap_of_surjective π hs (RingHom.ker (diag (str R A) (n + 1)).appTop.hom),
    RingHom.comap_ker, h, hρ, RingHom.comap_ker, hI, ← Ideal.map_pow]

/-- **Differential operators.** The differential operators of order at most `n` from `A` to a
module are the linear maps from the functions on the neighbourhood of order `n`, evaluated at the
inverse images along the second projection. -/
theorem isDifferentialOperatorLE_iff {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (n : ℕ) (P : A →ₗ[R] M) :
    DerivedGeometry.IsDifferentialOperatorLE A n P ↔
      ∃ φ : Γ(diagonalNeighbourhood (str R A) n, ⊤) →+ M,
        (∀ a x, φ ((fst (str R A) n).appTop (fn A a) * x) = a • φ x) ∧
        ∀ a, φ ((snd (str R A) n).appTop (fn A a)) = P a := by
  obtain ⟨π, hs, hk, h₁, h₂, -⟩ := exists_principalParts R A n
  rw [DerivedGeometry.SmoothCrystals.isDifferentialOperatorLE_iff_liftBaseChange, ← hk]
  refine ⟨fun h => ?_, ?_⟩
  · let φ := π.toAddMonoidHom.liftOfSurjective hs ⟨(P.liftBaseChange A).toAddMonoidHom, h⟩
    have hφ : ∀ z, φ (π z) = P.liftBaseChange A z :=
      π.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _
    refine ⟨φ, fun a x => ?_, fun a => ?_⟩
    · obtain ⟨z, rfl⟩ := hs x
      rw [← h₁, ← map_mul, hφ, hφ, ← map_smul, Algebra.smul_def]
      rfl
    · rw [← h₂, hφ, LinearMap.liftBaseChange_tmul, one_smul]
  · rintro ⟨φ, ha, hP⟩ z hz
    have hφ : φ (π z) = P.liftBaseChange A z := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul a b =>
        rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, h₁, h₂, ha,
          hP, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.liftBaseChange_tmul, mul_one, one_mul]
    rw [← hφ, hz, map_zero]

end Affine

section Line

open Polynomial

variable (k : Type u) [Field k]

/-- The pair of points `(0, t)` of the line, modulo `t ^ m`. -/
def pair (m : ℕ) : k[X] ⊗[k] k[X] →ₐ[k] k[X] ⧸ Ideal.span {(X : k[X]) ^ m} :=
  Algebra.TensorProduct.lift ((Algebra.ofId k _).comp (Polynomial.aeval (0 : k)))
    (Ideal.Quotient.mkₐ k _) fun _ _ => Commute.all _ _

/-- The pair `(0, t)` modulo `t ^ (n + 1)` kills the `(n + 1)`-st power of the diagonal ideal. -/
theorem ideal_pow_le_ker_pair (n : ℕ) :
    KaehlerDifferential.ideal k k[X] ^ (n + 1) ≤ RingHom.ker (pair k (n + 1)).toRingHom := by
  have hJ : (KaehlerDifferential.ideal k k[X]).map (pair k (n + 1)).toRingHom ≤
      (Ideal.span {(X : k[X])}).map (Ideal.Quotient.mk _) := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have : (pair k (n + 1)) (1 ⊗ₜ a - a ⊗ₜ 1) = Ideal.Quotient.mk _ (a - C (a.eval 0)) := by
      simp only [pair, map_sub, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one,
        AlgHom.comp_apply, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]
      congr 1
    refine this ▸ Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 ?_)
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  intro x hx
  have h1 := Ideal.mem_map_of_mem (pair k (n + 1)).toRingHom hx
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hJ (n + 1) h1
  rw [← Ideal.map_pow, Ideal.span_singleton_pow, Ideal.map_quotient_self, Ideal.mem_bot] at h2
  exact h2

/-- The pair `(0, t)` modulo `t ^ 3` does not lie in the first neighbourhood. -/
theorem not_factors_one_pair_three :
    ¬ ∃ l, l ≫ ι (str k k[X]) 1 =
      Spec.map (CommRingCat.ofHom (pair k 3).toRingHom) ≫ (pullbackSpecIso k k[X] k[X]).inv := by
  rw [factors_iff]
  intro h
  have hd : (1 : k[X]) ⊗ₜ[k] (X : k[X]) - X ⊗ₜ 1 ∈ KaehlerDifferential.ideal k k[X] :=
    KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k X
  have h2 := h (Ideal.pow_mem_pow hd 2)
  rw [RingHom.mem_ker, map_pow] at h2
  have h3 : (pair k 3).toRingHom ((1 : k[X]) ⊗ₜ[k] (X : k[X]) - X ⊗ₜ 1) =
      Ideal.Quotient.mk _ (X : k[X]) := by
    simp [pair]
  rw [h3, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
  simpa using h2 2 (by norm_num)

/-- The pair `(0, t)` modulo `t ^ 3` lies in the second neighbourhood. -/
theorem factors_two_pair_three :
    ∃ l, l ≫ ι (str k k[X]) 2 =
      Spec.map (CommRingCat.ofHom (pair k 3).toRingHom) ≫ (pullbackSpecIso k k[X] k[X]).inv :=
  (factors_iff k k[X] 2 _ _).2 (ideal_pow_le_ker_pair k 2)

/-- The two projections of the first neighbourhood of the line differ. -/
theorem fst_ne_snd : fst (str k k[X]) 1 ≠ snd (str k k[X]) 1 := by
  intro h
  obtain ⟨l, hl⟩ := (factors_iff k k[X] 1 _ _).2 (ideal_pow_le_ker_pair k 1)
  have h' := congrArg (l ≫ ·) h
  simp only [fst, snd, ← Category.assoc, hl] at h'
  simp only [Category.assoc, pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd,
    ← Spec.map_comp] at h'
  have h'' := congrArg (fun t => t.hom (X : k[X])) (Spec.map_injective h')
  change pair k 2 ((X : k[X]) ⊗ₜ[k] 1) = pair k 2 (1 ⊗ₜ[k] (X : k[X])) at h''
  simp [pair] at h''
  rw [eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h''
  simpa using h'' 1 (by norm_num)

end Line

/-- A closed subscheme lies in the subschemes that the powers of its ideal sheaf cut out, as a
closed subscheme with the same points. -/
theorem exists_lift_subscheme_pow {X Y : Scheme.{u}} (e : X ⟶ Y) [IsClosedImmersion e] (n : ℕ) :
    ∃ d : X ⟶ (e.ker ^ (n + 1)).subscheme,
      d ≫ (e.ker ^ (n + 1)).subschemeι = e ∧ IsClosedImmersion d ∧ Surjective d := by
  have hi : (e.ker ^ (n + 1)).subschemeι.ker = e.ker ^ (n + 1) := IdealSheafData.ker_subschemeι _
  let d := IsClosedImmersion.lift (e.ker ^ (n + 1)).subschemeι e (hi.trans_le fun U => by
    rw [IdealSheafData.ideal_pow]
    exact Ideal.pow_le_self (Nat.succ_ne_zero n))
  have hd : d ≫ (e.ker ^ (n + 1)).subschemeι = e := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (d ≫ (e.ker ^ (n + 1)).subschemeι) := by rwa [hd]
  refine ⟨d, hd, .of_comp_isClosedImmersion d (e.ker ^ (n + 1)).subschemeι, ⟨fun x => ?_⟩⟩
  have h : (e.ker ^ (n + 1)).subschemeι x ∈ Set.range e := by
    rw [← e.isClosedEmbedding.isClosed_range.closure_eq, ← Hom.support_ker,
      ← IdealSheafData.support_pow_succ _ n, ← IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h
  exact ⟨y, (e.ker ^ (n + 1)).subschemeι.isClosedEmbedding.injective
    (by rw [← Hom.comp_apply, hd, hy])⟩

/-- **Every morphism,** separated or not, has its diagonal in each neighbourhood, as a closed
subscheme with the same points. -/
theorem exists_diagonal {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    ∃ d : X ⟶ diagonalNeighbourhood f n,
      d ≫ ι f n = pullback.diagonal f ∧ IsClosedImmersion d ∧ Surjective d :=
  let ⟨d, hd, h⟩ := exists_lift_subscheme_pow (pullback.diagonal f).liftCoborder n
  ⟨d, (congrArg (· ≫ (pullback.diagonal f).coborderRange.ι) hd).trans
    (pullback.diagonal f).liftCoborder_ι, h⟩

/-- The subschemes cut out by the powers of the ideal sheaf of a closed subscheme of an open
subscheme commute with base change. -/
theorem exists_isPullback_subscheme_pow {X X' Y Y' : Scheme.{u}} {φ : Y' ⟶ Y} {V : Y.Opens}
    {V' : Y'.Opens} (hV : V' = φ ⁻¹ᵁ V) (e : X ⟶ V) (e' : X' ⟶ V') [IsClosedImmersion e]
    [IsClosedImmersion e'] {j : X' ⟶ X} (h : IsPullback j (e' ≫ V'.ι) (e ≫ V.ι) φ) (m : ℕ) :
    ∃ v : (e'.ker ^ m).subscheme ⟶ (e.ker ^ m).subscheme,
      IsPullback v ((e'.ker ^ m).subschemeι ≫ V'.ι) ((e.ker ^ m).subschemeι ≫ V.ι) φ := by
  subst hV
  have hφ := isPullback_morphismRestrict φ V
  have hj : j ≫ e = e' ≫ φ ∣_ V := by simpa [← cancel_mono V.ι] using h.w
  have hm : (e.ker ^ m).comap (φ ∣_ V) = e'.ker ^ m := by
    rw [IdealSheafData.comap_pow, ← IdealSheafData.ker_fst_of_isClosedImmersion,
      ← (IsPullback.of_bot h hj hφ).flip.isoPullback_hom_fst, Hom.ker_comp_of_isIso]
  refine ⟨IdealSheafData.subschemeMap _ _ _ (IdealSheafData.le_map_iff_comap_le.2 hm.le),
    (isPullback_of_isClosedImmersion _ _ _ _
      (IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm ?_).flip.paste_vert hφ⟩
  rw [IdealSheafData.ker_subschemeι, IdealSheafData.ker_subschemeι, hm]

/-- **The neighbourhoods are local on `X`,** whether `f` is separated or not: that of an open
subscheme `U` is the inverse image of `U` along each projection. -/
theorem exists_isPullback_of_isOpenImmersion {U X S : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ S) (n : ℕ) :
    ∃ v : diagonalNeighbourhood (j ≫ f) n ⟶ diagonalNeighbourhood f n,
      IsPullback v (fst (j ≫ f) n) (fst f n) j ∧ IsPullback v (snd (j ≫ f) n) (snd f n) j := by
  let φ : pullback (j ≫ f) (j ≫ f) ⟶ pullback f f :=
    pullback.map _ _ _ _ j j (𝟙 S) (Category.comp_id _) (Category.comp_id _)
  have hΔ : IsPullback j (pullback.diagonal (j ≫ f)) (pullback.diagonal f) φ := by
    refine (pullback_map_diagonal_isPullback j j f).of_iso' (asIso (pullback.diagonal j))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (pullback.hom_ext ?_ ?_) (by simp)
      (by simp [φ])
    · rw [Category.assoc, pullback.lift_fst]; simp
    · rw [Category.assoc, pullback.lift_snd]; simp
  have hr : Set.range (pullback.diagonal (j ≫ f)) = φ ⁻¹' Set.range (pullback.diagonal f) := by
    rw [← Scheme.Pullback.range_snd, ← hΔ.isoPullback_hom_snd]
    exact hΔ.isoPullback.hom.surjective.range_comp _
  obtain ⟨v, hv⟩ : ∃ v : diagonalNeighbourhood (j ≫ f) n ⟶ diagonalNeighbourhood f n,
      IsPullback v (ι (j ≫ f) n) (ι f n) φ :=
    exists_isPullback_subscheme_pow (TopologicalSpace.Opens.ext
      ((congrArg coborder hr).trans (φ.isOpenEmbedding.coborder_preimage _)))
      (pullback.diagonal f).liftCoborder (pullback.diagonal (j ≫ f)).liftCoborder
      (by simpa using hΔ) (n + 1)
  have : IsOpenImmersion v := MorphismProperty.of_isPullback hv.flip inferInstance
  have : Mono (ι f n) := inferInstanceAs
    (Mono (IdealSheafData.subschemeι _ ≫ (pullback.diagonal f).coborderRange.ι))
  obtain ⟨d, hd, -, hs⟩ := exists_diagonal f n
  obtain ⟨d', hd', -⟩ := exists_diagonal (j ≫ f) n
  have hv' : d' ≫ v = j ≫ d := by
    rw [← cancel_mono (ι f n), Category.assoc, hv.w, reassoc_of% hd', Category.assoc, hd, hΔ.w]
  have key (p : diagonalNeighbourhood f n ⟶ X) (p' : diagonalNeighbourhood (j ≫ f) n ⟶ U)
      (hp : v ≫ p = p' ≫ j) (hdp : d ≫ p = 𝟙 X) : IsPullback v p' p j := by
    refine (IsOpenImmersion.isPullback p' v j p hp (TopologicalSpace.Opens.ext
      (Set.Subset.antisymm (fun y hy => ?_) ?_))).flip
    · obtain ⟨x, rfl⟩ := hs.surj y
      obtain ⟨u, hu⟩ : p (d x) ∈ Set.range j := hy
      rw [← Hom.comp_apply, hdp] at hu
      exact ⟨d' u, by rw [← Hom.comp_apply, hv', Hom.comp_apply, hu]; rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨p' y, by rw [← Hom.comp_apply, ← hp, Hom.comp_apply]⟩
  refine ⟨v, key _ _ ?_ ?_, key _ _ ?_ ?_⟩
  · rw [fst, reassoc_of% hv.w, pullback.lift_fst, fst, Category.assoc]
  · rw [fst, reassoc_of% hd, pullback.diagonal_fst]
  · rw [snd, reassoc_of% hv.w, pullback.lift_snd, snd, Category.assoc]
  · rw [snd, reassoc_of% hd, pullback.diagonal_snd]

section Order

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

/-- If the ideal of the diagonal is its own power, the neighbourhood is the diagonal. -/
theorem isIso_diag_of_ker_le (n : ℕ)
    (h : (pullback.diagonal f).ker ≤ (pullback.diagonal f).ker ^ (n + 1)) : IsIso (diag f n) := by
  let l := IsClosedImmersion.lift (pullback.diagonal f) (ι f n) (h.trans_eq (ker_ι f n).symm)
  have hl : l ≫ pullback.diagonal f = ι f n := IsClosedImmersion.lift_fac _ _ _
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono (pullback.diagonal f), Category.assoc, hl, diag_ι, Category.id_comp]
  · rw [← cancel_mono (ι f n), Category.assoc, diag_ι, hl, Category.id_comp]

/-- The neighbourhood of order zero is the diagonal. -/
theorem isIso_diag_zero : IsIso (diag f 0) :=
  isIso_diag_of_ker_le f 0 (pow_one _).ge

/-- A monomorphism has trivial neighbourhoods of the diagonal. -/
theorem isIso_diag_of_mono [Mono f] (n : ℕ) : IsIso (diag f n) := by
  have hd : (pullback.diagonal f).ker = ⊥ := Hom.ker_eq_bot_of_isIso _
  exact isIso_diag_of_ker_le f n (by rw [hd]; exact bot_le)

end Order

end

end AlgebraicGeometry.Scheme.diagonalNeighbourhood.Sanity
