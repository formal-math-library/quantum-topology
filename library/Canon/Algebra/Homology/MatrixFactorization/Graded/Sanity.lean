import Canon.Algebra.Homology.MatrixFactorization.Graded
import Canon.MatrixFactorization.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.TensorProduct.Finite

section

open CategoryTheory MvPolynomial GradedMatrixFactorization
open scoped TensorProduct

/-- Each generator `xᵢ` of `R = k[xᵢ]` is homogeneous of degree `wt i`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem MvPolynomial.X_mem_positiveGrading (k : Type) [CommRing k] {σ : Type} (wt : σ → ℕ+)
    (i : σ) : X i ∈ positiveGrading k wt ((wt i : ℕ) : ℤ) :=
  isWeightedHomogeneous_X (R := k) _ i

/-- The grading is positive: over a nontrivial `k` no generator `xᵢ` lies in degree `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem MvPolynomial.X_not_mem_positiveGrading_zero (k : Type) [CommRing k] [Nontrivial k]
    {σ : Type} (wt : σ → ℕ+) (i : σ) : X i ∉ positiveGrading k wt 0 := fun h => by
  have e := IsWeightedHomogeneous.inj_right (X_ne_zero i)
    (isWeightedHomogeneous_X (R := k) (fun i => ((wt i : ℕ) : ℤ)) i) h
  have := (wt i).pos
  omega

/-- A 2-periodic complex of finite modules over a Noetherian ring has finite cohomology. -/
theorem TwoPeriodicComplex.finite_cohomology {K : Type} [CommRing K] [IsNoetherianRing K]
    (C : TwoPeriodicComplex.{0} K) [Module.Finite K C.X₀] [Module.Finite K C.X₁] :
    Module.Finite K (TwoPeriodicComplex.cohomology C) :=
  inferInstance

/-- A 2-periodic complex whose two differentials vanish has cohomology mapping onto `M⁰`.
-/
theorem TwoPeriodicComplex.exists_surjective_of_d_eq_zero {K : Type} [CommRing K]
    (C : TwoPeriodicComplex.{0} K) (h₀ : C.d₀ = 0) (h₁ : C.d₁ = 0) :
    ∃ f : TwoPeriodicComplex.cohomology C →ₗ[K] C.X₀, Function.Surjective f := by
  have hle : (LinearMap.range C.d₁).comap (LinearMap.ker C.d₀).subtype ≤
      LinearMap.ker (LinearMap.ker C.d₀).subtype := by
    rw [h₁, LinearMap.range_zero, Submodule.comap_bot]
  refine ⟨(Submodule.liftQ _ _ hle) ∘ₗ LinearMap.fst K _ _, fun y => ?_⟩
  have hy : y ∈ LinearMap.ker C.d₀ := by rw [h₀]; exact LinearMap.mem_ker.2 rfl
  exact ⟨(Submodule.Quotient.mk ⟨y, hy⟩, 0), rfl⟩

namespace GradedMatrixFactorization

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℤ → σ}
  [SetLike.GradedMonoid 𝒜] {δ : ℤ}

/-- A graded factorization viewed as one of an equal potential. -/
def congrPot {w w' : R} (M : GradedMatrixFactorization.{0} 𝒜 δ w) (h : w = w') :
    GradedMatrixFactorization.{0} 𝒜 δ w' :=
  ⟨⟨M.X₀, M.X₁, M.d₀, M.d₁, h ▸ M.d₁_comp_d₀, h ▸ M.d₀_comp_d₁⟩,
    M.ι₀, M.ι₁, M.basis₀, M.basis₁, M.deg₀, M.deg₁,
    M.d₀_isHomogeneous, M.d₁_isHomogeneous⟩

/-- `{1, w} = (R --1--> R{δ} --w--> R)` is contractible: its identity is homotopic to the zero
morphism through the homotopy `(0, 1)`, which has degree `-δ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem koszulPair_one_homotopic_zero {w : R} (hw : w ∈ 𝒜 (2 * δ)) :
    homotopic (𝟙 (koszulPair (1 : R) w (SetLike.GradedOne.one_mem (A := 𝒜)) hw (zero_add _)))
      0 := by
  refine ⟨⟨0, LinearMap.id, LinearMap.ext fun (x : R) => ?_, LinearMap.ext fun (x : R) => ?_⟩,
    fun n x _ i => ?_, fun n x hx i => ?_⟩
  · show x - 0 = 1 * x + w * 0
    ring
  · show x - 0 = 0 + 1 * x
    ring
  · simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _
  · have hx' := hx PUnit.unit
    simp only [koszulPair] at hx' ⊢
    convert hx' using 2 <;> first | omega | rfl

/-- A graded factorization with a basis vector in `M⁰` forces `w ∈ 𝒜 (2δ)`: `d₁ d₀ = w` sends the
basis vector `e` of degree `deg e` to `w e`, of degree `deg e + 2δ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem potential_mem_of_nonempty {w : R} (M : GradedMatrixFactorization.{0} 𝒜 δ w)
    [Nonempty M.ι₀] : w ∈ 𝒜 (2 * δ) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty M.ι₀›
  have hb : M.basis₀.IsHomogeneous 𝒜 M.deg₀ (M.deg₀ i) (M.basis₀ i) := fun j => by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [sub_self]
      exact SetLike.GradedOne.one_mem
    · exact zero_mem _
  have h2 := M.d₁_isHomogeneous _ _ (M.d₀_isHomogeneous _ _ hb) i
  have hc : M.d₁ (M.d₀ (M.basis₀ i)) = w • M.basis₀ i :=
    LinearMap.congr_fun M.d₁_comp_d₀ (M.basis₀ i)
  rw [hc, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h2
  convert h2 using 2
  ring

omit [AddSubgroupClass σ R] [SetLike.GradedMonoid 𝒜] in
/-- Degenerate case: for every `w`, homogeneous or not, the zero factorization `0 ⇄ 0` with empty
bases is a graded factorization of `w`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem exists_isEmpty_basis (w : R) :
    ∃ M : GradedMatrixFactorization.{0} 𝒜 δ w, IsEmpty M.ι₀ ∧ IsEmpty M.ι₁ :=
  ⟨⟨⟨ModuleCat.of R PUnit, ModuleCat.of R PUnit, 0, 0,
    LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _,
    LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _⟩,
    PEmpty, PEmpty, Module.Basis.empty _, Module.Basis.empty _, PEmpty.elim, PEmpty.elim,
    fun _ _ _ i => i.elim, fun _ _ _ i => i.elim⟩, inferInstanceAs (IsEmpty PEmpty),
    inferInstanceAs (IsEmpty PEmpty)⟩

omit [AddSubgroupClass σ R] [SetLike.GradedMonoid 𝒜] in
/-- `{m}` raises degrees by `m`: `x` has degree `n + m` in `M{m}` iff it has degree `n` in `M`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem gradingShift_isHomogeneous_iff {w : R} (M : GradedMatrixFactorization.{0} 𝒜 δ w)
    (m n : ℤ) (x : M.X₀) :
    ((gradingShift m).obj M).basis₀.IsHomogeneous 𝒜 ((gradingShift m).obj M).deg₀ (n + m) x ↔
      M.basis₀.IsHomogeneous 𝒜 M.deg₀ n x := by
  show (∀ i, M.basis₀.repr x i ∈ 𝒜 (n + m - (M.deg₀ i + m))) ↔
    ∀ i, M.basis₀.repr x i ∈ 𝒜 (n - M.deg₀ i)
  simp only [add_sub_add_right_eq_sub]

omit [SetLike.GradedMonoid 𝒜] in
/-- `⟨1⟩` commutes with `{m}`: `(M{m})⟨1⟩ = (M⟨1⟩){m}`, an equality of graded factorizations.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_gradingShift_obj {w : R} (M : GradedMatrixFactorization.{0} 𝒜 δ w) (m : ℤ) :
    parityShift.obj ((gradingShift m).obj M) = (gradingShift m).obj (parityShift.obj M) :=
  rfl

omit [AddSubgroupClass σ R] [SetLike.GradedMonoid 𝒜] in
/-- Grading shifts add: `M{m}{m'} = M{m + m'}`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem gradingShift_gradingShift_obj {w : R} (M : GradedMatrixFactorization.{0} 𝒜 δ w)
    (m m' : ℤ) :
    (gradingShift m').obj ((gradingShift m).obj M) = (gradingShift (m + m')).obj M := by
  simp only [gradingShift, add_assoc]

omit [AddSubgroupClass σ R] [SetLike.GradedMonoid 𝒜] in
/-- The shift by `0` is the identity on objects: `M{0} = M`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem gradingShift_zero_obj {w : R} (M : GradedMatrixFactorization.{0} 𝒜 δ w) :
    (gradingShift 0).obj M = M := by
  simp only [gradingShift, add_zero]

/-- The identity `{a, b}⟨1⟩ = {b, a}{deg b - δ}` of §5, realised by the isomorphism `(1, -1)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
theorem koszulPair_parityShift_iso (a b : R) {p q : ℤ} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q)
    (hpq : p + q = 2 * δ) :
    ∃ e : parityShift.obj (koszulPair a b ha hb hpq) ≅
        (gradingShift (q - δ)).obj (congrPot (koszulPair b a hb ha (by omega)) (mul_comm b a)),
      e.hom.1.f₀ = LinearMap.id ∧ e.hom.1.f₁ = -LinearMap.id := by
  refine ⟨⟨⟨⟨LinearMap.id, -LinearMap.id, LinearMap.ext fun (x : R) => ?_,
    LinearMap.ext fun (x : R) => ?_⟩, fun n x hx i => ?_, fun n x hx i => ?_⟩,
    ⟨⟨LinearMap.id, -LinearMap.id, LinearMap.ext fun (x : R) => ?_,
    LinearMap.ext fun (x : R) => ?_⟩, fun n x hx i => ?_, fun n x hx i => ?_⟩,
    Subtype.ext (Duplex.Hom.ext (LinearMap.ext fun (x : R) => rfl)
      (LinearMap.ext fun (x : R) => neg_neg x)),
    Subtype.ext (Duplex.Hom.ext (LinearMap.ext fun (x : R) => rfl)
      (LinearMap.ext fun (x : R) => neg_neg x))⟩, rfl, rfl⟩
  · show -(-(b * x)) = b * x
    ring
  · show -(a * x) = a * -x
    ring
  all_goals first
    | (show -(b * x) = -(b * x); rfl)
    | (show a * x = -(a * -x); ring)
    | (have hx' := hx PUnit.unit
       simp only [parityShift, gradingShift, congrPot, koszulPair] at hx' ⊢
       first
         | (convert hx' using 2 <;> first | omega | rfl)
         | (convert neg_mem hx' using 2 <;> first | omega |
             exact congrArg (fun f => f i) (map_neg (Module.Basis.singleton PUnit R).repr x)))

/-- `R^(ℕ) --1--> R^(ℕ){δ} --w--> R^(ℕ)`, a graded factorization of infinite rank. -/
noncomputable def freeContractible {w : R} (hw : w ∈ 𝒜 (2 * δ)) :
    GradedMatrixFactorization.{0} 𝒜 δ w :=
  ⟨⟨ModuleCat.of R (ℕ →₀ R), ModuleCat.of R (ℕ →₀ R), LinearMap.id, w • LinearMap.id,
    by rw [LinearMap.comp_id], by rw [LinearMap.id_comp]⟩,
    ℕ, ℕ, Finsupp.basisSingleOne, Finsupp.basisSingleOne, fun _ => 0, fun _ => δ,
    fun n x hx i => by
      have h : x i ∈ 𝒜 (n - 0) := hx i
      show x i ∈ 𝒜 (n + δ - δ)
      convert h using 2
      omega,
    fun n x hx i => by
      have h : x i ∈ 𝒜 (n - δ) := hx i
      show w * x i ∈ 𝒜 (n + δ - 0)
      convert SetLike.GradedMul.mul_mem hw h using 2
      omega⟩

/-- A 2-periodic complex whose `d₀` is bijective has zero cohomology. -/
theorem subsingleton_cohomology_of_bijective {K : Type} [CommRing K]
    (C : TwoPeriodicComplex.{0} K) (h : Function.Bijective C.d₀) :
    Subsingleton (TwoPeriodicComplex.cohomology C) := by
  have h0 : Subsingleton (TwoPeriodicComplex.cohomologyZero C) := ⟨fun x y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx : x = 0 := Subtype.ext (h.1 ((LinearMap.mem_ker.1 x.2).trans (map_zero C.d₀).symm))
    have hy : y = 0 := Subtype.ext (h.1 ((LinearMap.mem_ker.1 y.2).trans (map_zero C.d₀).symm))
    rw [hx, hy]⟩
  have h1 : Subsingleton (TwoPeriodicComplex.cohomologyOne C) := ⟨fun x y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz⟩ := h.2 (x - y).1
    exact (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨z, hz⟩))⟩
  exact inferInstance

omit [AddSubgroupClass σ R] in
/-- `hmf_w` is cut out by cohomology, not rank: the infinite-rank contractible
`R^(ℕ) --1--> R^(ℕ){δ} --w--> R^(ℕ)` has finite-dimensional (zero) cohomology `H(M/𝔪M)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem freeContractible_hasFiniteDimensionalCohomology {w : R} (hw : w ∈ 𝒜 (2 * δ)) {K : Type}
    [CommRing K] (ε : R →+* K) (hε : ε w = 0) :
    HasFiniteDimensionalCohomology ε hε (freeContractible hw) := by
  show Module.Finite K (TwoPeriodicComplex.cohomology
    ((freeContractible hw).reduction ε hε))
  let := ε.toAlgebra
  have e : ∀ x, ((freeContractible hw).reduction ε hε).d₀ x = x :=
    fun x => LinearMap.congr_fun (LinearMap.baseChange_id (R := R) (A := K)) x
  have := subsingleton_cohomology_of_bijective _
    ⟨fun a b hab => by rwa [e, e] at hab, fun y => ⟨y, e y⟩⟩
  exact Module.Finite.of_finite

omit [AddSubgroupClass σ R] in
/-- `⊕_ℕ {a, b} = (R^(ℕ) --a--> R^(ℕ){δ - p} --b--> R^(ℕ))`, a countable direct sum of
copies of `{a, b}`. -/
noncomputable def freeKoszulPair (a b : R) {p q : ℤ} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q)
    (hpq : p + q = 2 * δ) : GradedMatrixFactorization.{0} 𝒜 δ (a * b) :=
  ⟨⟨ModuleCat.of R (ℕ →₀ R), ModuleCat.of R (ℕ →₀ R), a • LinearMap.id, b • LinearMap.id,
    by rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul, mul_comm],
    by rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul]⟩,
    ℕ, ℕ, Finsupp.basisSingleOne, Finsupp.basisSingleOne, fun _ => 0, fun _ => δ - p,
    fun n x hx i => by
      have h : x i ∈ 𝒜 (n - 0) := hx i
      show a * x i ∈ 𝒜 (n + δ - (δ - p))
      convert SetLike.GradedMul.mul_mem ha h using 2
      omega,
    fun n x hx i => by
      have h : x i ∈ 𝒜 (n - (δ - p)) := hx i
      show b * x i ∈ 𝒜 (n + δ - 0)
      convert SetLike.GradedMul.mul_mem hb h using 2
      omega⟩

omit [AddSubgroupClass σ R] [SetLike.GradedMonoid 𝒜] in
/-- Multiplication by `a` becomes `0` after base change along `ε` when `ε a = 0`. -/
theorem baseChange_smul_id_eq_zero {K : Type} [CommRing K] (ε : R →+* K) {a : R} (ha : ε a = 0)
    (X : ModuleCat.{0} R) :
    letI := ε.toAlgebra
    (a • LinearMap.id : X →ₗ[R] X).baseChange K = 0 := by
  let := ε.toAlgebra
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
    LinearMap.id_apply, ← algebraMap_smul K a z, RingHom.algebraMap_toAlgebra, ha, zero_smul,
    LinearMap.zero_apply]

omit [AddSubgroupClass σ R] in
/-- If `ε a = ε b = 0` over a nontrivial `K`, then `H(M/𝔪M)` of `⊕_ℕ {a, b}` maps onto
`K^(ℕ)`, so it is not a finite `K`-module. -/
theorem not_hasFiniteDimensionalCohomology_freeKoszulPair (a b : R) {p q : ℤ} (ha : a ∈ 𝒜 p)
    (hb : b ∈ 𝒜 q) (hpq : p + q = 2 * δ) {K : Type} [CommRing K] [Nontrivial K] (ε : R →+* K)
    (ha₀ : ε a = 0) (hb₀ : ε b = 0) (hw : ε (a * b) = 0) :
    ¬ HasFiniteDimensionalCohomology ε hw (freeKoszulPair a b ha hb hpq) := fun hfin => by
  let := ε.toAlgebra
  obtain ⟨f, hf⟩ := TwoPeriodicComplex.exists_surjective_of_d_eq_zero
    ((freeKoszulPair a b ha hb hpq).reduction ε hw)
    (baseChange_smul_id_eq_zero ε ha₀ _) (baseChange_smul_id_eq_zero ε hb₀ _)
  have : Module.Finite K _ := hfin
  have : Module.Finite K (K ⊗[R] (ℕ →₀ R)) := Module.Finite.of_surjective f hf
  have := Module.Finite.finite_basis (Algebra.TensorProduct.basis K
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)))
  exact not_finite ℕ

omit [AddSubgroupClass σ R] in
/-- If `ε a = ε b = 0` over a field `K`, then `{a, b}` has finite-dimensional, nonzero
cohomology `H(M/𝔪M) ≅ K × K`. -/
theorem koszulPair_cohomology (a b : R) {p q : ℤ} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q)
    (hpq : p + q = 2 * δ) {K : Type} [Field K] (ε : R →+* K) (ha₀ : ε a = 0) (hb₀ : ε b = 0)
    (hw : ε (a * b) = 0) :
    HasFiniteDimensionalCohomology ε hw (koszulPair a b ha hb hpq) ∧
      Nontrivial (TwoPeriodicComplex.cohomology
        ((koszulPair a b ha hb hpq).reduction ε hw)) := by
  let := ε.toAlgebra
  have hm : ∀ c : R, LinearMap.mulLeft R c = c • LinearMap.id :=
    fun c => LinearMap.ext fun y => (smul_eq_mul c y).symm
  let C := (koszulPair a b ha hb hpq).reduction ε hw
  have h₀ : C.d₀ = 0 := by
    show (LinearMap.mulLeft R a).baseChange K = 0
    rw [hm]
    exact baseChange_smul_id_eq_zero ε ha₀ (ModuleCat.of R R)
  have h₁ : C.d₁ = 0 := by
    show (LinearMap.mulLeft R b).baseChange K = 0
    rw [hm]
    exact baseChange_smul_id_eq_zero ε hb₀ (ModuleCat.of R R)
  obtain ⟨f, hf⟩ := TwoPeriodicComplex.exists_surjective_of_d_eq_zero C h₀ h₁
  have hfin : Module.Finite K (K ⊗[R] R) := inferInstance
  have hnt : Nontrivial (K ⊗[R] R) := nontrivial_of_ne _ _
    ((Algebra.TensorProduct.basis K (Module.Basis.singleton PUnit.{1} R)).ne_zero PUnit.unit)
  have : Nontrivial C.X₀ := hnt
  exact ⟨@TwoPeriodicComplex.finite_cohomology K _ _ C hfin hfin, hf.nontrivial⟩

end GradedMatrixFactorization

/-- The graded Koszul factorization `{x, x} = (R --x--> R{0} --x--> R)` of the `sl(2)` potential
`w = x²` over `R = ℚ[x]` with `deg x = 2`, so `δ = n + 1 = 2` (`n = 1`): both differentials are
multiplication by `x`, of degree `2 = δ`. The standard object of §5 (`{a, b}` with `a = b = x`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
noncomputable def GradedMatrixFactorization.sl2KoszulXX :
    GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2
      (X 0 * X 0) :=
  haveI := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := Fin 1)
    (w := fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ))
  koszulPair (X 0) (X 0) (MvPolynomial.X_mem_positiveGrading ℚ _ 0)
    (MvPolynomial.X_mem_positiveGrading ℚ _ 0) (by norm_num)

/-- The factorization `{x, x}` is genuinely nonzero: its `M⁰` is `ℚ[x]` and `d₀ 1 = x ≠ 0`.
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem GradedMatrixFactorization.sl2KoszulXX_d₀_one :
    GradedMatrixFactorization.sl2KoszulXX.d₀ (1 : MvPolynomial (Fin 1) ℚ) = X 0 := by
  show (X 0 : MvPolynomial (Fin 1) ℚ) * 1 = X 0
  rw [mul_one]

/-- Morphisms of graded factorizations have degree `0`: multiplication by `x` is a duplex
endomorphism of `{x, x}` over `ℚ[x]` (`deg x = 2`) but no morphism of graded factorizations has
it as underlying duplex map (it has degree `2`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem GradedMatrixFactorization.sl2KoszulXX_val_ne_X_smul_id
    (f : sl2KoszulXX ⟶ sl2KoszulXX) :
    f.1 ≠ (X 0 : MvPolynomial (Fin 1) ℚ) • 𝟙 sl2KoszulXX.toDuplex := fun h => by
  have h1 : sl2KoszulXX.basis₀.IsHomogeneous (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+))
      sl2KoszulXX.deg₀ 0 (show sl2KoszulXX.X₀ from (1 : MvPolynomial (Fin 1) ℚ)) := fun i => by
    show (Module.Basis.singleton PUnit (MvPolynomial (Fin 1) ℚ)).repr 1 PUnit.unit ∈
      positiveGrading ℚ (fun _ : Fin 1 => (2 : ℕ+)) (0 - 0)
    rw [Module.Basis.singleton_repr]
    exact isWeightedHomogeneous_one ℚ _
  have e := f.2.1 0 _ h1 PUnit.unit
  rw [h] at e
  change (Module.Basis.singleton PUnit (MvPolynomial (Fin 1) ℚ)).repr
    ((X 0 : MvPolynomial (Fin 1) ℚ) • (1 : MvPolynomial (Fin 1) ℚ)) PUnit.unit ∈
      positiveGrading ℚ (fun _ : Fin 1 => (2 : ℕ+)) (0 + 0 - 0) at e
  rw [Module.Basis.singleton_repr, smul_eq_mul, mul_one] at e
  exact MvPolynomial.X_not_mem_positiveGrading_zero ℚ _ 0 e

/-- Homotopy does not identify all maps: the identity of `{x, x}` over `ℚ[x]` (`deg x = 2`,
`w = x²`) is not homotopic to zero, since a homotopy would write `1` as a multiple of `x`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem GradedMatrixFactorization.sl2KoszulXX_id_not_homotopic_zero :
    ¬ homotopic (𝟙 sl2KoszulXX) 0 := by
  rintro ⟨h, -⟩
  obtain ⟨f₀, hf₀⟩ : ∃ f : MvPolynomial (Fin 1) ℚ →ₗ[MvPolynomial (Fin 1) ℚ]
      MvPolynomial (Fin 1) ℚ, f = h.h₀ := ⟨h.h₀, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : MvPolynomial (Fin 1) ℚ →ₗ[MvPolynomial (Fin 1) ℚ]
      MvPolynomial (Fin 1) ℚ, f = h.h₁ := ⟨h.h₁, rfl⟩
  have e : (1 : MvPolynomial (Fin 1) ℚ) - 0 = f₁ (X 0 * 1) + X 0 * f₀ 1 := by
    rw [hf₀, hf₁]
    exact LinearMap.congr_fun h.eq₀ (1 : MvPolynomial (Fin 1) ℚ)
  rw [sub_zero, ← smul_eq_mul (X 0) 1, map_smul, smul_eq_mul, ← mul_add] at e
  have e' := congrArg constantCoeff e
  simp at e'

/-- The degree of a linear map counts both shifts: the identity `R{1} → R` of `R = ℚ[x]`
(`deg x = 2`) is homogeneous of degree `k` exactly for `k = -1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
theorem LinearMap.id_isHomogeneous_shift_iff (k : ℤ) :
    (LinearMap.id : MvPolynomial (Fin 1) ℚ →ₗ[MvPolynomial (Fin 1) ℚ]
      MvPolynomial (Fin 1) ℚ).IsHomogeneous (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+))
        (Module.Basis.singleton PUnit (MvPolynomial (Fin 1) ℚ)) (fun _ => 1)
        (Module.Basis.singleton PUnit (MvPolynomial (Fin 1) ℚ)) (fun _ => 0) k ↔ k = -1 := by
  refine ⟨fun h => ?_, fun hk n x hx i => ?_⟩
  · have h1 := h 1 1 (fun _ => by
      rw [Module.Basis.singleton_repr, sub_self]
      exact isWeightedHomogeneous_one ℚ _) PUnit.unit
    rw [Module.Basis.singleton_repr] at h1
    have e := IsWeightedHomogeneous.inj_right one_ne_zero (isWeightedHomogeneous_one ℚ _) h1
    simp only at e
    omega
  · subst hk
    have h1 := hx PUnit.unit
    rw [Module.Basis.singleton_repr] at h1 ⊢
    rw [show n + -1 - 0 = n - 1 by ring]
    exact h1

/-- `{x, x}` lies in `hmf_w` of the source's case (`ℚ[x]`, `deg x = 2`, `w = x²`,
`𝔪 = (x)`), with nonzero cohomology: `H(M/𝔪M) = ℚ × ℚ`, both differentials vanishing mod `x`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem GradedMatrixFactorization.sl2KoszulXX_hasFiniteDimensionalCohomology :
    HasFiniteDimensionalCohomology (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ)
        (by rw [map_mul, constantCoeff_X, mul_zero]) sl2KoszulXX ∧
      Nontrivial (TwoPeriodicComplex.cohomology (sl2KoszulXX.reduction
        (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ)
        (by rw [map_mul, constantCoeff_X, mul_zero]))) :=
  haveI := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := Fin 1)
    (w := fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ))
  koszulPair_cohomology _ _ _ _ _ _ (constantCoeff_X ℚ 0) (constantCoeff_X ℚ 0) _

/-- `⊕_ℕ {x, x}` over `ℚ[x]` (`deg x = 2`), a graded factorization of `x²` of infinite
rank. -/
noncomputable def GradedMatrixFactorization.sl2FreeKoszulXX :
    GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2
      (X 0 * X 0) :=
  haveI := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := Fin 1)
    (w := fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ))
  freeKoszulPair (X 0) (X 0) (MvPolynomial.X_mem_positiveGrading ℚ _ 0)
    (MvPolynomial.X_mem_positiveGrading ℚ _ 0) (by norm_num)

/-- `hmf_w` excludes something: the infinite direct sum `⊕_ℕ {x, x}` over `ℚ[x]` (`deg x = 2`,
`w = x²`) does not have finite-dimensional cohomology, `H(M/𝔪M) ≅ ℚ^(ℕ) × ℚ^(ℕ)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem GradedMatrixFactorization.not_hasFiniteDimensionalCohomology_sl2FreeKoszulXX :
    ¬ HasFiniteDimensionalCohomology (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ)
      (by rw [map_mul, constantCoeff_X, mul_zero]) sl2FreeKoszulXX :=
  haveI := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := Fin 1)
    (w := fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ))
  not_hasFiniteDimensionalCohomology_freeKoszulPair _ _ _ _ _ _ (constantCoeff_X ℚ 0)
    (constantCoeff_X ℚ 0) _

namespace GradedMatrixFactorization

/-- The grading shift `{x, x}{1}` of the `sl(2)` factorization: the same duplex, every basis
vector raised in degree by `1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
noncomputable def sl2KoszulXXShift :
    GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2
      (X 0 * X 0) :=
  (gradingShift 1).obj sl2KoszulXX

/-- `{x, x}` and `{x, x}{1}` are told apart by their degrees: every basis vector of `M⁰` of
`{x, x}` has degree `0`, but the basis vector of `M⁰` of `{x, x}{1}` has degree `1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem sl2KoszulXX_deg₀_separates :
    (∀ i, sl2KoszulXX.deg₀ i = 0) ∧ ¬ ∀ i, sl2KoszulXXShift.deg₀ i = 0 :=
  ⟨fun _ => rfl, fun h => absurd (h PUnit.unit) (show (0 : ℤ) + 1 ≠ 0 by norm_num)⟩

/-- The potential `x²` over `ℚ[x]` (`deg x = 2`) is homogeneous of degree `2(n + 1) = 4`, `n = 1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem sl2Potential_mem_positiveGrading :
    (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) ∈
      positiveGrading ℚ (fun _ : Fin 1 => (2 : ℕ+)) (2 * (((1 : ℕ) : ℤ) + 1)) := by
  have h := (isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ)) 0).mul
    (isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ)) 0)
  have e : (2 : ℤ) * (((1 : ℕ) : ℤ) + 1) = (((2 : ℕ+) : ℕ) : ℤ) + (((2 : ℕ+) : ℕ) : ℤ) := by
    norm_num
  rw [e]
  exact h

/-- `hmf^all_w` is neither empty nor a point: in the homotopy category of `x²` over `ℚ[x]`
(`deg x = 2`, `δ = 2`) the objects `{x, x}` and `{x, x}{1}` are distinct.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem homotopyCategory_sl2_ne :
    (⟨sl2KoszulXX⟩ : GradedMatrixFactorization.HomotopyCategory.{0}
        (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2 (X 0 * X 0)) ≠
      ⟨sl2KoszulXXShift⟩ := fun h =>
  sl2KoszulXX_deg₀_separates.2 ((congrArg (fun M : GradedMatrixFactorization.HomotopyCategory.{0}
    (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2 (X 0 * X 0) => ∀ i, M.as.deg₀ i = 0) h).mp
      sl2KoszulXX_deg₀_separates.1)

/-- The potential `x²` vanishes at the maximal homogeneous ideal. -/
theorem constantCoeff_sl2Potential : constantCoeff (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by
  rw [map_mul, constantCoeff_X, mul_zero]

/-- `hmf_w` is neither empty nor a point: over `ℚ[x]` (`deg x = 2`, `w = x²`, `ε = constantCoeff`)
the classes of `{x, x}` and `{x, x}{1}` are distinct objects with finite-dimensional cohomology.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem finiteCohomologyHomotopyCategory_sl2_ne :
    (⟨⟨sl2KoszulXX⟩, sl2KoszulXX_hasFiniteDimensionalCohomology.1⟩ :
        FiniteCohomologyHomotopyCategory.{0}
        (𝒜 := positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (δ := 2)
        (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ)
        (by rw [map_mul, constantCoeff_X, mul_zero])) ≠
      ⟨⟨sl2KoszulXXShift⟩, sl2KoszulXX_hasFiniteDimensionalCohomology.1⟩ := fun h =>
  sl2KoszulXX_deg₀_separates.2 ((congrArg (fun M : FiniteCohomologyHomotopyCategory.{0}
    (𝒜 := positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (δ := 2)
    (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) (by rw [map_mul, constantCoeff_X, mul_zero]) =>
      ∀ i, M.obj.as.deg₀ i = 0) h).mp sl2KoszulXX_deg₀_separates.1)

/-- `hmf^all_w` agrees with Mathlib's `CategoryTheory.Quotient` by the homotopy relation: two
degree-`0` maps have the same class in `HomotopyCategory` iff they are homotopic (through
homotopies of degree `-δ`), by `CategoryTheory.Quotient.functor_map_eq_iff`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem homotopyCategory_map_eq_iff_homotopic {R : Type} [CommRing R] {σ : Type}
    [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}
    {M N : GradedMatrixFactorization.{0} 𝒜 δ w} (f g : M ⟶ N) :
    ((CategoryTheory.Quotient.functor (homotopic (𝒜 := 𝒜) (δ := δ) (w := w))).map f :
        (⟨M⟩ : GradedMatrixFactorization.HomotopyCategory.{0} 𝒜 δ w) ⟶ ⟨N⟩) =
      (CategoryTheory.Quotient.functor (homotopic (𝒜 := 𝒜) (δ := δ) (w := w))).map g ↔
        homotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

/-- In `hmf^all_w` the factorization `{1, w}` is a zero object: its identity becomes `0`, though
it is not `0` among the graded factorizations. -/
theorem homotopyCategory_id_koszulPair_one {R : Type} [CommRing R] {σ : Type} [SetLike σ R]
    [AddSubgroupClass σ R] {𝒜 : ℤ → σ} [SetLike.GradedMonoid 𝒜] {δ : ℤ} {w : R}
    (hw : w ∈ 𝒜 (2 * δ)) :
    𝟙 (⟨koszulPair (1 : R) w (SetLike.GradedOne.one_mem (A := 𝒜)) hw (zero_add _)⟩ :
        GradedMatrixFactorization.HomotopyCategory.{0} 𝒜 δ (1 * w)) = 0 :=
  CategoryTheory.Quotient.sound _ (koszulPair_one_homotopic_zero hw)

/-- An invertible potential leaves nothing: for `w = 1`, `δ = 0` the maps `f₀ ∘ d₁` and `0` are a
homotopy from any `f` to zero, so any two morphisms of `hmf^all_1` are equal. -/
theorem homotopyCategory_one_subsingleton :
    ∀ {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ)
      (X Y : GradedMatrixFactorization.HomotopyCategory.{0} 𝒜 0 (1 : R)),
      Subsingleton (X ⟶ Y) := by
  intro R _ σ _ _ 𝒜 X Y
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ f => ?_
  induction b using Quot.ind with | _ g => ?_
  apply CategoryTheory.Quotient.sound
  refine ⟨⟨0, (f.1.f₀ - g.1.f₀) ∘ₗ X.as.d₁, ?_, ?_⟩, fun n x _ i => ?_, fun n x hx => ?_⟩
  · rw [LinearMap.comp_zero, add_zero, LinearMap.comp_assoc, X.as.d₁_comp_d₀, one_smul,
      LinearMap.comp_id]
  · rw [LinearMap.zero_comp, zero_add, ← LinearMap.comp_assoc, LinearMap.comp_sub,
      ← f.1.comm₀, ← g.1.comm₀, ← LinearMap.sub_comp, LinearMap.comp_assoc, X.as.d₀_comp_d₁,
      one_smul, LinearMap.comp_id]
  · simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _
  · intro i
    have h1 := X.as.d₁_isHomogeneous n x hx
    have ef := f.2.1 _ _ h1 i
    have eg := g.2.1 _ _ h1 i
    simp only [neg_zero, add_zero] at ef eg ⊢
    rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, Finsupp.sub_apply]
    exact sub_mem ef eg

end GradedMatrixFactorization

universe v

namespace GradedMatrixFactorization

/-- `⟨1⟩` negates both differentials as it swaps them: `d⁰_{M⟨1⟩} = -d¹_M` and
`d¹_{M⟨1⟩} = -d⁰_M`, the source's `d^i_{M⟨1⟩} = -d^{i+1}_M` (§3, p. 19).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose);
§3, p. 19: `d^i_{M⟨1⟩} = -d^{i+1}_M`.
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_obj_d {R : Type} [CommRing R] {σ : Type} [SetLike σ R]
    [AddSubgroupClass σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) :
    (parityShift.obj M).d₀ = (-M.d₁ : M.X₁ →ₗ[R] M.X₀) ∧
      (parityShift.obj M).d₁ = (-M.d₀ : M.X₀ →ₗ[R] M.X₁) :=
  ⟨rfl, rfl⟩

/-- The sign of `⟨1⟩` at a value: on `{x, x}` over `ℚ[x]` (`deg x = 2`, `w = x²`) the
differential `d¹` of `{x, x}⟨1⟩` sends `1` to `-x` (the unsigned swap would give `x`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose);
§3, p. 19: `d^i_{M⟨1⟩} = -d^{i+1}_M`.
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_sl2KoszulXX_d₁_one :
    (parityShift.obj sl2KoszulXX).d₁ (1 : MvPolynomial (Fin 1) ℚ) = -X 0 := by
  show -((X 0 : MvPolynomial (Fin 1) ℚ) * 1) = -X 0
  rw [mul_one]

/-- `⟨1⟩` is not the bare swap of the two differentials: on `{x, x}` over `ℚ[x]` (`deg x = 2`,
`w = x²`) the differential `d¹` of `{x, x}⟨1⟩` is not the differential `d⁰` of `{x, x}` (they are
multiplication by `-x` and by `x`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose);
§3, p. 19: `d^i_{M⟨1⟩} = -d^{i+1}_M`.
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_sl2KoszulXX_d₁_ne :
    (parityShift.obj sl2KoszulXX).d₁ ≠
      (sl2KoszulXX.d₀ : sl2KoszulXX.X₀ →ₗ[MvPolynomial (Fin 1) ℚ] sl2KoszulXX.X₁) := by
  intro h
  have h1 := LinearMap.congr_fun h (1 : MvPolynomial (Fin 1) ℚ)
  have h2 : -((X 0 : MvPolynomial (Fin 1) ℚ) * 1) = X 0 * 1 := h1
  rw [mul_one, neg_eq_iff_add_eq_zero, ← two_mul] at h2
  exact X_ne_zero (0 : Fin 1) ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

end GradedMatrixFactorization

/-- `constantCoeff` is tied to the grading from one side: it is onto `k`, and it kills every
homogeneous piece of nonzero degree, so its kernel contains the maximal homogeneous ideal.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem MvPolynomial.constantCoeff_surjective_and_eq_zero_of_mem_positiveGrading (k : Type)
    [CommRing k] {σ : Type} (wt : σ → ℕ+) :
    Function.Surjective (constantCoeff : MvPolynomial σ k →+* k) ∧
      ∀ n : ℤ, n ≠ 0 → ∀ p ∈ positiveGrading k wt n, constantCoeff p = 0 :=
  ⟨fun a => ⟨C a, constantCoeff_C σ a⟩, fun _ hn p hp =>
    (congrFun constantCoeff_eq p).trans
      (IsWeightedHomogeneous.coeff_eq_zero hp 0 (by rw [map_zero]; exact fun h => hn h.symm))⟩

/-- `constantCoeff` is the quotient by the maximal homogeneous ideal: its kernel is the ideal
generated by the homogeneous pieces of positive degree.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem MvPolynomial.ker_constantCoeff_eq_span_positiveGrading (k : Type) [CommRing k]
    {σ : Type} (wt : σ → ℕ+) :
    RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) =
      Ideal.span {p | ∃ n : ℤ, 0 < n ∧ p ∈ positiveGrading k wt n} := by
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
  · have hX : p ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial σ k)) := by
      refine mem_ideal_span_X_image.2 fun m hm => ?_
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (mem_support_iff.1 hm) ((congrFun constantCoeff_eq p).symm.trans
          (RingHom.mem_ker.1 hp))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
      exact ⟨i, Set.mem_univ _, by simpa using hi⟩
    rw [Set.image_univ] at hX
    refine Ideal.span_mono ?_ hX
    rintro _ ⟨i, rfl⟩
    exact ⟨_, by exact_mod_cast (wt i).pos, MvPolynomial.X_mem_positiveGrading k wt i⟩
  · rintro p ⟨n, hn, hp⟩
    exact RingHom.mem_ker.2
      ((constantCoeff_surjective_and_eq_zero_of_mem_positiveGrading k wt).2 n hn.ne' p hp)

namespace KhovanovRozansky

open GradedMatrixFactorization

/-- `hmf_w` is a proper part of `hmf^all_w`: in the same setting not every graded factorization
represents an object of it. -/
theorem finiteCohomologyHomotopyCategory_sl2_not_all :
    ¬ ∀ (hw : constantCoeff (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) = 0)
      (M : GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2
        (X 0 * X 0)),
      ∃ Y : FiniteCohomologyHomotopyCategory.{0} (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) hw,
        Y.toFactorization = M := fun h =>
  have hw : constantCoeff (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by simp
  let ⟨Y, hY⟩ := h hw sl2FreeKoszulXX
  not_hasFiniteDimensionalCohomology_sl2FreeKoszulXX (hY ▸ Y.property)

/-- `hmf_w` of §5 is a proper part of `hmf^all_w`: over `ℚ[x]` (`deg x = 2`, `n = 1`, `w = x²`)
the class of `⊕_ℕ {x, x}` is no object of it.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem finiteCohomologyHMF_sl2_not_all
    (h₀ : constantCoeff (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) = 0) :
    ¬ ∀ M : GradedMatrixFactorization.HomotopyCategory.{0}
        (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (((1 : ℕ) : ℤ) + 1) (X 0 * X 0),
      ∃ Y : GradedMatrixFactorization.FiniteCohomologyHomotopyCategory.{0, 0, 0}
        (𝒜 := positiveGrading ℚ (fun _ : Fin 1 => (2 : ℕ+))) (δ := ((1 : ℕ) : ℤ) + 1) (w := (X 0 * X 0))
        (constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) h₀, Y.obj = M := fun h => by
  obtain ⟨Y, hY⟩ := h ⟨sl2FreeKoszulXX⟩
  have hp := Y.property
  rw [hY] at hp
  exact not_hasFiniteDimensionalCohomology_sl2FreeKoszulXX hp

end KhovanovRozansky

namespace MvPolynomial

/-- A linear `w` is not a potential: `x ∉ 𝔪²` in `ℚ[x]`, since `x = x² q` would give `x q = 1`,
whose constant coefficient is `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. ~22).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem not_isPotential_X : ¬ IsPotential (X 0 : MvPolynomial (Fin 1) ℚ) := fun h => by
  have hr : Set.range (X : Fin 1 → MvPolynomial (Fin 1) ℚ) = {X 0} :=
    Set.ext fun p => ⟨fun ⟨i, hi⟩ => by rw [← hi, Subsingleton.elim i 0]; rfl,
      fun hp => ⟨0, (Set.mem_singleton_iff.1 hp).symm⟩⟩
  have h1 := h.1
  rw [hr, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  have e : X 0 * (X 0 * q) = X 0 * 1 := by rw [mul_one, ← mul_assoc, ← sq, ← hq]
  have e' := congrArg constantCoeff (mul_left_cancel₀ (X_ne_zero 0) e)
  simp at e'

/-- `w = 0` is not a potential: its Jacobian ideal is `0`, and `ℚ[x]` is not finite-dimensional.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. ~22).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem not_isPotential_zero : ¬ IsPotential (0 : MvPolynomial (Fin 1) ℚ) := fun h => by
  have hbot : Ideal.span (Set.range fun i : Fin 1 => pderiv i (0 : MvPolynomial (Fin 1) ℚ)) = ⊥ :=
    Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact map_zero _)
  have := h.2
  have hinj : Function.Injective (Ideal.Quotient.mkₐ ℚ (Ideal.span (Set.range fun i : Fin 1 =>
      pderiv i (0 : MvPolynomial (Fin 1) ℚ)))).toLinearMap := fun a b hab => by
    have hab' := (Ideal.Quotient.eq).1 hab
    rw [hbot, Ideal.mem_bot] at hab'
    exact sub_eq_zero.1 hab'
  have : Module.Finite ℚ (MvPolynomial (Fin 1) ℚ) := FiniteDimensional.of_injective _ hinj
  have := Module.Finite.finite_basis (basisMonomials (Fin 1) ℚ)
  exact not_finite (Fin 1 →₀ ℕ)

/-- For `N ≥ 2`, `x^N` is a potential over `ℚ[x]`, and its Jacobian algebra
`ℚ[x]/(N x^{N-1}) = ℚ[x]/(x^{N-1})` has dimension `N - 1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. ~22).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem isPotential_X_pow (N : ℕ) (hN : 2 ≤ N) :
    IsPotential ((X 0) ^ N : MvPolynomial (Fin 1) ℚ) ∧
      Module.finrank ℚ (MvPolynomial (Fin 1) ℚ ⧸
        Ideal.span (Set.range fun i : Fin 1 => pderiv i ((X 0) ^ N : MvPolynomial (Fin 1) ℚ))) =
        N - 1 := by
  have hJ : Ideal.span (Set.range fun i : Fin 1 =>
      pderiv i ((X 0) ^ N : MvPolynomial (Fin 1) ℚ)) =
        Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ (N - 1)} := by
    have hr : (Set.range fun i : Fin 1 => pderiv i ((X 0) ^ N : MvPolynomial (Fin 1) ℚ)) =
        {(N : MvPolynomial (Fin 1) ℚ) * X 0 ^ (N - 1)} := by
      rw [Set.range_unique]
      congr 1
      show pderiv 0 ((X 0) ^ N : MvPolynomial (Fin 1) ℚ) = _
      rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul]
    rw [hr]
    refine Ideal.span_singleton_mul_left_unit ?_ _
    rw [← map_natCast (C : ℚ →+* MvPolynomial (Fin 1) ℚ)]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))).map C
  let e := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
  have he : e (X 0 ^ (N - 1)) = Polynomial.X ^ (N - 1) := by
    rw [map_pow]
    simp [e]
  let q : (MvPolynomial (Fin 1) ℚ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ (N - 1)}) ≃ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ (N - 1) : Polynomial ℚ) :=
    Ideal.quotientEquivAlg _ _ e (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun p => Ideal.span {p}) he.symm)
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ℚ) (N - 1))
  have hfin : Module.Finite ℚ
      (MvPolynomial (Fin 1) ℚ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ (N - 1)}) :=
    haveI := pb.finite
    Module.Finite.equiv q.symm.toLinearEquiv
  have hrank : Module.finrank ℚ
      (MvPolynomial (Fin 1) ℚ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ (N - 1)}) =
        N - 1 := by
    rw [q.toLinearEquiv.finrank_eq, pb.finrank]
    exact Polynomial.natDegree_X_pow _
  have hsq : ((X 0) ^ N : MvPolynomial (Fin 1) ℚ) ∈
      Ideal.span (Set.range (X : Fin 1 → MvPolynomial (Fin 1) ℚ)) ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    have e : ((X 0) ^ (2 + m) : MvPolynomial (Fin 1) ℚ) = X 0 * X 0 * X 0 ^ m := by ring
    rw [e, pow_two]
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_mul (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨0, rfl⟩))
  rw [hJ]
  exact ⟨⟨hsq, by rw [hJ]; exact hfin⟩, hrank⟩

end MvPolynomial

namespace KhovanovRozansky

open GradedMatrixFactorization

end KhovanovRozansky

/-- `⟨1⟩` keeps the grading that `{m}` raised: in `{x, x}{1}⟨1⟩` over `ℚ[x]` (`deg x = 2`, `w = x²`)
the generator `1` of `M{1}⟨1⟩⁰ = M¹{1}` is homogeneous of degree `1`, its degree in `{x, x}{1}`, and
not of degree `0`, its degree in `{x, x}`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem GradedMatrixFactorization.parityShift_sl2KoszulXXShift_isHomogeneous :
    (parityShift.obj sl2KoszulXXShift).basis₀.IsHomogeneous
        (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (parityShift.obj sl2KoszulXXShift).deg₀ 1
        (show (parityShift.obj sl2KoszulXXShift).X₀ from (1 : MvPolynomial (Fin 1) ℚ)) ∧
      ¬ (parityShift.obj sl2KoszulXXShift).basis₀.IsHomogeneous
        (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (parityShift.obj sl2KoszulXXShift).deg₀ 0
        (show (parityShift.obj sl2KoszulXXShift).X₀ from (1 : MvPolynomial (Fin 1) ℚ)) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · change (Module.Basis.singleton PUnit (MvPolynomial (Fin 1) ℚ)).repr 1 PUnit.unit ∈
      positiveGrading ℚ (fun _ : Fin 1 => (2 : ℕ+)) (1 - ((2 - (((2 : ℕ+) : ℕ) : ℤ)) + 1))
    rw [Module.Basis.singleton_repr]
    convert isWeightedHomogeneous_one ℚ (fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ)) using 2
    norm_num
  · have e := h PUnit.unit
    change (Module.Basis.singleton PUnit (MvPolynomial (Fin 1) ℚ)).repr 1 PUnit.unit ∈
      positiveGrading ℚ (fun _ : Fin 1 => (2 : ℕ+)) (0 - ((2 - (((2 : ℕ+) : ℕ) : ℤ)) + 1)) at e
    rw [Module.Basis.singleton_repr] at e
    have e' := IsWeightedHomogeneous.inj_right one_ne_zero
      (isWeightedHomogeneous_one ℚ (fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ))) e
    norm_num at e'

end

section

open CategoryTheory MvPolynomial

namespace GradedMatrixFactorization

/-- Duplex morphisms with equal components are equal. -/
theorem duplexHom_ext {R : Type} [CommRing R] {w : R} {M N : Duplex.{0} R w} {f g : M ⟶ N}
    (h₀ : f.f₀ = g.f₀) (h₁ : f.f₁ = g.f₁) : f = g := by
  obtain ⟨a, b, _, _⟩ := f
  obtain ⟨a', b', _, _⟩ := g
  cases h₀
  cases h₁
  rfl

/-- A positive grading has nothing in negative degrees. -/
theorem positiveGrading_eq_zero_of_neg {k : Type} [CommRing k] {σ : Type} (wt : σ → ℕ+) {m : ℤ}
    (hm : m < 0) {p : MvPolynomial σ k} (hp : p ∈ positiveGrading k wt m) : p = 0 := by
  by_contra h
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 h
  have e := hp hd
  have h0 : 0 ≤ Finsupp.weight (fun i => ((wt i : ℕ) : ℤ)) d := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun i _ => smul_nonneg (Nat.zero_le _) (Int.natCast_nonneg _)
  omega

section

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℤ → σ}
  [SetLike.GradedMonoid 𝒜] {G H M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (b : Module.Basis G R M) (db : G → ℤ) (c : Module.Basis H R N) (dc : H → ℤ)

/-- A map of free graded modules is homogeneous of degree `k` iff its matrix entries
have the matching degrees. -/
theorem isHomogeneous_iff_basis (k : ℤ) (f : M →ₗ[R] N) :
    f.IsHomogeneous 𝒜 b db c dc k ↔ ∀ g h, c.repr (f (b g)) h ∈ 𝒜 (db g + k - dc h) := by
  classical
  refine ⟨fun hf g h => hf (db g) (b g) (fun i => ?_) h, fun hf n x hx h => ?_⟩
  · rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with e
    · rw [e, sub_self]
      exact SetLike.GradedOne.one_mem
    · exact zero_mem _
  · have e : c.repr (f x) h = (b.repr x).sum fun g a => a * c.repr (f (b g)) h := by
      conv_lhs => rw [← b.linearCombination_repr x]
      simp [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_apply]
    rw [e]
    refine sum_mem fun g _ => ?_
    have e' := SetLike.GradedMul.mul_mem (hx g) (hf g h)
    convert e' using 2
    omega

end

/-- Grading shift is seen by `hmf^all_w`: `{x, x}` and `{x, x}{1}` are not isomorphic, as every
degree-`0` map between them vanishes while the identity of `{x, x}` is not null-homotopic. -/
theorem sl2KoszulXX_shift_not_iso :
    IsEmpty ((⟨sl2KoszulXX⟩ : HomotopyCategory.{0}
        (positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) 2 (X 0 * X 0)) ≅ ⟨sl2KoszulXXShift⟩) := by
  have := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := Fin 1)
    (w := fun _ : Fin 1 => (((2 : ℕ+) : ℕ) : ℤ))
  refine ⟨fun e => sl2KoszulXX_id_not_homotopic_zero ?_⟩
  obtain ⟨f, hf⟩ := (Quotient.functor _).map_surjective e.hom
  obtain ⟨g, hg⟩ := (Quotient.functor _).map_surjective e.inv
  have f0 : f.1.f₀ = 0 := by
    refine sl2KoszulXX.basis₀.ext fun i => sl2KoszulXXShift.basis₀.ext_elem fun j => ?_
    have h := (isHomogeneous_iff_basis sl2KoszulXX.basis₀ sl2KoszulXX.deg₀
      sl2KoszulXXShift.basis₀ sl2KoszulXXShift.deg₀ 0 f.1.f₀).1 f.2.1 i j
    rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    exact positiveGrading_eq_zero_of_neg _ (show (0 : ℤ) + 0 - (0 + 1) < 0 by norm_num) h
  have f1 : f.1.f₁ = 0 := by
    refine sl2KoszulXX.basis₁.ext fun i => sl2KoszulXXShift.basis₁.ext_elem fun j => ?_
    have h := (isHomogeneous_iff_basis sl2KoszulXX.basis₁ sl2KoszulXX.deg₁
      sl2KoszulXXShift.basis₁ sl2KoszulXXShift.deg₁ 0 f.1.f₁).1 f.2.2 i j
    rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    exact positiveGrading_eq_zero_of_neg _ (show (2 : ℤ) - 2 + 0 - (2 - 2 + 1) < 0 by norm_num) h
  have fz : f = 0 := Subtype.ext (duplexHom_ext f0 f1)
  have h1 := e.hom_inv_id
  rw [← hf, ← hg, ← Functor.map_comp, fz, Limits.zero_comp] at h1
  exact Congruence.equivalence.symm ((Quotient.functor_map_eq_iff _ _ _).1
    (((Quotient.functor _).map_id _).trans h1.symm).symm)

section Link

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

variable
  {M N : GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) ((n : ℤ) + 1) w}

/-- `M⁰ ⇄ M¹` as the `ℤ/2`-graded factorization `M⁰ ⊕ M¹`, for rational coefficients and
variables of degree `2`. -/
noncomputable def toFactorization
    (M : GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) ((n : ℤ) + 1) w) :
    MatrixFactorization.GradedFactorization ι n w where
  carrier := M.X₀ × M.X₁
  Gen := M.ι₀ ⊕ M.ι₁
  basis := M.basis₀.prod M.basis₁
  parity := Sum.elim (fun _ => 0) fun _ => 1
  deg := Sum.elim M.deg₀ M.deg₁
  d := (M.d₁ ∘ₗ LinearMap.snd _ _ _).prod (M.d₀ ∘ₗ LinearMap.fst _ _ _)
  d_graded := by
    have := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := ι)
      (w := fun _ : ι => (((2 : ℕ+) : ℕ) : ℤ))
    rintro (i | i) (j | j)
    · simp [MatrixFactorization.HasDegree.zero]
    · refine ⟨fun h => absurd (by simp) h, ?_⟩
      have e := (isHomogeneous_iff_basis _ _ _ _ _ _).1 M.d₀_isHomogeneous i j
      simpa [MatrixFactorization.HasDegree] using e
    · refine ⟨fun h => absurd (show (0 : ZMod 2) = 1 + 1 by decide) h, ?_⟩
      have e := (isHomogeneous_iff_basis _ _ _ _ _ _).1 M.d₁_isHomogeneous i j
      simpa [MatrixFactorization.HasDegree] using e
    · simp [MatrixFactorization.HasDegree.zero]
  d_sq m := Prod.ext (LinearMap.congr_fun M.d₁_comp_d₀ m.1) (LinearMap.congr_fun M.d₀_comp_d₁ m.2)

/-- A diagonal map is graded of degree `0` iff both components are. -/
theorem sum_isGradedMap_iff (f₀ : M.X₀ →ₗ[MvPolynomial ι ℚ] N.X₀)
    (f₁ : M.X₁ →ₗ[MvPolynomial ι ℚ] N.X₁) :
    MatrixFactorization.IsGradedMap (toFactorization M).basis (toFactorization M).parity
        (toFactorization M).deg (toFactorization N).basis (toFactorization N).parity
        (toFactorization N).deg (f₀.prodMap f₁) 0 0 ↔
      f₀.IsHomogeneous (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) M.basis₀ M.deg₀ N.basis₀ N.deg₀ 0 ∧
        f₁.IsHomogeneous (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) M.basis₁ M.deg₁ N.basis₁ N.deg₁
          0 := by
  have := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := ι)
    (w := fun _ : ι => (((2 : ℕ+) : ℕ) : ℤ))
  rw [isHomogeneous_iff_basis, isHomogeneous_iff_basis]
  change (∀ (g : M.ι₀ ⊕ M.ι₁) (h : N.ι₀ ⊕ N.ι₁),
    (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h ≠
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 0 →
      (N.basis₀.prod N.basis₁).repr (f₀.prodMap f₁ (M.basis₀.prod M.basis₁ g)) h = 0) ∧
    MatrixFactorization.HasDegree
      ((N.basis₀.prod N.basis₁).repr (f₀.prodMap f₁ (M.basis₀.prod M.basis₁ g)) h)
      (Sum.elim M.deg₀ M.deg₁ g + 0 - Sum.elim N.deg₀ N.deg₁ h)) ↔ _
  simp only [Sum.forall]
  simp [MatrixFactorization.HasDegree, mem_weightedHomogeneousSubmodule,
    isWeightedHomogeneous_zero]

/-- An off-diagonal map is graded of degree `-(n + 1)` iff both components are. -/
theorem sum_isGradedMap_iff_homotopy (h₀ : M.X₀ →ₗ[MvPolynomial ι ℚ] N.X₁)
    (h₁ : M.X₁ →ₗ[MvPolynomial ι ℚ] N.X₀) :
    MatrixFactorization.IsGradedMap (toFactorization M).basis (toFactorization M).parity
        (toFactorization M).deg (toFactorization N).basis (toFactorization N).parity
        (toFactorization N).deg
        ((h₁ ∘ₗ LinearMap.snd _ _ _).prod (h₀ ∘ₗ LinearMap.fst _ _ _)) 1 (-((n : ℤ) + 1)) ↔
      h₀.IsHomogeneous (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) M.basis₀ M.deg₀ N.basis₁ N.deg₁
          (-((n : ℤ) + 1)) ∧
        h₁.IsHomogeneous (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) M.basis₁ M.deg₁ N.basis₀ N.deg₀
          (-((n : ℤ) + 1)) := by
  have := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := ι)
    (w := fun _ : ι => (((2 : ℕ+) : ℕ) : ℤ))
  have e : (0 : ZMod 2) = 1 + 1 := by decide
  rw [isHomogeneous_iff_basis, isHomogeneous_iff_basis]
  change (∀ (g : M.ι₀ ⊕ M.ι₁) (h : N.ι₀ ⊕ N.ι₁),
    (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h ≠
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 1 →
      (N.basis₀.prod N.basis₁).repr
        (((h₁ ∘ₗ LinearMap.snd _ _ _).prod (h₀ ∘ₗ LinearMap.fst _ _ _))
          (M.basis₀.prod M.basis₁ g)) h = 0) ∧
    MatrixFactorization.HasDegree
      ((N.basis₀.prod N.basis₁).repr
        (((h₁ ∘ₗ LinearMap.snd _ _ _).prod (h₀ ∘ₗ LinearMap.fst _ _ _))
          (M.basis₀.prod M.basis₁ g)) h)
      (Sum.elim M.deg₀ M.deg₁ g + -((n : ℤ) + 1) - Sum.elim N.deg₀ N.deg₁ h)) ↔ _
  simp only [Sum.forall]
  simp [MatrixFactorization.HasDegree, mem_weightedHomogeneousSubmodule, ← e,
    isWeightedHomogeneous_zero]

/-- A morphism of graded factorizations on `M⁰ ⊕ M¹`. -/
noncomputable def toFactorizationHom (f : M ⟶ N) : toFactorization M ⟶ toFactorization N :=
  ⟨f.1.f₀.prodMap f.1.f₁, (sum_isGradedMap_iff _ _).2 f.2,
    LinearMap.ext fun m => Prod.ext (LinearMap.congr_fun f.1.comm₁ m.2)
      (LinearMap.congr_fun f.1.comm₀ m.1)⟩

/-- The comparison of `HomotopyCategory` with `MatrixFactorization.hmfAll`, for rational
coefficients and variables of degree `2`. -/
noncomputable def toHmfAllFunctor :
    HomotopyCategory.{0} (positiveGrading ℚ fun _ : ι => (2 : ℕ+)) ((n : ℤ) + 1) w ⥤
      MatrixFactorization.hmfAll ι n w :=
  CategoryTheory.Quotient.lift _
    ({ obj := toFactorization
       map := toFactorizationHom
       map_id := fun _ => Subtype.ext (LinearMap.prodMap_id)
       map_comp := fun f g => Subtype.ext
        (LinearMap.prodMap_comp f.1.f₀ g.1.f₀ f.1.f₁ g.1.f₁).symm } ⋙
      MatrixFactorization.toHmfAll ι n w)
    fun _ _ _ _ ⟨h, hd⟩ => CategoryTheory.Quotient.sound _
      ⟨(h.h₁ ∘ₗ LinearMap.snd _ _ _).prod (h.h₀ ∘ₗ LinearMap.fst _ _ _),
        (sum_isGradedMap_iff_homotopy _ _).2 hd, LinearMap.ext fun m => Prod.ext
          (LinearMap.congr_fun h.eq₀ m.1) (LinearMap.congr_fun h.eq₁ m.2)⟩

/-- A parity-preserving map is diagonal. -/
theorem eq_prodMap_of_isGradedMap (g : M.X₀ × M.X₁ →ₗ[MvPolynomial ι ℚ] N.X₀ × N.X₁) {k : ℤ}
    (hg : MatrixFactorization.IsGradedMap (toFactorization M).basis (toFactorization M).parity
      (toFactorization M).deg (toFactorization N).basis (toFactorization N).parity
      (toFactorization N).deg g 0 k) :
    g = (LinearMap.fst _ _ _ ∘ₗ g ∘ₗ LinearMap.inl _ _ _).prodMap
      (LinearMap.snd _ _ _ ∘ₗ g ∘ₗ LinearMap.inr _ _ _) := by
  refine (M.basis₀.prod M.basis₁).ext fun i => (N.basis₀.prod N.basis₁).ext_elem fun j => ?_
  have h := (hg i j).1
  change (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) j ≠
    Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) i + 0 →
      (N.basis₀.prod N.basis₁).repr (g (M.basis₀.prod M.basis₁ i)) j = 0) at h
  rcases i with i | i <;> rcases j with j | j <;> simp_all [Prod.mk_zero_zero]

/-- A parity-reversing map is off-diagonal. -/
theorem eq_prod_of_isGradedMap (g : M.X₀ × M.X₁ →ₗ[MvPolynomial ι ℚ] N.X₀ × N.X₁) {k : ℤ}
    (hg : MatrixFactorization.IsGradedMap (toFactorization M).basis (toFactorization M).parity
      (toFactorization M).deg (toFactorization N).basis (toFactorization N).parity
      (toFactorization N).deg g 1 k) :
    g = ((LinearMap.fst _ _ _ ∘ₗ g ∘ₗ LinearMap.inr _ _ _) ∘ₗ LinearMap.snd _ _ _).prod
      ((LinearMap.snd _ _ _ ∘ₗ g ∘ₗ LinearMap.inl _ _ _) ∘ₗ LinearMap.fst _ _ _) := by
  refine (M.basis₀.prod M.basis₁).ext fun i => (N.basis₀.prod N.basis₁).ext_elem fun j => ?_
  have h := (hg i j).1
  change (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) j ≠
    Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) i + 1 →
      (N.basis₀.prod N.basis₁).repr (g (M.basis₀.prod M.basis₁ i)) j = 0) at h
  have e : (0 : ZMod 2) = 1 + 1 := by decide
  rcases i with i | i <;> rcases j with j | j <;> simp_all [← e, Prod.mk_zero_zero]

/-- The comparison with `MatrixFactorization.hmfAll` is full. -/
theorem toHmfAllFunctor_full : (toHmfAllFunctor (ι := ι) (n := n) (w := w)).Full where
  map_surjective := by
    rintro ⟨M⟩ ⟨N⟩ a
    obtain ⟨g, rfl⟩ := (MatrixFactorization.toHmfAll ι n w).map_surjective a
    obtain ⟨g, hg, hc⟩ := g
    have e := eq_prodMap_of_isGradedMap g hg
    rw [e] at hg hc
    refine ⟨(Quotient.functor _).map ⟨⟨_, _,
      LinearMap.ext fun x => congrArg Prod.snd (LinearMap.congr_fun hc (x, 0)),
      LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun hc (0, x))⟩,
        (sum_isGradedMap_iff _ _).1 hg⟩, ?_⟩
    exact congrArg (MatrixFactorization.toHmfAll ι n w).map (Subtype.ext e.symm)

/-- The comparison with `MatrixFactorization.hmfAll` is faithful: the two quotients by homotopy
of degree `-(n + 1)` agree. -/
theorem toHmfAllFunctor_faithful : (toHmfAllFunctor (ι := ι) (n := n) (w := w)).Faithful where
  map_injective := by
    rintro ⟨M⟩ ⟨N⟩ a b hab
    obtain ⟨f, rfl⟩ := (Quotient.functor _).map_surjective a
    obtain ⟨g, rfl⟩ := (Quotient.functor _).map_surjective b
    obtain ⟨h, hh, e⟩ :=
      (CategoryTheory.Quotient.functor_map_eq_iff (MatrixFactorization.homotopyRel ι n w) _ _).1 hab
    have eh := eq_prod_of_isGradedMap h hh
    rw [eh] at hh e
    exact CategoryTheory.Quotient.sound _ ⟨⟨LinearMap.snd _ _ _ ∘ₗ h ∘ₗ LinearMap.inl _ _ _,
      LinearMap.fst _ _ _ ∘ₗ h ∘ₗ LinearMap.inr _ _ _,
      LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun e (x, 0)),
      LinearMap.ext fun x => congrArg Prod.snd (LinearMap.congr_fun e (0, x))⟩,
        (sum_isGradedMap_iff_homotopy _ _).1 hh⟩

end Link

/-- `hmf_w` holds the class of `{x, x}` but not that of the infinite sum of its copies. -/
theorem finiteCohomologyHomotopyCategory_sl2_objects :
    ∀ (hw : constantCoeff (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) = 0),
      Nonempty (FiniteCohomologyHomotopyCategory.{0}
          (𝒜 := positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (δ := 2) constantCoeff hw) ∧
        ∀ M : FiniteCohomologyHomotopyCategory.{0}
            (𝒜 := positiveGrading ℚ fun _ : Fin 1 => (2 : ℕ+)) (δ := 2) constantCoeff hw,
          M.obj.as ≠ sl2FreeKoszulXX :=
  fun _ => ⟨⟨⟨⟨sl2KoszulXX⟩, sl2KoszulXX_hasFiniteDimensionalCohomology.1⟩⟩,
    fun M h => not_hasFiniteDimensionalCohomology_sl2FreeKoszulXX (h ▸ M.property)⟩

end GradedMatrixFactorization

namespace GradedMatrixFactorization

section Invariance

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}
  {K : Type} [CommRing K] (ε : R →+* K) (hw : ε w = 0)

variable {ε hw} in
/-- The map `f ⊗ K` between the reductions of two graded factorizations. -/
def reductionMap {M N : GradedMatrixFactorization.{0} 𝒜 δ w} (f : M.toDuplex ⟶ N.toDuplex) :
    M.reduction ε hw ⟶ N.reduction ε hw :=
  letI := ε.toAlgebra
  { f₀ := f.f₀.baseChange K
    f₁ := f.f₁.baseChange K
    comm₀ := by
      show f.f₁.baseChange K ∘ₗ M.d₀.baseChange K = N.d₀.baseChange K ∘ₗ f.f₀.baseChange K
      rw [← LinearMap.baseChange_comp, f.comm₀, LinearMap.baseChange_comp]
    comm₁ := by
      show f.f₀.baseChange K ∘ₗ M.d₁.baseChange K = N.d₁.baseChange K ∘ₗ f.f₁.baseChange K
      rw [← LinearMap.baseChange_comp, f.comm₁, LinearMap.baseChange_comp] }

/-- A degree-`0` map with a right inverse up to homotopy is surjective on `H(M/𝔪M)`. -/
theorem cohomologyMap_surjective_of_homotopic [AddSubgroupClass σ R]
    {M N : GradedMatrixFactorization.{0} 𝒜 δ w} (f : M ⟶ N) (g : N ⟶ M)
    (h : homotopic (g ≫ f) (𝟙 N)) :
    Function.Surjective (TwoPeriodicComplex.cohomologyMap (reductionMap (ε := ε) (hw := hw) f.1)) := by
  let := ε.toAlgebra
  obtain ⟨h, -, -⟩ := h
  have e₀ : ∀ y, f.1.f₀.baseChange K (g.1.f₀.baseChange K y) - y =
      h.h₁.baseChange K (N.d₀.baseChange K y) + N.d₁.baseChange K (h.h₀.baseChange K y) := fun y => by
    have e := congrArg (LinearMap.baseChange K) h.eq₀
    have e' := LinearMap.congr_fun e y
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_comp] at e'
    change (f.1.f₀ ∘ₗ g.1.f₀).baseChange K y - (LinearMap.id : N.X₀ →ₗ[R] N.X₀).baseChange K y = _ at e'
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at e'
    exact e'
  have e₁ : ∀ y, f.1.f₁.baseChange K (g.1.f₁.baseChange K y) - y =
      h.h₀.baseChange K (N.d₁.baseChange K y) + N.d₀.baseChange K (h.h₁.baseChange K y) := fun y => by
    have e := congrArg (LinearMap.baseChange K) h.eq₁
    have e' := LinearMap.congr_fun e y
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_comp] at e'
    change (f.1.f₁ ∘ₗ g.1.f₁).baseChange K y - (LinearMap.id : N.X₁ →ₗ[R] N.X₁).baseChange K y = _ at e'
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at e'
    exact e'
  refine Prod.map_surjective.2 ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨TwoPeriodicComplex.cohomologyZeroMap (reductionMap g.1) (Submodule.Quotient.mk y),
      (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ⟨h.h₀.baseChange K y.1, ?_⟩)⟩
    have hy : N.d₀.baseChange K y.1 = 0 := y.2
    have e := e₀ y.1
    rw [hy, map_zero, zero_add] at e
    exact e.symm
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨TwoPeriodicComplex.cohomologyOneMap (reductionMap g.1) (Submodule.Quotient.mk y),
      (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ⟨h.h₁.baseChange K y.1, ?_⟩)⟩
    have hy : N.d₁.baseChange K y.1 = 0 := y.2
    have e := e₁ y.1
    rw [hy, map_zero, zero_add] at e
    exact e.symm

/-- Finite-dimensional cohomology is invariant under homotopy equivalence: it is closed under
isomorphisms of `hmf^all_w`. -/
theorem hasFiniteDimensionalCohomology_of_iso [AddSubgroupClass σ R]
    {M N : GradedMatrixFactorization.{0} 𝒜 δ w}
    (e : (⟨M⟩ : GradedMatrixFactorization.HomotopyCategory.{0} 𝒜 δ w) ≅ ⟨N⟩)
    (hM : HasFiniteDimensionalCohomology ε hw M) : HasFiniteDimensionalCohomology ε hw N := by
  obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.functor _).map_surjective e.hom
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor _).map_surjective e.inv
  have h : homotopic (g ≫ f) (𝟙 N) := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1
    (by rw [Functor.map_comp, hf, hg, e.inv_hom_id, CategoryTheory.Functor.map_id]; rfl)
  have : Module.Finite K (TwoPeriodicComplex.cohomology (M.reduction ε hw)) := hM
  exact Module.Finite.of_surjective _ (cohomologyMap_surjective_of_homotopic ε hw f g h)

/-- A graded factorization with finite bases has finite-dimensional cohomology over a field. -/
theorem hasFiniteDimensionalCohomology_of_finite {K : Type} [Field K] (ε : R →+* K)
    (hw : ε w = 0) (M : GradedMatrixFactorization.{0} 𝒜 δ w) [Finite M.ι₀] [Finite M.ι₁] :
    HasFiniteDimensionalCohomology ε hw M := by
  let := ε.toAlgebra
  have : Module.Finite K (M.reduction ε hw).X₀ :=
    Module.Finite.of_basis (Algebra.TensorProduct.basis K M.basis₀)
  have : Module.Finite K (M.reduction ε hw).X₁ :=
    Module.Finite.of_basis (Algebra.TensorProduct.basis K M.basis₁)
  exact TwoPeriodicComplex.finite_cohomology (M.reduction ε hw)

/-- Morphisms of `hmf_w` are the homotopy classes of degree-`0` homomorphisms: every class has a
representative, and two representatives agree iff they are homotopic. -/
theorem finiteCohomologyHomotopyCategory_hom_iff [AddSubgroupClass σ R]
    (X Y : FiniteCohomologyHomotopyCategory.{0} (𝒜 := 𝒜) (δ := δ) ε hw) :
    ∃ p : (X.obj.as ⟶ Y.obj.as) → (X ⟶ Y),
      Function.Surjective p ∧ ∀ f g, p f = p g ↔ homotopic f g := by
  refine ⟨fun f => ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map f),
    fun φ => ?_, fun f g => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.functor _).map_surjective φ.hom
    exact ⟨f, ObjectProperty.hom_ext _ hf⟩
  · exact (CategoryTheory.Quotient.functor_map_eq_iff _ f g).1 (congrArg (fun φ => φ.hom) h)
  · exact ObjectProperty.hom_ext _ ((CategoryTheory.Quotient.functor_map_eq_iff _ f g).2 h)

end Invariance

section Objects

open scoped TensorProduct

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℤ → σ}
  {δ : ℤ}

/-- The factorization `0 ⇄ R^(ℕ)` of `0`. -/
noncomputable def oddFree : GradedMatrixFactorization.{0} 𝒜 δ (0 : R) :=
  ⟨⟨ModuleCat.of R PUnit, ModuleCat.of R (ℕ →₀ R), 0, 0, by simp, by simp⟩,
    PEmpty, ℕ, Module.Basis.empty _, Finsupp.basisSingleOne, PEmpty.elim, fun _ => 0,
    fun _ _ _ i => by
      simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact zero_mem _,
    fun _ _ _ i => i.elim⟩

/-- Both degrees of the cohomology count: `0 ⇄ R^(ℕ)` has vanishing even cohomology and is not
an object of finite-dimensional cohomology. -/
theorem not_hasFiniteDimensionalCohomology_oddFree {K : Type} [CommRing K] [Nontrivial K]
    (ε : R →+* K) :
    ¬ HasFiniteDimensionalCohomology ε (map_zero ε)
      (oddFree : GradedMatrixFactorization.{0} 𝒜 δ (0 : R)) := fun hfin => by
  let := ε.toAlgebra
  let C := (oddFree : GradedMatrixFactorization.{0} 𝒜 δ (0 : R)).reduction ε (map_zero ε)
  have h₀ : C.d₀ = 0 := LinearMap.baseChange_zero
  have h₁ : C.d₁ = 0 := LinearMap.baseChange_zero
  have hf : Module.Finite K (TwoPeriodicComplex.cohomology C) := hfin
  have : Module.Finite K C.cohomologyOne :=
    Module.Finite.of_surjective (LinearMap.snd K C.cohomologyZero C.cohomologyOne)
      LinearMap.snd_surjective
  have : Module.Finite K (K ⊗[R] (ℕ →₀ R)) :=
    Module.Finite.equiv ((Submodule.quotEquivOfEqBot _ (by
      rw [h₀, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
      (LinearEquiv.ofTop _ (by rw [h₁, LinearMap.ker_zero])) : C.cohomologyOne ≃ₗ[K] C.X₁)
  have := Module.Finite.finite_basis (Algebra.TensorProduct.basis K
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)))
  exact not_finite ℕ

omit [AddSubgroupClass σ R] in
/-- `hmf_w` holds contractible objects of infinite rank: finite cohomology is not finite rank. -/
theorem finiteCohomologyHomotopyCategory_infinite_rank [SetLike.GradedMonoid 𝒜] {w : R}
    (hw : w ∈ 𝒜 (2 * δ)) {K : Type} [CommRing K] (ε : R →+* K) (hε : ε w = 0) :
    ∃ X : FiniteCohomologyHomotopyCategory.{0} (𝒜 := 𝒜) (δ := δ) ε hε,
      X.toFactorization.ι₀ = ℕ :=
  ⟨⟨⟨freeContractible hw⟩, freeContractible_hasFiniteDimensionalCohomology hw ε hε⟩, rfl⟩

end Objects

end GradedMatrixFactorization

end
