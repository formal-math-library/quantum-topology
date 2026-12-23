/-
Tests for the involutive mapping cone and the correction terms.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.IntegralReading
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.HeegaardFloer.Involutive
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.Lemmas.FloerTheory.CorrectionTerm.MinusTop
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.HeegaardFloer.LevelModel
import Mathlib.Tactic

/-!
# Tests for involutive mapping cones and correction terms

* The cone: its differential and `U` on both summands, `D² = 0`, `Q² = 0`, and multiplication by
  `Q` on classes.
* One tower, the complex of the three-sphere: all three terms are the shift, and `Q L` is neither
  zero nor everything.
* The localisation inverts `U` and not `U + 1`, and the correction term looks at powers of `U` alone.
* The complex of `Σ(2,3,7)` (two generators in degree zero exchanged by `ι`, one below them whose
  boundary is `U` times their sum): the terms `-2`, `0`, `0`.
* Its dual: the terms `0`, `0`, `2`.
* On the diagram of genus zero of the sphere a generator with a level has its image under `U`
  two degrees below it, and `U` is injective but not surjective.
* With `ι = 0` on one tower the cone is acyclic, there is no lower term, and `ι` is no homotopy
  involution; on an acyclic complex `ι = 0` is one, by a homotopy that is not zero; an involution
  that changes degrees is none, nor is one that does not commute with the differential or with `U`.
* The correction term of a rational homology sphere (`FloerAnalysis.IsCorrectionTerm`) is that of its
  minus complex, with the degrees raised by two, on the standard diagrams of the lens spaces.
-/

namespace HeegaardFloer.InvolutiveSanity

open scoped Polynomial
open Polynomial

open Involutive LevelModel PolynomialHomology

section Cone

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}

/-- The differential on the first summand. -/
theorem differential_inclFirst (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    differential δ ι (inclFirst B v) = inclFirst B (δ v) + inclSecond B (v + ι v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul, map_add, ← smul_add]
    congr 1
    simp [differential, inclFirst, inclSecond, Finsupp.linearCombination_single,
      Finsupp.mapDomain_add]

/-- The differential on the second summand is `δ`. -/
theorem differential_second (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    differential δ ι (inclSecond B v) = inclSecond B (δ v) :=
  differential_inclSecond δ ι v

/-- `U` on the first summand. -/
theorem coneU_inclFirst (U : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    coneU U (inclFirst B v) = inclFirst B (U v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul]
    congr 1
    simp [coneU, inclFirst, Finsupp.linearCombination_single]

/-- `Q y` has one degree less than `y`, and `x` keeps its degree. -/
theorem grading_values (gr : B → ℤ) (b : B) :
    grading gr (Sum.inl b) = gr b ∧ grading gr (Sum.inr b) + 1 = gr b := by
  simp [grading]

/-- Two linear maps out of the cone that agree on both summands agree. -/
theorem cone_ext {N : Type*} [AddCommMonoid N] [Module (ZMod 2) N]
    {f g : (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] N} (h₁ : ∀ x, f (inclFirst B x) = g (inclFirst B x))
    (h₂ : ∀ y, f (inclSecond B y) = g (inclSecond B y)) : f = g := by
  refine Finsupp.lhom_ext fun b r => ?_
  rcases b with b | b
  · simpa [inclFirst] using h₁ (Finsupp.single b r)
  · simpa [inclSecond] using h₂ (Finsupp.single b r)

/-- `U` is a map of complexes of the cone. -/
theorem cone_commute (h : Commute U δ) (h' : Commute U ι) :
    Commute (coneU U) (differential δ ι) := by
  have e : ∀ v, U (δ v) = δ (U v) := fun v => LinearMap.congr_fun h.eq v
  have e' : ∀ v, U (ι v) = ι (U v) := fun v => LinearMap.congr_fun h'.eq v
  refine cone_ext (fun x => ?_) fun y => ?_
  · simp [Module.End.mul_apply, differential_inclFirst, coneU_inclFirst, coneU_inclSecond, e, e']
  · simp [Module.End.mul_apply, differential_second, coneU_inclSecond, e]

/-- The cone of a chain map of a complex is a complex. -/
theorem differential_mul_self (hd : δ * δ = 0) (hc : ι * δ = δ * ι) :
    differential δ ι * differential δ ι = 0 := by
  have e : ∀ v, δ (δ v) = 0 := fun v => LinearMap.congr_fun hd v
  have e' : ∀ v, ι (δ v) = δ (ι v) := fun v => LinearMap.congr_fun hc v
  refine cone_ext (fun x => ?_) fun y => ?_
  · simp [Module.End.mul_apply, differential_inclFirst, differential_second, e, e']
    rw [← map_add, ← map_add, ← map_add, ← map_zero (inclSecond B)]
    congr 1
    ext b
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    ring_nf
    rw [show (2 : ZMod 2) = 0 from rfl]
    simp
  · simp [Module.End.mul_apply, differential_second, e]

/-- `Q² = 0` on the cone, and `Q` sends the first summand to the second. -/
theorem coneQ_values : coneQ B * coneQ B = 0 ∧
    ∀ v, coneQ B (inclFirst B v) = inclSecond B v := by
  refine ⟨cone_ext (fun x => ?_) fun y => ?_, coneQ_apply_inclFirst⟩ <;>
    simp [Module.End.mul_apply, coneQ_apply_inclFirst, coneQ_apply_inclSecond]

/-- A vector of the cone splits into the two summands, degree by degree. -/
theorem exists_pair_of_supported {gr : B → ℤ} {k : ℤ} {z : B ⊕ B →₀ ZMod 2}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k}) :
    ∃ x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k},
      ∃ y ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k + 1},
        z = inclFirst B x + inclSecond B y := by
  rw [Finsupp.mem_supported'] at hz
  refine ⟨z.comapDomain Sum.inl Sum.inl_injective.injOn, ?_,
    z.comapDomain Sum.inr Sum.inr_injective.injOn, ?_, ?_⟩
  · rw [Finsupp.mem_supported']
    intro b hb
    exact hz (Sum.inl b) (by simpa [grading] using hb)
  · rw [Finsupp.mem_supported']
    intro b hb
    exact hz (Sum.inr b) (fun e => hb (by simp [grading] at e ⊢; omega))
  · ext b
    rcases b with b | b
    · simp [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range]
    · simp [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range]

/-- The first summand keeps degrees. -/
theorem inclFirst_mem {gr : B → ℤ} {k : ℤ} {x : B →₀ ZMod 2}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) :
    inclFirst B x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k} := by
  classical
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
  simpa [grading] using hx ha

/-- The second summand lowers degrees by one. -/
theorem inclSecond_mem {gr : B → ℤ} {k : ℤ} {y : B →₀ ZMod 2}
    (hy : y ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k + 1}) :
    inclSecond B y ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k} := by
  classical
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
  have : gr a = k + 1 := hy ha
  simp [grading, this]

/-- The functional on the cone given by one functional on each summand. -/
noncomputable def coneFunctional (φ₁ φ₂ : (B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) :
    (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] :=
  φ₁ ∘ₗ LinearMap.fst _ _ _ ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).toLinearMap +
    φ₂ ∘ₗ LinearMap.snd _ _ _ ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).toLinearMap

theorem coneFunctional_inclFirst (φ₁ φ₂ : (B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) (x : B →₀ ZMod 2) :
    coneFunctional φ₁ φ₂ (inclFirst B x) = φ₁ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r =>
    simp [coneFunctional, inclFirst]

theorem coneFunctional_inclSecond (φ₁ φ₂ : (B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X])
    (x : B →₀ ZMod 2) : coneFunctional φ₁ φ₂ (inclSecond B x) = φ₂ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r =>
    simp [coneFunctional, inclSecond]

/-- A class of the cone goes to zero in the localisation exactly when a power of `U` kills it. -/
theorem toLocalized_eq_zero (v : homology U δ ι) :
    toLocalized U δ ι v = 0 ↔ ∃ m : ℕ, (X ^ m : (ZMod 2)[X]) • v = 0 := by
  rw [toLocalized, IsLocalizedModule.eq_zero_iff (Submonoid.powers (X : (ZMod 2)[X]))]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, h⟩
    exact ⟨m, h⟩
  · rintro ⟨m, h⟩
    exact ⟨⟨_, m, rfl⟩, h⟩

/-- A class lies in `Q L` exactly when a power of `U` times it is `Q` times a class. -/
theorem mem_qLocalized (v : homology U δ ι) :
    toLocalized U δ ι v ∈ qLocalized U δ ι ↔
      ∃ (m : ℕ) (w : homology U δ ι), (X ^ m : (ZMod 2)[X]) • v = qMap U δ ι w := by
  constructor
  · rintro ⟨a, ha⟩
    induction a using LocalizedModule.induction_on with
    | h w s =>
      obtain ⟨_, m, rfl⟩ := s
      rw [LocalizedModule.map_mk, toLocalized, LocalizedModule.mkLinearMap_apply,
        LocalizedModule.mk_eq] at ha
      obtain ⟨⟨_, j, rfl⟩, hu⟩ := ha
      refine ⟨j + m, (X ^ j : (ZMod 2)[X]) • w, ?_⟩
      rw [map_smul, pow_add, mul_smul]
      simp only [Submonoid.smul_def, OneMemClass.coe_one, one_smul] at hu
      exact hu.symm
  · rintro ⟨m, w, hw⟩
    refine ⟨LocalizedModule.mk w ⟨_, m, rfl⟩, ?_⟩
    rw [LocalizedModule.map_mk, toLocalized, LocalizedModule.mkLinearMap_apply,
      LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, hw]⟩

/-- `Q` acts on classes as on cycles. -/
theorem qMap_cycleClass (h : Commute (coneU U) (differential δ ι)) (z : B ⊕ B →₀ ZMod 2)
    (hz : differential δ ι z = 0) (hz' : differential δ ι (coneQ B z) = 0) :
    qMap U δ ι (cycleClass h z hz) = cycleClass h (coneQ B z) hz' :=
  rfl

/-- `Q` squares to zero on the homology. -/
theorem qMap_qMap (h : Commute (coneU U) (differential δ ι)) (v : homology U δ ι) :
    qMap U δ ι (qMap U δ ι v) = 0 := by
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq h v
  have h₁ : differential δ ι (coneQ B z) = 0 := by
    rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hz, map_zero]
  have h₂ : coneQ B (coneQ B z) = 0 := LinearMap.congr_fun coneQ_values.1 z
  rw [qMap_cycleClass h z hz h₁,
    qMap_cycleClass h _ h₁ (by rw [h₂, map_zero]), cycleClass_eq_zero, h₂]
  exact zero_mem _

/-- A class on which a functional that kills `Q` is not zero is outside `Q L`. -/
theorem not_mem_qLocalized (h : Commute (coneU U) (differential δ ι))
    (φ : (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) (hφ : φ ∘ₗ differential δ ι = 0)
    (hU : ∀ v, φ (coneU U v) = X * φ v) (hQ : φ ∘ₗ coneQ B = 0) {z : B ⊕ B →₀ ZMod 2}
    {hz : differential δ ι z = 0} (hne : φ z ≠ 0) :
    toLocalized U δ ι (cycleClass h z hz) ∉ qLocalized U δ ι := by
  rw [mem_qLocalized]
  rintro ⟨m, w, hw⟩
  obtain ⟨Φ, hΦ⟩ := exists_functional h φ hφ hU
  obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq h w
  have h₁ : differential δ ι (coneQ B u) = 0 := by
    rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hu, map_zero]
  have := congrArg Φ hw
  rw [map_smul, hΦ, qMap_cycleClass h u hu h₁, hΦ, smul_eq_mul] at this
  rw [show φ (coneQ B u) = 0 from LinearMap.congr_fun hQ u] at this
  exact hne ((mul_eq_zero.1 this).resolve_left (pow_ne_zero m X_ne_zero))

/-- A class on which a functional is not zero is not zero in the localisation. -/
theorem toLocalized_ne_zero (h : Commute (coneU U) (differential δ ι))
    (φ : (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) (hφ : φ ∘ₗ differential δ ι = 0)
    (hU : ∀ v, φ (coneU U v) = X * φ v) {z : B ⊕ B →₀ ZMod 2} {hz : differential δ ι z = 0}
    (hne : φ z ≠ 0) : toLocalized U δ ι (cycleClass h z hz) ≠ 0 := by
  rw [Ne, toLocalized_eq_zero]
  rintro ⟨m, hm⟩
  exact pow_smul_cycleClass_ne_zero h φ hφ hU hne m hm

end Cone

/-! ### Small complexes -/

section Model

variable {n : ℕ}

/-- A functional made of two level functionals turns `U` into the variable. -/
theorem coneFunctional_coneU (w₁ w₂ : Fin n → (ZMod 2)[X]) (v) :
    coneFunctional (functional w₁) (functional w₂) (coneU (shift n) v) =
      X * coneFunctional (functional w₁) (functional w₂) v := by
  refine LinearMap.congr_fun
    (f := coneFunctional (functional w₁) (functional w₂) ∘ₗ coneU (shift n))
    (g := LinearMap.mulLeft (ZMod 2) X ∘ₗ coneFunctional (functional w₁) (functional w₂))
    (cone_ext (fun x => ?_) fun y => ?_) v
  · simp [coneU_inclFirst, coneFunctional_inclFirst, functional_shift]
  · simp [coneU_inclSecond, coneFunctional_inclSecond, functional_shift]

/-- Two level functionals vanish on the boundaries of the cone when this finite identity holds. -/
theorem coneFunctional_comp (w₁ w₂ : Fin n → (ZMod 2)[X])
    (t s : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ)
    (h₁ : ∀ i, (∑ j, t i j • w₁ j) * X ^ e + (∑ j, (1 + s) i j • w₂ j) = 0)
    (h₂ : ∀ i, (∑ j, t i j • w₂ j) * X ^ e = 0) :
    coneFunctional (functional w₁) (functional w₂) ∘ₗ
      differential (levelMap t e) (levelMap s 0) = 0 := by
  refine cone_ext (fun x => ?_) fun y => ?_
  · rw [LinearMap.comp_apply, differential_inclFirst, map_add, coneFunctional_inclFirst,
      coneFunctional_inclSecond, LinearMap.zero_apply]
    rw [show x + levelMap s 0 x =
        (levelMap (n := n) 1 0 + levelMap s 0 : Module.End (ZMod 2) _) x by
      rw [levelMap_one]; rfl, levelMap_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      functional_comp_levelMap, functional_comp_levelMap]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      linear_combination ha + hb
    | single p r =>
      simp only [functional, Finsupp.linearCombination_single, ← smul_add, ← add_mul, pow_zero,
        mul_one, h₁, zero_mul, smul_zero]
  · rw [LinearMap.comp_apply, differential_second, coneFunctional_inclSecond,
      ← LinearMap.comp_apply, functional_comp_levelMap, LinearMap.zero_apply]
    have : (fun i => (∑ j, t i j • w₂ j) * X ^ e) = 0 := funext h₂
    rw [this, functional_zero]
    rfl

/-- The commutation needed for classes of a model cone. -/
theorem model_commute (t s : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ) :
    Commute (coneU (shift n)) (differential (levelMap t e) (levelMap s 0)) :=
  cone_commute (shift_commute t e) (shift_commute s 0)

/-- A combination of basis elements of one degree, when these are among two. -/
theorem eq_pair {d : Fin n → ℤ} {k : ℤ} {x : Fin n × ℕ →₀ ZMod 2}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | LevelModel.levelDegree d b = k}) (p q : Fin n × ℕ)
    (hpq : p ≠ q) (h : ∀ b, LevelModel.levelDegree d b = k → b = p ∨ b = q) :
    x = Finsupp.single p (x p) + Finsupp.single q (x q) := by
  classical
  ext b
  by_cases hp : b = p
  · subst hp
    simp [hpq]
  by_cases hq : b = q
  · subst hq
    simp [hp]
  · rw [(Finsupp.mem_supported' (ZMod 2) x).1 hx b fun e => (h b e).elim hp hq]
    simp [hp, hq]

/-- A combination of basis elements of one degree, when that is one. -/
theorem eq_single {d : Fin n → ℤ} {k : ℤ} {x : Fin n × ℕ →₀ ZMod 2}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | LevelModel.levelDegree d b = k}) (p : Fin n × ℕ)
    (h : ∀ b, LevelModel.levelDegree d b = k → b = p) : x = Finsupp.single p (x p) := by
  classical
  ext b
  by_cases hp : b = p
  · subst hp
    simp
  · rw [(Finsupp.mem_supported' (ZMod 2) x).1 hx b fun e => hp (h b e)]
    simp [hp]

/-- A combination of basis elements of a LevelModel.levelDegree without any is zero. -/
theorem eq_zero_of_degree {d : Fin n → ℤ} {k : ℤ} {x : Fin n × ℕ →₀ ZMod 2}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | LevelModel.levelDegree d b = k})
    (h : ∀ b, LevelModel.levelDegree d b ≠ k) : x = 0 :=
  Finsupp.ext fun b => (Finsupp.mem_supported' (ZMod 2) x).1 hx b (h b)

end Model

/-! ### One tower -/

/-- The degrees of one tower. -/
def towerDegree : Fin 1 → ℤ := ![0]

theorem degree_tower_le (b : Fin 1 × ℕ) : LevelModel.levelDegree towerDegree b ≤ 0 := by
  obtain ⟨i, k⟩ := b
  simp [LevelModel.levelDegree, towerDegree]

theorem degree_tower_eq {b : Fin 1 × ℕ} (h : LevelModel.levelDegree towerDegree b = 0) : b = (0, 0) := by
  obtain ⟨i, k⟩ := b
  fin_cases i
  simp [LevelModel.levelDegree, towerDegree] at h ⊢
  omega

/-- The identity of one tower is a homotopy involution. -/
theorem tower_isHomotopyInvolution :
    IsHomotopyInvolution (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree towerDegree)
      (levelMap (n := 1) 1 0) := by
  refine ⟨⟨(shift_commute _ _).eq.symm, ?_, fun p => isHomogeneous_levelMap ?_ p⟩,
    0, by simp, fun p => by simp, ?_⟩
  · rw [levelMap_zero, mul_zero, zero_mul]
  · intro i j _
    fin_cases i
    fin_cases j
    simp [towerDegree]
  · rw [levelMap_zero, levelMap_mul, mul_one, ← levelMap_one, levelMap_add,
      show (1 + 1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0 by decide, levelMap_zero]
    simp

/-- One tower has the three correction terms equal to the shift, as for the three-sphere. -/
theorem tower_correctionTerms (c : ℚ) :
    IsCorrectionTerm (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree towerDegree) c c ∧
      IsLowerCorrectionTerm (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree towerDegree)
        (levelMap (n := 1) 1 0) c c ∧
      IsUpperCorrectionTerm (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree towerDegree)
        (levelMap (n := 1) 1 0) c c := by
  have h := model_commute (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0
  have hδ : Commute (shift 1) (levelMap (n := 1) 0 0) := shift_commute _ _
  have hz : (levelMap (n := 1) 0 0) (Finsupp.single (0, 0) 1) = 0 := by rw [levelMap_zero]; rfl
  have h₁ : differential (levelMap (n := 1) 0 0) (levelMap (n := 1) 1 0)
      (inclFirst _ (Finsupp.single (0, 0) 1)) = 0 := by
    rw [differential_inclFirst, hz, levelMap_one, Module.End.one_apply, ← Finsupp.single_add,
      show (1 + 1 : ZMod 2) = 0 from rfl]
    simp
  have h₂ : differential (levelMap (n := 1) 0 0) (levelMap (n := 1) 1 0)
      (inclSecond _ (Finsupp.single (0, 0) 1)) = 0 := by
    rw [differential_second, hz, map_zero]
  refine ⟨⟨⟨0, cycleClass hδ _ hz, cycleClass_mem_piece hδ ?_, ?_, by simp⟩, ?_⟩,
    ⟨⟨0, cycleClass h _ h₁, cycleClass_mem_piece h ?_, ?_, by simp⟩, ?_⟩,
    ⟨⟨-1, cycleClass h _ h₂, cycleClass_mem_piece h ?_, ?_, ?_, by simp⟩, ?_⟩⟩
  · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, towerDegree])
  · refine fun m => pow_smul_cycleClass_ne_zero hδ (functional ![1]) ?_ (functional_shift _)
      (by simp [functional_single]) m
    rw [levelMap_zero, LinearMap.comp_zero]
  · rintro q ⟨k, v, hv, hne, rfl⟩
    by_contra hk
    have hk' : (0 : ℤ) < k := by
      exact_mod_cast (lt_of_not_ge fun hle => hk (by linarith) : (0 : ℚ) < k)
    exact hne 0 (by rw [eq_zero_of_mem_piece hδ (fun b => by
      have := degree_tower_le b; omega) hv, smul_zero])
  · exact inclFirst_mem (Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, towerDegree]))
  · refine not_mem_qLocalized h (coneFunctional (functional ![1]) (functional 0)) ?_
      (coneFunctional_coneU _ _) ?_ (by simp [coneFunctional_inclFirst, functional_single])
    · exact coneFunctional_comp _ _ _ _ _ (by simp) (by simp)
    · exact cone_ext (fun x => by simp [coneQ_apply_inclFirst, coneFunctional_inclSecond,
        functional_zero]) fun y => by simp [coneQ_apply_inclSecond]
  · rintro q ⟨k, v, hv, hne, rfl⟩
    by_contra hk
    have hk' : (0 : ℤ) < k := by
      exact_mod_cast (lt_of_not_ge fun hle => hk (by linarith) : (0 : ℚ) < k)
    refine hne ?_
    rw [eq_zero_of_mem_piece h (fun b => by
      rcases b with b | b <;> have := degree_tower_le b <;> simp [grading] <;> omega) hv,
        map_zero]
    exact zero_mem _
  · exact inclSecond_mem (Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, towerDegree]))
  · exact toLocalized_ne_zero h (coneFunctional (functional 0) (functional ![1]))
      (coneFunctional_comp _ _ _ _ _
        (fun i => by fin_cases i; simp [CharTwo.add_self_eq_zero])
        (by simp))
      (coneFunctional_coneU _ _) (by simp [coneFunctional_inclSecond, functional_single])
  · rw [mem_qLocalized]
    refine ⟨0, cycleClass h _ h₁, ?_⟩
    rw [pow_zero, one_smul, qMap_cycleClass h _ h₁ (by rw [coneQ_apply_inclFirst]; exact h₂)]
    simp only [coneQ_apply_inclFirst]
  · rintro q ⟨k, v, hv, hne, hmem, rfl⟩
    by_contra hk
    have hk' : (-1 : ℤ) < k := by
      exact_mod_cast (lt_of_not_ge fun hle => hk (by linarith) : (-1 : ℚ) < k)
    rcases eq_or_lt_of_le (show 0 ≤ k by omega) with rfl | hk''
    · obtain ⟨z, hz', hs, rfl⟩ := exists_of_mem_piece h hv
      obtain ⟨x, hx, y, hy, rfl⟩ := exists_pair_of_supported hs
      obtain rfl := eq_zero_of_degree hy fun b => by have := degree_tower_le b; omega
      have hx' := eq_single hx (0, 0) fun b => degree_tower_eq
      obtain ha | ha := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x (0, 0))
      · rw [ha, Finsupp.single_zero] at hx'
        subst hx'
        exact hne (by rw [(cycleClass_eq_zero h).2 (by simp), map_zero])
      · rw [ha] at hx'
        subst hx'
        refine not_mem_qLocalized h (coneFunctional (functional ![1]) (functional 0))
          (coneFunctional_comp _ _ _ _ _ (by simp) (by simp)) (coneFunctional_coneU _ _)
          (cone_ext (fun x => by simp [coneQ_apply_inclFirst, coneFunctional_inclSecond,
            functional_zero]) fun y => by simp [coneQ_apply_inclSecond])
          (by simp [coneFunctional_inclFirst, functional_single]) hmem
    · refine hne ?_
      rw [eq_zero_of_mem_piece h (fun b => by
        rcases b with b | b <;> have := degree_tower_le b <;> simp [grading] <;> omega) hv,
        map_zero]

/-- The upper term of one tower unshifted is `0`. -/
theorem tower_upper_value :
    IsUpperCorrectionTerm (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree (![0] : Fin 1 → ℤ))
      (levelMap (n := 1) 1 0) 0 0 :=
  (tower_correctionTerms 0).2.2

/-- For one tower `Q L` is neither zero nor all of `L`. -/
theorem tower_qLocalized :
    qLocalized (shift 1) (levelMap (n := 1) 0 0) (levelMap (n := 1) 1 0) ≠ ⊥ ∧
      qLocalized (shift 1) (levelMap (n := 1) 0 0) (levelMap (n := 1) 1 0) ≠ ⊤ := by
  obtain ⟨-, ⟨⟨k, v, -, hv, -⟩, -⟩, ⟨⟨k', w, -, hw, hw', -⟩, -⟩⟩ := tower_correctionTerms 0
  exact ⟨fun e => hw (by simpa [e] using hw'), fun e => hv (by simp [e])⟩


/-! ### Criteria for the three terms -/

section Criteria

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} {m : ℤ} {c : ℚ}

theorem lt_of_not_le_cast {k : ℤ} (h : ¬(k : ℚ) ≤ m) : m < k := by
  exact_mod_cast lt_of_not_ge h

/-- The correction term read off a class with a functional and the degrees above it. -/
theorem isCorrectionTerm_of (h : Commute U δ) (v : B →₀ ZMod 2) (hv : δ v = 0)
    (hs : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = m})
    (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) (hφ : φ ∘ₗ δ = 0)
    (hU : ∀ v, φ (U v) = X * φ v) (hne : φ v ≠ 0)
    (hk : ∀ k, m < k → ∀ x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}, δ x = 0 →
      ∃ j : ℕ, (U ^ j) x ∈ LinearMap.range δ) :
    IsCorrectionTerm U δ gr c (m + c) := by
  refine ⟨⟨m, cycleClass h v hv, cycleClass_mem_piece h hs,
    fun j => pow_smul_cycleClass_ne_zero h φ hφ hU hne j, rfl⟩, ?_⟩
  rintro q ⟨k, w, hw, hnz, rfl⟩
  by_contra hlt
  obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece h hw
  obtain ⟨j, hj⟩ := hk k (lt_of_not_le_cast fun e => hlt (by linarith)) x hxs hx
  exact hnz j (by rw [pow_smul_cycleClass, cycleClass_eq_zero]; exact hj)

/-- Membership of `Q L`, read on cycles. -/
theorem mem_qLocalized_cycle (h : Commute (coneU U) (differential δ ι)) {z : B ⊕ B →₀ ZMod 2}
    {hz : differential δ ι z = 0} (j : ℕ) (u : B ⊕ B →₀ ZMod 2) (hu : differential δ ι u = 0)
    (he : (coneU U ^ j) z - coneQ B u ∈ LinearMap.range (differential δ ι)) :
    toLocalized U δ ι (cycleClass h z hz) ∈ qLocalized U δ ι := by
  have h₁ : differential δ ι (coneQ B u) = 0 := by
    rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hu, map_zero]
  refine (mem_qLocalized _).2 ⟨j, cycleClass h u hu, ?_⟩
  rw [pow_smul_cycleClass, qMap_cycleClass h u hu h₁]
  exact cycleClass_eq h he

/-- The lower term read off a class with a functional and the degrees above it. -/
theorem isLowerCorrectionTerm_of (h : Commute (coneU U) (differential δ ι))
    (z : B ⊕ B →₀ ZMod 2) (hz : differential δ ι z = 0)
    (hs : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = m})
    (φ : (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) (hφ : φ ∘ₗ differential δ ι = 0)
    (hU : ∀ v, φ (coneU U v) = X * φ v) (hQ : φ ∘ₗ coneQ B = 0) (hne : φ z ≠ 0)
    (hk : ∀ k, m < k → ∀ x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k},
      differential δ ι x = 0 → ∃ (j : ℕ) (u : B ⊕ B →₀ ZMod 2), differential δ ι u = 0 ∧
        (coneU U ^ j) x - coneQ B u ∈ LinearMap.range (differential δ ι)) :
    IsLowerCorrectionTerm U δ gr ι c (m + c) := by
  refine ⟨⟨m, cycleClass h z hz, cycleClass_mem_piece h hs,
    not_mem_qLocalized h φ hφ hU hQ hne, rfl⟩, ?_⟩
  rintro q ⟨k, w, hw, hnot, rfl⟩
  by_contra hlt
  obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece h hw
  obtain ⟨j, u, hu, he⟩ := hk k (lt_of_not_le_cast fun e => hlt (by linarith)) x hxs hx
  exact hnot (mem_qLocalized_cycle h j u hu he)

/-- The upper term read off a class with a functional and the degrees above it. -/
theorem isUpperCorrectionTerm_of (h : Commute (coneU U) (differential δ ι))
    (z : B ⊕ B →₀ ZMod 2) (hz : differential δ ι z = 0)
    (hs : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = m})
    (φ : (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X]) (hφ : φ ∘ₗ differential δ ι = 0)
    (hU : ∀ v, φ (coneU U v) = X * φ v) (hne : φ z ≠ 0)
    (hq : toLocalized U δ ι (cycleClass h z hz) ∈ qLocalized U δ ι)
    (hk : ∀ k, m < k → ∀ x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | grading gr b = k},
      ∀ hx : differential δ ι x = 0, toLocalized U δ ι (cycleClass h x hx) ∈ qLocalized U δ ι →
        ∃ j : ℕ, (coneU U ^ j) x ∈ LinearMap.range (differential δ ι)) :
    IsUpperCorrectionTerm U δ gr ι c (m + c + 1) := by
  refine ⟨⟨m, cycleClass h z hz, cycleClass_mem_piece h hs,
    toLocalized_ne_zero h φ hφ hU hne, hq, rfl⟩, ?_⟩
  rintro q ⟨k, w, hw, hnz, hmem, rfl⟩
  by_contra hlt
  obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece h hw
  obtain ⟨j, hj⟩ := hk k (lt_of_not_le_cast fun e => hlt (by linarith)) x hxs hx hmem
  exact hnz ((toLocalized_eq_zero _).2 ⟨j, by
    rw [pow_smul_cycleClass, cycleClass_eq_zero]; exact hj⟩)

end Criteria

/-! ### The complex of `Σ(2,3,7)` and its dual -/

/-- Two generators of degree `0` and one of degree `-1`. -/
def pairDegree : Fin 3 → ℤ := ![0, 0, -1]

/-- The arrows to `U` times the sum of the first two generators. -/
def pairArrows : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 0; 0, 0, 0; 1, 1, 0]

/-- The exchange of the first two generators. -/
def pairSwap : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- The dual degrees. -/
def dualDegree : Fin 3 → ℤ := ![0, 0, 1]

/-- The dual arrows. -/
def dualArrows : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 0, 0, 1; 0, 0, 0]

/-- The differential of the complex of `Σ(2,3,7)`. -/
noncomputable abbrev δ₁ : Module.End (ZMod 2) (Fin 3 × ℕ →₀ ZMod 2) :=
  levelMap pairArrows 1

/-- The differential of the dual complex. -/
noncomputable abbrev δ₂ : Module.End (ZMod 2) (Fin 3 × ℕ →₀ ZMod 2) :=
  levelMap dualArrows 1

/-- The exchange of the first two generators as a map of the complexes. -/
noncomputable abbrev ι₁ : Module.End (ZMod 2) (Fin 3 × ℕ →₀ ZMod 2) :=
  levelMap pairSwap 0

/-- The basis element `(i, k)`. -/
noncomputable abbrev e (i : Fin 3) (k : ℕ) : Fin 3 × ℕ →₀ ZMod 2 :=
  Finsupp.single (i, k) 1

theorem sum_pairArrows (i : Fin 3) (k : ℕ) :
    δ₁ (e i k) = if i = 2 then (e 0 (k + 1)) + (e 1 (k + 1)) else 0 := by
  rw [levelMap_single]
  fin_cases i <;> simp [pairArrows, Fin.sum_univ_three]

theorem sum_dualArrows (i : Fin 3) (k : ℕ) :
    δ₂ (e i k) = if i = 2 then 0 else (e 2 (k + 1)) := by
  rw [levelMap_single]
  fin_cases i <;> simp [dualArrows, Fin.sum_univ_three]

theorem sum_pairSwap (k : ℕ) :
    ι₁ (e 0 k) = (e 1 k) ∧ ι₁ (e 1 k) = (e 0 k) ∧ ι₁ (e 2 k) = (e 2 k) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [levelMap_single] <;> simp [pairSwap, Fin.sum_univ_three]

theorem pow_coneU_inclFirst {n : ℕ} (j : ℕ) (x : Fin n × ℕ →₀ ZMod 2) :
    (coneU (shift n) ^ j) (inclFirst _ x) = inclFirst _ ((shift n ^ j) x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => simp [pow_succ, Module.End.mul_apply, coneU_inclFirst, ih]

theorem pow_coneU_inclSecond {n : ℕ} (j : ℕ) (x : Fin n × ℕ →₀ ZMod 2) :
    (coneU (shift n) ^ j) (inclSecond _ x) = inclSecond _ ((shift n ^ j) x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => simp [pow_succ, Module.End.mul_apply, coneU_inclSecond, ih]

theorem shift_three (i : Fin 3) (k : ℕ) (r : ZMod 2) :
    shift 3 (Finsupp.single (i, k) r) = Finsupp.single (i, k + 1) r := by
  rw [show Finsupp.single (i, k) r = r • (e i k) by simp, map_smul, shift, levelMap_single,
    Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]

theorem zmod_two (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem add_self {B : Type*} (x : B →₀ ZMod 2) : x + x = 0 := by
  ext b
  exact CharTwo.add_self_eq_zero _

theorem sub_eq_add' {B : Type*} (x y : B →₀ ZMod 2) : x - y = x + y :=
  sub_eq_of_eq_add (by rw [add_assoc, add_self, add_zero])

/-- The swap is a homotopy involution of the complex of `Σ(2,3,7)` and of its dual. -/
theorem pairSwap_isHomotopyInvolution :
    IsHomotopyInvolution (shift 3) δ₁ (LevelModel.levelDegree pairDegree) ι₁ ∧
      IsHomotopyInvolution (shift 3) δ₂ (LevelModel.levelDegree dualDegree) ι₁ := by
  constructor <;>
  · refine ⟨⟨(shift_commute _ _).eq.symm, ?_, fun p => isHomogeneous_levelMap ?_ p⟩,
      0, by simp, fun p => by simp, ?_⟩
    · rw [levelMap_mul, levelMap_mul]
      congr 1
      decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [pairSwap, pairDegree, dualDegree] at hij ⊢
    · rw [levelMap_mul, ← levelMap_one, add_zero, levelMap_add,
        show (pairSwap * pairSwap + 1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 0 by decide,
        levelMap_zero]
      simp

theorem pair_top {b : Fin 3 × ℕ} (h : LevelModel.levelDegree pairDegree b = 0) :
    b = (0, 0) ∨ b = (1, 0) := by
  obtain ⟨i, k⟩ := b
  fin_cases i <;> simp [LevelModel.levelDegree, pairDegree] at h ⊢ <;> omega

theorem pair_le (b : Fin 3 × ℕ) : LevelModel.levelDegree pairDegree b ≤ 0 := by
  obtain ⟨i, k⟩ := b
  fin_cases i <;> simp [LevelModel.levelDegree, pairDegree] <;> omega

theorem pair_below {b : Fin 3 × ℕ} (h : LevelModel.levelDegree pairDegree b = -1) : b = (2, 0) := by
  obtain ⟨i, k⟩ := b
  fin_cases i <;> simp [LevelModel.levelDegree, pairDegree] at h ⊢ <;> omega

theorem dual_top {b : Fin 3 × ℕ} (h : LevelModel.levelDegree dualDegree b = 1) : b = (2, 0) := by
  obtain ⟨i, k⟩ := b
  fin_cases i <;> simp [LevelModel.levelDegree, dualDegree] at h ⊢ <;> omega

theorem dual_le (b : Fin 3 × ℕ) : LevelModel.levelDegree dualDegree b ≤ 1 := by
  obtain ⟨i, k⟩ := b
  fin_cases i <;> simp [LevelModel.levelDegree, dualDegree] <;> omega

/-- The complex of `Σ(2,3,7)`: `d̲ = -2`, `d = 0` and `d̄ = 0`, moved by the shift. -/
theorem pair_correctionTerms (c : ℚ) :
    IsLowerCorrectionTerm (shift 3) δ₁ (LevelModel.levelDegree pairDegree) ι₁ c (((-2 : ℤ) : ℚ) + c) ∧
      IsCorrectionTerm (shift 3) δ₁ (LevelModel.levelDegree pairDegree) c (((0 : ℤ) : ℚ) + c) ∧
      IsUpperCorrectionTerm (shift 3) δ₁ (LevelModel.levelDegree pairDegree) ι₁ c
        (((-1 : ℤ) : ℚ) + c + 1) := by
  have h := model_commute pairArrows pairSwap 1
  have hδ : Commute (shift 3) δ₁ := shift_commute _ _
  -- the class of `U a + Q c`, whose image under `Q` is `U` times the class of `Q a`
  have hv : differential δ₁ ι₁ (inclFirst _ (e 0 1) + inclSecond _ (e 2 0)) = 0 := by
    rw [map_add, differential_inclFirst, differential_second, (sum_pairSwap 1).1, sum_pairArrows,
      sum_pairArrows, if_neg (by decide), if_pos rfl, map_zero, zero_add, ← map_add, add_self,
      map_zero]
  have hw : differential δ₁ ι₁ (inclSecond _ (e 0 0)) = 0 := by
    rw [differential_second, sum_pairArrows, if_neg (by decide), map_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine isLowerCorrectionTerm_of h _ hv (add_mem (inclFirst_mem ?_) (inclSecond_mem ?_))
      (coneFunctional (functional ![1, 1, 0]) (functional 0))
      (coneFunctional_comp _ _ _ _ _ ?_ (by simp)) (coneFunctional_coneU _ _)
      (cone_ext (fun x => by simp [coneQ_apply_inclFirst, coneFunctional_inclSecond,
        functional_zero]) fun y => by simp [coneQ_apply_inclSecond]) ?_ ?_
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, pairDegree])
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, pairDegree])
    · intro i
      fin_cases i <;> simp [pairArrows, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
    · simp [coneFunctional_inclFirst, coneFunctional_inclSecond, functional_single,
        functional_zero]
    intro k hk z hz hxd
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_pair_of_supported hz
    rcases le_or_gt k 0 with hk' | hk'
    swap
    · obtain rfl := eq_zero_of_degree hx fun b => by have := pair_le b; omega
      obtain rfl := eq_zero_of_degree hy fun b => by have := pair_le b; omega
      exact ⟨0, 0, map_zero _, by simp⟩
    obtain rfl | rfl : k = -1 ∨ k = 0 := by omega
    · have hx' := eq_single hx (2, 0) fun b => pair_below
      have hy' := eq_pair hy (0, 0) (1, 0) (by decide) fun b hb => pair_top (by simpa using hb)
      obtain ha | ha := zmod_two (x (2, 0))
      · rw [ha, Finsupp.single_zero] at hx'
        subst hx'
        obtain hb | hb := zmod_two (y (0, 0)) <;> obtain hb' | hb' := zmod_two (y (1, 0)) <;>
          rw [hb, hb'] at hy' <;> subst hy'
        · exact ⟨0, 0, map_zero _, by simp⟩
        · refine ⟨1, _, hv, inclSecond _ (e 2 0), ?_⟩
          simp only [pow_one, map_zero, map_add, zero_add, Finsupp.single_zero,
            coneU_inclSecond, shift_three, coneQ_apply_inclFirst, coneQ_apply_inclSecond,
            add_zero, differential_second, sum_pairArrows, if_pos]
          rw [← map_sub, sub_eq_add', ← map_add, add_comm]
        · refine ⟨1, _, hv, 0, ?_⟩
          simp [coneU_inclSecond, shift_three, coneQ_apply_inclFirst, coneQ_apply_inclSecond]
        · refine ⟨1, 0, map_zero _, inclSecond _ (e 2 0), ?_⟩
          simp [coneU_inclSecond, shift_three, differential_second, sum_pairArrows]
      · rw [ha] at hx'
        subst hx'
        exfalso
        have := congrArg (coneFunctional (functional ![1, 0, 0]) (functional 0)) hxd
        simp [map_add, differential_inclFirst, differential_second, coneFunctional_inclFirst,
          coneFunctional_inclSecond, sum_pairArrows, functional_single, functional_zero] at this
    · obtain rfl := eq_zero_of_degree hy fun b => by have := pair_le b; omega
      have hx' := eq_pair hx (0, 0) (1, 0) (by decide) fun b => pair_top
      obtain hb | hb := zmod_two (x (0, 0)) <;> obtain hb' | hb' := zmod_two (x (1, 0)) <;>
          rw [hb, hb'] at hx' <;> subst hx'
      · exact ⟨0, 0, map_zero _, by simp⟩
      · exfalso
        have := congrArg (coneFunctional (functional 0) (functional ![1, 0, 0])) hxd
        simp [map_add, differential_inclFirst, coneFunctional_inclSecond, sum_pairArrows,
          functional_single, functional_zero, sum_pairSwap] at this
      · exfalso
        have := congrArg (coneFunctional (functional 0) (functional ![1, 0, 0])) hxd
        simp [map_add, differential_inclFirst, coneFunctional_inclSecond, sum_pairArrows,
          functional_single, functional_zero, sum_pairSwap] at this
      · refine ⟨1, 0, map_zero _, inclFirst _ (e 2 0), ?_⟩
        simp [differential_inclFirst, coneU_inclFirst, shift_three, sum_pairArrows, sum_pairSwap,
          add_self]
  · refine isCorrectionTerm_of hδ (e 0 0) (by simp [sum_pairArrows])
      (Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, pairDegree]))
      (functional ![1, 1, 0]) ?_ (functional_shift _) (by simp [functional_single]) ?_
    · rw [functional_comp_levelMap,
        show (fun i => (∑ j, pairArrows i j • (![1, 1, 0] : Fin 3 → (ZMod 2)[X]) j) * X ^ 1) = 0 by
          funext i
          fin_cases i <;> simp [pairArrows, Fin.sum_univ_three, CharTwo.add_self_eq_zero],
        functional_zero]
    · intro k hk x hx _
      obtain rfl := eq_zero_of_degree hx fun b => by have := pair_le b; omega
      exact ⟨0, by simp⟩
  · refine isUpperCorrectionTerm_of h _ hw (inclSecond_mem ?_)
      (coneFunctional (functional 0) (functional ![1, 1, 0]))
      (coneFunctional_comp _ _ _ _ _ ?_ ?_) (coneFunctional_coneU _ _) ?_ ?_ ?_
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, pairDegree])
    · intro i
      fin_cases i <;>
        simp [pairArrows, pairSwap, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
    · intro i
      fin_cases i <;> simp [pairArrows, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
    · simp [coneFunctional_inclSecond, functional_single]
    · refine mem_qLocalized_cycle h 1 _ hv ⟨0, ?_⟩
      simp [coneU_inclSecond, shift_three, coneQ_apply_inclFirst, coneQ_apply_inclSecond]
    intro k hk z hz hxd _
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_pair_of_supported hz
    obtain rfl := eq_zero_of_degree hy fun b => by have := pair_le b; omega
    rcases (show k = 0 ∨ 0 < k by omega) with rfl | hk'
    swap
    · obtain rfl := eq_zero_of_degree hx fun b => by have := pair_le b; omega
      exact ⟨0, by simp⟩
    have hx' := eq_pair hx (0, 0) (1, 0) (by decide) fun b => pair_top
    obtain hb | hb := zmod_two (x (0, 0)) <;> obtain hb' | hb' := zmod_two (x (1, 0)) <;>
        rw [hb, hb'] at hx' <;> subst hx'
    · exact ⟨0, by simp⟩
    · exfalso
      have := congrArg (coneFunctional (functional 0) (functional ![1, 0, 0])) hxd
      simp [map_add, differential_inclFirst, coneFunctional_inclSecond, sum_pairArrows,
        functional_single, functional_zero, sum_pairSwap] at this
    · exfalso
      have := congrArg (coneFunctional (functional 0) (functional ![1, 0, 0])) hxd
      simp [map_add, differential_inclFirst, coneFunctional_inclSecond, sum_pairArrows,
        functional_single, functional_zero, sum_pairSwap] at this
    · refine ⟨1, inclFirst _ (e 2 0), ?_⟩
      simp [differential_inclFirst, coneU_inclFirst, shift_three, sum_pairArrows, sum_pairSwap,
        add_self]

/-- The dual complex: `d̲ = 0`, `d = 0` and `d̄ = 2`, moved by the shift. -/
theorem dual_correctionTerms (c : ℚ) :
    IsLowerCorrectionTerm (shift 3) δ₂ (LevelModel.levelDegree dualDegree) ι₁ c (((0 : ℤ) : ℚ) + c) ∧
      IsCorrectionTerm (shift 3) δ₂ (LevelModel.levelDegree dualDegree) c (((0 : ℤ) : ℚ) + c) ∧
      IsUpperCorrectionTerm (shift 3) δ₂ (LevelModel.levelDegree dualDegree) ι₁ c
        (((1 : ℤ) : ℚ) + c + 1) := by
  have h := model_commute dualArrows pairSwap 1
  have hδ : Commute (shift 3) δ₂ := shift_commute _ _
  have hAB : differential δ₂ ι₁ (inclFirst _ ((e 0 0) + (e 1 0))) = 0 := by
    simp only [differential_inclFirst, map_add, sum_dualArrows, sum_pairSwap]
    simp only [if_neg (show (0 : Fin 3) ≠ 2 by decide), if_neg (show (1 : Fin 3) ≠ 2 by decide)]
    rw [add_comm (inclSecond _ (e 1 0)) (inclSecond _ (e 0 0)), add_self]
  have hC : differential δ₂ ι₁ (inclFirst _ (e 2 0)) = 0 := by
    rw [differential_inclFirst, sum_dualArrows, if_pos rfl, (sum_pairSwap 0).2.2, add_self]
    simp
  have hmem : ∀ (hz : differential δ₂ ι₁ (inclFirst _ (e 2 0)) = 0),
      toLocalized (shift 3) δ₂ ι₁ (cycleClass h _ hz) ∈ qLocalized (shift 3) δ₂ ι₁ := by
    intro hz
    refine mem_qLocalized_cycle h 1 _ hAB ⟨inclFirst _ (e 0 0), ?_⟩
    rw [differential_inclFirst, sum_dualArrows, if_neg (by decide), (sum_pairSwap 0).1, pow_one,
      coneU_inclFirst, shift_three, coneQ_apply_inclFirst, sub_eq_add']
  refine ⟨?_, ?_, ?_⟩
  · refine isLowerCorrectionTerm_of h _ hAB (inclFirst_mem (add_mem ?_ ?_))
      (coneFunctional (functional ![1, 0, 0]) (functional 0))
      (coneFunctional_comp _ _ _ _ _ ?_ (by simp)) (coneFunctional_coneU _ _)
      (cone_ext (fun x => by simp [coneQ_apply_inclFirst, coneFunctional_inclSecond,
        functional_zero]) fun y => by simp [coneQ_apply_inclSecond]) ?_ ?_
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, dualDegree])
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, dualDegree])
    · intro i
      fin_cases i <;> simp [dualArrows, Fin.sum_univ_three]
    · simp [coneFunctional_inclFirst, functional_single]
    intro k hk z hz hxd
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_pair_of_supported hz
    obtain rfl := eq_zero_of_degree hy fun b => by have := dual_le b; omega
    rcases (show k = 1 ∨ 1 < k by omega) with rfl | hk'
    swap
    · obtain rfl := eq_zero_of_degree hx fun b => by have := dual_le b; omega
      exact ⟨0, 0, map_zero _, by simp⟩
    have hx' := eq_single hx (2, 0) fun b => dual_top
    obtain ha | ha := zmod_two (x (2, 0)) <;> rw [ha] at hx' <;> subst hx'
    · exact ⟨0, 0, map_zero _, by simp⟩
    · refine ⟨1, _, hAB, inclFirst _ (e 0 0), ?_⟩
      rw [differential_inclFirst, sum_dualArrows, if_neg (by decide), (sum_pairSwap 0).1, pow_one,
        map_zero, add_zero, coneU_inclFirst, shift_three, coneQ_apply_inclFirst,
        sub_eq_add']
  · refine isCorrectionTerm_of hδ ((e 0 0) + (e 1 0)) ?_ (add_mem ?_ ?_)
      (functional ![1, 0, 0]) ?_ (functional_shift _) (by simp [functional_single]) ?_
    · simp [sum_dualArrows, add_self]
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, dualDegree])
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, dualDegree])
    · rw [functional_comp_levelMap,
        show (fun i => (∑ j, dualArrows i j • (![1, 0, 0] : Fin 3 → (ZMod 2)[X]) j) * X ^ 1) = 0 by
          funext i
          fin_cases i <;> simp [dualArrows, Fin.sum_univ_three],
        functional_zero]
    · intro k hk x hx _
      rcases (show k = 1 ∨ 1 < k by omega) with rfl | hk'
      swap
      · obtain rfl := eq_zero_of_degree hx fun b => by have := dual_le b; omega
        exact ⟨0, by simp⟩
      have hx' := eq_single hx (2, 0) fun b => dual_top
      rw [hx', show Finsupp.single ((2 : Fin 3), 0) (x (2, 0)) = x (2, 0) • (e 2 0) by simp]
      refine ⟨1, x (2, 0) • (e 0 0), ?_⟩
      rw [map_smul, map_smul, sum_dualArrows, if_neg (by decide), pow_one, shift_three]
  · refine isUpperCorrectionTerm_of h _ hC (inclFirst_mem ?_)
      (coneFunctional (functional ![0, 0, 1]) (functional ![X, 0, 0]))
      (coneFunctional_comp _ _ _ _ _ ?_ ?_) (coneFunctional_coneU _ _) ?_ (hmem hC) ?_
    · exact Finsupp.single_mem_supported _ _ (by simp [LevelModel.levelDegree, dualDegree])
    · intro i
      fin_cases i <;>
        simp [dualArrows, pairSwap, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
    · intro i
      fin_cases i <;> simp [dualArrows, Fin.sum_univ_three]
    · simp [coneFunctional_inclFirst, functional_single]
    intro k hk z hz _ _
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_pair_of_supported hz
    obtain rfl := eq_zero_of_degree hy fun b => by have := dual_le b; omega
    obtain rfl := eq_zero_of_degree hx fun b => by have := dual_le b; omega
    exact ⟨0, by simp⟩

/-- The numbers: for the complex of `Σ(2,3,7)` one has `(d̲, d, d̄) = (-2, 0, 0)`, and for its dual
`(0, 0, 2)`. -/
theorem pair_values :
    (IsLowerCorrectionTerm (shift 3) δ₁ (LevelModel.levelDegree pairDegree) ι₁ 0 (-2) ∧
        IsCorrectionTerm (shift 3) δ₁ (LevelModel.levelDegree pairDegree) 0 0 ∧
        IsUpperCorrectionTerm (shift 3) δ₁ (LevelModel.levelDegree pairDegree) ι₁ 0 0) ∧
      IsLowerCorrectionTerm (shift 3) δ₂ (LevelModel.levelDegree dualDegree) ι₁ 0 0 ∧
        IsCorrectionTerm (shift 3) δ₂ (LevelModel.levelDegree dualDegree) 0 0 ∧
        IsUpperCorrectionTerm (shift 3) δ₂ (LevelModel.levelDegree dualDegree) ι₁ 0 2 := by
  have h := pair_correctionTerms 0
  have h' := dual_correctionTerms 0
  norm_num at h h'
  exact ⟨h, h'⟩

/-- A torsion class on top does not count: the dual complex has correction term `0`, below the
degree `1` of its torsion class. -/
theorem dual_correction_value :
    IsCorrectionTerm (shift 3)
      (levelMap (!![0, 0, 1; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1)
      (LevelModel.levelDegree (![0, 0, 1] : Fin 3 → ℤ)) 0 0 :=
  pair_values.2.2.1

/-- A class that enters `Q L` only after multiplication by `U` does not count: the complex of
`Σ(2,3,7)` has lower term `-2`, below the degree `0` of `a + b`. -/
theorem pair_lower_value :
    IsLowerCorrectionTerm (shift 3)
      (levelMap (!![0, 0, 0; 0, 0, 0; 1, 1, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1)
      (LevelModel.levelDegree (![0, 0, -1] : Fin 3 → ℤ))
      (levelMap (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0) 0 (-2) :=
  pair_values.1.1

/-! ### Two towers that are exchanged -/

/-- A vector that the exchange of two towers fixes is the sum of a vector and its image. -/
theorem exists_add_swap {x : Fin 2 × ℕ →₀ ZMod 2} (h : x + levelMap !![0, 1; 1, 0] 0 x = 0) :
    ∃ y, y + levelMap !![0, 1; 1, 0] 0 y = x := by
  have hJ : ∀ z, z + levelMap !![0, 1; 1, 0] 0 z = levelMap (1 + !![0, 1; 1, 0]) 0 z := fun z => by
    rw [← levelMap_add, levelMap_one]; rfl
  refine ⟨levelMap !![1, 0; 0, 0] 0 x, ?_⟩
  rw [hJ] at h ⊢
  have e : levelMap 1 0 + levelMap (1 + !![0, 1; 1, 0]) 0 * levelMap !![1, 0; 0, 0] 0 =
      levelMap !![0, 0; 0, 1] 0 * levelMap (1 + !![0, 1; 1, 0]) 0 := by
    rw [levelMap_mul, levelMap_mul, levelMap_add]
    congr 1
    decide
  have e' := LinearMap.congr_fun e x
  rw [levelMap_one, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h, map_zero,
    Module.End.one_apply] at e'
  exact add_left_cancel (e'.trans (add_self x).symm)

/-- For two towers that `ι` exchanges `Q` kills every class: `Q L` is zero although `L` is not, so
that it is smaller than the part of `L` that `Q` kills. -/
theorem swap_qLocalized :
    qLocalized (shift 2) (levelMap (n := 2) 0 0) (levelMap !![0, 1; 1, 0] 0) = ⊥ ∧
      ∃ v, toLocalized (shift 2) (levelMap (n := 2) 0 0) (levelMap !![0, 1; 1, 0] 0) v ≠ 0 := by
  have h := model_commute (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) !![0, 1; 1, 0] 0
  have h0 : ∀ y, levelMap (n := 2) 0 0 y = 0 := fun y => by rw [levelMap_zero]; rfl
  have hw : differential (levelMap (n := 2) 0 0) (levelMap !![0, 1; 1, 0] 0)
      (inclSecond _ (Finsupp.single (0, 0) 1)) = 0 := by
    rw [differential_second, h0, map_zero]
  refine ⟨eq_bot_iff.2 ?_, cycleClass h _ hw, toLocalized_ne_zero h
    (coneFunctional (functional 0) (functional ![1, 1]))
    (coneFunctional_comp _ _ _ _ _ (fun i => ?_) (by simp)) (coneFunctional_coneU _ _)
    (by simp [coneFunctional_inclSecond, functional_single])⟩
  · rintro _ ⟨a, rfl⟩
    induction a using LocalizedModule.induction_on with
    | h w s =>
      obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq h w
      obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : (Fin 2 × ℕ →₀ ZMod 2) × (Fin 2 × ℕ →₀ ZMod 2),
          inclFirst _ p.1 + inclSecond _ p.2 = z :=
        ⟨⟨z.comapDomain Sum.inl Sum.inl_injective.injOn,
          z.comapDomain Sum.inr Sum.inr_injective.injOn⟩,
          by
            ext b
            rcases b with b | b <;>
              simp [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inl_injective,
                Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]⟩
      have hx : inclSecond _ (x + levelMap !![0, 1; 1, 0] 0 x) = 0 := by
        simpa only [map_add (differential _ _), differential_inclFirst, differential_second, h0,
          map_zero, zero_add, add_zero] using hz
      obtain ⟨u, rfl⟩ := exists_add_swap ((Finsupp.mapDomain_injective Sum.inr_injective)
        (hx.trans (map_zero (inclSecond (Fin 2 × ℕ))).symm))
      have hu : differential (levelMap (n := 2) 0 0) (levelMap !![0, 1; 1, 0] 0) (inclFirst _ u) =
          coneQ _ (inclFirst _ (u + levelMap !![0, 1; 1, 0] 0 u) + inclSecond _ y) := by
        rw [differential_inclFirst, h0, map_zero, zero_add, map_add (coneQ _),
          coneQ_apply_inclFirst, coneQ_apply_inclSecond, add_zero]
      have h₁ : differential (levelMap (n := 2) 0 0) (levelMap !![0, 1; 1, 0] 0)
          (coneQ _ (inclFirst _ (u + levelMap !![0, 1; 1, 0] 0 u) + inclSecond _ y)) = 0 := by
        rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hz, map_zero]
      rw [LocalizedModule.map_mk, qMap_cycleClass h _ hz h₁, (cycleClass_eq_zero h).2 ⟨_, hu⟩,
        LocalizedModule.zero_mk]
      exact zero_mem _
  · fin_cases i <;> simp [Fin.sum_univ_two, CharTwo.add_self_eq_zero]

/-! ### What is not a homotopy involution -/

/-- The zero map of one tower: the cone is acyclic, no number is a lower term, and it is not a
homotopy involution. -/
theorem tower_zero_map (c : ℚ) :
    Subsingleton (Involutive.homology (shift 1) (levelMap (n := 1) 0 0) 0) ∧
      (∀ d, ¬IsLowerCorrectionTerm (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree towerDegree)
        0 c d) ∧
      ¬IsHomotopyInvolution (shift 1) (levelMap (n := 1) 0 0) (LevelModel.levelDegree towerDegree) 0 := by
  have h : Commute (coneU (shift 1)) (differential (levelMap (n := 1) 0 0) 0) :=
    cone_commute (shift_commute _ _) (Commute.zero_right _)
  have hz : ∀ v, (levelMap (n := 1) 0 0) v = 0 := fun v => by rw [levelMap_zero]; rfl
  have hs : Subsingleton (Involutive.homology (shift 1) (levelMap (n := 1) 0 0) 0) := by
    refine subsingleton_of_forall_eq 0 fun v => ?_
    obtain ⟨z, hzd, rfl⟩ := exists_cycleClass_eq h v
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : (Fin 1 × ℕ →₀ ZMod 2) × (Fin 1 × ℕ →₀ ZMod 2),
        inclFirst _ p.1 + inclSecond _ p.2 = z :=
      ⟨⟨z.comapDomain Sum.inl Sum.inl_injective.injOn,
        z.comapDomain Sum.inr Sum.inr_injective.injOn⟩,
        by
          ext b
          rcases b with b | b <;>
            simp [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inl_injective,
              Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]⟩
    refine (cycleClass_eq_zero h).2 ⟨inclFirst _ y, ?_⟩
    have hx : inclSecond _ x = 0 := by
      simpa [map_add, differential_inclFirst, differential_second, hz] using hzd
    have hx0 : x = 0 := (Finsupp.mapDomain_injective Sum.inr_injective)
      (hx.trans (map_zero (inclSecond (Fin 1 × ℕ))).symm)
    simp [differential_inclFirst, hz, hx0]
  refine ⟨hs, fun d hd => ?_, fun hi => ?_⟩
  · obtain ⟨⟨k, v, -, hv, -⟩, -⟩ := hd
    exact hv (by rw [Subsingleton.elim v 0, map_zero]; exact zero_mem _)
  · obtain ⟨-, H, -, -, hH⟩ := hi
    have := DFunLike.congr_fun hH (Finsupp.single ((0 : Fin 1), 0) 1)
    simp [hz] at this

/-- On an acyclic complex the zero map is a homotopy involution, by a homotopy that is not zero;
its square is not the identity. -/
theorem acyclic_zero_map :
    IsHomotopyInvolution (shift 2) (levelMap !![0, 1; 0, 0] 0) (LevelModel.levelDegree ![1, 0]) 0 ∧
      (0 : Module.End (ZMod 2) (Fin 2 × ℕ →₀ ZMod 2)) * 0 ≠ 1 := by
  refine ⟨⟨⟨by simp, by simp, fun p => by simp⟩, levelMap !![0, 0; 1, 0] 0,
    (shift_commute _ _).eq.symm, fun p => isHomogeneous_levelMap (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
      simp at hij ⊢) p, ?_⟩, fun e => ?_⟩
  · rw [mul_zero, zero_add, ← levelMap_one, levelMap_mul, levelMap_mul, levelMap_add]
    congr 1
    decide
  · have := DFunLike.congr_fun e (Finsupp.single ((0 : Fin 2), 0) 1)
    exact (Finsupp.single_ne_zero (a := ((0 : Fin 2), 0))).2 (one_ne_zero (α := ZMod 2))
      (by simpa using this.symm)

/-- The localisation at `U` is not zero for one tower with its identity and is zero for one tower
with `ι = 0`, whose cone is acyclic. -/
theorem tower_localized :
    Nontrivial (Localized (shift 1) (levelMap (n := 1) 0 0) (levelMap (n := 1) 1 0)) ∧
      Subsingleton (Localized (shift 1) (levelMap (n := 1) 0 0) 0) := by
  refine ⟨?_, subsingleton_of_forall_eq 0 fun a => ?_⟩
  · rw [← not_subsingleton_iff_nontrivial]
    intro
    exact tower_qLocalized.1 (Subsingleton.elim _ _)
  · induction a using LocalizedModule.induction_on with
    | h w s =>
      have := (tower_zero_map 0).1
      rw [Subsingleton.elim w 0]
      exact LocalizedModule.zero_mk s

/-- Powers of `U` alone are inverted: where `U` is the identity classes survive, although `U + 1`
kills them. -/
theorem nontrivial_localized_one :
    Nontrivial (Localized (1 : Module.End (ZMod 2) (Unit →₀ ZMod 2)) 0 1) := by
  have hU : coneU (1 : Module.End (ZMod 2) (Unit →₀ ZMod 2)) = 1 :=
    cone_ext (fun v => coneU_inclFirst 1 v) fun v => coneU_inclSecond 1 v
  have hd : differential (0 : Module.End (ZMod 2) (Unit →₀ ZMod 2)) 1 = 0 := by
    refine cone_ext (fun v => ?_) fun v => ?_
    · rw [differential_inclFirst]
      simp [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl]
    · rw [differential_second]
      simp
  have h : Commute (coneU (1 : Module.End (ZMod 2) (Unit →₀ ZMod 2))) (differential 0 1) := by
    rw [hU]
    exact Commute.one_left _
  let z : Unit ⊕ Unit →₀ ZMod 2 := Finsupp.single (Sum.inl ()) 1
  refine ⟨toLocalized 1 0 1 (cycleClass h z (by rw [hd, LinearMap.zero_apply])), 0, fun e => ?_⟩
  obtain ⟨m, hm⟩ := (toLocalized_eq_zero _).1 e
  rw [pow_smul_cycleClass, cycleClass_eq_zero, hd, hU, one_pow] at hm
  obtain ⟨v, hv⟩ := hm
  exact one_ne_zero (α := ZMod 2) (by simpa [z] using DFunLike.congr_fun hv.symm (Sum.inl ()))

/-- Only powers of `U` count for the correction term: one generator on which `U` is the identity has
the term zero, although `U + 1` kills its class. -/
theorem correctionTerm_one :
    IsCorrectionTerm (1 : Module.End (ZMod 2) (Unit →₀ ZMod 2)) 0 (fun _ => 0) 0 0 := by
  have h : Commute (1 : Module.End (ZMod 2) (Unit →₀ ZMod 2)) 0 := Commute.zero_right _
  refine ⟨⟨0, cycleClass h (Finsupp.single () 1) rfl,
    cycleClass_mem_piece h (Finsupp.single_mem_supported _ _ rfl), fun n e => ?_, by simp⟩, ?_⟩
  · rw [pow_smul_cycleClass, cycleClass_eq_zero, one_pow] at e
    obtain ⟨v, hv⟩ := e
    exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ZMod 2)) hv.symm
  · rintro q ⟨k, w, hw, hnz, rfl⟩
    obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece h hw
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hx0 : x = 0 :=
        Finsupp.ext fun b => (Finsupp.mem_supported' _ _).1 hxs b fun e => hk e.symm
      exact absurd (by rw [pow_smul_cycleClass, cycleClass_eq_zero, hx0, map_zero]; exact zero_mem _)
        (hnz 0)

/-- An involution that moves degrees is not a homotopy involution. -/
theorem not_isHomotopyInvolution_of_degree :
    ¬IsHomotopyInvolution (shift 2) 0 (LevelModel.levelDegree ![0, 2]) (levelMap !![1, 1; 0, 1] 0) := by
  rintro ⟨⟨-, -, hh⟩, -⟩
  have h := hh (0, 0) (1, 0) (by simp [levelMap_single, Fin.sum_univ_two])
  simp [LevelModel.levelDegree] at h

/-- An involution of degree zero that is not a chain map is not a homotopy involution. -/
theorem not_isHomotopyInvolution_of_not_commute :
    ¬IsHomotopyInvolution (shift 3) (levelMap !![0, 0, 0; 0, 0, 0; 1, 1, 0] 1)
      (LevelModel.levelDegree ![0, 0, -1]) (levelMap !![1, 0, 0; 1, 1, 0; 0, 0, 1] 0) := by
  rintro ⟨⟨-, h, -⟩, -⟩
  have h' := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (2, 0) 1)) (0, 1)
  simp only [levelMap_mul, levelMap_single] at h'
  simp [Fin.sum_univ_three, Matrix.mul_apply] at h'

/-- An involution of degree zero that does not commute with `U` is not a homotopy involution. -/
theorem not_isHomotopyInvolution_of_not_linear :
    ¬IsHomotopyInvolution (shift 2) 0 (LevelModel.levelDegree ![0, 0])
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Equiv.swap (0, 0) (1, 0))) := by
  rintro ⟨⟨h, -, -⟩, -⟩
  have h' := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (0, 0) 1)) (0, 1)
  simp [shift, levelMap_single, Fin.sum_univ_two,
    Equiv.swap_apply_of_ne_of_ne (show ((0, 1) : Fin 2 × ℕ) ≠ (0, 0) by decide)
      (show ((0, 1) : Fin 2 × ℕ) ≠ (1, 0) by decide)] at h'

/-- The square of a homotopy involution is homotopic to the identity over `F[U]`, not over `F`
alone: the square of this `ι` is the identity on the homology, but it moves a generator by one that
is not a multiple of `U`. -/
theorem not_isHomotopyInvolution_of_square :
    ¬IsHomotopyInvolution (shift 4)
      (levelMap !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] 1)
      (LevelModel.levelDegree ![0, 0, 0, 1])
      (levelMap !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1] 0) := by
  rintro ⟨-, H, hU, -, h⟩
  have hl (t : Matrix (Fin 4) (Fin 4) (ZMod 2)) (v) : levelMap t 1 v (2, 0) = 0 := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | single p r => simp [levelMap]
  have h' := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (0, 0) 1)) (2, 0)
  have hd : levelMap !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] 1
      (Finsupp.single (0, 0) 1) = shift 4 (Finsupp.single (3, 0) 1) := by
    simp [shift, levelMap_single, Fin.sum_univ_four]
  have hH := LinearMap.congr_fun hU (Finsupp.single (3, 0) 1)
  simp only [Module.End.mul_apply] at hH
  rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.mul_apply _ H, Module.End.mul_apply H,
    hd, hH, Finsupp.add_apply, Finsupp.add_apply, hl, shift, hl, levelMap_mul] at h'
  simp [levelMap_single, Fin.sum_univ_four] at h'

/-! ### The minus complex of a diagram -/

/-- The degree of a pair: one level up is two degrees up, one generator degree up is one. -/
theorem levelDegree_values {G : Type*} {L : Set ℤ} (M : G → ℤ) (x y : G) (i j : L)
    (hy : M y = M x + 1) (hj : (j : ℤ) = (i : ℤ) + 1) :
    HeegaardFloer.levelDegree M (x, j) = HeegaardFloer.levelDegree M (x, i) + 2 ∧
      HeegaardFloer.levelDegree M (y, i) = HeegaardFloer.levelDegree M (x, i) + 1 := by
  constructor <;> simp only [HeegaardFloer.levelDegree] <;> omega

/-- `U` on the pairs of a generator and a negative level is injective, and no generator with the
level `-1` is in its image. -/
theorem lowerLevel_minus {G : Type*} :
    Function.Injective (lowerLevel (ZMod 2) G Flavour.minus.levels) ∧
      (Nonempty G → ¬Function.Surjective (lowerLevel (ZMod 2) G Flavour.minus.levels)) := by
  have hm (i : Flavour.minus.levels) : (i : ℤ) - 1 ∈ Flavour.minus.levels := by
    have hi : (i : ℤ) < 0 := i.2
    show (i : ℤ) - 1 < 0
    omega
  let f (p : G × Flavour.minus.levels) : G × Flavour.minus.levels := (p.1, ⟨p.2 - 1, hm p.2⟩)
  have hf : Function.Injective f := fun p q h => by
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq, sub_left_inj] at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  have h : lowerLevel (ZMod 2) G Flavour.minus.levels = Finsupp.lmapDomain (ZMod 2) (ZMod 2) f :=
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp [lowerLevel, hm, f])
  refine ⟨h ▸ Finsupp.mapDomain_injective hf, fun ⟨x⟩ hs => ?_⟩
  let p : G × Flavour.minus.levels := (x, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)
  obtain ⟨v, hv⟩ := hs (Finsupp.single p 1)
  have hp : p ∉ Set.range f := by
    rintro ⟨q, hq⟩
    have hq' : (q.2 : ℤ) - 1 = -1 := congrArg (fun r => (r.2 : ℤ)) hq
    have hi : (q.2 : ℤ) < 0 := q.2.2
    omega
  have h0 := DFunLike.congr_fun hv p
  rw [h, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ hp] at h0
  simp at h0

/-- `U` on the pairs of a generator and a negative level has degree `-2`. -/
theorem isHomogeneous_lowerLevel {G : Type*} (M : G → ℤ) :
    KnotFloer.IsHomogeneous (HeegaardFloer.levelDegree M) (HeegaardFloer.levelDegree M) (-2)
      (lowerLevel (ZMod 2) G Flavour.minus.levels) := by
  rintro ⟨x, i⟩ q hq
  have h : (i : ℤ) - 1 ∈ Flavour.minus.levels := by
    have hi : (i : ℤ) < 0 := i.2
    show (i : ℤ) - 1 < 0
    omega
  simp only [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_pos h] at hq
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
  subst hq
  simp only [HeegaardFloer.levelDegree]
  omega

section Diagram

open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
  (s : Manifold.VectorFieldClass (𝓡 3) Y)

/-- The graded pieces of the homology of the minus flavour are taken in these degrees when the
grading has no indeterminacy. -/
theorem homologyDegree_eq (hd : D.gradingIndeterminacy (D.spinGenerators s) = 0)
    (J : D.StructurePath)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M}) (k : ℤ) :
    D.homologyDegree J .minus (D.spinGenerators s) M k =
      homologyPiece (lowerLevel (ZMod 2) (D.spinGenerators s) Flavour.minus.levels)
        (levelDifferential (fun x y : D.spinGenerators s =>
          levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.minus.levels)
        (HeegaardFloer.levelDegree fun x : D.spinGenerators s => M.1 x) k := by
  have h : HeegaardFloer.levelResidue (L := Flavour.minus.levels) 0
      (fun x : D.spinGenerators s => M.1 x) =
      HeegaardFloer.levelDegree fun x : D.spinGenerators s => M.1 x :=
    funext fun p => Int.emod_zero _
  rw [AnalyticDiagram.homologyDegree, hd, Nat.cast_zero, Int.emod_zero, h]

/-- An admissible diagram and a generic path with a relative grading without indeterminacy give
the complex: `U` has degree `-2`, and what holds of every graded based module holds of it. -/
theorem holdsForMinusComplex_lowers (ha : D.IsAdmissibleFor .minus s)
    (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0)
    (h : D.HoldsForGenericPath fun _ => ∃ M, D.IsRelativeGrading (D.spinGenerators s) M) :
    D.HoldsForMinusComplex s fun U _ gr =>
      KnotFloer.IsHomogeneous gr gr (-2) U := by
  obtain ⟨W, hW, hc, G, hG, hd, hP⟩ := h
  refine ⟨ha, W, hW, hc, G, hG, hd, fun J hJ => ⟨hP J hJ, fun M _ => ?_⟩⟩
  have h' : ∀ p, HeegaardFloer.levelResidue (L := Flavour.minus.levels)
      (D.gradingIndeterminacy (D.spinGenerators s)) (fun x : D.spinGenerators s => M x) p =
      HeegaardFloer.levelDegree (fun x : D.spinGenerators s => M x) p := fun p => by
    rw [HeegaardFloer.levelResidue, h0]
    exact Int.emod_zero _
  rw [funext h']
  exact isHomogeneous_lowerLevel _

/-- A diagram that is not strongly admissible for `s` has no such complex. -/
theorem not_holdsForMinusComplex_of_not_isAdmissibleFor (h : ¬ D.IsAdmissibleFor .minus s)
    (P : ∀ {B : Type}, Module.End (ZMod 2) (B →₀ ZMod 2) →
      Module.End (ZMod 2) (B →₀ ZMod 2) → (B → ℤ) → Prop) : ¬ D.HoldsForMinusComplex s P :=
  fun h' => h h'.1

/-- What never holds holds of no minus complex. -/
theorem not_holdsForMinusComplex_false :
    ¬D.HoldsForMinusComplex s fun _ _ _ => False := by
  intro h
  obtain ⟨J, -, ⟨M, hM⟩, hP⟩ := AnalyticDiagramSanity.exists_of_holdsForGenericPath D h.2
  exact hP M hM

end Diagram

section Sphere

open scoped Manifold ContDiff Real
open AnalyticDiagramSanity AngleTorus TorusSphereMaps

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)
  (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- Example: on the standard diagram of the three-sphere, with any class, every grading of the one
generator is relative, the differential vanishes and the identity is a homotopy involution. -/
theorem holdsForMinusComplex_sphere :
    (cliffordDiagram hι).HoldsForMinusComplex s fun U δ gr =>
      δ = 0 ∧ IsHomotopyInvolution U δ gr 1 := by
  refine ⟨InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
    (periodicDomain_eq_zero_cliffordDiagram hι) .minus,
    AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ => ⟨⟨0, ?_⟩, ?_⟩⟩
  · intro x _ y _ φ μ n hμ hn
    obtain ⟨h₁, h₂⟩ : μ = 0 ∧ n = 0 := by
      suffices ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
          a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
          x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b →
          ∀ φ : WhitneyClass (torus a) (torus b) x y,
            (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 0) ∧
              ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b
                (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) φ n → n = 0 from
        ⟨(this _ _ _ _ range_lowerCircle range_upperCircle x.2 y.2 φ).1 μ hμ,
          (this _ _ _ _ range_lowerCircle range_upperCircle x.2 y.2 φ).2 n hn⟩
      rintro _ _ x y rfl rfl hx hy φ
      refine ⟨fun μ => (TorusModel.isMaslovIndex_iff hx hy φ μ).1, fun n =>
        LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus ⟨fun e => ?_, fun e => ?_⟩⟩
      · have := congrArg (fun u : Circle => (u : ℂ).re)
          (show Circle.exp (-(π / 2)) = Circle.exp π from e)
        simp [Circle.coe_exp] at this
      · have := congrArg (fun u : Circle => (u : ℂ).re) (show (1 : Circle) = Circle.exp π from e)
        simp [Circle.coe_exp] at this
        norm_num at this
    show (0 : ℤ) - 0 ≡ μ - 2 * n [ZMOD _]
    simp [h₁, h₂]
  · intro M _
    have hδ : levelDifferential (fun x y : (cliffordDiagram hι).spinGenerators s =>
        levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
          (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
          (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct))
        Flavour.minus.levels = 0 := by
      rw [show (fun x y : (cliffordDiagram hι).spinGenerators s =>
        levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
          (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint J
          (x.1 : (cliffordDiagram hι).SymProduct) (y.1 : (cliffordDiagram hι).SymProduct)) =
          fun _ _ _ => 0 from funext fun x => funext fun y => funext fun n =>
            levelCount_eq_zero hι J x.1 y.1 n]
      exact FlavourSanity.levelDifferential_zero
    refine ⟨hδ, ⟨by simp, by simp, fun p q hq => ?_⟩, 0, by simp, fun p => by simp, ?_⟩
    · rw [Module.End.one_apply, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
      simp [hq]
    · ext v w
      simp [CharTwo.add_self_eq_zero]

end Sphere

section GenusZero

open scoped Manifold ContDiff Real
open AnalyticDiagramSanity InvarianceSanity

/-- In dimension zero a boundary angle does not turn. -/
theorem boundaryAngle_genusZero {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] {d : ℕ} [IsEmpty (Fin d)] [ChartedSpace (Fin d → ℂ) X]
    {q : (Fin d → S) → X} {c : Fin d → Set S}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} (h : HeegaardFloer.IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) (ht : t₀ ≤ t₁) :
    ϑ t₁ = ϑ t₀ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  have hmem : Set.MapsTo ϑ (Set.Icc t₀ t₁) (Set.range fun n : ℤ => (n : ℝ) * (2 * π)) := by
    intro t htt
    obtain ⟨-, -, hdet, -, he⟩ := hD t htt
    rw [Matrix.det_isEmpty] at hdet
    rw [hdet] at he
    have he' : Complex.exp (ϑ t * Complex.I) = 1 := by simpa using he.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he'
    exact ⟨n, by simpa using (congrArg Complex.im hn).symm⟩
  exact ((Set.countable_range _).isTotallyDisconnected _ hmem.image_subset
    (isPreconnected_Icc.image ϑ hc)) (Set.mem_image_of_mem ϑ (Set.right_mem_Icc.2 ht))
    (Set.mem_image_of_mem ϑ (Set.left_mem_Icc.2 ht))

/-- The diagram of genus zero has exact gradings. -/
theorem exact_genusZero (G : Set SphereDiagram.analyticDiagram.Generator)
    (M : SphereDiagram.analyticDiagram.Generator → ℤ) :
    SphereDiagram.analyticDiagram.gradingIndeterminacy G = 0 ∧
      SphereDiagram.analyticDiagram.IsRelativeGrading G M := by
  refine RelativeGradingSanity.isRelativeGradingModel_iff_exact.1 ?_
  intro x _ y _ φ μ n hμ hn
  obtain ⟨v, hv, -, Z, ε, hZ, hZ', rfl⟩ := hn
  obtain ⟨w, hw, -, Ψ, a, b, Θx, Θy, -, ha, hb, hx, hy, hμ⟩ := hμ
  haveI : IsEmpty (Fin (SphereDiagram.analyticDiagram.genus + 1 - 1)) := Fin.isEmpty
  obtain ⟨_, _, _, -, -, hΘx⟩ := hx
  obtain ⟨_, _, _, -, -, hΘy⟩ := hy
  rw [Fintype.sum_empty] at hΘx hΘy
  have hZ0 : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨p, -, k, -⟩ := (hZ z (by simpa using (hZ' z hz).1.le)).2 hz
    exact Fin.elim0 k
  rw [boundaryAngle_genusZero ha (by linarith [Real.pi_pos]),
    boundaryAngle_genusZero hb (by linarith [Real.pi_pos])] at hμ
  have hμ0 : μ = 0 := by
    have hsum : 2 * π * (μ : ℝ) = 0 := by rw [hμ, hΘx, hΘy]; simp
    simpa [Real.pi_ne_zero] using hsum
  have hxy : x = y := Subtype.ext ((SphereDiagram.subsingleton_symmetricProduct _).elim _ _)
  simp [hxy, hμ0, hZ0]

/-- Every grading of the one generator of the diagram of genus zero is a relative grading. -/
theorem isRelativeGrading_genusZero (G : Set SphereDiagram.analyticDiagram.Generator)
    (M : SphereDiagram.analyticDiagram.Generator → ℤ) :
    SphereDiagram.analyticDiagram.IsRelativeGrading G M :=
  (exact_genusZero G M).2

/-- Value: the diagram of genus zero has no indeterminacy. -/
theorem gradingIndeterminacy_genusZero (G : Set SphereDiagram.analyticDiagram.Generator) :
    SphereDiagram.analyticDiagram.gradingIndeterminacy G = 0 :=
  (exact_genusZero G fun _ => 0).1

/-- The diagram of genus zero has no periodic domain but zero. -/
theorem isAdmissibleFor_genusZero (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    SphereDiagram.analyticDiagram.IsAdmissibleFor f s := by
  refine isAdmissibleFor_of_eq_zero _ s (fun φ hφ y hy => ?_) f
  obtain ⟨hc, hb, -⟩ := hφ
  have hsc := SphereDiagram.analyticDiagram.isDiagram.complexStructure
  obtain ⟨p, rfl⟩ : y ∈ Set.range SphereDiagram.analyticDiagram.inclusion :=
    hsc.range_eq ▸ hy.1
  let ι := SphereDiagram.analyticDiagram.inclusion
  have hp : IsPreconnected (Set.range ι) := by
    haveI : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
      inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
    exact isPreconnected_range hsc.isEmbedding.continuous
  have hsub : Set.range ι ⊆ (SphereDiagram.analyticDiagram.lowerBody ∩
      SphereDiagram.analyticDiagram.upperBody) \
      ((Manifold3.circleSet fun i => ι ∘ SphereDiagram.analyticDiagram.lower i) ∪
        Manifold3.circleSet fun i => ι ∘ SphereDiagram.analyticDiagram.upper i) := by
    rintro q hq
    refine ⟨hsc.range_eq ▸ hq, ?_⟩
    rintro (h | h) <;> obtain ⟨k, -⟩ := Set.mem_iUnion.1 h <;> exact k.elim0
  have hmem := hp.subset_connectedComponentIn ⟨p, rfl⟩ hsub
    ⟨SphereDiagram.analyticDiagram.basepoint, rfl⟩
  rw [← hc _ hy _ hmem, hb _ rfl]

/-- Example: on the diagram of genus zero of the sphere, in the class of its generator, some
generator with a level has as image under `U` one two degrees below it. -/
theorem holdsForMinusComplex_genusZero :
    SphereDiagram.analyticDiagram.HoldsForMinusComplex
      (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
      fun {B} U _ gr => ∃ b b' : B,
        U (Finsupp.single b 1) = Finsupp.single b' 1 ∧ gr b' = gr b - 2 := by
  refine ⟨isAdmissibleFor_genusZero _ _, holdsForGenericPath_of_forall _ fun J _ =>
    ⟨⟨0, isRelativeGrading_genusZero _ _⟩, fun M _ => ?_⟩⟩
  obtain ⟨⟨u⟩, hu⟩ := spinGenerators_sphereDiagram
  let x : SphereDiagram.analyticDiagram.spinGenerators
      (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single) :=
    ⟨u.default, hu.ge (Set.mem_univ _)⟩
  have h₁ : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  have h₂ : (-2 : ℤ) ∈ Flavour.minus.levels := show (-2 : ℤ) < 0 by norm_num
  have h0 : SphereDiagram.analyticDiagram.gradingIndeterminacy
      (SphereDiagram.analyticDiagram.spinGenerators
        (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)) = 0 :=
    gradingIndeterminacy_genusZero _
  refine ⟨(x, ⟨-1, h₁⟩), (x, ⟨-2, h₂⟩), ?_,
    by simp [HeegaardFloer.levelResidue, HeegaardFloer.levelDegree, h0]; ring⟩
  simp only [lowerLevel, Finsupp.linearCombination_single, one_smul]
  exact dif_pos h₂

/-- On the diagram of genus zero `U` is injective but not surjective, as on the negative levels and
for no other flavour. -/
theorem holdsForMinusComplex_genusZero_levels :
    SphereDiagram.analyticDiagram.HoldsForMinusComplex
      (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
      fun U _ _ => Function.Injective U ∧ ¬Function.Surjective U := by
  obtain ⟨⟨u⟩, hu⟩ := spinGenerators_sphereDiagram
  exact ⟨isAdmissibleFor_genusZero _ _, holdsForGenericPath_of_forall _ fun J _ =>
    ⟨⟨0, isRelativeGrading_genusZero _ _⟩, fun M _ =>
      ⟨lowerLevel_minus.1, lowerLevel_minus.2 ⟨⟨u.default, hu.ge (Set.mem_univ _)⟩⟩⟩⟩⟩

end GenusZero

/-! ### The correction term of a manifold -/

section Manifold

open FloerAnalysis FloerAnalysis.CorrectionTermSanity FloerAnalysis.GradedTower
open scoped Manifold ContDiff

/-- With one generator and nothing counted the correction term of the minus complex, its degrees
raised by two, is the degree of the generator. -/
theorem isCorrectionTerm_minus_iff_of_zero {G : Type} [Unique G] {c : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, c x y n = 0) (M : G → ℤ) (a d : ℚ) :
    HeegaardFloer.IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (HeegaardFloer.levelDegree M) (a + 2) d ↔
      d = M default + a := by
  have H : IsGradedBy c M := ⟨fun x y n _ => hc x y n, fun x y n hn => absurd (hc x y n) hn⟩
  obtain rfl : c = fun _ _ _ => 0 := funext fun x => funext fun y => funext (hc x y)
  have hf : ∀ w : G →₀ ZMod 2,
      foldedDifferential (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) w = 0 := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => rw [map_add, hv, hv', add_zero]
    | single x r => ext; simp [foldedDifferential_single_apply]
  obtain ⟨e⟩ := nonempty_infinity_equiv_laurent H (p := M default) (v := Finsupp.single default 1)
    (Finsupp.single_mem_supported _ _ (by simp)) (hf _)
    (fun r ⟨u, hu⟩ => by simpa [hf] using hu.symm)
    fun w _ => ⟨w default, 0, by
      rw [map_zero]
      exact Finsupp.ext fun x => by simp [Unique.eq_default x]⟩
  rw [FloerTheory.CorrectionTerm.isCorrectionTerm_minus_iff H (fun v => by
    rw [FlavourSanity.levelDifferential_zero]; rfl) e]
  exact InfinityImageSanity.isTowerBottom_iff_of_zero (fun _ _ _ => rfl) M a d

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ}

/-- The correction term `d(Y, t)` of a rational homology sphere, `FloerAnalysis.IsCorrectionTerm`,
is the correction term of its minus complex.  Let the diagram `D` have one generator `x` in the
structure `t`, and let nothing be counted on it, as on the standard diagrams of the lens spaces.
Then `d` is `d(Y, t)` exactly when in every absolute grading it is the correction term of `CF⁻`, with
the degrees raised by two. -/
theorem isCorrectionTerm_manifold_iff (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) {x : D.Generator}
    (hx : ∀ y, y ∈ D.spinGenerators t ↔ y = x) (J : D.StructurePath) :
    FloerAnalysis.IsCorrectionTerm o t d ↔ ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      HeegaardFloer.IsCorrectionTerm
        (lowerLevel (ZMod 2) (D.spinGenerators t) Flavour.minus.levels)
        (levelDifferential (fun y z : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (y.1 : D.SymProduct)
          (z.1 : D.SymProduct)) Flavour.minus.levels)
        (HeegaardFloer.levelDegree fun _ => 0) (deg D x + 2) d := by
  let _ : Unique (D.spinGenerators t) :=
    ⟨⟨⟨x, (hx x).2 rfl⟩⟩, fun y => Subtype.ext ((hx y).1 y.2)⟩
  have key (deg : DegreeFamily) := isCorrectionTerm_minus_iff_of_zero
    (c := fun y z : D.spinGenerators t => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (y.1 : D.SymProduct)
      (z.1 : D.SymProduct)) (fun y z n => by
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero J (h0.2 y.1 z.1) _) (fun _ => 0) (deg D x) d
  simp only [Int.cast_zero, zero_add] at key
  refine ⟨fun h deg hdeg => (key deg).2 ?_, fun h =>
    isCorrectionTerm_of_generator hY hD h0 hx hdeg fun deg hdeg => ((key deg).1 (h deg hdeg)).symm⟩
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := isLeast_of_isCorrectionTerm h hdeg hD h0
  rw [(hx y).1 hy]

end Manifold

end HeegaardFloer.InvolutiveSanity
