import Canon.DerivedGeometry.DG.TorAmplitude
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.PolynomialForms
import Canon.Lemmas.DerivedGeometry.DGModule.TorAmplitude
import Mathlib.Data.ZMod.Basic

/-!
# Tests of Tor amplitude

A free module on generators of degrees in `[a, b]` has amplitude `[a, b]`, and amplitude in an
interval gives it in every larger one; the unit of the integers has no amplitude missing zero, above
or below.
The two-term complex `ℤ → ℤ` of multiplication by two has homology `ℤ/2` in degree zero only and
amplitude `[0, 1]`, not `[0, 0]`: the base change to `ℤ/2` has homology in degree one.

Over a connective algebra amplitude is the usual condition, on the tensor products with all dg
modules in degree zero.  It does not change under quasi-isomorphisms, and in the triangle of a map
two of the amplitudes give the third.
-/

namespace DerivedGeometry.TorAmplitudeSanity

open CategoryTheory

universe u v

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- Free modules on generators of degrees in `[a, b]` have amplitude `[a, b]`. -/
theorem free {ι : Type u} (degree : ι → ℤ) {a b : ℤ} (h : ∀ i, a ≤ degree i ∧ degree i ≤ b) :
    (SemifreeModule.free R.obj degree).HasTorAmplitude a b := by
  intro B φ hB n hn (x : ι →₀ B.obj.carrier) ⟨hx, _⟩
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero]
  refine (Finsupp.ext fun i => ?_ : (0 : ι →₀ B.obj.carrier) = x)
  have hi : x i ∈ B.obj.deg (n - degree i) := hx i
  rw [hB _ (by have := h i; simp only [Set.mem_Icc] at hn; omega), Submodule.mem_bot] at hi
  exact hi.symm

/-- Amplitude in an interval gives amplitude in every larger one. -/
theorem mono {M : SemifreeModule R.obj} {a b a' b' : ℤ} (h : M.HasTorAmplitude a b) (ha : a' ≤ a)
    (hb : b ≤ b') : M.HasTorAmplitude a' b' :=
  fun B φ hB n hn => h B φ hB n fun h' => hn ⟨ha.trans h'.1, h'.2.trans hb⟩

/-- The forms on the point are concentrated in degree zero. -/
theorem deg_forms_point (K : Type u) [CommRing K] {n : ℤ} (hn : n ≠ 0) :
    (PolynomialForm.dgAlgebra K 0).obj.deg n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rcases PolynomialForm.mem_deg_iff.mp hx with rfl | ⟨i, rfl, hi⟩
  · exact Submodule.zero_mem _
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h : (⋀[MvPolynomial (Fin 0) K]^(j + 1) (Fin 0 → MvPolynomial (Fin 0) K)) = ⊥ := by
      have h0 : LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 0) K)
          (M := Fin 0 → MvPolynomial (Fin 0) K)) = ⊥ := by
        rw [LinearMap.range_eq_bot]
        exact Subsingleton.elim _ _
      show LinearMap.range _ ^ (j + 1) = ⊥
      rw [h0, pow_succ, Submodule.mul_bot]
    have hi' : x ∈ (⋀[MvPolynomial (Fin 0) K]^(j + 1) (Fin 0 → MvPolynomial (Fin 0) K)) := hi
    rw [h] at hi'
    have hx0 : (x : PolynomialForm K 0) = 0 :=
      (Submodule.mem_bot (MvPolynomial (Fin 0) K) (M := PolynomialForm K 0)).mp hi'
    exact (Submodule.mem_bot _).mpr hx0

/-- The unit of the ring of integers has homology in degree zero, so it has no amplitude that
misses zero, whether the interval lies above zero or below it. -/
theorem unit_not_hasTorAmplitude {a b : ℤ} (hab : (0 : ℤ) ∉ Set.Icc a b) :
    ¬ (SemifreeModule.unit (PolynomialForm.dgAlgebra.{0} ℤ 0).obj).HasTorAmplitude a b := by
  intro h
  let A := PolynomialForm.dgAlgebra.{0} ℤ 0
  let M := (SemifreeModule.unit A.obj).baseChange (𝟙 A : A ⟶ A).hom
  have hd1 : A.obj.d 1 = 0 := by
    have := A.obj.d_mul (1 : A.obj.carrier) (SetLike.one_mem_graded A.obj.deg)
    simpa using this
  let x : PUnit.{1} →₀ A.obj.carrier := Finsupp.single PUnit.unit 1
  have hx : x ∈ M.degSubgroup 0 := fun i => by
    show x i ∈ A.obj.deg (0 - 0)
    obtain rfl : i = PUnit.unit := rfl
    rw [sub_zero]
    show (Finsupp.single PUnit.unit (1 : A.obj.carrier)) PUnit.unit ∈ _
    rw [Finsupp.single_eq_same]
    exact SetLike.one_mem_graded _
  have hdx : SemifreeModule.extendD A.obj M.differential x = 0 := by
    have hδ : M.differential = fun _ => 0 := funext fun i =>
      Finsupp.mapRange_zero (hf := map_zero _)
    rw [hδ]
    show SemifreeModule.extendD A.obj (ι := PUnit.{1}) (fun _ => 0)
      (Finsupp.single PUnit.unit 1) = 0
    rw [SemifreeModule.extendD_single, hd1, Finsupp.single_zero, smul_zero, add_zero]
  obtain ⟨(y : PUnit.{1} →₀ A.obj.carrier), hy, hdy⟩ :=
    h A (𝟙 A) (fun n hn => deg_forms_point ℤ hn) 0 hab
      (show x ∈ M.toDGModule.cycles 0 from ⟨hx, hdx⟩)
  have hy0 : y = 0 := Finsupp.ext fun i => by
    have hi : y i ∈ A.obj.deg (0 + 1 - 0) := hy i
    rw [deg_forms_point ℤ (by simp)] at hi
    exact (Submodule.mem_bot _).mp hi
  subst hy0
  have h0 : (0 : PUnit.{1} →₀ A.obj.carrier) = x := by
    refine Eq.trans ?_ hdy
    exact (map_zero _).symm
  have h1 : (0 : PolynomialForm ℤ 0) = 1 := by
    have := DFunLike.congr_fun h0 PUnit.unit
    rw [Finsupp.single_eq_same] at this
    exact this
  have h2 := congrArg (ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 0) ℤ)
    (M := Fin 0 → MvPolynomial (Fin 0) ℤ)) h1
  simp at h2

/-- The unit of the ring of integers is not of amplitude `[1, 1]`. -/
theorem unit_not_shifted :
    ¬ (SemifreeModule.unit (PolynomialForm.dgAlgebra.{0} ℤ 0).obj).HasTorAmplitude 1 1 :=
  unit_not_hasTorAmplitude (by simp)

/-- The unit of the ring of integers is not of amplitude `[-1, -1]`, so the upper bound counts. -/
theorem unit_not_below :
    ¬ (SemifreeModule.unit (PolynomialForm.dgAlgebra.{0} ℤ 0).obj).HasTorAmplitude (-1) (-1) :=
  unit_not_hasTorAmplitude (by simp)

/-- A semifree module on generators of degrees in `[a, b]` has amplitude `[a, b]`, whatever its
differential. -/
theorem of_degree {M : SemifreeModule R.obj} {a b : ℤ}
    (h : ∀ i, a ≤ M.degree i ∧ M.degree i ≤ b) : M.HasTorAmplitude a b := by
  intro B φ hB n hn (x : M.basis →₀ B.obj.carrier) ⟨hx, _⟩
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero]
  refine (Finsupp.ext fun i => ?_ : (0 : M.basis →₀ B.obj.carrier) = x)
  have hi : x i ∈ B.obj.deg (n - M.degree i) := hx i
  rw [hB _ (by have := h i; simp only [Set.mem_Icc] at hn; omega), Submodule.mem_bot] at hi
  exact hi.symm

/-- The degrees of the two generators of the complex `ℤ → ℤ` of multiplication by two. -/
def twoDegree (i : Bool) : ℤ := if i then 1 else 0

/-- The differential of the complex `ℤ → ℤ` of multiplication by two. -/
noncomputable def twoDifferential (i : Bool) :
    Bool →₀ (CommDGAlgCat.ofAlgebra ℤ ℤ).obj.carrier :=
  if i then Finsupp.single false (2 : ℤ) else 0

/-- The complex `ℤ → ℤ` of multiplication by two, in degrees one and zero, as a semifree module. -/
noncomputable def timesTwo : SemifreeModule (CommDGAlgCat.ofAlgebra ℤ ℤ).obj where
  basis := Bool
  degree := twoDegree
  rank i := if i then 1 else 0
  differential := twoDifferential
  differential_mem i j := by
    cases i <;> cases j <;>
      simp [twoDifferential, twoDegree, CommDGAlgCat.degreeZeroDeg]
  rank_lt i j h := by
    cases i <;> cases j <;> simp [twoDifferential] at h ⊢
  differential_sq i := by
    cases i
    · simp [twoDifferential]
    · refine (SemifreeModule.extendD_single twoDifferential false (2 : ℤ)).trans ?_
      simp [twoDifferential]

/-- Multiplication by two has amplitude `[0, 1]`. -/
theorem timesTwo_hasTorAmplitude : timesTwo.HasTorAmplitude 0 1 :=
  of_degree fun i => by cases i <;> simp [timesTwo, twoDegree]

/-- Reduction modulo two, as a map of discrete algebras. -/
noncomputable def modTwo : CommDGAlgCat.ofAlgebra ℤ ℤ ⟶ CommDGAlgCat.ofAlgebra ℤ (ZMod 2) :=
  ObjectProperty.homMk
    { toAlgHom := Algebra.ofId ℤ (ZMod 2)
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn; exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]; exact zero_mem _
      map_d := fun x => map_zero _ }

/-- Multiplication by two is injective, but it is not of amplitude `[0, 0]`: amplitude is tested
after base change, and modulo two the generator of degree one is a cycle. -/
theorem timesTwo_not_hasTorAmplitude : ¬ timesTwo.HasTorAmplitude 0 0 := by
  intro h
  let M := timesTwo.baseChange modTwo.hom
  let x : Bool →₀ ZMod 2 := Finsupp.single true 1
  have hx : x ∈ M.degSubgroup 1 := fun i => by
    cases i
    · show (Finsupp.single true (1 : ZMod 2)) false ∈ _
      simp
    · show (Finsupp.single true (1 : ZMod 2)) true ∈
        CommDGAlgCat.degreeZeroDeg ℤ (ZMod 2) (1 - twoDegree true)
      simp [twoDegree, CommDGAlgCat.degreeZeroDeg]
  have hd : M.differential = fun _ => 0 := funext fun i => by
    show (twoDifferential i).mapRange modTwo.hom.toAlgHom (map_zero _) = 0
    cases i
    · simp [twoDifferential]
    · show (Finsupp.single false (2 : ℤ)).mapRange _ _ = 0
      rw [Finsupp.mapRange_single, Finsupp.single_eq_zero]
      show ((2 : ℤ) : ZMod 2) = 0
      decide
  have hdx : SemifreeModule.extendD _ M.differential x = 0 := by
    rw [hd]
    show SemifreeModule.extendD (CommDGAlgCat.ofAlgebra ℤ (ZMod 2)).obj (ι := Bool) (fun _ => 0)
      (Finsupp.single true 1) = 0
    rw [SemifreeModule.extendD_single]
    simp
  obtain ⟨(y : Bool →₀ ZMod 2), hy, hdy⟩ := h (CommDGAlgCat.ofAlgebra ℤ (ZMod 2)) modTwo
    (fun n hn => by simp [CommDGAlgCat.degreeZeroDeg, hn]) 1 (by simp)
    (show x ∈ M.toDGModule.cycles 1 from ⟨hx, hdx⟩)
  have hy0 : y = 0 := Finsupp.ext fun i => by
    have hi : y i ∈ CommDGAlgCat.degreeZeroDeg ℤ (ZMod 2) (1 + 1 - twoDegree i) := hy i
    exact CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (by cases i <;> simp [twoDegree]) hi
  subst hy0
  have h0 : (0 : Bool →₀ ZMod 2) = x := (map_zero M.toDGModule.d).symm.trans hdy
  have := DFunLike.congr_fun h0 true
  simp [x] at this

/-- Over a connective algebra amplitude in `[a, b]` is the usual condition on modules: the tensor
product with every dg module in degree zero has homology in degrees from `a` to `b` only. -/
theorem iff_discrete_modules {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0) (M : SemifreeModule R.obj) (a b : ℤ) :
    M.HasTorAmplitude a b ↔ ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) →
      ∀ n ∉ Set.Icc a b, (N.tensorSemifree M).HomologyVanishes n :=
  SemifreeModule.hasTorAmplitude_iff_discrete hR M a b

/-- Quasi-isomorphic semifree modules have the same amplitude. -/
theorem iff_of_quasiIso {M N : SemifreeModule R.obj} (f : M.toDGModule ⟶ N.toDGModule)
    (hf : DGModule.quasiIsomorphisms R.obj f) (a b : ℤ) :
    M.HasTorAmplitude a b ↔ N.HasTorAmplitude a b :=
  SemifreeModule.hasTorAmplitude_iff_of_quasiIso f hf

/-- Two out of three, for the triangle `M → N → cone f`: any two of the modules bound the amplitude
of the third. -/
theorem two_out_of_three {M N : SemifreeModule R.obj} (f : M.toDGModule ⟶ N.toDGModule) (a b : ℤ) :
    (M.HasTorAmplitude (a - 1) (b - 1) → N.HasTorAmplitude a b →
        (SemifreeModule.cone f).HasTorAmplitude a b) ∧
      (M.HasTorAmplitude a b → (SemifreeModule.cone f).HasTorAmplitude a b →
        N.HasTorAmplitude a b) ∧
      (N.HasTorAmplitude a b → (SemifreeModule.cone f).HasTorAmplitude (a + 1) (b + 1) →
        M.HasTorAmplitude a b) :=
  ⟨SemifreeModule.HasTorAmplitude.cone f, SemifreeModule.HasTorAmplitude.target f,
    SemifreeModule.HasTorAmplitude.source f⟩

end DerivedGeometry.TorAmplitudeSanity
