import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.HomComplex
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Tests of restriction of scalars

A map of dg algebras is a map of modules into the restricted target, restriction is functorial in
the map of algebras and keeps cycles, boundaries and maps.  Along evaluation at the origin the
ground ring is the skyscraper, which has no maps to the polynomial ring.  Along the unit of the
dual numbers with `dε = 1` the restricted module is an acyclic complex.
-/

namespace DerivedGeometry.RestrictScalarsSanity

universe u v

open CategoryTheory DGModule

variable {k : Type v} [CommRing k] {A B C : DGAlgCat.{u} k}

/-- A map of dg algebras is a closed map of degree zero into the restricted target. -/
theorem hom_mem_homCycles (φ : A ⟶ B) :
    (φ.toAlgHom.toRingHom.toAddMonoidHom :
      (DGModule.self A).carrier →+ (restrictScalars φ (DGModule.self B)).carrier) ∈
      homCycles (DGModule.self A) (restrictScalars φ (DGModule.self B)) 0 := by
  refine ⟨⟨fun {m x} hx => ?_, fun {e a} ha (x : A.carrier) => ?_⟩, AddMonoidHom.ext ?_⟩
  · rw [add_zero]
    exact φ.map_mem hx
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact map_mul φ.toAlgHom a x
  · intro (x : A.carrier)
    show B.d (φ.toAlgHom x) - (((0 : ℤ).negOnePow : ℤˣ) : ℤ) • φ.toAlgHom (A.d x) = (0 : B.carrier)
    rw [φ.map_d, Int.negOnePow_zero, Units.val_one, one_smul, sub_self]

/-- Restriction along the identity is the module itself. -/
theorem id_mem_homCycles (N : DGModule A) :
    (AddMonoidHom.id N.carrier : N.carrier →+ (restrictScalars (𝟙 A) N).carrier) ∈
      homCycles N (restrictScalars (𝟙 A) N) 0 :=
  ⟨⟨fun hx => by rw [add_zero]; exact hx, fun _ x => by
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]; rfl⟩,
    AddMonoidHom.ext fun x => by
      show N.d x - (((0 : ℤ).negOnePow : ℤˣ) : ℤ) • N.d x = (0 : N.carrier)
      rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_self]⟩

/-- Restricting along two maps in turn is restricting along the composite. -/
theorem comp_mem_homCycles (φ : A ⟶ B) (ψ : B ⟶ C) (N : DGModule C) :
    (AddMonoidHom.id N.carrier : (restrictScalars φ (restrictScalars ψ N)).carrier →+
      (restrictScalars (φ ≫ ψ) N).carrier) ∈
      homCycles (restrictScalars φ (restrictScalars ψ N)) (restrictScalars (φ ≫ ψ) N) 0 :=
  ⟨⟨fun hx => by rw [add_zero]; exact hx, fun _ x => by
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]; rfl⟩,
    AddMonoidHom.ext fun x => by
      show N.d x - (((0 : ℤ).negOnePow : ℤˣ) : ℤ) • N.d x = (0 : N.carrier)
      rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_self]⟩

/-- Restriction changes neither cycles nor boundaries, so no homology group. -/
theorem homologyVanishes_iff (φ : A ⟶ B) (N : DGModule B) (n : ℤ) :
    (restrictScalars φ N).HomologyVanishes n ↔ N.HomologyVanishes n :=
  Iff.rfl

/-- Closed maps of every degree restrict to closed maps. -/
theorem homCycles_restrict (φ : A ⟶ B) {M N : DGModule B} {n : ℤ} {f : M.carrier →+ N.carrier}
    (hf : f ∈ homCycles M N n) :
    (f : (restrictScalars φ M).carrier →+ (restrictScalars φ N).carrier) ∈
      homCycles (restrictScalars φ M) (restrictScalars φ N) n :=
  ⟨⟨fun hx => hf.1.1 hx, fun ha x => hf.1.2 (φ.map_mem ha) x⟩, hf.2⟩

/-- Evaluation at the origin of the polynomials in one variable. -/
noncomputable def evalZero :
    CommDGAlgCat.degreeZeroDGAlgCat ℚ (MvPolynomial (Fin 1) ℚ) ⟶
      CommDGAlgCat.degreeZeroDGAlgCat ℚ ℚ where
  toAlgHom := MvPolynomial.aeval fun _ => (0 : ℚ)
  map_mem {n x} hx := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
      exact zero_mem _
  map_d _ := map_zero _

/-- The polynomials in one variable, in degree zero. -/
noncomputable def line : DGAlgCat.{0} ℚ :=
  CommDGAlgCat.degreeZeroDGAlgCat ℚ (MvPolynomial (Fin 1) ℚ)

/-- The variable. -/
noncomputable def varX : line.carrier :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)

/-- The skyscraper at the origin of the line. -/
noncomputable def skyscraper : DGModule line :=
  restrictScalars evalZero (DGModule.self (CommDGAlgCat.degreeZeroDGAlgCat ℚ ℚ))

/-- The variable acts by zero on the skyscraper and not on the polynomials. -/
theorem varX_smul : (∀ x : skyscraper.carrier, varX • x = 0) ∧
    ∃ x : (DGModule.self line).carrier, varX • x ≠ 0 := by
  refine ⟨fun (x : ℚ) => ?_, (1 : MvPolynomial (Fin 1) ℚ), fun h =>
    MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 1) ((mul_one _).symm.trans h)⟩
  show MvPolynomial.aeval (fun _ => (0 : ℚ)) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) * x
    = (0 : ℚ)
  rw [MvPolynomial.aeval_X, zero_mul]

/-- The skyscraper has no maps of degree zero to the free module. -/
theorem skyscraper_gradedHom_eq_zero {f : skyscraper.carrier →+ (DGModule.self line).carrier}
    (hf : f ∈ gradedHom skyscraper (DGModule.self line) 0) : f = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  have h := hf.2 (show varX ∈ line.deg 0 from
    CommDGAlgCat.mem_degreeZeroDeg_zero (k := ℚ) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)) x
  rw [varX_smul.1 x, map_zero, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  exact (mul_eq_zero.1 (show (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) *
    (show MvPolynomial (Fin 1) ℚ from f x) = 0 from h.symm)).resolve_left (MvPolynomial.X_ne_zero _)

/-- The unit of the dual numbers with `dε = 1`. -/
noncomputable def oddUnit : groundDGAlgCat ℚ ⟶ DGExamples.oddDual.obj where
  toAlgHom := Algebra.ofId ℚ _
  map_mem {n x} hx := by
    by_cases hn : n = 0
    · subst hn
      exact ⟨x, rfl⟩
    · rw [eq_zero_of_mem_groundDeg ℚ hn hx, map_zero]
      exact zero_mem _
  map_d x := by
    show algebraMap ℚ _ (0 : ℚ) = DGExamples.oddDifferential (algebraMap ℚ (DualNumber ℚ) x)
    rw [map_zero, DGExamples.oddDifferential_apply, TrivSqZeroExt.algebraMap_eq_inl]
    simp

/-- As a complex of vector spaces the dual numbers have `ε` in degree one with boundary the
generator of degree zero. -/
theorem odd_boundary :
    DGExamples.oddEps ∈ (restrictScalars oddUnit (DGModule.self _)).deg 1 ∧
      (restrictScalars oddUnit (DGModule.self _)).d DGExamples.oddEps =
        (1 : DGExamples.oddDual.obj.carrier) :=
  ⟨DGExamples.oddEps_mem, DGExamples.d_oddEps⟩

/-- So the class of one vanishes in degree zero. -/
theorem odd_homologyVanishes_zero :
    (restrictScalars oddUnit (DGModule.self _)).HomologyVanishes 0 := by
  rintro (x : DGExamples.oddDual.obj.carrier) ⟨hx, -⟩
  obtain ⟨c, rfl⟩ : x ∈ LinearMap.range (Algebra.linearMap ℚ (DualNumber ℚ)) := hx
  refine ⟨c • DGExamples.oddEps, Submodule.smul_mem _ c DGExamples.oddEps_mem, ?_⟩
  show DGExamples.oddDual.obj.d (c • DGExamples.oddEps) = _
  rw [map_smul, DGExamples.d_oddEps]
  exact (Algebra.algebraMap_eq_smul_one c).symm

end DerivedGeometry.RestrictScalarsSanity
