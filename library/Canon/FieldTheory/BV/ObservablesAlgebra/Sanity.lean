/-
Tests for the algebra of observables of a local L∞ algebra.
-/
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.FieldTheory.BV.ObservablesAlgebra.Witnesses.FieldValue
import Canon.FieldTheory.WeissDescent.Sanity
import Canon.Lemmas.FieldTheory.BV.ObservableAlgebra
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Equivalence
import Canon.Lemmas.FurtherNotions.ClassicalObservables.PointAntifield
import Canon.Lemmas.FurtherNotions.CompletedDescent.LInfinityDescent
import Canon.Lemmas.StatementNotions.ClassicalObservables.Antifield
import Canon.StatementNotions.ClassicalObservablesAlgebra

/-!
# Sanity checks for the algebra of observables of a local L∞ algebra

Every theory has an algebra of observables, unique up to isomorphism, with values in commutative dg
algebras and with descent; it is that of the same theory given by an action.  For a scalar on the
line with a potential the values of the fields at a point lie over the open sets around it, those
at two points multiply, and the differential of the antifield is the equation of motion, so that
functions are taken on the solutions and two potentials have different algebras.
-/

namespace BVTheory.ObservablesAlgebraTests

open TopologicalSpace FurtherNotions.PrefactorizationAlgebra
open scoped Manifold ContDiff

noncomputable section

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- Every theory has an algebra of observables. -/
theorem exists_isObservablesAlgebra (T : LInfinityTheory n M) :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      T.IsObservablesAlgebra F e :=
  let ⟨F, e, h, _⟩ := T.exists_isAlgebraOfElements_observables
  ⟨F, e, h⟩

variable {T : LInfinityTheory n M} {F F' : PrefactorizationAlgebra.{0} ℝ M}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- If the brackets have finite order it is, for the same theory given by an action, the algebra of
the functions on the solutions, with the differential `Q + {I, -}`. -/
theorem isObservablesAlgebra_iff [BorelSpace M] [T.HasFiniteOrder] : T.IsObservablesAlgebra F e ↔
    StatementNotions.IsClassicalObservablesAlgebra
      (FurtherNotions.ClassicalObservables.toClassicalTheory T) F e T.ceDifferential :=
  ⟨fun h => ⟨h, fun _ _ O hO => by
    have := ClassicalTheory.isObservableDifferential_observableDifferential
      (FurtherNotions.ClassicalObservables.toClassicalTheory T) O
    rwa [FurtherNotions.ClassicalObservables.observableDifferential_toClassicalTheory hO] at this⟩,
    fun h => h.toIsAlgebraOfElements⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Two algebras of observables of a theory are isomorphic, compatibly with their identifications,
the differentials, the extensions, the products and the units. -/
theorem exists_iso (h : T.IsObservablesAlgebra F e) (h' : T.IsObservablesAlgebra F' e') :
    ∃ φ : ∀ U p, (F.obj U).X p ≃ₗ[ℝ] (F'.obj U).X p,
      (∀ U p a, e' U p (φ U p a) = e U p a) ∧
      (∀ U p a, φ U (p + 1) ((F.obj U).d p (p + 1) a) = (F'.obj U).d p (p + 1) (φ U p a)) ∧
      (∀ {U W : Opens M} (h : U ≤ W) p a,
        φ W p ((F.extend h).f p a) = (F'.extend h).f p (φ U p a)) ∧
      (∀ {U U' W : Opens M} (hU : U ≤ W) (hU' : U' ≤ W) (h : Disjoint U U') {p q r : ℤ}
        (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj U').X q),
        φ W r (F.mul hU hU' h hr a b) = F'.mul hU hU' h hr (φ U p a) (φ U' q b)) ∧
      φ ⊥ 0 F.one = F'.one :=
  WeissDescentTests.isAlgebraOfElements_iso h h'

/-- Each value is a commutative differential graded algebra, and descent for Weiss covers holds,
with sums completed for the polynomial degree: the functions on the solutions form a factorization
algebra. -/
theorem isFactorizationAlgebra (h : T.IsObservablesAlgebra F e) :
    (∀ U, IsCommDGAlgebraOn ℝ (fun p => Set.range (e U p)) (observableOne T.bundle) observableMul
      T.ceDifferential) ∧
    SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0} := by
  refine ⟨?_, satisfiesCompletedWeissDescent_observables h⟩
  simp_rw [h.range_eq]
  exact T.observables_isCommDGAlgebraOn

end General

/-! ### A scalar on a point -/

section Point

open PointModel StatementNotions.ClassicalObservables

variable {F : PrefactorizationAlgebra.{0} ℝ Pt}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet (bundle ![0, 1])} {q q' : ℝ}

/-- The antifield of a scalar `φ` with the action `q φ² / 2` is an element of degree `-1`, and its
differential is the equation of motion `q φ`. -/
theorem exists_antifield (h : (oneScalar q).IsObservablesAlgebra F e) :
    ∃ a : (F.obj ⊤).X (-1), e ⊤ (-1) a = coord 1 ∧ ∀ w : Kernel (bundle ![0, 1]) 1,
      e ⊤ (-1 + 1) ((F.obj ⊤).d (-1) (-1 + 1) a) 1 w = q * w (origin 1) fun _ => 0 := by
  obtain ⟨a, ha⟩ := (h.range_eq ⊤ (-1)).ge
    (Opens.coe_top (α := Pt) ▸ isClassicalObservable_antifield)
  exact ⟨a, ha, fun w => (congrFun (congrFun ((h.map_d ⊤ (-1) a).trans (congrArg _ ha)) 1) w).trans
    (FurtherNotions.ClassicalObservables.ceDifferential_antifield q w)⟩

/-- Over the empty open set there is no antifield. -/
theorem antifield_notMem_range (h : (oneScalar q).IsObservablesAlgebra F e) :
    coord 1 ∉ Set.range (e ⊥ (-1)) := fun ha =>
  not_isClassicalObservable_antifield (Opens.coe_bot (α := Pt) ▸ (h.range_eq ⊥ (-1)).le ha)

/-- So an algebra of observables for one mass is none for another. -/
theorem mass_eq (h : (oneScalar q).IsObservablesAlgebra F e)
    (h' : (oneScalar q').IsObservablesAlgebra F e) : q = q' := by
  obtain ⟨a, ha, hd⟩ := exists_antifield h
  obtain ⟨b, hb, hd'⟩ := exists_antifield h'
  obtain rfl := h.injective ⊤ (-1) (ha.trans hb.symm)
  simpa using (hd fun _ _ => 1).symm.trans (hd' fun _ _ => 1)

end Point

/-! ### A scalar on the line -/

section Line

open FunctionalTests LInfinityTests FieldValue

variable {c c' : ℕ → ℝ} {h0 : c 0 = 0} {h0' : c' 0 = 0}
  {F : PrefactorizationAlgebra.{0} ℝ (Space 1)}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet (scalarBundle 1)}

/-- The value of the field (`a = 0`) or of the antifield (`a = 1`) at a point is an element over the
open sets that contain the point and over no others, of degree zero or `-1`. -/
theorem fieldValue_mem_range_iff (h : (waveTheory c h0).IsObservablesAlgebra F e) (x : Space 1)
    (a : Fin 2) (U : Opens (Space 1)) (p : ℤ) :
    fieldValue ![0, 1] x a ∈ Set.range (e U p) ↔ x ∈ U ∧ p = -![0, 1] a :=
  (Set.ext_iff.1 (h.range_eq U p) _).trans (isClassicalObservable_fieldValue_iff x a)

/-- The differential of the antifield at `x` is the equation of motion `-φ''(x) + V'(φ(x))`, here by
its Taylor coefficients. -/
theorem exists_antifield_line (h : (waveTheory c h0).IsObservablesAlgebra F e) {U : Opens (Space 1)}
    {x : Space 1} (hx : x ∈ U) :
    ∃ a : (F.obj U).X (-1), e U (-1) a = fieldValue ![0, 1] x 1 ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
        e U (-1 + 1) ((F.obj U).d (-1) (-1 + 1) a) 1 (fun y _ => φ (Models.coord (y 0))) =
          -deriv (deriv φ) (Models.coord x)) ∧
      ∀ m ≠ 1, ∀ w : Kernel (scalarBundle 1) m, IsSmoothKernel w →
        e U (-1 + 1) ((F.obj U).d (-1) (-1 + 1) a) m w =
          c m * w (fun _ => x) fun _ => (0 : Fin 2) := by
  obtain ⟨a, ha⟩ := (fieldValue_mem_range_iff h x 1 U (-1)).2 ⟨hx, rfl⟩
  have hd := (h.map_d U (-1) a).trans (congrArg _ ha)
  exact ⟨a, ha, fun φ hφ => (congrFun (congrFun hd 1) _).trans
    (ceDifferential_antifield_one c h0 x hφ), fun m hm w hw => (congrFun (congrFun hd m) w).trans
      (ceDifferential_antifield c h0 x hm hw)⟩

/-- So an algebra of observables for one potential is none for another. -/
theorem potential_eq (h : (waveTheory c h0).IsObservablesAlgebra F e)
    (h' : (waveTheory c' h0').IsObservablesAlgebra F e) {m : ℕ} (hm : m ≠ 1) : c m = c' m := by
  obtain ⟨a, ha, -, hd⟩ := exists_antifield_line h (U := ⊤) (x := 0) trivial
  obtain ⟨b, hb, -, hd'⟩ := exists_antifield_line h' (U := ⊤) (x := 0) trivial
  obtain rfl := h.injective ⊤ (-1) (ha.trans hb.symm)
  have hw : IsSmoothKernel (E := scalarBundle 1) (k := m) fun _ _ => 1 := contMDiff_const
  simpa using (hd m hm _ hw).symm.trans (hd' m hm _ hw)

/-- Values at points `x` and `y` of disjoint open sets multiply to the function with the Taylor
coefficient that reads an array at `x` and `y`, in both orders; two antifields anticommute. -/
theorem mul_fieldValue (h : (waveTheory c h0).IsObservablesAlgebra F e) {U V W : Opens (Space 1)}
    (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {i j : Fin 2} {p q r : ℤ} (hr : p + q = r)
    {a : (F.obj U).X p} {b : (F.obj V).X q} {x y : Space 1} (ha : e U p a = fieldValue ![0, 1] x i)
    (hb : e V q b = fieldValue ![0, 1] y j) {s : Kernel (scalarBundle 1) 2}
    (hs : IsSmoothKernel s) :
    e W r (F.mul hU hV hd hr a b) 2 s =
      (-1 : ℝ) ^ ((![0, 1] : Fin 2 → ℤ) i * ![0, 1] j) * s ![x, y] ![i, j] + s ![y, x] ![j, i] :=
  (congrFun (congrFun ((h.map_mul hU hV hd hr a b).trans (congrArg₂ observableMul ha hb)) 2)
    s).trans (observableMul_fieldValue x y i j hs)

/-- The observables with smooth first derivative form another algebra: no value at a point is among
them. -/
theorem not_isObservablesAlgebra_smoothObservables
    (h : F.IsAlgebraOfElements e (waveTheory c h0).smoothObservables
      (observableOne (scalarBundle 1)) observableMul (waveTheory c h0).ceDifferential) :
    ¬(waveTheory c h0).IsObservablesAlgebra F e := fun h' => by
  have hx := (fieldValue_mem_range_iff h' 0 0 ⊤ 0).2 ⟨trivial, rfl⟩
  rw [h.range_eq] at hx
  exact ObservablesTests.not_hasSmoothFirstDerivative_evalJet hx.2

end Line

end

end BVTheory.ObservablesAlgebraTests
