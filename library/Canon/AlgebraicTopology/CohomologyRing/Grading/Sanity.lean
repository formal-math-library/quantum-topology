import Canon.AlgebraicTopology.CohomologyRing.Grading
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.AlgebraicTopology.ProjectiveCupSquare
import Canon.Lemmas.ConfigurationSpace.CircleClass
import Canon.Lemmas.SingularCohomology.SphereTorus
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Tests for the grading of the cohomology ring

The degree `d` part is the image of `H^d`, cup products add degrees, the parts form a direct sum,
and the fundamental class of the circle has degree one alone.  The circle has `ℤ[ι]/(ι²)` with
`ι` of degree one, on a product of two spheres the product of the two classes of degree two is a
non-zero element of degree four, on a projective space the square of the class of degree one
modulo two is non-zero of degree two, and pullback along a map keeps every degree.
-/

namespace AlgebraicTopology.CohomologyRingGradingSanity

universe u w

open DirectSum

open singularCohomologyRing

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- A class of `H^d` has degree `d` in the ring. -/
theorem of_mem (d : ℕ) (a : singularCohomologyB R X R d) :
    DirectSum.of (fun n => singularCohomologyB R X R n) d a ∈ grading R X d :=
  ⟨a, DirectSum.lof_eq_of R ℕ _ d a⟩

/-- An element has degree `d` exactly when its other components vanish. -/
theorem mem_iff (d : ℕ) (x : ⨁ n, singularCohomologyB R X R n) :
    x ∈ grading R X d ↔ ∀ e, e ≠ d → x e = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ e he
    exact DirectSum.of_eq_of_ne d e a he
  · intro h
    refine ⟨x d, ?_⟩
    refine DFinsupp.ext fun e => ?_
    show DirectSum.of (fun n => singularCohomologyB R X R n) d (x d) e = x e
    rcases eq_or_ne e d with rfl | he
    · exact DirectSum.of_eq_same e _
    · rw [DirectSum.of_eq_of_ne d e _ he, h e he]

/-- The unit has degree zero. -/
theorem one_mem_zero : (1 : ⨁ n, singularCohomologyB R X R n) ∈ grading R X 0 :=
  of_mem 0 GradedMonoid.GOne.one

/-- A cup product has the sum of the degrees. -/
theorem mul_mem {p q : ℕ} {x y : ⨁ n, singularCohomologyB R X R n} (hx : x ∈ grading R X p)
    (hy : y ∈ grading R X q) : x * y ∈ grading R X (p + q) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have h := of_mem (R := R) (X := X) (p + q) (GradedMonoid.GMul.mul a b)
  rw [← DirectSum.of_mul_of] at h
  exact h

/-- Different degrees meet in zero. -/
theorem disjoint_of_ne {p q : ℕ} (h : p ≠ q) : Disjoint (grading R X p) (grading R X q) :=
  Submodule.disjoint_def.2 fun x hp hq => DFinsupp.ext fun e => by
    rcases eq_or_ne e p with rfl | he
    · exact (mem_iff q x).1 hq e h
    · exact (mem_iff p x).1 hp e he

/-- The fundamental class of the circle has degree one and not zero. -/
theorem circle_class :
    let u : singularCohomologyB ℤ Circle ℤ 1 := (singularCohomologyOneCircle ℤ ℤ).symm 1
    DirectSum.of (fun n => singularCohomologyB ℤ Circle ℤ n) 1 u ∈ grading ℤ Circle 1 ∧
      DirectSum.of (fun n => singularCohomologyB ℤ Circle ℤ n) 1 u ∉ grading ℤ Circle 0 := by
  refine ⟨of_mem 1 _, fun h => ?_⟩
  have h1 := (mem_iff (R := ℤ) (X := Circle) 0 _).1 h 1 one_ne_zero
  rw [DirectSum.of_eq_same] at h1
  simpa using congrArg (singularCohomologyOneCircle ℤ ℤ) h1

/-- The degree `d` part is a copy of `H^d`: every element of it is a class of `H^d`, for exactly
one class. -/
theorem existsUnique_of_mem (d : ℕ) (x : ⨁ n, singularCohomologyB R X R n)
    (hx : x ∈ grading R X d) :
    ∃! a : singularCohomologyB R X R d,
      DirectSum.of (fun n => singularCohomologyB R X R n) d a = x := by
  refine ⟨x d, DFinsupp.ext fun e => ?_, fun b hb => ?_⟩
  · rcases eq_or_ne e d with rfl | he
    · exact DirectSum.of_eq_same e _
    · exact (DirectSum.of_eq_of_ne d e _ he).trans ((mem_iff d x).1 hx e he).symm
  · rw [← hb, DirectSum.of_eq_same]

/-- The ring is the internal direct sum of its parts: every class is the sum of parts of different
degrees in exactly one way. -/
theorem isInternal_grading : DirectSum.IsInternal (grading R X) :=
  (degreeParts R X).2.1

/-- The parts generate everything. -/
theorem iSup_eq_top : ⨆ d, grading R X d = ⊤ :=
  isInternal_grading.submodule_iSup_eq_top

/-- The parts give Mathlib's notion of a graded algebra. -/
theorem nonempty_gradedAlgebra : Nonempty (GradedAlgebra (grading R X)) :=
  ⟨{ __ := (degreeParts R X).2.2
     __ := isInternal_grading.chooseDecomposition }⟩

/-- In degree zero the ring of the circle is `ℤ` times the unit. -/
theorem circle_degree_zero (x : ⨁ n, singularCohomologyB ℤ Circle ℤ n) :
    x ∈ grading ℤ Circle 0 ↔ ∃ m : ℤ,
      x = DirectSum.of (fun n => singularCohomologyB ℤ Circle ℤ n) 0
        (m • GradedMonoid.GOne.one) := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => hm ▸ of_mem 0 _⟩
  obtain ⟨a, rfl, -⟩ := existsUnique_of_mem 0 x h
  refine ⟨singularCohomologyZeroEquivOfPathConnected ℤ Circle ℤ a, congrArg _ ?_⟩
  refine (singularCohomologyZeroEquivOfPathConnected ℤ Circle ℤ).injective ?_
  refine Eq.symm ((LinearEquiv.map_smul _ _ _).trans ?_)
  show _ • singularCohomologyZeroEquivOfPathConnected ℤ Circle ℤ
    (Submodule.Quotient.mk (constantCocycle ℤ Circle (1 : ℤ))) = _
  rw [singularCohomologyZeroEquivOfPathConnected_mk _ (1 : Circle)]
  exact mul_one _

/-- In degree one it is `ℤ` times the generator, freely. -/
theorem circle_degree_one (x : ⨁ n, singularCohomologyB ℤ Circle ℤ n) :
    x ∈ grading ℤ Circle 1 ↔ ∃! m : ℤ,
      x = DirectSum.of (fun n => singularCohomologyB ℤ Circle ℤ n) 1 (m • circleGenerator ℤ) := by
  refine ⟨fun h => ?_, fun ⟨m, hm, _⟩ => hm ▸ of_mem 1 _⟩
  obtain ⟨a, rfl, -⟩ := existsUnique_of_mem 1 x h
  refine ⟨singularCohomologyOneCircle ℤ ℤ a,
    congrArg _ (smul_circleGenerator ℤ a).symm, fun m hm => ?_⟩
  have h := congrArg (singularCohomologyOneCircle ℤ ℤ) (DirectSum.of_injective
    (β := fun n => singularCohomologyB ℤ Circle ℤ n) 1 hm)
  rw [show singularCohomologyOneCircle ℤ ℤ (m • circleGenerator ℤ) = m * 1 from
    (map_zsmul _ _ _).trans (congrArg (m • ·) (singularCohomologyOneCircle_circleGenerator ℤ))] at h
  exact ((mul_one m).symm.trans h.symm)

/-- Above degree one it has only zero. -/
theorem circle_degree_high (d : ℕ) (hd : 2 ≤ d) (x : ⨁ n, singularCohomologyB ℤ Circle ℤ n)
    (hx : x ∈ grading ℤ Circle d) : x = 0 := by
  obtain ⟨a, rfl, -⟩ := existsUnique_of_mem d x hx
  obtain ⟨u, e, he⟩ := exists_isSphereClass_units_smul_circleGenerator ℤ
  have := he.subsingleton (j := d) (by omega) (by omega)
  rw [Subsingleton.elim a 0, map_zero]

/-- The square of the generator of the circle vanishes. -/
theorem circle_sq :
    DirectSum.of (fun n => singularCohomologyB ℤ Circle ℤ n) 1 (circleGenerator ℤ) *
      DirectSum.of (fun n => singularCohomologyB ℤ Circle ℤ n) 1 (circleGenerator ℤ) = 0 := by
  obtain ⟨u, e, he⟩ := exists_isSphereClass_units_smul_circleGenerator ℤ
  have := he.subsingleton (j := 1 + 1) (by decide) (by decide)
  rw [DirectSum.of_mul_of]
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

open scoped DualNumber TensorProduct in
/-- The product of the two infinitesimals in a tensor square of dual numbers is not zero. -/
theorem dualNumber_tensor_ne_zero :
    PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin 2 => ℤ[ε]) 0 ε *
      PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin 2 => ℤ[ε]) 1 ε ≠ 0 := by
  intro h0
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      fun _ => TrivSqZeroExt.sndHom ℤ ℤ)) h0
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod, map_zero,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two] at h1
  simp at h1

/-- On the product of two spheres `S²` the two classes of degree two multiply to a non-zero
element of degree four, which has no other degree. -/
theorem two_spheres_product :
    ∃ x y : ⨁ n, singularCohomologyB ℤ (Fin 2 → Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ℤ n,
      x ∈ grading ℤ _ 2 ∧ y ∈ grading ℤ _ 2 ∧ x * y ∈ grading ℤ _ 4 ∧
        x * y ∉ grading ℤ _ 2 ∧ x * y ≠ 0 := by
  obtain ⟨z, e, hz⟩ := exists_isSphereClass_sphere ℤ 2
  have hc := fun q : Fin 2 => (hz.torusHom_single even_two two_ne_zero q).trans
    (singularCohomologyRingMap_of ℤ (evalMap _ q) 2 z)
  have hm := mul_mem (of_mem (R := ℤ) 2 (singularCohomologyB.map ℤ ℤ 2 (evalMap _ (0 : Fin 2)) z))
    (of_mem (R := ℤ) 2 (singularCohomologyB.map ℤ ℤ 2 (evalMap _ (1 : Fin 2)) z))
  refine ⟨_, _, of_mem 2 _, of_mem 2 _, hm, fun h => ?_, fun h => ?_⟩
  · refine dualNumber_tensor_ne_zero ((hz.torusHom_bijective even_two two_ne_zero (Fin 2)).1 ?_)
    exact ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hc 0) (hc 1))).trans
      ((Submodule.disjoint_def.1 (disjoint_of_ne (show 2 + 2 ≠ 2 by decide)) _ hm h).trans
        (map_zero _).symm)
  · refine dualNumber_tensor_ne_zero ((hz.torusHom_bijective even_two two_ne_zero (Fin 2)).1 ?_)
    exact ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hc 0) (hc 1))).trans
      (h.trans (map_zero _).symm)

/-- In real projective space of dimension at least two, modulo two, the square of the class of
degree one is a non-zero element of degree two. -/
theorem projective_square (n : ℕ) (hn : 2 ≤ n) :
    let x := DirectSum.of (fun k => singularCohomologyB (ZMod 2) (RealProjectiveSpace n) (ZMod 2) k)
      1 (RealProjectiveSpace.generator n)
    x * x ∈ grading (ZMod 2) (RealProjectiveSpace n) 2 ∧
      x * x ∉ grading (ZMod 2) (RealProjectiveSpace n) 1 ∧ x * x ≠ 0 := by
  intro x
  have hm : x * x ∈ grading (ZMod 2) (RealProjectiveSpace n) (1 + 1) :=
    mul_mem (of_mem 1 _) (of_mem 1 _)
  have hne : x * x ≠ 0 := fun h => by
    have h2 := (DirectSum.of_mul_of _ _).symm.trans h
    exact RealProjectiveSpace.cupProductB_generator_ne_zero hn (DirectSum.of_injective
      (β := fun k => singularCohomologyB (ZMod 2) (RealProjectiveSpace n) (ZMod 2) k) (1 + 1)
        (h2.trans (map_zero _).symm))
  exact ⟨hm, fun h => hne (Submodule.disjoint_def.1
    (disjoint_of_ne (show 1 + 1 ≠ 1 by decide)) _ hm h), hne⟩

/-- Pullback along a continuous map keeps the degree. -/
theorem map_mem {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) {d : ℕ}
    {x : ⨁ n, singularCohomologyB R Y R n} (hx : x ∈ grading R Y d) :
    singularCohomologyRingMap R f x ∈ grading R X d := by
  obtain ⟨a, rfl, -⟩ := existsUnique_of_mem d x hx
  refine cast ?_ (of_mem d (singularCohomologyB.map R R d f a))
  exact congrArg (· ∈ grading R X d) (singularCohomologyRingMap_of R f d a).symm

end AlgebraicTopology.CohomologyRingGradingSanity
