import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.DegreeOne

/-!
# The class in `H₀` of an element of a semifree algebra

In a semifree algebra every element of degree zero is a cycle, and the part of degree zero is
multiplicative. So sending an element to the class of its part of degree zero is an algebra map to
`H₀`, whose kernel in degree zero consists of the boundaries.

* `DerivedGeometry.FreeGenerators.classZero`: the map.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.FreeGenerators

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

include G in
/-- The part of degree zero is multiplicative. -/
theorem decompose_zero_mul (x y : A.obj.carrier) :
    (decompose A.obj.deg (x * y) 0 : A.obj.carrier) =
      (decompose A.obj.deg x 0 : A.obj.carrier) * decompose A.obj.deg y 0 := by
  induction x using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add a b ha hb =>
    simp only [add_mul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, hb]
  | @homogeneous i a =>
    induction y using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | add c e hc he =>
      simp only [mul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hc, he]
    | @homogeneous j c =>
      rcases lt_or_ge i 0 with hi | hi
      · simp [G.eq_zero_of_neg hi a.2]
      rcases lt_or_ge j 0 with hj | hj
      · simp [G.eq_zero_of_neg hj c.2]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0
          rw [decompose_of_mem_same _ a.2, decompose_of_mem_same _ c.2, decompose_of_mem_same _
            (by simpa using SetLike.mul_mem_graded a.2 c.2)]
        · rw [decompose_of_mem_ne _ c.2 hj0, decompose_of_mem_ne _
            (SetLike.mul_mem_graded a.2 c.2) (by omega), mul_zero]
      · rw [decompose_of_mem_ne _ a.2 hi0, decompose_of_mem_ne _
          (SetLike.mul_mem_graded a.2 c.2) (by omega), zero_mul]

/-- The part of degree zero, as a cycle. -/
noncomputable def zeroPart : A.obj.carrier →ₐ[k] A.zeroCycles where
  toFun x := ⟨decompose A.obj.deg x 0, SetLike.coe_mem _,
    G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem (SetLike.coe_mem _))⟩
  map_one' := Subtype.ext (decompose_of_mem_same _ (SetLike.one_mem_graded A.obj.deg))
  map_mul' x y := Subtype.ext (G.decompose_zero_mul x y)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [decompose_add])
  commutes' c := Subtype.ext <| decompose_of_mem_same _ (by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded A.obj.deg))

/-- The class in `H₀` of the part of degree zero. -/
noncomputable def classZero : A.obj.carrier →ₐ[k] A.zeroHomology :=
  A.toZeroHomology.comp G.zeroPart

theorem classZero_eq_zero_iff' {x : A.obj.carrier} :
    G.classZero x = 0 ↔ (decompose A.obj.deg x 0 : A.obj.carrier) ∈ boundaryZero A :=
  Ideal.Quotient.eq_zero_iff_mem

/-- An element of degree zero has class zero exactly when it is a boundary. -/
theorem classZero_eq_zero_iff {x : A.obj.carrier} (hx : x ∈ A.obj.deg 0) :
    G.classZero x = 0 ↔ x ∈ boundaryZero A := by
  rw [G.classZero_eq_zero_iff', decompose_of_mem_same _ hx]

theorem classZero_of_ne {n : ℤ} (hn : n ≠ 0) {x : A.obj.carrier} (hx : x ∈ A.obj.deg n) :
    G.classZero x = 0 := by
  rw [G.classZero_eq_zero_iff', decompose_of_mem_ne _ hx hn]
  exact zero_mem _

/-- Differentials have class zero. -/
theorem classZero_d (x : A.obj.carrier) : G.classZero (A.obj.d x) = 0 := by
  rw [G.classZero_eq_zero_iff']
  exact ⟨decompose A.obj.deg x 1, SetLike.coe_mem _, by rw [CommDGAlgCat.d_decompose, sub_self]⟩

/-- Every class is the class of an element of degree zero. -/
theorem exists_classZero_eq (h : A.zeroHomology) : ∃ x ∈ A.obj.deg 0, G.classZero x = h := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) h
  refine ⟨z.1, z.2.1, ?_⟩
  refine congrArg (Ideal.Quotient.mk A.zeroBoundaries) (Subtype.ext ?_)
  show (decompose A.obj.deg z.1 0 : A.obj.carrier) = z.1
  exact decompose_of_mem_same A.obj.deg z.2.1

end DerivedGeometry.FreeGenerators
