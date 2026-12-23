import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Classes of the real line relative to two points and of two points relative to one

In a T1 space two points of a finite subset that are joined by a path of the subset are equal,
so the coboundary class of a function is defined relative to a finite subset
(`AlgebraicTopology.eq_of_joined_of_finite`).  For the pair `(ℝ, {0, 1})` and an element `a` of
the coefficients this gives a class of `H¹(ℝ, {0, 1}; A)` with the value `a` on every path from
`0` to `1` (`AlgebraicTopology.relativeCohomology.exists_evalPath_eq`); in particular
`H¹(ℝ, {0, 1}; A)` is not zero for nontrivial coefficients
(`AlgebraicTopology.relativeCohomology.exists_ne_zero_real`).  The two-point space `Bool`
relative to the point `false`, the `0`-sphere with its base point, has a class of degree `0`
with a given value at `true`; in particular `H⁰(Bool, {false}; A)` is not zero for nontrivial
coefficients (`AlgebraicTopology.relativeCohomology.exists_ne_zero_bool`).
-/

universe u v w

namespace AlgebraicTopology

/-- In a T1 space, two points of a finite subset that are joined by a path of the subset are
equal. -/
theorem eq_of_joined_of_finite {X : Type u} [TopologicalSpace X] [T1Space X] {S : Set X}
    (hS : S.Finite) : ∀ x y : S, Joined x y → x = y := by
  rintro x y ⟨γ⟩
  have : Finite ↥S := hS.to_subtype
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    γ.continuous (x := 0) (y := 1)
  rwa [γ.source, γ.target] at h

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- For every element `a` of the coefficients there is a class of `H¹(ℝ, {0, 1}; A)` that takes
the value `a` on every path from `0` to `1`: the coboundary class of the function that is `a` at
`1` and `0` elsewhere. -/
theorem relativeCohomology.exists_evalPath_eq (a : A) :
    ∃ c : relativeCohomology R ℝ A {0, 1} 1, ∀ γ : Path (0 : ℝ) 1,
      relativeCohomology.evalPath R A {0, 1} (Set.mem_insert 0 {1})
        (Set.mem_insert_of_mem 0 rfl) γ c = a := by
  classical
  refine ⟨relativeCohomology.coboundaryClass R
    (eq_of_joined_of_finite (Set.toFinite ({0, 1} : Set ℝ))) fun x => if x = 1 then a else 0,
    fun γ => ?_⟩
  rw [relativeCohomology.evalPath_coboundaryClass, if_pos rfl, if_neg zero_ne_one, sub_zero]

/-- The cohomology `H¹(ℝ, {0, 1}; A)` of the real line relative to two points is not zero when
the coefficients are not. -/
theorem relativeCohomology.exists_ne_zero_real [Nontrivial A] :
    ∃ c : relativeCohomology R ℝ A {0, 1} 1, c ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨c, hc⟩ := relativeCohomology.exists_evalPath_eq R A a
  refine ⟨c, fun h0 => ha ?_⟩
  have γ : Path (0 : ℝ) 1 :=
    { toFun := fun t => (t : ℝ)
      continuous_toFun := continuous_subtype_val
      source' := rfl
      target' := rfl }
  rw [← hc γ, h0, map_zero]

/-- The cohomology `H⁰(Bool, {false}; A)` of the two-point space relative to a point is not zero
when the coefficients are not: the function that is `a ≠ 0` at `true` and `0` at `false` is a
relative cocycle of degree `0`, and in degree `0` only the zero cochain is a coboundary. -/
theorem relativeCohomology.exists_ne_zero_bool [Nontrivial A] :
    ∃ c : relativeCohomology R Bool A {false} 0, c ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hcochain : functionCochain A (fun b : Bool => if b then a else 0) ∈
      relativeCochains R Bool A {false} 0 := by
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    change (if SingularSimplex.toMap σ default then a else 0) = 0
    rw [show SingularSimplex.toMap σ default = false from hσ default]
    rfl
  have hcocycle : functionCochain A (fun b : Bool => if b then a else 0) ∈
      singularCocyclesB R Bool A 0 := by
    refine mem_singularCocycles_zero_iff.2 fun x y hxy => ?_
    obtain ⟨γ⟩ := hxy
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
      γ.continuous (x := 0) (y := 1)
    rw [γ.source, γ.target] at h
    rw [h]
  refine ⟨Submodule.Quotient.mk ⟨_, hcochain, hcocycle⟩, ?_⟩
  rw [Ne, relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
  intro h0
  have h1 : functionCochain A (fun b : Bool => if b then a else 0)
      (SingularSimplex.vertexAt true) = 0 := congrFun h0 (SingularSimplex.vertexAt true)
  rw [functionCochain_vertexAt] at h1
  exact ha h1

end AlgebraicTopology
