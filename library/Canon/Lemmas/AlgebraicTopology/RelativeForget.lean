/-
Forgetting the relative set in the first cohomology of a space modulo a discrete set.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeValues

/-!
# The first cohomology modulo a set with one point in each path component

Let `S` be a subset of a space `X`.  The forgetful homomorphism `H^1(X, S; A) → H^1(X; A)` is

* injective, when two points of `S` that are joined by a path of `X` are equal, that is, when
  every path component of `X` contains at most one point of `S`;
* surjective, when two points of `S` that are joined by a path of `S` are equal, for instance
  when `S` is finite and `X` is a `T₁` space: a cocycle of `X` vanishes on the constant simplices,
  and a singular `1`-simplex of such a set `S` is constant.

## Main results

* `AlgebraicTopology.relativeCohomology.forget_injective`
* `AlgebraicTopology.relativeCohomology.eq_of_evalLoop_eq`: then a class is determined by its
  values on loops.
* `AlgebraicTopology.relativeCohomology.forget_surjective`
* `AlgebraicTopology.relativeCohomology.forget_coboundaryClass`: the class of the coboundary of
  a function is forgotten to zero.
* `AlgebraicTopology.relativeCohomology.not_injective_forget_of_joined`: relative to two points
  of one path component, the first cohomology is not the first cohomology of the space.
* `AlgebraicTopology.relativeCohomology.subsingleton_of_isEmpty`: the relative cohomology of the
  empty space is zero.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] (A : Type v)
  [AddCommGroup A] [Module R A]

namespace relativeCohomology

/-- If every path component of `X` contains at most one point of `S`, the forgetful homomorphism
`H^1(X, S; A) → H^1(X; A)` is injective: a relative class which is forgotten to zero vanishes on
the loops, and a path between two points of `S` is a loop. -/
theorem forget_injective (S : Set X) (hS : ∀ x ∈ S, ∀ y ∈ S, Joined x y → x = y) :
    Function.Injective (forget R X A S 1) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have hloop : ∀ (x : X) (γ : Path x x), evalLoop R A S γ c = 0 := fun x γ => by
    rw [← singularCohomologyB.evalLoop_forget, hc, map_zero]
  refine eq_zero_of_evalLoop_of_evalPath S c hloop fun x y hx hy γ => ?_
  obtain rfl := hS x hx y hy ⟨γ⟩
  rw [evalPath_eq_evalLoop, hloop]

/-- If every path component of `X` contains at most one point of `S`, two classes of
`H^1(X, S; A)` with the same values on all loops are equal. -/
theorem eq_of_evalLoop_eq (S : Set X) (hS : ∀ x ∈ S, ∀ y ∈ S, Joined x y → x = y)
    (c c' : relativeCohomology R X A S 1)
    (h : ∀ (x : X) (γ : Path x x), evalLoop R A S γ c = evalLoop R A S γ c') : c = c' := by
  refine eq_of_evalLoop_of_evalPath S c c' h fun x y hx hy γ => ?_
  obtain rfl := hS x hx y hy ⟨γ⟩
  rw [evalPath_eq_evalLoop, evalPath_eq_evalLoop, h]

/-- A cocycle of `X` vanishes on the singular `1`-simplices of a subset `S` in which two points
joined by a path are equal: such a simplex is constant. -/
theorem mem_relativeCochains_of_mem_singularCocycles {S : Set X}
    (hS : ∀ x y : S, Joined x y → x = y) {φ : singularCochain X A 1}
    (hφ : φ ∈ singularCocyclesB R X A 1) : φ ∈ relativeCochains R X A S 1 := by
  rw [singularCocycles_one_eq] at hφ
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]
  intro σ hσ
  have hI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let f : C(unitInterval, S) :=
    ⟨fun t => ⟨SingularSimplex.edgePath σ t, hσ _⟩,
      (SingularSimplex.edgePath σ).continuous.subtype_mk _⟩
  have hconst : ∀ t, SingularSimplex.edgePath σ t =
      SingularSimplex.toMap σ (stdSimplex.vertex 0) := fun t => by
    have h := hS (f t) (f 0) ⟨(PathConnectedSpace.somePath t 0).map f.continuous⟩
    exact (congrArg Subtype.val h).trans (SingularSimplex.edgePath σ).source
  have h1 : σ = SingularSimplex.ofPath
      (Path.refl (SingularSimplex.toMap σ (stdSimplex.vertex 0))) := by
    rw [← SingularSimplex.ofPath_edgePath σ]
    refine SingularSimplex.ext_toMap fun z => ?_
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath, hconst,
      SingularSimplex.ofPath_edgePath]
    rfl
  rw [h1]
  exact SingularCochain.map_ofPath_refl hφ _

/-- If two points of `S` that are joined by a path of `S` are equal, for instance if `S` is a
finite set of closed points, the forgetful homomorphism `H^1(X, S; A) → H^1(X; A)` is
surjective: every cocycle of `X` is a relative cocycle. -/
theorem forget_surjective (S : Set X) (hS : ∀ x y : S, Joined x y → x = y) :
    Function.Surjective (forget R X A S 1) := by
  intro c
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨Submodule.Quotient.mk
    ⟨φ, mem_relativeCochains_of_mem_singularCocycles R A hS φ.2, φ.2⟩, rfl⟩

/-- The class of the coboundary of a function is forgotten to zero in the cohomology of the
space. -/
theorem forget_coboundaryClass {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) (g : X → A) :
    forget R X A S 1 (coboundaryClass R hS g) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨functionCochain A g, rfl⟩

/-- Relative to a set `S` of closed points, finite for instance, which contains two different
points joined by a path of `X`, the first cohomology is not the first cohomology of `X`: the
coboundary of a function with different values at the two points is a non-zero relative class
which is forgotten to zero. -/
theorem not_injective_forget_of_joined [Nontrivial A] {S : Set X}
    (hS : ∀ x y : S, Joined x y → x = y) {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h : Joined a b) : ¬ Function.Injective (forget R X A S 1) := by
  classical
  intro hinj
  obtain ⟨c, hc⟩ := exists_ne (0 : A)
  obtain ⟨γ⟩ := h
  let g : X → A := fun x => if x = b then c else 0
  have h0 : coboundaryClass R hS g = 0 :=
    hinj ((forget_coboundaryClass R A hS g).trans (map_zero _).symm)
  have h1 := evalPath_coboundaryClass R hS g ha hb γ
  rw [h0, map_zero] at h1
  simp only [g, if_pos, if_neg hab, sub_zero] at h1
  exact hc h1.symm

/-- The relative cohomology of the empty space is zero: the empty space has no singular
simplex. -/
theorem subsingleton_of_isEmpty [IsEmpty X] (S : Set X) (n : ℕ) :
    Subsingleton (relativeCohomology R X A S n) := by
  have h : IsEmpty ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :=
    ⟨fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
  have hsub : Subsingleton (relativeCocycles R X A S n) :=
    ⟨fun φ ψ => Subtype.ext (funext fun σ => isEmptyElim σ)⟩
  exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)

end relativeCohomology

end AlgebraicTopology
