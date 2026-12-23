/-
Cohomological field theories with flat unit.
-/
import Canon.AlgebraicGeometry.Moduli.GiventalAction
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Cohomological field theories with flat unit

A cohomological field theory with flat unit assigns to `n` vectors a class on the Deligne–Mumford
space `M̄_{g,n}`, compatibly with relabelling, gluing and forgetting a point that carries the unit.
The spaces and the maps between them are held by data `M`.

## Main definitions

* `UnitalCohFT M V`: the theories.
* `UnitalCohFT.mul`: the quantum product on `V`, read off at the point of `M(0, 3)`;
  `UnitalCohFT.IsSemisimple`: the algebra so obtained is `ℂ^{dim V}`.
* `UnitalCohFT.degreeZero`: the underlying topological field theory.
* `UnitalCohFT.IsEven`, `UnitalCohFT.IsHomogeneous`: even classes and homogeneity.
* `UnitalCohFT.IsGradingOperator`: the operator of a grading of `V` by the complex numbers.
-/

universe u

open DirectSum AlgebraicTopology

noncomputable section

namespace ComplexCohomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The projection of `H^*(X; ℂ)` onto its part of degree zero. -/
def degreeZero (X : Type u) [TopologicalSpace X] :
    ComplexCohomology X →ₗ[ℂ] ComplexCohomology X :=
  (ComplexCohomology.of 0).comp (DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) 0)

/-- The degree-zero part of a homogeneous class. -/
theorem degreeZero_of (k : ℕ) (a : singularCohomologyB ℂ X ℂ k) :
    degreeZero X (ComplexCohomology.of k a) = if k = 0 then ComplexCohomology.of k a else 0 := by
  by_cases h : k = 0
  · subst h; simp [degreeZero]
  · have e : DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) 0
        (ComplexCohomology.of k a) = 0 :=
      (DirectSum.component.of ℂ _ _ _).trans (dif_neg h)
    show ComplexCohomology.of 0 (DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) 0
      (ComplexCohomology.of k a)) = _
    rw [e, if_neg h]
    exact LinearMap.map_zero _

/-- Taking the degree-zero part commutes with pullback. -/
theorem degreeZero_pullback (f : C(X, Y)) (a : ComplexCohomology Y) :
    degreeZero X (pullback f a) = pullback f (degreeZero Y a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of k a =>
    rw [← DirectSum.lof_eq_of ℂ]
    show degreeZero X (singularCohomologyRingMap ℂ f (DirectSum.of _ k a)) = _
    rw [singularCohomologyRingMap_of, ← DirectSum.lof_eq_of ℂ]
    show degreeZero X (ComplexCohomology.of k _) =
      pullback f (degreeZero Y (ComplexCohomology.of k a))
    rw [degreeZero_of, degreeZero_of]
    split_ifs
    · exact (singularCohomologyRingMap_of ℂ f k a).symm
    · exact (map_zero _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The degree-zero part of a product is the product of the degree-zero parts. -/
theorem degreeZero_mul (a b : ComplexCohomology X) :
    degreeZero X (a * b) = degreeZero X a * degreeZero X b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | of i a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | of j b =>
      rw [DirectSum.of_mul_of]
      simp only [← DirectSum.lof_eq_of ℂ]
      show degreeZero X (ComplexCohomology.of (i + j) _) =
        degreeZero X (ComplexCohomology.of i a) * degreeZero X (ComplexCohomology.of j b)
      rw [degreeZero_of, degreeZero_of, degreeZero_of]
      split_ifs <;> try omega
      · simp only [ComplexCohomology.of, DirectSum.lof_eq_of]
        exact (DirectSum.of_mul_of _ _).symm
      all_goals simp

/-- The unit has degree zero. -/
theorem degreeZero_one : degreeZero X (1 : ComplexCohomology X) = 1 :=
  (degreeZero_of 0 _).trans (by rfl)

/-- The value of a class at a point `x`: the number by which its part of degree zero, a function
on the path components of `X`, is given at the component of `x`. -/
def valueAt (x : X) : ComplexCohomology X →ₗ[ℂ] ℂ :=
  (LinearMap.proj (ZerothHomotopy.mk x)).comp
    ((singularCohomologyZeroEquiv ℂ X ℂ).toLinearMap.comp
      (DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) 0))

/-- Half of the degree: the operator that multiplies `H^{2k}` by `k`. -/
def halfDegree (X : Type u) [TopologicalSpace X] :
    ComplexCohomology X →ₗ[ℂ] ComplexCohomology X :=
  DirectSum.toModule ℂ ℕ _ fun k => ((k : ℂ) / 2) • ComplexCohomology.of k

end ComplexCohomology

/-- A **cohomological field theory with flat unit** on `(V, η, 1)`: multilinear maps
`Ω_{g,n} : V^{⊗n} → H^*(M̄_{g,n}; ℂ)` to the cohomology of the Deligne–Mumford spaces which are
equivariant under relabelling, whose pullbacks by the gluing maps are the classes of the pieces with
the glued slots contracted by `η⁻¹`, with `Ω_{g,n+1}(v, 1) = p^*Ω_{g,n}(v)` for the map `p` forgetting
the last point, and with `Ω_{0,3}(u, w, 1) = η(u, w)`.  There are classes at stable `(g, n)` only.
They are the theories on the moduli spaces of stable curves themselves
(`UnitalCohFT.exists_equiv_flatCohFT`).

See more: teleman-five-lectures-tft p.5 ; teleman-structure-2d-semi p.19
Convention: `M` holds the Deligne–Mumford spaces with their gluing and forgetful maps; by the first law it can be nothing else, up to homeomorphism. Laws are asked of stable `(g, n)`, all the source indexes; other classes are `0`. All marked points are inputs, as `η` turns an output into an input. `V` is ungraded, odd classes are allowed, `η⁻¹` is a basis and its dual basis. -/
structure UnitalCohFT (M : ModuliIntersectionData.{1}) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] where
  /-- The spaces `M(g, n)` and their maps are the Deligne–Mumford spaces `M̄_{g,n}` and theirs. -/
  isDeligneMumford : M.IsDeligneMumford
  /-- The pairing `η`. -/
  pairing : LinearMap.BilinForm ℂ V
  pairing_isSymm : pairing.IsSymm
  pairing_nondegenerate : pairing.Nondegenerate
  /-- The flat unit. -/
  unit : V
  /-- The classes `Ω_{g,n}`. -/
  omega (g n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))
  omega_relabel {g n : ℕ} (_ : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    ComplexCohomology.pullback (M.relabel σ).hom (omega g n v) = omega g n (v ∘ σ)
  omega_glueSep {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (_ : 2 < 2 * g₁ + (n₁ + 1)) (_ : 2 < 2 * g₂ + (n₂ + 1)) {r : ℕ}
      (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V) :
    ComplexCohomology.pullback (M.glueSep h h').hom (omega g n v) =
      ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (omega g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (omega g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
            (pairing.dualBasis pairing_nondegenerate b i)))
  omega_glueNonsep {g g' n : ℕ} (h : g' + 1 = g) (_ : 2 < 2 * g' + (n + 2)) {r : ℕ}
      (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V) :
    ComplexCohomology.pullback (M.glueNonsep h).hom (omega g n v) =
      ∑ i, omega g' (n + 2)
        (Fin.snoc (Fin.snoc v (b i)) (pairing.dualBasis pairing_nondegenerate b i))
  omega_forget {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    omega g (n + 1) (Fin.snoc v unit) = ComplexCohomology.pullback (M.forget h) (omega g n v)
  omega_three (u w : V) : omega 0 3 ![u, w, unit] = pairing u w • 1
  /-- There are classes only at stable `(g, n)`. -/
  omega_unstable {g n : ℕ} (_ : 2 * g + n ≤ 2) : omega g n = 0

namespace UnitalCohFT

variable {M : ModuliIntersectionData.{1}} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : UnitalCohFT M V)

open Classical in
/-- The number `Ω_{0,3}(u, w, x)`: the class at a point of a path-connected `M(0, 3)`, the
same at every point, and `0` if the space is empty or disconnected. It is the value at every point
(`Supplements.threePoint_eq_valueAt`). -/
def threePoint : MultilinearMap ℂ (fun _ : Fin 3 => V) ℂ :=
  if h : PathConnectedSpace (M.space 0 3) then
    (ComplexCohomology.valueAt h.nonempty.some).compMultilinearMap (F.omega 0 3)
  else 0

/-- The **quantum product** of the theory: `u · w` is the vector with
`η(u · w, x) = Ω_{0,3}(u, w, x)` for every `x`, where a class on the point `M(0, 3)` is a number
and higher classes play no part. It is the only product with these numbers, and it makes the vectors
a commutative Frobenius algebra (`UnitalCohFT.exists_frobeniusAlgebra`). On the Deligne–Mumford
spaces the classes `Ω_{0,3}` are these numbers (`FurtherTheory.CohFT.omega_three_eq`).

See more: teleman-five-lectures-tft p.6
Convention: the number is the degree-zero class of `Ω_{0,3}` at the single point `M(0, 3)` of the Deligne–Mumford spaces; over other data it is the one value at all points if that space is path-connected, and is set to `0` if it is empty or disconnected, where no such number is defined. -/
def mul (u w : V) : V :=
  (F.pairing.toDual F.pairing_nondegenerate).symm
    (F.threePoint.toLinearMap ![u, w, 0] (Fin.last 2))

/-- The theory is **semisimple**: with its quantum product, given by the degree-zero class on
`M(0, 3)`, `V` is isomorphic as an algebra to `ℂ^{dim V}` with the componentwise product.
Equivalently, its Euler class is invertible (`FurtherTheory.CohFT.isSemisimple_iff_eulerClass`).

See more: teleman-five-lectures-tft p.6 ; teleman-structure-2d-semi p.3 -/
def IsSemisimple : Prop :=
  ∃ e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ), ∀ u w, e (F.mul u w) = e u * e w

/-- The **underlying topological field theory** of a cohomological field theory: its classes of
degree zero, which again form a theory with the same pairing and flat unit. It is the topological
field theory of the Frobenius algebra of the theory: a surface of genus `g` with the vectors
`v₁, …, v_n` has the value `η(v₁ ⋯ v_n α ^ g, 1)`, where `α` is the Euler class of the algebra
(`FurtherTheory.CohFT.degreeZero_omega_eq_pairing`).

See more: teleman-five-lectures-tft p.5 -/
def degreeZero : UnitalCohFT M V where
  isDeligneMumford := F.isDeligneMumford
  pairing := F.pairing
  pairing_isSymm := F.pairing_isSymm
  pairing_nondegenerate := F.pairing_nondegenerate
  unit := F.unit
  omega g n := (ComplexCohomology.degreeZero (M.space g n)).compMultilinearMap (F.omega g n)
  omega_relabel h σ v := by
    simp only [LinearMap.compMultilinearMap_apply, ← ComplexCohomology.degreeZero_pullback,
      F.omega_relabel h σ v]
  omega_glueSep {g n g₁ n₁ g₂ n₂} h h' h₁ h₂ {r} b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← ComplexCohomology.degreeZero_pullback, F.omega_glueSep h h' h₁ h₂ b v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ComplexCohomology.degreeZero_mul, ComplexCohomology.degreeZero_pullback,
      ComplexCohomology.degreeZero_pullback]
  omega_glueNonsep {g g' n} h h₁ {r} b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← ComplexCohomology.degreeZero_pullback, F.omega_glueNonsep h h₁ b v, map_sum]
  omega_forget h v := by
    simp only [LinearMap.compMultilinearMap_apply, F.omega_forget h v,
      ComplexCohomology.degreeZero_pullback]
  omega_three u w := by
    simp only [LinearMap.compMultilinearMap_apply, F.omega_three u w, map_smul,
      ComplexCohomology.degreeZero_one]
  omega_unstable h := by simp [F.omega_unstable h]

/-- The theory takes values in `H^{even}`: no class `Ω_{g,n}(v)` with `(g, n)` stable has a part
of odd degree. The exponentials of the multiples of the first Chern class of the Hodge bundle are
such a theory (`FurtherTheory.isEven_hodgeTheory`).

See more: standard textbooks
Convention: a theory on an ungraded vector space is allowed odd classes, so that its values are even is a hypothesis, stated where a theorem needs it. -/
def IsEven : Prop :=
  ∀ g n, 2 < 2 * g + n → ∀ v k, Odd k →
    DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) k (F.omega g n v) = 0

open Classical in
/-- The **push-forward** `π_*α` along the map `π` that forgets the last point: the class with
`∫ π_*α ∪ γ = ∫ α ∪ π^*γ` for every class `γ`.  On the Deligne–Mumford spaces there is exactly one
(`Supplements.forgetPush_eq_iff`); over other data, where there may be several or none, it is set
to `0`. -/
def forgetPush {g n : ℕ} (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))) :
    ComplexCohomology (M.space g n) :=
  if e : ∃! β, ModuliIntersectionData.IsPushforward (M.forget h) (M.integral g (n + 1))
      (M.integral g n) α β then e.exists.choose else 0

/-- The theory is **homogeneous** of weight `δ` for a vector `r` and an endomorphism `μ`, which an
Euler field gives at the base point: for stable `(g, n)` and all vectors the sum of `Deg Ω_{g,n}(v)`
and `π_*Ω_{g,n+1}(v, r)` is `(g - 1)δ Ω_{g,n}(v)` plus the sum over `i` of
`Ω_{g,n}(v_1, …, μ v_i, …, v_n)`. This is the source's law that the family `_uΩ` has the weight
`(g - 1)δ` for the operator `ℒ⁺` of the Euler field `ξ(u) = -r + u - μ u`, by
`UnitalCohFT.isHomogeneous_iff_lieDerivative`; it holds at every `u` where the family converges, by
`UnitalCohFT.isHomogeneous_iff_family`. Here `Deg` is half the degree and `π` forgets the last
point. For eigenvectors `μ v_i = q_i v_i` the right hand side is
`((g - 1)δ + q_1 + … + q_n) Ω_{g,n}(v)`.

See more: teleman-structure-2d-semi p.33
See more: teleman-structure-2d-semi p.29
Convention: the source's family `_uΩ` is built from `Ω` (p.29), so its law is asked at `u = 0` for all `(g, n)`, which gives it at every `u`. There `μ = L⁺` and `r = -ξ`, free data of the affine field `ξ`. On these spaces every class has exactly one push-forward, so the default `0` of `π_*` is never met. In full: in the source's terms `μ = L⁺` and `r = -ξ`, since its family has the sign `(-1)^m` (p.29); any endomorphism and any vector are allowed, so neither constrains the other. `π_*Ω_{g,n+1}(v, r)` is a push-forward by duality against the integrals; on the Deligne–Mumford spaces every class has exactly one. -/
def IsHomogeneous (μ : Module.End ℂ V) (δ : ℂ) (r : V) : Prop :=
  ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
    ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) +
        forgetPush h (F.omega g (n + 1) (Fin.snoc v r)) =
      (((g : ℂ) - 1) * δ) • F.omega g n v + ∑ i, F.omega g n (Function.update v i (μ (v i)))

/-- The endomorphism `μ` is the **operator of the grading** `V = ⊕_q V_q` by complex numbers: the
subspaces `V_q` form an internal direct sum and `μ` multiplies each `V_q` by its index `q`.  These
are the diagonalisable operators, each with its decomposition into eigenspaces
(`UnitalCohFT.isGradingOperator_iff`).  With this operator the right hand side of homogeneity is
`((g - 1)δ + q_1 + … + q_n) Ω_{g,n}(v)` on vectors `v_i` of the parts `V_{q_i}`.

See more: standard textbooks -/
def IsGradingOperator {W : Type*} [AddCommGroup W] [Module ℂ W] (grading : ℂ → Submodule ℂ W)
    (μ : Module.End ℂ W) : Prop :=
  DirectSum.IsInternal grading ∧ ∀ q, ∀ v ∈ grading q, μ v = q • v

end UnitalCohFT
