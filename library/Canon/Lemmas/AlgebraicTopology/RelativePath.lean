/-
Values of relative cohomology classes of degree one on loops: homotopy invariance.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.SingularCohomology.One

/-!
# Values of relative classes on loops

The value of a class of `H^1(X, S; A)` on a loop (`AlgebraicTopology.relativeCohomology.evalLoop`)
depends only on the homotopy class of the loop, and is additive under the product of loops.

## Main results

* `AlgebraicTopology.relativeCohomology.evalLoop_eq_of_homotopic`: homotopic loops have the same
  value.
* `AlgebraicTopology.relativeCohomology.evalLoop_refl`, `evalLoop_symm`, `evalLoop_trans`: the
  value on the constant loop, on the reversed loop and on a product of loops.
* `AlgebraicTopology.relativeCohomology.evalLoop_eq_of_conj`,
  `AlgebraicTopology.relativeCohomology.evalLoop_eq_of_freeHomotopy`: conjugate loops, and two
  loops joined by a free homotopy, which may move the base point, have the same value.
-/

universe u v w

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] (T : Set X)

/-- A relative `1`-cocycle is a cocycle: its alternating sum over the faces of a singular
triangle vanishes. -/
theorem relativeCocycles_mem_oneCocycles (φ : relativeCocycles R X A T 1) :
    (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A := by
  have h : (φ : singularCochain X A 1) ∈ singularCocyclesB R X A 1 := φ.2.2
  rw [singularCocycles_one_eq] at h
  exact h

namespace relativeCohomology

/-- The value of a relative class on a loop depends only on the homotopy class of the loop. -/
theorem evalLoop_eq_of_homotopic {x : X} {γ γ' : Path x x} (h : γ.Homotopic γ')
    (c : relativeCohomology R X A T 1) : evalLoop R A T γ c = evalLoop R A T γ' c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    exact SingularCochain.map_ofPath_eq_of_homotopic (relativeCocycles_mem_oneCocycles T φ) h

/-- A relative class vanishes on the constant loop. -/
theorem evalLoop_refl (x : X) (c : relativeCohomology R X A T 1) :
    evalLoop R A T (Path.refl x) c = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => exact SingularCochain.map_ofPath_refl (relativeCocycles_mem_oneCocycles T φ) x

/-- The value of a relative class on the reversed loop is the opposite value. -/
theorem evalLoop_symm {x : X} (γ : Path x x) (c : relativeCohomology R X A T 1) :
    evalLoop R A T γ.symm c = -evalLoop R A T γ c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => exact SingularCochain.map_ofPath_symm (relativeCocycles_mem_oneCocycles T φ) γ

/-- The value of a relative class on a product of loops is the sum of the values. -/
theorem evalLoop_trans {x : X} (γ γ' : Path x x) (c : relativeCohomology R X A T 1) :
    evalLoop R A T (γ.trans γ') c = evalLoop R A T γ c + evalLoop R A T γ' c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => exact SingularCochain.map_ofPath_trans (relativeCocycles_mem_oneCocycles T φ) γ γ'

/-- Two loops which are equal as maps, possibly with base points that are only propositionally
equal, have the same value. -/
theorem evalLoop_congr {x x' : X} (γ : Path x x) (γ' : Path x' x') (h : ∀ s, γ s = γ' s)
    (c : relativeCohomology R X A T 1) : evalLoop R A T γ c = evalLoop R A T γ' c := by
  obtain rfl : x = x' := by rw [← γ.source, h 0, γ'.source]
  rw [Path.ext (funext h)]

/-- Conjugate loops have the same value: if the loop `γ'` at `x'` is homotopic to the loop
`γ` at `x` carried to `x'` along a path `δ`, the two loops have the same value. -/
theorem evalLoop_eq_of_conj {x x' : X} (γ : Path x x) (γ' : Path x' x') (δ : Path x x')
    (h : (δ.symm.trans (γ.trans δ)).Homotopic γ') (c : relativeCohomology R X A T 1) :
    evalLoop R A T γ c = evalLoop R A T γ' c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have hφ := relativeCocycles_mem_oneCocycles T φ
    have h1 := SingularCochain.map_ofPath_eq_of_homotopic hφ h
    rw [SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_trans hφ,
      SingularCochain.map_ofPath_symm hφ] at h1
    change (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ')
    rw [← h1]
    abel

/-- **The value of a relative class on a loop is invariant under free homotopy**: two loops
joined by a continuous family of closed loops `K (r, ·)`, along which the base point may move,
have the same value. -/
theorem evalLoop_eq_of_freeHomotopy (K : C(unitInterval × unitInterval, X))
    (hK : ∀ r, K (r, 0) = K (r, 1)) {x x' : X} (γ : Path x x) (γ' : Path x' x')
    (h₀ : ∀ s, γ s = K (0, s)) (h₁ : ∀ s, γ' s = K (1, s))
    (c : relativeCohomology R X A T 1) : evalLoop R A T γ c = evalLoop R A T γ' c := by
  let δ : Path x x' :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := by fun_prop
      source' := by rw [← h₀ 0, γ.source]
      target' := by rw [← h₁ 0, γ'.source] }
  have h := FundamentalGroup.transport_of_freeHomotopy K hK γ γ' δ h₀ h₁ (fun r => rfl)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk] at h
  exact evalLoop_eq_of_conj T γ γ' δ (Path.Homotopic.Quotient.exact h) c

end relativeCohomology

end AlgebraicTopology
