/-
The Goldman bracket and the Turaev cobrackets of a planar surface.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Goldman's bracket and Turaev's cobrackets

The free loops of a planar surface are drawn in its interior.  Goldman's bracket is read from the
crossings of a generic pair of curves and Turaev's cobracket from the self-crossings of a generic
immersed curve.  The framed cobracket reads the crossings of the representative of rotation
number `0` for the framing of the plane.

## Main definitions

* `GoldmanTuraev.LoopModule K P`: the span of the free homotopy classes of loops.
* `GoldmanTuraev.selfCobracket`: the sum over the self-crossings of a curve.
* `GoldmanTuraev.rotationNumber`, `GoldmanTuraev.HasRotationNumberZero`: the turns of a velocity.
* `GoldmanTuraev.IsGoldmanBracket`, `GoldmanTuraev.IsTuraevCobracket`,
  `GoldmanTuraev.IsFramedTuraevCobracket`: the three operations.
-/

open scoped Manifold ContDiff TensorProduct
open Real

noncomputable section

-- Quotients of tensor products of `Finsupp` modules need this depth, Mathlib's own default.
set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] {n : ℕ} (P : PlanarSurface n)

/-- The span `K|π|` of the free homotopy classes of loops of the surface.

See more: akkn-goldman-turaev-lie p.21 -/
abbrev LoopModule : Type _ := Goldman.FreeLoopClass P.carrier →₀ K

/-- The basis element `|x|` of a free class `x`. -/
abbrev loopGen (x : Goldman.FreeLoopClass P.carrier) : LoopModule K P :=
  Finsupp.single x 1

/-- The class `1` of the constant loop.

See more: akkn-goldman-turaev-lie p.23 -/
def trivialLoop : LoopModule K P :=
  loopGen K P (P.classOf 1)

/-- The subspace `K1 ⊗ K|π| + K|π| ⊗ K1`, the kernel of the map to the square of `K|π|/K1`.

See more: akkn-goldman-turaev-lie p.23 -/
def trivialPairs : Submodule K (LoopModule K P ⊗[K] LoopModule K P) :=
  Submodule.span K ({z | ∃ x, z = trivialLoop K P ⊗ₜ[K] x} ∪ {z | ∃ x, z = x ⊗ₜ[K] trivialLoop K P})

variable {P}

/-- The angle in `[0, 2π)` from the parameter `s` to the parameter `t`, counterclockwise. -/
def arcAngle (s t : Circle) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg ((t * s⁻¹ : Circle) : ℂ))

/-- The part of a closed curve from a double point back to it, from the parameter `s` to `t`. -/
def arcLoop (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (s t : Circle) (h : α s = α t) :
    Path (α s) (α s) where
  toFun u := α (s * Circle.exp (arcAngle s t * u))
  continuous_toFun := α.contMDiff.continuous.comp (by fun_prop)
  source' := by simp
  target' := by
    have he : Circle.exp (arcAngle s t) = t * s⁻¹ := by
      conv_rhs => rw [← Circle.exp_arg (t * s⁻¹)]
      rw [arcAngle, toIcoMod, Circle.exp_sub]
      simp [zsmul_eq_mul]
    simp [he, h]

/-- The free class in the surface of a curve in its interior. -/
def interiorClass (c : C(Circle, P.openPart)) : Goldman.FreeLoopClass P.carrier :=
  Goldman.FreeLoopClass.mk (P.inclusion.comp c)

/-- The sum over the self-crossings of a curve, each counted in both orders `(s, t)` of its two
parameters, of the sign of the two velocities times `|α_st| ⊗ |α_ts|`, where `α_st` is the part
of the curve from `s` to `t`.

See more: akkn-goldman-turaev-lie p.23
Convention: with `u` the part leaving on the branch whose velocity followed by the other is a positive basis, a crossing gives `u ⊗ v - v ⊗ u`; the sum is used for generic immersed curves, and is `0` if infinitely many crossings have non-zero sign. -/
def selfCobracket (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) :
    LoopModule K P ⊗[K] LoopModule K P :=
  ∑ᶠ st : {st : Circle × Circle // st.1 ≠ st.2 ∧ α st.1 = α st.2},
    (Goldman.intersectionSign P.orientation α α st.1.1 st.1.2 : K) •
      (loopGen K P (interiorClass (Goldman.circleMapOfLoop
          (arcLoop α st.1.1 st.1.2 st.2.2))) ⊗ₜ[K]
        loopGen K P (interiorClass (Goldman.circleMapOfLoop
          (arcLoop α st.1.2 st.1.1 st.2.2.symm))))

/-- The **rotation number** of a plane vector field `v` from the parameter `a` to `b`, with respect
to a constant positive frame: the change of a continuous angle of `v`, in turns.  For the velocity
of an immersed path it is the rotation number of the path for the framing of the plane; when the
path ends with the reverse of its first direction it lies in `1/2 + ℤ`, and for a closed immersed
curve, with `v` periodic, it is an integer.

See more: akkn-goldman-turaev-lie p.24
Convention: the source's `rot` on based immersed loops is this number for their velocity; it is `0` if `v` has no continuous angle between the parameters, as when `v` vanishes there, which is outside the source's domain. -/
def rotationNumber (v : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : ℝ :=
  open Classical in
  if h : ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.uIcc a b) ∧ ∀ u ∈ Set.uIcc a b,
      ∃ r : ℝ, 0 < r ∧ v u = r • (!₂[cos (φ u), sin (φ u)] : EuclideanSpace ℝ (Fin 2))
  then (h.choose b - h.choose a) / (2 * π) else 0

/-- The closed curve `α` is immersed and its rotation number for the framing of the plane is `0`:
its velocity turns `0` times over one period.

See more: akkn-goldman-turaev-lie p.24
See more: akkn-goldman-turaev-lie p.23
Convention: the free loops `|i(γ)|⁺`, p.24's section `i` of rotation number `-1/2` closed up by p.23's positive monogon, read as free immersed loops: a closed curve cut into an arc and a monogon, which makes a half turn, has rotation number `0` exactly when the arc has `-1/2`. The framing is a constant positive frame of the plane; a closed curve is read over the parameters `0` to `2π`. -/
def HasRotationNumberZero (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) : Prop :=
  (∀ z, Goldman.circleVelocity α z ≠ 0) ∧
    rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * π) = 0

/-- The bilinear map `br` is the **Goldman bracket**: on the classes of a generic pair of closed
curves it is the sum over their crossings `p` of the sign `ε_p(α, β)` times the class of the
product `α_p β_p`.

See more: akkn-goldman-turaev-lie p.22
Convention: Goldman's sign, `[α, β] = ∑ ε_p(α, β) |α_p β_p|`, of which the source's bracket is the negative; curves are drawn in the interior. That it exists and is unique is not part of the definition. -/
def IsGoldmanBracket (br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P) : Prop :=
  ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, Goldman.IsGenericPair α β →
    br (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩))
        (loopGen K P (interiorClass ⟨β, β.contMDiff.continuous⟩)) =
      ((Goldman.loopBracket P.orientation α β).sum fun c k =>
        (k : K) • loopGen K P (Quotient.map (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
          (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c))

/-- The linear map `δ` is the **Turaev cobracket**, with values in the square of `K|π|/K1`: on the
class of a generic immersed closed curve it is the sum over the self-crossings.

See more: akkn-goldman-turaev-lie p.23
Convention: `δ` is given on `K|π|`, from which it descends to `K|π|/K1` as it kills `1`; its target is the quotient of the tensor square by the pairs with a trivial loop. Existence and uniqueness are not part of the definition. -/
def IsTuraevCobracket (δ : LoopModule K P →ₗ[K]
    (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P) : Prop :=
  ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α →
    δ (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩)) =
      (trivialPairs K P).mkQ (selfCobracket K α)

/-- The linear map `δ` is the **framed Turaev cobracket** of the blackboard framing, with values
in the square of `K|π|`: on the class of a generic immersed closed curve of rotation number `0`
it is the sum over the self-crossings.

See more: akkn-goldman-turaev-lie p.24
See more: akkn-goldman-turaev-lie p.23
Convention: the source closes `i(γ)` of rotation `-1/2` up with a positive monogon, which gives rotation number `0`; so every free class is read on a representative of rotation number `0`. Existence and uniqueness are not part of the definition. -/
def IsFramedTuraevCobracket
    (δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P) : Prop :=
  ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α → HasRotationNumberZero α →
    δ (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩)) = selfCobracket K α

end GoldmanTuraev

end
