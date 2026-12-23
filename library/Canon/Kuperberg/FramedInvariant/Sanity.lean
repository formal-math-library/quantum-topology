import Canon.Kuperberg.FramedInvariant
import Canon.Kuperberg.FramedDiagram.Sanity
import Canon.Kuperberg.Contraction.Sanity
import Canon.Kuperberg.Phase.Sanity
import Canon.Hopf.Integral.Sanity
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Kuperberg.Phase
import Canon.Lemmas.Kuperberg.PhaseExamples
import Canon.Lemmas.Kuperberg.BasePointMove
import Canon.Lemmas.Kuperberg.CliffordHomotopy
import Canon.Lemmas.Kuperberg.DisjointUnion
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Kuperberg.SmallCodes
import Canon.Lemmas.Kuperberg.TiltInverse
import Canon.Lemmas.Kuperberg.TiltRotation
import Canon.Lemmas.Kuperberg.TorusFan
import Canon.Lemmas.Kuperberg.TwistInvariance
import Canon.Lemmas.Kuperberg.FramedClifford
import Canon.Lemmas.Kuperberg.FramedCliffordReverse
import Canon.Lemmas.Kuperberg.FramedCodeUnique
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.FramedInvolutory
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Lemmas.Kuperberg.FramedTensor
import Canon.Lemmas.Kuperberg.GroupAlgebra
import Canon.Lemmas.Kuperberg.GroupAlgebraCount
import Canon.Lemmas.Kuperberg.NamedValues
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedSphere
import Canon.Lemmas.Kuperberg.ReversalMove
import Canon.Lemmas.Kuperberg.RightFrame
import Canon.Lemmas.Kuperberg.SphereCircle.Code
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Hopf.IntegralField
import Canon.Manifold.Framing.Sanity
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for Kuperberg's framed invariant

The contraction of lists of circles with twisted integrals, `Kuperberg.framedContraction`:

* The map of a crossing, `Kuperberg.crossingMap`: the identity, the antipode, its square and
  the tilt for the exponents `(0, 0)`, `(1, 0)`, `(2, 0)` and `(0, 1)`; the exponent `-1` of
  the antipode undoes it, and the exponent `-t` of the tilt undoes the exponent `t`.
* General values: the empty code, codes with one lower and one upper circle and at most two
  crossings. With two crossings the factors of the coproduct go to the crossings of the lower
  circle along its direction: when both circles meet the crossings in the same order the
  value is `∑ μ' (f₀ v₁ * f₁ v₂)`, and `∑ μ' (f₁ v₂ * f₀ v₁)` when they meet them in opposite
  orders.
* For an involutory Hopf algebra whose phase elements are trivial the framed contraction is a
  contraction `Kuperberg.IsValue.codeValue` of Kuperberg's rule for involutory Hopf algebras.
* The normalisations `μ_R(e_R) = μ_R(e_L) = μ_L(e_R) = 1` of the source hold for the twisted
  integrals of index `0` and `1`.
* The scalar does not depend on the order of the lower circles or of the upper circles, on the
  names of the crossings, on the basis when every crossing lies once on a lower and once on an
  upper circle, and for as many lower as upper circles not on the normalised pair of right
  integrals.
* The two-point isotopy for two circles which meet nowhere else: two crossings met in the same
  order, which carry `S^(2i) T^s` and `S^(2i+1) T^s`, contribute like no crossing.
* Values on Sweedler's four-dimensional Hopf algebra, for every normalised pair of right
  integrals: codes with one crossing have the values `1` and `-1 = q`; codes with two crossings
  which the two circles meet in the same order have the value `2`, the trace of the antipode,
  or `-2`, and the value `0` when the circles meet them in opposite orders.

The scalar of a framed Heegaard diagram, `Kuperberg.IsFramedValue`:

* A manifold with a diagram which has a scalar is compact, connected and without boundary, the
  frame field is a framing for its orientation, and the diagram has numbers for it. So no
  diagram on the Euclidean space or on the empty manifold has a scalar, and the same frame
  field gives none for the reversed orientation.
* Any normalised pair of right integrals and any basis compute the scalar from the numbers of
  the diagram. On a manifold modelled on `ℝ³` a framed diagram has at most one scalar: it is a
  function of the diagram, the contraction of its numbers. For one lower and one upper circle
  with one crossing it is `μ_{m'} (S^(n+1) T^t e_m)`; with two crossings it is
  `∑ μ_{m'} (f₀ v₁ * f₁ v₂)` when both circles meet them in the same order and
  `∑ μ_{m'} (f₁ v₂ * f₀ v₁)` when they meet them in opposite orders; on Sweedler's algebra
  two such diagrams with the same numbers have the scalars `2` and `0`.
* The rule of connected sums: the contraction of the disjoint union of two codes is the product
  of the two contractions; a diagram with two lower and two upper circles, in which the lower
  circle `i` and the upper circle `i` cross once, has the product of the two scalars
  `μ_{m'} (S^(n+1) T^t e_m)` as its scalar.
* Values for every finite-dimensional Hopf algebra: a diagram with one lower circle of total
  rotation `-1/2` and one upper circle of total rotation `1/2` has the scalar `Tr(S²)` when the
  circles do not meet, and `μ(a^{m'}) α^m(e)` for the total rotations `m - 1/2` and `1/2 - m'`;
  when the circles meet in two crossings in the same order, both with `n = -1` and `t = 0`, it
  has the scalar `Tr(S)`, with `n = -3` at one crossing `Tr(S⁻¹)`, and with `n = -2` the
  dimension. For the group algebra of a finite group `G` the first two are `|G|` and
  `#{g : g² = 1}`. The source finds these values for the product of the 2-sphere and the circle
  and for the real projective space; a framed diagram of the first manifold with the first
  numbers is in the example of genus one below, one of the second is not built here.
* The tilt acts: on Nichols' algebra `E(2)` of dimension eight, where the tilt is the square of
  the antipode, a diagram of two circles with two crossings, the second with `n = -2`, has the
  scalar `Tr(T) = 0` when `t = 1` at this crossing and the scalar `8` when `t = 0`.
* The identities of p. 34 on these diagrams: the dual Hopf algebra gives the same scalars
  `Tr(S²)` and `Tr(S)`, and the co-opposite Hopf algebra gives `Tr(S⁻¹)` to the numbers of the
  first combing of the projective space, which are those of the other combing.
* Moves of the source's proof of invariance, for every finite-dimensional Hopf algebra.
  Two-point isotopy: a diagram whose two circles meet in the same two crossings in the same
  order, with `n = 2i - 1` and `2i` and the same `t` at its two crossings, has the scalar `μ(a^{m'}) α^m(e)` of two circles which
  do not meet. Orientation reversal: two diagrams whose numbers differ as the source says for
  a lower or an upper circle run in the opposite direction (the opposite total rotation, the
  crossings in the reversed order, the first integers of its crossings changed by `2θ`) have
  the same scalars; the diagram on the Clifford torus and the same diagram with one of its
  circles reversed are such diagrams. Base point isotopy, for a lower circle with one
  crossing: two diagrams whose numbers differ as the source says when the base point passes the
  crossing (the integers `2m - 1`, `m - 1` in place of `-1`, `0`, and the total rotation of the
  upper circle less by one) have the same scalars. The rotation front spiral is the twist of the
  framing below.
* Example: the diagram of genus zero of the 3-sphere of unit quaternions with the framing
  `x ↦ (x i, x j, x k)` has the scalar `1`, for every finite-dimensional Hopf algebra, and no
  other.
* Example with a crossing: the diagram of genus one of the 3-sphere on the Clifford torus,
  framed by the quaternion frame turned by an explicit rotation, has total rotations `1/2`,
  `1/2` and `n = -1`, `t = 0` at its crossing; its scalar is `μ (e_L) = 1`, for every
  finite-dimensional Hopf algebra: the scalar of the diagram of genus zero of a homotopic
  framing, as invariance asks. The exponent `n` in place of `n + 1` would give `μ (S⁻¹ e_L)`,
  which is `-1` on Sweedler's algebra. The same diagram with its upper circle reversed has
  total rotations `1/2`, `-1/2` and `n = 0`, `t = 0`, and with its lower circle reversed
  instead total rotations `-1/2`, `1/2` and `n = -2`, `t = 0`; the scalars are
  `μ_L (S e_L) = 1` and `μ (S⁻¹ e) = 1`.
* Twisting the framing of a framed diagram about its first vector by `r` full turns, for a
  continuous function `r` with integer values at the base points and at the crossings, does not
  change the scalar, although it changes the exponents of the tilt at the crossings: a homotopy
  of the framing under which the numbers of the diagram change. Example: the diagram on the
  Clifford torus, twisted by `(x₀ - x₂) / √2`, has `n = -1`, `t = -2` at its crossing and the
  scalar `μ (T⁻² e_L) = μ (e_L) = 1`.
* For the one-dimensional Hopf algebra the scalar of every framed diagram is `1`.
* For an involutory Hopf algebra whose dimension is not zero in the field the scalar of a
  framed diagram is a value of Kuperberg's invariant for involutory Hopf algebras.

The relation `Kuperberg.IsFramedManifoldValue` between a framed manifold and the scalars of
the framed Heegaard diagrams which present its framing up to homotopy:

* A framed manifold with a value is compact, connected and without boundary and its frame field
  is a framing; the Euclidean space and the empty manifold have no value; a frame field with a
  value has none for the reversed orientation.
* The scalar of a framed diagram is a value for the frame field of the diagram when the diagram
  presents it; homotopic framings have the same values, for instance a framing and the framing
  twisted about its first vector by a continuous function.
* A framing presented by a diagram with one crossing has the value `μ_{m'} (S^(n+1) T^t e_m)`, and
  one presented by a diagram with two such pairs of circles the product of two such values;
  one presented by a diagram with the numbers above has the value `Tr(S²)`, or `Tr(S)`, and
  for the group algebra of a finite group `G` the value `|G|`, or `#{g : g² = 1}`.
* For the one-dimensional Hopf algebra every value is `1`; for an involutory Hopf algebra whose
  dimension is not zero in the field every value is a value of Kuperberg's invariant for
  involutory Hopf algebras.
* Diffeomorphisms: an orientation-preserving diffeomorphism carries values to values, so framed
  manifolds which are diffeomorphic, up to a homotopy of the framing, have the same values.
* Example: the 3-sphere of unit quaternions with the framing `x ↦ (x i, x j, x k)` has the
  value `1`, for every finite-dimensional Hopf algebra: the diagram of genus zero presents this
  framing. So has this framing twisted about its first vector by any continuous function. The
  negatively oriented frame field `x ↦ (-x i, -x j, -x k)` has no value.
* The diagram of genus zero framed by `x ↦ (i x, j x, k x)` has the scalar `1` too, but does
  not present this framing. The diagram on the Clifford torus is framed by a frame homotopic to
  `x ↦ (x i, x j, x k)` and has the scalar `1` as well, for every finite-dimensional Hopf
  algebra, as the invariance under homotopies of the framing asks.
* Genus one: the product of the 2-sphere and the circle, with the frame
  `Kuperberg.SphereCircle.frame`, is presented by its diagram of genus one, whose circles do not
  meet and have the total rotations `-1/2` and `1/2`; so it has the value `Tr(S²)` for every
  finite-dimensional Hopf algebra, `|G|` for the group algebra of a group `G` and `0` for
  Sweedler's algebra, whereas the 3-sphere has the value `1`.
* Symmetries of the source: the dual Hopf algebra gives the product of the 2-sphere and the
  circle the value of the algebra itself; for a tensor product of two Hopf algebras the scalar of
  a diagram is the product of the two scalars, and every value of a framed manifold is a product
  of values for the two.
* Group algebras: every value of every framed manifold is the number of homomorphisms to the
  group from the group which a Heegaard diagram of the manifold presents.
* The fan clauses of the presented position can be met with a circle: the solid torus of
  revolution in `ℝ³`, cut along a meridian disc, has a fan for the constant frame whose first
  vector is the direction of the axis. This frame of `ℝ³` has no value: a fan of one handlebody
  makes none.
* Any normalised pair of right integrals and any basis compute all values.
-/

namespace Kuperberg

open Hopf Hopf.Sweedler Coalgebra HopfAlgebra TensorProduct Module

section General

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
variable {ι : Type*} [Fintype ι]

/-- Value. The crossing map with both exponents `0` is the identity. -/
theorem crossingMap_zero_zero (P : IntegralPair k H) : crossingMap P 0 0 = LinearMap.id := by
  ext x
  simp [crossingMap]

/-- Value. The crossing map with exponents `1` and `0` is the antipode. -/
theorem crossingMap_one_zero (P : IntegralPair k H) : crossingMap P 1 0 = antipode k := by
  ext x
  simp [crossingMap]

/-- Value. The crossing map with exponents `2` and `0` is the square of the antipode, and the one
with exponents `-1` and `0` undoes the antipode. -/
theorem crossingMap_two_zero (P : IntegralPair k H) (x : H) :
    crossingMap P 2 0 x = antipode k (antipode k x) ∧
      crossingMap P (-1) 0 (antipode k x) = x := by
  constructor
  · simp [crossingMap, sq]
  · simp [crossingMap]

/-- Value. The crossing map with exponents `0` and `1` is the tilt. -/
theorem crossingMap_zero_one (P : IntegralPair k H) : crossingMap P 0 1 = tilt P := by
  ext x
  simp [crossingMap]

/-- Property. The crossing map with exponents `0` and `-t` undoes the crossing map with
exponents `0` and `t`: the negative powers of the tilt are the powers of its inverse. -/
theorem crossingMap_zero_neg_comp (P : IntegralPair k H) (t : ℤ) :
    crossingMap P 0 (-t) ∘ₗ crossingMap P 0 t = LinearMap.id := by
  have h : ∀ s : ℤ, crossingMap P 0 s = tiltPow P s := fun s => by
    ext x
    simp [crossingMap]
  rw [h, h, tiltPow_neg_comp]

/-- Value. The code without circles has the value `1`. -/
theorem framedContraction_empty (b : Basis ι k H) (P : IntegralPair k H) (n t : Fin 0 → ℤ) :
    framedContraction b P [] [] n t = 1 := by
  simp [framedContraction, contraction_empty]

/-- Value. One lower circle and one upper circle which do not meet: the counit of the twisted
co-integral times the value of the twisted integral at `1`. -/
theorem framedContraction_no_crossing (b : Basis ι k H) (P : IntegralPair k H) (m m' : ℤ)
    (n t : Fin 0 → ℤ) :
    framedContraction b P [(m, [])] [(m', [])] n t =
      counit (twistedCointegral P m) * twistedIntegral P m' 1 := by
  simp [framedContraction, contraction_no_crossing]

/-- Value. One lower circle and one upper circle with one crossing: the twisted integral of the
upper circle, applied to the image of the twisted co-integral of the lower circle under the map
of the crossing. -/
theorem framedContraction_one_crossing (b : Basis ι k H) (P : IntegralPair k H) (m m' : ℤ)
    (n t : Fin 1 → ℤ) :
    framedContraction b P [(m, [0])] [(m', [0])] n t =
      twistedIntegral P m' (crossingMap P (n 0) (t 0) (twistedCointegral P m)) := by
  simp [framedContraction, contraction_one_crossing]

/-- Value. One lower circle and one upper circle with two crossings, met in the same order by
both circles: in Sweedler notation `∑ μ' (f₀ v₁ * f₁ v₂)`, with `v` the twisted co-integral of
the lower circle, `μ'` the twisted integral of the upper circle and `f₀`, `f₁` the maps of the
two crossings. The first factor of the coproduct goes to the first crossing of the lower
circle. -/
theorem framedContraction_two_crossings (b : Basis ι k H) (P : IntegralPair k H) (m m' : ℤ)
    (n t : Fin 2 → ℤ) :
    framedContraction b P [(m, [0, 1])] [(m', [0, 1])] n t =
      twistedIntegral P m' (LinearMap.mul' k H
        (TensorProduct.map (crossingMap P (n 0) (t 0)) (crossingMap P (n 1) (t 1))
          (comul (twistedCointegral P m)))) := by
  simp [framedContraction, contraction_two_crossings]

/-- Value. One lower circle and one upper circle with two crossings, which the upper circle
meets in the order opposite to that of the lower circle: in Sweedler notation
`∑ μ' (f₁ v₂ * f₀ v₁)`. -/
theorem framedContraction_two_crossings_swap (b : Basis ι k H) (P : IntegralPair k H)
    (m m' : ℤ) (n t : Fin 2 → ℤ) :
    framedContraction b P [(m, [0, 1])] [(m', [1, 0])] n t =
      twistedIntegral P m' (LinearMap.mul' k H
        (TensorProduct.map (crossingMap P (n 1) (t 1)) (crossingMap P (n 0) (t 0))
          (TensorProduct.comm k H H (comul (twistedCointegral P m))))) := by
  simp [framedContraction, contraction_pair_swap]

/-- Value. The crossing map with a non-negative exponent `n` of the antipode: the `n`-fold
antipode after the power of the tilt. -/
theorem crossingMap_natCast (P : IntegralPair k H) (n : ℕ) (t : ℤ) (y : H) :
    crossingMap P n t y = (⇑(antipode k : H →ₗ[k] H))^[n] (tiltPow P t y) := by
  rw [crossingMap, LinearMap.comp_apply, LinearEquiv.coe_coe, antipodeEquiv_zpow_natCast_apply]

/-- Property. For an involutory Hopf algebra whose phase element is `1` and whose dual phase
element is the counit, the framed contraction is a contraction of Kuperberg's rule for
involutory Hopf algebras: every lower circle carries `e`, with its list of crossings,
every upper circle `μ`, and a crossing carries the identity when its exponent `n` is even and
the antipode when it is odd. The exponents `t` of the tilt play no role. -/
theorem framedContraction_eq_codeValue {X : Type*} [Fintype X] [DecidableEq X] (b : Basis ι k H)
    (P : IntegralPair k H) (hS : ∀ x : H, antipode k (antipode k x) = x)
    (ha : phaseElement P = 1) (hα : dualPhase P = counit) (lower upper : List (ℤ × List X))
    (n t : X → ℤ) :
    framedContraction b P lower upper n t =
      IsValue.codeValue b P.cointegral P.integral (lower.map Prod.snd)
        (upper.map Prod.snd) (fun p => if Even (n p) then 1 else -1) := by
  unfold framedContraction IsValue.codeValue
  simp only [List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => by simp [twistedCointegral_eq_of_counit hα]
  · exact List.map_congr_left fun c _ => by simp [twistedIntegral_eq_of_one ha]
  · funext p
    rw [crossingMap, tiltPow_eq_id (tilt_eq_id_of_involutory hS hα)
      (tiltInv_eq_id_of_involutory hS hα), antipodeEquiv_zpow_of_involutory hS]
    by_cases h : Even (n p) <;> simp [h]

/-- Property. The order of the circles does not matter for the scalar: the contraction of a
code is the same for every order of the list of lower circles and every order of the list of
upper circles, because the contributions of the circles are multiplied in the ground field. -/
theorem framedContraction_perm {X : Type*} [Fintype X] [DecidableEq X] (b : Basis ι k H)
    (P : IntegralPair k H) {lower lower' upper upper' : List (ℤ × List X)}
    (hl : lower.Perm lower') (hu : upper.Perm upper') (n t : X → ℤ) :
    framedContraction b P lower upper n t = framedContraction b P lower' upper' n t := by
  unfold framedContraction contraction circleWeight
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [((hl.map _).map _).prod_eq, ((hu.map _).map _).prod_eq]

/-- Property. Renumbering the lower and the upper circles of a code by permutations does not
change its scalar. With `Kuperberg.IsFramedHeegaardCode.reindex`: a framed Heegaard diagram
gives the same scalar for every order of its circles, so no ordering of the circles has to be
chosen for a Hopf algebra in vector spaces. -/
theorem framedContraction_ofFn_comp_perm {g c : ℕ} (b : Basis ι k H) (P : IntegralPair k H)
    (lower upper : Fin g → ℤ × List (Fin c)) (σ τ : Equiv.Perm (Fin g)) (n t : Fin c → ℤ) :
    framedContraction b P (List.ofFn (lower ∘ σ)) (List.ofFn (upper ∘ τ)) n t =
      framedContraction b P (List.ofFn lower) (List.ofFn upper) n t :=
  framedContraction_perm b P (σ.ofFn_comp_perm lower) (τ.ofFn_comp_perm upper) n t

/-- Value. The code of a diagram with one lower circle of total rotation `1/2`, one upper circle
of total rotation `1/2` and one crossing with `n = -1`, `t = 0`: the lower circle carries the
left co-integral `e_L = ∑ e₁ α(e₂)`, the upper circle the right integral `μ`, and the crossing
`S^(n+1)`, the identity; the value is `μ (e_L) = 1`. -/
theorem framedContraction_clifford (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(1, [0])] [(0, [0])] (fun _ : Fin 1 => 0) (fun _ => 0) = 1 := by
  rw [framedContraction_one_crossing, crossingMap_zero_zero, twistedIntegral_zero,
    LinearMap.id_apply, integral_twistedCointegral_one]

/-- Value. The code of a diagram with one lower circle of total rotation `1/2`, one upper circle
of total rotation `-1/2` and one crossing with `n = 0`, `t = 0`: the lower circle carries the
left co-integral `e_L = e_{1/2}`, the upper circle the left integral `μ_L = μ_{1/2}`, and the
crossing the antipode; the value is `μ_L (S e_L) = 1`, that of the code above, whose upper
circle runs in the other direction. -/
theorem framedContraction_clifford_upper_inv (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(1, [0])] [(1, [0])] (fun _ : Fin 1 => 1) (fun _ => 0) = 1 := by
  classical
  refine Eq.trans ?_ (framedContraction_clifford b P)
  simpa [Subsingleton.elim _ (0 : Fin 1)] using framedContraction_reverse_upper b P [(1, [0])]
    [] [] 0 [(0 : Fin 1)] (fun _ => 0) (fun _ => 0) (fun x => by simp [Subsingleton.elim x 0])

/-- Value. The code of a diagram with one lower circle of total rotation `-1/2`, one upper
circle of total rotation `1/2` and one crossing with `n = -2`, `t = 0`: the lower circle carries
the right co-integral `e = e_{-1/2}`, the upper circle the right integral `μ = μ_{-1/2}`, and
the crossing the inverse of the antipode; the value is `μ (S⁻¹ e) = 1`. -/
theorem framedContraction_clifford_lower_inv (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(0, [0])] [(0, [0])] (fun _ : Fin 1 => -1) (fun _ => 0) = 1 := by
  classical
  refine Eq.trans ?_ (framedContraction_clifford b P)
  simpa [Subsingleton.elim _ (0 : Fin 1)] using framedContraction_reverse_lower b P [] [] 1
    [(0 : Fin 1)] [(0, [0])] (fun _ => 0) (fun _ => 0) (fun x => by simp [Subsingleton.elim x 0])
    (fun x => by simp [Subsingleton.elim x 0])

/-- Property. The normalisations of the source, `μ_R(e_R) = μ_R(e_L) = μ_L(e_R) = 1`, hold for
the integrals of the rule: the right integrals `μ_R = μ` and `e_R = e` of a normalised pair,
which are the twisted integrals of index `0`, and the left integrals `μ_L = μ(· a)` and
`e_L = ∑ e₁ α(e₂)`, the twisted integrals of index `1`. -/
theorem twistedIntegral_twistedCointegral_normalised (P : IntegralPair k H) :
    twistedIntegral P 0 (twistedCointegral P 0) = 1 ∧
      twistedIntegral P 0 (twistedCointegral P 1) = 1 ∧
      twistedIntegral P 1 (twistedCointegral P 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twistedIntegral_zero, twistedCointegral_zero, P.integral_cointegral]
  · rw [twistedIntegral_zero, integral_twistedCointegral_one]
  · rw [twistedCointegral_zero, twistedIntegral_one_cointegral]

/-- Property (the choice of the basis is harmless). When every crossing lies on exactly one
lower circle and on exactly one upper circle, once, the framed contraction is the same for all
bases of the Hopf algebra. -/
theorem framedContraction_eq_of_basis [DecidableEq ι] {ι' X : Type*} [Fintype ι']
    [DecidableEq ι'] [Fintype X] [DecidableEq X] (b : Basis ι k H) (b' : Basis ι' k H)
    (P : IntegralPair k H) (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    framedContraction b P lower upper n t = framedContraction b' P lower upper n t := by
  unfold framedContraction
  refine contraction_eq_of_basis b b' _ _ _ (fun x => ?_) fun x => ?_
  · rw [← hl x]
    simp [List.count_flatten, List.map_map, Function.comp_def]
  · rw [← hu x]
    simp [List.map_map, Function.comp_def]

/-- Property (the names of the crossings are harmless). Renaming the crossings of a code
through a bijection does not change the framed contraction. -/
theorem framedContraction_map_equiv {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (b : Basis ι k H) (P : IntegralPair k H) (e : X ≃ Y)
    (lower upper : List (ℤ × List X)) (n t : Y → ℤ) :
    framedContraction b P (lower.map fun c => (c.1, c.2.map e))
        (upper.map fun c => (c.1, c.2.map e)) n t =
      framedContraction b P lower upper (n ∘ e) (t ∘ e) := by
  have h := contraction_map_equiv b e
    (lower.map fun c => (twistedCointegral P c.1, c.2))
    (upper.map fun c => (twistedIntegral P c.1, c.2)) fun p => crossingMap P (n p) (t p)
  simp only [List.map_map, Function.comp_def] at h
  simpa [framedContraction, List.map_map, Function.comp_def] using h

/-- Property (the rule of connected sums). The framed contraction of the disjoint union of two
codes, with crossings `X` and `Y`, is the product of the two framed contractions: the connected
sum of two framed diagrams has the circles and the crossings of both. -/
theorem framedContraction_sum {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (b : Basis ι k H) (P : IntegralPair k H)
    (lower₁ upper₁ : List (ℤ × List X)) (n₁ t₁ : X → ℤ)
    (lower₂ upper₂ : List (ℤ × List Y)) (n₂ t₂ : Y → ℤ) :
    framedContraction b P
        ((lower₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          lower₂.map fun c => (c.1, c.2.map Sum.inr))
        ((upper₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          upper₂.map fun c => (c.1, c.2.map Sum.inr))
        (Sum.elim n₁ n₂) (Sum.elim t₁ t₂) =
      framedContraction b P lower₁ upper₁ n₁ t₁ * framedContraction b P lower₂ upper₂ n₂ t₂ := by
  have h := contraction_sum b (lower₁.map fun c => (twistedCointegral P c.1, c.2))
    (upper₁.map fun c => (twistedIntegral P c.1, c.2)) (fun p => crossingMap P (n₁ p) (t₁ p))
    (lower₂.map fun c => (twistedCointegral P c.1, c.2))
    (upper₂.map fun c => (twistedIntegral P c.1, c.2)) (fun p => crossingMap P (n₂ p) (t₂ p))
  simp only [List.map_map, Function.comp_def] at h
  have hf : (fun p : X ⊕ Y => crossingMap P (Sum.elim n₁ n₂ p) (Sum.elim t₁ t₂ p)) =
      Sum.elim (fun p => crossingMap P (n₁ p) (t₁ p)) (fun p => crossingMap P (n₂ p) (t₂ p)) := by
    funext p
    cases p <;> rfl
  simp only [framedContraction, List.map_append, List.map_map, Function.comp_def, hf]
  exact h

/-- Value. Two lower and two upper circles, with one crossing of the first lower and the first
upper circle and one crossing of the second lower and the second upper circle: the product of
the values of the two codes with one crossing. -/
theorem framedContraction_two_pairs (b : Basis ι k H) (P : IntegralPair k H) (m m' : Fin 2 → ℤ)
    (n t : Fin 2 → ℤ) :
    framedContraction b P [(m 0, [0]), (m 1, [1])] [(m' 0, [0]), (m' 1, [1])] n t =
      twistedIntegral P (m' 0) (crossingMap P (n 0) (t 0) (twistedCointegral P (m 0))) *
        twistedIntegral P (m' 1) (crossingMap P (n 1) (t 1) (twistedCointegral P (m 1))) := by
  have h1 := framedContraction_sum b P [(m 0, [(0 : Fin 1)])] [(m' 0, [(0 : Fin 1)])]
    (fun _ => n 0) (fun _ => t 0) [(m 1, [(0 : Fin 1)])] [(m' 1, [(0 : Fin 1)])]
    (fun _ => n 1) (fun _ => t 1)
  have h2 := framedContraction_map_equiv b P (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    ([(m 0, [Sum.inl (0 : Fin 1)])] ++ [(m 1, [Sum.inr (0 : Fin 1)])])
    ([(m' 0, [Sum.inl (0 : Fin 1)])] ++ [(m' 1, [Sum.inr (0 : Fin 1)])]) n t
  have hn : n ∘ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) =
      Sum.elim (fun _ => n 0) (fun _ => n 1) := by
    funext p
    rcases p with p | p <;> fin_cases p <;> rfl
  have ht : t ∘ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) =
      Sum.elim (fun _ => t 0) (fun _ => t 1) := by
    funext p
    rcases p with p | p <;> fin_cases p <;> rfl
  rw [hn, ht] at h2
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h1 h2
  rw [h1, framedContraction_one_crossing, framedContraction_one_crossing] at h2
  rw [← h2]
  rfl

/-- Property (two-point isotopy, for two circles which meet nowhere else). Let one lower and
one upper circle meet in two crossings, in the same order. If one crossing carries
`S^(2i) T^s` and the other one `S^(2i+1) T^s`, the contraction is that of the two circles
without crossings: after the tilt is removed by the rotation move it is, in Sweedler notation
for the twisted co-integral `v` of the lower circle, the twisted integral of the upper circle
at `∑ S^(2i+1) (v₁) S^(2i) (v₂) = S^(2i) (∑ S (v₁) v₂) = ε (v) 1`, or at
`∑ S^(2i) (v₁) S^(2i+1) (v₂) = S^(2i) (∑ v₁ S (v₂)) = ε (v) 1`. -/
theorem framedContraction_digon (b : Basis ι k H) (P : IntegralPair k H) (m m' i s : ℤ)
    (n t : Fin 2 → ℤ)
    (hn : n 0 = 2 * i ∧ n 1 = 2 * i + 1 ∨ n 0 = 2 * i + 1 ∧ n 1 = 2 * i) (ht : ∀ x, t x = s)
    (n' t' : Fin 0 → ℤ) :
    framedContraction b P [(m, [0, 1])] [(m', [0, 1])] n t =
      framedContraction b P [(m, [])] [(m', [])] n' t' := by
  have h0 : framedContraction b P [(m, [0, 1])] [(m', [0, 1])] n t =
      framedContraction b P [(m, [0, 1])] [(m', [0, 1])] n fun _ => 0 := by
    rw [← framedContraction_add_lower b P [(m, [(0 : Fin 2), 1])] [(m', [0, 1])] n t
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
      (c := (m, [0, 1])) (by simp) (-s)]
    congr 1
    funext x
    fin_cases x <;> simp [ht]
  have key : ∀ x y : H, (antipodeEquiv k H ^ (2 * i + 1)) x * (antipodeEquiv k H ^ (2 * i)) y =
      (antipodeEquiv k H ^ (2 * i)) (antipode k x * y) := fun x y => by
    rw [antipodeEquiv_zpow_two_mul_mul, zpow_add_one, LinearEquiv.mul_apply,
      antipodeEquiv_apply]
  have key' : ∀ x y : H, (antipodeEquiv k H ^ (2 * i)) x * (antipodeEquiv k H ^ (2 * i + 1)) y =
      (antipodeEquiv k H ^ (2 * i)) (x * antipode k y) := fun x y => by
    rw [antipodeEquiv_zpow_two_mul_mul, zpow_add_one, LinearEquiv.mul_apply,
      antipodeEquiv_apply]
  rw [h0, framedContraction_two_crossings, framedContraction_no_crossing,
    ← (ℛ k (twistedCointegral P m)).eq]
  obtain ⟨hn0, hn1⟩ | ⟨hn0, hn1⟩ := hn
  · simp only [hn0, hn1, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, crossingMap,
      LinearMap.comp_apply, tiltPow_zero, LinearMap.id_apply, LinearEquiv.coe_coe, key']
    rw [← map_sum, ← map_sum, sum_mul_antipode_eq_smul, map_smul, antipodeEquiv_zpow_one,
      map_smul, smul_eq_mul]
  · simp only [hn0, hn1, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, crossingMap,
      LinearMap.comp_apply, tiltPow_zero, LinearMap.id_apply, LinearEquiv.coe_coe, key]
    rw [← map_sum, ← map_sum, sum_antipode_mul_eq_smul, map_smul, antipodeEquiv_zpow_one,
      map_smul, smul_eq_mul]

end General

section Smul

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Property. Passing from a normalised pair `(μ, e)` of right integrals to the pair
`(s • μ, r • e)` multiplies the contraction of a framed code by one factor for every circle: the
twisted co-integrals are rescaled by `r`, the twisted integrals by `s`, and the crossing maps do
not change. -/
theorem framedContraction_smul_smul [Module.Finite k H] (b : Basis ι k H)
    (P Q : IntegralPair k H) {r s : k} (hμ : Q.integral = s • P.integral)
    (he : Q.cointegral = r • P.cointegral) (lower upper : List (ℤ × List X)) (n t : X → ℤ) :
    framedContraction b Q lower upper n t =
      r ^ lower.length * s ^ upper.length * framedContraction b P lower upper n t := by
  have h1 : ∀ m : ℤ, twistedCointegral Q m = r • twistedCointegral P m :=
    twistedCointegral_eq_smul P Q he
  have h2 : ∀ m : ℤ, twistedIntegral Q m = s • twistedIntegral P m :=
    twistedIntegral_eq_smul P Q hμ
  have h3 : ∀ n t : ℤ, crossingMap Q n t = crossingMap P n t := by
    intro n t
    rw [crossingMap, crossingMap, tiltPow_eq Q P]
  unfold framedContraction contraction circleWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [h1, h2, h3, List.map_map, Function.comp_def, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  rw [prod_map_const_mul, prod_map_const_mul]
  ring

/-- Property. The contraction of a framed code with as many lower as upper circles is the same
for all normalised pairs of right integrals. -/
theorem framedContraction_eq_of_pair [Module.Finite k H] (b : Basis ι k H)
    (P Q : IntegralPair k H) (lower upper : List (ℤ × List X))
    (h : lower.length = upper.length) (n t : X → ℤ) :
    framedContraction b Q lower upper n t = framedContraction b P lower upper n t := by
  obtain ⟨c, hc, hμ, he⟩ := P.exists_smul Q
  rw [framedContraction_smul_smul b P Q hμ he, h, ← mul_pow, inv_mul_cancel₀ hc, one_pow,
    one_mul]

end Smul

section Sweedler

variable {k : Type*} [Field k]

/-- Value. On Sweedler's algebra the crossing map with a non-negative exponent `n` of the
antipode and any exponent of the tilt is the `n`-fold antipode. -/
theorem crossingMap_sweedler (P : IntegralPair k (Sweedler k)) (n : ℕ) (t : ℤ)
    (y : Sweedler k) :
    crossingMap P n t y = (⇑(antipode k : Sweedler k →ₗ[k] Sweedler k))^[n] y := by
  rw [crossingMap_natCast, tiltPow_sweedler P t]
  rfl

/-- Value. The code with one crossing in which both circles carry the right integrals (the
total rotations are `-1/2` on the lower circle and `1/2` on the upper circle) and both exponents
at the crossing are `0`. Its value is `μ e = 1`. -/
theorem framedContraction_sweedler_right (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(0, [0])] [(0, [0])] (fun _ : Fin 1 => 0)
      (fun _ => 0) = 1 := by
  rw [framedContraction_one_crossing, crossingMap_zero_zero]
  simp [P.integral_cointegral]

/-- Value. The code with one crossing in which both circles carry the left integrals (the total
rotations are `1/2` on the lower circle and `-1/2` on the upper circle) and the crossing carries
the antipode. Its value is `1`. -/
theorem framedContraction_sweedler_left (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(1, [0])] [(1, [0])] (fun _ : Fin 1 => 1)
      (fun _ => 0) = 1 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_one_crossing, crossingMap_one_zero,
    (twistedCointegral_one_sweedler _ rfl).1, twistedIntegral_one_sweedler _ rfl]
  simp

/-- Value. The code with one crossing in which both circles carry the right integrals and the
crossing carries the square of the antipode. Its value is `q = -1`: a change of the exponent of
the antipode by `2` at one crossing changes the value. -/
theorem framedContraction_sweedler_sq (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(0, [0])] [(0, [0])] (fun _ : Fin 1 => 2)
      (fun _ => 0) = -1 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_one_crossing, (crossingMap_two_zero _ _).1]
  simp

/-- Value. The code with one crossing in which the lower circle carries the right co-integral,
the upper circle the left integral and the crossing the fourth power of the antipode. Its value
is `1`. -/
theorem framedContraction_sweedler_mixed (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(0, [0])] [(1, [0])] (fun _ : Fin 1 => 4)
      (fun _ => 0) = 1 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_one_crossing, twistedIntegral_one_sweedler _ rfl]
  have h := crossingMap_sweedler (sweedlerPair k) 4 0
  simp only [Nat.cast_ofNat] at h
  simp [h, antipode_apply]

/-- Value. A code with a non-zero exponent of the tilt: one crossing, the left integrals on the
circles and the exponents `5` and `1` at the crossing. Its value is `1`. -/
theorem framedContraction_sweedler_tilt (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(1, [0])] [(1, [0])] (fun _ : Fin 1 => 5)
      (fun _ => 1) = 1 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_one_crossing, twistedIntegral_one_sweedler _ rfl,
    (twistedCointegral_one_sweedler _ rfl).1]
  have h := crossingMap_sweedler (sweedlerPair k) 5 1
  simp only [Nat.cast_ofNat] at h
  simp [h, antipode_apply]

/-- Value. On Sweedler's algebra the code of the diagram of genus one of the 3-sphere on the
Clifford torus (`Kuperberg.isFramedHeegaardCode_clifford`: total rotations `1/2` and `1/2`,
`n = -1` and `t = 0` at the crossing) has the value `1`. With the exponent `n = -1` in place of
`n + 1 = 0` the inverse of the antipode would multiply the left co-integral by `q⁻¹ = -1`, and
the value would be `-1`: not the value `1` of the sphere. -/
theorem framedContraction_sweedler_clifford (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(1, [0])] [(0, [0])] (fun _ : Fin 1 => 0)
        (fun _ => 0) = 1 ∧
      framedContraction Sweedler.basis P [(1, [0])] [(0, [0])] (fun _ : Fin 1 => -1)
        (fun _ => 0) = -1 := by
  refine ⟨framedContraction_clifford _ P, ?_⟩
  obtain ⟨-, h2⟩ := antipode_twistedCointegral_sweedler P
  rw [dualPhase_phaseElement_sweedler] at h2
  have h3 : (antipodeEquiv k (Sweedler k)).symm (twistedCointegral P 1) = -P.cointegral := by
    rw [LinearEquiv.symm_apply_eq]
    change twistedCointegral P 1 = antipode k (-P.cointegral)
    rw [map_neg, h2, neg_smul, one_smul, neg_neg]
  rw [framedContraction_one_crossing, crossingMap, tiltPow_zero, LinearMap.comp_id,
    zpow_neg_one, twistedIntegral_zero]
  change P.integral ((antipodeEquiv k (Sweedler k)).symm (twistedCointegral P 1)) = -1
  rw [h3, map_neg, P.integral_cointegral]

/-- Value. A code with one lower and one upper circle and two crossings which the two circles
meet in the same order; both circles carry the left integrals (the total rotations are `1/2`
on the lower circle and `-1/2` on the upper circle) and the exponents of the antipode are `1`
and `3`. Its value is `2`, the trace of the antipode of Sweedler's algebra. -/
theorem framedContraction_sweedler_two_crossings (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(1, [0, 1])] [(1, [0, 1])] ![1, 3] ![0, 0] = 2 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_two_crossings, twistedIntegral_one_sweedler _ rfl,
    (twistedCointegral_one_sweedler _ rfl).1]
  have h := crossingMap_sweedler (sweedlerPair k) 3 0
  simp only [Nat.cast_ofNat] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, crossingMap_one_zero]
  simp [h, antipode_apply, map_add]
  ring

/-- Value. The trace of the antipode of Sweedler's algebra is `2`. -/
theorem trace_antipode_sweedler :
    LinearMap.trace k (Sweedler k) (antipode k) = 2 := by
  rw [LinearMap.trace_eq_matrix_trace k Sweedler.basis, Matrix.trace, Fin.sum_univ_four]
  simp [LinearMap.toMatrix_apply, Sweedler.basis_repr, antipode_apply]
  ring

/-- Value. The same two circles with the exponent `0` of the antipode at both crossings: the
value is `-2 = q` times the trace of the antipode. -/
theorem framedContraction_sweedler_two_crossings_neg (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(1, [0, 1])] [(1, [0, 1])] ![0, 0] ![0, 0] = -2 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_two_crossings, twistedIntegral_one_sweedler _ rfl,
    (twistedCointegral_one_sweedler _ rfl).1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, crossingMap_zero_zero]
  simp [map_add]
  ring

/-- Fails. The order of the crossings on the circles matters: when the two circles of the code
with the value `2` above meet their two crossings in opposite orders, the value is `0`. A
contraction in which the factors of the coproduct went to the crossings of the lower circle
against its direction would exchange the two values. -/
theorem framedContraction_sweedler_two_crossings_opposite (P : IntegralPair k (Sweedler k)) :
    framedContraction Sweedler.basis P [(1, [0, 1])] [(1, [1, 0])] ![1, 3] ![0, 0] = 0 := by
  rw [framedContraction_eq_of_pair Sweedler.basis (sweedlerPair k) P _ _ (by rfl),
    framedContraction_two_crossings_swap, twistedIntegral_one_sweedler _ rfl,
    (twistedCointegral_one_sweedler _ rfl).1]
  have h := crossingMap_sweedler (sweedlerPair k) 3 0
  simp only [Nat.cast_ofNat] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, crossingMap_one_zero]
  simp [h, antipode_apply, map_add]

end Sweedler

end Kuperberg

namespace Kuperberg

open scoped Manifold ContDiff
open Module HopfAlgebra

section Diagram

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {z : k}

/-- Property. A diagram with a scalar has numbers for the frame field: it is a framed Heegaard
diagram. -/
theorem IsFramedValue.exists_isFramedHeegaardCode (h : IsFramedValue k H o F H₁ H₂ α β z) :
    ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
      IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t := by
  obtain ⟨-, -, P, m, b, c, lower, upper, n, t, el, mu, hcode, -⟩ := h
  exact ⟨c, lower, upper, n, t, hcode⟩

/-- Property. The frame field of a diagram with a scalar is a framing of the manifold for its
orientation: a continuous field of positive frames. -/
theorem IsFramedValue.isFraming (h : IsFramedValue k H o F H₁ H₂ α β z) :
    Manifold.IsFraming o F := by
  obtain ⟨c, lower, upper, n, t, hcode⟩ := h.exists_isFramedHeegaardCode
  exact hcode.1

/-- Property. The circles of a diagram with a scalar form a Heegaard diagram on the two pieces:
these are handlebodies of the genus of the diagram which cover the manifold and meet in their
common boundary surface. -/
theorem IsFramedValue.isHeegaardDiagram (h : IsFramedValue k H o F H₁ H₂ α β z) :
    Manifold3.IsHeegaardDiagram g H₁ H₂ α β := by
  obtain ⟨c, lower, upper, n, t, hcode⟩ := h.exists_isFramedHeegaardCode
  exact hcode.2.1

/-- Non-example. For a frame field which is not a framing of the manifold for its orientation
no diagram has a scalar. -/
theorem not_isFramedValue_of_not_isFraming (h : ¬ Manifold.IsFraming o F) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) : ¬ IsFramedValue k H o F H₁ H₂ α β z :=
  fun hz => h hz.isFraming

/-- Property. A manifold with a diagram which has a scalar is connected, because it has a
Heegaard splitting. -/
theorem IsFramedValue.connectedSpace (h : IsFramedValue k H o F H₁ H₂ α β z) :
    ConnectedSpace M := by
  obtain ⟨c, lower, upper, n, t, hcode⟩ := h.exists_isFramedHeegaardCode
  exact hcode.2.1.isHeegaardSplitting.connectedSpace

/-- Non-example. When a diagram has a scalar for a frame field and an orientation, no diagram
has one for the same frame field and the reversed orientation: the frame field is not a framing
for it. -/
theorem IsFramedValue.not_neg (h : IsFramedValue k H o F H₁ H₂ α β z) {g' : ℕ}
    (H₁' H₂' : Set M) (α' β' : Fin g' → Circle → M) (z' : k) :
    ¬ IsFramedValue k H (-o) F H₁' H₂' α' β' z' := by
  intro h'
  have := h.connectedSpace
  exact h.isFraming.not_neg h'.isFraming

/-- Non-example. On a manifold that is not compact no diagram has a scalar. -/
theorem not_isFramedValue_of_not_compactSpace (h : ¬ CompactSpace M)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) : ¬ IsFramedValue k H o F H₁ H₂ α β z :=
  fun hz => h hz.1

/-- Non-example. On a manifold with a boundary point no diagram has a scalar. -/
theorem not_isFramedValue_of_mem_boundary {x : M} (h : x ∈ I.boundary M)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) : ¬ IsFramedValue k H o F H₁ H₂ α β z := by
  intro hz
  have hb : BoundarylessManifold I M := hz.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

/-- Property. The numbers of a framed Heegaard diagram of a closed manifold give its scalar:
for any normalised pair of right integrals and any basis, the contraction in which the lower
circle of total rotation `θ` has the index `m` with `m - 1/2 = θ`, the upper circle of total
rotation `θ` the index `m` with `m - 1/2 = -θ`, and a crossing the exponent `n + 1` of the
antipode. -/
theorem IsFramedValue.of_isFramedHeegaardCode [CompactSpace M] [BoundarylessManifold I M]
    (P : IntegralPair k H) {m : ℕ} (b : Basis (Fin m) k H) {c : ℕ}
    {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {el mu : Fin g → ℤ}
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1)
    (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) :
    IsFramedValue k H o F H₁ H₂ α β
      (framedContraction b P (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t) :=
  ⟨inferInstance, inferInstance, P, m, b, c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩

/-- Property (the choices of integrals and basis are harmless). Fix a normalised pair `P₀` of
right integrals of `H` and a basis `b₀`. The scalars of a diagram of a closed manifold are
exactly the contractions of its numbers computed with `P₀` and `b₀`: another pair is
`(c • μ₀, c⁻¹ • e₀)`, a diagram has as many lower as upper circles, and every crossing lies once
on a lower and once on an upper circle. -/
theorem isFramedValue_iff_of_integrals [CompactSpace M] [BoundarylessManifold I M]
    (P₀ : IntegralPair k H) {m₀ : ℕ} (b₀ : Basis (Fin m₀) k H)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔ ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c))
      (n t : Fin c → ℤ) (el mu : Fin g → ℤ),
      IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t ∧
      (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
      z = framedContraction b₀ P₀ (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  constructor
  · rintro ⟨-, -, P, m, b, c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩
    refine ⟨c, lower, upper, n, t, el, mu, hcode, hel, hmu, ?_⟩
    obtain ⟨ε, hε⟩ := exists_isHeegaardCode_of_isFramedHeegaardCode hcode
    rw [framedContraction_eq_of_pair b P₀ P _ _ (by rw [List.length_ofFn, List.length_ofFn])]
    refine framedContraction_eq_of_basis b b₀ P₀ _ _ _ t ?_ ?_
    · simpa [List.map_ofFn, Function.comp_def] using hε.count_lower
    · simpa [List.map_ofFn, Function.comp_def] using hε.count_upper
  · rintro ⟨c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩
    exact IsFramedValue.of_isFramedHeegaardCode P₀ b₀ hcode hel hmu

/-- Property (the ordering of the circles is harmless). The scalars of a framed Heegaard diagram
do not depend on the order of its circles: the diagram with its lower circles renumbered by a
permutation `σ` and its upper circles by a permutation `τ` has the same scalars. So every
ordering of the circles serves as the sign-ordering of the source, whose sign is `1` for a Hopf
algebra over a field. -/
theorem isFramedValue_comp_perm_iff (σ τ : Equiv.Perm (Fin g)) :
    IsFramedValue k H o F H₁ H₂ (α ∘ σ) (β ∘ τ) z ↔ IsFramedValue k H o F H₁ H₂ α β z := by
  have key : ∀ {α' β' : Fin g → Circle → M} (σ' τ' : Equiv.Perm (Fin g)),
      IsFramedValue k H o F H₁ H₂ α' β' z → IsFramedValue k H o F H₁ H₂ (α' ∘ σ') (β' ∘ τ') z := by
    rintro α' β' σ' τ' ⟨hc, hb, P, m, b, c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩
    exact ⟨hc, hb, P, m, b, c, lower ∘ σ', upper ∘ τ', n, t, el ∘ σ', mu ∘ τ',
      hcode.reindex σ' τ', fun i => hel (σ' i), fun j => hmu (τ' j),
      (framedContraction_ofFn_comp_perm b P (fun i => (el i, (lower i).2))
        (fun j => (mu j, (upper j).2)) σ' τ' (fun x => n x + 1) t).symm⟩
  refine ⟨fun h => ?_, key σ τ⟩
  have h' := key σ.symm τ.symm h
  rwa [Function.comp_assoc, Function.comp_assoc, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Function.comp_id, Function.comp_id] at h'

/-- Property (twisting the framing does not change the scalar). Let `r` be a continuous function
on the manifold which takes integer values at the base points of the circles and at the
crossings of a framed Heegaard diagram, and twist the framing `F = (b₁, b₂, b₃)` about its
first vector by `r` full turns: `F'` is
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`, a framing homotopic to `F`.
Then every scalar of the diagram for `F` is a scalar of the diagram for `F'`. The second
integers of the crossings change, by an integer for each lower circle and an integer for each
upper circle (`Kuperberg.IsFramedHeegaardCode.exists_twistFrame`), but the tilt is an
automorphism of the Hopf algebra which fixes the twisted integrals and co-integrals, so the
contraction is the same: the rotation move of the source on every circle. -/
theorem IsFramedValue.twist (h : IsFramedValue k H o F H₁ H₂ α β z) {r : M → ℝ}
    (hr : Continuous r) {a b : Fin g → ℤ} (ha : ∀ i, r (α i 1) = a i)
    (hb : ∀ j, r (β j 1) = b j) (hx : ∀ i j x y, α i x = β j y → ∃ c : ℤ, r (α i x) = c)
    {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF' : ∀ p v, F' p v = F p (planeTurnVec (r p) v)) :
    IsFramedValue k H o F' H₁ H₂ α β z := by
  rw [eq_twistFrame_of_forall_apply hF']
  exact h.twistFrame hr ha hb hx

/-- Property (the involutory case gives back Kuperberg's invariant for involutory Hopf
algebras). Let the Hopf algebra be involutory, of a dimension which is not zero in the field.
Then the scalar of a framed Heegaard diagram of a manifold is a value of Kuperberg's invariant
for involutory Hopf algebras (`Kuperberg.IsValue`) of the manifold with its orientation: the
twisted integrals are the integrals, the tilt is the identity, a crossing carries the identity
or the antipode according to the parity of its first integer, which is its sign, and the
framing plays no part. -/
theorem IsFramedValue.isValue (h : IsFramedValue k H o F H₁ H₂ α β z)
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) : IsValue k H o z :=
  h.isValue_of_isInvolutory hS hd

end Diagram

section Unique

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {z z' : k}

/-- Property (the scalar is a function of the framed diagram). On a manifold modelled on `ℝ³`
a framed Heegaard diagram has at most one scalar: the numbers of the diagram are determined up
to the names of the crossings (`Kuperberg.IsFramedHeegaardCode.exists_equiv`), and the
contraction does not depend on these names, on the pair of integrals and on the basis. -/
theorem IsFramedValue.unique (h : IsFramedValue k H o F H₁ H₂ α β z)
    (h' : IsFramedValue k H o F H₁ H₂ α β z') : z = z' := by
  have hc : CompactSpace M := h.1
  have hb : BoundarylessManifold (𝓡 3) M := h.2.1
  obtain ⟨-, -, P, m, b, c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩ := h
  obtain ⟨c', lower', upper', n', t', el', mu', hcode', hel', hmu', rfl⟩ :=
    (isFramedValue_iff_of_integrals P b o F H₁ H₂ α β z').1 h'
  obtain ⟨e, hl, hu, hnt⟩ := hcode.exists_equiv hcode'
  have h1 : el' = el := by
    funext i
    have h2 := hel' i
    rw [hl i, ← hel i] at h2
    exact_mod_cast sub_left_injective h2
  have h2 : mu' = mu := by
    funext j
    have h3 := hmu' j
    rw [hu j, ← hmu j] at h3
    exact_mod_cast sub_left_injective h3
  have h3 : n' ∘ e = n := funext fun x => (hnt x).1
  have h4 : t' ∘ e = t := funext fun x => (hnt x).2
  have h5 := framedContraction_map_equiv b P e (List.ofFn fun i => (el i, (lower i).2))
    (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n' x + 1) t'
  rw [show (fun x => n' x + 1) ∘ e = fun x => n x + 1 by rw [← h3]; rfl, h4] at h5
  rw [← h5, h1, h2]
  congr 1
  · simp [List.map_ofFn, Function.comp_def, hl]
  · simp [List.map_ofFn, Function.comp_def, hu]

/-- Value (from the numbers to the scalar). On a closed manifold modelled on `ℝ³` the scalar
of a framed diagram with the numbers `lower`, `upper`, `n`, `t` is the contraction of these
numbers, with the exponent `n + 1` of the antipode, for any normalised pair of right integrals
and any basis, and nothing else: the lower
circle of total rotation `θ` has the index `m` with `m - 1/2 = θ` and the upper circle of total
rotation `θ` the index `m` with `m - 1/2 = -θ`. -/
theorem isFramedValue_iff_of_isFramedHeegaardCode [CompactSpace M]
    [BoundarylessManifold (𝓡 3) M] (P : IntegralPair k H) {m : ℕ} (b : Basis (Fin m) k H)
    {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {el mu : Fin g → ℤ}
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1)
    (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = framedContraction b P (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t :=
  ⟨fun h => h.unique (IsFramedValue.of_isFramedHeegaardCode P b hcode hel hmu),
    fun h => h ▸ IsFramedValue.of_isFramedHeegaardCode P b hcode hel hmu⟩

/-- Value (one lower and one upper circle with one crossing). If the lower circle has the total
rotation `m - 1/2`, the upper circle the total rotation `1/2 - m'` and the crossing the integers
`n` and `t`, the scalar of the diagram is `μ_{m'} (S^(n+1) T^t e_m)`: the twisted integral of the
upper circle at the image of the twisted co-integral of the lower circle under the map
`Kuperberg.crossingMap` of the crossing. -/
theorem isFramedValue_iff_of_one_crossing [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 1 → Circle → M} {n t : Fin 1 → ℤ} {m m' : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (m' : ℝ), [(0 : Fin 1)])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = twistedIntegral P m' (crossingMap P (n 0 + 1) (t 0) (twistedCointegral P m)) := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => m) (mu := fun _ => m') (fun _ => rfl) (fun _ => by ring)]
  simp [framedContraction_one_crossing]

/-- Value (two crossings which both circles meet in the same order). For one lower circle of
total rotation `m - 1/2` and one upper circle of total rotation `1/2 - m'` which both meet the
crossings `0`, `1` in this order, the scalar is `∑ μ_{m'} (f₀ v₁ * f₁ v₂)` in Sweedler notation,
with `v = e_m` and `f₀`, `f₁` the maps `S^(n+1) T^t` of the two crossings: the factors of the
coproduct go to the crossings of the lower circle along its direction, and the product runs
along the upper circle. -/
theorem isFramedValue_iff_of_two_crossings [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 1 → Circle → M} {n t : Fin 2 → ℤ} {m m' : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2 - (m' : ℝ), [(0 : Fin 2), 1])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = twistedIntegral P m' (LinearMap.mul' k H
        (TensorProduct.map (crossingMap P (n 0 + 1) (t 0)) (crossingMap P (n 1 + 1) (t 1))
          (Coalgebra.comul (twistedCointegral P m)))) := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => m) (mu := fun _ => m') (fun _ => rfl) (fun _ => by ring)]
  simp [framedContraction_two_crossings]

/-- Value (two crossings which the circles meet in opposite orders). As before, but the upper
circle meets the crossing `1` first: the scalar is `∑ μ_{m'} (f₁ v₂ * f₀ v₁)`. -/
theorem isFramedValue_iff_of_two_crossings_swap [CompactSpace M]
    [BoundarylessManifold (𝓡 3) M] (P : IntegralPair k H) {α β : Fin 1 → Circle → M}
    {n t : Fin 2 → ℤ} {m m' : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2 - (m' : ℝ), [(1 : Fin 2), 0])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = twistedIntegral P m' (LinearMap.mul' k H
        (TensorProduct.map (crossingMap P (n 1 + 1) (t 1)) (crossingMap P (n 0 + 1) (t 0))
          (TensorProduct.comm k H H (Coalgebra.comul (twistedCointegral P m))))) := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => m) (mu := fun _ => m') (fun _ => rfl) (fun _ => by ring)]
  simp [framedContraction_two_crossings_swap]

/-- Value (two pairs of circles; the rule of connected sums). Let a framed diagram have two
lower and two upper circles, and let the lower circle `i` and the upper circle `i` cross once,
with no other crossings: the code of a connected sum of two diagrams with one crossing. Its
scalar is the product of the scalars `μ_{m'} (S^(n+1) T^t e_m)` of the two pairs, as the source
states for connected sums (p. 34). -/
theorem isFramedValue_iff_of_two_pairs [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 2 → Circle → M} {n t m m' : Fin 2 → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun i => ((m i : ℝ) - 1 / 2, [i]))
      (fun j => (1 / 2 - (m' j : ℝ), [j])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = twistedIntegral P (m' 0) (crossingMap P (n 0 + 1) (t 0) (twistedCointegral P (m 0))) *
        twistedIntegral P (m' 1)
          (crossingMap P (n 1 + 1) (t 1) (twistedCointegral P (m 1))) := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := m) (mu := m') (fun _ => rfl) (fun _ => by ring)]
  simp [framedContraction_two_pairs]

/-- Value (two circles which do not meet; the source's formula `μ_R(a^n) e_R(α^k)`, p. 34). For
one lower circle of total rotation `m - 1/2` and one upper circle of total rotation `1/2 - m'`
without crossings the scalar is `μ(a^{m'}) α^m(e)`: the right integral at a power of the phase
element times a power of the dual phase element at the right co-integral. -/
theorem isFramedValue_iff_of_no_crossing [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 1 → Circle → M} {n t : Fin 0 → ℤ} {m m' : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, []))
      (fun _ => (1 / 2 - (m' : ℝ), [])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = P.integral (phaseElementPow P m') * dualPhasePow P m P.cointegral := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => m) (mu := fun _ => m') (fun _ => rfl) (fun _ => by ring)]
  simp [framedContraction_nil_nil]

/-- Value (a digon; the two-point isotopy of the source). Let the lower circle, of total
rotation `m - 1/2`, and the upper circle, of total rotation `1/2 - m'`, meet in two crossings,
in the same order, one with `n = 2i - 1` and the other with `n = 2i`, both with the same `t`.
Then the scalar of the diagram is `μ(a^{m'}) α^m(e)`, the scalar of two such circles which do
not meet (`Kuperberg.isFramedValue_iff_of_no_crossing`). -/
theorem isFramedValue_iff_of_digon [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 1 → Circle → M} {n t : Fin 2 → ℤ} {m m' i s : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2 - (m' : ℝ), [(0 : Fin 2), 1])) n t)
    (hn : n 0 = 2 * i - 1 ∧ n 1 = 2 * i ∨ n 0 = 2 * i ∧ n 1 = 2 * i - 1) (ht : ∀ x, t x = s)
    (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = P.integral (phaseElementPow P m') * dualPhasePow P m P.cointegral := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => m) (mu := fun _ => m') (fun _ => rfl) (fun _ => by ring)]
  have h := framedContraction_digon (Module.finBasis k H) P m m' i s (fun x => n x + 1) t
    (by omega) ht Fin.elim0 Fin.elim0
  rw [framedContraction_nil_nil] at h
  simp [h]

/-- Value (the trace of the square of the antipode). A framed diagram of a closed manifold
modelled on `ℝ³` with one lower circle of total rotation `-1/2` and one upper circle of total
rotation `1/2` which do not meet has the scalar `Tr(S²)` and no other, for every
finite-dimensional Hopf algebra. This is the value which the source finds for the product of
the 2-sphere and the circle when `n = k = 0` (p. 34); a framed diagram of this manifold with
these numbers is `Kuperberg.isPresented_and_isFramedValue_sphereCircle`. -/
theorem isFramedValue_iff_trace_antipode_sq [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M} {n t : Fin 0 → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, []))
      (fun _ => (1 / 2, [])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔ z = LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => 0) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)]
  simp [framedContraction_nil_nil_zero_zero]

/-- Value (traces from two crossings). Let a framed diagram of a closed manifold modelled on
`ℝ³` have one lower circle of total rotation `-1/2` and one upper circle of total rotation
`1/2`, which meet in two crossings in the same order. If the crossing `0` has `n = -1` and
`t = 0`, the scalar is the trace of `S^(n+1) T^t ∘ S` for the integers `n`, `t` of the crossing
`1`. -/
theorem isFramedValue_iff_trace_crossingMap_comp_antipode [CompactSpace M]
    [BoundarylessManifold (𝓡 3) M] (P : IntegralPair k H) {α β : Fin 1 → Circle → M}
    {n t : Fin 2 → ℤ} (hn : n 0 = -1) (ht : t 0 = 0)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) n t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = LinearMap.trace k H (crossingMap P (n 1 + 1) (t 1) ∘ₗ antipode k) := by
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => 0) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)]
  have h := framedContraction_pair_eq_trace (Module.finBasis k H) P (n := fun x => n x + 1)
    (t := t) (by omega) ht
  simp [h]

/-- Value (the trace of the antipode). A framed diagram of a closed manifold modelled on `ℝ³`
with one lower circle of total rotation `-1/2` and one upper circle of total rotation `1/2`,
which meet in two crossings in the same order, both with `n = -1` and `t = 0`, has the scalar
`Tr(S)` and no other, for every finite-dimensional Hopf algebra. The source finds `Tr(S)` for
the real projective space with one of its two combings (p. 33); that a framed diagram of the
projective space has these numbers is not proved here. -/
theorem isFramedValue_iff_trace_antipode [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -1] ![0, 0]) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔ z = LinearMap.trace k H (antipode k) := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_trace_crossingMap_comp_antipode P rfl rfl hcode]
  simp [crossingMap_zero_zero]

/-- Value (the trace of the inverse of the antipode). With `n = -3` at the second crossing, and
the other numbers as in `Kuperberg.isFramedValue_iff_trace_antipode`, the scalar is `Tr(S⁻¹)`,
which the source finds for the real projective space with its other combing (pp. 33, 34). -/
theorem isFramedValue_iff_trace_antipode_symm [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -3] ![0, 0]) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔
      z = LinearMap.trace k H (antipodeEquiv k H).symm.toLinearMap := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => 0) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)]
  have e : (fun x => (![-1, -3] : Fin 2 → ℤ) x + 1) = ![0, -2] := by
    funext x
    fin_cases x <;> rfl
  simp [e, framedContraction_pair_eq_trace_antipode_symm]

/-- Value (a different exponent gives a different scalar). With `n = -2` at the second
crossing, and the other numbers as in `Kuperberg.isFramedValue_iff_trace_antipode`, the scalar
is the dimension of the Hopf algebra, and not the trace of the antipode. -/
theorem isFramedValue_iff_finrank [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -2] ![0, 0]) (z : k) :
    IsFramedValue k H o F H₁ H₂ α β z ↔ z = (finrank k H : k) := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
    (el := fun _ => 0) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)]
  have e : (fun x => (![-1, -2] : Fin 2 → ℤ) x + 1) = ![0, -1] := by
    funext x
    fin_cases x <;> rfl
  simp [e, framedContraction_pair_eq_finrank]

/-- Property (the identity `#(M, H^*) = #(M, H)` of p. 34 on the numbers of the product of
the 2-sphere and the circle). A framed diagram with one lower circle of total rotation `-1/2`
and one upper circle of total rotation `1/2` which do not meet has the same scalar for the dual
Hopf algebra as for the Hopf algebra. -/
theorem isFramedValue_dual_iff_of_no_crossing [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M} {n t : Fin 0 → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, []))
      (fun _ => (1 / 2, [])) n t) (z : k) :
    IsFramedValue k (Hopf.Dual k H) o F H₁ H₂ α β z ↔ IsFramedValue k H o F H₁ H₂ α β z := by
  have e : HopfAlgebra.antipode k (A := Hopf.Dual k H) =
      (Hopf.Dual.linearEquiv k H).symm.conj
        (Module.Dual.transpose (R := k) (HopfAlgebra.antipode k (A := H))) := rfl
  rw [isFramedValue_iff_trace_antipode_sq hcode, isFramedValue_iff_trace_antipode_sq hcode, e,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj', ← Module.Dual.transpose_comp,
    LinearMap.trace_transpose']

/-- Property (the identity `#(M, H^*) = #(M, H)` of p. 34 on the numbers of the projective
space). A framed diagram with the numbers of `Kuperberg.isFramedValue_iff_trace_antipode` has
the same scalar for the dual Hopf algebra as for the Hopf algebra. -/
theorem isFramedValue_dual_iff_of_two_crossings [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -1] ![0, 0]) (z : k) :
    IsFramedValue k (Hopf.Dual k H) o F H₁ H₂ α β z ↔ IsFramedValue k H o F H₁ H₂ α β z := by
  have e : HopfAlgebra.antipode k (A := Hopf.Dual k H) =
      (Hopf.Dual.linearEquiv k H).symm.conj
        (Module.Dual.transpose (R := k) (HopfAlgebra.antipode k (A := H))) := rfl
  rw [isFramedValue_iff_trace_antipode hcode, isFramedValue_iff_trace_antipode hcode, e,
    LinearMap.trace_conj', LinearMap.trace_transpose']

/-- Property (the identity `#(-M, H^cop) = #(M, H)` of p. 34 on the numbers of the projective
space). The co-opposite Hopf algebra, whose antipode is `S⁻¹`, gives to a diagram with the
numbers of `Kuperberg.isFramedValue_iff_trace_antipode` the scalar which the Hopf algebra gives
to a diagram with those of `Kuperberg.isFramedValue_iff_trace_antipode_symm`, the other
combing, which is the one seen in the reversed orientation. -/
theorem isFramedValue_cop_iff [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β α' β' : Fin 1 → Circle → M} {K₁ K₂ : Set M}
    {G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {o' : Manifold.Orientation (𝓡 3) M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -1] ![0, 0])
    (hcode' : IsFramedHeegaardCode o' G K₁ K₂ α' β' (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -3] ![0, 0]) (z : k) :
    haveI : Module.Finite k (Hopf.Cop k H) := inferInstanceAs (Module.Finite k H)
    IsFramedValue k (Hopf.Cop k H) o F H₁ H₂ α β z ↔ IsFramedValue k H o' G K₁ K₂ α' β' z := by
  have : Module.Finite k (Hopf.Cop k H) := inferInstanceAs (Module.Finite k H)
  rw [isFramedValue_iff_trace_antipode hcode, isFramedValue_iff_trace_antipode_symm hcode']
  have h : ((antipodeEquiv k H).symm.toLinearMap : H →ₗ[k] H) =
      Hopf.DrinfeldDouble.antipodeInv k H := by
    ext a : 1
    apply (antipodeEquiv k H).injective
    change antipodeEquiv k H ((antipodeEquiv k H).symm a) =
      HopfAlgebra.antipode k (Hopf.DrinfeldDouble.antipodeInv k H a)
    rw [LinearEquiv.apply_symm_apply, Hopf.DrinfeldDouble.antipode_antipodeInv]
  rw [h]
  rfl

/-- Value (Sweedler's algebra, two crossings met in the same order). On Sweedler's algebra the
code with one lower circle of total rotation `1/2` and one upper circle of total rotation
`-1/2`, which meet in two crossings with the exponents `1` and `3` of the antipode, `t = 0`, in
the same order, has the value `2`, the trace of the antipode. So a framed diagram of a closed
manifold modelled on `ℝ³` with these circles and `n = 0`, `2` has the scalar `2` and no
other. -/
theorem isFramedValue_sweedler_iff_of_two_crossings [CompactSpace M]
    [BoundarylessManifold (𝓡 3) M] {α β : Fin 1 → Circle → M}
    (P : IntegralPair k (Hopf.Sweedler k)) (z : k) :
    framedContraction Hopf.Sweedler.basis P [(1, [0, 1])] [(1, [0, 1])] ![1, 3] ![0, 0] = 2 ∧
    (IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (1 / 2, [(0 : Fin 2), 1]))
        (fun _ => (-1 / 2, [(0 : Fin 2), 1])) ![0, 2] ![0, 0] →
      (IsFramedValue k (Hopf.Sweedler k) o F H₁ H₂ α β z ↔ z = 2)) := by
  have e1 := framedContraction_sweedler_two_crossings P
  refine ⟨e1, fun hcode => ?_⟩
  rw [isFramedValue_iff_of_isFramedHeegaardCode P Hopf.Sweedler.basis hcode
    (el := fun _ => 1) (mu := fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)]
  have e : (fun x => (![0, 2] : Fin 2 → ℤ) x + 1) = ![1, 3] := by
    funext x
    fin_cases x <;> rfl
  simp only [List.ofFn_succ, List.ofFn_zero, e]
  rw [e1]

/-- Value (Sweedler's algebra, two crossings met in opposite orders; the order of the crossings
matters). With the numbers of `Kuperberg.isFramedValue_sweedler_iff_of_two_crossings`, but the
circles meeting the two crossings in opposite orders, the value is `0` and not `2`: a framed
diagram with these numbers on a closed manifold modelled on `ℝ³` has the scalar `0` and no
other. -/
theorem isFramedValue_sweedler_iff_of_two_crossings_opposite [CompactSpace M]
    [BoundarylessManifold (𝓡 3) M] {α β : Fin 1 → Circle → M}
    (P : IntegralPair k (Hopf.Sweedler k)) (z : k) :
    framedContraction Hopf.Sweedler.basis P [(1, [0, 1])] [(1, [1, 0])] ![1, 3] ![0, 0] = 0 ∧
    (IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (1 / 2, [(0 : Fin 2), 1]))
        (fun _ => (-1 / 2, [(1 : Fin 2), 0])) ![0, 2] ![0, 0] →
      (IsFramedValue k (Hopf.Sweedler k) o F H₁ H₂ α β z ↔ z = 0)) := by
  have e2 := framedContraction_sweedler_two_crossings_opposite P
  refine ⟨e2, fun hcode => ?_⟩
  rw [isFramedValue_iff_of_isFramedHeegaardCode P Hopf.Sweedler.basis hcode
    (el := fun _ => 1) (mu := fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)]
  have e : (fun x => (![0, 2] : Fin 2 → ℤ) x + 1) = ![1, 3] := by
    funext x
    fin_cases x <;> rfl
  simp only [List.ofFn_succ, List.ofFn_zero, e]
  rw [e2]

/-- Property (orientation reversal of a lower circle, for the numbers which the source gives to
the reversed diagram). Let a framed diagram have the numbers `lower`, `upper`, `n`, `t`, and let
the same diagram with its lower circle `i₀`, of total rotation `θ`, run in the opposite
direction have the numbers which the source gives it: this circle has the total rotation `-θ`
and its crossings in the reversed order, and the first integers of its crossings are lowered by
`2θ`; all other numbers are the same. Then the two diagrams have the same scalars, for every
finite-dimensional Hopf algebra. The diagram of genus one of the 3-sphere with its lower
circle reversed has such numbers (`Kuperberg.isFramedValue_clifford_reverse_iff`). -/
theorem isFramedValue_reverse_lower_iff [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {c : ℕ} {lower lower' upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {el mu : Fin g → ℤ}
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1)
    (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) (i₀ : Fin g)
    (hl₀ : lower' i₀ = (-(lower i₀).1, (lower i₀).2.reverse))
    (hl : ∀ i, i ≠ i₀ → lower' i = lower i)
    (hcode' : IsFramedHeegaardCode o F H₁ H₂ (Function.update α i₀ fun u => α i₀ u⁻¹) β lower'
      upper (fun x => if x ∈ (lower i₀).2 then n x + (1 - 2 * el i₀) else n x) t) (z : k) :
    IsFramedValue k H o F H₁ H₂ (Function.update α i₀ fun u => α i₀ u⁻¹) β z ↔
      IsFramedValue k H o F H₁ H₂ α β z := by
  classical
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  have hel' : ∀ i, ((Function.update el i₀ (1 - el i₀) i : ℤ) : ℝ) - 1 / 2 = (lower' i).1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, hl₀]
      push_cast
      linarith [hel i]
    · rw [Function.update_of_ne hi, hl i hi]
      exact hel i
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode' hel' hmu,
    isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode hel hmu]
  obtain ⟨ε, hε⟩ := hcode.exists_isHeegaardCode
  have hcl : ∀ x, ((List.ofFn fun i => (el i, (lower i).2)).map Prod.snd).flatten.count x = 1 :=
    fun x => by simpa [List.map_ofFn, Function.comp_def] using hε.count_lower x
  have hcu : ∀ x, ((List.ofFn fun j => (mu j, (upper j).2)).map Prod.snd).flatten.count x = 1 :=
    fun x => by simpa [List.map_ofFn, Function.comp_def] using hε.count_upper x
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (List.mem_finRange i₀)
  have hnd : (l₁ ++ i₀ :: l₂).Nodup := hsplit ▸ List.nodup_finRange g
  have h1 : ∀ i ∈ l₁, i ≠ i₀ := fun i hi e =>
    (List.nodup_append.1 hnd).2.2 i hi i₀ List.mem_cons_self e
  have h2 : ∀ i ∈ l₂, i ≠ i₀ := fun i hi e =>
    (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (e ▸ hi)
  have e1 : (List.ofFn fun i => (el i, (lower i).2)) =
      l₁.map (fun i => (el i, (lower i).2)) ++ (el i₀, (lower i₀).2) ::
        l₂.map fun i => (el i, (lower i).2) := by
    rw [List.ofFn_eq_map, hsplit, List.map_append, List.map_cons]
  have e2 : (List.ofFn fun i => (Function.update el i₀ (1 - el i₀) i, (lower' i).2)) =
      l₁.map (fun i => (el i, (lower i).2)) ++ (1 - el i₀, (lower i₀).2.reverse) ::
        l₂.map fun i => (el i, (lower i).2) := by
    rw [List.ofFn_eq_map, hsplit, List.map_append, List.map_cons, Function.update_self, hl₀]
    congr 1
    · exact List.map_congr_left fun i hi => by
        rw [Function.update_of_ne (h1 i hi), hl i (h1 i hi)]
    · congr 1
      exact List.map_congr_left fun i hi => by
        rw [Function.update_of_ne (h2 i hi), hl i (h2 i hi)]
  have e3 : (fun x => (if x ∈ (lower i₀).2 then n x + (1 - 2 * el i₀) else n x) + 1) =
      fun x => if x ∈ (lower i₀).2 then (n x + 1) + (1 - 2 * el i₀) else n x + 1 := by
    funext x
    split_ifs <;> ring
  rw [e2, e1, e3, framedContraction_reverse_lower (Module.finBasis k H) P _ _ (el i₀)
    (lower i₀).2 _ (fun x => n x + 1) t (by rw [← e1]; exact hcl) hcu]

/-- Property (orientation reversal of an upper circle, for the numbers which the source gives
to the reversed diagram). Let a framed diagram have the numbers `lower`, `upper`, `n`, `t`, and
let the same diagram with its upper circle `j₀`, of total rotation `θ`, run in the opposite
direction have the numbers which the source gives it: this circle has the total rotation `-θ`
and its crossings in the reversed order, and the first integers of its crossings are raised by
`2θ`; all other numbers are the same. Then the two diagrams have the same scalars, for every
finite-dimensional Hopf algebra. The diagram of genus one of the 3-sphere with its upper
circle reversed has such numbers (`Kuperberg.isFramedValue_clifford_reverse_iff`). -/
theorem isFramedValue_reverse_upper_iff [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {c : ℕ} {lower upper upper' : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {el mu : Fin g → ℤ}
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1)
    (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) (j₀ : Fin g)
    (hu₀ : upper' j₀ = (-(upper j₀).1, (upper j₀).2.reverse))
    (hu : ∀ j, j ≠ j₀ → upper' j = upper j)
    (hcode' : IsFramedHeegaardCode o F H₁ H₂ α (Function.update β j₀ fun u => β j₀ u⁻¹) lower
      upper' (fun x => if x ∈ (upper j₀).2 then n x + (1 - 2 * mu j₀) else n x) t) (z : k) :
    IsFramedValue k H o F H₁ H₂ α (Function.update β j₀ fun u => β j₀ u⁻¹) z ↔
      IsFramedValue k H o F H₁ H₂ α β z := by
  classical
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  have hmu' : ∀ j, ((Function.update mu j₀ (1 - mu j₀) j : ℤ) : ℝ) - 1 / 2 = -(upper' j).1 := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      rw [Function.update_self, hu₀]
      push_cast
      linarith [hmu j]
    · rw [Function.update_of_ne hj, hu j hj]
      exact hmu j
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode' hel hmu',
    isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode hel hmu]
  obtain ⟨ε, hε⟩ := hcode.exists_isHeegaardCode
  have hcu : ∀ x, ((List.ofFn fun j => (mu j, (upper j).2)).map Prod.snd).flatten.count x = 1 :=
    fun x => by simpa [List.map_ofFn, Function.comp_def] using hε.count_upper x
  obtain ⟨u₁, u₂, hsplit⟩ := List.append_of_mem (List.mem_finRange j₀)
  have hnd : (u₁ ++ j₀ :: u₂).Nodup := hsplit ▸ List.nodup_finRange g
  have h1 : ∀ j ∈ u₁, j ≠ j₀ := fun j hj e =>
    (List.nodup_append.1 hnd).2.2 j hj j₀ List.mem_cons_self e
  have h2 : ∀ j ∈ u₂, j ≠ j₀ := fun j hj e =>
    (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (e ▸ hj)
  have e1 : (List.ofFn fun j => (mu j, (upper j).2)) =
      u₁.map (fun j => (mu j, (upper j).2)) ++ (mu j₀, (upper j₀).2) ::
        u₂.map fun j => (mu j, (upper j).2) := by
    rw [List.ofFn_eq_map, hsplit, List.map_append, List.map_cons]
  have e2 : (List.ofFn fun j => (Function.update mu j₀ (1 - mu j₀) j, (upper' j).2)) =
      u₁.map (fun j => (mu j, (upper j).2)) ++ (1 - mu j₀, (upper j₀).2.reverse) ::
        u₂.map fun j => (mu j, (upper j).2) := by
    rw [List.ofFn_eq_map, hsplit, List.map_append, List.map_cons, Function.update_self, hu₀]
    congr 1
    · exact List.map_congr_left fun j hj => by
        rw [Function.update_of_ne (h1 j hj), hu j (h1 j hj)]
    · congr 1
      exact List.map_congr_left fun j hj => by
        rw [Function.update_of_ne (h2 j hj), hu j (h2 j hj)]
  have e3 : (fun x => (if x ∈ (upper j₀).2 then n x + (1 - 2 * mu j₀) else n x) + 1) =
      fun x => if x ∈ (upper j₀).2 then (n x + 1) + (1 - 2 * mu j₀) else n x + 1 := by
    funext x
    split_ifs <;> ring
  rw [e2, e1, e3, framedContraction_reverse_upper (Module.finBasis k H) P _ _ _ (mu j₀)
    (upper j₀).2 (fun x => n x + 1) t (by rw [← e1]; exact hcu)]

/-- Property (the source's base point isotopy, for a lower circle with one crossing, in the
numbers of the two diagrams). Let a framed diagram have one lower circle, of total rotation
`m - 1/2`, and one upper circle, of total rotation `1/2 - m'`, with one crossing, whose integers
are `-1` and `0`. Let a second framed diagram on the same two handlebodies, with its own frame
and circles, have the numbers which the source gives to the first after the base point of the
lower circle has passed the crossing: the integers of the crossing are `2m - 1` and `m - 1`,
the total rotation of the upper circle is less by one, and that of the lower circle is the
same. Then the two diagrams have the same scalars, for every finite-dimensional Hopf algebra:
the power `S^{2m}` at the crossing of the second multiplies the
twisted co-integral `e_m` by `q^m`, the tilt fixes it, and the twisted integral of the next
index divides by `q^m`. -/
theorem isFramedValue_base_point_iff [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {α β α' β' : Fin 1 → Circle → M} (m m' : ℤ)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (m' : ℝ), [(0 : Fin 1)])) ![-1] ![0])
    (hcode' : IsFramedHeegaardCode o F' H₁ H₂ α' β' (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (m' : ℝ) - 1, [(0 : Fin 1)])) ![2 * m - 1] ![m - 1]) (z : k) :
    IsFramedValue k H o F' H₁ H₂ α' β' z ↔ IsFramedValue k H o F H₁ H₂ α β z := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  have h' : (1 / 2 - (m' : ℝ) - 1) = 1 / 2 - ((m' + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h'] at hcode'
  rw [isFramedValue_iff_of_one_crossing P hcode', isFramedValue_iff_of_one_crossing P hcode]
  simp only [Matrix.cons_val_zero, sub_add_cancel, neg_add_cancel]
  rw [twistedIntegral_crossingMap_basePoint, crossingMap_zero_zero, LinearMap.id_apply]

end Unique

section GroupAlgebra

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M}
  {α β : Fin 1 → Circle → M}

/-- Value (group algebras, no crossing). For the group algebra of a finite group `G`, a framed
diagram with one lower circle of total rotation `-1/2` and one upper circle of total rotation
`1/2` which do not meet has the scalar `|G|`: the number of homomorphisms to `G` from the
infinite cyclic group, the fundamental group of the product of the 2-sphere and the circle. -/
theorem isFramedValue_groupAlgebra_iff_card [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {n t : Fin 0 → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, []))
      (fun _ => (1 / 2, [])) n t) (z : k) :
    IsFramedValue k (MonoidAlgebra k G) o F H₁ H₂ α β z ↔ z = (Fintype.card G : k) := by
  rw [isFramedValue_iff_trace_antipode_sq hcode, antipode_comp_antipode_groupAlgebra,
    LinearMap.trace_id, finrank_groupAlgebra]

/-- Value (group algebras, two crossings). For the group algebra of a finite group `G`, a
framed diagram with one lower circle of total rotation `-1/2` and one upper circle of total
rotation `1/2` which meet in two crossings in the same order, both with `n = -1` and `t = 0`,
has the scalar `#{g : g² = 1}`: the number of homomorphisms to `G` from the group with two
elements, the fundamental group of the real projective space. -/
theorem isFramedValue_groupAlgebra_iff_card_sq_eq_one [DecidableEq G] [CompactSpace M]
    [BoundarylessManifold (𝓡 3) M]
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -1] ![0, 0]) (z : k) :
    IsFramedValue k (MonoidAlgebra k G) o F H₁ H₂ α β z ↔
      z = ((Finset.univ.filter fun g : G => g * g = 1).card : k) := by
  rw [isFramedValue_iff_trace_antipode hcode, trace_antipode_groupAlgebra]

end GroupAlgebra

section NicholsTwo

open Hopf

variable {k : Type*} [Field k]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M}

/-- Value (the tilt acts: Nichols' algebra `E(2)`). On Nichols' algebra of dimension eight the
tilt is the square of the antipode (`Kuperberg.tilt_nicholsTwo`), which is not the identity
when `2 ≠ 0`. Let a framed diagram have one lower circle of total rotation `-1/2` and one upper
circle of total rotation `1/2` which meet in two crossings in the same order, the crossing `0`
with `n = -1`, `t = 0` and the crossing `1` with `n = -2` and `t = 1`. Its scalar is
`Tr(S⁻¹ T S) = Tr(T) = Tr(S²) = 0`. -/
theorem isFramedValue_nicholsTwo_tilt_iff [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -2] ![0, 1]) (z : k) :
    IsFramedValue k (NicholsTwo k) o F H₁ H₂ α β z ↔ z = 0 := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := NicholsTwo k)
  rw [isFramedValue_iff_trace_crossingMap_comp_antipode P (by simp) (by simp) hcode]
  have h : crossingMap P ((![-1, -2] : Fin 2 → ℤ) 1 + 1) ((![0, 1] : Fin 2 → ℤ) 1) ∘ₗ antipode k =
      antipode k ∘ₗ antipode k := by
    refine LinearMap.ext fun x => ?_
    simp [crossingMap, (tilt_nicholsTwo P).1]
  have htr : LinearMap.trace k (NicholsTwo k) (antipode k ∘ₗ antipode k) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace k NicholsTwo.basis, Matrix.trace]
    have hb : ∀ i, (NicholsTwo.basis (R := k)) i =
        ⟨(Pi.single i 1 : Fin 8 → k) 0, (Pi.single i 1 : Fin 8 → k) 1,
          (Pi.single i 1 : Fin 8 → k) 2, (Pi.single i 1 : Fin 8 → k) 3,
          (Pi.single i 1 : Fin 8 → k) 4, (Pi.single i 1 : Fin 8 → k) 5,
          (Pi.single i 1 : Fin 8 → k) 6, (Pi.single i 1 : Fin 8 → k) 7⟩ := by
      intro i
      rw [NicholsTwo.basis, Module.Basis.coe_ofEquivFun]
      rfl
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, NicholsTwo.basis_repr,
      LinearMap.comp_apply, NicholsTwo.antipode_antipode_apply, hb, Fin.sum_univ_eight]
    simp
  rw [h, htr]

/-- Value (the same numbers without the tilt). With `t = 0` at both crossings, and the other
numbers as in `Kuperberg.isFramedValue_nicholsTwo_tilt_iff`, the scalar for Nichols' algebra
`E(2)` is its dimension `8`, which is not `0` when `2 ≠ 0`: the second integer of a crossing
enters the scalar. -/
theorem isFramedValue_nicholsTwo_untilted_iff [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -2] ![0, 0]) (z : k) :
    IsFramedValue k (NicholsTwo k) o F H₁ H₂ α β z ↔ z = 8 := by
  rw [isFramedValue_iff_finrank hcode, NicholsTwo.finrank_eq]
  norm_num

end NicholsTwo

section Self

variable {k : Type*} [Field k]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- Value (the one-dimensional Hopf algebra). For the field as a Hopf algebra over itself the
scalar of every framed diagram is `1`: the phase elements are trivial, every crossing carries
the identity, and the scalar factors of the two integrals cancel. -/
theorem isFramedValue_self_eq_one {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {z : k} (h : IsFramedValue k k o F H₁ H₂ α β z) : z = 1 := by
  have hc : CompactSpace M := h.1
  have hb : BoundarylessManifold I M := h.2.1
  let P : IntegralPair k k :=
    IntegralPair.mk LinearMap.id 1 (fun x => by simp) (fun x => by simp) rfl
  obtain ⟨c, lower, upper, n, t, el, mu, -, -, -, rfl⟩ :=
    (isFramedValue_iff_of_integrals P (Basis.singleton (Fin 1) k) o F H₁ H₂ α β z).1 h
  rw [framedContraction_eq_codeValue _ P (fun x => by simp)
    (by simp [phaseElement, P, IntegralPair.mk, IntegralPair.integral, IntegralPair.cointegral])
    (by ext; simp [dualPhase, P, IntegralPair.mk, IntegralPair.integral,
      IntegralPair.cointegral])]
  exact codeValue_self _ _ _

end Self

section NonExamples

/-- Non-example. The Euclidean space of dimension three is not compact, so no diagram on it has
a scalar. -/
theorem not_isFramedValue_euclideanSpace {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (F : (p : EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {g : ℕ}
    (H₁ H₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (α β : Fin g → Circle → EuclideanSpace ℝ (Fin 3)) (z : k) :
    ¬ IsFramedValue k H o F H₁ H₂ α β z :=
  not_isFramedValue_of_not_compactSpace (fun h => by
    have := h
    exact not_compactSpace_iff.2 inferInstance this) o F H₁ H₂ α β z

/-- Non-example. The empty manifold is compact and has no boundary, but no diagram on it has a
scalar: a manifold with a Heegaard diagram has a point. -/
theorem not_isFramedValue_of_isEmpty {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] [IsEmpty M] (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) : ¬ IsFramedValue k H o F H₁ H₂ α β z := by
  intro h
  have := h.connectedSpace
  exact not_isEmpty_of_nonempty M ‹_›

end NonExamples

section Sphere

open Metric

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- Example and value (the 3-sphere, genus zero). For the quaternion frame
`Manifold.quatFrame` of the 3-sphere of unit quaternions, whose three vector fields are
`x ↦ x i`, `x j`, `x k`, the diagram of genus zero on the two hemispheres `0 ≤ x₀` and `x₀ ≤ 0`
has the scalar `1`, for every finite-dimensional Hopf algebra, and no other: it has no circles
and no crossings, so its contraction is the empty product. -/
theorem isFramedValue_sphere_iff (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (z : k) :
    IsFramedValue k H (Manifold.sphereOrientation 3) Manifold.quatFrame
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β z ↔
      z = 1 := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  have h := IsFramedValue.of_isFramedHeegaardCode P (Module.finBasis k H)
    (isFramedHeegaardCode_sphere α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0)
    (el := Fin.elim0) (mu := Fin.elim0) (fun i => i.elim0) (fun j => j.elim0)
  have e : framedContraction (Module.finBasis k H) P
      (List.ofFn fun i : Fin 0 => ((Fin.elim0 i : ℤ), (Fin.elim0 i : ℝ × List (Fin 0)).2))
      (List.ofFn fun j : Fin 0 => ((Fin.elim0 j : ℤ), (Fin.elim0 j : ℝ × List (Fin 0)).2))
      (fun x => Fin.elim0 x + 1) Fin.elim0 = 1 := by
    simp [framedContraction_empty]
  rw [e] at h
  exact ⟨fun hz => hz.unique h, fun hz => hz ▸ h⟩

/-- Example and value (the 3-sphere, genus one, one crossing). For the framing
`Kuperberg.cliffordFrame` of the 3-sphere, the quaternion frame turned at every point by an
explicit rotation, the diagram of genus one on the Clifford torus, with the lower circle
`u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2`, has total rotations `1/2`, `1/2`
and `n = -1`, `t = 0` at its one crossing (`Kuperberg.isFramedHeegaardCode_cliffordFrame`). So
the lower circle carries the left co-integral `e_L = e_{1/2}`, the upper circle the right
integral `μ = μ_{-1/2}` and the crossing the identity: the scalar of the diagram is
`μ (e_L) = 1`, and no other, for every finite-dimensional Hopf algebra. -/
theorem isFramedValue_clifford_iff (z : k) :
    IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z ↔
      z = 1 := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H)
    isFramedHeegaardCode_cliffordFrame.2 (el := fun _ => 1) (mu := fun _ => 0)
    (fun i => by norm_num) (fun j => by norm_num)]
  simp [framedContraction_clifford]

/-- Example and value (the 3-sphere, genus one, the upper circle reversed). The diagram of
`Kuperberg.isFramedValue_clifford_iff` with its upper circle run in the opposite direction has
total rotations `1/2` on the lower and `-1/2` on the upper circle and `n = 0`, `t = 0` at its
crossing (`Kuperberg.isFramedHeegaardCode_cliffordFrame_upper_inv`). So the lower circle
carries the left co-integral `e_L = e_{1/2}`, the upper circle the left integral
`μ_L = μ_{1/2}` and the crossing the antipode: the scalar of the diagram is
`μ_L (S e_L) = 1`, and no other. -/
theorem isFramedValue_clifford_upper_inv_iff (z : k) :
    IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ u => cliffordUpperCircle u⁻¹) z ↔
      z = 1 := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H)
    isFramedHeegaardCode_cliffordFrame_upper_inv (el := fun _ => 1) (mu := fun _ => 1)
    (fun i => by norm_num) (fun j => by norm_num)]
  simp [framedContraction_clifford_upper_inv]

/-- Example and value (the 3-sphere, genus one, the lower circle reversed). The diagram of
`Kuperberg.isFramedValue_clifford_iff` with its lower circle run in the opposite direction has
total rotations `-1/2` on the lower and `1/2` on the upper circle and `n = -2`, `t = 0` at its
crossing (`Kuperberg.isFramedHeegaardCode_cliffordFrame_lower_inv`). So the lower circle
carries the right co-integral `e = e_{-1/2}`, the upper circle the right integral
`μ = μ_{-1/2}` and the crossing `S⁻¹`: the scalar of the diagram is `μ (S⁻¹ e) = 1`, and no
other. -/
theorem isFramedValue_clifford_lower_inv_iff (z : k) :
    IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
        (fun _ => cliffordUpperCircle) z ↔
      z = 1 := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H)
    isFramedHeegaardCode_cliffordFrame_lower_inv (el := fun _ => 0) (mu := fun _ => 0)
    (fun i => by norm_num) (fun j => by norm_num)]
  simp [framedContraction_clifford_lower_inv]

/-- Example and value (the 3-sphere, genus one, a crossing with the tilt). The diagram of
`Kuperberg.isFramedValue_clifford_iff` with its framing twisted about the first vector by
`(x₀ - x₂) / √2` full turns has again the total rotations `1/2`, `1/2` and `n = -1` at its
crossing, but `t = -2` (`Kuperberg.exists_isFramedHeegaardCode_cliffordFrame_twist`): the
crossing carries `T⁻²`. The scalar of the diagram is `μ (T⁻² e_L) = 1`, and no other: the
scalar of the diagram before the twist, since the tilt fixes the co-integrals. -/
theorem isFramedValue_clifford_twist_iff
    {F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF' : ∀ p v, F' p v = cliffordFrame p (planeTurnVec
      (((p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 2) / √2) v))
    (z : k) :
    IsFramedValue k H (Manifold.sphereOrientation 3) F' cliffordLowerTorus cliffordUpperTorus
        (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle) z ↔
      z = 1 := by
  have hcode : IsFramedHeegaardCode (Manifold.sphereOrientation 3)
      (twistFrame cliffordFrame cliffordTwist) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
      (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => -1)
      (fun _ => -2) :=
    isFramedHeegaardCode_clifford_twist (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  rw [eq_twistFrame_of_forall_apply (r := cliffordTwist) hF',
    isFramedValue_iff_of_isFramedHeegaardCode P (Module.finBasis k H) hcode
      (el := fun _ => 1) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)]
  have h : P.integral (crossingMap P 0 (-2) (twistedCointegral P 1)) = 1 := by
    rw [crossingMap, LinearMap.comp_apply, tiltPow_twistedCointegral, zpow_zero,
      LinearEquiv.coe_coe, LinearEquiv.coe_one, id_eq, integral_twistedCointegral_one]
  simp [framedContraction_one_crossing, h]

/-- Example (reversing a circle of the diagram of genus one of the 3-sphere). For every
finite-dimensional Hopf algebra the diagram on the Clifford torus framed by
`Kuperberg.cliffordFrame` has the same scalars as the same diagram with its lower circle run
in the opposite direction, and as the same diagram with its upper circle run in the opposite
direction: `μ (e_L) = μ (S⁻¹ e) = μ_L (S e_L)`. -/
theorem isFramedValue_clifford_reverse_iff (z : k) :
    (IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
        (fun _ => cliffordUpperCircle) z ↔
      IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z) ∧
    (IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ u => cliffordUpperCircle u⁻¹) z ↔
      IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z) := by
  have h0 : ∀ i : Fin 1, i ≠ 0 → False := fun i hi => hi (Subsingleton.elim i 0)
  have el : (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹) =
      Function.update (fun _ : Fin 1 => cliffordLowerCircle) 0 fun u => cliffordLowerCircle u⁻¹ :=
    funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
  have eu : (fun (_ : Fin 1) u => cliffordUpperCircle u⁻¹) =
      Function.update (fun _ : Fin 1 => cliffordUpperCircle) 0 fun u => cliffordUpperCircle u⁻¹ :=
    funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
  rw [el, eu]
  refine ⟨isFramedValue_reverse_lower_iff isFramedHeegaardCode_cliffordFrame.2
      (el := fun _ => 1) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num) 0
      (lower' := fun _ => (-1 / 2, [(0 : Fin 1)])) (by norm_num) (fun i hi => (h0 i hi).elim)
      ?_ z,
    isFramedValue_reverse_upper_iff isFramedHeegaardCode_cliffordFrame.2
      (el := fun _ => 1) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num) 0
      (upper' := fun _ => (-1 / 2, [(0 : Fin 1)])) (by norm_num) (fun j hj => (h0 j hj).elim)
      ?_ z⟩
  · have e : (fun x : Fin 1 => if x ∈ [(0 : Fin 1)] then (-1 : ℤ) + (1 - 2 * 1) else -1) =
        fun _ => -2 := funext fun x => by simp [Subsingleton.elim x 0]
    rw [e, ← el]
    exact isFramedHeegaardCode_cliffordFrame_lower_inv
  · have e : (fun x : Fin 1 => if x ∈ [(0 : Fin 1)] then (-1 : ℤ) + (1 - 2 * 0) else -1) =
        fun _ => 0 := funext fun x => by simp [Subsingleton.elim x 0]
    rw [e, ← eu]
    exact isFramedHeegaardCode_cliffordFrame_upper_inv

end Sphere

section SweedlerClifford

open Metric

variable {k : Type*} [Field k]

/-- Value (Sweedler's algebra; the exponent and the index `θ`). For Sweedler's four-dimensional
Hopf algebra the diagram of genus one of the 3-sphere on the Clifford torus, framed by
`Kuperberg.cliffordFrame`, has the scalar `1` and no other. The exponent `n` in place of `n + 1`
at its crossing would give `-1` (`Kuperberg.framedContraction_sweedler_clifford`). -/
theorem isFramedValue_sweedler_clifford_iff (z : k) :
    IsFramedValue k (Hopf.Sweedler k) (Manifold.sphereOrientation 3) cliffordFrame
        cliffordLowerTorus cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ => cliffordUpperCircle) z ↔
      z = 1 :=
  isFramedValue_clifford_iff k (Hopf.Sweedler k) z

/-- Value (Sweedler's algebra, the upper circle reversed). For Sweedler's four-dimensional Hopf
algebra the diagram of genus one of the 3-sphere on the Clifford torus with its upper circle
run backwards, framed by `Kuperberg.cliffordFrame`, has the scalar `1` and no other: the
scalar of the diagram before the upper circle was reversed. An index `μ_θ` in place of
`μ_{-θ}` on the upper circle would give `μ (S e_L) = -1` here. -/
theorem isFramedValue_sweedler_clifford_upper_inv_iff (z : k) :
    IsFramedValue k (Hopf.Sweedler k) (Manifold.sphereOrientation 3) cliffordFrame
        cliffordLowerTorus cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ u => cliffordUpperCircle u⁻¹) z ↔
      z = 1 :=
  isFramedValue_clifford_upper_inv_iff k (Hopf.Sweedler k) z

/-- Value (Sweedler's algebra, the lower circle reversed). For Sweedler's four-dimensional Hopf
algebra the diagram of genus one of the 3-sphere on the Clifford torus with its lower circle
run backwards, framed by `Kuperberg.cliffordFrame`, has the scalar `1` and no other: again the
scalar of the diagram before the circle was reversed. So on this diagram the scalar of the
non-involutory algebra does not depend on the directions of the circles. -/
theorem isFramedValue_sweedler_clifford_lower_inv_iff (z : k) :
    IsFramedValue k (Hopf.Sweedler k) (Manifold.sphereOrientation 3) cliffordFrame
        cliffordLowerTorus cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
        (fun _ => cliffordUpperCircle) z ↔
      z = 1 :=
  isFramedValue_clifford_lower_inv_iff k (Hopf.Sweedler k) z

end SweedlerClifford

end Kuperberg

namespace Kuperberg

open scoped Manifold ContDiff
open Module HopfAlgebra
open IsValue (codeValue)

section ManifoldValue

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {z : k}

/-- Property. The frame field of a framed manifold with a value is a framing for its
orientation: a continuous field of positive frames. -/
theorem IsFramedManifoldValue.isFraming (h : IsFramedManifoldValue k H o F z) :
    Manifold.IsFraming o F := by
  obtain ⟨F', g, H₁, H₂, α, β, -, hF, -, -⟩ := h
  exact hF.isFraming_left

/-- Property. A framed manifold with a value is compact, connected and without boundary. -/
theorem IsFramedManifoldValue.compactSpace (h : IsFramedManifoldValue k H o F z) :
    CompactSpace M ∧ ConnectedSpace M ∧ BoundarylessManifold I M := by
  obtain ⟨F', g, H₁, H₂, α, β, -, -, -, h⟩ := h
  exact ⟨h.1, h.connectedSpace, h.2.1⟩

/-- Property. A framed manifold with a value has a Heegaard diagram, and the two handlebodies of
its splitting cover the whole manifold: a value is the scalar of a diagram of the manifold
itself, not of a part of it. -/
theorem IsFramedManifoldValue.exists_isHeegaardDiagram (h : IsFramedManifoldValue k H o F z) :
    ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M),
      Manifold3.IsHeegaardDiagram g H₁ H₂ α β ∧ H₁ ∪ H₂ = Set.univ := by
  obtain ⟨F', g, H₁, H₂, α, β, hD, -, -, -⟩ := h
  exact ⟨g, H₁, H₂, α, β, hD, hD.isHeegaardSplitting.union_eq_univ⟩

/-- Non-example. A manifold which is not connected has no value, whatever the frame field: a
Heegaard diagram of one component is not a Heegaard diagram of the manifold. -/
theorem not_isFramedManifoldValue_of_not_connectedSpace (h : ¬ ConnectedSpace M)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) :
    ¬ IsFramedManifoldValue k H o F z :=
  fun hz => h hz.compactSpace.2.1

/-- Non-example. A frame field with a value for an orientation has no value for the reversed
orientation: it is not a framing for it. -/
theorem IsFramedManifoldValue.not_neg (h : IsFramedManifoldValue k H o F z) (z' : k) :
    ¬ IsFramedManifoldValue k H (-o) F z' := by
  intro h'
  have := h.compactSpace.2.1
  exact h.isFraming.not_neg h'.isFraming

/-- Non-example. A frame field which is not a framing of the manifold for its orientation has no
value. -/
theorem not_isFramedManifoldValue_of_not_isFraming (h : ¬ Manifold.IsFraming o F) (z : k) :
    ¬ IsFramedManifoldValue k H o F z :=
  fun hz => h hz.isFraming

/-- Property. The scalar of a framed Heegaard diagram is a value of the manifold for the frame
field of the diagram, when this frame field is in the position in which the diagram presents
it (`Kuperberg.Integrals.IsFramedValue.IsPresented`). -/
theorem IsFramedValue.isFramedManifoldValue {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : IsFramedValue k H o F H₁ H₂ α β z) (hF : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β)
        :
    IsFramedManifoldValue k H o F z :=
  ⟨F, g, H₁, H₂, α, β, h.isHeegaardDiagram, Manifold.FramingHomotopic.refl h.isFraming, hF, h⟩

/-- Property (a framing is a homotopy class). Homotopic framings of a manifold have the same
values. -/
theorem IsFramedManifoldValue.congr_of_framingHomotopic
    {F₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF : Manifold.FramingHomotopic o F F₁) :
    IsFramedManifoldValue k H o F z ↔ IsFramedManifoldValue k H o F₁ z := by
  constructor
  · rintro ⟨F', g, H₁, H₂, α, β, hD, h, hp, hz⟩
    exact ⟨F', g, H₁, H₂, α, β, hD, hF.symm.trans h, hp, hz⟩
  · rintro ⟨F', g, H₁, H₂, α, β, hD, h, hp, hz⟩
    exact ⟨F', g, H₁, H₂, α, β, hD, hF.trans h, hp, hz⟩

/-- Property (twisting a framing does not change its values). Let `F = (b₁, b₂, b₃)` be a
framing and `r` a continuous function on the manifold. The frame field `F'` obtained by
twisting `F` about its first vector by `r` full turns,
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`, has the values of `F`: the
frame fields twisted by `s r`, for `0 ≤ s ≤ 1`, are a homotopy from `F` to `F'`. -/
theorem isFramedManifoldValue_twist_iff (hF : Manifold.IsFraming o F) {r : M → ℝ}
    (hr : Continuous r) {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF' : ∀ p v, F' p v = F p (planeTurnVec (r p) v)) :
    IsFramedManifoldValue k H o F' z ↔ IsFramedManifoldValue k H o F z := by
  rw [eq_twistFrame_of_forall_apply hF']
  exact (IsFramedManifoldValue.congr_of_framingHomotopic
    (framingHomotopic_twistFrame hF hr)).symm

/-- Property (the involutory case gives back Kuperberg's invariant for involutory Hopf
algebras). For an involutory Hopf algebra whose dimension is not zero in the field, a value of
a framed manifold is a value of Kuperberg's invariant for involutory Hopf algebras
(`Kuperberg.IsValue`) of the manifold with its orientation, whatever the framing. -/
theorem IsFramedManifoldValue.isValue (h : IsFramedManifoldValue k H o F z)
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) : IsValue k H o z := by
  obtain ⟨F', g, H₁, H₂, α, β, -, -, -, h⟩ := h
  exact h.isValue hS hd

/-- Property (the involutory case, by codes). Let `H` be involutory, of dimension not zero in
the field, and fix a left integral `Λ₀` in `H`, a left integral `μ₀` on `H` with `μ₀ Λ₀ = 1` and
a basis. Then every value of a framed manifold is given by Kuperberg's formula for involutory
Hopf algebras: it is the value, for `Λ₀`, `μ₀` and the basis, of the code of a Heegaard diagram
of the manifold, whose crossings carry the identity or the antipode according to their
signs. -/
theorem IsFramedManifoldValue.exists_codeValue (h : IsFramedManifoldValue k H o F z)
    (hS : Hopf.IsInvolutory k H) (hd : (finrank k H : k) ≠ 0) {Λ₀ : H} {μ₀ : H →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ₀) (hμ : Hopf.IsLeftIntegralOn k μ₀) (h1 : μ₀ Λ₀ = 1)
    {ι : Type*} [Fintype ι] (b₀ : Basis ι k H) :
    ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ)
      (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
      Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
      z = codeValue b₀ Λ₀ μ₀ (List.ofFn lower) (List.ofFn upper) ε := by
  classical
  obtain ⟨-, -, -, -, -, Λ, μ, hl, hm, h2, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hcode,
    rfl⟩ := h.isValue hS hd
  have hΛ0 : Λ₀ ≠ 0 := by
    rintro rfl
    simp at h1
  have hμ0 : μ₀ ≠ 0 := by
    rintro rfl
    simp at h1
  refine ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, ?_⟩
  obtain ⟨r, rfl⟩ := hΛ.exists_eq_smul hΛ0 hl
  obtain ⟨s, rfl⟩ := hμ.exists_eq_smul hμ0 hm
  have hrs : r * s = 1 := by
    rw [LinearMap.smul_apply, map_smul, h1] at h2
    simpa [mul_comm] using h2
  rw [codeValue_smul, List.length_ofFn, List.length_ofFn, ← mul_pow, hrs, one_pow, one_mul]
  exact codeValue_eq_of_basis _ _ _ _ _ _ _ hcode.count_lower hcode.count_upper

/-- Property (group algebras). For the group algebra of a finite group over the rational
numbers, every value of every framed manifold is a positive integer, whatever the framing: the
contraction counts colourings of the crossings of a Heegaard diagram by group elements, among
them the trivial one, as the number of homomorphisms from the fundamental group to the group
must. In particular `0` is a value of no framed manifold. -/
theorem IsFramedManifoldValue.exists_nat_of_groupAlgebra (G : Type*) [Group G] [Fintype G]
    {z : ℚ} (h : IsFramedManifoldValue ℚ (MonoidAlgebra ℚ G) o F z) :
    ∃ n : ℕ, 0 < n ∧ z = n := by
  classical
  have hd : (finrank ℚ (MonoidAlgebra ℚ G) : ℚ) ≠ 0 := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℚ)]
    simp
  obtain ⟨g, H₁, H₂, α, β, c, lower, upper, ε, -, rfl⟩ :=
    h.exists_codeValue Hopf.isInvolutory_groupAlgebra hd Hopf.isLeftIntegral_groupSum
      Hopf.isLeftIntegralOn_coeffOne (Hopf.groupSum_coeff 1) (MonoidAlgebra.basis G ℚ)
  exact exists_nat_codeValue_groupAlgebra _ _ _

/-- Property (the choices of integrals and basis are harmless). Fix a normalised pair `P₀` of
right integrals of `H` and a basis `b₀`. Then the values of a closed framed manifold are exactly
the contractions, computed with `P₀` and `b₀`, of the numbers of the framed Heegaard diagrams
which present a framing homotopic to the given one. -/
theorem isFramedManifoldValue_iff_of_integrals [CompactSpace M] [BoundarylessManifold I M]
    (P₀ : IntegralPair k H) {m₀ : ℕ} (b₀ : Basis (Fin m₀) k H)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) :
    IsFramedManifoldValue k H o F z ↔
      ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (g : ℕ)
        (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ)
        (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ) (el mu : Fin g → ℤ),
        Manifold.FramingHomotopic o F F' ∧ Integrals.IsFramedValue.IsPresented o F' H₁ H₂ α β ∧
        IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t ∧
        (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
        z = framedContraction b₀ P₀ (List.ofFn fun i => (el i, (lower i).2))
          (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  constructor
  · rintro ⟨F', g, H₁, H₂, α, β, -, hF, hp, h⟩
    obtain ⟨c, lower, upper, n, t, el, mu, h⟩ :=
      (isFramedValue_iff_of_integrals P₀ b₀ o F' H₁ H₂ α β z).1 h
    exact ⟨F', g, H₁, H₂, α, β, c, lower, upper, n, t, el, mu, hF, hp, h⟩
  · rintro ⟨F', g, H₁, H₂, α, β, c, lower, upper, n, t, el, mu, hF, hp, h⟩
    exact ⟨F', g, H₁, H₂, α, β, h.1.2.1, hF, hp,
      (isFramedValue_iff_of_integrals P₀ b₀ o F' H₁ H₂ α β z).2
        ⟨c, lower, upper, n, t, el, mu, h⟩⟩

end ManifoldValue

section ManifoldCrossing

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M}

/-- Value (a presenting diagram with one crossing). Let a diagram with one lower and one upper
circle, which cross once, present the framing `F` of a closed manifold modelled on `ℝ³`. If the
lower circle has the total rotation `m - 1/2`, the upper circle the total rotation `1/2 - m'`
and the crossing the integers `n` and `t`, then `μ_{m'} (S^(n+1) T^t e_m)` is a value of the framed
manifold: the exponents of the crossing and the indices of the two circles enter the value of
the manifold as they enter the scalar of the diagram
(`Kuperberg.isFramedValue_iff_of_one_crossing`). -/
theorem IsFramedManifoldValue.of_one_crossing [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 1 → Circle → M} {n t : Fin 1 → ℤ} {m m' : ℤ}
    (hF : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((m : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (m' : ℝ), [(0 : Fin 1)])) n t) :
    IsFramedManifoldValue k H o F
      (twistedIntegral P m' (crossingMap P (n 0 + 1) (t 0) (twistedCointegral P m))) :=
  ((isFramedValue_iff_of_one_crossing P hcode _).2 rfl).isFramedManifoldValue hF

/-- Value (a presenting diagram with two pairs of circles). Let a diagram with two lower and
two upper circles, in which the lower circle `i` and the upper circle `i` cross once and there
are no other crossings, present the framing `F` of a closed manifold modelled on `ℝ³`. Then the
product of the scalars `μ_{m'} (S^(n+1) T^t e_m)` of the two pairs is a value of the framed
manifold: values multiply as for a connected sum. -/
theorem IsFramedManifoldValue.of_two_pairs [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    (P : IntegralPair k H) {α β : Fin 2 → Circle → M} {n t m m' : Fin 2 → ℤ}
    (hF : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun i => ((m i : ℝ) - 1 / 2, [i]))
      (fun j => (1 / 2 - (m' j : ℝ), [j])) n t) :
    IsFramedManifoldValue k H o F
      (twistedIntegral P (m' 0) (crossingMap P (n 0 + 1) (t 0) (twistedCointegral P (m 0))) *
        twistedIntegral P (m' 1)
          (crossingMap P (n 1 + 1) (t 1) (twistedCointegral P (m 1)))) :=
  ((isFramedValue_iff_of_two_pairs P hcode _).2 rfl).isFramedManifoldValue hF

/-- Value (a presenting diagram without crossings). Let a diagram with one lower circle of
total rotation `-1/2` and one upper circle of total rotation `1/2`, which do not meet, present
the framing `F` of a closed manifold modelled on `ℝ³`. Then `Tr(S²)` is a value of the framed
manifold, the value which the source finds for the product of the 2-sphere and the circle when
`n = k = 0` (p. 34). -/
theorem IsFramedManifoldValue.of_no_crossing [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M} {n t : Fin 0 → ℤ}
    (hF : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, []))
      (fun _ => (1 / 2, [])) n t) :
    IsFramedManifoldValue k H o F (LinearMap.trace k H (antipode k ∘ₗ antipode k)) :=
  ((isFramedValue_iff_trace_antipode_sq hcode _).2 rfl).isFramedManifoldValue hF

/-- Value (a presenting diagram with two crossings). Let a diagram with one lower circle of
total rotation `-1/2` and one upper circle of total rotation `1/2`, which meet in two crossings
in the same order, both with `n = -1` and `t = 0`, present the framing `F` of a closed manifold
modelled on `ℝ³`. Then `Tr(S)` is a value of the framed manifold, the value which the source
finds for the real projective space with one of its combings (p. 33). -/
theorem IsFramedManifoldValue.of_two_crossings [CompactSpace M] [BoundarylessManifold (𝓡 3) M]
    {α β : Fin 1 → Circle → M} (hF : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
      (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -1] ![0, 0]) :
    IsFramedManifoldValue k H o F (LinearMap.trace k H (antipode k)) :=
  ((isFramedValue_iff_trace_antipode hcode _).2 rfl).isFramedManifoldValue hF

/-- Value (group algebras). For the group algebra of a finite group `G` the two values above
are `|G|` and `#{g : g² = 1}`, the numbers of homomorphisms to `G` from the infinite cyclic
group and from the group with two elements: a framing presented by a diagram with the first
numbers has the value `|G|`, and one presented by a diagram with the second numbers the value
`#{g : g² = 1}`. -/
theorem IsFramedManifoldValue.groupAlgebra_of_presented {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [CompactSpace M] [BoundarylessManifold (𝓡 3) M] {α β : Fin 1 → Circle → M}
    (hF : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β) :
    (∀ n t : Fin 0 → ℤ, IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, []))
        (fun _ => (1 / 2, [])) n t →
      IsFramedManifoldValue k (MonoidAlgebra k G) o F (Fintype.card G : k)) ∧
    (IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-1 / 2, [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [(0 : Fin 2), 1])) ![-1, -1] ![0, 0] →
      IsFramedManifoldValue k (MonoidAlgebra k G) o F
        ((Finset.univ.filter fun g : G => g * g = 1).card : k)) :=
  ⟨fun _ _ hcode =>
      ((isFramedValue_groupAlgebra_iff_card hcode _).2 rfl).isFramedManifoldValue hF,
    fun hcode =>
      ((isFramedValue_groupAlgebra_iff_card_sq_eq_one hcode _).2 rfl).isFramedManifoldValue hF⟩

end ManifoldCrossing

section ManifoldDiffeomorph

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {z : k}

/-- Property (diffeomorphisms, diagrams). An orientation-preserving diffeomorphism `φ` which
carries the frame field `F` to `G`, that is `G (φ p) = dφ_p ∘ F p`, carries a framed diagram
with the scalar `z` to one with the scalar `z`. -/
theorem IsFramedValue.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsFramedValue k H o F H₁ H₂ α β z) :
    IsFramedValue k H o' G (φ '' H₁) (φ '' H₂) (fun i u => φ (α i u)) (fun j u => φ (β j u)) z := by
  obtain ⟨hc, hb, P, m, b, c, lower, upper, n, t, el, mu, hcode, hrest⟩ := h
  exact ⟨φ.toHomeomorph.compactSpace, φ.boundarylessManifold (by simp), P, m, b, c, lower,
    upper, n, t, el, mu, hcode.map_diffeomorph φ hφ hG, hrest⟩

/-- Property (diffeomorphisms, framed manifolds). Values go along with diffeomorphisms: the
diagram which gives a value goes to its image, and with it the framing that it presents. -/
theorem IsFramedManifoldValue.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v))
    (h : IsFramedManifoldValue k H o F z) : IsFramedManifoldValue k H o' G z := by
  obtain ⟨F₀, g, H₁, H₂, α, β, hD, hhom, hpres, hval⟩ := h
  obtain ⟨G₀, hG₀⟩ := Manifold.exists_frame_map_diffeomorph φ F₀
  exact ⟨G₀, g, φ '' H₁, φ '' H₂, _, _, hD.image φ.toHomeomorph,
    hhom.map_diffeomorph φ hφ hG hG₀, hpres.map_diffeomorph φ hφ hG₀,
    hval.map_diffeomorph φ hφ hG₀⟩

/-- Property (an invariant of framed manifolds). If an orientation-preserving diffeomorphism of
`M` onto `M'` carries `F` to a framing homotopic to `F'`, then `(M, o, F)` and `(M', o', F')`
have the same values, as an invariant of a manifold with a homotopy class of framings must. -/
theorem isFramedManifoldValue_iff_of_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hφ : o.Preserves o' φ) (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v))
    {F' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hF' : Manifold.FramingHomotopic o' G F') :
    IsFramedManifoldValue k H o F z ↔ IsFramedManifoldValue k H o' F' z :=
  ⟨fun h => (IsFramedManifoldValue.congr_of_framingHomotopic hF').1 (h.map_diffeomorph φ hφ hG),
    fun h => ((IsFramedManifoldValue.congr_of_framingHomotopic hF').2 h).map_diffeomorph φ.symm
      hφ.diffeomorph_symm (Manifold.frame_map_diffeomorph_symm φ hG)⟩

end ManifoldDiffeomorph

section ManifoldExamples

open Metric

/-- Value (the one-dimensional Hopf algebra). For the field as a Hopf algebra over itself every
value of every framed manifold is `1`. -/
theorem isFramedManifoldValue_self_eq_one {k : Type*} [Field k] {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {z : k}
    (h : IsFramedManifoldValue k k o F z) : z = 1 := by
  obtain ⟨F', g, H₁, H₂, α, β, -, -, -, h⟩ := h
  exact isFramedValue_self_eq_one h

/-- Non-example. The Euclidean space of dimension three is not compact, so no frame field on
it has a value. -/
theorem not_isFramedManifoldValue_euclideanSpace {k H : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] [Module.Finite k H]
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (F : (p : EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (z : k) :
    ¬ IsFramedManifoldValue k H o F z := by
  rintro ⟨F', g, H₁, H₂, α, β, -, -, -, h⟩
  exact not_isFramedValue_euclideanSpace o F' H₁ H₂ α β z h

/-- Non-example (a fan with a circle on a manifold which is not closed). The fan clauses of the
presented position can be met with a circle: on the Euclidean space `ℝ³` with the constant
frame `Kuperberg.axisFrame`, whose first vector is the direction of the third axis, the solid
torus of revolution about this axis, cut along a meridian disc, has the fan
`Kuperberg.torusFan`, whose lines go around the axis (here `torusFan ∘ fanInversion` stands in
the place of the chart around the point which the fan leaves). But a fan of one handlebody
makes no value: no scalar is a value of `ℝ³` with this frame, since a value is the scalar of a
framed diagram of a closed manifold. -/
theorem isFan_solidTorus_and_not_isFramedManifoldValue {k H : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] [Module.Finite k H]
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (z : k) :
    IsPresentedFraming.IsFan (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
        (fun _ => axisFrame) solidTorus solidTorusExterior (fun _ : Fin 1 => meridianCircle) 1
        (fun w => torusFan (IsPresentedFraming.fanInversion w)) torusFan ∧
      ¬ IsFramedManifoldValue k H o (fun _ => axisFrame) z :=
  ⟨isFan_torusFan, not_isFramedManifoldValue_euclideanSpace o _ z⟩

/-- Non-example. The empty manifold is compact and has no boundary, but no scalar is a value
of it: a manifold with a Heegaard diagram has a point. -/
theorem not_isFramedManifoldValue_of_isEmpty {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] [IsEmpty M] (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) :
    ¬ IsFramedManifoldValue k H o F z := by
  rintro ⟨F', g, H₁, H₂, α, β, -, -, -, h⟩
  exact not_isFramedValue_of_isEmpty o F' H₁ H₂ α β z h

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- Example and value (the 3-sphere). Let `H` be any finite-dimensional Hopf algebra over a
field `k`. On the 3-sphere of unit quaternions with its standard orientation, the quaternion
framing `Manifold.quatFrame`, whose three vector fields are `x ↦ x i`, `x j`, `x k` (seen in
`ℝ⁴`, the tangent vector `F x a` is the quaternion product `quatMulIm x a`), has the value `1`:
the diagram of genus zero on the two hemispheres `0 ≤ x₀` and `x₀ ≤ 0` presents this framing
(`Kuperberg.isPresented_sphere`), and it has no circles and no crossings, so its scalar
is the empty product. -/
theorem isFramedManifoldValue_sphere_one :
    (∀ (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (a : EuclideanSpace ℝ (Fin 3)),
      mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          ⟨x, hx⟩ (Manifold.quatFrame ⟨x, hx⟩ a) = quatMulIm x a) ∧
      IsFramedManifoldValue k H (Manifold.sphereOrientation 3) Manifold.quatFrame 1 :=
  ⟨fun x hx a => Manifold.mvfderiv_coe_quatFrame ⟨x, hx⟩ a,
    ((isFramedValue_sphere_iff k H (fun i => i.elim0) (fun i => i.elim0) 1).2
      rfl).isFramedManifoldValue (isPresented_sphere _ _)⟩

/-- Example and value (the 3-sphere, framings homotopic to the quaternion framing). Twist the
quaternion framing `(b₁, b₂, b₃)` of the 3-sphere about its first vector by `r` full turns, for
any continuous function `r` on the sphere: the frame field
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)` has the value `1` as well.
It is homotopic to the quaternion framing, which the diagram of genus zero presents. -/
theorem isFramedManifoldValue_sphere_twist_one {r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hr : Continuous r)
    {F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF' : ∀ p v, F' p v = Manifold.quatFrame p (planeTurnVec (r p) v)) :
    IsFramedManifoldValue k H (Manifold.sphereOrientation 3) F' 1 :=
  (isFramedManifoldValue_twist_iff Manifold.isFraming_quatFrame hr hF').2
    (isFramedManifoldValue_sphere_one k H).2

/-- Non-example (the 3-sphere, a negatively oriented frame field). The frame field
`x ↦ (-x i, -x j, -x k)` of the 3-sphere, the quaternion frame after the point reflection of
`ℝ³`, is negatively oriented: it is not a framing for the standard orientation of the sphere,
and no scalar is a value of it, although it differs from the quaternion framing, which has
the value `1`, by a constant linear map. -/
theorem not_isFramedManifoldValue_sphere_neg_quatFrame (z : k) :
    ¬ IsFramedManifoldValue k H (Manifold.sphereOrientation 3)
      (fun p => (LinearEquiv.neg ℝ).trans (Manifold.quatFrame p)) z := by
  intro h
  have h1 := Manifold.IsFraming.det_trans_symm_pos Manifold.isFraming_quatFrame h.isFraming
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have e : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (((LinearEquiv.neg ℝ).trans (Manifold.quatFrame p)).trans (Manifold.quatFrame p).symm :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (-1 : ℝ) • LinearMap.id := fun p => by
    ext v
    simp
  rw [e, LinearMap.det_smul, LinearMap.det_id] at h1
  norm_num at h1

/-- Non-example of the presented position (the 3-sphere, the right-invariant frame). The frame
field `x ↦ (i x, j x, k x)`, written out in `ℝ⁴` in the first clause, is a framing, and the
diagram of genus zero on the hemispheres framed by it has the scalar `1`, as it has for
`x ↦ (x i, x j, x k)`. But the diagram does not present it: near no point of the equator is
`x ↦ i x` the model of the combing in a chart which straightens the equator and preserves the
orientation. So the presented position is a condition of its own, and a diagram's scalar is
not by itself a value of the framing by which the diagram is framed. -/
theorem isFramedValue_rightQuatFrame_and_not_isPresented
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∀ (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (a : EuclideanSpace ℝ (Fin 3)),
      mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          ⟨x, hx⟩ (rightQuatFrame ⟨x, hx⟩ a) =
        !₂[-x 1 * a 0 - x 2 * a 1 - x 3 * a 2, x 0 * a 0 + x 3 * a 1 - x 2 * a 2,
          -x 3 * a 0 + x 0 * a 1 + x 1 * a 2, x 2 * a 0 - x 1 * a 1 + x 0 * a 2]) ∧
      IsFramedValue k H (Manifold.sphereOrientation 3) rightQuatFrame
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β 1 ∧
      ¬ Integrals.IsFramedValue.IsPresented (Manifold.sphereOrientation 3) rightQuatFrame
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β := by
  refine ⟨fun x hx a => mvfderiv_coe_rightQuatFrame ⟨x, hx⟩ a, ?_,
    not_isPresented_rightQuatFrame α β⟩
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  simpa [framedContraction_empty] using IsFramedValue.of_isFramedHeegaardCode P
    (Module.finBasis k H)
    (isFramedHeegaardCode_rightQuatFrame α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0)
    (el := Fin.elim0) (mu := Fin.elim0) (fun i => i.elim0) (fun j => j.elim0)

/-- Property (invariance under homotopies of the framing, on an example). The quaternion
framing of the 3-sphere and `Kuperberg.cliffordFrame` are homotopic, and for every
finite-dimensional Hopf algebra the diagram of genus zero framed by the first and the diagram of
genus one on the Clifford torus framed by the second have the same scalar `1`. With the exponent
`n` in place of `n + 1` the second would be `-1` on Sweedler's algebra. -/
theorem framingHomotopic_cliffordFrame_and_isFramedValue
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold.FramingHomotopic (Manifold.sphereOrientation 3) Manifold.quatFrame cliffordFrame ∧
      IsFramedValue k H (Manifold.sphereOrientation 3) Manifold.quatFrame
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β 1 ∧
      IsFramedValue k H (Manifold.sphereOrientation 3) cliffordFrame
        cliffordLowerTorus cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ => cliffordUpperCircle) 1 :=
  ⟨framingHomotopic_quatFrame_cliffordFrame, (isFramedValue_sphere_iff k H α β 1).2 rfl,
    (isFramedValue_clifford_iff k H 1).2 rfl⟩

end ManifoldExamples

section SphereCircle

open Hopf

variable (k : Type*) [Field k]

/-- Example (a presented framing of genus one). The product of the 2-sphere and the circle, read
as punctured space modulo the dilation by `64`, with the frame `Kuperberg.SphereCircle.frame`,
is presented by its diagram of genus one: the two solid tori over the closed hemispheres with
one meridian circle of each, over different points of the circle factor. The circles do not
meet and have the total rotations `-1/2` and `1/2`, so for every finite-dimensional Hopf algebra
`Tr(S²)` is the scalar of this diagram: the source's value for this manifold when `n = k = 0`
(p. 34). -/
theorem isPresented_and_isFramedValue_sphereCircle (H : Type*) [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] :
    Integrals.IsFramedValue.IsPresented SphereCircle.orientation SphereCircle.frame
        SphereCircle.lowerBody SphereCircle.upperBody SphereCircle.lowerCircle
        SphereCircle.upperCircle ∧
      IsFramedValue k H SphereCircle.orientation SphereCircle.frame SphereCircle.lowerBody
        SphereCircle.upperBody SphereCircle.lowerCircle SphereCircle.upperCircle
        (LinearMap.trace k H (antipode k ∘ₗ antipode k)) := by
  refine ⟨SphereCircle.isPresented, ?_⟩
  have := SphereCircle.boundarylessManifold
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  have h := IsFramedValue.of_isFramedHeegaardCode P (Module.finBasis k H)
    (SphereCircle.isFramedHeegaardCode isEmptyElim isEmptyElim)
    (el := fun _ => 0) (mu := fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)
  simpa [framedContraction_nil_nil_zero_zero] using h

/-- Value (genus one; source p. 34). For every finite-dimensional Hopf algebra the trace of the
square of the antipode is a value of the product of the 2-sphere and the circle with this
framing. -/
theorem isFramedManifoldValue_sphereCircle (H : Type*) [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] :
    IsFramedManifoldValue k H SphereCircle.orientation SphereCircle.frame
      (LinearMap.trace k H (antipode k ∘ₗ antipode k)) :=
  have h := isPresented_and_isFramedValue_sphereCircle k H
  h.2.isFramedManifoldValue h.1

/-- Value (group algebras; source p. 34). For the group algebra of a finite group `G`, the order
of `G` is a value of the product of the 2-sphere and the circle with this framing: the number of
homomorphisms to `G` from its fundamental group. -/
theorem isFramedManifoldValue_sphereCircle_groupAlgebra (G : Type*) [Group G] [Fintype G] :
    IsFramedManifoldValue k (MonoidAlgebra k G) SphereCircle.orientation SphereCircle.frame
      (Fintype.card G : k) := by
  have h := isFramedManifoldValue_sphereCircle k (MonoidAlgebra k G)
  rwa [antipode_comp_antipode_groupAlgebra, LinearMap.trace_id, finrank_groupAlgebra] at h

/-- Value (Sweedler's algebra). The product of the 2-sphere and the circle with this framing has
the value `0`. This is not the scalar of a diagram without circles, which is `1`. -/
theorem isFramedManifoldValue_sphereCircle_sweedler :
    IsFramedManifoldValue k (Sweedler k) SphereCircle.orientation SphereCircle.frame 0 := by
  have h := isFramedManifoldValue_sphereCircle k (Sweedler k)
  rwa [_root_.Hopf.sweedler_trace_antipode_sq] at h

end SphereCircle


section Tensor

open Hopf TensorProduct Module

variable {k A A' : Type*} [Field k] [Ring A] [Ring A'] [HopfAlgebra k A] [HopfAlgebra k A']
  [Module.Finite k A] [Module.Finite k A']
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- Property (tensor products of Hopf algebras; source p. 1). A scalar of a framed Heegaard
diagram for the tensor product of two finite-dimensional Hopf algebras is the product of scalars
of the same diagram for the two algebras. The diagram, its rotation numbers and its twists are
the same; the integrals, the twisted integrals and the maps at the crossings are tensor
products. -/
theorem IsFramedValue.exists_mul_of_tensor {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {z : k}
    (h : IsFramedValue k (A ⊗[k] A') o F H₁ H₂ α β z) :
    ∃ x y : k, IsFramedValue k A o F H₁ H₂ α β x ∧ IsFramedValue k A' o F H₁ H₂ α β y ∧
      z = x * y := by
  have hc : CompactSpace M := h.1
  have hb : BoundarylessManifold I M := h.2.1
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := A)
  obtain ⟨Q⟩ := nonempty_integralPair (k := k) (H := A')
  let bA := Module.finBasis k A
  let bB := Module.finBasis k A'
  obtain ⟨c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩ :=
    (isFramedValue_iff_of_integrals (P.tensor Q) (Module.finBasis k (A ⊗[k] A')) o F H₁ H₂ α β
      z).1 h
  refine ⟨_, _, IsFramedValue.of_isFramedHeegaardCode P bA hcode hel hmu,
    IsFramedValue.of_isFramedHeegaardCode Q bB hcode hel hmu, ?_⟩
  obtain ⟨ε, hε⟩ := exists_isHeegaardCode_of_isFramedHeegaardCode hcode
  rw [← framedContraction_tensor]
  refine framedContraction_eq_of_basis _ _ _ _ _ _ t ?_ ?_
  · simpa [List.map_ofFn, Function.comp_def] using hε.count_lower
  · simpa [List.map_ofFn, Function.comp_def] using hε.count_upper

/-- Property (tensor products, with the converse; source p. 1). On a manifold modelled on `ℝ³`,
the product of the scalars of a framed diagram for two Hopf algebras is its scalar for their
tensor product, and no other. -/
theorem isFramedValue_tensor_iff {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N}
    {F : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : ℕ}
    {H₁ H₂ : Set N} {α β : Fin g → Circle → N} {x y : k}
    (hx : IsFramedValue k A o F H₁ H₂ α β x) (hy : IsFramedValue k A' o F H₁ H₂ α β y) (z : k) :
    IsFramedValue k (A ⊗[k] A') o F H₁ H₂ α β z ↔ z = x * y := by
  have h1 : ∀ w, IsFramedValue k (A ⊗[k] A') o F H₁ H₂ α β w → w = x * y := fun w hw => by
    obtain ⟨x', y', hx', hy', rfl⟩ := hw.exists_mul_of_tensor
    rw [hx'.unique hx, hy'.unique hy]
  refine ⟨h1 z, fun hz => ?_⟩
  have hc : CompactSpace N := hx.1
  have hb : BoundarylessManifold (𝓡 3) N := hx.2.1
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := A ⊗[k] A')
  obtain ⟨-, -, -, -, -, c, lower, upper, n, t, el, mu, hcode, hel, hmu, -⟩ := id hx
  have h := IsFramedValue.of_isFramedHeegaardCode P (Module.finBasis k (A ⊗[k] A')) hcode hel hmu
  rwa [hz, ← h1 _ h]

/-- Property (tensor products; source p. 1). Every value of a framed manifold for the tensor
product of two Hopf algebras is a product of values of the same framed manifold for the two. -/
theorem IsFramedManifoldValue.exists_mul_of_tensor {z : k}
    (h : IsFramedManifoldValue k (A ⊗[k] A') o F z) :
    ∃ x y : k, IsFramedManifoldValue k A o F x ∧ IsFramedManifoldValue k A' o F y ∧
      z = x * y := by
  obtain ⟨F', g, H₁, H₂, α, β, hD, hF, hp, hz⟩ := h
  obtain ⟨x, y, hx, hy, he⟩ := hz.exists_mul_of_tensor
  exact ⟨x, y, ⟨F', g, H₁, H₂, α, β, hD, hF, hp, hx⟩,
    ⟨F', g, H₁, H₂, α, β, hD, hF, hp, hy⟩, he⟩

/-- Value (tensor products). For the tensor product of two Hopf algebras the product of the two
traces `Tr(S²)` is a value of the product of the 2-sphere and the circle with its framing of
genus one. -/
theorem isFramedManifoldValue_sphereCircle_tensor :
    IsFramedManifoldValue k (A ⊗[k] A') SphereCircle.orientation SphereCircle.frame
      (LinearMap.trace k A (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) *
        LinearMap.trace k A' (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)) := by
  have h := isFramedManifoldValue_sphereCircle k (A ⊗[k] A')
  have he : (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k : A ⊗[k] A' →ₗ[k] A ⊗[k] A') =
      TensorProduct.map (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)
        (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) :=
    TensorProduct.ext' fun a b => by simp
  rwa [he, LinearMap.trace_tensorProduct'] at h

end Tensor

section GroupRelations

open Hopf Module

variable {k : Type*} [Field k]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- Value (group algebras; source p. 1). For the group algebra of a finite group `G` of order
not zero in the field, every value of every framed manifold is the number of homomorphisms to
`G` from the group presented by a Heegaard diagram of the manifold: one generator for each lower
circle, the crossing `x` lying on the circle `idx x`, and for each upper circle the relation
given by its crossings with their signs. This presentation is the source's reason for the value
`|Hom(π₁ M, G)|`; the diagram is of the manifold with its orientation and the framing plays no
part. -/
theorem IsFramedManifoldValue.exists_card_solutions_of_groupAlgebra (G : Type*) [Group G]
    [Fintype G] [DecidableEq G] (hG : (Fintype.card G : k) ≠ 0) {z : k}
    (h : IsFramedManifoldValue k (MonoidAlgebra k G) o F z) :
    ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ)
      (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ) (idx : Fin c → Fin g),
      Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
      (∀ i x, x ∈ lower i ↔ idx x = i) ∧
      z = ((Finset.univ.filter fun u : Fin g → G =>
        ∀ j, ((upper j).map fun x => u (idx x) ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) := by
  have hd : (finrank k (MonoidAlgebra k G) : k) ≠ 0 := by rwa [finrank_groupAlgebra]
  obtain ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, rfl⟩ :=
    h.exists_codeValue Hopf.isInvolutory_groupAlgebra hd Hopf.isLeftIntegral_groupSum
      Hopf.isLeftIntegralOn_coeffOne (Hopf.groupSum_coeff 1) (MonoidAlgebra.basis G k)
  obtain ⟨-, i, j, s, t, -, -, -, -, hlow, -⟩ := id hcode
  have hidx : ∀ i₀ x, x ∈ lower i₀ ↔ i x = i₀ := fun i₀ x => (hlow i₀).2 x
  refine ⟨g, H₁, H₂, α, β, c, lower, upper, ε, i, hcode, hidx, ?_⟩
  rw [codeValue_groupAlgebra_eq_card_solutions lower (List.ofFn upper) ε i hidx]
  simp

end GroupRelations

end Kuperberg
