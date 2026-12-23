/-
The orientation of the solutions over a cobordism of links with an arc in the 3-sphere from an
almost complex structure: the sign by which an isolated solution carries orientations of its
limit on the incoming end to orientations of its limit on the outgoing end.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.CobordismNorms

/-!
# The sign of an isolated solution over a cobordism

A point of a regular zero-dimensional moduli space over a cobordism is a solution `A` of the
perturbed anti-self-duality equations whose linearised operator `D_A` with gauge fixing is a
bijection from `L²₁` onto `L²`.

An almost complex structure `J` on the cobordism, with the surface a complex curve and orthogonal
for the orbifold metric, joins `D_A` to a complex linear operator, by the operators
`D^s_A = (1 - s/2) D_A - (s/2) I' D_A I`.  Complex linear operators are oriented by their complex
structure, and the invertible operator `D_A` has a canonical orientation; glued to the
operator of its incoming limit and deformed, it becomes the complex linear operator glued to the
operator of its outgoing limit.  So it carries each orientation of the incoming limit to one of the
outgoing one.

An orientation of the determinant line of a Fredholm operator is a class of framings.  The operators
whose determinant lines are oriented act on the Sobolev spaces `exp(-ε t) L²₁` for a small weight
`ε > 0`: an operator that is complex linear on an end can have bounded oscillating solutions there,
and with one weight on both ends such operators are still Fredholm and their determinant lines
multiply when cylinders are glued.

## Main definitions

* `SingularInstanton.IsOrbifoldForm`: the smooth 1-forms of the orbifold.
* `SingularInstanton.cobordismSpaces`: the data of these spaces over a cobordism.
* `SingularInstanton.IsIsolatedInstanton`: the points of the regular zero-dimensional moduli
  spaces.
* `SingularInstanton.deformedOperator`: the homotopy from `D_A` to a complex linear operator.
* `SingularInstanton.gluingCutoff`: the functions of the time along which orientations are
  transported.
* `SingularInstanton.endOrientations`: the two orientations of a connection of an end.
* `SingularInstanton.HasTransportSign`: the sign of the transport, for bare data.
* `SingularInstanton.HasProductSign`: the sign by which the orientations of a linearised operator
  and of its two limits differ.
* `SingularInstanton.AuxData.IsPathOrientation`: the orientation of a path on a cylinder that
  orientations of its two ends give.
* `SingularInstanton.HasJoinedSign`: the sign by which the orientations of two connections over a
  cobordism and of paths that join their limits on the ends differ.
* `SingularInstanton.CobordismData.IsInstanton`, `SingularInstanton.CobordismData.moduliSpace`,
  `SingularInstanton.CobordismData.IsTransverse`: the solutions over a cobordism with singular
  bundle data, their moduli spaces, and regular data.
* `SingularInstanton.CobordismData.orientations`: the two I-orientations of a cobordism.
* `SingularInstanton.IsCobordismSign`: the sign of a point of the zero-dimensional moduli space
  over a cobordism with singular bundle data and an I-orientation, for orientations of its two
  limits.
* `SingularInstanton.IsOrientingStructure`, `SingularInstanton.IsEndFraming`: the conditions on
  bare data under which families of solutions are oriented, on smooth sections of a small weight.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace SingularInstanton

/-! ### Smooth connections of the orbifold -/

/-- The value of the 1-form `u = γ dt + b` at the time `t` and the point `x` on the tangent vector
with the components `c` in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def formValue (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) (c : Fin 4 → ℝ) : ℍ[ℝ] :=
  c 0 • (u t).1 x + ∑ k : Fin 3, c k.succ • (u t).2 k x

/-- The metric with the Gram matrix `G` is a smooth Riemannian metric on the double cover
`w² = ζ(t, x)` over `U`, also at the points with `w = 0`. -/
def IsSmoothOnCover (G : Gram4) (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ) : Prop :=
  ∃ Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ, ContDiff ℝ ∞ Q ∧
    (∀ (p ξ : ℝ × ℍ[ℝ] × ℂ) (r : ℝ), Q (p, r • ξ) = r ^ 2 * Q (p, ξ)) ∧
    (∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover U ζ → w ≠ 0 →
      ∀ c : Fin 4 → ℝ, ∑ μ, ∑ ν, G t x μ ν * c μ * c ν =
        Q ((t, x, w), liftVector x c (surfaceDeriv ζ (t, x) c / (2 * w)))) ∧
    ∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover U ζ →
      ∀ (c : Fin 4 → ℝ) (z : ℂ), 2 * w * z = surfaceDeriv ζ (t, x) c → c ≠ 0 ∨ z ≠ 0 →
        0 < Q ((t, x, w), liftVector x c z)

/-- The 1-form `u` over `ℝ × S³` with values in the imaginary quaternions, given over the slices
`W t` off the singular set, is a smooth 1-form of the orbifold with singular set `S` and metric `G`
with values in the adjoint bundle of the connection `A₀`: near every point there is a double cover
`w² = ζ(t, x)` on which the metric is smooth, and over it `u` is a sum `∑ Λ_i n_i` for smooth
1-forms `Λ_i` of the double cover and smooth sections `n_i` of unit length of the bundle.  Smooth
are sections whose covariant derivatives for `A₀` are `∑ Ω_ij n_j` for smooth 1-forms `Ω_ij`, such
as parallel ones. -/
def IsOrbifoldForm (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ u : PairPath) : Prop :=
  ∀ t₀ x₀, ‖x₀‖ = 1 → ∃ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ) (m : ℕ)
      (n : Fin m → ℝ × ℍ[ℝ] × ℂ → ℍ[ℝ])
      (Λ : Fin m → ℝ × ℍ[ℝ] × ℂ → (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] ℝ)
      (Ω : Fin m → Fin m → ℝ × ℍ[ℝ] × ℂ → (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] ℝ),
    (t₀, x₀) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsSmoothOnCover G U ζ ∧ (∀ i, ContDiff ℝ ∞ (Λ i)) ∧
      (∀ i j, ContDiff ℝ ∞ (Ω i j)) ∧
      ∀ t x w, (t, x, w) ∈ doubleCover U ζ → x ∈ W t →
        (∀ i, ‖n i (t, x, w)‖ = 1 ∧ (n i (t, x, w)).re = 0 ∧
          DifferentiableAt ℝ (n i) (t, x, w)) ∧
        ∀ c : Fin 4 → ℝ,
          let v := liftVector x c (surfaceDeriv ζ (t, x) c / (2 * w))
          formValue u t x c = ∑ i, Λ i (t, x, w) v • n i (t, x, w) ∧
            ∀ i, fderiv ℝ (n i) (t, x, w) v + ⁅formValue A₀ t x c, n i (t, x, w)⁆ =
              ∑ j, Ω i j (t, x, w) v • n j (t, x, w)

/-! ### Isolated solutions -/

/-- The data of the weighted spaces over a cobordism, where `W t` is the complement of the singular
set in the slice at the time `t` and `G` the Gram matrix of the metric: operators act on 1-forms and
have pairs of a function and a self-dual 2-form as values. -/
def cobordismSpaces (W : ℝ → Set ℍ[ℝ]) (G : Gram4) : SobolevData where
  slice := W
  density t x := Real.sqrt (G t x).det
  density_nonneg _ _ := Real.sqrt_nonneg _
  norm := formNorm G
  isPointwiseNorm_norm := exists_formNorm_eq G
  valueNorm := selfDualNorm G
  isPointwiseNorm_valueNorm := exists_selfDualNorm_eq G

/-- The index of the linearised operator `D_A` with gauge fixing, from `L²₁` to `L²`, is `d`: the
number of the equations of a framing minus the number of its unknowns. -/
def HasIndex (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A : PairPath) (d : ℤ) : Prop :=
  let S := cobordismSpaces W G
  let D := cobordismOperator W G P A
  ∃ b : Border SectionClass SectionClass,
    b.IsFraming (S.extend D 0) (S.domain D 0) (S.values 0) S.forms ∧ (b.n : ℤ) - b.m = d

/-- The linearised operator `D_A` with gauge fixing is onto, from `L²₁` to `L²`: a solution `A` is a
regular point of its moduli space. -/
def IsRegularAt (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A : PairPath) : Prop :=
  let S := cobordismSpaces W G
  let D := cobordismOperator W G P A
  Set.SurjOn (S.extend D 0) (S.domain D 0) (S.values 0)

/-- The connection `A` over a cobordism is a point of a regular zero-dimensional moduli space of
solutions from the connection `β₁` of the incoming end to the connection `β₀` of the outgoing
end: it solves the perturbed anti-self-duality equations, and its linearised operator `D_A` with
gauge fixing is a bijection from `L²₁` onto `L²`, that is, it is onto and has index zero.  Here
`W t` is the slice at the time `t` on which the equations are read, `G` the Gram matrix of the
metric, `P` the perturbation term, `A₀` the model connection, and `M₁`, `M₀` the model connections
of the two ends.  For a surface with singular bundle data they are the complement of the surface
and the sheet, the orbifold metric, the perturbation term and the singular model connection of
`SingularInstanton.CobordismData`.  Over a cobordism with regular data the gauge classes of these
connections are the moduli space of dimension zero
(`SingularInstanton.CobordismData.moduliSpace_zero`), and for `k ≥ 3` they are the gauge classes of
those solutions of class `L²_k` at which the linearised operator is onto and has the index zero
(`SingularInstanton.CobordismData.image_isIsolatedInstanton`).

Convention: generalised to any slices, Gram field, term and model `A₀`; those of a surface with singular bundle data give the page's (W,S,P). A solution is a smooth representative that decays to its limits. Regular of dimension zero: `D_A` onto with index 0, i.e. bijective. 

See more: kronheimer-mrowka-unknot-detector p.39
See more: kronheimer-mrowka-unknot-detector p.40 -/
def IsIsolatedInstanton (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
    (M₁ M₀ β₁ β₀ : Form) (A : PairPath) : Prop :=
  IsCobordismInstanton W G P A₀ M₁ M₀ β₁ β₀ A ∧
    Set.BijOn ((cobordismSpaces W G).extend (cobordismOperator W G P A) 0)
      ((cobordismSpaces W G).domain (cobordismOperator W G P A) 0) ((cobordismSpaces W G).values 0)

/-! ### The complex linear operator -/

/-- The complex structure `I u = -u ∘ J` that an almost complex structure `J` of `ℝ × S³`, given
by its matrix in the frame, defines on the 1-forms `u = γ dt + b`. -/
def oneFormStructure (J : Gram4) (u : PairPath) : PairPath := fun t =>
  applyMatrix (fun x => -(J t x).transpose) (u t)

/-- The complex structure `I' = N I N⁻¹` on the values of `D_A`, the pairs of a function and a
self-dual 2-form given by its electric part: here `I u = -u ∘ J` and `N` is the symbol of `D_A`
on `dt` for the metric with Gram matrix `G`.  When `J` is orthogonal for the metric and
compatible with the orientation, it is the complex structure of `Λ^{0,0} ⊕ Λ^{0,2}` and the
symbol of `D_A` is complex linear on every covector. -/
def valueStructure (G J : Gram4) (w : PairPath) : PairPath := fun t =>
  applyMatrix (fun x => symbolMatrix (G t x) * -(J t x).transpose * (symbolMatrix (G t x))⁻¹) (w t)

/-- The operator `D^s_A = (1 - s/2) D_A - (s/2) I' D_A I` over the cobordism, for a function `s` of
the time, where `I` is `SingularInstanton.oneFormStructure` and `I'` is
`SingularInstanton.valueStructure`.  Where `s = 0` this is `D_A`, and where `s = 1` it is the
complex linear part `(D_A - I' D_A I) / 2` of `D_A`. -/
def deformedOperator (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4)
    (A : PairPath) (s : ℝ → ℝ) (u : PairPath) : PairPath := fun t =>
  (1 - s t / 2) • cobordismOperator W G P A u t -
    (s t / 2) • valueStructure G J (cobordismOperator W G P A (oneFormStructure J u)) t

/-- The transition from the operator that is complex linear, at `-∞`, to the linearised operator, at
`+∞`: it is `1` for `t ≤ -1` and `0` for `t ≥ 0`. -/
def endTransition (t : ℝ) : ℝ := Real.smoothTransition (-t)

/-- The functions `s_r` of the time along which orientations are transported, for `0 ≤ r ≤ 1`:
`s₀(t + T - 2rT)` for the transition function `s₀` that is `1` for `t ≤ -1` and `0` for `t ≥ 0`.
The transition moves from the time `-T` to the time `T`. -/
def gluingCutoff (T r t : ℝ) : ℝ := endTransition (t + T - 2 * r * T)

/-! ### Orientations -/

/-- The orientations of the operator `D`: the classes of its framings, two framings being in one
class when their relative sign is `1`.  They are the two orientations of the determinant line of
`D`. -/
def SobolevData.orientations (S : SobolevData) (D : PairPath → PairPath) :
    Set (Set (Border PairPath PairPath)) :=
  {o | ∃ b, S.IsFraming D b ∧ o = {b' | S.IsFraming D b' ∧ S.HasRelSign D b b' 1}}

/-- The set `Λ̄(β)` of the orientations of a perturbed critical point `β` of a link with an arc `Γ`,
or of the base point `β = θ` of the auxiliary data `a`, for the translation invariant almost complex
structure of the vector field `J`: the orientations of the determinant line of
`SingularInstanton.endOperator`, the operator over `ℝ × S³` which is `d/dt + K_β` for `t ≥ 0` and
the complex linear version of this operator for `t ≤ -1`, on the Sobolev spaces of all small
positive weights.  For tame perturbations, those of the source, it has two elements
(`SingularInstanton.AuxData.ncard_endOrientations`), and orientations of `θ` and of `β` give exactly
one orientation of the paths from `θ` to `β`
(`SingularInstanton.AuxData.existsUnique_isPathOrientation`): this is the source's
`Λ(θ, β) = Λ̄(θ) Λ̄(β)`.

Convention: `Y = S³` and trivial `φ`, so `β` is a connection and not a class; it need not be critical: it may be the base point, and for others the set is empty, as a default; an orientation of a determinant line is a class of framings of relative sign `1`; one small weight; `J` is normalised for the metric. 

The determinant line is `det (ker L) ⊗ (det (coker L))^*` for the operator `L` between the spaces of
a small weight: `SingularInstanton.AuxData.existsUnique_endOrientations_equiv_ray`.  The elements of
`Λ̄(β)` are also the orientations of the source's operator, which is `∂̄_β + ∂̄_β*` for `t ≤ -1`:
`SingularInstanton.AuxData.existsUnique_endOrientations_equiv_dolbeault`.  For every other
connection the set is empty.

See more: kronheimer-mrowka-unknot-detector p.63
See more: kronheimer-mrowka-unknot-detector p.64 -/
def endOrientations {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
    (a : AuxData Γ M) (J : TangentField Γ.link) (β : Form) :
    Set (Set (Border PairPath PairPath)) :=
  {o ∈ (cylinderData Γ.complement a.metric).orientations
      (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) |
    β ∈ criticalSet Γ.complement a.metric M a.perturbation ∨
      ∀ i, Set.EqOn (β i) (a.basepoint i) Γ.complement}

/-- The sign of the isomorphism `det D ⊗ det D' = det (D ⊕ D')` for the framings `b` of `D` and `b'`
of `D'`: the product of the orientations that they give is this sign times the orientation that `b`
followed by `b'` gives.  With it the product does not change when an unknown and the equation that
determines it are added to `b`. -/
def Border.productSign {U T : Type*} (b b' : Border U T) : ℤ := (-1) ^ (b.m * (b'.m + b'.n))

/-- Transport carries the borders `b₁ T` of `D_A` glued to the operator of its incoming limit at the
time `-T` to `σ` times the framing `b₀` of the outgoing limit, where `σ` is `1` or `-1`: the complex
linear operator `D¹_A` has complex framings, and for each of them, `f`, each small weight and then
all large `T`, the border `b₁ T` goes to `f` followed by `b₀` moved to the time `T`, with the sign
`σ`, along the operators `D^{s_r}_A`, `0 ≤ r ≤ 1`.  Here `W t` is the slice of the complement of the
singular set at the time `t`, `G` the Gram matrix of the metric, `P` the perturbation term and `J`
the almost complex structure.  The sign does not change along a gauge transformation over the
cobordism that is constant in the time on both ends, the framings being carried along:
`SingularInstanton.CobordismData.hasTransportSign_of_gauge`. -/
def HasTransportSign (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4)
    (b₁ : ℝ → Border PairPath PairPath) (b₀ : Border PairPath PairPath) (A : PairPath) (σ : ℤ) :
    Prop :=
  let S := cobordismSpaces W G
  let complexFramings := {f | S.IsComplexFraming (deformedOperator W G P J A fun _ => 1)
    (oneFormStructure J) (valueStructure G J) f}
  (σ = 1 ∨ σ = -1) ∧ complexFramings.Nonempty ∧ ∀ f ∈ complexFramings,
    S.IsTransportSign (fun T r => deformedOperator W G P J A (gluingCutoff T r)) b₁
      (fun T => f.append (b₀.transport (shift T) (shift (-T)))) σ

/-- The orientations `o`, `o₁` and `o₀` of the operator `D_A` of a connection `A` over `ℝ × S³` and
of its limits satisfy `o o₁ = σ o₀`, for the almost complex structure `J`: for framings `b`, `b₁`,
`b₀` in them, transport carries `b` followed by `b₁` at the time `-T` to a complex framing followed
by `b₀` at the time `T`, with the sign `σ` times that of the product of `b` and `b₁`. -/
def HasProductSign (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4) (A : PairPath)
    (o o₁ o₀ : Set (Border PairPath PairPath)) (σ : ℤ) : Prop :=
  ∀ b ∈ o, ∀ b₁ ∈ o₁, ∀ b₀ ∈ o₀,
    HasTransportSign W G P J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A
      (b.productSign b₁ * σ)

/-- The path of connections over a cylinder that is `θ` where the function `s` of the time is `1`
and `β` where it is `0`.  For `s = endTransition` it goes from `θ` to `β`. -/
def endPath (θ β : Form) (s : ℝ → ℝ) (t : ℝ) : Form := β + s t • (θ - β)

/-- The set `κ` is the orientation in `Λ(β) = Λ(θ, β)` that a pair `o = (o', o'')` of orientations
of the base point `θ` and of `β` gives by `Λ(θ, β) = Λ̄(θ) Λ̄(β)`: an orientation of the linearised
operator of a path from `θ` to `β` over the cylinder of the end, on the Sobolev spaces of all small
positive weights, with `κ o' = o''`.  That is, for framings `k`, `p` and `q` in `κ`, `o'` and `o''`,
transport carries `k` at the time `T` followed by `p` at the time `-T` to a complex framing `c` at
the time `-T` followed by `q` at the time `T`, with the sign of the product of `k` and `p`.  Here
`J` is the vector field by which `θ` and `β` are oriented. -/
def AuxData.IsPathOrientation {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Form} (a : AuxData Γ M) (J : TangentField Γ.link) (β : Form)
    (o : Set (Border PairPath PairPath) × Set (Border PairPath PairPath))
    (κ : Set (Border PairPath PairPath)) : Prop :=
  let S := cylinderData Γ.complement a.metric
  let v := unitField a.metric J.toFun
  let I : PairPath → PairPath := fun u t => complexStructure a.metric v (u t)
  let D := transitionOperator Γ.complement a.metric a.perturbation v
  let C := endPath a.basepoint β
  κ ∈ S.orientations (linearizedOperator Γ.complement a.metric a.perturbation (C endTransition)) ∧
    ∃ c, S.IsComplexFraming (D (C endTransition) fun _ => 1) I I c ∧ ∀ k ∈ κ, ∀ p ∈ o.1, ∀ q ∈ o.2,
      S.IsTransportSign (fun T r => D (C (gluingCutoff T (1 - r))) (gluingCutoff T r))
        (fun T => (k.transport (shift T) (shift (-T))).append
          (p.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append
          (q.transport (shift T) (shift (-T)))) (k.productSign p)

/-- For a connection `A` from `β₁` to `β₀` and a connection `A'` from `θ₁` to `θ₀` over a cobordism,
the orientations `o` of `D_A` and `μ` of `D_{A'}` and the orientations `κ₁` and `κ₀` of paths from
`θ₁` to `β₁` and from `θ₀` to `β₀` over the ends satisfy `o κ₁ = σ κ₀ μ`, and `σ` is `1` or `-1`.

The path from `θ₁` to `β₁` at the time `-T`, followed by `A`, and `A'`, followed by the path from
`θ₀` to `β₀` at the time `T`, both go from `θ₁` to `β₀`.  For framings `b`, `k₁`, `k₀` and `m` in
the four orientations, transport along the segment between these connections carries `b` followed
by `k₁` to `k₀` followed by `m`, with the sign `σ` times those of the two products. -/
def HasJoinedSign (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (θ₁ θ₀ β₁ β₀ : Form)
    (A A' : PairPath) (o κ₁ κ₀ μ : Set (Border PairPath PairPath)) (σ : ℤ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ ∀ b ∈ o, ∀ k₁ ∈ κ₁, ∀ k₀ ∈ κ₀, ∀ m ∈ μ,
    (cobordismSpaces W G).IsTransportSign
      (fun T r => cobordismOperator W G P
        ((1 - r) • (A + fun t => (0, endTransition (t + T) • (θ₁ - β₁))) +
          r • (A' + fun t => (0, (1 - endTransition (t - T)) • (β₀ - θ₀)))))
      (fun T => b.append (k₁.transport (shift (-T)) (shift T)))
      (fun T => (k₀.transport (shift T) (shift (-T))).append m)
      (b.productSign k₁ * k₀.productSign m * σ)

/-- The gauge class of the perturbed critical point `β` of the auxiliary data `a`: the critical
points that gauge transformations of determinant one make of `β`.  It is empty when `β` is not
critical. -/
def AuxData.gaugeClass {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
    (a : AuxData Γ M) (β : Form) : Set Form :=
  let C := criticalSet Γ.complement a.metric M a.perturbation
  {B | β ∈ C ∧ B ∈ C ∧
    ∃ g ∈ gaugeGroup Γ.complement, ∀ k, ∀ x ∈ Γ.complement, B k x = gaugeTransform g β k x}

section Cobordism

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])}

/-- **A solution over the cobordism** with the data `c`, from `β₁` to `β₀`: the connection `A` is a
smooth connection of the orbifold bundle of `c`, it solves the perturbed anti-self-duality equations
`F_A⁺ + V̂(A) = 0`, and it tends to `β₁` on the incoming and to `β₀` on the outgoing end.  For tame
perturbations, critical `β₁` and `β₀` and `k ≥ 3` the gauge classes of these solutions are those of
the solutions of class `L²_k`, which form the moduli space of the source:
`SingularInstanton.CobordismData.image_sobolevSolutions`.

See more: kronheimer-mrowka-unknot-detector p.38
Convention: the connections and not their gauge classes; of the orbifold bundle that `c` gives; smooth on the orbifold, and with exponential decay to the limits in place of membership in `L²ₖ`; the limits may be any forms. -/
def CobordismData.IsInstanton (c : CobordismData S a₁ a₀) (β₁ β₀ : Form) (A : PairPath) : Prop :=
  IsOrbifoldForm S c.complement c.metric c.model (A - c.model) ∧
    IsCobordismInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A

/-- **The moduli space** `M(W, S, P; β₁, β₀)_d` over the cobordism with the data `c`, for perturbed
critical points `β₁` and `β₀` of the two ends: the gauge classes `[A]` of the solutions `A` from any
gauge representative `B₁` of `β₁` to any gauge representative `B₀` of `β₀` for which the linearised
operator `D_A` has the index `d`.  It is the union of the spaces `M_z` of the isomorphism classes
`z = [P, B₁, B₀]` with `gr_z = d`, which is the index without weights, as the critical points of
`a₁` and `a₀` are non-degenerate.  For tame perturbations and `k ≥ 3` the union over `d` of these
spaces is the moduli space of the solutions of class `L²_k`:
`SingularInstanton.CobordismData.bijOn_moduliSpace`.

See more: kronheimer-mrowka-unknot-detector p.39
Convention: for a surface without closed component; as a set; `P` is the bundle data of `c`, with which all classes `z` occur when the surface has no closed component; a class is that of a smooth solution; empty, as a default, when `β₁` or `β₀` is not critical; `gr_z` is the index without weights. -/
def CobordismData.moduliSpace (c : CobordismData S a₁ a₀) (β₁ β₀ : Form) (d : ℤ) :
    Set (Set PairPath) :=
  {O | ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A,
    O = cobordismGaugeOrbit c.complement A ∧ c.IsInstanton B₁ B₀ A ∧
      HasIndex c.complement c.metric c.perturbation A d}

/-- **Regular data** on a cobordism: at every solution between critical points of the two ends the
linearised operator `D_A` with gauge fixing is onto, from `L²₁` to `L²`. For finitely many
cobordisms to one link there are tame auxiliary data of this link for which it holds:
`FurtherProofs.Orbifold.exists_isTransverse`.

See more: kronheimer-mrowka-unknot-detector p.39
Convention: all moduli spaces `M_z(W, S, P; β₁, β₀)` that the bundle data of `c` show are regular; solutions are smooth on the orbifold; `L²₁` is the closure of the smooth sections in the graph norm of `D_A`. -/
def CobordismData.IsTransverse (c : CobordismData S a₁ a₀) : Prop :=
  ∀ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∀ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation, ∀ A, c.IsInstanton β₁ β₀ A →
      IsRegularAt c.complement c.metric c.perturbation A

/-- The connection `A_θ` over the cobordism with the data `c`: the model connection, changed on the
two ends so that it is the base point of the incoming end for `t ≤ -1` and that of the outgoing end
for `t ≥ 2`. -/
def CobordismData.baseConnection (c : CobordismData S a₁ a₀) : PairPath :=
  reference c.model M₁ M₀ a₁.basepoint a₀.basepoint

/-- **The two-element set `Λ(W, S, P)`** of the I-orientations of the cobordism with the data `c`:
the orientations of the determinant line of the linearised operator `D_{A_θ}` with gauge fixing, on
the Sobolev spaces of all small positive weights, for a connection `A_θ` that is equal to the base
points `θ₁`, `θ₀` of the auxiliary data on the two ends.  They are the orientations of
`det (ker L) ⊗ (det (coker L))^*` for this operator `L` between the spaces of a small weight:
`SingularInstanton.CobordismData.existsUnique_orientations_equiv_ray`.

See more: kronheimer-mrowka-unknot-detector p.40
See more: kronheimer-mrowka-unknot-detector p.39
Convention: the base points are given by connections and not by classes; an orientation of a determinant line is a class of framings of relative sign `1`. -/
def CobordismData.orientations (c : CobordismData S a₁ a₀) : Set (Set (Border PairPath PairPath)) :=
  (cobordismSpaces c.complement c.metric).orientations
    (cobordismOperator c.complement c.metric c.perturbation c.baseConnection)

/-- The orientations `o`, `o₁` and `o₀` of the operator `D_A` of a connection `A` over the cobordism
and of its limits satisfy `o o₁ = σ o₀` (`SingularInstanton.HasProductSign`), for the almost complex
structure `j`: the complex linear operators are those of the orthogonal structure that belongs to
`j` and the metric. -/
def CobordismData.HasProductSign (c : CobordismData S a₁ a₀) (j : AlmostComplexStructure S J₁ J₀)
    (A : PairPath) (o o₁ o₀ : Set (Border PairPath PairPath)) (σ : ℤ) : Prop :=
  SingularInstanton.HasProductSign c.complement c.metric c.perturbation (j.orthogonal c.metric) A
    o o₁ o₀ σ

/-- An almost complex structure on a cobordism gives the vector fields of the two ends. -/
instance : CoeOut (AlmostComplexStructure S J₁ J₀)
    (TangentField Γ₁.link × TangentField Γ₀.link) :=
  ⟨fun _ => (J₁, J₀)⟩

/-- The solution `A` in a zero-dimensional `M₀(W, S, P; β₁, β₀)` carries the orientation
`o₁ ∈ Λ(β₁)` to `σ = ±1` times `o₀ ∈ Λ(β₀)`: this is, on generators, the isomorphism
`ε([A]) : ℤΛ(β₁) → ℤΛ(β₀)` for the I-orientation `μ ∈ Λ(W, S, P)`.  For tame perturbations
`SingularInstanton.CobordismData.isCobordismSign_iff_isJoinedProduct` says so with the elements of
`Λ(βᵢ) = Λ(θᵢ, βᵢ)` themselves, the orientations of all paths from the base point `θᵢ` to `βᵢ`.  The
surface need not be orientable.  For tame perturbations every such solution has exactly one sign,
for given `μ`, `o₁` and `o₀`
(`SingularInstanton.CobordismData.existsUnique_isCobordismSign_of_isTame`).

Convention: `Λ(β) = Λ(θ, β)` is given by pairs in `Λ̄(θ) × Λ̄(β)` (p.63), for the orthogonal part of the field `J` of the end; `W = ℝ × S³`, so `φ` is trivial; non-integrality enters only by `AuxData`'s critical points, irreducible and nondegenerate; one small weight; complex framing and later pieces first. 

As `Λ(β) = Λ̄(θ) Λ̄(β)`, an element of `Λ(β)` is a pair of orientations of `θ` and of `β`, by the
vector field `J` of the end.  The conditions:

* `β₁`, `β₀` are perturbed critical points;
* `A` is a smooth orbifold solution of the perturbed equations from `β₁` to `β₀`, whose linearised
  operator `D_A` with gauge fixing is bijective;
* `1_A κ₁ = σ κ₀ μ` for the orientations `κᵢ` of paths from `θᵢ` to `βᵢ` that `oᵢ` gives, where
  `1_A` orients the invertible `D_A`: the path to `β₁`, followed by `A`, is joined to `A_θ`,
  followed by the path to `β₀`.

See more: kronheimer-mrowka-unknot-detector p.40
See more: kronheimer-mrowka-unknot-detector p.63
See more: kronheimer-mrowka-unknot-detector p.65 -/
def IsCobordismSign (c : CobordismData S a₁ a₀) (J : TangentField Γ₁.link × TangentField Γ₀.link)
    (μ : Set (Border PairPath PairPath)) (β₁ β₀ : Form)
    (o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)) (A : PairPath)
    (σ : ℤ) : Prop :=
  (β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation ∧
      β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) ∧
    (c.IsInstanton β₁ β₀ A ∧
      IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) ∧
    μ ∈ c.orientations ∧ o₁ ∈ endOrientations a₁ J.1 a₁.basepoint ×ˢ endOrientations a₁ J.1 β₁ ∧
    o₀ ∈ endOrientations a₀ J.2 a₀.basepoint ×ˢ endOrientations a₀ J.2 β₀ ∧
    ∃ κ₁ κ₀, a₁.IsPathOrientation J.1 β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J.2 β₀ o₀ κ₀ ∧
      HasJoinedSign c.complement c.metric c.perturbation a₁.basepoint a₀.basepoint β₁ β₀ A
        c.baseConnection {b | b.m = 0 ∧ b.n = 0} κ₁ κ₀ μ σ

end Cobordism

/-! ### Smooth sections of a small weight -/

/-- The path `u` lies, in the pointwise norm `N`, in the spaces of a small positive weight
`exp(-ε t)`: on the outgoing side it decays, `N u t x ≤ C exp(-δ t)` for `t ≥ 0`, for some `δ > 0`
and some `C`, and on the incoming side it grows more slowly than every exponential: for each
`ε > 0` there is a `C` with `N u t x ≤ C exp(-ε t)` for `t ≤ 0`. -/
def IsWeightedDecaying (W : ℝ → Set ℍ[ℝ]) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (u : PairPath) : Prop :=
  (∃ δ > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ x ∈ W t, N u t x ≤ C * Real.exp (-δ * t)) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ W t, N u t x ≤ C * Real.exp (-ε * t)

/-- The values of the operators whose determinant lines are oriented: the smooth sections over
the complement of the singular set that lie in the spaces of a small positive weight, in the
norm of the metric `G`. -/
def weightedCobordismTargets (W : ℝ → Set ℍ[ℝ]) (G : Gram4) : Set PairPath :=
  {w | IsSmoothSection W w ∧ IsWeightedDecaying W (selfDualNorm G) w}

/-- The sections on which operators are oriented: the smooth 1-forms that lie in the spaces of a
small positive weight and whose image under `D_{A₀}` lies in
`SingularInstanton.weightedCobordismTargets`.
An operator that is complex linear on an end can have bounded oscillating solutions there; with
one weight on both ends such operators are still Fredholm and their determinant lines multiply
when cylinders are glued. -/
def weightedCobordismSections (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form)
    (A₀ : PairPath) : Set PairPath :=
  {u | IsSmoothSection W u ∧ IsWeightedDecaying W (formNorm G) u ∧
    cobordismOperator W G P A₀ u ∈ weightedCobordismTargets W G}

/-- The field `J` of matrices is an almost complex structure over the open subset
`{(t, x) : x ∈ W t}` that is compatible with the metric of Gram matrix `G` and with the
orientation of the frame `(∂/∂t, e₁, e₂, e₃)`: at each of these points it is smooth, its square is
`-1`, it is an isometry of the metric, and the Pfaffian of its 2-form `ω(u, v) = g(J u, v)` is
positive, so that `(u, J u, v, J v)` is a positive basis for independent `u`, `J u`, `v`, `J v`. -/
def IsCompatibleComplexStructure (W : ℝ → Set ℍ[ℝ]) (G J : Gram4) : Prop :=
  (∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν)
    {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) ∧
    ∀ t, ∀ x ∈ W t, J t x * J t x = -1 ∧ (J t x).transpose * G t x * J t x = G t x ∧
      0 < ((J t x).transpose * G t x) 0 1 * ((J t x).transpose * G t x) 2 3 -
        ((J t x).transpose * G t x) 0 2 * ((J t x).transpose * G t x) 1 3 +
        ((J t x).transpose * G t x) 0 3 * ((J t x).transpose * G t x) 1 2

/-- The data on the cobordism are those of a cylinder on the set `I` of times, with the model
connection `M` of that end: the slices of the complement of the singular set are one and the
same, and on them the model connection is `M`, without `dt` component, and the metric and the
almost complex structure do not depend on the time. -/
def IsCylindricalEnd (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ : PairPath) (M : Form) (J : Gram4)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ t' ∈ I, W t = W t' ∧ ∀ x ∈ W t, G t x = G t' x ∧ J t x = J t' x ∧
    (A₀ t).1 x = 0 ∧ ∀ k, (A₀ t).2 k x = M k x

/-- The perturbation term does not depend on the time on the set `I` of times, over the slices of
the complement of the singular set. -/
def IsConstantPerturbation (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ t' ∈ I, ∀ x ∈ W t, ∀ B k, P t B k x = P t' B k x

/-- The almost complex structure `J` orients the operators over the cobordism: it is compatible
with the metric and the orientation, its complex structure on 1-forms carries the sections on
which operators are oriented to themselves, and on the two ends `t ≤ 0` and `t ≥ 1` it is
invariant under translations, as are the slices and the metric, and the perturbation term for
`t ≤ -1` and for `t ≥ 2`; the model connection `A₀` is `M₁` on the first end and `M₀` on the
second, so that a solution from `β₁` to `β₀` has these limits and what is cut off in
`-1 ≤ t ≤ 0` and in `1 ≤ t ≤ 2` lies over the slices of the ends.  The
operators `D_A I` and `I' D_A` differ by
a term of order zero in the covariant derivative of `J`, so a smooth structure of the orbifold,
for which the surface is a complex curve, carries these sections to themselves. -/
def IsOrientingStructure (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
    (M₁ M₀ : Form) (J : Gram4) : Prop :=
  IsCompatibleComplexStructure W G J ∧
    Set.MapsTo (oneFormStructure J) (weightedCobordismSections W G P A₀)
      (weightedCobordismSections W G P A₀) ∧
    IsCylindricalEnd W G A₀ M₁ J (Set.Iic 0) ∧ IsCylindricalEnd W G A₀ M₀ J (Set.Ici 1) ∧
    IsConstantPerturbation W P (Set.Iic (-1)) ∧ IsConstantPerturbation W P (Set.Ici 2)

/-- The linear forms on sections over the cobordism that evaluate at a point of the complement
of the singular set: the form of the time `p.1`, the point `p.2` of `W p.1` and the covector `w`
sends `u` to `⟨γ(p), w.1⟩ + ∑ₐ ⟨b_a(p), w.2 a⟩`, where `(γ, b) = u p.1`. -/
def cobordismEvalForms (W : ℝ → Set ℍ[ℝ]) : Set (PairPath → ℝ) :=
  {q | ∃ (p : ℝ × ℍ[ℝ]) (w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])), p.2 ∈ W p.1 ∧
    q = fun u => ⟪(u p.1).1 p.2, w.1⟫ + ∑ a, ⟪(u p.1).2 a p.2, w.2 a⟫}

/-- The border `o` orients the connection `β` of an end of the cobordism with the slice `V`, the
Gram matrix `G` of the metric, the perturbation term `P`, the model connection `M` and the almost
complex structure `J` at all times: it is a framing of the operator of `β` on the cylinder over
`V` that is complex linear at `-∞` and is the linearised operator of `β` at `+∞`, on the sections
of a small positive weight.  The two classes
of such framings, under the relative sign, are the two orientations of the determinant line of
this operator, the elements of `Λ(β)`. -/
def IsEndFraming (V : Set ℍ[ℝ]) (G : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (P : Form → Form)
    (M : Pair) (J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (β : Form)
    (o : Border PairPath PairPath) : Prop :=
  o.IsFraming
    (deformedOperator (fun _ => V) (fun _ => G) (fun _ => P) (fun _ => J) (fun _ => (0, β))
      endTransition)
    (weightedCobordismSections (fun _ => V) (fun _ => G) (fun _ => P) fun _ => M)
    (weightedCobordismTargets (fun _ => V) fun _ => G) (cobordismEvalForms fun _ => V)

/-- A border of the incoming end moved to the time `-T`: its vectors are cut off on that end and
its functions are evaluated on the sections moved back by `T`. -/
def moveIncoming (T : ℝ) (o : Border PairPath PairPath) : Border PairPath PairPath :=
  o.transport (fun w t => Real.smoothTransition (-t) • w (t + T)) (shift T)

/-- A border of the outgoing end moved to the time `T`: its vectors are cut off on that end and
its functions are evaluated on the sections moved back by `-T`. -/
def moveOutgoing (T : ℝ) (o : Border PairPath PairPath) : Border PairPath PairPath :=
  o.transport (fun w t => Real.smoothTransition (t - 1) • w (t - T)) (shift (-T))

end SingularInstanton
