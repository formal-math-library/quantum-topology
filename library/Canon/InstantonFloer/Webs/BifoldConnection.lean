/-
SO(3) bifold bundles, connections, forms and marking data.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Canon.InstantonFloer.Webs.Bifold
import Canon.TopManifold.Submanifold

/-!
# Bifold connections with marking

An `SO(3)` bundle on the regular part of a bifold is given by its changes of frames between the
points of orbifold charts over one point; it is a bifold bundle when these extend smoothly along
the changes of charts and every stabiliser of order two acts non-trivially on the fibre.  A
connection is given by its components in the orbifold frames.

Marking data on a bifold are a subset `U` and a bundle on its regular part.  Here the bundle is
given by a closed submanifold `w` of codimension two, off which it lifts to an `SU(2)` bundle and
around which the lift has monodromy `-1`: `w` is dual to the second Stiefel-Whitney class.  A
marking of a bifold bundle is then such a lift, and isomorphisms of marked bundles are those that
extend to the lifts, that is, lie in the gauge group of determinant one there.

## Main definitions

* `InstantonWeb.BifoldBundle`: bifold `SO(3)` bundles.
* `InstantonWeb.BifoldBundle.IsConnection`: their connections.
* `InstantonWeb.SpinLift`: lifts of a bifold bundle to `SU(2)` over a set.
* `InstantonWeb.SpinLift.IsMarking`: the markings by the data `(U, w)`.
* `InstantonWeb.MarkedConnection`: marked bifold connections, and their isomorphisms
  `InstantonWeb.MarkedConnection.IsIso`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace InstantonWeb

/-- The endomorphisms of `ℝ³`, among them the rotations and the Lie algebra `so(3)`. -/
abbrev End3 : Type := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)

/-- The endomorphism `h` is a rotation of `ℝ³`. -/
def IsRotation (h : End3) : Prop :=
  star h * h = 1 ∧ h.det = 1

/-- The inner product `-tr (a b) / 2` of `so(3)`, written for all endomorphisms. -/
def innerEnd (a b : End3) : ℝ :=
  (∑ k, inner ℝ (a (EuclideanSpace.single k 1)) (b (EuclideanSpace.single k 1))) / 2

/-- A vector of `ℝ³` as an imaginary quaternion. -/
def imQuaternion (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

/-- The unit quaternion `q` lies over the rotation `h`: conjugation by `q` is `h`. -/
def LiftsRotation (q : ℍ[ℝ]) (h : End3) : Prop :=
  ‖q‖ = 1 ∧ ∀ v, imQuaternion (h v) = q * imQuaternion v * star q

/-- The imaginary quaternion over an element `a` of `so(3)`: half the vector `ω` with
`a v = ω × v`. -/
def spinValue (a : End3) : ℍ[ℝ] :=
  ⟨0, a (EuclideanSpace.single 1 1) 2 / 2, a (EuclideanSpace.single 2 1) 0 / 2,
    a (EuclideanSpace.single 0 1) 1 / 2⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- A bifold `SO(3)` bundle: the rotations that change frames between two points of orbifold
charts over one regular point.  They satisfy the cocycle law, extend smoothly along each change of
charts, and at a point whose stabiliser has order two the action of the stabiliser on the fibre is
not trivial.

With the connections `InstantonWeb.BifoldBundle.IsConnection` these are the bundles of the bifold
connections of the source, oriented bundles of rank three with connection off the singular set whose
pull-backs extend over the charts: `InstantonWeb.SO3Connection.bifoldConnection_frames`.

So the bundle has a frame on each chart.  On a chart with a convex domain every bifold bundle has
one: over convex charts, as good data have, these are all bifold bundles.  Every bifold has an atlas
of convex charts: `InstantonWeb.BifoldAtlas.exists_convex_domain`.

See more: kronheimer-mrowka-tait-colorings-instanton p.5
Convention: the bundle is given by its changes of frames in the orbifold charts of an atlas, in which it is trivialised. 
Convention: over convex charts, which good data have, every bundle is so trivialised; over others, by default, only those that are trivial on each chart are meant. -/
structure BifoldBundle (A : BifoldAtlas n I M S) where
  /-- The changes of frames. -/
  transition : A.Index → A.Index → Coord n → Coord n → End3
  /-- They are rotations. -/
  isRotation : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → IsRotation (transition i j x y)
  /-- A point and itself. -/
  transition_self : ∀ i x, A.IsRegularPoint i x → transition i i x x = 1
  /-- The cocycle law. -/
  transition_comp : ∀ i j l x y z, A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.IsRegularPoint l z → A.chart i x = A.chart j y → A.chart j y = A.chart l z →
      transition j l y z * transition i j x y = transition i l x z
  /-- The changes of frames extend smoothly along the changes of charts. -/
  exists_extension : ∀ i j U ψ, A.IsLift i j U ψ → ∃ h : Coord n → End3, ContDiffOn ℝ ∞ h U ∧
    ∀ r ∈ U, IsFree (A.axes i) r → h r = transition i j r (ψ r)
  /-- A stabiliser of order two acts non-trivially. -/
  nontrivial_action : ∀ i, ∀ x ∈ A.domain i, ∀ s ∈ signGroup (A.axes i), s ≠ 1 →
    signAct s x = x → (∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) →
    ∀ U (h : Coord n → End3), IsOpen U → x ∈ U → ContinuousOn h U →
      (∀ r ∈ U, A.IsRegularPoint i r → h r = transition i i r (signAct s r)) → h x ≠ 1

variable {A : BifoldAtlas n I M S}

/-- The components of a connection or of a 1-form in the orbifold frames. -/
abbrev FrameOneForm (A : BifoldAtlas n I M S) : Type := A.Index → Coord n → Fin n → End3

/-- The components of a function in the orbifold frames. -/
abbrev FrameZeroForm (A : BifoldAtlas n I M S) : Type := A.Index → Coord n → End3

/-- The components of a 2-form in the orbifold frames. -/
abbrev FrameTwoForm (A : BifoldAtlas n I M S) : Type :=
  A.Index → Coord n → Fin n → Fin n → End3

/-- The partial derivative along the coordinate `μ`. -/
def pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin n) (f : Coord n → F)
    (x : Coord n) : F :=
  fderiv ℝ f x (EuclideanSpace.single μ 1)

namespace BifoldBundle

variable (P : BifoldBundle A)

/-- A bifold connection on the bundle: components with values in `so(3)`, smooth on each chart up
to the singular points and zero outside, which the changes of charts and frames carry into each
other.

A bundle with such a connection is a bifold connection of the source, given in frames:
`InstantonWeb.SO3Connection.bifoldConnection_frames`. This is for an atlas of convex charts, which
every bifold has (`InstantonWeb.BifoldAtlas.exists_convex_domain`).

See more: kronheimer-mrowka-tait-colorings-instanton p.5
Convention: smooth connections, not completed in a Sobolev norm; the covariant derivative is `d + B`. -/
def IsConnection (B : FrameOneForm A) : Prop :=
  (∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i)) ∧
    (∀ i, ∀ x ∉ A.domain i, B i x = 0) ∧ (∀ i x μ, star (B i x μ) = -B i x μ) ∧
    ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r → ∀ μ,
      (∑ ν, jacobian ψ r ν μ • B j (ψ r) ν) * P.transition i j r (ψ r) =
        P.transition i j r (ψ r) * B i r μ -
          pderiv μ (fun t => P.transition i j t (ψ t)) r

/-- A smooth section of the adjoint bundle. -/
def IsZeroForm (a : FrameZeroForm A) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (a i) (A.domain i)) ∧ (∀ i, ∀ x ∉ A.domain i, a i x = 0) ∧
    (∀ i x, star (a i x) = -a i x) ∧
    ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r →
      a j (ψ r) * P.transition i j r (ψ r) = P.transition i j r (ψ r) * a i r

/-- A smooth 1-form with values in the adjoint bundle. -/
def IsOneForm (a : FrameOneForm A) : Prop :=
  (∀ i μ, ContDiffOn ℝ ∞ (fun x => a i x μ) (A.domain i)) ∧
    (∀ i, ∀ x ∉ A.domain i, a i x = 0) ∧ (∀ i x μ, star (a i x μ) = -a i x μ) ∧
    ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r → ∀ μ,
      (∑ ν, jacobian ψ r ν μ • a j (ψ r) ν) * P.transition i j r (ψ r) =
        P.transition i j r (ψ r) * a i r μ

/-- A smooth 2-form with values in the adjoint bundle. -/
def IsTwoForm (a : FrameTwoForm A) : Prop :=
  (∀ i μ ν, ContDiffOn ℝ ∞ (fun x => a i x μ ν) (A.domain i)) ∧
    (∀ i, ∀ x ∉ A.domain i, a i x = 0) ∧ (∀ i x μ ν, star (a i x μ ν) = -a i x μ ν) ∧
    (∀ i x μ ν, a i x ν μ = -a i x μ ν) ∧
    ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r → ∀ μ ν,
      (∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • a j (ψ r) α β) *
          P.transition i j r (ψ r) =
        P.transition i j r (ψ r) * a i r μ ν

/-- The rotations `τ` of the orbifold frames are an isomorphism from the bundle `P` to the bundle
`Q`. -/
def IsBundleIso (P Q : BifoldBundle A) (τ : FrameZeroForm A) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i)) ∧ (∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) ∧
    ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      Q.transition i j x y * τ i x = τ j y * P.transition i j x y

end BifoldBundle

/-- A lift of the bundle `P` to an `SU(2)` bundle over the subset `R` of the regular part: pieces
of charts which cover `R` and, between two points of pieces over one point of `R`, unit quaternions
over the changes of frames with the cocycle law, continuous along the changes of charts. In
dimension at most three, connections marked by such lifts form a groupoid that is equivalent to that
of the connections marked by a bundle: `InstantonWeb.BundleMarking.nonempty_equivalence`. -/
structure SpinLift (P : BifoldBundle A) (R : Set M) where
  /-- The pieces of charts on which the lift is trivialised. -/
  pieces : Set (A.Index × Set (Coord n))
  /-- A piece is an open set of regular points over `R`. -/
  isOpen_piece : ∀ p ∈ pieces, IsOpen p.2 ∧
    ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R
  /-- The pieces cover. -/
  exists_piece : ∀ m ∈ R, ∃ p ∈ pieces, ∃ x ∈ p.2, A.chart p.1 x = m
  /-- The quaternions that change frames. -/
  lift : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]
  /-- They lie over the changes of frames. -/
  liftsRotation : ∀ p ∈ pieces, ∀ q ∈ pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
    A.chart p.1 x = A.chart q.1 y → LiftsRotation (lift p q x y) (P.transition p.1 q.1 x y)
  /-- The cocycle law. -/
  lift_comp : ∀ p ∈ pieces, ∀ q ∈ pieces, ∀ o ∈ pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ z ∈ o.2,
    A.chart p.1 x = A.chart q.1 y → A.chart q.1 y = A.chart o.1 z →
      lift q o y z * lift p q x y = lift p o x z
  /-- They are continuous along the changes of charts. -/
  continuousOn_lift : ∀ p ∈ pieces, ∀ q ∈ pieces, ∀ U ψ, A.IsLift p.1 q.1 U ψ →
    ContinuousOn (fun r => lift p q r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2}

/-- Near the point `m` the set `w` is a submanifold of codimension two of the open set `V`. -/
def IsCodimTwoAt (n : ℕ) (V w : Set M) (m : M) : Prop :=
  V ∈ 𝓝 m ∧ ∃ k, k + 2 = n ∧ TopManifold.HasFlatChartAt n k w m

namespace SpinLift

variable {P Q : BifoldBundle A} {R R' : Set M}

/-- Over the set `T` the bundle isomorphism `τ` extends to an isomorphism of the lifts. -/
def IsCompatible (L : SpinLift P R) (L' : SpinLift Q R') (T : Set M) (τ : FrameZeroForm A) :
    Prop :=
  ∃ u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ],
    (∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ T → LiftsRotation (u p q x y) (Q.transition p.1 q.1 x y * τ p.1 x)) ∧
    (∀ p ∈ L.pieces, ∀ p' ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ q' ∈ L'.pieces,
      ∀ x ∈ p.2, ∀ x' ∈ p'.2, ∀ y ∈ q.2, ∀ y' ∈ q'.2, A.chart p.1 x = A.chart p'.1 x' →
        A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart q'.1 y' → A.chart p.1 x ∈ T →
          u p' q' x' y' * L.lift p p' x x' = L'.lift q q' y y' * u p q x y) ∧
    ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ U ψ, A.IsLift p.1 q.1 U ψ →
      ContinuousOn (fun r => u p q r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T}

/-- The lift is a marking of `P` by the marking data `(U, w)`: it is defined on `U` less the
singular set and `w`, where `w` is a submanifold of `U \ S` of codimension two, and it has
monodromy `-1` around `w`: near no point of `w` is it the restriction of a lift across `w`, which is
the same for such a `w`.  With the connections these are the marked connections `(E, A, σ)` of the
source, by `InstantonWeb.BundleMarking.nonempty_equivalence`.  In dimension at most five every
bifold bundle has such a `w` and such a lift over each open `U \ S`
(`GaugeAnalysis.Marking.exists_isMarking`).

Only `U \ S` and the part of `w` in it matter.  That `U \ S` is open and `w` closed in it is no
clause of its own: it follows, because a lift lives on an open set and `U \ S` is a neighbourhood
of each point of `w`.  The submanifold is locally flat and need not be smooth.

See more: kronheimer-mrowka-tait-colorings-instanton p.6
See more: kronheimer-mrowka-tait-colorings-instanton p.13
See more: kronheimer-mrowka-tait-colorings-instanton p.43
Convention: as on p.13, p.43 `w` determines the marking, save `p₁` on closed 4-manifolds: `E_μ` has `w₂` dual to `w`; `σ`, up to determinant-1 gauge, is the `SU(2)` lift off `w` of monodromy `-1`, put as non-extension; `w` is locally flat of codim 2; `U` is open off `S` (a ball: its interior), on p.6 any set. -/
def IsMarking (U w : Set M) (L : SpinLift P R) : Prop :=
  R = U \ (S ∪ w) ∧ ∀ m ∈ (w ∩ U) \ S, IsCodimTwoAt n (U \ S) w m ∧
    ∀ N : Set M, IsOpen N → m ∈ N → N ⊆ U \ S →
      ∀ L' : SpinLift P N, ¬ IsCompatible L L' (N \ w) fun _ _ => 1

end SpinLift

/-- A marked bifold connection `(E, A, σ)`: a bifold bundle, a connection on it and a marking by the
data `(U, w)`.  The marking bundle on `U \ S` is the one whose `w₂` is dual to the submanifold `w`.
Off `w` it is the adjoint bundle of an `SU(2)` bundle, which its identification `σ` with `E` makes a
lift of `E`, with monodromy `-1` around `w`.

See more: kronheimer-mrowka-tait-colorings-instanton p.6
See more: kronheimer-mrowka-tait-colorings-instanton p.13
See more: kronheimer-mrowka-tait-colorings-instanton p.43
Convention: as on p.13 and p.43 `w` determines the marking, but for `p₁(E_μ)` on closed 4-dimensional components of `U \ S`: `E_μ` is the bundle with `w₂` dual to `w`; `σ`, up to determinant-1 gauge, the `SU(2)` lift of `E` off `w` of monodromy `-1` around `w`; `U` is open off `S`, on p.6 any subset. 

In dimension three `w` determines the marking bundle up to isomorphism, and so it does in dimension
four, except on compact components of `U \ S`, where it leaves `p₁` free.  So these data have the
isomorphisms and the classes of the triples `(E, A, σ)` with `σ` from this bundle, which are
`InstantonWeb.BundleMarking.Connection`: each marked connection is one of these up to isomorphism,
`FurtherNotions.MarkedTriples.exists_triple`, and the two groupoids are equivalent,
`InstantonWeb.BundleMarking.nonempty_equivalence`.  In dimension three, and in dimension four if no
part of `U \ S` but the empty one is compact and open, every marking bundle over a region that is
open off `S` is the one of some `w`, with equivalent groupoids
(`InstantonWeb.BundleMarking.exists_equivalence`). -/
structure MarkedConnection (A : BifoldAtlas n I M S) (U w : Set M) where
  /-- The bundle. -/
  bundle : BifoldBundle A
  /-- The connection. -/
  form : FrameOneForm A
  /-- The connection is a bifold connection. -/
  isConnection : bundle.IsConnection form
  /-- The marking. -/
  spin : SpinLift bundle (U \ (S ∪ w))
  /-- It has monodromy `-1` around `w`. -/
  isMarking : spin.IsMarking U w

variable {U w : Set M}

/-- The connection forms `B` and `B'` correspond under the rotations `τ` of the frames. -/
def Carries (τ : FrameZeroForm A) (B B' : FrameOneForm A) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ μ, B' i x μ * τ i x = τ i x * B i x μ - pderiv μ (τ i) x

/-- The isomorphism `τ` of marked connections, from the bundle of the source to that of the target:
the connection of the target pulls back to that of the source, and on the marked region `τ` lifts to
determinant one.  These are the isomorphisms of the triples `(E, A, σ)`:
`FurtherNotions.MarkedTriples.isIso_iff`.

See more: kronheimer-mrowka-tait-colorings-instanton p.6
Convention: `τ` goes from `source`, on the page `(E', A', σ')`, to `target`, there `(E, A, σ)`: `A τ = τ A' - dτ`. `σ⁻¹τσ'` lifts to determinant 1 where `τ` lifts to the `SU(2)` lifts by which `σ'` and `σ` are given: this is asked off `w`, across which the lift then extends. -/
def MarkedConnection.IsIso (source target : MarkedConnection A U w) (τ : FrameZeroForm A) : Prop :=
  source.bundle.IsBundleIso target.bundle τ ∧ Carries τ source.form target.form ∧
    source.spin.IsCompatible target.spin (U \ (S ∪ w)) τ

end InstantonWeb
