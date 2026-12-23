/-
Holomorphic currents of index one of structures that are flat near closed orbits.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Canon.Lemmas.EmbeddedContact.Nearby.CylinderBound
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEquation
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBox
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.Nearby.TubeEnd
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurningSheets
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.Manifold.LocalAddition
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet

/-!
# Rigid currents

Let `α` be a nondegenerate contact form and `J` a regular structure. The holomorphic currents of
index one between orbit sets of bounded action are rigid: up to translation there are finitely many.
If `α'` and `X` are near `α` and `J`, and flat near the short closed orbits, then their currents of
index one are near these. Each consists of one embedded curve, which is the graph of a function over
the old one, and of cylinders over closed orbits.

The linearised equations of both curves are regular, and joined by regular equations. So the sign of
the old current is that of the new one, if the orientations at the closed orbits are carried along.

## Main definitions

* `EmbeddedContact.RegularCurve α J`: a holomorphic curve with a frame of its normal bundle.
* `EmbeddedContact.RegularCurve.IsTranslation`: the translation as a normal field.
* `EmbeddedContact.RegularCurve.IsRigidGraph`: a graph over this curve that is the only
  holomorphic one.
* `EmbeddedContact.RigidCurrent`: a current of index one for `X` near one for `J`.
* `EmbeddedContact.RigidCurrents`: all of them.
-/

universe u

open Complex EmbeddedContact.Flat FarFloer.Taubes Filter Function Manifold3 MeasureTheory Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A holomorphic curve with a frame of its normal bundle. The linearised equation is regular if the
integral of the normal field against the weight is given. -/
structure RegularCurve (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) where
  /-- The curve. -/
  curve : Parametrisation M
  [compactSpace : CompactSpace curve.Domain]
  [t2Space : T2Space curve.Domain]
  [connectedSpace : ConnectedSpace curve.Domain]
  [isManifold : IsManifold 𝓘(ℂ) ω curve.Domain]
  /-- The signs of the ends. -/
  side : curve.Domain → ℤˣ
  /-- The turns of the vector field at the ends. -/
  turn : curve.Domain → ℤ
  /-- The frame of the normal bundle. -/
  frame : curve.Domain → ℝ × Space
  /-- A vector field without zeros. -/
  field : curve.Domain → ℂ
  /-- The term of order zero of the linearised equation. -/
  potential : curve.Domain → ℂ →L[ℝ] ℂ
  /-- Its limits at the ends. -/
  limit : curve.Domain → ℝ → ℂ →L[ℝ] ℂ
  /-- The weight. -/
  weight : curve.Domain → ℂ
  isFramedCurve : IsFramedCurve α J curve side turn frame field potential limit
  continuous_weight : Continuous weight
  tsupport_subset : tsupport weight ⊆ curve.interior
  isRegularTerm : IsRegularTerm isFramedCurve.isSurfaceField weight fun z =>
    -(potential z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))

namespace RegularCurve

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (C : RegularCurve α J)

instance : CompactSpace C.curve.Domain := C.compactSpace

instance : T2Space C.curve.Domain := C.t2Space

instance : ConnectedSpace C.curve.Domain := C.connectedSpace

instance : IsManifold 𝓘(ℂ) ω C.curve.Domain := C.isManifold

/-- The surface given by the normal field `f` of the curve. -/
def graph (E : TangentBundle (𝓡 3) M → M) (f : C.curve.Domain → ℂ) : Parametrisation M :=
  moved E C.curve (frameSection α J C.curve C.frame f ())

/-- The translation of `ℝ × M` moves the graph of `f` along the normal field `t` of the curve, up to
vectors tangent to the graph. -/
def IsTranslation (E : TangentBundle (𝓡 3) M → M) (f t : C.curve.Domain → ℂ) : Prop :=
  ContinuousOn t C.curve.interior ∧ ∀ z ∈ C.curve.interior, ∃ a : ℂ,
    normalDeriv α J E C.curve C.frame C.field z (f z) (a, t z +
      a.re • (fieldJet C.field f z).2.1 + a.im • (fieldJet C.field f z).2.2) = (1, 0)

/-- Near the curve the graph of `f` is the only surface, up to translation, that is complex for the
structure `X`. Its linearised equation is regular, and joined to that of the curve by regular
equations. At the end `p` these have the limits `S p s`, up to `η`, for the parameters `s` in `l`.
-/
structure IsRigidGraph (E : TangentBundle (𝓡 3) M → M) (X : M → ℝ × Space →L[ℝ] ℝ × Space)
    (S : C.curve.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ) (η : ℝ) (l : List ℝ) (r : ℝ) (f : C.curve.Domain → ℂ) :
    Prop extends IsOnlySolution C.isFramedCurve.isSurfaceField C.weight r
      (graphTerm α J X E C.curve C.frame C.field) f where
  tendsto (p : C.curve.Domain) : p ∈ C.curve.punctures →
    Tendsto (fieldJet C.field f) (𝓝[≠] p) (𝓝 0)
  isRegularChain : IsRegularChain C.isFramedCurve.isSurfaceField C.weight S η
    (fun z => -(C.potential z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) l
    fun z => fderiv ℝ (graphTerm α J X E C.curve C.frame C.field z) (fieldJet C.field f z)

end RegularCurve

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*}

/-- A current of index one for the contact form `α'` and the structure `X`, near one for `α` and
`J`, from the orbit set `p` to `m`. Both consist of a curve and of cylinders over the same closed
orbits. The new curve is the graph of a function over the old one. The linear flows at the closed
orbits are the `B i`. -/
structure RigidCurrent (d : OrientationData α J)
    (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X : M → ℝ × Space →L[ℝ] ℝ × Space)
    (E : TangentBundle (𝓡 3) M → M) (T : ι → LinearTube e) (B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ) (η : ℝ)
    (l : List ℝ) (p m : Set M →₀ ℕ) extends RegularCurve α J where
  /-- The orbits of the cylinders. -/
  rest : Set M →₀ ℕ
  /-- The sign of the current. -/
  sign : ℤ
  /-- The orbits at the ends. -/
  orbit : curve.Domain → ι
  /-- Their multiplicities. -/
  cover : curve.Domain → ℕ
  /-- The phases of the coordinates of the ends. -/
  phase : curve.Domain → ℝ
  /-- The turns of the frame at the ends. -/
  twist : curve.Domain → ℝ → ℂ
  /-- The size of the functions. -/
  radius : ℝ
  /-- The function. -/
  function : curve.Domain → ℂ
  /-- The new curve. -/
  graphCurve : Parametrisation M
  /-- The change of coordinates. -/
  chart : curve.Domain → graphCurve.Domain
  hasECHIndex : HasECHIndex α J p m (.single curve.image 1 + cylinderCurrent rest) 1
  hasCurrentSign :
    HasCurrentSign d p m (.single curve.image 1 + cylinderCurrent rest) sign
  isEnd (z : curve.Domain) : z ∈ curve.punctures →
    curve.IsEnd α z (side z) (T (orbit z)).orbit (cover z)
  twist_spec (z : curve.Domain) : z ∈ curve.punctures →
    ContDiff ℝ ∞ (twist z) ∧ Periodic (twist z) 1 ∧ ∀ t, ‖twist z t‖ = 1
  isTubeEnd (z : curve.Domain) : z ∈ curve.punctures → IsTubeEnd α J curve side frame (T (orbit z))
    (cover z * (T (orbit z)).period) (phase z) (twist z) z
  limit_eq (z : curve.Domain) : z ∈ curve.punctures → limit z =
    framedLoop (cover z * (T (orbit z)).period) (phase z) (twist z) fun t => B (orbit z) (0, t)
  hasCylinderBound (z : curve.Domain) (s : ℝ) : z ∈ curve.punctures → s ∈ Icc (0 : ℝ) 1 →
    HasCylinderBound (framedLoop (cover z * (T (orbit z)).period) (phase z) (twist z)
      fun t => B (orbit z) (s, t)) (4 * η)
  isRigidGraph : toRegularCurve.IsRigidGraph E X (fun z s =>
    framedLoop (cover z * (T (orbit z)).period) (phase z) (twist z) fun t => B (orbit z) (s, t))
    η l radius function
  translation_pos : ∃ t t' : curve.Domain → ℂ, toRegularCurve.IsTranslation E 0 t ∧
    toRegularCurve.IsTranslation E function t' ∧
      0 < (∫ z : surface curve, (weight z * t z).re
          ∂(surfaceMetric isFramedCurve.isSurfaceField).volume) *
        ∫ z : surface curve, (weight z * t' z).re
          ∂(surfaceMetric isFramedCurve.isSurfaceField).volume
  bijOn : BijOn chart curve.interior graphCurve.interior
  isCarried : IsCarried (toRegularCurve.graph E function) graphCurve chart
  isTamedCurve : graphCurve.IsTamedCurve α' X
  injective_curveDeriv (z : graphCurve.Domain) : z ∈ graphCurve.interior →
    Injective (curveDeriv graphCurve z)
  injOn : InjOn graphCurve.map graphCurve.interior
  disjoint (C : Set M) : C ∈ rest.support → Disjoint graphCurve.image (univ ×ˢ C)
  hasTamedIndex : HasTamedIndex α J α' X p m (.single graphCurve.image 1 + cylinderCurrent rest) 1
  exists_isNormalBox : ∃ (n : ℕ) (x₀ : Fin n → M) (κ : Fin n → ℂ → curve.Domain)
    (Ω : Fin n → Set ℂ), (∀ j, IsNormalBox α J E curve frame field radius (x₀ j) (κ j) (Ω j)) ∧
      curve.interior ⊆ ⋃ j, κ j '' Ω j
  hasTurningSheets (i : ι) (σ : ℤˣ) :
    Ends.HasTurningSheets α' X σ (T i).orbit graphCurve.image
  hasTurningEnds (i : ι) : rest (T i).orbit ≠ 0 →
    Ends.HasTurningEnds α' X (T i).orbit (rest (T i).orbit) graphCurve.image

/-- The new current. -/
def RigidCurrent.toCurrent {d : OrientationData α J}
    {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ}
    {l : List ℝ} {p m : Set M →₀ ℕ} (C : RigidCurrent d α' X E T B η l p m) :
    Set (ℝ × M) →₀ ℕ :=
  .single C.graphCurve.image 1 + cylinderCurrent C.rest

variable (α) in
/-- The generators of embedded contact homology in the class `Γ` of action less than `L`. -/
abbrev GeneratorBelow (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (L : ℝ) : Type u :=
  {m : Generator α Γ // action α m.1 < L}

open Classical in
/-- The currents of the contact form `α'` and the structure `X` whose index is at most one, between
orbit sets of the class `Γ` and of actions less than `L`. Up to translation, and but for cylinders
over closed orbits, they are finitely many, near those of `α` and `J`. -/
structure RigidCurrents (d : OrientationData α J)
    (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (L : ℝ)
    (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X : M → ℝ × Space →L[ℝ] ℝ × Space)
    (T : ι → LinearTube e) where
  /-- A map like the exponential map of a metric. -/
  addition : TangentBundle (𝓡 3) M → M
  /-- The linear flows along the closed orbits, from that of `α` to that of `α'`. -/
  flow : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ
  /-- The precision at the ends. -/
  width : ℝ
  /-- The parameters of the linear flows on the way from `J` to `X`. -/
  steps : List ℝ
  /-- The number of currents. -/
  card : ℕ
  /-- The generators at plus infinity. -/
  upper : Fin card → GeneratorBelow α Γ L
  /-- The generators at minus infinity. -/
  lower : Fin card → GeneratorBelow α Γ L
  /-- The currents. -/
  current (k : Fin card) :
    RigidCurrent d α' X addition T flow width steps (upper k).1.1 (lower k).1.1
  isLocalAddition : Manifold.IsLocalAddition addition
  width_pos : 0 < width
  contDiff_flow (i : ι) : ContDiff ℝ ∞ (flow i)
  isNondegenerateLoop (i : ι) (s : ℝ) : IsNondegenerateLoop (T i).period fun t => flow i (s, t)
  structure_eq (i : ι) (t : ℝ) : X (T i (t, 0)) = complexStructure α J (T i (t, 0))
  exists_flow_zero (i : ι) : ∃ (ρ : ℝ) (H : ℝ × ℂ → ℝ),
    IsContactTube α (T i).period ρ (T i) H ∧ ∀ t, flow i (0, t) = hessian H t
  flow_one (i : ι) (t : ℝ) (z : ℂ) :
    flow i (1, t) z = (T i).rotation t * z - I * (T i).shear t * star z
  sum_sign (p m : GeneratorBelow α Γ L) :
    ∑ k with upper k = p ∧ lower k = m, (current k).sign = integralCount d Γ p.1 m.1
  eq_of_toCurrent_eq (k l : Fin card) (c : ℝ) : upper k = upper l → lower k = lower l →
    (current k).toCurrent = translate c (current l).toCurrent → k = l
  one_le {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {n : ℤ} : action α p < L →
    HasTamedIndex α J α' X p m 𝒞 n → p = m ∧ 𝒞 = cylinderCurrent p ∨ 1 ≤ n
  exists_eq {p m : GeneratorBelow α Γ L} {𝒞 : Set (ℝ × M) →₀ ℕ} :
    HasTamedIndex α J α' X p.1.1 m.1.1 𝒞 1 →
      ∃ k c, upper k = p ∧ lower k = m ∧ 𝒞 = translate c (current k).toCurrent

end EmbeddedContact
