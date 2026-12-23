/-
Holonomy perturbations of the Chern-Simons functional on singular connections, and the perturbed
anti-self-duality equation on the cylinder.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints
import Canon.Lemmas.Gauge.QuaternionMatrix
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Homotopy.Path

/-!
# Holonomy perturbations and the perturbed equation on the cylinder

The setting is that of `Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints`.  For
singular bundle data on a link `K` in a closed oriented three-manifold `Y`, the bundle is
trivialised on the open manifold `M` left by removing `K` and a cycle dual to `w₂`; `e` is a
positive orthonormal frame of the orbifold metric on `M`, a connection is the triple of its
components along `e` with values in the imaginary quaternions, and `C_k` consists of the
connections differing from a base connection `B₀` by a form of class `L²_k`.

Every construction is made from these inputs: holonomy is parallel transport around immersed
solid tori, the Chern-Simons functional integrates the curvature, and on the cylinder `ℝ × M` the
curvature and the Hodge star are those of the frame `∂/∂t, e 0, e 1, e 2`.

## Main definitions

* `InstantonFloer.cylinderFunction`: cylinder functions.
* `InstantonFloer.HolonomyPerturbationData`, with its Banach space `PerturbationSpace`, the
  function `holonomyPerturbation` and the gradient `formalGradient`.
* `InstantonFloer.perturbedChernSimons`, `InstantonFloer.perturbedCriticalSet`.
* `InstantonFloer.InterpolatingConnection` and its relative homotopy class.
* `InstantonFloer.cylinderConnectionSpace`: the connections near an interpolating one.
* `InstantonFloer.selfDualPart`, `InstantonFloer.IsPerturbedASD`,
  `InstantonFloer.perturbedDeformationOperator`.
* `InstantonFloer.moduliSpace`: the classes of the solutions in the configuration space.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set MeasureTheory Manifold

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace InstantonFloer

/-- The group `U(2)`, in which holonomies of lifted connections lie. -/
abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

/-- A real function on `U(2)^l` invariant under simultaneous conjugation. -/
def IsClassFunction {l : ℕ} (h : (Fin l → U2) → ℝ) : Prop :=
  ∀ (g : U2) (x : Fin l → U2), h (fun i => g * x i * g⁻¹) = h x

/-- A class function that is smooth: it is the restriction of a smooth function of `l` complex
`2 × 2` matrices, as is every smooth function on the compact submanifold `U(2)^l`. -/
def IsSmoothClassFunction {l : ℕ} (h : (Fin l → U2) → ℝ) : Prop :=
  IsClassFunction h ∧ ∃ H : (Fin l → Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ H ∧
    ∀ x, h x = H fun i a b => (x i : Matrix (Fin 2) (Fin 2) ℂ) a b

/-- A mollifier on the disc: a smooth non-negative density on the plane with integral `1` whose
support lies in the open unit disc. -/
structure DiscDensity where
  /-- The density. -/
  toFun : ℂ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  nonneg : ∀ z, 0 ≤ toFun z
  tsupport_subset : tsupport toFun ⊆ Metric.ball 0 1
  integral_eq_one : ∫ z, toFun z = 1

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The choices for one cylinder function: at least one immersed solid torus, all agreeing on the
disc over the base point `0` of the circle `ℝ/ℤ`, and a smooth class function on `U(2)^len`. -/
structure CylinderData where
  /-- The number of solid tori. -/
  len : ℕ
  len_pos : 0 < len
  /-- The solid tori, `1`-periodic in the first variable; the second runs over the plane, of
  which only the closed unit disc matters. -/
  loop : Fin len → ℝ → ℂ → M
  periodic : ∀ j z, Function.Periodic (fun t => loop j t z) 1
  contMDiff_loop : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ fun p : ℝ × ℂ => loop j p.1 p.2
  injective_mfderiv : ∀ j t z, ‖z‖ ≤ 1 →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (fun p : ℝ × ℂ => loop j p.1 p.2) (t, z))
  loop_zero : ∀ j j' z, ‖z‖ ≤ 1 → loop j 0 z = loop j' 0 z
  /-- The class function. -/
  classFunction : (Fin len → U2) → ℝ
  isSmoothClassFunction : IsSmoothClassFunction classFunction

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A smooth variation of a connection with compact support and imaginary values. -/
def IsTestVariation (I : ModelWithCorners ℝ E H) (b : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i) ∧ HasCompactSupport (b i) ∧ ∀ x, (b i x).re = 0

/-- At the connection `B` the form `V` is the formal gradient of `f` for the inner product
`∫ -tr (∗b ∧ b')` of `formPairing`: it gives the derivative along every test variation. -/
def IsFormalL2Gradient (e : Fin 3 → (x : M) → TangentSpace I x) (f : (Fin 3 → M → ℍ[ℝ]) → ℝ)
    (B V : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∀ b, IsTestVariation I b →
    HasDerivAt (fun s : ℝ => f (B + s • b)) (formPairing e V b) 0

/-- A continuous representative of each component of a connection, where there is one.
Connections of class `L²_k` with `k ≥ 2` have one, unique for a Hausdorff manifold. -/
def continuousRep (e : Fin 3 → (x : M) → TangentSpace I x) (B : Fin 3 → M → ℍ[ℝ]) (i : Fin 3) :
    M → ℍ[ℝ] :=
  open Classical in
  if h : ∃ g, Continuous g ∧ B i =ᵐ[frameVolume e] g then h.choose else B i

/-- The value on the velocity of the curve `c` at time `t` of the `U(2)` connection form lifting
`B` that induces `iθ` on the determinant: the matrix of `B` plus `iθ/2` times the identity. -/
def liftAlongCurve (he : IsLocalFrameOn I E ∞ e univ) (θ : Fin 3 → M → ℝ)
    (B : Fin 3 → M → ℍ[ℝ]) (c : ℝ → M) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, he.coeff i (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)) •
    (Quaternion.toMatrix (B i (c t)) +
      ((θ i (c t) : ℂ) * Complex.I / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- The path `u` of matrices is the parallel transport along `c` over `[0, 1]`: it starts at the
identity and solves `u' = -A(c') u`. -/
def IsParallelTransport (he : IsLocalFrameOn I E ∞ e univ) (θ : Fin 3 → M → ℝ)
    (B : Fin 3 → M → ℍ[ℝ]) (c : ℝ → M) (u : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  u 0 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
    HasDerivWithinAt (fun s => u s a b) ((-liftAlongCurve he θ B c t * u t) a b) (Icc 0 1) t

/-- The holonomy in `U(2)` of the lift of `B` around the closed curve `c : ℝ/ℤ → M`, starting at
`c 0`.  It is `1` unless transport exists and is unique, as it is for continuous `B` and smooth
`c`. -/
def holonomy (he : IsLocalFrameOn I E ∞ e univ) (θ : Fin 3 → M → ℝ) (B : Fin 3 → M → ℍ[ℝ])
    (c : ℝ → M) : U2 :=
  open Classical in
  if h : ∃! w : U2, ∃ u, IsParallelTransport he θ B c u ∧ u 1 = (w : Matrix (Fin 2) (Fin 2) ℂ)
  then h.choose else 1

/-- The cylinder function `f_q`: the average, against the density `μ` on the disc, of the class
function of the holonomies of the `U(2)` lift of `B` around the circles of the solid tori, each
starting over the base point.

This is narrower than the source, where the solid tori only have to avoid the link `K`: here they
also avoid the cycle dual to `w₂`.

See more: kronheimer-mrowka-unknot-detector p.30
See more: kronheimer-mrowka-unknot-detector p.29; kronheimer-mrowka-unknot-detector p.30
Convention: the solid tori lie in the exterior `M` of `K` and of the cycle dual to w₂, where the lifted bundle is trivial and `θ` gives the determinant connection's components divided by i; a connection enters by its continuous representative, the formula is for all triples, the source's being C_k, k ≥ 3. -/
def cylinderFunction (he : IsLocalFrameOn I E ∞ e univ) (θ : Fin 3 → M → ℝ) (μ : DiscDensity)
    (q : CylinderData I M) (B : Fin 3 → M → ℍ[ℝ]) : ℝ :=
  ∫ z : ℂ, q.classFunction (fun j => holonomy he θ (continuousRep e B) fun t => q.loop j t z) *
    μ.toFun z

/-- The combination `∑ π i • f i` of a sequence with coefficients `π`. -/
def combination {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V] (π : ℕ → ℝ)
    (f : ℕ → V) : V :=
  ∑' i, π i • f i

/-- The square of the `L²_k` norm of a tensor field for the covariant derivative of `A`: the sum
of the squared `L²` norms of its weak covariant derivatives up to order `k`, infinite where one
of them is missing.  Weak derivatives are unique almost everywhere on a Hausdorff manifold. -/
def sobolevEnergy (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 3 → M → ℍ[ℝ]) :
    ℕ → {j : ℕ} → ((Fin j → Fin 3) → M → ℍ[ℝ]) → ℝ≥0∞
  | 0, _, T => ∑ J, eLpNorm (T J) 2 (frameVolume e) ^ 2
  | k + 1, _, T => (∑ J, eLpNorm (T J) 2 (frameVolume e) ^ 2) +
      open Classical in
      if h : ∃ S, IsWeakCovariantDeriv he A T S then sobolevEnergy he A k h.choose else ⊤

/-- The data of the Banach space of holonomy perturbations on `C_k = B₀ + L²_k`: cylinder
functions of a sequence of immersed solid tori with one density, positive weights, and the
properties of Kronheimer and Mrowka's choice on which the series rests.  Each function is
invariant under the gauge group and has a formal gradient on `C_k`; the derivatives of every
order of the function and of the gradient along bounded test variations are bounded by a
multiple of the weight, uniformly over `C_k`; and the gradient is of class `L²_k`, with norm
bounded by a multiple of the weight on bounded sets of `C_k`.

This asks for less than the source does.  There the functions are smooth on the Banach manifold
`C_k`, here along lines in it; of Kronheimer and Mrowka's Proposition 3.7 only the properties above
are asked for; and `B₀` may be any triple, so that the connections need not be singular along `K`.
Nor need the family be rich: all the cylinder functions may be zero, while in the source a generic
perturbation makes the irreducible critical points non-degenerate (Proposition 3.3).

See more: standard; kronheimer-mrowka-unknot-detector p.30
Convention: P is trivialised on M as for `InstantonFloer.chernSimons`, so the solid tori avoid the cycle dual to w₂; of the analytic properties of [23, Proposition 3.7] those named above are kept; the family need not be rich enough for Proposition 3.3, so it may be zero; k is any natural number, the source's being at least 3. -/
structure HolonomyPerturbationData (he : IsLocalFrameOn I E ∞ e univ) (B₀ : Fin 3 → M → ℍ[ℝ])
    (k : ℕ) where
  /-- The connection on the determinant of the lift, divided by `i`. -/
  det : Fin 3 → M → ℝ
  contMDiff_det : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (det j)
  /-- The volume form on the disc, common to all the cylinder functions. -/
  density : DiscDensity
  /-- The solid tori and class functions. -/
  cylinder : ℕ → CylinderData I M
  /-- The weights `C_i`. -/
  weight : ℕ → ℝ
  weight_pos : ∀ i, 0 < weight i
  /-- The formal gradient of the `i`-th cylinder function. -/
  gradient : ℕ → (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]
  gradient_re : ∀ i B j x, (gradient i B j x).re = 0
  gauge_invariant : ∀ i, ∀ B ∈ singularConnections he B₀ k, ∀ B' ∈ singularConnections he B₀ k,
    IsSingularGaugeTransform he B₀ k B B' →
    cylinderFunction he det density (cylinder i) B = cylinderFunction he det density (cylinder i) B'
  isFormalL2Gradient : ∀ i, ∀ B ∈ singularConnections he B₀ k,
    IsFormalL2Gradient e (cylinderFunction he det density (cylinder i)) B (gradient i B)
  smooth : ∀ i, ∀ B ∈ singularConnections he B₀ k, ∀ b, IsTestVariation I b →
    ContDiff ℝ ∞ (fun s : ℝ => cylinderFunction he det density (cylinder i) (B + s • b)) ∧
      ∀ j x, ContDiff ℝ ∞ fun s : ℝ => gradient i (B + s • b) j x
  derivative_bound : ∀ n, ∃ K, ∀ i, ∀ B ∈ singularConnections he B₀ k, ∀ b, IsTestVariation I b →
    (∀ j x, ‖b j x‖ ≤ 1) →
      |iteratedDeriv n (fun s : ℝ => cylinderFunction he det density (cylinder i) (B + s • b)) 0| ≤
          K * weight i ∧
        ∀ j x, ‖iteratedDeriv n (fun s : ℝ => gradient i (B + s • b) j x) 0‖ ≤ K * weight i
  gradient_mem : ∀ i, ∀ B ∈ singularConnections he B₀ k,
    MemCovariantL2Sobolev he B₀ k fun J : Fin 1 → Fin 3 => gradient i B (J 0)
  gradient_bound : ∀ R : ℝ, ∃ K : ℝ, ∀ i, ∀ B ∈ singularConnections he B₀ k,
    sobolevEnergy he B₀ k (fun J : Fin 1 → Fin 3 => B (J 0) - B₀ (J 0)) ≤ ENNReal.ofReal R →
      sobolevEnergy he B₀ k (fun J : Fin 1 → Fin 3 => gradient i B (J 0)) ≤
        ENNReal.ofReal ((K * weight i) ^ 2)

namespace HolonomyPerturbationData

variable {he : IsLocalFrameOn I E ∞ e univ} {B₀ : Fin 3 → M → ℍ[ℝ]} {k : ℕ}
  (d : HolonomyPerturbationData he B₀ k)

/-- The map `π ↦ (C_i π_i)`. -/
def weighting : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun π i := d.weight i * π i
  map_add' π ρ := funext fun i => mul_add (d.weight i) (π i) (ρ i)
  map_smul' c π := funext fun i => mul_left_comm (d.weight i) c (π i)

/-- The sequences `π` with `∑ C_i |π_i|` finite. -/
def perturbationSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier := {π | Memℓp (d.weighting π) 1}
  add_mem' {π ρ} hπ hρ := by simpa only [Set.mem_ofPred_eq, map_add] using hπ.add hρ
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using zero_memℓp
  smul_mem' c π hπ := by simpa only [Set.mem_ofPred_eq, map_smul] using hπ.const_smul c

/-- The Banach space of perturbations, a synonym of `perturbationSubmodule` normed by
`‖π‖ = ∑ C_i |π_i|`. -/
def PerturbationSpace : Type := d.perturbationSubmodule

instance : AddCommGroup d.PerturbationSpace :=
  inferInstanceAs (AddCommGroup d.perturbationSubmodule)

instance : Module ℝ d.PerturbationSpace :=
  inferInstanceAs (Module ℝ d.perturbationSubmodule)

instance : FunLike d.PerturbationSpace ℕ ℝ where
  coe := fun π : d.perturbationSubmodule => (π : ℕ → ℝ)
  coe_injective _ _ h := Subtype.ext h

/-- The map `π ↦ (C_i π_i)` of the space of perturbations to `ℓ¹`, by which it is normed.

See more: kronheimer-mrowka-unknot-detector p.30
See more: kronheimer-mrowka-unknot-detector p.31; kronheimer-mrowka-unknot-detector p.30 -/
def toLp : d.PerturbationSpace →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1 where
  toFun π := ⟨d.weighting ⇑π, π.2⟩
  map_add' π ρ := lp.ext (map_add d.weighting ⇑π ⇑ρ)
  map_smul' c π := lp.ext (map_smul d.weighting c ⇑π)

instance : NormedAddCommGroup d.PerturbationSpace :=
  NormedAddCommGroup.induced _ _ d.toLp fun π ρ h => DFunLike.ext π ρ fun i => by
    have := congrFun (congrArg (fun f : lp (fun _ : ℕ => ℝ) 1 => (f : ℕ → ℝ)) h) i
    simpa [toLp, weighting, (d.weight_pos i).ne'] using this

instance : NormedSpace ℝ d.PerturbationSpace :=
  NormedSpace.induced ℝ _ _ d.toLp

/-- The holonomy perturbation `f_π = ∑ π_i f_i` of an element of the space of perturbations.

See more: kronheimer-mrowka-unknot-detector p.30
See more: kronheimer-mrowka-unknot-detector p.31; kronheimer-mrowka-unknot-detector p.30
Convention: it is written for all triples; on C_k the series converges absolutely. -/
def holonomyPerturbation (π : d.PerturbationSpace) (B : Fin 3 → M → ℍ[ℝ]) : ℝ :=
  combination π fun i => cylinderFunction he d.det d.density (d.cylinder i) B

/-- The formal gradient `V_π = ∑ π_i V_i` of the holonomy perturbation, a one-form. -/
def formalGradient (π : d.PerturbationSpace) (B : Fin 3 → M → ℍ[ℝ]) (j : Fin 3) (x : M) : ℍ[ℝ] :=
  combination π fun i => d.gradient i B j x

end HolonomyPerturbationData

variable {he : IsLocalFrameOn I E ∞ e univ} {B₀ : Fin 3 → M → ℍ[ℝ]} {k : ℕ}

/-- The functional `CS + f_π` on singular connections: the Chern-Simons functional with base
connection `B₀`, which integrates the curvature, plus the holonomy perturbation.

See more: kronheimer-mrowka-unknot-detector p.31
Convention: as for `InstantonFloer.chernSimons`, in the components along the frame `e`; another base connection changes it by a constant. -/
def perturbedChernSimons (d : HolonomyPerturbationData he B₀ k) (π : d.PerturbationSpace)
    (B : Fin 3 → M → ℍ[ℝ]) : ℝ :=
  chernSimonsIntegral he B₀ B + d.holonomyPerturbation π B

/-- For a function on connections with formal gradient `V`, the gradient `∗F + V` of its sum
with the Chern-Simons functional vanishes at `B` almost everywhere. -/
def HasVanishingGradient (he : IsLocalFrameOn I E ∞ e univ)
    (V : (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]) (B : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∃ D : Fin 3 → Fin 3 → M → ℍ[ℝ], (∀ a b, IsWeakFrameDeriv he a (B b) (D a b)) ∧
    ∀ i, ∀ᵐ x ∂frameVolume e, starCurvature he B D i x + V B i x = 0

/-- The connection `B` of `C_k` is a critical point of `CS + f_π`: the gradient `∗F_B + V_π(B)`
vanishes almost everywhere. -/
def IsPerturbedCriticalPoint (d : HolonomyPerturbationData he B₀ k) (π : d.PerturbationSpace)
    (B : Fin 3 → M → ℍ[ℝ]) : Prop :=
  B ∈ singularConnections he B₀ k ∧ HasVanishingGradient he (d.formalGradient π) B

/-- The set `C_π(Y, K, P)`: the gauge equivalence classes of the critical points of the
Chern-Simons functional perturbed by the holonomy perturbation of `π`.  As in
`InstantonFloer.criticalSet`, the class of `B` is given as the set of the critical points that
are gauge transforms of `B`.

See more: kronheimer-mrowka-unknot-detector p.30
See more: kronheimer-mrowka-unknot-detector p.31; kronheimer-mrowka-unknot-detector p.31
Convention: critical means that the formal gradient ∗F + V_π vanishes almost everywhere; connections, C_k and G_{k+1} are those of `InstantonFloer.criticalSet`. -/
def perturbedCriticalSet (d : HolonomyPerturbationData he B₀ k) (π : d.PerturbationSpace) :
    Set (Set (Fin 3 → M → ℍ[ℝ])) :=
  (fun B => {B' | IsPerturbedCriticalPoint d π B' ∧ IsSingularGaugeTransform he B₀ k B B'}) ''
    {B | IsPerturbedCriticalPoint d π B}

variable (he B₀ k) in
/-- The space `C_k` as a type, which carries its Sobolev topology. -/
def SingularConnection : Type _ := singularConnections he B₀ k

/-- The topology of `C_k`, generated by the balls of the `L²_k` norm of differences. -/
instance : TopologicalSpace (SingularConnection he B₀ k) :=
  TopologicalSpace.generateFrom (range fun p : SingularConnection he B₀ k × ℝ≥0∞ =>
    {B : SingularConnection he B₀ k |
      sobolevEnergy he B₀ k (fun J : Fin 1 → Fin 3 => B.1 (J 0) - p.1.1 (J 0)) < p.2})

variable (he B₀ k) in
/-- The space `B_k`: the connections of `C_k` up to gauge, with the quotient topology. -/
def ConfigurationSpace : Type _ :=
  Quot fun B B' : SingularConnection he B₀ k => IsSingularGaugeTransform he B₀ k B.1 B'.1

instance : TopologicalSpace (ConfigurationSpace he B₀ k) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The pull-back of a connection over `M` to the cylinder: it has no `dt` component and is
constant in time. -/
def cylinderPullback (B : Fin 3 → M → ℍ[ℝ]) : Fin 4 → ℝ × M → ℍ[ℝ] :=
  Fin.cons 0 fun i p => B i p.2

variable (he B₀ k) in
/-- An interpolating connection `A₀ = B(t) + c(t) dt` on the cylinder from the connection `B` to
the connection `B'` of `C_k`: an imaginary form with all four components that for large negative
and large positive times is the pull-back of `B`, respectively of `B'`.  It differs from the
pull-back of the base connection by a form which is of class `L²_k` on every bounded interval of
time, so its ends can be any connections of `C_k`, and its slices run continuously in `C_k`.

See more: kronheimer-mrowka-unknot-detector p.32
See more: kronheimer-mrowka-unknot-detector p.33; kronheimer-mrowka-unknot-detector p.32
Convention: A₀ has the regularity L²_k locally in time, tested by smooth cut-offs in t; that B and B' are critical for a non-degenerate π is left to the users. -/
structure InterpolatingConnection (B B' : SingularConnection he B₀ k) where
  /-- The one-form on the cylinder. -/
  form : Fin 4 → ℝ × M → ℍ[ℝ]
  form_re : ∀ a, ∀ᵐ p ∂frameVolume (cylinderFrame e), (form a p).re = 0
  eventually_left : ∃ T : ℝ, ∀ t ≤ T, ∀ a x, form a (t, x) = cylinderPullback B.1 a (t, x)
  eventually_right : ∃ T : ℝ, ∀ t, T ≤ t → ∀ a x, form a (t, x) = cylinderPullback B'.1 a (t, x)
  locally_mem : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    MemCovariantL2Sobolev (isLocalFrameOn_cylinderFrame he) (cylinderPullback B₀) k
      fun (J : Fin 1 → Fin 4) p => χ p.1 • (form (J 0) p - cylinderPullback B₀ (J 0) p)
  slice_mem : ∀ t : ℝ, (fun i x => form i.succ (t, x)) ∈ singularConnections he B₀ k
  continuous_slice : Continuous (Y := SingularConnection he B₀ k) fun t : ℝ =>
    ⟨fun i x => form i.succ (t, x), slice_mem t⟩

namespace InterpolatingConnection

variable {B B' : SingularConnection he B₀ k}

/-- The restriction of the connection to the slice at time `t`. -/
def slice (A : InterpolatingConnection he B₀ k B B') (t : ℝ) : SingularConnection he B₀ k :=
  ⟨fun i x => A.form i.succ (t, x), A.slice_mem t⟩

/-- A time beyond which the connection is constant. -/
def bound (A : InterpolatingConnection he B₀ k B B') : ℝ :=
  |A.eventually_left.choose| + |A.eventually_right.choose| + 1

theorem slice_neg_bound (A : InterpolatingConnection he B₀ k B B') : A.slice (-A.bound) = B := by
  refine Subtype.ext (funext fun i => funext fun x =>
    (A.eventually_left.choose_spec (-A.bound) ?_ i.succ x).trans (by simp [cylinderPullback]))
  have := neg_abs_le A.eventually_left.choose
  have := abs_nonneg A.eventually_right.choose
  unfold bound
  linarith

theorem slice_bound (A : InterpolatingConnection he B₀ k B B') : A.slice A.bound = B' := by
  refine Subtype.ext (funext fun i => funext fun x =>
    (A.eventually_right.choose_spec A.bound ?_ i.succ x).trans (by simp [cylinderPullback]))
  have := le_abs_self A.eventually_right.choose
  have := abs_nonneg A.eventually_left.choose
  unfold bound
  linarith

/-- The path of the slices in `B_k`, on an interval outside which it is constant, rescaled to
`[0, 1]`. -/
def path (A : InterpolatingConnection he B₀ k B B') :
    Path (Quot.mk _ B : ConfigurationSpace he B₀ k) (Quot.mk _ B') where
  toFun s := Quot.mk _ (A.slice (A.bound * (2 * (s : ℝ) - 1)))
  continuous_toFun :=
    have h : Continuous fun s : unitInterval => A.bound * (2 * (s : ℝ) - 1) := by fun_prop
    continuous_quot_mk.comp (A.continuous_slice.comp h)
  source' := congrArg _ (by simpa using A.slice_neg_bound)
  target' := congrArg _ (by norm_num [A.slice_bound])

/-- The relative homotopy class `z` of the path of an interpolating connection in the
configuration space `B_k (Y, K, P)`: the orbifold connections of `C_k (Y, K, P)` of a setting for
the link `K` and the singular bundle data `P` up to gauge.

See more: kronheimer-mrowka-unknot-detector p.32
See more: kronheimer-mrowka-unknot-detector p.33; kronheimer-mrowka-unknot-detector p.32
Convention: Y, K, P and the orbifold metric and connection enter through `InstantonFloer.SingularGaugeSetting`; B, B' may be any points of C_k, the source's being critical for a non-degenerate π; B_k has the quotient of the L²_k topology, the path is parametrised by [0, 1]. -/
def relativeHomotopyClass {X : ThreeManifoldWithLink} {P : SingularBundleData X.Y X.link}
    (G : SingularGaugeSetting X P) {k : ℕ} {B B' : SingularConnection G.isFrame G.base k}
    (A : InterpolatingConnection G.isFrame G.base k B B') :
    Path.Homotopic.Quotient (Quot.mk _ B : ConfigurationSpace G.isFrame G.base k) (Quot.mk _ B') :=
  Path.Homotopic.Quotient.mk A.path

end InterpolatingConnection

/-- The imaginary forms on the cylinder over a framed manifold whose difference from the form of
`A₀` has square integrable covariant derivatives for `A₀` up to order `k`, for the product
metric. -/
def cylinderConnectionsNear {B B' : SingularConnection he B₀ k}
    (A₀ : InterpolatingConnection he B₀ k B B') : Set (Fin 4 → ℝ × M → ℍ[ℝ]) :=
  {A | (∀ a, ∀ᵐ p ∂frameVolume (cylinderFrame e), (A a p).re = 0) ∧
    MemCovariantL2Sobolev (isLocalFrameOn_cylinderFrame he) A₀.form k
      fun J : Fin 1 → Fin 4 => A (J 0) - A₀.form (J 0)}

/-- The affine space `C_{k,γ}(Z, S, P; B', B)` of connections on the cylinder
`(Z, S) = ℝ × (Y, K)`, for a gauge setting `G` of `(Y, K, P)`: the orbifold connections whose
difference from the interpolating connection `A₀` is a one-form of the orbifold Sobolev space
`Ľ²_{k,A₀}`.  The orbifold metric `ǧ` and the orbifold bundle `P̌` are those of `G`, and the
cylinder carries the product metric `dt² + ǧ`.

See more: kronheimer-mrowka-unknot-detector p.32; kronheimer-mrowka-unknot-detector p.32
Convention: a connection is its components, up to null sets, along ∂/∂t and the frame of `G`, off S and the curves omitted by `G`, where its section frames P̌; there the orbifold norms are those of this frame; the ends may be any connections of C_k, the source's being critical points. -/
def cylinderConnectionSpace {X : ThreeManifoldWithLink} {P : SingularBundleData X.Y X.link}
    (G : SingularGaugeSetting X P) {k : ℕ} {B B' : SingularConnection G.isFrame G.base k}
    (A₀ : InterpolatingConnection G.isFrame G.base k B B') : Set (Fin 4 → ℝ × G.M → ℍ[ℝ]) :=
  cylinderConnectionsNear A₀

/-- The orthogonal projection `P⁺ θ = (θ + ∗θ) / 2` of a two-form on the cylinder onto the
self-dual forms, in the positive orthonormal frame `∂/∂t, e 0, e 1, e 2`.  It has the electric
components `v = selfDualComponent θ` and the magnetic ones equal to them.

See more: kronheimer-mrowka-unknot-detector p.32
See more: kronheimer-mrowka-unknot-detector p.31; kronheimer-mrowka-unknot-detector p.32
Convention: the Hodge star is that of the orientation dt ∧ e₀ ∧ e₁ ∧ e₂ and of the metric for which the frame is orthonormal. -/
def selfDualPart (θ : Fin 4 → Fin 4 → ℍ[ℝ]) : Fin 4 → Fin 4 → ℍ[ℝ] :=
  Fin.cons (Fin.cons 0 (selfDualComponent θ)) fun i =>
    Fin.cons (-selfDualComponent θ i) fun j =>
      if j = i + 1 then selfDualComponent θ (i + 2)
      else if j = i + 2 then -selfDualComponent θ (i + 1) else 0

/-- The two-form `P⁺ (dt ∧ V (B))` at a point `(t, x)` of the cylinder, for a vector field `V` on
the connections over `M` and the restriction `B` of the connection `A` to the slice at time `t`. -/
def cylinderPerturbationTerm (V : (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ])
    (A : Fin 4 → ℝ × M → ℍ[ℝ]) (p : ℝ × M) : Fin 4 → Fin 4 → ℍ[ℝ] :=
  selfDualPart (dtWedge fun i => V (fun j x => A j.succ (p.1, x)) i p.2)

/-- The equation `F_A⁺ + P⁺ (dt ∧ V (B)) = 0` of a vector field `V` on the connections over `M`,
almost everywhere and with weak first derivatives. -/
def SolvesPerturbedASD (he : IsLocalFrameOn I E ∞ e univ)
    (V : (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]) (A : Fin 4 → ℝ × M → ℍ[ℝ]) : Prop :=
  ∃ D : Fin 4 → Fin 4 → ℝ × M → ℍ[ℝ],
    (∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame he) a (A b) (D a b)) ∧
      ∀ a b, ∀ᵐ p ∂frameVolume (cylinderFrame e),
        selfDualPart (cylinderCurvature he A D p) a b + cylinderPerturbationTerm V A p a b = 0

/-- The perturbed anti-self-duality equation `F_A⁺ + P⁺(dt ∧ V_π(B)) = 0` for `A = B + c dt`:
`F_A` is the curvature of `A`, `B(t)` its restriction to the slice at time `t`, and `dt ∧ V` has
no component on a pair of vectors tangent to the slice.

See more: kronheimer-mrowka-unknot-detector p.32
See more: kronheimer-mrowka-unknot-detector p.31; kronheimer-mrowka-unknot-detector p.32
Convention: the equation holds almost everywhere, with weak first derivatives. -/
def IsPerturbedASD (d : HolonomyPerturbationData he B₀ k) (π : d.PerturbationSpace)
    (A : Fin 4 → ℝ × M → ℍ[ℝ]) : Prop :=
  SolvesPerturbedASD he (d.formalGradient π) A

/-- The classes in `B_{k,z}` with a representative `A = B + c dt` whose slices `B(t)` lie in `C_k`
for almost every `t` and which solves the equation of the vector field `V` on connections. -/
def perturbedSolutionClasses (V : (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ])
    {B B' : SingularConnection he B₀ k} (A₀ : InterpolatingCylinderConnection e B.1 B'.1) :
    Set (CylinderConfigurationSpace he A₀ k) :=
  {β | ∃ A : {A // IsCylinderConnection he A₀ k A}, Quot.mk _ A = β ∧
    (∀ᵐ t : ℝ, (fun i x => A.1 i.succ (t, x)) ∈ singularConnections he B₀ k) ∧
      SolvesPerturbedASD he V A.1}

/-- The moduli space `M_z(β₁, β₀)` of the perturbed anti-self-dual connections on the cylinder,
for the holonomy perturbation of `π`: the classes in `B_{k,z}`, where `z` is the class of `A₀`, of
the connections `A = B + c dt` with `F_A⁺ + P⁺(dt ∧ V_π(B)) = 0`, the equation of
`InstantonFloer.IsPerturbedASD`.

See more: kronheimer-mrowka-unknot-detector p.33
See more: kronheimer-mrowka-unknot-detector p.32; kronheimer-mrowka-unknot-detector p.33
Convention: a class belongs when some representative solves the equation a.e. with slices in C_k for a.e. t, where V_π is defined; A₀ fixes z as in `InstantonFloer.CylinderConfigurationSpace`; B, B' are any points of C_k, the source's being critical; k is any natural number. -/
def moduliSpace (d : HolonomyPerturbationData he B₀ k) (π : d.PerturbationSpace)
    {B B' : SingularConnection he B₀ k} (A₀ : InterpolatingCylinderConnection e B.1 B'.1) :
    Set (CylinderConfigurationSpace he A₀ k) :=
  perturbedSolutionClasses (d.formalGradient π) A₀

/-- The weak derivatives of the components of a form on the cylinder, zero where there are
none. -/
def cylinderWeakDerivatives (he : IsLocalFrameOn I E ∞ e univ) (a : Fin 4 → ℝ × M → ℍ[ℝ])
    (i j : Fin 4) : ℝ × M → ℍ[ℝ] :=
  open Classical in
  if h : ∃ g, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame he) i (a j) g then h.choose else 0

/-- The exterior covariant derivative `d_A a` of a one-form on the cylinder, in the frame. -/
def cylinderCovCurl (he : IsLocalFrameOn I E ∞ e univ) (A a : Fin 4 → ℝ × M → ℍ[ℝ]) (p : ℝ × M)
    (i j : Fin 4) : ℍ[ℝ] :=
  cylinderWeakDerivatives he a i j p - cylinderWeakDerivatives he a j i p
    - ∑ c, structureFunction (isLocalFrameOn_cylinderFrame he) i j c p • a c p
    + ⁅A i p, a j p⁆ - ⁅A j p, a i p⁆

/-- The derivative at `A` in the direction `a` of the perturbation term of a vector field. -/
def cylinderPerturbationDeriv (V : (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ])
    (A a : Fin 4 → ℝ × M → ℍ[ℝ]) (p : ℝ × M) (i j : Fin 4) : ℍ[ℝ] :=
  deriv (fun s : ℝ => cylinderPerturbationTerm V (A + s • a) p i j) 0

/-- The sum `∑ (∇_A a)(eᵢ, eᵢ)`, which is `-d_A^* a`, on the cylinder. -/
def cylinderGaugeFixing (he : IsLocalFrameOn I E ∞ e univ) (A a : Fin 4 → ℝ × M → ℍ[ℝ])
    (p : ℝ × M) : ℍ[ℝ] :=
  ∑ i, (cylinderWeakDerivatives he a i i p +
    frameDivergence (isLocalFrameOn_cylinderFrame he) i p • a i p + ⁅A i p, a i p⁆)

/-- The gauge-fixed linearisation `D_A = (d_A⁺ + DV̂_π) ⊕ (-d_A^*)` of the perturbed equation at
the connection `A` on the cylinder.  It sends a one-form `a` to a self-dual two-form and a
function: `d_A⁺` is the self-dual part of `d_A a`, `DV̂_π` the derivative at `A` in the direction
`a` of `P⁺(dt ∧ V_π(B))`, and `-d_A^* a = ∑ (∇_A a)(eᵢ, eᵢ)`.

See more: kronheimer-mrowka-unknot-detector p.33; kronheimer-mrowka-unknot-detector p.33
Convention: the same A is used in d_A⁺, DV̂_π and d_A^*; derivatives are weak, so the formula is the operator from L²_{k,A} to L²_{k-1}, and it is written for all one-forms; the Fredholm property is not part of the definition. -/
def perturbedDeformationOperator (d : HolonomyPerturbationData he B₀ k) (π : d.PerturbationSpace)
    (A a : Fin 4 → ℝ × M → ℍ[ℝ]) : (ℝ × M → Fin 4 → Fin 4 → ℍ[ℝ]) × (ℝ × M → ℍ[ℝ]) :=
  (fun p => selfDualPart (cylinderCovCurl he A a p) +
      cylinderPerturbationDeriv (d.formalGradient π) A a p,
    cylinderGaugeFixing he A a)

end InstantonFloer

end
