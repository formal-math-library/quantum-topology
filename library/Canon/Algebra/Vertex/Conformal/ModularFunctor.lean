import Canon.Algebra.Vertex.Rational.ModularInvariant
import Canon.Algebra.Vertex.OperatorFormalism
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Fibre
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.DFinsupp

open Bundle Complex Filter
open scoped ContDiff DirectSum Manifold Topology UpperHalfPlane

noncomputable section

namespace CFT

/-- A φ³-diagram of type `(g, n)`: half-edges `(v, s)`, `v` one of `2g - 2 + n > 0` trivalent
vertices and `s` one of its three slots; `pair` an involution joining two half-edges into a
propagator and fixing exactly the `n` external legs, numbered by `leg`; the graph is connected, so
it has `3g - 3 + n` propagators and first Betti number `g`.
See more: Dijkgraaf thesis, §4.4, eqs. (4.37)-(4.38), fig. 6, p. 49.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
structure Phi3Diagram (g n : ℕ) where
  /-- The number `2g - 2 + n` of vertices (trinions). -/
  vertices : ℕ
  vertices_pos : 0 < vertices
  vertices_add_two : vertices + 2 = 2 * g + n
  /-- The other end of the propagator through a half-edge; a fixed point is an external leg. -/
  pair : Fin vertices × Fin 3 → Fin vertices × Fin 3
  pair_pair : ∀ h, pair (pair h) = h
  /-- The external legs, numbered by the punctures. -/
  leg : Fin n ≃ {h // pair h = h}
  connected : (SimpleGraph.fromRel fun v w : Fin vertices => ∃ s t, pair (v, s) = (w, t)).Connected

namespace Phi3Diagram

variable {g n : ℕ} (Γ : Phi3Diagram g n)

/-- The label of a holomorphic block `F_I` on the diagram `Γ`: the representation `label h`
entering the vertex at every half-edge, `ext k` on the leg of puncture `k`, and on a propagator
`ī` at one end when `i` at the other (its orientation; none for self-conjugate `i`), with
`c = (i ↦ ī)`; and at each vertex an index among the `N a b d` independent chiral couplings of a
trinion with incoming `a, b, d` at its slots `∞, 1, 0`.
See more: Dijkgraaf thesis, §4.4, eqs. (4.37)-(4.38), fig. 6, p. 49.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
structure Labelling {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (ext : Fin n → ι) where
  /-- The representation entering the vertex at each half-edge. -/
  label : Fin Γ.vertices × Fin 3 → ι
  label_pair : ∀ h, Γ.pair h ≠ h → label (Γ.pair h) = c (label h)
  label_leg : ∀ k, label (Γ.leg k).1 = ext k
  /-- The chiral coupling chosen at each vertex. -/
  coupling : ∀ v, Fin (N (label (v, 0)) (label (v, 1)) (label (v, 2)))

/-- Plumbing moduli on `Γ`: a `q` on every propagator, `0 < |q| < 1`, the same at its two ends,
and `0` on the external legs (so the moduli are the polydisc of the propagators); `-log |q|` is the
length of the tube.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def PlumbingModulus : Set (Fin Γ.vertices × Fin 3 → ℂ) :=
  {q | (∀ h, Γ.pair h ≠ h → q (Γ.pair h) = q h ∧ q h ≠ 0 ∧ ‖q h‖ < 1) ∧
    ∀ h, Γ.pair h = h → q h = 0}

/-- A choice of dual cycles for the plumbing moduli `q`: on every propagator a logarithm `t` of
`q`, the same at its two ends, and `0` on the external legs. Isotopy classes of cycles dual to the
cut form a torsor under the Dehn twist along it, which shifts `t` by `2πi`; fixing `t` fixes the
phase `e^{2πi h}` of the blocks left by rotating the trinion boundary before gluing (a local
direction of time).
See more: Dijkgraaf thesis, §4.4, p. 49, prose.
Catalogue: qt-def-choice-of-dual-cycles-fixing-the-phase-of-a-holomorphic-bloc. -/
def DualCycles (q : Fin Γ.vertices × Fin 3 → ℂ) : Set (Fin Γ.vertices × Fin 3 → ℂ) :=
  {t | (∀ h, Γ.pair h ≠ h → t (Γ.pair h) = t h ∧ exp (t h) = q h) ∧
    ∀ h, Γ.pair h = h → t h = 0}

/-- The local coordinate at slot `s` of the trinion `ℂ \ {0, 1}`: `3/z` at `∞` (`s = 0`),
`3(z - 1)` at `1`, `3z` at `0`; the discs `|w| < 1` are pairwise disjoint.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def slotCoord : Fin 3 → ℂ → ℂ := ![fun z => 3 / z, fun z => 3 * (z - 1), fun z => 3 * z]

/-- The points kept on the trinions: `z ≠ 0, 1` on trinion `v`, outside the disc `|w| ≤ |q|` at
every slot of `v` on a propagator (legs stay punctures).
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def plumbingPieces (q : Fin Γ.vertices × Fin 3 → ℂ) : Set (Fin Γ.vertices × ℂ) :=
  {p | p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ ∀ s, Γ.pair (p.1, s) ≠ (p.1, s) → ‖q (p.1, s)‖ < ‖slotCoord s p.2‖}

/-- The plumbing fixture `w w' = q`: the point of trinion `v` with coordinate `w` at slot `s`,
`|w| < 1`, is the point of trinion `v'` with coordinate `w'` at slot `s'`, `(v', s')` the other
end of the propagator at `(v, s)` and `q` its modulus.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def PlumbingRel (q : Fin Γ.vertices × Fin 3 → ℂ) (p p' : Γ.plumbingPieces q) : Prop :=
  ∃ s s', Γ.pair (p.1.1, s) = (p'.1.1, s') ∧ Γ.pair (p.1.1, s) ≠ (p.1.1, s) ∧
    ‖slotCoord s p.1.2‖ < 1 ∧ slotCoord s p.1.2 * slotCoord s' p'.1.2 = q (p.1.1, s)

/-- The plumbed surface: `2g - 2 + n` thrice-punctured spheres joined by the `3g - 3 + n` tubes
`w w' = q`, with the quotient topology; for `q ∈ Γ.PlumbingModulus` a genus-`g` surface with `n`
punctures near the compactification divisor of `M_{g,n}`.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def PlumbedSurface (q : Fin Γ.vertices × Fin 3 → ℂ) : Type :=
  Quot (Γ.PlumbingRel q)

/-- The plumbed surface carries the quotient topology. -/
instance (q : Fin Γ.vertices × Fin 3 → ℂ) : TopologicalSpace (Γ.PlumbedSurface q) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The pointed surface `S` is plumbed from `Γ` with the moduli `q`: the trinions are mapped
holomorphically onto the complement of the marked points, two points have the same image when they
are one point of the plumbed surface and not otherwise, and the leg of puncture `k` runs into the
`k`-th marked point.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def IsPlumbed (q : Fin Γ.vertices × Fin 3 → ℂ) (S : PointedRiemannSurface g n) : Prop :=
  ∃ φ : Fin Γ.vertices × ℂ → S.surface.carrier,
    (∀ v, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => φ (v, z)) {z | (v, z) ∈ Γ.plumbingPieces q}) ∧
    φ '' Γ.plumbingPieces q = (Set.range S.mark)ᶜ ∧
    (∀ p p' : Γ.plumbingPieces q,
      φ p = φ p' ↔ (Quot.mk _ p : Γ.PlumbedSurface q) = Quot.mk _ p') ∧
    ∀ k, Tendsto (fun z => φ ((Γ.leg k).1.1, z)) (comap (slotCoord (Γ.leg k).1.2) (𝓝[≠] 0))
      (𝓝 (S.mark k))

/-- On the connected open region `W` of its parameters the surfaces of the family `f` are plumbed
from `Γ`, with dual cycles `t` that vary continuously.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def IsPlumbedOver {k : ℕ} (f : ConfigurationFamily g n k) (W : Set f.base)
    (t : f.base → Fin Γ.vertices × Fin 3 → ℂ) : Prop :=
  IsOpen W ∧ IsPreconnected W ∧ ContinuousOn t W ∧ ∀ b ∈ W, ∃ q ∈ Γ.PlumbingModulus,
    t b ∈ Γ.DualCycles q ∧ Γ.IsPlumbed q (ComplementaryLemmas.ConfigurationFamily.fibre f b)

/-- The functions `F_i` expand on the region `W` as the blocks of `Γ` with the labels `e i`, for the
conformal weights `h`: where the moduli `q = e^t` are small, `F_i` is the product of the powers
`e^{(α + h) t}` over the propagators, `h` the weight of the label and `α` an exponent common to all
blocks, times a function `G_i(q)` that is holomorphic at `q = 0`. The sum over half-edges counts
every propagator twice.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
def HasExpansion {ι B I : Type*} {N : ι → ι → ι → ℕ} {c : ι → ι} {ext : Fin n → ι} (h : ι → ℂ)
    (e : I → Γ.Labelling N c ext) (W : Set B) (t : B → Fin Γ.vertices × Fin 3 → ℂ)
    (F : I → B → ℂ) : Prop :=
  ∃ (α : Fin Γ.vertices × Fin 3 → ℂ) (G : I → (Fin Γ.vertices × Fin 3 → ℂ) → ℂ) (r : ℝ), 0 < r ∧
    ∀ i, AnalyticAt ℂ (G i) 0 ∧
      ∀ b ∈ W, ∀ q ∈ Γ.PlumbingModulus, t b ∈ Γ.DualCycles q → ‖q‖ < r →
        F i b = exp (∑ x, (α x + h ((e i).label x) / 2) * t b x) * G i q

end Phi3Diagram

/-- The insertion `q^{L₀} = e^{t L₀}` sewing two chiral vertices along a tube, on the graded space
`⨁_μ ker (L₀ - μ)`: `e^{tμ}` on weight `μ`, `t = log q` the branch fixed by the dual cycle.
See more: Dijkgraaf thesis, §4.4, p. 50, prose.
Catalogue: qt-con-plumbing-construction. -/
def plumbingInsertion {M : Type*} [AddCommGroup M] [Module ℂ M] (L₀ : Module.End ℂ M) (t : ℂ) :
    (⨁ μ : ℂ, Module.End.eigenspace L₀ μ) →ₗ[ℂ] ⨁ μ : ℂ, Module.End.eigenspace L₀ μ :=
  DFinsupp.mapRange.linearMap fun μ => exp (t * μ) • LinearMap.id

end CFT

/-- An isomorphism of pointed surfaces: a biholomorphism carrying each mark to the mark of the
same index (a morphism of the groupoid whose classes are `M_{g,n}`).
See more: Dijkgraaf thesis, §4.4, p. 50, prose; cited from [78].
Catalogue: qt-def-friedan-shenker-bundle. -/
def PointedRiemannSurface.Iso {g n : ℕ} (S T : PointedRiemannSurface g n) : Type :=
  {e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier //
    ∀ i, e.toEquiv (S.mark i) = T.mark i}

namespace CFT

open ComplementaryLemmas.ConfigurationFamily in
/-- A Friedan–Shenker bundle `V_{g,n}`: a holomorphic vector bundle of finite rank over the moduli
space `M_{g,n}`. There is a space `V_Σ` of blocks at each pointed surface `Σ`, and isomorphisms of
pointed surfaces act on these spaces, functorially (so the automorphisms of `Σ` act on `V_Σ`). In
every holomorphic family of pointed surfaces the `V_Σ` are the fibres of a holomorphic vector bundle
over the parameters, and the isomorphisms of `V_Σ` that come from a holomorphic map of families are
holomorphic too.
See more: Dijkgraaf thesis, §4.4, p. 50, prose; cited from [78].
Catalogue: qt-def-friedan-shenker-bundle. -/
structure FriedanShenkerBundle (g n : ℕ) where
  /-- The rank of the bundle. -/
  rank : ℕ
  /-- The fibre `V_Σ`. -/
  Fibre : PointedRiemannSurface g n → Type
  [addCommGroup : ∀ S, AddCommGroup (Fibre S)]
  [module : ∀ S, Module ℂ (Fibre S)]
  [topologicalSpace : ∀ S, TopologicalSpace (Fibre S)]
  /-- The transport along an isomorphism. -/
  transport : ∀ {S T : PointedRiemannSurface g n}, S.Iso T → Fibre S ≃ₗ[ℂ] Fibre T
  transport_refl : ∀ (S : PointedRiemannSurface g n) (e : S.Iso S),
    e.1.toEquiv = Equiv.refl _ → transport e = LinearEquiv.refl ℂ (Fibre S)
  transport_trans : ∀ {S T U : PointedRiemannSurface g n} (e : S.Iso T) (f : T.Iso U)
    (ef : S.Iso U), ef.1.toEquiv = e.1.toEquiv.trans f.1.toEquiv →
      transport ef = (transport e).trans (transport f)
  [totalSpace : ∀ {k : ℕ} (f : ConfigurationFamily g n k),
    TopologicalSpace (TotalSpace (Fin rank → ℂ) fun b => Fibre (fibre f b))]
  [fiberBundle : ∀ {k : ℕ} (f : ConfigurationFamily g n k),
    FiberBundle (Fin rank → ℂ) fun b => Fibre (fibre f b)]
  [vectorBundle : ∀ {k : ℕ} (f : ConfigurationFamily g n k),
    VectorBundle ℂ (Fin rank → ℂ) fun b => Fibre (fibre f b)]
  contMDiffVectorBundle : ∀ {k : ℕ} (f : ConfigurationFamily g n k),
    ContMDiffVectorBundle ω (Fin rank → ℂ) (fun b => Fibre (fibre f b)) 𝓘(ℂ, Fin k → ℂ)
  mdifferentiable_transport : ∀ {k l : ℕ} {f : ConfigurationFamily g n k}
    {f' : ConfigurationFamily g n l} (u : f.base → f'.base)
    (e : ∀ b, (fibre f b).Iso (fibre f' (u b))),
    MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin l → ℂ) u →
    MDifferentiable 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, ℂ × (Fin l → ℂ))
      (fun x : f.total => incl f' _ ((e (f.proj x)).1.toEquiv ⟨x, rfl⟩)) →
    MDifferentiable (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin rank → ℂ))
      (𝓘(ℂ, Fin l → ℂ).prod 𝓘(ℂ, Fin rank → ℂ))
      fun v : TotalSpace (Fin rank → ℂ) fun b => Fibre (fibre f b) =>
        (⟨u v.proj, transport (e v.proj) v.snd⟩ :
          TotalSpace (Fin rank → ℂ) fun b => Fibre (fibre f' b))

namespace FriedanShenkerBundle

open ComplementaryLemmas.ConfigurationFamily

variable {g n k : ℕ} (B : FriedanShenkerBundle g n) (S : PointedRiemannSurface g n)
  (f : ConfigurationFamily g n k)

instance : AddCommGroup (B.Fibre S) := B.addCommGroup S

instance : Module ℂ (B.Fibre S) := B.module S

instance : TopologicalSpace (B.Fibre S) := B.topologicalSpace S

instance : TopologicalSpace (TotalSpace (Fin B.rank → ℂ) fun b => B.Fibre (fibre f b)) :=
  B.totalSpace f

instance : FiberBundle (Fin B.rank → ℂ) fun b => B.Fibre (fibre f b) := B.fiberBundle f

instance : VectorBundle ℂ (Fin B.rank → ℂ) fun b => B.Fibre (fibre f b) := B.vectorBundle f

instance : ContMDiffVectorBundle ω (Fin B.rank → ℂ) (fun b => B.Fibre (fibre f b))
    𝓘(ℂ, Fin k → ℂ) :=
  B.contMDiffVectorBundle f

end FriedanShenkerBundle

/-- The postulate of duality for the amplitude `A` on a holomorphic family `f` of pointed surfaces,
with blocks spanning `V`. The family reaches the degeneration of every φ³-diagram `Γ` of type
`(g, n)`: it has a region of surfaces plumbed from `Γ` with arbitrarily small moduli. For every
region `W` plumbed from `Γ` with the dual cycles `t` there is a decomposition `A = ∑_I F_I F̄'_I`
into holomorphic times antiholomorphic functions indexed by the labels of `Γ` (externals `ext`), in
which the `F_I` expand on `W` as blocks of `Γ` for the conformal weights `h`, the `F'_I` for the
weights `h'` of the antiholomorphic side, and the `F_I` form a basis of `V`, the same space for all
`Γ` and `W`. The blocks are single-valued in the parameters, as on Teichmüller space, and the
coordinates at the points are fixed.
See more: Dijkgraaf thesis, §4.4, p. 51, prose, eq. (4.39).
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
def SatisfiesDuality {g n k : ℕ} {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (h h' : ι → ℂ)
    (ext : Fin n → ι) (f : ConfigurationFamily g n k) (A : f.base → ℂ)
    (V : Submodule ℂ (f.base → ℂ)) : Prop :=
  ∀ Γ : Phi3Diagram g n,
    (∃ W t, Γ.IsPlumbedOver f W t ∧ ∀ r > 0, ∃ b ∈ W, ∃ q ∈ Γ.PlumbingModulus,
      t b ∈ Γ.DualCycles q ∧ ‖q‖ < r) ∧
    ∀ W t, Γ.IsPlumbedOver f W t →
      ∃ (I : Type) (_ : Fintype I) (e : I ≃ Γ.Labelling N c ext) (F F' : I → f.base → ℂ),
        (∀ i, MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) (F i)) ∧
        (∀ i, MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) (F' i)) ∧
        (∀ b, A b = ∑ i, F i b * starRingEnd ℂ (F' i b)) ∧
        LinearIndependent ℂ F ∧ Submodule.span ℂ (Set.range F) = V ∧
        Γ.HasExpansion h e W t F ∧ Γ.HasExpansion h' e W t F'

/-- Verlinde loop operators of a rational theory with sectors `ι` (vacuum `i₀`, conjugation
`c = (i ↦ ī)`) and modular data `N`, `S`, `T`: for every label `i` and every simple closed curve `C`
on the torus, of class `a A + b B` with `a` and `b` coprime (`A` is the cycle `[0, 1]`, `B` the
cycle `[0, τ]`), the operator `φ_i(C)` that carries the label `i` around `C`. It acts on the space
`V_Σ = ι →₀ ℂ` of torus blocks, free on the sectors, with `χ_j = single j 1`. The vacuum moves
trivially, the reversed loop moves `ī`, `φ_i(B) χ₀ = χ_i` (4.46), `φ_i(A)` is the scalar
`S_ij / S_0j` on `χ_j`, the operators of one loop multiply by the fusion rules, and a modular
transformation of the blocks, `χ_j ↦ ∑_k S_jk χ_k` or `χ_j ↦ T_jj χ_j`, carries the operators of one
loop to those of its image. The characters `χ : ι → ℍ → ℂ` of a theory enter only through the
realisation `Finsupp.linearCombination ℂ χ`; as functions of `τ` alone conjugate sectors have
`χ_j = χ_j̄`, which `V_Σ` keeps apart.
See more: Dijkgraaf thesis, §4.5, p. 52, prose, eq. (4.46); cited from [153].
Catalogue: qt-con-verlinde-loop-operator. -/
structure VerlindeLoopOperators (ι : Type*) [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → ι) where
  /-- The sectors with their vacuum and conjugation. -/
  labels : LabelSet ι
  unit_labels : labels.unit = i₀
  dual_labels : labels.dual = c
  /-- The modular data `N`, `S`, `T`. -/
  data : ModularSymbol labels
  /-- The operator `φ_i(C)`. -/
  op : ι → {C : ℤ × ℤ // IsCoprime C.1 C.2} → Module.End ℂ (ι →₀ ℂ)
  op_vacuum : ∀ C, op i₀ C = 1
  op_neg : ∀ i C C', C'.1 = -C.1 → op i C' = op (c i) C
  op_B_vacuum : ∀ i, op i ⟨(0, 1), isCoprime_one_right⟩ (.single i₀ 1) = .single i 1
  op_A_diag : ∀ i j, op i ⟨(1, 0), isCoprime_one_left⟩ (.single j 1) =
    (data.S i j / data.S i₀ j) • .single j 1
  op_mul : ∀ i j C, op i C * op j C = ∑ k, (data.N i j k : ℂ) • op k C
  op_S : ∀ i C C', C'.1 = (-C.1.2, C.1.1) →
    Matrix.toLinAlgEquiv Finsupp.basisSingleOne data.S * op i C' =
      op i C * Matrix.toLinAlgEquiv Finsupp.basisSingleOne data.S
  op_T : ∀ i C C', C'.1 = (C.1.1 + C.1.2, C.1.2) →
    Matrix.toLinAlgEquiv Finsupp.basisSingleOne data.T * op i C' =
      op i C * Matrix.toLinAlgEquiv Finsupp.basisSingleOne data.T

end CFT
