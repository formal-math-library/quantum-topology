/-
Charts of a symplectic manifold along a complex Lagrangian.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianPair
import Mathlib.Topology.VectorBundle.Hom

/-!
# Charts along a Lagrangian in which another one is a graph

Near a common point of two complex Lagrangians `L₀` and `L₁` the symplectic manifold looks like a
cotangent bundle `T*U`, with `L₀` as its zero section and `L₁` as the graph of the differential of a
function `f` on `U`.  Such charts present the intersection as the critical set of `f`.  Their
polarisation compares the canonical bundles of the two Lagrangians, and the square roots of this
comparison, for given spin structures, form a double cover.

## Main definitions

* `FurtherTheory.LagrangianFloer.LZeroChart L`: the `L₀`-charts.
* `FurtherTheory.LagrangianFloer.LZeroChart.toChart c`: the part of a chart in which `0` is the only
  critical value of its function, for the vanishing cycles.
* `FurtherTheory.LagrangianFloer.LZeroChartFamily L d`: the holomorphic families of `L₀`-charts
  with `d` parameters.
* `FurtherTheory.LagrangianFloer.LZeroChartFamily.rootCover F`: the double cover of a family.
-/

open Bundle Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ}

/-- The canonical symplectic form `∑ dpᵢ ∧ dqᵢ` of `T*ℂⁿ`, on two tangent vectors, a point of `T*ℂⁿ`
being written `(q, p)`. -/
def canonicalForm (a b : Coord n × Coord n) : ℂ :=
  ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i)

/-- The differential of a function on `ℂⁿ` at a point: its partial derivatives. -/
def differential (f : Coord n → ℂ) (q : Coord n) : Coord n :=
  fun i => fderiv ℂ f q (Pi.single i 1)

variable (L : LagrangianPair n)

/-- An `L₀`-chart `(S, P, U, f, h, i)` for two complex Lagrangians `L₀` and `L₁` in a complex
symplectic manifold `M`: an open set `S` of `M`, a holomorphic function `f` on the open set
`U = S ∩ L₀` of `L₀`, and an isomorphism `h` of complex symplectic manifolds from `S` to the
cotangent bundle of `U` which takes `U` to the zero section and `S ∩ L₁` to the graph of the
differential of `f`.  It takes `P = S ∩ L₀ ∩ L₁` to the critical points of `f`; this is the
isomorphism `i`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.26
Convention: `U` is read in coordinates, as an open subset of `ℂⁿ`, and `T*U` as an open neighbourhood in `U × ℂⁿ` of the zero section and the graph, since charts are local; its symplectic form is `dp ∧ dq`; vanishing cycles are taken for one critical value of `f` at a time, normalised to `0`. -/
structure LZeroChart where
  /-- The isomorphism `h`, with source `S` and target an open subset of `T*ℂⁿ`. -/
  iso : OpenPartialHomeomorph L.ambient (Coord n × Coord n)
  /-- The function `f`, which matters on `U` only. -/
  potential : Coord n → ℂ
  /-- The isomorphism is biholomorphic. -/
  iso_mem_maximalAtlas : iso ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n × Coord n) ω L.ambient
  /-- The isomorphism is symplectic. -/
  iso_form_eq : ∀ x ∈ iso.source, ∀ v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x,
    L.form x ![v, w] =
      canonicalForm (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) iso x v)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) iso x w)
  /-- The target lies over `U`: with a point it contains the point of the zero section below it. -/
  iso_zero_mem : ∀ a ∈ iso.target, (a.1, 0) ∈ iso.target
  /-- The function is holomorphic on `U`. -/
  iso_analyticOn : AnalyticOnNhd ℂ potential {q | (q, 0) ∈ iso.target}
  /-- The target contains the graph of the differential of `f`. -/
  iso_graph_mem : ∀ q, (q, 0) ∈ iso.target → (q, differential potential q) ∈ iso.target
  /-- The first Lagrangian is the zero section. -/
  iso_mem_fst_iff : ∀ x ∈ iso.source, x ∈ L.fst.carrier ↔ (iso x).2 = 0
  /-- The second Lagrangian is the graph of the differential of `f`. -/
  iso_mem_snd_iff : ∀ x ∈ iso.source,
    x ∈ L.snd.carrier ↔ (iso x).2 = differential potential (iso x).1

namespace LZeroChart

variable {L} (c : LZeroChart L)

/-- The part of a chart in which its function `f` has no critical value but `0`: the isomorphism `h`
is restricted to the points near whose projections to `U` the function vanishes wherever it is
critical.  As critical values are locally constant, only the fibres over the critical points with
other values are left out.  These lie in the same part of the charts with the functions `f - v`. -/
def toChart : OpenPartialHomeomorph L.ambient (Coord n × Coord n) :=
  (c.iso.symm.restrOpen {a | ∀ᶠ q in 𝓝 a.1, differential c.potential q = 0 → c.potential q = 0}
    (isOpen_setOfPred_eventually_nhds.preimage continuous_fst)).symm

theorem graph_mem : ∀ q, (q, 0) ∈ c.toChart.target →
    (q, differential c.potential q) ∈ c.toChart.target :=
  fun q hq => ⟨c.iso_graph_mem q hq.1, hq.2⟩

theorem mem_fst_iff : ∀ x ∈ c.toChart.source, x ∈ L.fst.carrier ↔ (c.toChart x).2 = 0 :=
  fun x hx => c.iso_mem_fst_iff x hx.1

theorem mem_snd_iff : ∀ x ∈ c.toChart.source,
    x ∈ L.snd.carrier ↔ (c.toChart x).2 = differential c.potential (c.toChart x).1 :=
  fun x hx => c.iso_mem_snd_iff x hx.1

/-- In this part of the chart the function vanishes at its critical points. -/
theorem potential_eq_zero : ∀ q, (q, 0) ∈ c.toChart.target → differential c.potential q = 0 →
    c.potential q = 0 :=
  fun _ hq => (show ∀ᶠ _ in _, _ from hq.2).self_of_nhds

end LZeroChart

variable {L}

/-- The open set `U` of a chart, in coordinates, without the critical points at which the function
does not vanish. -/
def LZeroChart.base (c : LZeroChart L) : Set (Coord n) :=
  {q | (q, 0) ∈ c.toChart.target}

variable (L)

/-- The holomorphic families of `L₀`-charts with parameters in `ℂᵈ`: a chart for each parameter,
such that, on the parts with the critical value `0`, the inverse of the chart and the function `f`
are holomorphic in the parameter and the point together, on an open set.  The part may be empty for
some parameters, so that the parameters may form any open subset of `ℂᵈ`. -/
def LZeroChartFamily (d : ℕ) : Type :=
  {chart : Coord d → LZeroChart L //
    IsOpen {x : Coord d × Coord n × Coord n | x.2 ∈ (chart x.1).toChart.target} ∧
    ContMDiffOn 𝓘(ℂ, Coord d × Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω
      (fun x : Coord d × Coord n × Coord n => (chart x.1).toChart.symm x.2)
      {x | x.2 ∈ (chart x.1).toChart.target} ∧
    AnalyticOnNhd ℂ (fun z : Coord d × Coord n => (chart z.1).potential z.2)
      {z | z.2 ∈ (chart z.1).base}}

namespace LZeroChartFamily

variable {L} {d : ℕ} (F : LZeroChartFamily L d)

/-- The chart of a family for a parameter. -/
def chart : Coord d → LZeroChart L :=
  F.1

theorem isOpen_target : IsOpen {x : Coord d × Coord n × Coord n |
    x.2 ∈ (F.chart x.1).toChart.target} :=
  F.2.1

theorem contMDiffOn_symm : ContMDiffOn 𝓘(ℂ, Coord d × Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω
    (fun x : Coord d × Coord n × Coord n => (F.chart x.1).toChart.symm x.2)
    {x | x.2 ∈ (F.chart x.1).toChart.target} :=
  F.2.2.1

theorem analyticOn_potential : AnalyticOnNhd ℂ
    (fun z : Coord d × Coord n => (F.chart z.1).potential z.2) {z | z.2 ∈ (F.chart z.1).base} :=
  F.2.2.2

/-- The functions `f` of the charts, as one function of the parameter and the point. -/
def potential (z : Coord d × Coord n) : ℂ :=
  (F.chart z.1).potential z.2

/-- The base of a family: the pairs of a parameter and a point of the set `U` of its chart. -/
def base : TopologicalSpace.Opens (Coord d × Coord n) where
  carrier := {z | z.2 ∈ (F.chart z.1).base}
  is_open' := F.isOpen_target.preimage (f := fun z : Coord d × Coord n => (z.1, z.2, 0))
    (by fun_prop)

/-- The differential of the function of a chart, from the function of the family. -/
theorem differential_potential {z : Coord d × Coord n} (hz : z ∈ F.base) (i : Fin n) :
    differential (F.chart z.1).potential z.2 i = fderiv ℂ F.potential z (0, Pi.single i 1) := by
  have h : HasFDerivAt F.potential (fderiv ℂ F.potential z) z :=
    (F.analyticOn_potential z hz).differentiableAt.hasFDerivAt
  have h' := HasFDerivAt.comp (f := fun q => (z.1, q)) z.2 h (hasFDerivAt_prodMk_right z.1 z.2)
  have e : F.potential ∘ (fun q => (z.1, q)) = (F.chart z.1).potential := rfl
  rw [e] at h'
  simp [differential, h'.fderiv]

/-- The differentials of the functions depend continuously on the parameter and the point. -/
theorem continuousOn_differential :
    ContinuousOn (fun z : Coord d × Coord n => differential (F.chart z.1).potential z.2)
      F.base := by
  refine continuousOn_pi.2 fun i => ContinuousOn.congr ?_ fun z hz => F.differential_potential hz i
  exact (F.analyticOn_potential.fderiv.continuousOn).clm_apply continuousOn_const

/-- The point of `L₀` with given parameter and coordinates, on the zero section. -/
def zeroPoint : C(F.base, L.fst.carrier) where
  toFun z := ⟨(F.chart z.1.1).toChart.symm (z.1.2, 0),
    ((F.chart z.1.1).mem_fst_iff _ ((F.chart z.1.1).toChart.map_target z.2)).2
      (by rw [(F.chart z.1.1).toChart.right_inv z.2])⟩
  continuous_toFun := (F.contMDiffOn_symm.continuousOn.comp_continuous
    (f := fun z : F.base => (z.1.1, z.1.2, (0 : Coord n))) (by fun_prop)
    fun z => z.2).subtype_mk _

/-- The point of `L₁` with given parameter and coordinates, on the graph of the differential. -/
def graphPoint : C(F.base, L.snd.carrier) where
  toFun z := ⟨(F.chart z.1.1).toChart.symm (z.1.2, differential (F.chart z.1.1).potential z.1.2),
    ((F.chart z.1.1).mem_snd_iff _ ((F.chart z.1.1).toChart.map_target
      ((F.chart z.1.1).graph_mem _ z.2))).2
      (by rw [(F.chart z.1.1).toChart.right_inv ((F.chart z.1.1).graph_mem _ z.2)])⟩
  continuous_toFun := (F.contMDiffOn_symm.continuousOn.comp_continuous
    (f := fun z : F.base => (z.1.1, z.1.2, differential (F.chart z.1.1).potential z.1.2))
    (by
      have := F.continuousOn_differential.domRestrict
      exact (by fun_prop : Continuous fun z : F.base => z.1.1).prodMk
        ((by fun_prop : Continuous fun z : F.base => z.1.2).prodMk this))
    fun z => (F.chart z.1.1).graph_mem _ z.2).subtype_mk _

end LZeroChartFamily

/-- The homomorphisms from the lines of the square root of the canonical bundle of `L₀` to those of
`L₁`, a line bundle on the product. -/
abbrev spinHom (x : L.fst.carrier × L.snd.carrier) : Type :=
  L.fst.spin.pullback ContinuousMap.fst x →L[ℂ] L.snd.spin.pullback ContinuousMap.snd x

variable {L}

/-- The derivative, on a tangent space of a Lagrangian, of the polarisation `S → U` which a chart
pulls back from the projection `T*U → U`. -/
def LZeroChart.projectionDeriv (c : LZeroChart L) {Λ : SpinLagrangian L.isSymplectic}
    (x : Λ.carrier) (v : TangentSpace 𝓘(ℂ, Coord n) x) : Coord n :=
  mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (fun y : Λ.carrier => (c.toChart y).1) x v

/-- The homomorphism `ϑ` between the square roots of the canonical bundles at a point of `L₀` and a
point of `L₁` squares to the isomorphism `Θ` of the canonical bundles which the polarisation of a
chart induces: the square of `ϑ s` and the square of `s` agree on tangent vectors of the two
Lagrangians with equal projections. -/
def LZeroChart.IsRoot (c : LZeroChart L) (ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) : Prop :=
  ∀ (s : L.fst.spin.fibre ϑ.proj.1) (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) ϑ.proj.1)
    (w : Fin n → TangentSpace 𝓘(ℂ, Coord n) ϑ.proj.2),
    (∀ i, c.projectionDeriv ϑ.proj.2 (w i) = c.projectionDeriv ϑ.proj.1 (v i)) →
      L.snd.spin.square ϑ.proj.2 (ϑ.snd s) w = L.fst.spin.square ϑ.proj.1 s v

/-- The double cover `Q` of the base of a family: its points over a parameter and a point `q` of `U`
are the roots `ϑ` of the isomorphism `Θ`, from the point of `L₀` over `q` to that of `L₁`.  Over the
critical points, where the two points agree, this is the bundle of local isomorphisms between the
spin structures which square to `Θ`. -/
abbrev LZeroChartFamily.rootCover {d : ℕ} (F : LZeroChartFamily L d) : Type :=
  {p : F.base × TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L) //
    p.2.proj = (F.zeroPoint p.1, F.graphPoint p.1) ∧ (F.chart p.1.1.1).IsRoot p.2}

end FurtherTheory.LagrangianFloer

end
