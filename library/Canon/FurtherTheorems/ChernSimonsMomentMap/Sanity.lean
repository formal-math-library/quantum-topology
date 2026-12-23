/-
Tests of the moment map of the gauge action and of the symplectic quotient.
-/
import Canon.FurtherTheorems.ChernSimonsMomentMap
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.CircleTorus
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.OpenStabilisers
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.PeriodForm
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.QuaternionTorus
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.SmallStabilisers
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.StabiliserOpen
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.UnitsCharacter
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.CurvatureMomentMap
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.ExponentialPath
import Canon.FurtherTheorems.ChernSimonsMomentMap

/-!
# Tests of the moment map and the symplectic quotient

* The infinitesimal gauge transformations are the velocities of the paths of gauge transformations
  from the identity, each path having exactly one, and their covariant derivatives are the exact
  variations. For the units of an algebra over the torus they are the sections `g⁻¹ f g` of the
  smooth functions `f`.
* A lift of the gauge action for a compact group induces at most one moment map, the Chern–Simons
  lines induce `2 ∫ ⟨Ω(A) ∧ ζ⟩`, and the lift by a character of the gauge group its logarithmic
  derivative. A multiplication that does not preserve the metric induces none.
* The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` is unique and has the value `-4` at a constant quaternion potential.
* Moment maps for one two-form differ by a constant, and a constant may be added exactly if it is
  invariant. The curvature is a moment map for `-2 ∫ ⟨a ∧ b⟩` and for no other multiple of this
  form.
* The connections whose stabiliser is as small as possible are the largest set over which the gauge
  group acts freely; for a compact group this set is open among the flat connections. On a bundle
  with a section the stabilisers then act trivially on the Chern–Simons lines (Proposition 3.26).
  The action is not free over all connections for the quaternions, or over a set that is not
  invariant.
* The points of a symplectic quotient are gauge orbits, and its plots are locally classes of smooth
  families. A manifold with these plots as smooth maps and its two-form are unique, and over a
  smaller set the two-form is the restriction. The base of the descended Chern–Simons line bundle is
  one.
* For the circle on the torus the symplectic quotient is the two-torus of periods with the two-form
  `-2 dp₀ ∧ dp₁`, over all connections as over the flat ones. It is no symplectic manifold with a
  two-form that vanishes on flat connections, or over the connections with an integral second
  period, on which the gauge group acts freely too.
-/

namespace FurtherTheorems.ChernSimonsMomentMap.Sanity

noncomputable section

open Bundle MulOpposite Set ChernSimons Topology
open FurtherTheorems.ClassicalChernSimons (isSmoothFamily_gaugePath)
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] in
/-- The exact variations are the covariant derivatives of infinitesimal gauge transformations. -/
theorem isExactVariation_iff (A : P.Connection) (a : P.Variation) :
    P.IsExactVariation A a ↔ ∃ ζ : infinitesimalGauge P, ∀ q (w : TangentSpace P.IQ q),
      a.1 q w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ.1 q)) q w) +
        ⁅A.1 q w, ζ.1 q⁆ :=
  ⟨fun ⟨ζ, hζ, hg, h⟩ => ⟨⟨ζ, hζ, hg⟩, h⟩, fun ⟨ζ, h⟩ => ⟨ζ.1, ζ.2.1, ζ.2.2, h⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The velocity of a smooth path of gauge transformations from the identity is an infinitesimal
gauge transformation, and only one is. -/
theorem existsUnique_velocity {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
      (fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2))
    (h0 : ∀ q, (Φ 0).toDiffeomorph q = q) (hγ : ∀ t, P.IsPullback (Φ t) (γ t) (γ 0)) :
    ∃! ζ : infinitesimalGauge P, IsGaugePath P ζ Φ γ := by
  obtain ⟨ζ, hζ, hg, h⟩ := exists_velocity (γ 0) hΦ h0
  refine ⟨⟨ζ, hζ, hg⟩, ⟨hΦ, h0, h.mfderiv_eq, hγ⟩, fun ξ hξ => Subtype.ext (funext fun q => ?_)⟩
  have e := (h.mfderiv_eq q).symm.trans (hξ.2.2.1 q)
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth (γ 0).1 := (γ 0).2
  have e' := congrArg (fun v : P.EQ => (γ 0).1 q v) e
  exact ((hA.vertical q (ζ q)).symm.trans (e'.trans (hA.vertical q (ξ.1 q)))).symm

/-- For a compact group every infinitesimal gauge transformation is the velocity of a path, and this
path moves every connection `A` along the covariant derivative of `ζ`. -/
theorem exists_gaugePath [T2Space G] [CompactSpace G] (ζ : infinitesimalGauge P)
    (A : P.Connection) :
    ∃ (Φ : ℝ → P.Gauge) (γ : ℝ → P.Connection), γ 0 = A ∧ IsGaugePath P ζ Φ γ ∧
      ∀ a, P.HasVariation γ 0 1 a → ∀ q (w : TangentSpace P.IQ q),
        a.1 q w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ.1 q)) q w) +
          ⁅A.1 q w, ζ.1 q⁆ := by
  obtain ⟨Φ, γ, rfl, h⟩ := exists_isGaugePath ζ A
  exact ⟨Φ, γ, rfl, h, fun a ha => h.variation_eq ha⟩

/-- For a compact group a lift of the gauge action induces at most one moment map. -/
theorem isInducedMomentMap_unique [T2Space G] [CompactSpace G] {L : P.Connection → Type}
    [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)] {unit : ∀ A, Set (L A)}
    {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
    {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop}
    {Q : ∀ (_ : P.Gauge) (A' A : P.Connection), (L A →ₗ[ℂ] L A') → Prop}
    {μ μ' : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ}
    (h : IsInducedMomentMap P L unit smooth R Q μ)
    (h' : IsInducedMomentMap P L unit smooth R Q μ') : μ = μ' := by
  refine funext fun A => LinearMap.ext fun ζ => ?_
  obtain ⟨Φ, γ, rfl, hΦ⟩ := exists_isGaugePath ζ A
  have hγ := isSmoothFamily_gaugePath hΦ.1 hΦ.2.2.2
  choose Ψ hΨ _ _ _ using fun t => h.1.2.2.1 (Φ t) (γ t) (γ 0) (hΦ.2.2.2 t)
  choose T hT _ hbij _ using fun t => h.1.1.exists_transport hγ 0 t
  obtain ⟨c, hc, hd⟩ := h.2 ζ Φ γ hΦ Ψ T hΨ hT
  obtain ⟨c', hc', hd'⟩ := h'.2 ζ Φ γ hΦ Ψ T hΨ hT
  obtain ⟨u, hu, -⟩ := (h.1.1.1.1 (γ 0)).2
  obtain rfl : c = c' := funext fun t => by
    have e := LinearMap.congr_fun ((hc t).symm.trans (hc' t)) u
    exact smul_left_injective ℂ (fun h0 => hu ((hbij t).injective (h0.trans (map_zero _).symm))) e
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact_mod_cast mul_left_cancel₀ hπ (hd.unique hd')

/-- For a compact group two moment maps for the same two-form differ by a constant. -/
theorem isMomentMap_sub_eq [T2Space G] [CompactSpace G]
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    {μ μ' : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} (h : IsMomentMap w μ)
    (h' : IsMomentMap w μ') (A B : P.Connection) : μ A - μ' A = μ B - μ' B := by
  refine LinearMap.ext fun ζ => ?_
  obtain ⟨δ, a, rfl, rfl, hδ⟩ := exists_segment A B
  have hd : ∀ t, HasDerivAt (fun t => μ (δ t) ζ - μ' (δ t) ζ) 0 t := fun t => by
    obtain ⟨Φ, γ, h0, hΦ⟩ := exists_isGaugePath ζ (δ t)
    obtain ⟨c, hc, -⟩ := SurfaceBundle.exists_hasVariation (isSmoothFamily_gaugePath hΦ.1 hΦ.2.2.2)
    have e : δ (t + 0) = γ 0 := by rw [add_zero, h0]
    have h1 := (h.1 ζ Φ γ _ _ a hΦ (hc 0 1) (hδ t).1 (hδ t).2 e).sub
      (h'.1 ζ Φ γ _ _ a hΦ (hc 0 1) (hδ t).1 (hδ t).2 e)
    rw [sub_self] at h1
    have h2 := HasDerivAt.comp_sub_const (x := t) (a := t) (by rwa [sub_self])
    simpa using h2
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 1

omit [FiniteDimensional ℝ E] in
/-- A constant may be added to a moment map exactly if it is invariant under gauge
transformations. -/
theorem isMomentMap_add_const_iff {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    {μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} (h : IsMomentMap w μ) (A : P.Connection)
    (κ : infinitesimalGauge P →ₗ[ℝ] ℝ) :
    IsMomentMap w (fun A => μ A + κ) ↔ ∀ (φ : P.Gauge) (ζ' ζ : infinitesimalGauge P),
      (∀ q, ζ'.1 q = ζ.1 (φ.toDiffeomorph q)) → κ ζ' = κ ζ := by
  refine ⟨fun hκ φ ζ' ζ hζ => ?_, fun hκ => ⟨fun ζ Φ γ δ c d hΦ hc hδ hd h0 =>
    (h.1 ζ Φ γ δ c d hΦ hc hδ hd h0).add_const _, fun φ A' A ζ' ζ hA hζ => ?_⟩⟩
  · obtain ⟨A', hA'⟩ := SurfaceBundle.exists_isPullback φ A
    have e : μ A' ζ' + κ ζ' = μ A ζ + κ ζ := hκ.2 φ A' A ζ' ζ hA' hζ
    rwa [h.2 φ A' A ζ' ζ hA' hζ, add_right_inj] at e
  · show μ A' ζ' + κ ζ' = μ A ζ + κ ζ
    rw [h.2 φ A' A ζ' ζ hA hζ, hκ φ ζ' ζ hζ]

omit [FiniteDimensional ℝ E] in
/-- The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` is the only one. -/
theorem isCurvatureMomentMap_unique {pol : LieGroup.InvariantQuadraticForm I G}
    {μ μ' : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} (h : IsCurvatureMomentMap P pol μ)
    (h' : IsCurvatureMomentMap P pol μ') : μ = μ' := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  refine funext fun A => LinearMap.ext fun ζ => ?_
  obtain ⟨β, -, hβ, hy⟩ := h A ζ
  obtain ⟨β', -, hβ', hy'⟩ := h' A ζ
  obtain rfl : β = β' := surfaceForm_ext fun q u v => (hβ q u v).trans (hβ' q u v).symm
  rw [hy y, hy' y]

/-- The Chern–Simons lines of a compact group induce the function `2 ∫ ⟨Ω(A) ∧ ζ⟩` and no other. -/
theorem isInducedMomentMap_iff [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [IsTopologicalGroup G] {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [MulAction G EG] {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
    {D : UniversalData I G ξ lam} {μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} :
    IsInducedMomentMap P
        (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
        (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
        (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P)
        (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) μ ↔
      IsCurvatureMomentMap P D.form μ := by
  refine ⟨fun h => ?_, fun h => h.isInducedMomentMap⟩
  obtain ⟨μ', h'⟩ := exists_isCurvatureMomentMap P D.form
  rwa [isInducedMomentMap_unique h h'.isInducedMomentMap]

omit [FiniteDimensional ℝ E] in
/-- The gauge group acts freely over the set of all connections whose stabiliser is as small as
possible, and this set is the largest one. -/
theorem isGreatest_actsFreelyOn :
    IsGreatest {S | ActsFreelyOn P S} {A | P.HasSmallestStabiliser A} :=
  ⟨⟨fun _ _ _ h hA => hasSmallestStabiliser_of_isPullback h hA, fun _ hA => hA⟩, fun _ hS => hS.2⟩

/-- For a compact group this set is open among the flat connections: in a smooth family of flat
connections its members have an open set of parameters. -/
theorem exists_isOpen_actsFreelyOn [T2Space G] [CompactSpace G] :
    ∃ S, IsGreatest {S | ActsFreelyOn P S} S ∧ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] (γ : V → P.Connection), P.IsSmoothFamily γ →
        (∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) → IsOpen (γ ⁻¹' S) :=
  ⟨_, isGreatest_actsFreelyOn, fun _ _ _ _ _ hγ hflat => isOpen_hasSmallestStabiliser hγ hflat⟩

omit [FiniteDimensional ℝ E] in
/-- Where the gauge group acts freely, gauge transformations with the same effect on a connection
differ by a locally constant central one. -/
theorem exists_central_of_actsFreelyOn {S : Set P.Connection} (h : ActsFreelyOn P S)
    {A' A : P.Connection} (hA : A ∈ S) {φ ψ : P.Gauge} (hφ : P.IsPullback φ A' A)
    (hψ : P.IsPullback ψ A' A) : ∃ c : LocallyConstant P.surface.carrier G,
      (∀ x, c x ∈ Subgroup.center G) ∧
        ∀ q, φ.toDiffeomorph q = op (c (P.bundle.proj q)) • ψ.toDiffeomorph q :=
  exists_central_of_isPullback (h.2 A hA) hφ hψ

/-- Proposition 3.26: on a bundle with a section the centre acts trivially on the Chern–Simons
lines, so where the gauge group acts freely every gauge transformation that fixes a connection acts
trivially on its line. -/
theorem actsTrivially_of_actsFreelyOn [IsTopologicalGroup G] {EG BG : Type} [TopologicalSpace EG]
    [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
    {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
    {s : P.surface.carrier → P.bundle.E} (hs : ContMDiff (𝓡 2) P.IQ ∞ s)
    (hsec : ∀ x, P.bundle.proj (s x) = x) {S : Set P.Connection} (h : ActsFreelyOn P S)
    {A : P.Connection} (hA : A ∈ S) {φ : P.Gauge} (hφ : P.IsPullback φ A A) :
    ActsTrivially D P φ A :=
  actsTrivially_of_section D hs hsec ((h.2 A hA φ).1 hφ) A

end General

section Quotient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
  {μ μ' : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} {S S' : Set P.Connection}

/-- The points of a symplectic quotient are the orbits of the gauge group. -/
theorem symplecticQuotient_mk_eq_iff (A A' : {A ∈ S | μ A = 0}) :
    SymplecticQuotient.mk A = SymplecticQuotient.mk A' ↔ ∃ φ, P.IsPullback φ A'.1 A.1 :=
  mk_eq_iff A A'

/-- The plots of a symplectic quotient are the maps that are locally the classes of smooth
families. -/
theorem symplecticQuotient_isPlot_iff {k : ℕ}
    {p : EuclideanSpace ℝ (Fin k) → SymplecticQuotient μ S} :
    Diffeology.IsPlot p ↔ ∀ v, ∃ γ : EuclideanSpace ℝ (Fin k) → {A ∈ S | μ A = 0},
      P.IsSmoothFamily (fun v => (γ v).1) ∧ ∀ᶠ v' in 𝓝 v, p v' = SymplecticQuotient.mk (γ v') :=
  isPlot_iff

section Manifold

variable {n n' : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) (SymplecticQuotient μ S)]
  [IsManifold (𝓡 n) ∞ (SymplecticQuotient μ S)]
  {β : (m : SymplecticQuotient μ S) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}

/-- Let the zeros of `μ` in `S` be among the zeros of `μ'` in `S'`, and let both symplectic
quotients be manifolds in their smooth structure, with two-forms induced by `w`. Then the map
between them is smooth, and the form of the first is the pullback of the form of the second. For `S'
= S` and `μ' = μ` this says that the manifold and its two-form are unique. -/
theorem pullback_isInducedForm
    [ChartedSpace (EuclideanSpace ℝ (Fin n')) (SymplecticQuotient μ' S')]
    (hplot : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → SymplecticQuotient μ S),
      ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p)
    (hplot' : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → SymplecticQuotient μ' S'),
      ContMDiff (𝓡 k) (𝓡 n') ∞ p ↔ Diffeology.IsPlot p)
    {β' : (m : SymplecticQuotient μ' S') → TangentSpace (𝓡 n') m [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : SymplecticQuotient.IsInducedForm w β) (hβ' : SymplecticQuotient.IsInducedForm w β')
    (hS : {A ∈ S | μ A = 0} ⊆ {A ∈ S' | μ' A = 0})
    {f : SymplecticQuotient μ S → SymplecticQuotient μ' S'}
    (hf : ∀ A, f (.mk A) = .mk ⟨A.1, hS A.2⟩) :
    ContMDiff (𝓡 n) (𝓡 n') ∞ f ∧ Manifold.pullback (𝓡 n) (𝓡 n') f β' = β := by
  have hsm : ContMDiff (𝓡 n) (𝓡 n') ∞ f :=
    (SymplecticQuotient.contMDiff_iff hplot f).2 fun k γ hγ => by
      simp only [hf]
      exact (hplot' k _).2 (isPlot_mk hγ)
  refine ⟨hsm, funext fun m => ?_⟩
  obtain ⟨γ, v, hγ, rfl, hs⟩ := SymplecticQuotient.exists_tangentFamily hplot m
  obtain ⟨L, hL, -⟩ := SurfaceBundle.exists_hasVariation hγ
  refine ContinuousAlternatingMap.ext fun z => ?_
  obtain ⟨x, hx⟩ := hs (z 0)
  obtain ⟨y, hy⟩ := hs (z 1)
  let γ' (v : EuclideanSpace ℝ (Fin n)) : {A ∈ S' | μ' A = 0} := ⟨(γ v).1, hS (γ v).2⟩
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), @id (EuclideanSpace ℝ (Fin n'))
      (mfderiv (𝓡 n) (𝓡 n') f (.mk (γ v))
        (mfderiv (𝓡 n) (𝓡 n) (fun v => SymplecticQuotient.mk (γ v)) v x)) =
        @id (EuclideanSpace ℝ (Fin n'))
          (mfderiv (𝓡 n) (𝓡 n') (fun v => SymplecticQuotient.mk (γ' v)) v x) := fun x => by
    have h := mfderiv_comp_apply (g := f) (f := fun v => SymplecticQuotient.mk (γ v)) v
      (hsm.mdifferentiableAt (by simp))
      (((hplot n _).2 (isPlot_mk hγ)).mdifferentiableAt (by simp)) x
    rw [show f ∘ (fun v => SymplecticQuotient.mk (γ v)) = fun v => .mk (γ' v) from
      funext fun v => hf _] at h
    exact h.symm
  let B (m : SymplecticQuotient μ' S') : EuclideanSpace ℝ (Fin n') [⋀^Fin 2]→L[ℝ] ℝ := β' m
  have h1 := hβ _ γ hγ v x y _ _ (hL v x) (hL v y)
  have h2 : B (.mk (γ' v)) ![_, _] = _ := hβ' _ γ' hγ v x y _ _ (hL v x) (hL v y)
  have hz : z = ![z 0, z 1] := funext fun i => by fin_cases i <;> rfl
  rw [hz, ← hx, ← hy]
  refine Eq.trans ?_ (h2.trans h1.symm)
  rw [show SymplecticQuotient.mk (γ' v) = f (.mk (γ v)) from (hf _).symm]
  refine congrArg (B (f (.mk (γ v)))) (funext fun i => ?_)
  fin_cases i
  · exact hd x
  · exact hd y

end Manifold

/-- If `w` vanishes on the variations of the zeros of `μ`, then a symplectic quotient that is a
symplectic manifold is discrete: the classes of a smooth family are all the same. -/
theorem mk_eq_of_isSymplecticManifold (h : IsSymplecticManifold w μ S)
    (hw : ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → {A ∈ S | μ A = 0}),
      P.IsSmoothFamily (fun v => (γ v).1) →
        ∀ (v x y : EuclideanSpace ℝ (Fin k)) (a b : P.Variation),
          P.HasVariation (fun v => (γ v).1) v x a → P.HasVariation (fun v => (γ v).1) v y b →
            w a b = 0)
    {k : ℕ} {γ : EuclideanSpace ℝ (Fin k) → {A ∈ S | μ A = 0}}
    (hγ : P.IsSmoothFamily fun v => (γ v).1) (v v' : EuclideanSpace ℝ (Fin k)) :
    SymplecticQuotient.mk (γ v) = SymplecticQuotient.mk (γ v') := by
  obtain ⟨-, -, n, _, _, σ, hplot, hσ⟩ := h
  obtain ⟨δ, u, hδ, -, hs⟩ := SymplecticQuotient.exists_tangentFamily hplot (.mk (γ v))
  obtain ⟨L, hL, -⟩ := SurfaceBundle.exists_hasVariation hδ
  have : Subsingleton (EuclideanSpace ℝ (Fin n)) := subsingleton_of_form_eq_zero
    (σ.nondegenerate (.mk (δ u))) hs fun x y =>
      (hσ _ δ hδ u x y _ _ (hL u x) (hL u y)).trans (hw _ δ hδ u x y _ _ (hL u x) (hL u y))
  have : DiscreteTopology (SymplecticQuotient μ S) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin n)) (SymplecticQuotient μ S)
  exact PreconnectedSpace.constant inferInstance ((hplot _ _).2 (isPlot_mk hγ)).continuous

/-- The manifold of classes beneath the descended Chern–Simons line bundle is a symplectic quotient:
the one over the flat connections whose lines descend. -/
theorem isSymplecticManifold_of_isPrequantumQuotient [FiniteDimensional ℝ E]
    [IsTopologicalGroup G] {EG BG : Type}
    [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
    {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam} {n : ℕ}
    [TopologicalSpace (StarModuli D P)] [T2Space (StarModuli D P)]
    [SecondCountableTopology (StarModuli D P)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
    [IsManifold (𝓡 n) ∞ (StarModuli D P)]
    {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    {B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P)}
    {Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
        B.Line (StarModuli.mk D P A)}
    {ωbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsPrequantumQuotient D P dπ B Φ ωbar) (hw : IsAtiyahBottForm P D.form w)
    (hμ : IsCurvatureMomentMap P D.form μ) (hnd : IsNondegenerateForm D.form) :
    IsSymplecticManifold w μ (flatStar D P) := by
  obtain ⟨⟨hmk, hsec, hdπ, -⟩, -, -, -, -, ⟨hs, hc, ⟨w', hw', hpull⟩, hn⟩, -⟩ := h
  obtain rfl : w' = w := LinearMap.ext₂ fun a b => by
    obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
    obtain ⟨β, -, hβ, hy⟩ := hw a b
    obtain ⟨β', -, hβ', hy'⟩ := hw' a b
    obtain rfl : β' = β := surfaceForm_ext fun q u v => (hβ' q u v).trans (hβ q u v).symm
    exact (hy' y).trans (hy y).symm
  let _ : TopologicalSpace (P.GaugeClasses (flatStar D P)) := ‹TopologicalSpace (StarModuli D P)›
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses (flatStar D P)) :=
    ‹ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)›
  have : IsManifold (𝓡 n) ∞ (P.GaugeClasses (flatStar D P)) :=
    ‹IsManifold (𝓡 n) ∞ (StarModuli D P)›
  have : T2Space (P.GaugeClasses (flatStar D P)) := ‹T2Space (StarModuli D P)›
  have : SecondCountableTopology (P.GaugeClasses (flatStar D P)) :=
    ‹SecondCountableTopology (StarModuli D P)›
  refine isSymplecticManifold_of_representatives (T := flatStar D P)
    (Set.ext fun A => ⟨fun hA => ⟨hA, (hμ.eq_zero_iff hnd A).2 hA.1⟩, fun hA => hA.1⟩) hsec
    (fun k γ hγ => hmk _ γ hγ) ⟨hs, hc, hn hnd⟩ fun k γ hγ v x y a b ha hb => ?_
  have hflat := fun {x a} (ha : P.HasVariation (fun v => (γ v).1) v x a) =>
    FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ (fun v => (γ v).2.1) ha
  refine Eq.trans ?_ (hpull (γ v) a b (hflat ha) (hflat hb))
  exact congrArg₂ (fun x y => ωbar (StarModuli.mk D P (γ v)) ![x, y])
    (StarModuli.mfderiv_mk hdπ hγ (hmk _ γ hγ) ha) (StarModuli.mfderiv_mk hdπ hγ (hmk _ γ hγ) hb)

end Quotient

section Units

open Manifold (FlatTorus)
open ChernSimons.UnitsTorus ChernSimons.UnitsGauge
open scoped Quaternion

attribute [local instance] PrincipalBundle.rightMulAction

/-- On the product of the torus with the units of `R` the infinitesimal gauge transformations are
the sections `g⁻¹ f g` of the smooth functions `f` with values in `R`. -/
theorem mem_infinitesimalGauge_iff {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] (ζ : (torusUnits R).bundle.E → GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    ζ ∈ infinitesimalGauge (torusUnits R) ↔
      ∃ f : FlatTorus 2 → R, ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ f ∧ ζ = conjSection f := by
  refine ⟨fun h => ⟨fun x => @id R (ζ ((x, 1) : (product R).E)), h.1.comp
    (contMDiff_id.prodMk contMDiff_const), funext fun q => ?_⟩, ?_⟩
  · have e := h.2 q.2 ((q.1, 1) : (product R).E)
    rw [show op q.2 • ((q.1, 1) : (product R).E) = q from Prod.ext rfl (one_mul q.2)] at e
    refine (e.trans (LieGroup.adjoint_units_apply q.2⁻¹ (ζ ((q.1, 1) : (product R).E)))).trans ?_
    exact congrArg (fun g : Rˣ => ((q.2⁻¹ : Rˣ) : R) *
      @id R (ζ ((q.1, 1) : (product R).E)) * (g : R)) (inv_inv q.2)
  · rintro ⟨f, hf, rfl⟩
    exact ⟨contMDiff_conjSection hf, conjSection_smul f⟩

/-- On the product of the torus with the real units the coordinate of the fibre is not an
infinitesimal gauge transformation. -/
theorem coordinate_notMem :
    (fun q => (q.2 : ℝ)) ∉ infinitesimalGauge (torusUnits ℝ) := fun h => by
  have e := (h.2 (Units.mk0 2 two_ne_zero) ((FlatTorus.proj 0, 1) : (product ℝ).E)).trans
    (LieGroup.adjoint_units_apply (R := ℝ) _ _)
  change ((1 * Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) : ℝ) =
    (((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹ : ℝˣ) : ℝ) * ((1 : ℝˣ) : ℝ) *
      ((((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹)⁻¹ : ℝˣ) : ℝ) at e
  norm_num at e

/-- For the quaternions the section `g⁻¹ k g` is one. -/
theorem conjSection_unitK_mem :
    conjSection (fun _ => unitK) ∈ infinitesimalGauge (torusUnits ℍ[ℝ]) :=
  (mem_infinitesimalGauge_iff _).2 ⟨_, contMDiff_const, rfl⟩

/-- For the trace form the function `2 ∫ ⟨Ω(A) ∧ ζ⟩` is `-4` at the connection `i dx + j dy` and the
section `g⁻¹ k g`. -/
theorem curvatureMomentMap_value
    {μ : (torusUnits ℍ[ℝ]).Connection → infinitesimalGauge (torusUnits ℍ[ℝ]) →ₗ[ℝ] ℝ}
    (h : IsCurvatureMomentMap (torusUnits ℍ[ℝ]) traceForm μ)
    {ζ : infinitesimalGauge (torusUnits ℍ[ℝ])} (hζ : ζ.1 = conjSection fun _ => unitK) :
    μ (constant frame) ζ = -4 := by
  obtain ⟨β, -, hβ, hy⟩ := h (constant frame) ζ
  rw [hy CircleTorus.squareCycle, chainIntegral_curvaturePairing (ζ := ζ.1)
    (fun z => by rw [hζ]; exact conjSection_oneSection unitK z) hβ]
  norm_num

/-- It is a moment map for the form `-2 ∫ ⟨a ∧ b⟩` and for no other multiple of it. -/
theorem isMomentMap_smul_iff
    {w : (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm (torusUnits ℍ[ℝ]) traceForm w)
    {μ : (torusUnits ℍ[ℝ]).Connection → infinitesimalGauge (torusUnits ℍ[ℝ]) →ₗ[ℝ] ℝ}
    (hμ : IsCurvatureMomentMap (torusUnits ℍ[ℝ]) traceForm μ) (r : ℝ) :
    IsMomentMap (r • w) μ ↔ r = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]; exact hμ.isMomentMap hw⟩
  obtain ⟨γ, δ, c, d, hγ, hc, hδ, hd, h0, hcd⟩ := exists_turned hw
  have hΦ : IsGaugePath _ ⟨_, conjSection_unitK_mem⟩ turnPath γ :=
    ⟨hasVelocity_turnPath.contMDiff, hasVelocity_turnPath.zero_apply,
      hasVelocity_turnPath.mfderiv_eq, hγ⟩
  have e : r * w c d = w c d := (h.1 _ _ γ δ c d hΦ hc hδ hd h0).unique
    ((hμ.isMomentMap hw).1 _ _ γ δ c d hΦ hc hδ hd h0)
  rw [hcd] at e
  linarith

/-- The function `Re (ζ(0, 1) k)` does not depend on the connection, but it is no moment map for the
form zero, because it is not invariant. -/
theorem not_isMomentMap_pointValue :
    ¬ IsMomentMap 0 (fun _ => pointValue (infinitesimalGauge (torusUnits ℍ[ℝ]))) := fun h => by
  obtain ⟨A, hA⟩ := SurfaceBundle.exists_isPullback turnGauge (zero ℍ[ℝ])
  have hm : conjSection (fun _ => -unitK) ∈ infinitesimalGauge (torusUnits ℍ[ℝ]) :=
    (mem_infinitesimalGauge_iff _).2 ⟨_, contMDiff_const, rfl⟩
  have e := h.2 _ A (zero ℍ[ℝ]) ⟨_, hm⟩ ⟨_, conjSection_unitK_mem⟩ hA conjSection_turnGauge
  rw [pointValue_eq rfl, pointValue_eq rfl] at e
  simp [Quaternion.re_mul] at e
  norm_num at e

/-- On the product of the torus with the real units the lift of the gauge action to the trivial line
by the character `exp (2πi s log |u(0)|)` induces `s ζ(0)` and no other multiple of `ζ(0)`. -/
theorem isInducedMomentMap_character_iff (s r : ℝ) :
    IsInducedMomentMap (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1)
      SurfaceBundle.IsCurvewiseSmooth (SurfaceBundle.IsPhaseTransport fun _ => 0)
      (IsCharacterLift s) (fun _ => r • unitValue (infinitesimalGauge (torusUnits ℝ))) ↔ r = s := by
  have key : ∀ {ζ : infinitesimalGauge (torusUnits ℝ)} {Φ : ℝ → (torusUnits ℝ).Gauge}
      {γ : ℝ → (torusUnits ℝ).Connection}, IsGaugePath (torusUnits ℝ) ζ Φ γ →
      HasDerivAt (fun t => character s (Φ t))
        (2 * Real.pi * Complex.I * ((s * unitValue _ ζ : ℝ) : ℂ)) 0 := fun h =>
    hasDerivAt_character s ⟨h.1, h.2.1, h.2.2.1⟩
  have hT : ∀ {ζ : infinitesimalGauge (torusUnits ℝ)} {Φ : ℝ → (torusUnits ℝ).Gauge}
      {γ : ℝ → (torusUnits ℝ).Connection}, IsGaugePath (torusUnits ℝ) ζ Φ γ → ∀ (t : ℝ) T,
        SurfaceBundle.IsPhaseTransport (fun _ => 0) γ 0 t T ↔ T = LinearMap.id := fun h t T =>
    isPhaseTransport_zero_iff (isSmoothFamily_gaugePath h.1 h.2.2.2) 0 t T
  constructor
  · intro h
    have hm : conjSection (fun _ => (1 : ℝ)) ∈ infinitesimalGauge (torusUnits ℝ) :=
      (mem_infinitesimalGauge_iff _).2 ⟨_, contMDiff_const, rfl⟩
    obtain ⟨γ, -, hγ⟩ := exists_pullbackPath hasVelocity_expPath.zero_apply (zero ℝ)
    have hΦ : IsGaugePath (torusUnits ℝ) ⟨_, hm⟩ expPath γ :=
      ⟨hasVelocity_expPath.contMDiff, hasVelocity_expPath.zero_apply,
        hasVelocity_expPath.mfderiv_eq, hγ⟩
    obtain ⟨c, hc, hd⟩ := h.2 _ _ _ hΦ (fun t => character s (expPath t) • LinearMap.id)
      (fun _ => LinearMap.id) (fun _ => rfl) fun t => (hT hΦ t _).2 rfl
    obtain rfl : c = fun t => character s (expPath t) := funext fun t => by
      simpa using (LinearMap.congr_fun (hc t) (1 : ℂ)).symm
    have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have e : r * unitValue _ ⟨_, hm⟩ = s * unitValue _ ⟨_, hm⟩ := by
      exact_mod_cast mul_left_cancel₀ hπ (hd.unique (key hΦ))
    have h1 : unitValue _ ⟨_, hm⟩ = 1 := conjSection_oneSection (1 : ℝ) 0
    rwa [h1, mul_one, mul_one] at e
  · rintro rfl
    refine ⟨isInvariantLift_character r, fun ζ Φ γ hΦ Ψ T hΨ hT' => ⟨fun t => character r (Φ t),
      fun t => ?_, key hΦ⟩⟩
    rw [hΨ t, (hT hΦ t _).1 (hT' t)]

/-- The multiplication by two does not preserve the metric, so it induces no moment map. -/
theorem not_isInducedMomentMap_two : ¬ IsInducedMomentMap (torusUnits ℝ) (fun _ => ℂ)
    (fun _ => Metric.sphere 0 1) SurfaceBundle.IsCurvewiseSmooth
    (SurfaceBundle.IsPhaseTransport fun _ => 0) (fun _ _ _ Ψ => Ψ = (2 : ℂ) • LinearMap.id) 0 :=
  fun h => by
  obtain ⟨φ, A, hφ, -⟩ := exists_varying_pullback
  obtain ⟨Ψ, rfl, -, -, hu⟩ := h.1.2.2.1 φ _ _ hφ
  have e : (2 : ℂ) • (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
    hu (show (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 by simp)
  simp at e

/-- With the units of the quaternions the gauge group does not act freely over all connections. -/
theorem not_actsFreelyOn_univ : ¬ ActsFreelyOn (torusUnits ℍ[ℝ]) univ := fun h => by
  obtain ⟨φ, hφ, hn⟩ := exists_noncentral_fixing
  exact hn ((h.2 _ (mem_univ _) φ).1 hφ)

/-- With the real units the set without the product connection is not invariant. -/
theorem not_actsFreelyOn_ne_zero :
    ¬ ActsFreelyOn (torusUnits ℝ) {A | (torusUnits ℝ).HasSmallestStabiliser A ∧ A ≠ zero ℝ} :=
  fun h => by
  obtain ⟨φ, A, hφ, hne⟩ := exists_varying_pullback
  exact (h.1 _ _ _ hφ.symm ⟨hasSmallestStabiliser_of_isPullback hφ isPullback_zero_iff, hne⟩).2 rfl

end Units

section Torus

open ChernSimons.CircleTorus FurtherTheory.ChernSimons.TorusModuli
open Manifold (FlatTorus)

attribute [local instance] torusAction

/-- For the circle bundle on the torus the gauge group acts freely over all connections. -/
theorem actsFreelyOn_torusBundle : ActsFreelyOn torusBundle univ :=
  ⟨fun _ _ _ _ _ => mem_univ _, fun A _ => hasSmallestStabiliser A⟩

/-- It acts freely over the flat connections. -/
theorem actsFreelyOn_flat : ActsFreelyOn torusBundle
    {A | A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth} :=
  ⟨fun _ _ _ h hA => h.mem_flatConnections hA, fun A _ => hasSmallestStabiliser A⟩

variable {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
  {μ : torusBundle.Connection → infinitesimalGauge torusBundle →ₗ[ℝ] ℝ}
  (hw : IsAtiyahBottForm torusBundle CircleLevel.levelForm w)
  (hμ : IsCurvatureMomentMap torusBundle CircleLevel.levelForm μ)

include hw hμ

/-- Example. At the square of the first Chern class of the circle the symplectic quotient over the
connections on the torus is a symplectic manifold, and so is the one over the flat connections. -/
theorem isSymplecticManifold_torus : IsSymplecticManifold w μ univ ∧ IsSymplecticManifold w μ
    {A | A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth} := by
  have h := fun S hS => hμ.isSymplecticManifold CircleLevel.isUniversalPrincipalBundle_circle
    isNondegenerateForm_levelForm hw (S := S) hS
  refine ⟨h _ actsFreelyOn_torusBundle fun _ _ _ _ _ => isOpen_univ,
    h _ actsFreelyOn_flat fun k γ _ h0 _ => ?_⟩
  convert isOpen_univ
  exact eq_univ_of_forall fun v => (hμ.eq_zero_iff isNondegenerateForm_levelForm _).1 (h0 v)

/-- It is the two-torus of periods, and its form is `-2 dp₀ ∧ dp₁`. -/
theorem exists_torusCover {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (SymplecticQuotient μ univ)]
    [IsManifold (𝓡 n) ∞ (SymplecticQuotient μ univ)]
    (hplot : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → SymplecticQuotient μ univ),
      ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p)
    {β : (m : SymplecticQuotient μ univ) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : SymplecticQuotient.IsInducedForm w β) :
    ∃ f : Plane → SymplecticQuotient μ univ, (∀ p, ∃ h, f p = .mk ⟨model p, h⟩) ∧
      ContMDiff (𝓡 2) (𝓡 n) ∞ f ∧ Function.Surjective f ∧
      (∀ p p', f p = f p' ↔ Manifold.FlatTorus.proj p = Manifold.FlatTorus.proj p') ∧
      ∀ p, Function.Bijective (mfderiv (𝓡 2) (𝓡 n) f p) ∧ ∀ x y : Plane,
        β (f p) ![mfderiv (𝓡 2) (𝓡 n) f p x, mfderiv (𝓡 2) (𝓡 n) f p y] =
          -2 * (x 0 * y 1 - x 1 * y 0) := by
  have hz : ∀ A, μ A = 0 ↔
      A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth :=
    hμ.eq_zero_iff isNondegenerateForm_levelForm
  let γ (p : Plane) : {A ∈ (univ : Set torusBundle.Connection) | μ A = 0} :=
    ⟨model p, mem_univ _, (hz _).2 (model_mem_flatConnections p)⟩
  have hγ : torusBundle.IsSmoothFamily fun p => (γ p).1 := isSmoothFamily_model
  let f (p : Plane) : SymplecticQuotient μ univ := .mk (γ p)
  have hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f := (hplot 2 f).2 (isPlot_mk hγ)
  have hform : ∀ p x y : Plane, β (f p)
      ![mfderiv (𝓡 2) (𝓡 n) f p x, mfderiv (𝓡 2) (𝓡 n) f p y] = -2 * (x 0 * y 1 - x 1 * y 0) :=
    fun p x y => (hβ 2 γ hγ p x y _ _ (hasVariation_model p x)
      (hasVariation_model p y)).trans (atiyahBottForm_model hw x y)
  have hpt : ∀ (A : {A ∈ (univ : Set torusBundle.Connection) | μ A = 0}) p, .mk A = f p ↔
        Manifold.FlatTorus.proj (periods A.1) = Manifold.FlatTorus.proj p := fun A p => by
    refine (mk_eq_iff A (γ p)).trans ⟨fun ⟨φ, hφ⟩ => ?_, fun h => ?_⟩
    · have h := proj_periods_of_isPullback hφ
      rw [show periods (γ p).1 = p from periods_model p] at h
      exact h.symm
    · exact exists_isPullback (model_mem_flatConnections p) ((hz _).1 A.2.2)
        ((congrArg _ (periods_model p)).trans h.symm)
  refine ⟨f, fun p => ⟨_, rfl⟩, hf, ?_, fun p p' => ?_, fun p => ⟨⟨?_, ?_⟩, hform p⟩⟩
  · rintro ⟨A⟩
    exact ⟨periods A.1, ((hpt A _).2 rfl).symm⟩
  · rw [hpt, show periods (γ p).1 = p from periods_model p]
  · refine (injective_iff_map_eq_zero (mfderiv (𝓡 2) (𝓡 n) f p)).2 fun (x : Plane) hx => ?_
    let C : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ := β (f p)
    have h0 := hform p x (axis 1)
    have h1 := hform p (axis 0) x
    rw [hx] at h0 h1
    have e0 : (0 : ℝ) = -2 * (x 0 * axis 1 1 - x 1 * axis 1 0) :=
      (C.map_coord_zero 0 rfl).symm.trans h0
    have e1 : (0 : ℝ) = -2 * (axis 0 0 * x 1 - axis 0 1 * x 0) :=
      (C.map_coord_zero 1 rfl).symm.trans h1
    have h0' : x 0 = 0 := by simpa [axis] using e0
    have h1' : x 1 = 0 := by simpa [axis] using e1
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h0'
    · exact h1'
  · intro t
    obtain ⟨δ, v, hδ, hm, hs⟩ := SymplecticQuotient.exists_tangentFamily hplot (f p)
    obtain ⟨x, rfl⟩ := hs t
    -- the periods of the family, moved by a lattice vector so that they pass through `p`
    have hl : Manifold.FlatTorus.proj (p - periods (δ v).1) = 0 := by
      have h := (hpt (δ v) p).1 hm
      rw [show p = periods (δ v).1 + (p - periods (δ v).1) by abel,
        Manifold.FlatTorus.proj_add] at h
      exact (add_eq_left.1 h.symm)
    let g (v' : EuclideanSpace ℝ (Fin n)) : Plane := periods (δ v').1 + (p - periods (δ v).1)
    have hg : ContDiff ℝ ∞ g := (contDiff_periods hδ).add contDiff_const
    have hgv : g v = p := add_sub_cancel _ _
    have e : (fun v => SymplecticQuotient.mk (δ v)) = f ∘ g := funext fun v' =>
      (hpt (δ v') (g v')).2 (by rw [Manifold.FlatTorus.proj_add, hl, add_zero])
    have h := mfderiv_comp_apply_of_eq (I := 𝓡 n) (I' := 𝓡 2) (I'' := 𝓡 n) (g := f) (f := g) v
      (hf.mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (by simp)) hgv x
    rw [← e] at h
    exact ⟨_, h.symm⟩

/-- For the sum of `-2 ∫ ⟨a ∧ b⟩` with twice the area form of the periods, which vanishes on flat
connections, it is no symplectic manifold, although `μ` is a moment map for this sum too. -/
theorem not_isSymplecticManifold_degenerate : IsMomentMap (w + periodForm) μ ∧
    ¬ IsSymplecticManifold (w + periodForm) μ univ := by
  have hz := hμ.eq_zero_iff isNondegenerateForm_levelForm
  refine ⟨⟨fun ζ Φ γ δ c d hΦ hc hδ hd h0 => ?_, (hμ.isMomentMap hw).2⟩, fun h => ?_⟩
  · refine ((hμ.isMomentMap hw).1 ζ Φ γ δ c d hΦ hc hδ hd h0).congr_deriv ?_
    exact ((congrArg (w c d + ·) (periodForm_of_isExactVariation
      ((isExactVariation_iff _ _).2 ⟨ζ, hΦ.variation_eq hc⟩) d)).trans (add_zero _)).symm
  have e := mk_eq_of_isSymplecticManifold h (fun k γ hγ v x y a b ha hb =>
    add_periodForm_of_closed hw
      (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ
        (fun v => (hz _).1 (γ v).2.2) ha)
      (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ
        (fun v => (hz _).1 (γ v).2.2) hb))
    (γ := fun p => ⟨model p, mem_univ _, (hz _).2 (model_mem_flatConnections p)⟩)
    isSmoothFamily_model 0 ((1 / 2 : ℝ) • axis 0)
  obtain ⟨φ, hφ⟩ := (symplecticQuotient_mk_eq_iff _ _).1 e
  exact not_isPullback_half φ hφ

/-- Nor is it one over the connections with an integral second period, although the gauge group acts
freely over them: their flat connections are not open among all flat connections. -/
theorem not_isSymplecticManifold_line :
    ActsFreelyOn torusBundle {A | ∃ n : ℤ, periods A 1 = n} ∧
      ¬ IsSymplecticManifold w μ {A | ∃ n : ℤ, periods A 1 = n} := by
  have hz := hμ.eq_zero_iff isNondegenerateForm_levelForm
  refine ⟨⟨fun φ A' A hφ ⟨n, hn⟩ => ?_, fun A _ => hasSmallestStabiliser A⟩, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 (proj_periods_of_isPullback hφ) 1
    exact ⟨n - m, by push_cast; rw [← hn, ← hm]; ring⟩
  have e := mk_eq_of_isSymplecticManifold h (fun k γ hγ v x y a b ha hb => by
    have hp := varPeriods_one_eq_zero hγ (fun v => (γ v).2.1) ha
    have hp' := varPeriods_one_eq_zero hγ (fun v => (γ v).2.1) hb
    have h0 := add_periodForm_of_closed hw
      (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ
        (fun v => (hz _).1 (γ v).2.2) ha)
      (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ
        (fun v => (hz _).1 (γ v).2.2) hb)
    have h1 : periodForm a b = 0 := by
      show 2 * (varPeriods a 0 * varPeriods b 1 - varPeriods a 1 * varPeriods b 0) = 0
      rw [hp, hp']
      ring
    exact (add_zero _).symm.trans ((congrArg (w a b + ·) h1.symm).trans h0))
    (k := 1) (γ := fun p => ⟨model (p 0 • axis 0),
      ⟨0, by rw [periods_model]; simp [axis]⟩, (hz _).2 (model_mem_flatConnections _)⟩)
    (isSmoothFamily_model.comp
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.smul
        contDiff_const)) 0 (EuclideanSpace.single 0 (1 / 2))
  obtain ⟨φ, hφ⟩ := (symplecticQuotient_mk_eq_iff _ _).1 e
  refine not_isPullback_half φ ?_
  simpa using hφ

end Torus

end

end FurtherTheorems.ChernSimonsMomentMap.Sanity
