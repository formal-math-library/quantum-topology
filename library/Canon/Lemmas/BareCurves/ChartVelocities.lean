/-
The curves of a chart move freely at finitely many points if the linearised equation has enough
solutions.
-/
import Canon.Lemmas.BareCurves.FamilyVelocities
import Canon.Lemmas.BareCurves.MapFamily.Reparametrise
import Canon.Lemmas.BareCurves.MapFamily.Variation
import Canon.Lemmas.BareCurves.Position.OpenVelocities

/-!
# Velocities of the curves of a chart

The velocities of the curves of a chart are, up to vector fields of the surfaces, the solutions of
the linearised equation for changes of the parameters and of the complex structure of the surface.
So the curves move freely at finitely many points if the solutions have all jets there, and then the
curves nearby do so too.

## Main definition

* `BareCurves.MovesFreely`: the linearised equation has enough solutions at given points.

## Main results

* `BareCurves.HasJets.movesFreely`: all jets are enough.
* `BareCurves.IsChart.hasVelocities_iff`: **the curves of a chart** move freely where the linearised
  equation has enough solutions.
* `BareCurves.IsChart.eventually_hasVelocities_of_movesFreely`: the curves nearby move freely, too.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {T : Type}
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The derivatives of a diffeomorphism and of its inverse cancel. -/
theorem surfaceDeriv_surfaceDeriv_symm (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (p : S)
    (b : EuclideanSpace ℝ (Fin 2)) : surfaceDeriv e p (surfaceDeriv e.symm (e p) b) = b := by
  have h : (surfaceDeriv e (e.symm (e p))).comp (surfaceDeriv e.symm (e p)) = .id ℝ _ :=
    surfaceDeriv_symm_comp e.symm (e p)
  rw [e.symm_apply_apply] at h
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => L b) h

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Diffeomorphisms carry tangent vectors of the boundary to tangent vectors of the boundary. -/
theorem surfaceDeriv_apply_zero [IsManifold (𝓡∂ 2) ∞ T] (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    surfaceDeriv e p v 0 = 0 := by
  have h1 (v : EuclideanSpace ℝ (Fin 2)) (hv : v 0 = 0) : 0 ≤ surfaceDeriv e p v 0 := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) T :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) T)
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := T) (e.mdifferentiable (by simp) p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp) ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hv.ge
  have h2 := h1 (-v) (by simp [hv])
  rw [map_neg] at h2
  exact (neg_nonneg.1 h2).antisymm (h1 v hv)

/-- Complex structures of a surface that depend smoothly on a parameter change smoothly. -/
theorem contMDiff_fderiv_surface {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {O : Set V} {z : V}
    (hO : O ∈ 𝓝 z) (hj : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : V × TangentBundle (𝓡∂ 2) S =>
        (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) (O ×ˢ univ)) :
    (∀ p b, DifferentiableAt ℝ (fun z => j z p b) z) ∧
      ∀ a, ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ fun b : TangentBundle (𝓡∂ 2) S =>
        (⟨b.1, fderiv ℝ (fun z => j z b.1 b.2) z a⟩ : TangentBundle (𝓡∂ 2) S) := by
  let g (b₀ b : TangentBundle (𝓡∂ 2) S) (z : V) : EuclideanSpace ℝ (Fin 2) :=
    tangentCoordChange (𝓡∂ 2) b.1 b₀.1 b.1 (j z b.1 b.2)
  have h1 (b₀) : ContMDiffAt ((𝓡∂ 2).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x : TangentBundle (𝓡∂ 2) S × V => g b₀ x.1 x.2) (b₀, z) :=
    (Bundle.contMDiffAt_totalSpace.1 (hj.contMDiffAt (x := (z, b₀))
      (prod_mem_nhds hO univ_mem))).2.comp (b₀, z) (f := Prod.swap)
        (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have h2 (p b) : DifferentiableAt ℝ (fun z => j z p b) z := by
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (g ⟨p, b⟩ ⟨p, b⟩) z :=
      (h1 ⟨p, b⟩).comp z (f := fun z => ((⟨p, b⟩ : TangentBundle (𝓡∂ 2) S), z))
        (contMDiffAt_const.prodMk contMDiffAt_id)
    refine (h3.contDiffAt.differentiableAt (by simp)).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
    exact (tangentCoordChange_self (mem_extChartAt_source p)).symm
  refine ⟨h2, fun a b₀ => Bundle.contMDiffAt_totalSpace.2 ⟨(Bundle.contMDiff_proj _) b₀, ?_⟩⟩
  have h3 := (contMDiffAt_mfderiv_family (v := (b₀, (⟨z, a⟩ : TangentBundle 𝓘(ℝ, V) V)))
    (h1 b₀)).comp b₀ (f := fun b => (b, (⟨z, a⟩ : TangentBundle 𝓘(ℝ, V) V)))
      (contMDiffAt_id.prodMk contMDiffAt_const)
  refine h3.congr_of_eventuallyEq (.of_forall fun b => ?_)
  have h4 := (tangentCoordChange (𝓡∂ 2) b.1 b₀.1 b.1).hasFDerivAt.comp z (h2 b.1 b.2).hasFDerivAt
  exact (congrArg (fun L : V →L[ℝ] EuclideanSpace ℝ (Fin 2) => L a) h4.hasMFDerivAt.mfderiv).symm

end Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Fields

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T]

/-- The fields `ν` and `ξ` along the map `u` agree at the points of `Q`, also with their derivatives
in the directions `k`, up to a vector field `η` of the surface. -/
def AgreesAt (u : S → X) (ν ξ : S → E) (k : S → EuclideanSpace ℝ (Fin 2)) (Q : Set S) : Prop :=
  ∃ η : S → EuclideanSpace ℝ (Fin 2),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun p => (⟨p, η p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
    (∀ p ∈ (𝓡∂ 2).boundary S, η p 0 = 0) ∧
    let ξ' (p : S) : E := ν p + curveDeriv u p (η p)
    ∀ p ∈ Q, ξ' p = ξ p ∧ alongDeriv u ξ' p (k p) = alongDeriv u ξ p (k p)

/-- **The curve `u` moves freely** at the points of `Q`: all fields along `u` agree there with
solutions of the linearised equation for changes `c` of the parameters and `β` of the complex
structure of the surface. -/
def MovesFreely (i : M → X) (J' : P → S → EndoField E X) (e : P) (u : S → X) (Q : Set S) : Prop :=
  ∀ ξ ∈ bundleSections i u fun _ => .id ℝ E, ∀ k : S → EuclideanSpace ℝ (Fin 2),
    (∀ p ∈ (𝓡∂ 2).boundary S, k p 0 = 0) → ∃ c, ∃ ζ ∈ bundleSections i u fun _ => .id ℝ E,
      (∃ β : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
          (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) S)) ∧
        ∀ p b, sheetEquation J' e u c ζ p b = curveDeriv u p (β p b)) ∧ AgreesAt u ζ ξ k Q

section Comp

variable {u : T → X} {ν ξ : T → E} {k : S → EuclideanSpace ℝ (Fin 2)}
  {k' : T → EuclideanSpace ℝ (Fin 2)} {Q : Set S}

/-- Fields that agree, in another parametrisation. -/
private theorem AgreesAt.comp (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (h : AgreesAt u ν ξ k' (e '' Q))
    (hk : ∀ p ∈ Q, k' (e p) = surfaceDeriv e p (k p)) :
    AgreesAt (u ∘ e) (ν ∘ e) (ξ ∘ e) k Q := by
  obtain ⟨η, hη, hηb, h⟩ := h
  refine ⟨fun p => surfaceDeriv e.symm (e p) (η (e p)), ?_, fun p hp => ?_, ?_⟩
  · refine ((e.symm.contMDiff.contMDiff_tangentMap le_rfl).comp (hη.comp e.contMDiff)).congr
      fun p => ?_
    exact congrArg (fun q : S => (⟨q, surfaceDeriv e.symm (e p) (η (e p))⟩ :
      TangentBundle (𝓡∂ 2) S)) (e.symm_apply_apply p).symm
  · have h1 := (BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp
    exact surfaceDeriv_apply_zero e.symm h1 (hηb _ h1)
  have h1 : (fun p => (ν ∘ e) p + curveDeriv (u ∘ e) p (surfaceDeriv e.symm (e p) (η (e p)))) =
      (fun q => ν q + curveDeriv u q (η q)) ∘ e := funext fun p => by
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, surfaceDeriv_surfaceDeriv_symm]
    rfl
  intro ξ' p hp
  obtain ⟨h2, h3⟩ := h _ (mem_image_of_mem _ hp)
  have h4 (ζ : T → E) : alongDeriv (u ∘ e) (ζ ∘ e) p (k p) = alongDeriv u ζ (e p) (k' (e p)) := by
    rw [hk p hp]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (k p))
      (mfderiv_comp_diffeomorph e
        (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u (e p)) (u q) (ζ q)) p)
  rw [show ξ' = _ from h1, h4, h4]
  exact ⟨h2, h3⟩

/-- Fields that agree in another parametrisation agree. -/
private theorem AgreesAt.of_comp (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T)
    (h : AgreesAt (u ∘ e) (ν ∘ e) (ξ ∘ e) k Q)
    (hk : ∀ p ∈ Q, k p = surfaceDeriv e.symm (e p) (k' (e p))) : AgreesAt u ν ξ k' (e '' Q) := by
  have h1 {Y : Type} (f : T → Y) : (f ∘ e) ∘ e.symm = f := funext fun q => by simp
  have h2 := AgreesAt.comp e.symm (u := u ∘ e) (ν := ν ∘ e) (ξ := ξ ∘ e) (k' := k) (k := k')
    (Q := e '' Q) (by simpa [image_image] using h) (by simpa using hk)
  rwa [h1, h1, h1] at h2

/-- Fields that differ by a vector field of the surface agree with the same fields. -/
private theorem AgreesAt.congr {ν' : T → E} {Q : Set T} (h : AgreesAt u ν ξ k' Q)
    {η : T → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun p => (⟨p, η p⟩ : TangentBundle (𝓡∂ 2) T))
    (hηb : ∀ p ∈ (𝓡∂ 2).boundary T, η p 0 = 0) (h' : ∀ p, ν p = ν' p + curveDeriv u p (η p)) :
    AgreesAt u ν' ξ k' Q := by
  obtain ⟨η', hη', hηb', h⟩ := h
  refine ⟨η + η', hη.add_section hη', fun p hp => by simp [hηb p hp, hηb' p hp], ?_⟩
  convert h using 5 <;> simp [h', add_assoc]

/-- Fields with boundary condition in another parametrisation. -/
theorem comp_mem_bundleSections_iff {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} :
    ξ ∘ e ∈ bundleSections i (u ∘ e) (fun _ => .id ℝ E) ↔
      ξ ∈ bundleSections i u fun _ => .id ℝ E := by
  refine and_congr isSmoothAlong_comp_iff (and_congr (by simp) ?_)
  rw [e.surjective.forall]
  exact forall_congr' fun p =>
    imp_congr_left (BorderedRiemannSurface.apply_mem_boundary_iff e p).symm

/-- Curves that move freely, in another parametrisation. -/
theorem MovesFreely.of_comp {J' : P → T → EndoField E X} {ε : P} {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
    (he : IsBiholomorphism e) (h : MovesFreely i (fun ε p => J' ε (e p)) ε (u ∘ e) Q) :
    MovesFreely i J' ε u (e '' Q) := by
  intro ξ hξ k hk
  have hb (p : S) := BorderedRiemannSurface.apply_mem_boundary_iff e p
  obtain ⟨c, ζ, hζ, ⟨β, hβ, h1⟩, h2⟩ := h (ξ ∘ e) (comp_mem_bundleSections_iff.2 hξ)
    (fun p => surfaceDeriv e.symm (e p) (k (e p))) fun p hp =>
      surfaceDeriv_apply_zero e.symm ((hb p).2 hp) (hk _ ((hb p).2 hp))
  obtain ⟨ζ, rfl⟩ : ∃ ζ' : T → E, ζ = ζ' ∘ e := ⟨ζ ∘ e.symm, funext fun p => by simp⟩
  refine ⟨c, ζ, comp_mem_bundleSections_iff.1 hζ, ⟨fun q => (surfaceDeriv e (e.symm q)).comp
    ((β (e.symm q)).comp (surfaceDeriv e.symm q)), ?_, fun q b => ?_⟩,
      h2.of_comp e fun _ _ => rfl⟩
  · refine ((e.contMDiff.contMDiff_tangentMap le_rfl).comp (hβ.comp
      (e.symm.contMDiff.contMDiff_tangentMap le_rfl))).congr fun b => ?_
    exact congrArg (fun x : T => (⟨x, surfaceDeriv e (e.symm b.1) (β (e.symm b.1)
      (surfaceDeriv e.symm b.1 b.2))⟩ : TangentBundle (𝓡∂ 2) T)) (e.apply_symm_apply b.1).symm
  · obtain ⟨p, rfl⟩ : ∃ p, e p = q := ⟨e.symm q, e.apply_symm_apply q⟩
    have h3 := h1 p (surfaceDeriv e.symm (e p) b)
    rw [sheetEquation, show ζ ∘ e = fun p => ζ (e p) from rfl] at h3
    simp only [linearisedEquation_comp he, curveDeriv_comp, ContinuousLinearMap.comp_apply,
      surfaceDeriv_turn he, surfaceDeriv_surfaceDeriv_symm] at h3
    simp only [ContinuousLinearMap.comp_apply, e.symm_apply_apply]
    exact h3

end Comp

variable {J' : P → S → EndoField E X} {u : S → X} {Q : Set S}

/-- Curves with all jets move freely. -/
theorem HasJets.movesFreely [T2Space S] {e : P} (h : HasJets i J' e u Q) (hQ : Q.Finite)
    (hJ : ∀ p, IsAlmostComplexStructure (J' e p)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) =
      structureAt (J' e p) (u p) (curveDeriv u p v)) : MovesFreely i J' e u Q := by
  intro ξ hξ k hk
  obtain ⟨ξ', hξ', h1⟩ := exists_field_linearisedEquation_eq_zero hJ hu hh hQ hk hξ
  obtain ⟨c, ζ, hζ, h2, h3⟩ := h ξ' hξ' fun q hq => (h1 q hq).1
  refine ⟨c, ζ, hζ, ⟨0, (Bundle.contMDiff_zeroSection ℝ _).comp (Bundle.contMDiff_proj _),
    fun p b => (h2 p b).trans (map_zero _).symm⟩, 0, Bundle.contMDiff_zeroSection ℝ _,
      fun _ _ => rfl, ?_⟩
  intro ζ' q hq
  have h4 : ζ' = ζ := funext fun p =>
    (congrArg (ζ p + ·) (map_zero (curveDeriv u p))).trans (add_zero _)
  rw [h4, (h3 q hq).1, (h3 q hq).2]
  exact (h1 q hq).2

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The linearised equation for a family with fewer parameters. -/
theorem sheetEquation_comp {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {g : P' → P}
    {e : P'} (hg : DifferentiableAt ℝ g e) (hJ : ∀ p, IsSmoothFamily (fun e => J' e p) (g e))
    (c : P') (ζ : S → E) (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation (fun e => J' (g e)) e u c ζ p b =
      sheetEquation J' (g e) u (fderiv ℝ g e c) ζ p b :=
  congrArg (_ + ·) (congrArg (fun L : P' →L[ℝ] E => L c) (fderiv_comp e
    (((hJ p).differentiableAt_structureAt _).clm_apply (differentiableAt_const _)) hg))

/-- Curves that move freely do so with more parameters. -/
theorem MovesFreely.of_comp_left {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {g : P' → P} {e : P'} (hg : DifferentiableAt ℝ g e)
    (hJ : ∀ p, IsSmoothFamily (fun e => J' e p) (g e))
    (h : MovesFreely i (fun e => J' (g e)) e u Q) : MovesFreely i J' (g e) u Q := by
  intro ξ hξ k hk
  obtain ⟨c, ζ, hζ, ⟨β, hβ, h1⟩, h2⟩ := h ξ hξ k hk
  exact ⟨fderiv ℝ g e c, ζ, hζ, ⟨β, hβ, fun p b => (sheetEquation_comp hg hJ _ _ _ _).symm.trans
    (h1 p b)⟩, h2⟩

end Fields

private theorem mapsTo_comp {L : Set X} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (v : BareMap L)
    (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) :
    MapsTo (fun p => v.toFun (θ p)) ((𝓡∂ 2).boundary S) L := fun p hp =>
  v.mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff θ p).2 hp)

namespace IsChart

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P}
  {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
  (h : IsChart i u J' r y v θ) {z : V} (hz : z ∈ ball 0 r) {Q : Set u.carrier}

include h hz

/-- **The velocities of the curves of a chart** solve the linearised equation. -/
theorem exists_sheetEquation_eq (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (a : V) :
    let ζ := familyVelocity E (fun z p => (v z).toFun (θ z p)) z a ∘ (θ z).symm
    ζ ∈ bundleSections i (v z).toFun (fun _ => .id ℝ E) ∧
      ∃ β : (v z).carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) (v z).carrier =>
          (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) (v z).carrier)) ∧
        ∀ q b, sheetEquation (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun (fderiv ℝ y z a) ζ
          q b = curveDeriv (v z).toFun q (β q b) := by
  intro ζ
  have hO : ball (0 : V) r ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  obtain ⟨w, hw⟩ : ∃ w : V → u.carrier → X, w = fun z p => (v z).toFun (θ z p) := ⟨_, rfl⟩
  have hws : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × u.carrier => w q.1 q.2)
      (ball 0 r ×ˢ univ) := hw ▸ h.contMDiffOn
  have hζ : ζ ∘ θ z = familyVelocity E w z a := funext fun p => by simp [ζ, hw]
  have hν := familyVelocity_mem_bundleSections hO hws hi (fun z _ => hw ▸ mapsTo_comp (v z) (θ z)) a
  have hwz : w z = (v z).toFun ∘ θ z := congrFun hw z
  rw [← hζ, hwz, comp_mem_bundleSections_iff] at hν
  obtain ⟨j, hj, hjθ⟩ := h.exists_surface
  obtain ⟨hjd, hjs⟩ := contMDiff_fderiv_surface hO hj
  have hJ (p) : IsSmoothFamily (fun z => J' (y z) p) z :=
    IsSmoothFamily.comp ((h.isSheetFamily z hz).1 p) hO h.contDiffOn
  let δ (p : u.carrier) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun b := fderiv ℝ (fun z => j z p b) z (-a)
        map_add' b b' := by simp [fderiv_fun_add (hjd p b) (hjd p b')]
        map_smul' r b := by simp [fderiv_fun_const_smul (hjd p b) r] }
  have key (p b) : mapVariation (fun (q : V × V) p => J' (y q.2) p) (fun q => j q.1) (z, z)
      ((v z).toFun ∘ θ z) (a, a) (ζ ∘ θ z) p b = 0 := by
    let W (s : ℝ) (p : u.carrier) : X := w (z + s • a) p
    have hW0 : W 0 = (v z).toFun ∘ θ z := (congrArg w (by simp)).trans hwz
    have h1 := hasDerivAt_mapVariation (Q := V × V) (J' := fun q p => J' (y q.2) p)
      (j := fun q => j q.1) (w := W) (p := p) (q := (z, z)) (v := b) (contMDiffAt_line hO hws a p)
      ((IsSmoothFamily.comp (J' := fun z => J' (y z) p) (g := Prod.snd) (e₀ := (z, z)) (hJ p)
        univ_mem contDiff_snd.contDiffOn).contDiffAt_structureInChart (W 0 p))
      (DifferentiableAt.comp (f := Prod.fst) (g := fun z => j z p b) (z, z) (hjd p b)
        differentiableAt_fst) (a, a)
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, curveDeriv (E := E) (W s) p b + structureAt (J' (y (z + s • a)) p)
        (W s p) (curveDeriv (W s) p (j (z + s • a) p b)) = 0 := by
      have h3 : ∀ᶠ s : ℝ in 𝓝 0, z + s • a ∈ ball (0 : V) r :=
        (by fun_prop : Continuous fun s : ℝ => z + s • a).continuousAt.preimage_mem_nhds
          (by simpa using hO)
      filter_upwards [h3] with s hs
      have h4 : W s = (v (z + s • a)).toFun ∘ θ (z + s • a) := by
        simp only [W, hw]
        rfl
      have h5 := ((h.isSheetFamily _ hs).1 p).isAlmostComplexStructure
      have h6 := (h.isHolomorphic _ hs).curveDeriv_turn (p := θ (z + s • a) p)
        (by simpa using h5.comp_self _) (surfaceDeriv (θ (z + s • a)) p b)
      have h7 : surfaceDeriv (θ (z + s • a)) p (j (z + s • a) p b) = _ := hjθ _ hs p b
      rw [h4, curveDeriv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h7]
      refine (congrArg (_ + structureAt _ _ ·) h6).trans ?_
      rw [(θ (z + s • a)).symm_apply_apply]
      exact (congrArg (_ + ·) (structureAt_structureAt h5 _ _)).trans (add_neg_cancel _)
    have h3 := h1.unique ((hasDerivAt_const 0 (0 : E)).congr_of_eventuallyEq (h2.mono fun s hs =>
      (congrArg _ hs).trans (map_zero _)))
    rwa [hW0, show (fun p => velocity E (fun s => W s p) 0) = ζ ∘ θ z from
      funext fun p => (velocity_line hO hws a p).trans (congrFun hζ p).symm] at h3
  refine ⟨hν, fun q => turn.comp ((surfaceDeriv (θ z) ((θ z).symm q)).comp
    ((δ ((θ z).symm q)).comp (surfaceDeriv (θ z).symm q))), ?_, fun q b => ?_⟩
  · refine (contMDiff_turn.comp (((θ z).contMDiff.contMDiff_tangentMap le_rfl).comp
      ((hjs (-a)).comp ((θ z).symm.contMDiff.contMDiff_tangentMap le_rfl)))).congr fun b => ?_
    exact congrArg (fun q => (⟨q, turn (surfaceDeriv (θ z) ((θ z).symm b.1) (δ ((θ z).symm b.1)
      (surfaceDeriv (θ z).symm b.1 b.2)))⟩ : TangentBundle (𝓡∂ 2) (v z).carrier))
        ((θ z).apply_symm_apply b.1).symm
  · obtain ⟨p, rfl⟩ : ∃ p, θ z p = q := ⟨(θ z).symm q, (θ z).apply_symm_apply q⟩
    have h1 := (mapVariation_comp (J' := fun z p => J' (y z) p) hJ hjd (hjθ z hz)
      (v := (v z).toFun) (fun q b => (h.isHolomorphic z hz).curveDeriv_turn
        (((h.isSheetFamily z hz).1 _).isAlmostComplexStructure.comp_self _) b) hν.1 a a p
          (surfaceDeriv (θ z).symm (θ z p) b)).symm.trans (key p _)
    rw [surfaceDeriv_surfaceDeriv_symm, sheetEquation_comp (J' := fun e q => J' e ((θ z).symm q))
      ((h.contDiffOn.contDiffAt hO).differentiableAt (by simp))
        fun q => (h.isSheetFamily z hz).1 _] at h1
    refine (eq_neg_of_add_eq_zero_left h1).trans ?_
    simp [δ]

/-- **The curves of a chart move freely** where the linearised equation has enough solutions. -/
theorem hasVelocities_iff (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) :
    HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z Q ↔
      MovesFreely i (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun (θ z '' Q) := by
  have hb (p : u.carrier) := BorderedRiemannSurface.apply_mem_boundary_iff (θ z) p
  have hc (ν : u.carrier → E) : (ν ∘ (θ z).symm) ∘ θ z = ν := funext fun p => by simp
  constructor
  · intro hv ξ hξ k hk
    obtain ⟨a, ha⟩ := hv (ξ ∘ θ z) (fun p => surfaceDeriv (θ z).symm (θ z p) (k (θ z p)))
      (isSmoothAlong_comp_iff.2 hξ.1) fun p hp => ⟨surfaceDeriv_apply_zero (θ z).symm ((hb p).2 hp)
        (hk _ ((hb p).2 hp)), hξ.2.2 _ ((hb p).2 hp)⟩
    obtain ⟨hζ, hβ⟩ := h.exists_sheetEquation_eq hz hi a
    refine ⟨fderiv ℝ y z a, _, hζ, hβ, AgreesAt.of_comp (θ z) ?_ fun _ _ => rfl⟩
    rw [hc]
    exact ha
  · intro hm ξ k hξ hξb
    obtain ⟨ξ, rfl⟩ : ∃ ξ' : (v z).carrier → E, ξ = ξ' ∘ θ z := ⟨ξ ∘ (θ z).symm, (hc ξ).symm⟩
    obtain ⟨c, ζ, hζ, ⟨β, hβ, h1⟩, h2⟩ := hm ξ
      (comp_mem_bundleSections_iff.1 ⟨hξ, fun _ => rfl, fun p hp => (hξb p hp).2⟩)
      (fun q => surfaceDeriv (θ z) ((θ z).symm q) (k ((θ z).symm q))) fun q hq => by
        have h4 := (BorderedRiemannSurface.apply_mem_boundary_iff (θ z).symm q).2 hq
        exact surfaceDeriv_apply_zero (θ z) h4 (hξb _ h4).1
    obtain ⟨a, ⟨-, η, hη, hηb, h3⟩, -⟩ := h.existsUnique_tangent z hz c ζ hζ β hβ h1
    let ν := familyVelocity E (fun z p => (v z).toFun (θ z p)) z a
    have h4 := (h2.congr (ν' := ν ∘ (θ z).symm) hη hηb fun q => by
      obtain ⟨p, rfl⟩ : ∃ p, θ z p = q := ⟨(θ z).symm q, (θ z).apply_symm_apply q⟩
      rw [comp_apply, (θ z).symm_apply_apply]
      exact h3 p).comp (θ z) (k := k) (by simp)
    rw [hc] at h4
    exact ⟨a, h4⟩

omit hz

variable {σ : SymplecticForm 𝓘(ℝ, E) X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {m : ℕ}
  {K : Set (Fin m → u.carrier)} (hK : IsCompact K) {B : Set (Fin m)}
  (hKB : ∀ Q ∈ K, Injective Q ∧ ∀ k, Q k ∈ (𝓡∂ 2).boundary u.carrier ↔ k ∈ B)

include hi hK hKB

/-- Near a curve that moves freely all curves of the chart do so. -/
theorem eventually_hasVelocities_of_movesFreely
    (hm : ∀ Q ∈ K, MovesFreely i J' 0 u.toFun (range Q)) : ∀ᶠ z in 𝓝 (0 : V), ∀ Q ∈ K,
      HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z (range Q) := by
  have hi' : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
  refine BareCurves.eventually_hasVelocities (by simpa using hi.2.1) hi' isOpen_ball
    (mem_ball_self h.pos) h.contMDiffOn (fun z _ => mapsTo_comp (v z) (θ z)) hK hKB fun Q hQ =>
      (h.hasVelocities_iff (mem_ball_self h.pos) hi').2 ?_
  obtain ⟨h1, h2, h3⟩ := h.apply_zero
  exact MovesFreely.of_comp h2 (by simpa [h1, h3] using hm Q hQ)

end IsChart

end BareCurves
