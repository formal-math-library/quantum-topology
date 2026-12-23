/-
Families of maps that move freely at some points do so nearby.
-/
import Canon.Lemmas.BareCurves.Position.Slice
import Canon.Lemmas.BareCurves.Position.Velocities

/-!
# Maps that move freely nearby

A family of maps moves freely at some points if its velocities, up to vector fields of the surface,
have all values and derivatives there.  In coordinates these are subspaces of one space, which only
grow when the parameter and the points move a little.

## Main results

* `BareCurves.eventually_hasVelocities_range`: maps that move freely at given points do so nearby.
* `BareCurves.eventually_hasVelocities`: the same for all configurations in a compact set.
-/

open Filter Function Manifold Manifold.BoundaryChartChange Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Subspaces of `G` that contain vectors near each vector of a spanning set are `G`. -/
private theorem eventually_le {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {l : Filter T} {G : Submodule ℝ W} {R : T → Submodule ℝ W} {s : Set W}
    (hs : Submodule.span ℝ s = G)
    (h : ∀ x ∈ s, ∃ f : T → W, Tendsto f l (𝓝 x) ∧ ∀ᶠ t in l, f t ∈ R t ∧ f t ∈ G) :
    ∀ᶠ t in l, G ≤ R t := by
  obtain ⟨b, hbs, hb, hli⟩ := exists_linearIndependent ℝ s
  have : Finite b := hli.finite_of_isNoetherian
  have := Fintype.ofFinite b
  choose f hf hfR using fun x : b => h x (hbs x.2)
  filter_upwards [(tendsto_pi_nhds.2 hf).eventually hli.eventually, eventually_all.2 hfR]
    with t h1 h2
  have h3 : Submodule.span ℝ (range fun x => f x t) = G := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (range_subset_iff.2 fun x => (h2 x).2)) ?_
    rw [finrank_span_eq_card h1, ← hs, ← hb, ← finrank_span_eq_card hli, Subtype.range_coe]
  exact h3 ▸ Submodule.span_le.2 (range_subset_iff.2 fun x => (h2 x).1)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {w : V → S → X} {U : Set V} {z₀ : V}
  {p : S} {m : ℕ}

/-- The field `ξ` along the map `u` near the point `p`, in the coordinates `c`. -/
private def fieldInChart (c : X → E) (u : S → X) (p : S) (ξ : S → E) (a : directions p) : E :=
  coordinatesDeriv c (u (pointOf p a)) (ξ (pointOf p a))

/-- Each direction is a multiple of a unit vector. -/
private theorem exists_norm_eq_one (p : S) (v : directions p) :
    ∃ k : directions p, ‖k‖ = 1 ∧ ∃ r : ℝ, v = r • k := by
  obtain rfl | hv := eq_or_ne v 0
  · exact ⟨⟨EuclideanSpace.single 1 1, fun _ => by simp⟩, by simp, 0, by simp⟩
  · exact ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv, ‖v‖, by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The derivatives of functions at the points with given coordinates. -/
private theorem eventually_fderiv_comp_pointOf (p : S) : ∀ᶠ a in 𝓝 (pointCoord p p),
    ∀ q, pointOf p a = q → ∀ g : S → E, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) g q →
      DifferentiableAt ℝ (g ∘ pointOf p) a ∧ ∀ k : directions p, fderiv ℝ (g ∘ pointOf p) a k =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g q (tangentCoordChange (𝓡∂ 2) p q q k) : E) := by
  filter_upwards [eventually_hasMFDerivAt_pointOf p] with a ha q hq g hg
  subst hq
  obtain ⟨D, hD, h⟩ : ∃ D : directions p →L[ℝ] E, HasFDerivAt (g ∘ pointOf p) D a ∧
      ∀ k, D k = (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g (pointOf p a)
        (tangentCoordChange (𝓡∂ 2) p (pointOf p a) (pointOf p a) k) : E) :=
    ⟨_, (hg.hasMFDerivAt.comp a ha.2).hasFDerivAt, fun _ => rfl⟩
  exact ⟨hD.differentiableAt, hD.fderiv ▸ h⟩

/-- The velocities of a family of maps in coordinates. -/
private theorem exists_contDiffAt_velocity {c : X → E} (hU : IsOpen U) (hz : z₀ ∈ U)
    (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
    (hc : ∀ᶠ x in 𝓝 (w z₀ p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x)
    {η : S → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun p => (⟨p, η p⟩ : TangentBundle (𝓡∂ 2) S))
    (hηb : ∀ p ∈ (𝓡∂ 2).boundary S, η p 0 = 0) (v : V) :
    let F (x : V × directions p) : E := fieldInChart c (w x.1) p
      (fun q => familyVelocity E w x.1 v q + curveDeriv (w x.1) q (η q)) x.2
    ContDiffAt ℝ ∞ F (z₀, pointCoord p p) ∧
      ∀ᶠ x in 𝓝 (z₀, pointCoord p p), ∃ h, F x = fderiv ℝ (familyInChart c w p) x h := by
  intro F
  obtain ⟨α, hα, hαη⟩ := exists_pointField hη hηb p
  have h1 := eventually_familyInChart hU hz hw hc
  have h2 : F =ᶠ[𝓝 (z₀, pointCoord p p)] fun x => fderiv ℝ (familyInChart c w p) x (v, α x.2) := by
    filter_upwards [h1, continuousAt_snd.eventually hαη] with x h2 h3
    rw [h2.2, h3]
    rfl
  exact ⟨((h1.self_of_nhds.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const.prodMk
    (hα.comp (z₀, pointCoord p p) contDiffAt_snd))).congr_of_eventuallyEq h2,
      h2.mono fun x hx => ⟨_, hx⟩⟩

/-- The velocity of the maps `w z` when `z` moves by `h.1` and the points by `h.2`, in the
coordinates `c`. -/
private def velocityInChart (c : X → E) (w : V → S → X) (z : V) (p : S) :
    V × (S → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] directions p → E where
  toFun h := fieldInChart c (w z) p
    fun q => familyVelocity E w z h.1 q + curveDeriv (w z) q (h.2 q)
  map_add' h h' := funext fun a => by
    let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w z (pointOf p a)) z
    simp only [fieldInChart, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    rw [show familyVelocity E w z (h.1 + h'.1) (pointOf p a) = D h.1 + D h'.1 from map_add D _ _,
      map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' r h := funext fun a => by
    let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w z (pointOf p a)) z
    simp only [fieldInChart, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_add, map_smul]
    rw [show familyVelocity E w z (r • h.1) (pointOf p a) = r • D h.1 from map_smul D _ _,
      map_smul]
    exact (smul_add _ _ _).symm

/-- The velocities of the maps `w z` at the points with the coordinates `a`, with their derivatives
along `k`. -/
private def velocities (c : Fin m → X → E) (w : V → S → X) (z : V) (Q : Fin m → S)
    (a k : ∀ l, directions (Q l)) : Submodule ℝ (Fin m → E × E) where
  carrier := {x | ∃ h : V × (S → EuclideanSpace ℝ (Fin 2)),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun p => (⟨p, h.2 p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
    (∀ p ∈ (𝓡∂ 2).boundary S, h.2 p 0 = 0) ∧ ∀ l, let f := velocityInChart (c l) w z (Q l) h
      DifferentiableAt ℝ f (a l) ∧ x l = (f (a l), fderiv ℝ f (a l) (k l))}
  zero_mem' := ⟨0, Bundle.contMDiff_zeroSection ℝ _, fun _ _ => rfl, fun l =>
    ⟨by simp, Prod.ext (by simp) (by simp)⟩⟩
  add_mem' := by
    rintro x x' ⟨h, hη, hηb, h1⟩ ⟨h', hη', hηb', h1'⟩
    refine ⟨h + h', hη.add_section hη', fun p hp => by simp [hηb p hp, hηb' p hp], fun l => ?_⟩
    simp only [map_add, Pi.add_apply, (h1 l).2, (h1' l).2]
    exact ⟨(h1 l).1.add (h1' l).1, by simp [fderiv_add (h1 l).1 (h1' l).1]⟩
  smul_mem' := by
    rintro r x ⟨h, hη, hηb, h1⟩
    refine ⟨r • h, hη.const_smul_section, fun p hp => by simp [hηb p hp], fun l => ?_⟩
    simp only [map_smul, Pi.smul_apply, (h1 l).2]
    exact ⟨(h1 l).1.const_smul r, by simp [fderiv_const_smul (h1 l).1]⟩

/-- The coordinates `c` at the point `p` of the map `w z₀`, in which the threefold has the equations
`Λ` if `p` is on the boundary. -/
private structure IsPointChart (i : M → X) (w : V → S → X) (z₀ : V) (p : S)
    (c : OpenPartialHomeomorph X E) (Λ : E →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop where
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X
  mem_source : w z₀ p ∈ c.source
  exists_eq : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ∀ e ∈ Λ.ker,
    ∃ m, i m = w z₀ q ∧ ∃ a, chartField c e (w z₀ q) = threefoldDeriv i m a
  eventually_eq_zero : ∀ᶠ x : V × directions p in 𝓝 (z₀, pointCoord p p),
    Λ (familyInChart c w p x) = 0 ∧ ∀ ξ : S → E, (∀ q ∈ (𝓡∂ 2).boundary S, ∃ m, i m = w x.1 q ∧
      ∃ a, ξ q = threefoldDeriv i m a) → Λ (fieldInChart c (w x.1) p ξ x.2) = 0

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Fields along a map that agree at a point have the same derivative there if they have the same
derivative in coordinates. -/
private theorem alongDeriv_eq_iff {u : S → X} {c : OpenPartialHomeomorph X E}
    (hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hp : u p ∈ c.source) {ξ ξ' : S → E} (hξ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) p)
    (hξ' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, ξ' q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) (h : ξ p = ξ' p)
    (k : EuclideanSpace ℝ (Fin 2)) : alongDeriv u ξ p k = alongDeriv u ξ' p k ↔
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => coordinatesDeriv c (u q) (ξ q)) p k : E) =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => coordinatesDeriv c (u q) (ξ' q)) p k := by
  obtain ⟨Φ, hΦ⟩ := exists_mfderiv_coordinatesDeriv hu
    ((c.open_source.eventually_mem hp).mono fun x => contMDiffAt_of_mem_maximalAtlas hc) k
  have h1 : Injective (coordinatesDeriv (E := E) c (u p)) :=
    (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hc).mfderiv_injective hp
  exact (h1.eq_iff.symm.trans (add_left_injective (Φ (ξ p))).eq_iff.symm).trans
    (Eq.congr (hΦ ξ hξ).2 (h ▸ (hΦ ξ' hξ').2)).symm

section

variable (hU : IsOpen U) (hz : z₀ ∈ U)
  (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
  (hwb : ∀ z ∈ U, MapsTo (w z) ((𝓡∂ 2).boundary S) (range i))

include hU hz hw hwb

private theorem exists_isPointChart (hE : Module.finrank ℝ E = 6)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (p : S) :
    ∃ (c : OpenPartialHomeomorph X E) (Λ : _), IsPointChart i w z₀ p c Λ := by
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · obtain ⟨m₀, hm₀⟩ := hwb z₀ hz hp
    obtain ⟨c, L, hc, hs⟩ := exists_isSliceChart hE hi m₀
    rw [hm₀] at hc
    have h1 : ContinuousAt (fun q : V × S => w q.1 q.2) (z₀, p) :=
      (hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).continuousAt
    have h2 : pointOf p (pointCoord p p) = p := pointOf_pointCoord (mem_extChartAt_source p) id
    have h3 : ContinuousAt (fun x : V × directions p => (x.1, pointOf p x.2))
        (z₀, pointCoord p p) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := pointOf p) (f := Prod.snd)
        (eventually_hasMFDerivAt_pointOf p).self_of_nhds.1.continuousAt continuousAt_snd)
    refine ⟨c, (ContinuousLinearMap.snd ℝ _ _).comp L.toContinuousLinearMap, hs.mem_maximalAtlas,
      hc, ?_, ?_⟩
    · have h4 : ContinuousAt (w z₀) p := h1.comp (f := fun q => (z₀, q)) (by fun_prop)
      filter_upwards [h4.eventually (c.open_source.eventually_mem hc)] with q hq hqb e he
      obtain ⟨m, hm⟩ := hwb z₀ hz hqb
      rw [← hm] at hq ⊢
      exact ⟨m, rfl, hs.exists_eq m hq e he⟩
    · filter_upwards [(ContinuousAt.comp_of_eq h1 h3 (by rw [h2])).eventually
        (c.open_source.eventually_mem (by simpa [h2] using hc)),
        continuousAt_fst.eventually (hU.eventually_mem hz),
        continuousAt_snd.eventually (eventually_coe_mem_target p)] with x h4 h5 h6
      have h7 : pointOf p x.2 ∈ (𝓡∂ 2).boundary S := by
        have h8 : extChartAt (𝓡∂ 2) p (pointOf p x.2) = x.2 := (extChartAt (𝓡∂ 2) p).right_inv h6
        refine (mem_boundary_iff_chart_eq_zero (extChartAt_source (I := 𝓡∂ 2) p ▸
          (extChartAt (𝓡∂ 2) p).map_target h6)).2 ((congrArg
            (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h8).trans (x.2.2 hp))
      refine ⟨?_, fun ξ hξ => ?_⟩
      · obtain ⟨m, hm⟩ := hwb _ h5 h7
        simp only [comp_apply, ← hm] at h4
        simp only [familyInChart, ← hm]
        exact hs.snd_eq_zero m h4
      · obtain ⟨m, hm, a, ha⟩ := hξ _ h7
        simp only [comp_apply, ← hm] at h4
        simp only [fieldInChart, ← hm, ha]
        exact hs.snd_threefoldDeriv m h4 a
  · refine ⟨chartAt E (w z₀ p), 0, IsManifold.chart_mem_maximalAtlas _, mem_chart_source _ _, ?_,
      .of_forall fun x => ⟨rfl, fun ξ hξ => rfl⟩⟩
    filter_upwards [((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds
      (((𝓡∂ 2).compl_boundary (M := S)).le hp)] with q hq hqb
    exact absurd hqb (((𝓡∂ 2).compl_boundary (M := S)).ge hq)

/-- All velocities and their derivatives occur nearby. -/
private theorem eventually_mem_velocities [T2Space S] [FiniteDimensional ℝ E] {Q : Fin m → S}
    (hQ : Injective Q) (hv : HasVelocities (E := E) i w z₀ (range Q))
    {c : Fin m → OpenPartialHomeomorph X E} {Λ : Fin m → E →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ l, IsPointChart i w z₀ (Q l) (c l) (Λ l)) :
    ∀ᶠ y in 𝓝 (z₀, fun l => pointCoord (Q l) (Q l)), ∀ k : ∀ l, directions (Q l),
      (∀ l, ‖k l‖ = 1) → ∀ x : Fin m → E × E, (∀ l, Λ l (x l).1 = 0 ∧ Λ l (x l).2 = 0) →
        x ∈ velocities (fun l => c l) w y.1 Q y.2 k := by
  let G : Submodule ℝ (Fin m → E × E) := Submodule.pi univ fun l => (Λ l).ker.prod (Λ l).ker
  have h1 := (isCompact_univ_pi fun l =>
    isCompact_sphere (0 : directions (Q l)) 1).eventually_forall_of_forall_eventually
      (x₀ := (z₀, fun l => pointCoord (Q l) (Q l)))
      (P := fun y k => G ≤ velocities (fun l => c l) w y.1 Q y.2 k) fun k hk => ?_
  · filter_upwards [h1] with y hy k hk x hx
    exact hy k (fun l _ => by simpa using hk l) fun l _ => hx l
  let s : Set (Fin m → E × E) :=
    {x | ∃ l, ∃ e ∈ (Λ l).ker, ∃ e' ∈ (Λ l).ker, x = Pi.single l (e, e')}
  refine eventually_le (s := s) ?_ ?_
  · refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
    · rintro _ ⟨l, e, he, e', he', rfl⟩ l' -
      obtain rfl | hl := eq_or_ne l' l
      · simpa using ⟨he, he'⟩
      · simp [hl]
    · rw [← Finset.univ_sum_single x]
      exact Submodule.sum_mem _ fun l _ => Submodule.subset_span
        ⟨l, _, (hx l trivial).1, _, (hx l trivial).2, rfl⟩
  rintro _ ⟨l, e, he, e', he', rfl⟩
  have hk0 (l) : (k l : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    simpa [h] using hk l trivial
  have hwu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z₀) := fun q =>
    (hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp q
      (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨ξ, hξ, hξb, hξ0, h2, h3⟩ := exists_field_jet hwu (hwb z₀ hz) (hc l).mem_maximalAtlas
    (hc l).mem_source (hc l).exists_eq he he' (hk0 l)
    (((finite_range Q).sdiff (t := {Q l})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  let k' : S → EuclideanSpace ℝ (Fin 2) := extend Q (fun l => k l) 0
  have hk' (l) : k' (Q l) = k l := hQ.extend_apply _ _ l
  have hkb (q : S) (hq : q ∈ (𝓡∂ 2).boundary S) : k' q 0 = 0 := by
    by_cases h : ∃ l, Q l = q
    · obtain ⟨l, rfl⟩ := h
      exact hk' l ▸ (k l).2 hq
    · simp [k', extend_apply' _ _ _ h]
  obtain ⟨v, η, hη, hηb, h4⟩ := hv ξ k' hξ fun q hq => ⟨hkb q hq, hξb q hq⟩
  let Ψ (l) (x : V × directions (Q l)) : E := velocityInChart (c l) w x.1 (Q l) (v, η) x.2
  have hcl (l) := ((c l).open_source.eventually_mem (hc l).mem_source).mono fun x =>
    contMDiffAt_of_mem_maximalAtlas (hc l).mem_maximalAtlas
  have hΨ (l) := exists_contDiffAt_velocity hU hz hw (hcl l) hη hηb v
  have hΨ1 (l) : ContDiffAt ℝ ∞ (Ψ l) (z₀, pointCoord (Q l) (Q l)) := (hΨ l).1
  have hΨ2 (l) (x : V × directions (Q l)) (hx : DifferentiableAt ℝ (Ψ l) x) (k) :
      DifferentiableAt ℝ (velocityInChart (c l) w x.1 (Q l) (v, η)) x.2 ∧
        fderiv ℝ (velocityInChart (c l) w x.1 (Q l) (v, η)) x.2 k = fderiv ℝ (Ψ l) x (0, k) := by
    have h := HasFDerivAt.comp (g := Ψ l) x.2 hx.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2)
    exact ⟨h.differentiableAt, congrArg (fun L : directions (Q l) →L[ℝ] E => L k) h.fderiv⟩
  have hΨ0 (l) : ∀ᶠ x in 𝓝 (z₀, pointCoord (Q l) (Q l)), Λ l (Ψ l x) = 0 := by
    filter_upwards [eventually_eventually_nhds.2 (hc l).eventually_eq_zero, (hΨ l).2,
      eventually_familyInChart hU hz hw (hcl l)] with x h5 h6 h7
    obtain ⟨h, h6⟩ := h6
    have h8 := ((Λ l).hasFDerivAt.comp x (h7.1.differentiableAt (by simp)).hasFDerivAt).unique
      (hasFDerivAt_zero_of_eventually_const 0 (h5.mono fun x h => h.1))
    exact (congrArg (Λ l) h6).trans (congrArg (fun L => L h) h8)
  let φ (l) (t : (V × ∀ l, directions (Q l)) × ∀ l, directions (Q l)) := (t.1.1, t.1.2 l)
  let f (t : (V × ∀ l, directions (Q l)) × ∀ l, directions (Q l)) (l) : E × E :=
    (Ψ l (φ l t), fderiv ℝ (Ψ l) (φ l t) (0, t.2 l))
  have hφ (l) : ContinuousAt (φ l) ((z₀, fun l => pointCoord (Q l) (Q l)), k) := by fun_prop
  have hf : ContinuousAt f ((z₀, fun l => pointCoord (Q l) (Q l)), k) := by
    refine continuousAt_pi.2 fun l => ?_
    have h5 := ContinuousAt.comp (f := φ l) (hΨ1 l).continuousAt (hφ l)
    have h6 := ContinuousAt.comp (f := φ l)
      ((hΨ1 l).fderiv_right (m := ∞) (by simp)).continuousAt (hφ l)
    have h7 : ContinuousAt (fun t : (V × ∀ l, directions (Q l)) × ∀ l, directions (Q l) =>
      ((0 : V), t.2 l)) ((z₀, fun l => pointCoord (Q l) (Q l)), k) := by fun_prop
    exact h5.prodMk (h6.clm_apply h7)
  have hf0 : f ((z₀, fun l => pointCoord (Q l) (Q l)), k) = Pi.single l (e, e') := by
    funext r
    have h5 : pointOf (Q r) (pointCoord (Q r) (Q r)) = Q r :=
      pointOf_pointCoord (mem_extChartAt_source _) id
    have h6 := h4 (Q r) (mem_range_self r)
    have h7 := contMDiffAt_familyVelocity (p := Q r) hU hz hw hη v
    let g (ξ : S → E) (q : S) : E := coordinatesDeriv (c r) (w z₀ q) (ξ q)
    let ξ' (q : S) : E := familyVelocity E w z₀ v q + curveDeriv (w z₀) q (η q)
    have h8 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (g ξ') (Q r) :=
      (contMDiffAt_coordinatesDeriv_velocity hU hz hw (hcl r) hη v).mdifferentiableAt (by simp)
    have h9 := ((eventually_fderiv_comp_pointOf (Q r)).self_of_nhds _ h5 _ h8).2 (k r)
    rw [tangentCoordChange_self (mem_extChartAt_source _),
      (alongDeriv_eq_iff (hwu _) (hc r).mem_maximalAtlas (hc r).mem_source h7 (hξ _) h6.1 _).1
        (hk' r ▸ h6.2)] at h9
    have h10 : f ((z₀, fun l => pointCoord (Q l) (Q l)), k) r =
        (g ξ (Q r), mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (g ξ) (Q r) (k r : EuclideanSpace ℝ (Fin 2))) := by
      refine Prod.ext (Eq.trans (b := g ξ' (Q r)) (congrArg (g ξ') h5) ?_)
        ((hΨ2 r _ ((hΨ1 r).differentiableAt (by simp)) (k r)).2.symm.trans h9)
      exact congrArg (coordinatesDeriv (c r) (w z₀ (Q r))) h6.1
    rw [h10]
    obtain rfl | hr := eq_or_ne r l
    · rw [Pi.single_eq_same]
      exact Prod.ext h2 h3
    · rw [Pi.single_eq_of_ne hr]
      have h11 : g ξ =ᶠ[𝓝 (Q r)] fun _ => 0 :=
        (hξ0 (Q r) fun h => h ⟨mem_range_self r, fun h => hr (hQ h)⟩).mono fun q hq =>
          (congrArg (coordinatesDeriv (c r) (w z₀ q)) hq).trans (map_zero _)
      exact Prod.ext h11.self_of_nhds (congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (k r)) (h11.mfderiv_eq.trans mfderiv_const))
  refine ⟨f, hf0 ▸ hf, ?_⟩
  filter_upwards [eventually_all.2 fun r => (hφ r).eventually
    (((hΨ1 r).of_le (m := 1) (by simp)).eventually (by simp)), eventually_all.2 fun r =>
      (hφ r).eventually (eventually_eventually_nhds.2 (hΨ0 r))] with t h5 h6
  refine ⟨⟨(v, η), hη, hηb, fun r => ?_⟩, fun r _ => ?_⟩
  · obtain ⟨h7, h8⟩ := hΨ2 r _ ((h5 r).differentiableAt (by simp)) (t.2 r)
    exact ⟨h7, Prod.ext rfl h8.symm⟩
  · have h7 := ((Λ r).hasFDerivAt.comp _ ((h5 r).differentiableAt (by simp)).hasFDerivAt).unique
      (hasFDerivAt_zero_of_eventually_const 0 (h6 r))
    exact ⟨(h6 r).self_of_nhds, congrArg (fun L : V × directions (Q r) →L[ℝ] _ => L (0, t.2 r)) h7⟩

end

/-- Maps with all velocities in coordinates move freely. -/
private theorem hasVelocities_of_mem (hU : IsOpen U)
    (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
    {z : V} (hz : z ∈ U) {Q Q₀ : Fin m → S} {a : ∀ l, directions (Q₀ l)}
    (hb : ∀ l, Q₀ l ∈ (𝓡∂ 2).boundary S → Q l ∈ (𝓡∂ 2).boundary S)
    (ha : ∀ l, pointOf (Q₀ l) (a l) = Q l) (hQ : ∀ l, Q l ∈ (extChartAt (𝓡∂ 2) (Q₀ l)).source)
    {c : Fin m → OpenPartialHomeomorph X E} {Λ : Fin m → E →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ l, c l ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hcs : ∀ l, w z (Q l) ∈ (c l).source)
    (hΛ : ∀ ξ : S → E, (∀ q ∈ (𝓡∂ 2).boundary S, ∃ m, i m = w z q ∧
      ∃ a, ξ q = threefoldDeriv i m a) → ∀ l, ∀ᶠ b in 𝓝 (a l),
        Λ l (fieldInChart (c l) (w z) (Q₀ l) ξ b) = 0)
    (hD : ∀ l, ∀ g : S → E, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) g (Q l) →
      DifferentiableAt ℝ (g ∘ pointOf (Q₀ l)) (a l) ∧
      ∀ k : directions (Q₀ l), fderiv ℝ (g ∘ pointOf (Q₀ l)) (a l) k =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g (Q l) (tangentCoordChange (𝓡∂ 2) (Q₀ l) (Q l) (Q l) k) : E))
    (hJ : ∀ k : ∀ l, directions (Q₀ l), (∀ l, ‖k l‖ = 1) → ∀ x : Fin m → E × E,
      (∀ l, Λ l (x l).1 = 0 ∧ Λ l (x l).2 = 0) → x ∈ velocities (fun l => c l) w z Q₀ a k) :
    HasVelocities (E := E) i w z (range Q) := by
  intro ξ k' hξ hξb
  have hk' (l) : tangentCoordChange (𝓡∂ 2) (Q l) (Q₀ l) (Q l) (k' (Q l)) ∈ directions (Q₀ l) :=
    fun h => tangentCoordChange_apply_zero_eq_zero (mem_chart_source _ _)
      (extChartAt_source (I := 𝓡∂ 2) (Q₀ l) ▸ hQ l) (hb l h) (hξb _ (hb l h)).1
  choose k hk r hr using fun l => exists_norm_eq_one _ ⟨_, hk' l⟩
  have hwz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z) := fun q =>
    (hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp q
      (contMDiffAt_const.prodMk contMDiffAt_id)
  let g (l) (ξ : S → E) (q : S) : E := coordinatesDeriv (c l) (w z q) (ξ q)
  have hg (l) {ξ : S → E} (hξ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨w z q, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) (Q l)) :
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (g l ξ) (Q l) :=
    ((exists_mfderiv_coordinatesDeriv (hwz _) (((c l).open_source.eventually_mem (hcs l)).mono
      fun x => contMDiffAt_of_mem_maximalAtlas (hc l)) 0).choose_spec ξ hξ).1
  obtain ⟨⟨v, η⟩, hη, hηb, h1⟩ := hJ k hk (fun l => (g l ξ (Q l),
    fderiv ℝ (g l ξ ∘ pointOf (Q₀ l)) (a l) (k l))) fun l => by
      have h2 := hΛ ξ (fun q hq => (hξb q hq).2) l
      have h3 := ((Λ l).hasFDerivAt.comp _ (hD l _ (hg l (hξ _))).1.hasFDerivAt).unique
        (hasFDerivAt_zero_of_eventually_const 0 h2)
      exact ⟨ha l ▸ h2.self_of_nhds, congrArg (fun L : directions (Q₀ l) →L[ℝ] _ => L (k l)) h3⟩
  refine ⟨v, η, hη, hηb, ?_⟩
  intro ξ'
  rintro _ ⟨l, rfl⟩
  have h2 := contMDiffAt_familyVelocity (p := Q l) hU hz hw hη v
  have h3 : g l ξ (Q l) = g l ξ' (Q l) :=
    (congrArg Prod.fst (h1 l).2).trans (congrArg (g l ξ') (ha l))
  have h4 : ξ' (Q l) = ξ (Q l) := ((FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
    (hc l)).mfderiv_injective (hcs l) h3).symm
  have h5 := (((hD l _ (hg l (hξ _))).2 _).symm.trans (congrArg Prod.snd (h1 l).2)).trans
    ((hD l _ (hg l h2)).2 _)
  have h6 := (alongDeriv_eq_iff (hwz _) (hc l) (hcs l) h2 (hξ _) h4 _).2 h5.symm
  have h7 : k' (Q l) = r l • tangentCoordChange (𝓡∂ 2) (Q₀ l) (Q l) (Q l) (k l) := by
    have h8 := mem_extChartAt_source (I := 𝓡∂ 2) (Q l)
    rw [← map_smul, ← Submodule.coe_smul, ← hr, tangentCoordChange_comp ⟨⟨h8, hQ l⟩, h8⟩,
      tangentCoordChange_self h8]
  refine ⟨h4, ?_⟩
  rw [h7, map_smul, map_smul]
  exact congrArg (r l • ·) h6

section

variable [T2Space S] (hE : Module.finrank ℝ E = 6) (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
  (hU : IsOpen U) (hz : z₀ ∈ U)
  (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
  (hwb : ∀ z ∈ U, MapsTo (w z) ((𝓡∂ 2).boundary S) (range i))

include hE hi hU hz hw hwb

/-- Maps that move freely at given points do so nearby, if points of the boundary stay there. -/
theorem eventually_hasVelocities_range {Q₀ : Fin m → S} (hQ₀ : Injective Q₀)
    (hv : HasVelocities (E := E) i w z₀ (range Q₀)) :
    ∀ᶠ x in 𝓝 (z₀, Q₀), (∀ l, Q₀ l ∈ (𝓡∂ 2).boundary S → x.2 l ∈ (𝓡∂ 2).boundary S) →
      HasVelocities (E := E) i w x.1 (range x.2) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  choose c Λ hc using fun l => exists_isPointChart hU hz hw hwb hE hi (Q₀ l)
  have h1 := eventually_mem_velocities hU hz hw hwb hQ₀ hv hc
  have h2 (l) : ContinuousAt (fun x : V × (Fin m → S) => x.2 l) (z₀, Q₀) := by fun_prop
  have h3 (l) : ContinuousAt (fun x : V × (Fin m → S) => (x.1, pointCoord (Q₀ l) (x.2 l)))
      (z₀, Q₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp_of_eq (g := pointCoord (Q₀ l))
      (continuousAt_pointCoord (Q₀ l)) (h2 l) rfl)
  have h4 : ContinuousAt (fun x : V × (Fin m → S) => (x.1, fun l => pointCoord (Q₀ l) (x.2 l)))
      (z₀, Q₀) := continuousAt_fst.prodMk (continuousAt_pi.2 fun l => (h3 l).snd)
  have h5 (l) : ContinuousAt (fun x : V × (Fin m → S) => w x.1 (x.2 l)) (z₀, Q₀) :=
    ContinuousAt.comp_of_eq (g := fun q : V × S => w q.1 q.2)
      (hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).continuousAt
        (continuousAt_fst.prodMk (h2 l)) rfl
  filter_upwards [h4.eventually h1, continuousAt_fst.eventually (hU.eventually_mem hz),
    eventually_all.2 fun l => (h3 l).eventually
      (continuousAt_snd.eventually (eventually_fderiv_comp_pointOf (E := E) (Q₀ l))),
    eventually_all.2 fun l => (h3 l).eventually
      (eventually_eventually_nhds.2 (hc l).eventually_eq_zero),
    eventually_all.2 fun l => (h5 l).eventually
      ((c l).open_source.eventually_mem (hc l).mem_source),
    eventually_all.2 fun l => (h2 l).eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (Q₀ l))]
    with x h1 hx h6 h7 h8 h9 hb
  have ha (l) := pointOf_pointCoord (h9 l) (hb l)
  exact hasVelocities_of_mem hU hw hx hb ha h9 (fun l => (hc l).mem_maximalAtlas) h8
    (fun ξ hξ l => ((Continuous.prodMk_right x.1).continuousAt.eventually (h7 l)).mono
      fun b h => h.2 ξ hξ) (fun l => h6 l _ (ha l)) h1

/-- **Maps that move freely** at the points of all configurations in a compact set do so nearby. -/
theorem eventually_hasVelocities {K : Set (Fin m → S)} (hK : IsCompact K) {B : Set (Fin m)}
    (hKB : ∀ Q ∈ K, Injective Q ∧ ∀ l, Q l ∈ (𝓡∂ 2).boundary S ↔ l ∈ B)
    (hv : ∀ Q ∈ K, HasVelocities (E := E) i w z₀ (range Q)) :
    ∀ᶠ z in 𝓝 z₀, ∀ Q ∈ K, HasVelocities (E := E) i w z (range Q) :=
  (hK.eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z Q => Q ∈ K → HasVelocities (E := E) i w z (range Q)) fun Q₀ hQ₀ =>
      (eventually_hasVelocities_range hE hi hU hz hw hwb (hKB Q₀ hQ₀).1 (hv Q₀ hQ₀)).mono
        fun _ hx hQ => hx fun l hl => ((hKB _ hQ).2 l).2 (((hKB _ hQ₀).2 l).1 hl)).mono
          fun _ h Q hQ => h Q hQ hQ

end

end BareCurves
