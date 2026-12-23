/-
Rotations of the normal planes of a curve near a point.
-/
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.BareCurves.Neck.FlatTransport
import Canon.Lemmas.BareCurves.Neck.Model

/-!
# Rotations near a point

A rotation of the normal planes of a curve is composed of parts: over the thin part it is given in
coordinates, elsewhere it comes from a nearby curve.

## Main definitions

* `BareCurves.IsRotationAt J i y R p`: `R` is a rotation near `p` that keeps the boundary condition.
* `BareCurves.IsTermAt J y π A p`: `A` is a term of order zero near `p`.
* `BareCurves.IsModelTurn φ U l N W y R A`: `R` and `A` are given by a model in coordinates.

## Main results

* `BareCurves.isBoundaryRotation_of_forall`, `BareCurves.mem_bundlePotentials_of_forall`: rotations
  and terms of order zero near all points.
* `BareCurves.IsCommonPart.isRotationAt`: rotations that come from a nearby curve.
* `BareCurves.IsTurnModel.isRotationAt`, `BareCurves.IsTurnModel.isTermAt`: rotations and terms that
  are given by a model.
* `BareCurves.IsTransport.exists_turn`: **rotations along nearby curves**, with given parts.
-/

open ComplexConjugate Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S S' : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S'] {J J' : EndoField E X}
  {i : M → X} {y : S → X}

/-- Near the point `p` the maps `R q` are rotations of the normal planes of the curve `y` and keep
the boundary condition. -/
structure IsRotationAt (J : EndoField E X) (i : M → X) (y : S → X) (R : S → E →L[ℝ] E) (p : S) :
    Prop where
  contMDiffAt : ∀ w : S → E, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p →
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q, R q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  eq_zero_iff : ∀ v, R p v = 0 ↔ v ∈ range (curveDeriv (E := E) y p)
  apply_cube : ∀ v, R p (R p (R p v)) = -R p v
  map_structure : ∀ v, R p (structureAt J (y p) v) = structureAt J (y p) (R p v)
  boundary : p ∈ (𝓡∂ 2).boundary S → ∀ m, i m = y p → ∀ v, ∃ v',
    R p (threefoldDeriv i m v) = -R p (R p (threefoldDeriv i m v'))

/-- Near the point `p` the map `A` is a term of order zero with values in the images of `π`. -/
structure IsTermAt (J : EndoField E X) (y : S → X) (π : S → E →L[ℝ] E)
    (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (p : S) : Prop where
  contMDiffAt : ∀ w : S → E, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p →
    ∀ d, ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨y v.1, A v.1 (w v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ⟨p, d⟩
  apply_eq : ∀ v d, π p (A p v d) = A p v d ∧ A p v (turn d) = -structureAt J (y p) (A p v d)

/-- In the coordinates `φ` on the part `U` the linear maps `R` and the terms `A` of order zero along
the curve `y` are given by `N` and `W`, at the values of the form `l`. -/
def IsModelTurn (φ : X → Fin 3 → ℂ) (U : Set X) (l : (Fin 3 → ℂ) →L[ℂ] ℂ)
    (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (y : S → X) (R : S → E →L[ℝ] E)
    (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) : Prop :=
  ∀ q, y q ∈ U →
    (∀ v, chartVector φ (y q) (R q v) = N (l (φ (y q))) (chartVector φ (y q) v)) ∧
    ∀ v d, chartVector φ (y q) (A q v d) =
      conj (l (chartVector φ (y q) (curveDeriv (E := E) y q d))) •
        W (l (φ (y q))) (chartVector φ (y q) v)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Rotations near all points are rotations. -/
theorem isBoundaryRotation_of_forall {R : S → E →L[ℝ] E} (h : ∀ p, IsRotationAt J i y R p) :
    IsBoundaryRotation J i y R := by
  refine ⟨⟨fun w hw p => (h p).contMDiffAt w (hw p), fun p e =>
    ⟨(h p).eq_zero_iff e, (h p).apply_cube e, (h p).map_structure e⟩⟩, fun w hw =>
      ⟨fun p => (h p).contMDiffAt w (hw.1 p), fun p => (h p).apply_cube _, fun p hp => ?_⟩⟩
  obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
  obtain ⟨v', hv'⟩ := (h p).boundary hp m hm v
  refine ⟨m, hm, v', ?_⟩
  simp only [hv, map_neg, (h p).apply_cube, neg_neg, hv']

/-- Terms of order zero near all points are terms of order zero. -/
theorem mem_bundlePotentials_of_forall {π : S → E →L[ℝ] E}
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (h : ∀ p, IsTermAt J y π A p) :
    A ∈ bundlePotentials J y π :=
  fun w hw => ⟨fun v => (h v.1).contMDiffAt w (hw v.1) v.2, fun p => (h p).apply_eq (w p)⟩

/-- Linear maps that carry smooth fields to smooth fields carry fields that are smooth at a point to
such fields. -/
theorem contMDiffAt_of_forall_isSmoothAlong [FiniteDimensional ℝ E] [T2Space S]
    (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ y) {R : S → E →L[ℝ] E}
    (hR : ∀ w, IsSmoothAlong y w → IsSmoothAlong y fun p => R p (w p)) {p : S} {w : S → E}
    (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q, R q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  have h1 (c : E) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨y q, ((R q).comp
      (tangentCoordChange 𝓘(ℝ, E) (y p) (y q) (y q))) c⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
    obtain ⟨v, hv, hc⟩ := exists_isSmoothAlong hy p c
    refine (hR v hv p).congr_of_eventuallyEq ?_
    filter_upwards [hc] with q hq
    rw [ContinuousLinearMap.comp_apply, hq]
  refine (contMDiffAt_clm_apply_field h1 (contMDiffAt_field_iff.1 hw).2).congr_of_eventuallyEq ?_
  filter_upwards [(hy p).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (y p))] with q hq
  have h2 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (y q)
  rw [ContinuousLinearMap.comp_apply, tangentCoordChange_comp ⟨⟨h2, hq⟩, h2⟩,
    tangentCoordChange_self h2]

/-- Rotations that are adapted to frames keep the boundary condition. -/
theorem IsFrameFor.isRotationAt [IsManifold (𝓡 3) ∞ M] [T2Space S]
    {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hf : IsFrameFor (E := E) i closes y f)
    (hu : IsBorderedCurve J i y) {R : S → E →L[ℝ] E} (hR : IsNormalRotation J y R)
    (h : ∀ p : (𝓡∂ 2).boundary S,
      R p (frameVector i (f p) 1) = -R p (R p (frameVector i (f p) 2))) (p : S) :
    IsRotationAt J i y R p := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  exact ⟨fun w hw => contMDiffAt_of_forall_isSmoothAlong hu.contMDiff hR.1 hw,
    fun v => (hR.2 p v).1, fun v => (hR.2 p v).2.1, fun v => (hR.2 p v).2.2, fun hp m hm v =>
      hf.exists_apply_threefoldDeriv hu.isSmoothEmbedding.isEmbedding.injective hR (h ⟨p, hp⟩) hm v⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- To be a rotation near a point is a local property. -/
theorem IsRotationAt.congr {R R' : S → E →L[ℝ] E} {p : S} (h : IsRotationAt J i y R p)
    (hR : R' =ᶠ[𝓝 p] R) : IsRotationAt J i y R' p := by
  have h1 : R' p = R p := hR.self_of_nhds
  refine ⟨fun w hw => (h.contMDiffAt w hw).congr_of_eventuallyEq (hR.mono fun q hq =>
    congrArg (fun T : E →L[ℝ] E => (⟨y q, T (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) hq),
      ?_, ?_, ?_, ?_⟩ <;> rw [h1]
  exacts [h.eq_zero_iff, h.apply_cube, h.map_structure, h.boundary]

/-- To be a term of order zero near a point is a local property. -/
theorem IsTermAt.congr {π π' : S → E →L[ℝ] E}
    {A A' : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {p : S} (h : IsTermAt J y π A p)
    (hπ : π' p = π p) (hA : A' =ᶠ[𝓝 p] A) : IsTermAt J y π' A' p := by
  have h1 : A' p = A p := hA.self_of_nhds
  refine ⟨fun w hw d => (h.contMDiffAt w hw d).congr_of_eventuallyEq ?_, ?_⟩
  · have h2 : ContinuousAt (fun v : TangentBundle (𝓡∂ 2) S => v.1) ⟨p, d⟩ :=
      (Bundle.contMDiff_proj (IB := 𝓡∂ 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡∂ 2) : S → Type)).continuous.continuousAt
    filter_upwards [h2.eventually hA] with v hv
    exact congrArg (fun T : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
      (⟨y v.1, T (w v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) hv
  · rw [h1, hπ]
    exact h.apply_eq

/-- The zero term. -/
theorem isTermAt_zero {π : S → E →L[ℝ] E} {p : S} (hy : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ y p) :
    IsTermAt J y π 0 p := by
  refine ⟨fun w hw d => contMDiffAt_field_iff.2 ⟨ContMDiffAt.comp (g := y) (⟨p, d⟩ :
    TangentBundle (𝓡∂ 2) S) hy (Bundle.contMDiff_proj _ _), ?_⟩, fun v d => by simp⟩
  exact (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (.of_forall fun v =>
    map_zero (tangentCoordChange 𝓘(ℝ, E) (y v.1) (y p) (y v.1)))

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] in
/-- On a common part of two curves rotations for one are rotations for the other. -/
theorem IsCommonPart.isRotationAt {u : S → X} {u' : S' → X} {K : Set S} {φ : S → S'}
    {ψ : S' → S} {T T' I : S → E →L[ℝ] E} {I' : S' → E →L[ℝ] E}
    (h : IsCommonPart J J' i u u' K φ ψ T T' I I') (hu : IsBorderedCurve J i u)
    (hi' : ∀ p, Function.Injective (curveDeriv (E := E) u' p)) {p : S} (hp : p ∈ interior K)
    (hI : IsRotationAt J i u I p) : IsRotationAt J' i u' I' (φ p) := by
  have hpK := interior_subset hp
  have h1 (v : E) : I' (φ p) v = T p (I p (T' p v)) := by
    rw [← h.turn_map p hpK, (h.symm_apply p hpK v).2]
  have h2 (v : E) : T' p (I' (φ p) v) = I p (T' p v) := h.symm_turn hpK v
  have h3 (v : E) : T p v = 0 ↔ v = 0 := ⟨fun h4 => h.injective hpK (h4.trans (map_zero _).symm),
    fun h4 => by rw [h4, map_zero]⟩
  refine ⟨fun w hw => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun hb m' hm' v' => ?_⟩
  · have h4 := h.contMDiffAt p hpK _ (hI.contMDiffAt _ (h.contMDiffAt_symm p hpK (fun q => w (φ q))
      (hw.comp p (h.contMDiffAt_map p hpK))))
    refine (ContMDiffAt.comp_of_eq (f := ψ) h4 (h.contMDiffAt_inv p hpK)
      (h.inv_map p hpK)).congr_of_eventuallyEq ?_
    have h5 : ∀ᶠ q in 𝓝 (φ p), ψ q ∈ K := (h.contMDiffAt_inv p hpK).continuousAt.eventually (by
      rw [h.inv_map p hpK]
      exact mem_interior_iff_mem_nhds.1 hp)
    filter_upwards [h.map_inv p hpK, h5] with q hq hqK
    have h6 := h.turn_map _ hqK (T' (ψ q) (w (φ (ψ q))))
    rw [(h.symm_apply _ hqK _).2] at h6
    exact (congrArg (fun q => (⟨u' q, I' q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) hq).symm.trans
      (congrArg (fun v => (⟨u' (φ (ψ q)), v⟩ : TangentBundle 𝓘(ℝ, E) X)) h6)
  · rw [h1, h3, hI.eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h.map_curveDeriv p hpK a
      exact ⟨b, by rw [← hb, ha, (h.symm_apply p hpK v).2]⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := h.exists_curveDeriv hu.injective hi' hpK b
      exact ⟨a, by rw [← ha, (h.symm_apply p hpK _).1]⟩
  · rw [h1, h2, h2, hI.apply_cube, map_neg, ← h1]
  · have h4 : T' p (structureAt J' (u' (φ p)) v) = structureAt J (u p) (T' p v) :=
      h.injective hpK (by rw [(h.symm_apply p hpK _).2, h.map_structure p hpK,
        (h.symm_apply p hpK v).2])
    rw [h1, h4, hI.map_structure, h.map_structure p hpK, ← h1]
  · have hb' := (h.mem_boundary_iff p hpK).1 hb
    obtain ⟨m, hm⟩ := hu.mapsTo hb'
    obtain ⟨v, hv⟩ := h.exists_threefoldDeriv hu hpK hb' hm hm' v'
    obtain ⟨w, hw⟩ := hI.boundary hb' m hm v
    obtain ⟨m₁, w', hm₁, hw'⟩ := h.map_threefoldDeriv p hpK hb' m w hm
    obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm₁.trans hm'.symm)
    refine ⟨w', ?_⟩
    rw [← hv, ← hw', h.turn_map p hpK, h.turn_map p hpK, h.turn_map p hpK, hw, map_neg]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡∂ 2) ∞ S] in
/-- Linear maps and terms of order zero that are given by a model. -/
theorem IsFlatChart.exists_isModelTurn {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
    {U : Set (ℝ × X)} (h : IsFlatChart J₀ i φ U) (hE : Module.finrank ℝ E = 6) (t : ℝ) (y : S → X)
    (l : (Fin 3 → ℂ) →L[ℂ] ℂ) (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) :
    ∃ (R : S → E →L[ℝ] E) (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      IsModelTurn (φ t) {x | (t, x) ∈ U} l N W y R A := by
  let C (q : S) : E →L[ℝ] Fin 3 → ℂ := chartVector (φ t) (y q)
  let κ (q : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((l.restrictScalars ℝ).comp ((C q).comp (curveDeriv (E := E) y q)))
  refine ⟨fun q => (C q).inverse.comp (((N (l (φ t (y q)))).restrictScalars ℝ).comp (C q)),
    fun q => (ContinuousLinearMap.compL ℝ _ _ _ (C q).inverse).comp
      ((((ContinuousLinearMap.lsmul ℝ ℂ).comp (κ q)).flip).comp
        (((W (l (φ t (y q)))).restrictScalars ℝ).comp (C q))), fun q hq => ?_⟩
  have h1 := h.isInvertible_chartVector (E := E) hE hq
  exact ⟨fun v => h1.self_apply_inverse _, fun v d => h1.self_apply_inverse _⟩

omit [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Transport commutes with rotations when this holds in coordinates. -/
theorem apply_transport_eq {D D' : E →L[ℝ] Fin 3 → ℂ} (hD' : Function.Injective D')
    {R T I : E →L[ℝ] E} {N : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {l l' : (Fin 3 → ℂ) →L[ℂ] ℂ}
    {τ x x' : Fin 3 → ℂ} (hR : ∀ v, D' (R v) = N (D' v))
    (hT : ∀ v, D' (T v) = l (D v) • τ + l' (D v) • x' + D v 2 • ![0, 0, 1])
    (hI : ∀ v, D (I v) = l' (D v) • ![0, 0, 1] - D v 2 • x)
    (hN : N τ = 0 ∧ N x' = ![0, 0, 1] ∧ N ![0, 0, 1] = -x')
    (hl : l x = 0 ∧ l ![0, 0, 1] = 0 ∧ l' x = 1 ∧ l' ![0, 0, 1] = 0 ∧ x 2 = 0) (v : E) :
    R (T v) = T (I v) := by
  obtain ⟨h1, h2, h3⟩ := hN
  obtain ⟨h4, h5, h6, h7, h8⟩ := hl
  refine hD' ?_
  simp only [hR, hT, hI, map_add, map_sub, map_smul, h1, h2, h3, h4, h5, h6, h7, Pi.sub_apply,
    Pi.smul_apply, h8, smul_eq_mul]
  simp
  module

section Model

variable {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {t : ℝ}

variable {Ω : Set ℂ} {τ e : ℂ → Fin 3 → ℂ} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}

variable (h : IsFlatChart J₀ i φ U) (hu : IsBorderedCurve (J₀ t) i y) {p : S} (hp : (t, y p) ∈ U)
  {l : (Fin 3 → ℂ) →L[ℂ] ℂ} (hΩ : IsOpen Ω) (hl : l (φ t (y p)) ∈ Ω)
include h hu hp hΩ hl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Linear maps that are given in coordinates carry smooth fields to smooth functions. -/
private theorem contMDiffAt_clm_chartVector {A : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hA : ContDiffOn ℝ ∞ A Ω) {w : S → E} (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q => A (l (φ t (y q))) (chartVector (φ t) (y q) (w q))) p := by
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun q => l (φ t (y q))) p :=
    (l.restrictScalars ℝ).contMDiff.contMDiffAt.comp p ((h.contMDiffAt hp).comp p (hu.contMDiff p))
  have h2 := (ContinuousLinearMap.restrictScalarsL ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ℝ ℝ).contDiff
    |>.contDiffAt.comp _ (hA.contDiffAt (hΩ.mem_nhds hl))
  exact (h2.contMDiffAt.comp p h1).clm_apply (h.contMDiffAt_chartVector hp hw)

variable (hN : IsTurnModel Ω τ N W e) {R : S → E →L[ℝ] E}
  {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  (hR : IsModelTurn (φ t) {x | (t, x) ∈ U} l N W y R A)
include hN hR

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Rotations that are given by a model in coordinates. -/
theorem IsTurnModel.isRotationAt {Γ : ℂ → Fin 3 → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hΓ : HasDerivAt Γ (c • τ (l (φ t (y p)))) (l (φ t (y p))))
    (hΓy : ∀ᶠ q in 𝓝 p, φ t (y q) = Γ (l (φ t (y q))))
    (hb : p ∈ (𝓡∂ 2).boundary S → ∀ z, (∀ k, (z k).im = 0) →
      ∀ k, (N (l (φ t (y p))) z k).im = 0) : IsRotationAt (J₀ t) i y R p := by
  have hi : Function.Injective (chartVector (E := E) (φ t) (y p)) := h.injective_mfderiv _ hp
  have hR' (v : E) : chartVector (φ t) (y p) (R p v) =
    N (l (φ t (y p))) (chartVector (φ t) (y p) v) := (hR p hp).1 v
  have hJ (v : E) : chartVector (φ t) (y p) (structureAt (J₀ t) (y p) v) =
    Complex.I • chartVector (φ t) (y p) v := h.mfderiv_structure _ hp v
  refine ⟨fun w hw => ?_, fun v => ?_, fun v => hi ?_, fun v => hi ?_, fun hp' m hm v => ?_⟩
  · refine (h.contMDiffAt_inverse hp hu.finrank_eq (hu.contMDiff p) (contMDiffAt_clm_chartVector h
      hu hp hΩ hl hN.contDiffOn_turn hw)).congr_of_eventuallyEq ?_
    have hy : ContinuousAt (fun q => (t, y q)) p :=
      continuousAt_const.prodMk (hu.contMDiff p).continuousAt
    filter_upwards [hy.eventually (h.isOpen.mem_nhds hp)] with q hq
    refine congrArg (fun v => (⟨y q, v⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
    exact ((h.isInvertible_chartVector hu.finrank_eq hq).inverse_apply_eq.2
      ((hR q hq).1 (w q)).symm).symm
  · rw [h.mem_range_curveDeriv_iff hu hp hΓ hΓy, ← hi.eq_iff, hR', map_zero,
      hN.turn_eq_zero_iff _ hl]
    refine ⟨fun ⟨a, ha⟩ => ⟨a / c, ?_⟩, fun ⟨a, ha⟩ => ⟨a * c, ?_⟩⟩
    · rw [ha, smul_smul, div_mul_cancel₀ a hc]
    · rw [ha, smul_smul]
  · rw [hR', hR', hR', hN.turn_cube _ hl, map_neg, hR']
  · rw [hR', hJ, hJ, map_smul, hR']
  · have hd := (hu.isSmoothEmbedding.contMDiff m).mdifferentiableAt (by simp)
    obtain ⟨v', hv'⟩ := h.exists_threefoldDeriv_eq (hm ▸ hp) hd (hu.injective_threefoldDeriv m)
      (hb hp' _ fun k => h.im_apply_mfderiv (hm ▸ hp) ((h.contMDiffAt (hm ▸ hp)).mdifferentiableAt
        (by simp)).hasMFDerivAt hd v k)
    rw [hm] at hv'
    refine ⟨v', hi ?_⟩
    rw [map_neg, hR', hR', hR', hv', hN.turn_cube _ hl, neg_neg]
    rfl

/-- Terms of order zero that are given by a model in coordinates. -/
theorem IsTurnModel.isTermAt : IsTermAt (J₀ t) y (fun q => -(R q).comp (R q)) A p := by
  have hi : Function.Injective (chartVector (E := E) (φ t) (y p)) := h.injective_mfderiv _ hp
  have hR' (v : E) : chartVector (φ t) (y p) (R p v) =
    N (l (φ t (y p))) (chartVector (φ t) (y p) v) := (hR p hp).1 v
  have hA' := (hR p hp).2
  have hJ (v : E) : chartVector (φ t) (y p) (structureAt (J₀ t) (y p) v) =
    Complex.I • chartVector (φ t) (y p) v := h.mfderiv_structure _ hp v
  refine ⟨fun w hw d => ?_, fun v d => ⟨hi ?_, hi ?_⟩⟩
  · have h1 : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2) ∞ (fun v : TangentBundle (𝓡∂ 2) S => v.1) ⟨p, d⟩ :=
      Bundle.contMDiff_proj _ _
    have h2 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
        (⟨y v.1, curveDeriv (E := E) y v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ⟨p, d⟩ :=
      hu.contMDiff.contMDiff_tangentMap (m := ∞) (by simp) _
    have h3 := h.contMDiffAt_chartVector (q₀ := (⟨p, d⟩ : TangentBundle (𝓡∂ 2) S)) hp h2
    have h4 := (contMDiffAt_clm_chartVector h hu hp hΩ hl hN.contDiffOn_term hw).comp
      (⟨p, d⟩ : TangentBundle (𝓡∂ 2) S) h1
    let C : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) := (ContinuousLinearMap.lsmul ℝ ℂ).comp
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (l.restrictScalars ℝ))
    have h5 := C.contMDiff.contMDiffAt.comp (⟨p, d⟩ : TangentBundle (𝓡∂ 2) S) h3
    refine (h.contMDiffAt_inverse (q₀ := (⟨p, d⟩ : TangentBundle (𝓡∂ 2) S)) hp hu.finrank_eq
      ((hu.contMDiff p).comp (⟨p, d⟩ : TangentBundle (𝓡∂ 2) S) h1)
        (h5.clm_apply h4)).congr_of_eventuallyEq ?_
    have hy : ContinuousAt (fun q => (t, y q)) p :=
      continuousAt_const.prodMk (hu.contMDiff p).continuousAt
    filter_upwards [h1.continuousAt.eventually (hy.eventually (h.isOpen.mem_nhds hp))] with v hv
    refine congrArg (fun e => (⟨y v.1, e⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
    exact ((h.isInvertible_chartVector hu.finrank_eq hv).inverse_apply_eq.2
      ((hR v.1 hv).2 (w v.1) v.2).symm).symm
  · simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg, hR', hA', map_smul,
      hN.turn_term _ hl, smul_neg, neg_neg]
  · rw [map_neg, hJ, hA', hA', hu.isHolomorphic, hJ, map_smul, smul_eq_mul, map_mul, Complex.conj_I,
      smul_smul, neg_mul, neg_smul]

end Model

section Glue

variable {J' : ℝ → EndoField E X} {y : ℝ → S → X} {K : Set S} {Θ Θ' : ℝ → S → E →L[ℝ] E}
  {v : ℝ → BareMap (range i)} {φ : ∀ e, S → (v e).carrier} {ψ : ∀ e, (v e).carrier → S}
  {I : S → E →L[ℝ] E} {W : ∀ e, Set (v e).carrier} {R₁ : ∀ e, (v e).carrier → E →L[ℝ] E}
  {A₁ : ∀ e, (v e).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- **Rotations along nearby curves.**  On the parts `W e` of the curves `v e` rotations with terms
of order zero are given; over the rest the curves are near the curve `y 0` with the rotation `I`. -/
theorem IsTransport.exists_turn [FiniteDimensional ℝ E] (hT : IsTransport J' i 0 y K Θ Θ')
    (hK : IsCompact K) (hu : IsBorderedCurve (J' 0) i (y 0))
    (hv : ∀ᶠ e in 𝓝[>] 0, IsBorderedCurve (J' e) i (v e).toFun)
    (hφ : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ e) p ∧
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ e) (φ e p) ∧
      (∀ᶠ q in 𝓝 p, ψ e (φ e q) = q ∧ (v e).toFun (φ e q) = y e q ∧
        (φ e q ∈ (𝓡∂ 2).boundary (v e).carrier ↔ q ∈ (𝓡∂ 2).boundary S)) ∧
      ∀ᶠ q in 𝓝 (φ e p), φ e (ψ e q) = q)
    (hI : ∀ p ∈ interior K, IsRotationAt (J' 0) i (y 0) I p)
    (hW : ∀ᶠ e in 𝓝[>] 0, IsOpen (W e) ∧ W e ∪ φ e '' interior K = univ ∧
      ∀ q ∈ W e, IsRotationAt (J' e) i (v e).toFun (R₁ e) q ∧
        IsTermAt (J' e) (v e).toFun (fun p => -(R₁ e p).comp (R₁ e p)) (A₁ e) q)
    (hc : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K, φ e p ∈ W e →
      (∀ a, R₁ e (φ e p) (Θ e p a) = Θ e p (I p a)) ∧ A₁ e (φ e p) = 0) :
    ∃ (R : ∀ e, (v e).carrier → E →L[ℝ] E)
      (A : ∀ e, (v e).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (∀ e, ∀ q ∈ W e, R e q = R₁ e q ∧ A e q = A₁ e q) ∧
      (∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K, (∀ a, R e (φ e p) (Θ e p a) = Θ e p (I p a)) ∧ A e (φ e p) = 0) ∧
      ∀ᶠ e in 𝓝[>] 0, IsBoundaryRotation (J' e) i (v e).toFun (R e) ∧
        A e ∈ bundlePotentials (J' e) (v e).toFun fun p => -(R e p).comp (R e p) := by
  classical
  let R (e : ℝ) (q : (v e).carrier) : E →L[ℝ] E := if q ∈ W e then R₁ e q else
    (Θ e (ψ e q)).comp ((I (ψ e q)).comp (Θ' e (ψ e q)))
  let A (e : ℝ) (q : (v e).carrier) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    if q ∈ W e then A₁ e q else 0
  have hRA : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K,
      (∀ a, R e (φ e p) (Θ e p a) = Θ e p (I p a)) ∧ A e (φ e p) = 0 := by
    have h1 : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ K, ∀ a, Θ' e p (Θ e p a) = a :=
      nhdsWithin_le_nhds (hK.eventually_forall_of_forall_eventually (P := fun e p => ∀ a,
        Θ' e p (Θ e p a) = a) fun p hp => (hT.symm_apply p hp).mono fun q hq a => (hq a).1)
    filter_upwards [h1, hφ, hc] with e h1 h2 h3 p hp
    by_cases h : φ e p ∈ W e
    · simp only [R, A, if_pos h]
      exact h3 p hp h
    · simp only [R, A, if_neg h, (h2 p hp).2.2.1.self_of_nhds.1, ContinuousLinearMap.comp_apply,
        h1 p hp, implies_true, and_self]
  refine ⟨R, A, fun e q hq => ⟨if_pos hq, if_pos hq⟩, hRA, ?_⟩
  filter_upwards [hT.eventually_isCommonPart hK hu.contMDiff (hv.mono fun e he => he.contMDiff) hφ
    (hRA.mono fun e he p hp => (he p hp).1), hW, hv, hRA] with e h1 ⟨h2, h3, h4⟩ h5 h6
  have h7 (q : (v e).carrier) (hq : q ∉ W e) : ∃ p ∈ interior K, φ e p = q :=
    (h3.symm ▸ mem_univ q : q ∈ W e ∪ φ e '' interior K).resolve_left hq
  refine ⟨isBoundaryRotation_of_forall fun q => ?_, mem_bundlePotentials_of_forall fun q => ?_⟩
  · by_cases hq : q ∈ W e
    · refine (h4 q hq).1.congr ?_
      filter_upwards [h2.mem_nhds hq] with q hq
      exact if_pos hq
    · obtain ⟨p, hp, rfl⟩ := h7 q hq
      exact h1.isRotationAt hu h5.injective hp (hI p hp)
  · by_cases hq : q ∈ W e
    · refine (h4 q hq).2.congr ?_ ?_
      · simp only [R, if_pos hq]
      · filter_upwards [h2.mem_nhds hq] with q hq
        exact if_pos hq
    · obtain ⟨p, hp, rfl⟩ := h7 q hq
      have hpK := interior_subset hp
      refine (isTermAt_zero (π := fun p => -(R e p).comp (R e p)) (h5.contMDiff _)).congr rfl ?_
      have h8 : ∀ᶠ q in 𝓝 (φ e p), ψ e q ∈ K := (h1.contMDiffAt_inv p hpK).continuousAt.eventually
        (by rw [h1.inv_map p hpK]; exact mem_interior_iff_mem_nhds.1 hp)
      filter_upwards [h1.map_inv p hpK, h8] with q hq hqK
      rw [← hq, (h6 _ hqK).2]
      rfl

end Glue

end BareCurves

end
