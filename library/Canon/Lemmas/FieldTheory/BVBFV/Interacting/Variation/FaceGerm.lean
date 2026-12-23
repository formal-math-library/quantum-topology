/-
Boundary faces depend only on the germ of the propagator on the diagonal of the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.Faces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapsedFactors

/-!
# The germ that a boundary face sees

The integrand of a collapse at a boundary point tends to a limit which is blind to corrections of
the forms on the edges that are, near the pair of the point with itself and off the diagonal,
smooth forms whose pull-back to the diagonal of the boundary vanishes there.  So the form of a
boundary face depends only on the propagator up to such corrections: forms that vanish near the
diagonal of the boundary, and smooth forms that satisfy the boundary conditions of a propagator.

## Main definitions

* `BVBFV.IsNegligibleAt`: the corrections a face at a point does not see.

## Main results

* `BVBFV.variedFaceForm_congr_of_negligible`: **the form of a face with forms on the edges.**
* `BVBFV.boundaryFaceForm_congr_of_negligible`: **the form of a face of a theory.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A correction that a collapse at the boundary point `y` does not see: near the pair of
`incl y` with itself and off the diagonal it is a smooth form, whose pull-back to the diagonal of
the boundary vanishes at `y`. -/
def IsNegligibleAt (y : P.N) {q : ℕ} (δ : P.PairForm q) : Prop :=
  ∃ γ : P.PairForm q, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
      from γ (P.incl y, P.incl y)).compContinuousLinearMap
        ((inclDeriv P y).prod (inclDeriv P y)) = 0 ∧
    ∀ᶠ z in 𝓝 (P.incl y, P.incl y), z.1 ≠ z.2 → δ z = γ z

/-- A correction which vanishes near the diagonal of the boundary is negligible. -/
theorem isNegligibleAt_of_eventually_eq_zero {y : P.N} {q : ℕ} {δ : P.PairForm q}
    (h : ∀ᶠ z in 𝓝 (P.incl y, P.incl y), z.1 ≠ z.2 → δ z = 0) : IsNegligibleAt y δ :=
  ⟨0, Manifold.isSmoothForm_zero, ContinuousAlternatingMap.ext fun _ => rfl, h⟩

/-- A smooth form with vanishing pull-back to the diagonal of the boundary is negligible. -/
theorem isNegligibleAt_of_isSmoothForm {y : P.N} {q : ℕ} {δ : P.PairForm q}
    (hδ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ)
    (h : (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
      from δ (P.incl y, P.incl y)).compContinuousLinearMap
        ((inclDeriv P y).prod (inclDeriv P y)) = 0) : IsNegligibleAt y δ :=
  ⟨δ, hδ, h, .of_forall fun _ _ => rfl⟩

/-- Equal families of mapped lists have their members in common. -/
theorem exists_forall_eq_of_map_eq {T J J' X : Type*} [Nonempty T] {L : List J} {L' : List J'}
    {f : T → J → X} {g : T → J' → X} (h : ∀ t, L.map (f t) = L'.map (g t)) {j : J} (hj : j ∈ L) :
    ∃ j' ∈ L', ∀ t, f t j = g t j' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hlen : L.length = L'.length := by simpa using congrArg List.length (h t₀)
  refine ⟨L'[i]'(hlen ▸ hi), List.getElem_mem _, fun t => ?_⟩
  have := List.getElem_of_eq (h t) (i := i) (by simpa using hi)
  simpa using this

variable {k' : ℕ} {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
  {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

/-- A place of the internal product: a bulk vertex, a boundary vertex, or the `A`-end of an
edge. -/
abbrev InternalSlot (V : Interaction n P.M ι) (G : GaugeData n P.M P.N)
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point) : Type :=
  Fin (k' + 1) ⊕ Fin (boundaryCount G S) ⊕ HalfEdge V G τ S

/-- The places of the internal product, in order. -/
abbrev internalSlots (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    List (InternalSlot V G τ S) :=
  ((List.finRange (k' + 1)).map Sum.inl ++
      (List.finRange (boundaryCount G S)).map fun b => Sum.inr (Sum.inl b)) ++
    ((insertionList V G τ S).filter (isInternalHead Pj)).map fun h => Sum.inr (Sum.inr h)

/-- The internal factor at a place, pulled back to a collapse. -/
def collapsedSlotForm (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (y : P.N) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) :
    InternalSlot V G τ S → HomForm (FaceSpace n k' (boundaryCount G S))
  | Sum.inl v => HomForm.comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S))
      ⟨(V.coeffAt (τ v) ((collapsePoints G y t (0, u)).1 v)).1,
        (V.coeffAt (τ v) ((collapsePoints G y t (0, u)).1 v)).2.compContinuousLinearMap
          ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩
      (collapseDeriv G y t (0, u))
  | Sum.inr (Sum.inl b) => HomForm.comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S))
      ⟨(boundaryForm ((boundaryPositions G S).get b) ((collapsePoints G y t (0, u)).2 b)).1,
        (boundaryForm ((boundaryPositions G S).get b)
          ((collapsePoints G y t (0, u)).2 b)).2.compContinuousLinearMap
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩
      (collapseDeriv G y t (0, u))
  | Sum.inr (Sum.inr h) => ⟨(η h).1,
      ((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
            [⋀^Fin (η h).1]→L[ℝ] ℝ
          from (η h).2 (h.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2,
            ((Pj h).getD h).point (collapsePoints G y t (0, u)).1
              (collapsePoints G y t (0, u)).2)).compContinuousLinearMap
        ((h.pointDeriv (collapsePoints G y t (0, u)).2).prod
          (((Pj h).getD h).pointDeriv (collapsePoints G y t (0, u)).2))).compContinuousLinearMap
        (collapseDeriv G y t (0, u))⟩

/-- The pulled-back internal factors, listed by places. -/
theorem map_internalFactorsWith_eq (η : HalfEdge V G τ S → Σ q, P.PairForm q) (y : P.N) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) :
    (internalFactorsWith η Pj (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2).map (fun f =>
      (⟨f.1.1, f.1.2.compContinuousLinearMap (collapseDeriv G y t (0, u))⟩ :
        HomForm (FaceSpace n k' (boundaryCount G S)))) =
      (internalSlots Pj).map (collapsedSlotForm η Pj y t u) := by
  simp only [internalFactorsWith_eq_append, vertexFactors, internalSlots, List.map_append,
    List.map_map]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl List.map_map) rfl

variable {η : HalfEdge V G τ S → Σ q, P.PairForm q} (hincl : G.incl = P.incl)
  (hη : ∀ h, IsSmoothOnTwoPoints P (η h).2) {inA : Bool}
  (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hPj : IsJoining V G τ S Pj) {y : P.N}
  {u : ConfigurationVector n k' (boundaryCount G S)}
  (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S))

include hincl hη hS hPj hu

/-- Each internal factor of a collapse has a limit at scale zero. -/
theorem exists_tendsto_collapsedSlotForm {j : InternalSlot V G τ S}
    (hj : j ∈ internalSlots Pj) :
    ∃ H, TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => collapsedSlotForm η Pj y t u j) H := by
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph hη hS hPj
  choose F hF using fun g => (Γ.smooth_eta g).2 (P.incl y)
  let ft : ℝ → Γ.Index → HomForm (FaceSpace n k' (boundaryCount G S)) := fun t i =>
    HomForm.comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S))
      ⟨Γ.degree i, Γ.factorValue G.incl (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2 i⟩
      (collapseDeriv G y t (0, u))
  have hmap : ∀ t, (internalSlots Pj).map (collapsedSlotForm η Pj y t u) =
      Γ.indexList.map (ft t) := fun t => by
    rw [← map_internalFactorsWith_eq, hΓ, List.map_map]
    rfl
  obtain ⟨i, -, hi⟩ := exists_forall_eq_of_map_eq hmap hj
  obtain ⟨a, ha⟩ := exists_tendsto_actualForm hincl hu.1 Γ hF
    (fun g => pointPosition_ne_of_mem_relativeDomain hu (Γ.edge_ne g)) i
  refine ⟨⟨Γ.degree i, a⟩, (tendstoFactor_mk ha).congr ?_⟩
  have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
      extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
    (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
      (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
  rw [hi t]
  exact congrArg (Sigma.mk (Γ.degree i)) (Γ.factorValue_comp_collapseDeriv hincl y t u ht i).symm

omit hη hS hPj in
/-- The two ends of an edge lie apart at small positive scales. -/
theorem eventually_collapseMap_ne {a a' : FacePoint k' (boundaryCount G S)} (hne : a ≠ a') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), collapseMap y G t a ((0 : EuclideanSpace ℝ (Fin n)), u) ≠
      collapseMap y G t a' ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  have hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := mem_extChartAt_source _
  set w : FaceSpace n k' (boundaryCount G S) := ((0 : EuclideanSpace ℝ (Fin n)), u)
  have hA := heightLinear_injective (collapseHeight_pos hy).ne' (boundaryFrame_bijective hy).1
    (collapseDrift P y y)
  have hlim : Tendsto (fun t => pointPosition a (normalise (collapseCoord y y G t) w).2.2 -
      pointPosition a' (normalise (collapseCoord y y G t) w).2.2) (𝓝[>] 0)
      (𝓝 (pointPosition a (collapseAction P y y u) - pointPosition a' (collapseAction P y y u))) :=
    ((((contDiff_pointPosition (r := 0) a).sub (contDiff_pointPosition (r := 0) a')).continuous.comp
      (continuous_snd.comp continuous_snd)).tendsto _).comp
        (tendsto_normalise_collapse (y₀ := y) hy hincl hu.1)
  have h0 : pointPosition a (collapseAction P y y u) - pointPosition a' (collapseAction P y y u) ≠
      0 := sub_ne_zero.2 fun h => by
    simp only [collapseAction, pointPosition_relativeAffine, sub_left_inj] at h
    exact pointPosition_ne_of_mem_relativeDomain hu hne (hA h)
  filter_upwards [eventually_collapseMap_eq (y := y) hincl hu.1, hlim.eventually_ne h0,
    eventually_collapseScale_pos (y₀ := y) hy hincl hu.1] with t ht htne hts heq
  obtain ⟨hta, hea⟩ := (ht a).self_of_nhds
  obtain ⟨hta', hea'⟩ := (ht a').self_of_nhds
  rw [hea, hea'] at heq
  have h := congrArg (extChartAt (𝓡∂ (n + 1)) (P.incl y)) heq
  rw [PartialEquiv.right_inv _ hta, PartialEquiv.right_inv _ hta'] at h
  simp only [masterPoint, add_right_inj] at h
  refine htne (sub_eq_zero.2 (smul_right_injective _ ?_ h))
  exact hts.ne'

omit hη hS in
/-- At scale zero a negligible correction on an edge vanishes. -/
theorem tendsto_collapsedCorrection {h h' : HalfEdge V G τ S} (hh : Pj h = some h') {q : ℕ}
    {δ : P.PairForm q} (hδ : IsNegligibleAt y δ) :
    Tendsto (fun t : ℝ =>
      ((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
          from δ (h.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2,
            h'.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2)
        ).compContinuousLinearMap ((h.pointDeriv (collapsePoints G y t (0, u)).2).prod
          (h'.pointDeriv (collapsePoints G y t (0, u)).2))).compContinuousLinearMap
        (collapseDeriv G y t (0, u))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨γ, hγ, h0, hev⟩ := hδ
  set w : FaceSpace n k' (boundaryCount G S) := ((0 : EuclideanSpace ℝ (Fin n)), u)
  have hpair := (tendstoWithDeriv_collapse (y := y) hincl hu.1 h.vertex).prodMk
    (tendstoWithDeriv_collapse (y := y) hincl hu.1 h'.vertex)
  have hlim := hpair.tendsto_pullback (η := γ)
    (((hγ (P.incl y, P.incl y)).continuousOn _ (mem_extChartAt_target _)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin _))
  have hzero : (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin q]→L[ℝ] ℝ from γ (P.incl y, P.incl y)).compContinuousLinearMap
      (((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k'
          (boundaryCount G S))))) = 0 := by
    ext v
    exact DFunLike.congr_fun h0 (Prod.fst ∘ v)
  refine (hzero ▸ hlim).congr' ?_
  have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
      extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
    (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
      (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb), hpair.1.eventually hev,
    eventually_collapseMap_ne hincl hu (y := y) ((hPj h h' hh).2.vertex_ne)] with t ht hδt hne
  have hpt : ∀ g : HalfEdge V G τ S,
      g.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2 =
        collapseMap y G t g.vertex w := fun g => by
    rw [HalfEdge.point_eq]
    rcases g.vertex with v | b
    · rfl
    · simp [configurationPoint, collapseMap, FaceGraph.movingPoint, hincl, w]
  have hd : ∀ g : HalfEdge V G τ S,
      (g.pointDeriv (collapsePoints G y t (0, u)).2).comp (collapseDeriv G y t (0, u)) =
        (show FaceSpace n k' (boundaryCount G S) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, FaceSpace n k' (boundaryCount G S)) (𝓡∂ (n + 1))
            (collapseMap y G t g.vertex) w) := fun g => by
    rw [HalfEdge.pointDeriv_eq, configurationPointDeriv_comp_collapseDeriv hincl y t u ht]
  rw [hpt, hpt, hδt hne]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin q]→L[ℝ] ℝ from γ (collapseMap y G t h.vertex w, collapseMap y G t h'.vertex w))
    (funext fun i => Prod.ext (DFunLike.congr_fun (hd h) (v i)).symm
      (DFunLike.congr_fun (hd h') (v i)).symm)

/-- **The limit of the integrand does not see negligible corrections.** -/
theorem limUnder_faceIntegrandWith_add {δ : ∀ h, P.PairForm (η h).1}
    (hδ : ∀ h, isInternalHead Pj h = true → IsNegligibleAt y (δ h)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun t =>
        faceIntegrandWith (fun h => ⟨(η h).1, (η h).2 + δ h⟩) Pj y v t u) =
      limUnder (𝓝[>] (0 : ℝ)) fun t => faceIntegrandWith η Pj y v t u := by
  have hex : ∀ j, ∃ H, j ∈ internalSlots Pj →
      TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => collapsedSlotForm η Pj y t u j) H := fun j => by
    by_cases hj : j ∈ internalSlots Pj
    · obtain ⟨H, hH⟩ := exists_tendsto_collapsedSlotForm hincl hη hS hPj (y := y) hu hj
      exact ⟨H, fun _ => hH⟩
    · exact ⟨⟨0, 0⟩, fun h => absurd h hj⟩
  choose H hH using hex
  have hH' : ∀ j ∈ internalSlots Pj, TendstoFactor (𝓝[>] (0 : ℝ))
      (fun t => collapsedSlotForm (fun h => ⟨(η h).1, (η h).2 + δ h⟩) Pj y t u j) (H j) := by
    rintro (a | b | h) hj
    · exact hH _ hj
    · exact hH _ hj
    · have hh : isInternalHead Pj h = true := by
        simp only [internalSlots, List.mem_append, List.mem_map, List.mem_filter] at hj
        rcases hj with (⟨x, -, hx⟩ | ⟨x, -, hx⟩) | ⟨x, ⟨-, hx'⟩, hx⟩
        · simp at hx
        · simp at hx
        · obtain rfl : x = h := by simpa using hx
          exact hx'
      obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hh).1
      obtain ⟨d, a, a₀, h1, h2, h3⟩ := hH (Sum.inr (Sum.inr h)) hj
      obtain ⟨t₀, ht₀⟩ := h3.exists
      obtain rfl : (η h).1 = d := congrArg Sigma.fst ht₀
      have hz := tendsto_collapsedCorrection hincl hPj hu hh' (hδ h hh)
      refine ⟨(η h).1, fun t => a t + ((show (EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (η h).1]→L[ℝ] ℝ
          from δ h (h.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2,
            h'.point (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2)
        ).compContinuousLinearMap ((h.pointDeriv (collapsePoints G y t (0, u)).2).prod
          (h'.pointDeriv (collapsePoints G y t (0, u)).2))).compContinuousLinearMap
        (collapseDeriv G y t (0, u)), a₀, by simpa using h1.add hz, h2, ?_⟩
      filter_upwards [h3] with t ht
      refine congrArg (Sigma.mk (η h).1) ?_
      rw [← eq_of_heq (Sigma.mk.inj ht).2, show (Pj h).getD h = h' by rw [hh']; rfl]
      ext v
      rfl
  refine Tendsto.limUnder_eq ?_
  have h1 := fun (φ : HalfEdge V G τ S → Σ q, P.PairForm q) (t : ℝ) =>
    (show faceIntegrandWith φ Pj y v t u = wedgeValue ((internalSlots Pj).map
      (collapsedSlotForm φ Pj y t u)) (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i))
      by rw [faceIntegrandWith, ← map_internalFactorsWith_eq])
  simp only [h1]
  rw [(tendsto_wedgeValue_map (internalSlots Pj) hH _).limUnder_eq]
  exact tendsto_wedgeValue_map (internalSlots Pj) hH' _

end BVBFV

namespace BVBFV

variable {n k' : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hincl : G.incl = P.incl) {inA : Bool}
  (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hPj : IsJoining V G τ S Pj)

include hincl hS hPj

/-- **The form of a face does not see negligible corrections on its edges.** -/
theorem variedFaceForm_congr_of_negligible {η : HalfEdge V G τ S → Σ q, P.PairForm q}
    (hη : ∀ h, IsSmoothOnTwoPoints P (η h).2) {δ : ∀ h, P.PairForm (η h).1}
    (hδ : ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ), ∀ h, isInternalHead Pj h = true →
      IsNegligibleAt y (δ h)) (oN : Manifold.Orientation (𝓡 n) P.N) (q : ℕ) :
    variedFaceForm (fun h => ⟨(η h).1, (η h).2 + δ h⟩) Pj oN inA q =
      variedFaceForm η Pj oN inA q := by
  funext y
  by_cases hy : y ∈ bif inA then G.aPart else G.aPartᶜ
  · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
    refine congrArg (fun f => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from formOfValues f))
      (funext fun v => congrArg _ ?_)
    exact setIntegral_congr_fun isOpen_relativeDomain.measurableSet fun u hu =>
      limUnder_faceIntegrandWith_add hincl hη hS hPj hu (hδ y hy) v
  · exact (if_neg hy).trans (if_neg hy).symm

/-- **The form of a boundary face depends only on the germ of the propagator on the diagonal of
the boundary**, up to negligible corrections. -/
theorem boundaryFaceForm_congr_of_negligible {η η' : P.PairForm n}
    (hη : IsSmoothOnTwoPoints P η) (hη' : IsSmoothOnTwoPoints P η')
    (hδ : ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ), IsNegligibleAt y (η' - η))
    (oN : Manifold.Orientation (𝓡 n) P.N) :
    boundaryFaceForm V { G with eta := η' } S τ Pj oN inA =
      boundaryFaceForm V { G with eta := η } S τ Pj oN inA := by
  rcases isEmpty_or_nonempty P.N with hN | ⟨⟨y₁⟩⟩
  · exact funext fun y => isEmptyElim y
  rw [boundaryFaceForm_with_eta hincl hS hPj η' hη' oN y₁,
    boundaryFaceForm_with_eta hincl hS hPj η hη oN y₁,
    ← variedFaceForm_congr_of_negligible hincl hS hPj (η := fun _ => ⟨n, η⟩) (fun _ => hη)
      (δ := fun _ => η' - η) (fun y hy _ _ => hδ y hy) oN]
  simp only [add_sub_cancel]
  rfl

end BVBFV
