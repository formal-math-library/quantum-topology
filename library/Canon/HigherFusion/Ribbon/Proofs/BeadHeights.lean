import Canon.HigherFusion.Ribbon.Proofs.BeadModel
import Canon.HigherFusion.Ribbon.Proofs.TimesRetraction
import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.TangleGeneral.Continuous.Proofs.Model

/-!
# Heights of tangles with beads given by functions of the times

The height of a family of tangles with beads is smooth when near each point it is the restriction
of a smooth function of the times and the parameter whose derivative is positive on the upward
directions at the beads.  With smoothness only along the fibres these are germs of heights; they
pull back along continuous maps of parameters and are extended from open sets of parameters.

## Main definitions

* `HigherFusion.Bead.timesDirection`: a Euclidean vector as a vector of times.
* `HigherFusion.Bead.IsHeight`: a function agrees with the height and rises at the beads.
* `HigherFusion.Bead.IsSmoothHeight`: smooth heights.
* `HigherFusion.Bead.IsSmoothBeadFamily`: the smooth families of tangles with beads.
* `HigherFusion.Bead.HasHeightGerms`: germs of heights smooth along fibres.

## Main results

* `HigherFusion.Bead.HasHeightGerms.comp`
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace HigherFusion.Bead

/-- The space of times, as coordinates without heights. -/
abbrev Times : Type :=
  (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)

/-- A Euclidean vector as a vector of times. -/
def timesDirection : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)) →L[ℝ] Times :=
  (projLinear (2 + 1) 0).comp (ofEuclid (2 + 1))

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P P' : Type}

/-- At the point `q` of a family the height is `H` and at a bead `H` rises along the upward
directions. -/
def IsHeight (c : ℕ) (v : P → TangMember (beadPlane S) K) (H : Times × P → ℝ) (q : Times × P) :
    Prop :=
  ∀ z, (v q.2).label (inclLinear (2 + 1) 0 q.1) = some z → z.1.1.2 = H q ∧
    (IsMiddle c z.1.1.2 → ∀ w, IsUpwardVector z.1.2 w → 0 < fibreDeriv H q (timesDirection w))

/-- A family over an extended simplex has a smooth height when near each point it is a smooth
function of times and parameter, rising at the beads. -/
def IsSmoothHeight (c : ℕ) {l : ℕ} (v : ExtSimplex l → TangMember (beadPlane S) K) : Prop :=
  ∀ p ∈ timesTotal v, ∃ (N : Set (Times × (Fin (l + 1) → ℝ)))
    (H : Times × (Fin (l + 1) → ℝ) → ℝ), IsOpen N ∧ (p.1, p.2.1) ∈ N ∧ ContDiffOn ℝ ∞ H N ∧
      ∀ q : Times × ExtSimplex l, (q.1, q.2.1) ∈ N → IsHeight c v (fun x ↦ H (x.1, x.2.1)) q

/-- A smooth family of tangles with beads: a smooth family of labelled tangles with beads and a
smooth height. -/
def IsSmoothBeadFamily (c : ℕ) {l : ℕ} (v : ExtSimplex l → TangMember (beadPlane S) K) : Prop :=
  (tangModel (beadPlane S) K).IsSmooth v ∧ IsBeadFamily c v ∧ IsSmoothHeight c v

variable [TopologicalSpace P] [TopologicalSpace P']

/-- A family has germs of heights when near each point its height is a function smooth along
fibres, rising at the beads. -/
def HasHeightGerms (c : ℕ) (v : P → TangMember (beadPlane S) K) : Prop :=
  ∀ p ∈ timesTotal v, ∃ (W : Set (Times × P)) (H : Times × P → ℝ),
    IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres H W ∧ ∀ q ∈ W, IsHeight c v H q

/-- Germs of heights pull back along continuous maps of parameters. -/
theorem HasHeightGerms.comp {v : P → TangMember (beadPlane S) K} (hv : HasHeightGerms c v)
    (φ : C(P', P)) : HasHeightGerms c (v ∘ φ) := fun p hp ↦ by
  obtain ⟨W, H, hW, hpW, hH, hHv⟩ := hv (p.1, φ p.2) hp
  exact ⟨{q | (q.1, φ q.2) ∈ W}, fun q ↦ H (q.1, φ q.2),
    hW.preimage (continuous_fst.prodMk (φ.continuous.comp continuous_snd)), hpW,
    hH.pullback φ.continuous, fun q hq ↦ hHv _ hq⟩

/-- An upward vector of a label is tangent to the times of the family. -/
theorem timesDirection_mem_span {v : P → TangMember (beadPlane S) K} (hv : IsTangFamily v)
    {q : Times × P} {z : PathSpace (beadPlane S)}
    (hz : (v q.2).label (inclLinear (2 + 1) 0 q.1) = some z)
    {w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))} (hw : IsUpwardVector z.1.2 w) :
    timesDirection w ∈
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ timesTotal v} q.1) := by
  obtain ⟨u, hu, hu0, -⟩ := hw
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  obtain ⟨γ, hγ, hadm⟩ := hv.exists_label
  have hp : inclLinear (2 + 1) 0 q.1 ∈ (v q.2).base.union := hv.mem_union hz
  have hzγ := hadm ⟨(inclLinear (2 + 1) 0 q.1, q.2), hp⟩
  obtain rfl := Option.some_injective _ (hz.symm.trans hzγ.1)
  obtain ⟨V, hV, hPV⟩ := isStarProjection_iff_eq_starProjection.1 ((γ _).1.2 0).2.1
  have hVe : V = ((Submodule.span ℝ (tangentConeAt ℝ (v q.2).base.union
      (inclLinear (2 + 1) 0 q.1))).map (toEuclid (2 + 1)).toLinearMap)ᗮ := by
    rw [← hzγ.2, RealGrassmannian.toSubmodule, hPV, Submodule.range_starProjection]
  have hw' : w ∈ Vᗮ := by
    refine (Submodule.starProjection_apply_eq_zero_iff V).1 ?_
    rw [← hPV, ← hu0]
    exact (hu 0).2
  rw [hVe, Submodule.orthogonal_orthogonal] at hw'
  obtain ⟨a, ha, rfl⟩ := hw'
  have ha' : a ∈ paramTangent (G.part 0) (paramIncl 0 q) := by
    rw [paramTangent, paramIncl_eq, fibre_part_eq_union G hG q.2]
    exact ha
  rw [paramTangent_paramIncl hM.eq_zero] at ha'
  obtain ⟨b, hb, rfl⟩ := ha'
  have hset : {e | (e, q.2) ∈ paramIncl 0 ⁻¹' G.part 0} =
      {e | (e, q.2) ∈ timesTotal v} := Set.ext fun e ↦ by
    change paramIncl 0 (e, q.2) ∈ G.part 0 ↔ _
    rw [paramIncl_eq]
    exact Set.ext_iff.1 (fibre_part_eq_union G hG q.2) _
  rw [← hset]
  have e : timesDirection ((toEuclid (2 + 1)).toLinearMap
      ((inclLinear (2 + 1) 0).toLinearMap b)) = b := ?_
  · rwa [e]
  change projLinear (2 + 1) 0 (ofEuclid (2 + 1) (toEuclid (2 + 1)
    (inclLinear (2 + 1) 0 b))) = b
  rw [ofEuclid_toEuclid, projLinear_inclLinear]
  exact funext fun j ↦ by simp [inclLinear]

omit [TopologicalSpace P] [TopologicalSpace P'] in
/-- A change of intervals alone keeps the height at a point. -/
theorem isHeight_congr_label {v v' : P → TangMember (beadPlane S) K} {H : Times × P → ℝ}
    {q : Times × P} (h : (v' q.2).label = (v q.2).label) (hq : IsHeight c v H q) :
    IsHeight c v' H q :=
  fun z hz ↦ hq z (h ▸ hz)

omit [TopologicalSpace P] [TopologicalSpace P'] in
/-- Functions that agree near the point along the fibre are heights there together. -/
theorem IsHeight.congr {v : P → TangMember (beadPlane S) K} {H H' : Times × P → ℝ}
    {q : Times × P} (h : (fun e ↦ H' (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ H (e, q.2))
    (hq : IsHeight c v H q) : IsHeight c v H' q := fun z hz ↦ by
  obtain ⟨h₁, h₂⟩ := hq z hz
  refine ⟨h₁.trans h.eq_of_nhds.symm, fun hm w hw ↦ ?_⟩
  change 0 < fderiv ℝ (fun e ↦ H' (e, q.2)) q.1 _
  rw [h.fderiv_eq]
  exact h₂ hm w hw

open Classical in
/-- A function on an open set of parameters, extended by zero. -/
def extendParam (U : Set P) (H : Times × U → ℝ) (q : Times × P) : ℝ :=
  if h : q.2 ∈ U then H (q.1, ⟨q.2, h⟩) else 0

omit [TopologicalSpace P'] in
/-- The extension from an open set of parameters is smooth along fibres. -/
theorem isSmoothAlongFibres_extendParam {U : Set P} (hU : IsOpen U) {W : Set (Times × U)}
    (hW : IsOpen W) {H : Times × U → ℝ} (hH : IsSmoothAlongFibres H W) :
    IsSmoothAlongFibres (extendParam U H) (Prod.map id Subtype.val '' W) := by
  have key : ∀ q : Times × U,
      (fun e ↦ extendParam U H (e, (q.2 : P))) = fun e ↦ H (e, q.2) := fun q ↦
    funext fun e ↦ dif_pos q.2.2
  refine ⟨?_, fun i ↦ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    change ContDiffAt ℝ ∞ (fun e ↦ extendParam U H (e, (q.2 : P))) q.1
    rw [key]
    exact hH.1 q hq
  · rintro _ ⟨q, hq, rfl⟩
    have hcont : ContinuousWithinAt
        ((fun x : Times × P ↦ iteratedFDeriv ℝ i (fun e ↦ extendParam U H (e, x.2)) x.1) ∘
          Prod.map id Subtype.val) W q := by
      refine ((hH.2 i) q hq).congr (fun x _ ↦ ?_) ?_ <;>
      · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, key]
    have he : Topology.IsOpenEmbedding (Prod.map id Subtype.val : Times × U → Times × P) :=
      Topology.IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal
    exact (he.continuousAt_iff.1 (hcont.continuousAt (hW.mem_nhds hq))).continuousWithinAt

/-- Germs of heights over an open set of parameters are germs of the whole family at its
points. -/
theorem HasHeightGerms.exists_of_open {v : P → TangMember (beadPlane S) K} {U : Set P}
    (hU : IsOpen U) (hv : HasHeightGerms c fun s : U ↦ v s) {p : Times × P}
    (hp : p ∈ timesTotal v) (hpU : p.2 ∈ U) :
    ∃ (W : Set (Times × P)) (H : Times × P → ℝ), IsOpen W ∧ p ∈ W ∧ (∀ q ∈ W, q.2 ∈ U) ∧
      IsSmoothAlongFibres H W ∧ ∀ q ∈ W, IsHeight c v H q := by
  obtain ⟨W, H, hW, hpW, hH, hHv⟩ := hv (p.1, ⟨p.2, hpU⟩) hp
  refine ⟨Prod.map id Subtype.val '' W, extendParam U H,
    IsOpenMap.id.prodMap hU.isOpenMap_subtype_val _ hW, ⟨_, hpW, rfl⟩, ?_,
    isSmoothAlongFibres_extendParam hU hW hH, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact q.2.2
  · rintro _ ⟨q, hq, rfl⟩ z hz
    obtain ⟨h₁, h₂⟩ := hHv q hq z hz
    refine ⟨h₁.trans (show extendParam U H (q.1, (q.2 : P)) = _ from dif_pos q.2.2).symm,
      fun hm w hw ↦ ?_⟩
    change 0 < fderiv ℝ (fun e ↦ extendParam U H (e, (q.2 : P))) q.1 _
    rw [show (fun e ↦ extendParam U H (e, (q.2 : P))) = fun e ↦ H (e, q.2) from
      funext fun e ↦ dif_pos q.2.2]
    exact h₂ hm w hw

end HigherFusion.Bead

end
