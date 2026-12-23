import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Map
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.ChangedJet
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen

/-!
# Parametrisations of members in coordinates

Near a point of a labelled family the members are parametrised in coordinates, around each of
their points, by a frame chart with a smooth retraction of the coordinates, and the first two
derivatives of the parametrisation and the jets of the last time in it are continuous in the
point.

## Main results

* `CobordismGeneral.FramedFunctions.exists_parametrisation`: the parametrisations.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- The second derivative of a map read along a plane through a point. -/
theorem fderiv_fderiv_add_comp {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] {f : W → U}
    {y : W} (hf : ContDiffAt ℝ ∞ f y) (ι : V →L[ℝ] W) (a a' : V) :
    fderiv ℝ (fderiv ℝ fun z ↦ f (y + ι z)) 0 a a' = fderiv ℝ (fderiv ℝ f) y (ι a) (ι a') := by
  have hy : y + ι 0 = y := by simp
  have h := fderiv_fderiv_comp (ξ := f) (c := fun z ↦ y + ι z) (x := 0)
    (hy.symm ▸ hf.of_le (WithTop.coe_le_coe.2 le_top))
    (contDiff_const.add ι.contDiff).contDiffAt a a'
  have h₁ : (fderiv ℝ fun z ↦ y + ι z) = fun _ ↦ ι :=
    funext fun z ↦ (ι.hasFDerivAt.const_add y).fderiv
  simpa [h₁, hy, Function.comp_def] using h

/-- The first two derivatives along continuously varying planes of a map smooth along fibres are
continuous. -/
theorem continuous_fderiv_plane {Y P : Type*} {T E : Type} [TopologicalSpace Y]
    [TopologicalSpace P] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {sec : T × P → E} {O : Set (T × P)} (hsec : IsSmoothAlongFibres sec O)
    (hO : IsOpen O) {c : Y → T × P} (hc : Continuous c) (hcO : ∀ q, c q ∈ O)
    {u : Y → Fin (n + 1) → T} (hu : Continuous u) :
    Continuous (fun q ↦ fderiv ℝ (fun z ↦ sec ((c q).1 + frameMap (u q) z, (c q).2)) 0) ∧
      Continuous (fun q ↦
        fderiv ℝ (fderiv ℝ fun z ↦ sec ((c q).1 + frameMap (u q) z, (c q).2)) 0) := by
  have hd : ∀ q, HasFDerivAt (fun z ↦ (c q).1 + frameMap (u q) z) (frameMap (u q)) 0 :=
    fun q ↦ hasFDerivAt_add_frameMap (c q) (u q)
  have h₁ : ∀ q, fderiv ℝ (fun z ↦ sec ((c q).1 + frameMap (u q) z, (c q).2)) 0 =
      (fibreDeriv sec (c q)).comp (frameMap (u q)) := fun q ↦
    (HasFDerivAt.comp (g := fun e ↦ sec (e, (c q).2)) (0 : Fin (n + 1) → ℝ)
      (by simpa using hsec.hasFDerivAt (hcO q)) (hd q)).fderiv
  have h₂ : ∀ q a a', fderiv ℝ (fderiv ℝ
      fun z ↦ sec ((c q).1 + frameMap (u q) z, (c q).2)) 0 a a' =
        fibreDeriv (fibreDeriv sec) (c q) (frameMap (u q) a) (frameMap (u q) a') := fun q a a' ↦
    fderiv_fderiv_add_comp (hsec.1 (c q) (hcO q)) (frameMap (u q)) a a'
  have hU : ∀ a, Continuous fun q ↦ frameMap (u q) a := fun a ↦ by
    simp only [frameMap_apply]
    fun_prop
  refine ⟨?_, continuous_clm_apply.2 fun a ↦ continuous_clm_apply.2 fun a' ↦
    (((((hsec.fibreDeriv hO).fibreDeriv hO).continuousOn.comp_continuous hc hcO).clm_apply
      (hU a)).clm_apply (hU a')).congr fun q ↦ (h₂ q a a').symm⟩
  simp only [h₁]
  exact continuous_clm_apply.2 fun a ↦
    ((hsec.fibreDeriv hO).continuousOn.comp_continuous hc hcO).clm_apply (hU a)

/-- A frame of full rank gives the affine plane through a point a retraction. -/
theorem exists_planeRetraction {T E : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ T) {u : Fin (n + 1) → T}
    (hinj : Function.Injective (frameMap u : (Fin (n + 1) → ℝ) →ₗ[ℝ] T)) (π : E →L[ℝ] T) (e₀ : E) :
    ∃ ρ : E → Fin (n + 1) → ℝ, ContDiff ℝ ∞ ρ ∧ ρ e₀ = 0 ∧
      ∀ e, frameMap u (ρ e) = π e - π e₀ := by
  let U : (Fin (n + 1) → ℝ) ≃L[ℝ] T := (LinearEquiv.ofBijective _ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1
      hinj⟩).toContinuousLinearEquiv
  exact ⟨fun e ↦ U.symm (π e - π e₀), U.symm.contDiff.comp (π.contDiff.sub contDiff_const),
    by simp, fun e ↦ U.apply_symm_apply _⟩

/-- Vectors sent by a linear map to independent ones give an injective frame. -/
theorem injective_frameMap_of_map_linearIndependent {T E : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E] (A : T →L[ℝ] E) {u : Fin (n + 1) → T}
    (h : LinearIndependent ℝ fun i ↦ A (u i)) :
    Function.Injective (frameMap u : (Fin (n + 1) → ℝ) →ₗ[ℝ] T) :=
  (injective_iff_map_eq_zero _).2 fun z hz ↦ by
    have h' := congrArg A ((frameMap_apply u z).symm.trans hz)
    simp only [map_sum, map_smul, map_zero] at h'
    exact funext (Fintype.linearIndependent_iff.1 h z h')

/-- The points of a family in coordinates map continuously to the family. -/
theorem continuous_inclPoint_subtype
    (W : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)) :
    Continuous fun q : ↥(W ∩ inclPoint N ⁻¹' x.family.total) ↦
      (⟨inclPoint N q.1, q.2.2⟩ : x.family.total) :=
  ((continuous_inclPoint (n := n + 1) (N := N)).comp continuous_subtype_val).subtype_mk _

set_option maxSynthPendingDepth 3 in
/-- **Parametrisations.** Near a point of a member there are at all points `q` of the members
parametrisations `σ q` in coordinates which are frame charts, have smooth retractions near `q`,
and have derivatives and jets of the last time continuous in `q`. -/
theorem exists_parametrisation (hN : IsChartBound x.family N)
    {p : Coords (n + 1) N × Canon.TopologicalSimplex b.len}
    (hp : inclPoint N p ∈ x.family.total) :
    ∃ (X : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len))
      (σ : ↥(X ∩ inclPoint N ⁻¹' x.family.total) → (Fin (n + 1) → ℝ) → Coords (n + 1) N),
      IsOpen X ∧ p ∈ X ∧
      (∀ q, IsFrameChart (fibre x.family.total q.1.2) (inclPoint N q.1).1
        (value x ⟨_, q.2.2⟩).1 (fun z ↦ inclLinear (n + 1) N (σ q z))) ∧
      (∀ q, ContDiffAt ℝ ∞ (σ q) 0) ∧
      Continuous (fun q ↦ fderiv ℝ (σ q) 0) ∧
      Continuous (fun q ↦ fderiv ℝ (fderiv ℝ (σ q)) 0) ∧
      Continuous (fun q ↦ chartJet (fun z ↦ inclLinear (n + 1) N (σ q z))
        (value x ⟨_, q.2.2⟩).2) ∧
      ∀ q, ∃ ρ : Coords (n + 1) N → Fin (n + 1) → ℝ, ContDiff ℝ ∞ ρ ∧ ρ q.1.1 = 0 ∧
        ∀ᶠ e in 𝓝 q.1.1, inclPoint N (e, q.1.2) ∈ x.family.total → σ q (ρ e) = e := by
  classical
  let T := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, p.2) ∈ inclPoint N ⁻¹' x.family.total} p.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : Coords (n + 1) N →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hN.total.exists_graph (p := p) hp rfl π hπ
  let Y : Type := ↥(W ∩ inclPoint N ⁻¹' x.family.total)
  have hincl : Continuous fun q : Y ↦ (⟨inclPoint N q.1, q.2.2⟩ : x.family.total) :=
    continuous_inclPoint_subtype W
  -- the frame read on the graph
  let u : Y → Fin (n + 1) → T := fun q i ↦
    π (frameVector (labelReading L) x N ⟨_, q.2.2⟩ i)
  have hu : Continuous u := continuous_pi fun i ↦
    π.continuous.comp ((continuous_frameVector i).comp hincl)
  let c : Y → T × Canon.TopologicalSimplex b.len := fun q ↦ (π q.1.1, q.1.2)
  have hc : Continuous c :=
    (π.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd
  have hX : ∀ q : Y, c q ∈ O ∧ sec (c q) = q.1.1 := fun q ↦ huniq _ q.2.1 q.2.2
  have hframe : ∀ (q : Y) i,
      fibreDeriv sec (c q) (u q i) = frameVector (labelReading L) x N ⟨_, q.2.2⟩ i := fun q i ↦ by
    have h := Submodule.subset_span (R := ℝ)
      (mem_range_self (f := frameVector (labelReading L) x N ⟨_, q.2.2⟩) i)
    rw [span_frameVector hN q.2.2,
      span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq q.2.1 q.2.2] at h
    obtain ⟨y, hy⟩ := h
    change fibreDeriv sec (c q) y = _ at hy
    rw [show u q i = y by
      change π (frameVector (labelReading L) x N ⟨_, q.2.2⟩ i) = y
      rw [← hy]
      exact hsec.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
        (fun z hz ↦ (hval z hz).2) (hX q).1 y]
    exact hy
  have hcd : ∀ q : Y, ContDiffAt ℝ ∞ (fun e ↦ sec (e, (c q).2))
      ((c q).1 + frameMap (u q) 0) := fun q ↦ by
    simpa using hsec.1 (c q) (hX q).1
  have hσ : ∀ q : Y,
      ContDiffAt ℝ ∞ (fun z ↦ sec ((c q).1 + frameMap (u q) z, (c q).2)) 0 := fun q ↦
    ContDiffAt.comp (g := fun e ↦ sec (e, (c q).2)) 0 (hcd q)
      (contDiff_const.add (frameMap (u q)).contDiff).contDiffAt
  refine ⟨W, fun q z ↦ sec ((c q).1 + frameMap (u q) z, (c q).2), hW, hpW, fun q ↦ ?_, hσ, ?_,
    ?_, ?_, fun q ↦ ?_⟩
  · have hi : ∀ i, inclLinear (n + 1) N (fibreDeriv sec (c q) (u q i)) =
        (value x ⟨_, q.2.2⟩).1 i := fun i ↦ by
      rw [hframe q i]
      exact inclLinear_frameVector hN q.2.2 i
    have h := isFrameChart_planeChart (S := fibre x.family.total q.1.2) hsec hO (hX q).1
      (fun e he ↦ ?_) hi
    · rwa [(hX q).2, show inclLinear (n + 1) N q.1.1 = (inclPoint N q.1).1 from
        (congrArg Prod.fst (inclPoint_eq q.1)).symm] at h
    · change (inclLinear (n + 1) N (sec (e, q.1.2)), q.1.2) ∈ x.family.total
      rw [← inclPoint_eq (sec (e, q.1.2), q.1.2)]
      exact (hval _ he).1
  · exact (continuous_fderiv_plane hsec hO hc (fun q ↦ (hX q).1) hu).1
  · exact (continuous_fderiv_plane hsec hO hc (fun q ↦ (hX q).1) hu).2
  · exact (continuous_chartJet_planeChart hsec hO hc hu
      (continuous_snd.comp ((x.str : TangentField (labelType (n + 1) L)
        x.family.total).continuous_value.comp hincl)) fun q ↦ (hX q).1).1
  -- the retraction
  · have hinj : Function.Injective (frameMap (u q) : (Fin (n + 1) → ℝ) →ₗ[ℝ] T) :=
      injective_frameMap_of_map_linearIndependent (fibreDeriv sec (c q))
        (by simpa only [hframe q] using linearIndependent_frameVector hN q.2.2)
    have hrank : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ T := by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact (hN.total.finrank_span_tangentConeAt hp).symm
    obtain ⟨ρ, hρ, hρ0, hρe⟩ := exists_planeRetraction hrank hinj π q.1.1
    refine ⟨ρ, hρ, hρ0, ?_⟩
    have hW' : ∀ᶠ e in 𝓝 q.1.1, (e, q.1.2) ∈ W :=
      (Continuous.prodMk_left q.1.2).continuousAt.eventually (hW.mem_nhds q.2.1)
    filter_upwards [hW'] with e he hmem
    change sec (π q.1.1 + frameMap (u q) (ρ e), q.1.2) = e
    rw [hρe, add_sub_cancel]
    exact (huniq _ he hmem).2

end CobordismGeneral.FramedFunctions
