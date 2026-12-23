/-
Tests for Sobolev spaces of singular connections and Sobolev gauge groups.
-/
import Canon.InstantonFloer.SobolevConnections
import Canon.InstantonFloer.ConeSobolev.Sanity
import Canon.Lemmas.InstantonFloer.ConeSpheres
import Canon.Lemmas.InstantonFloer.ConeSpheresTwisted
import Canon.Lemmas.InstantonFloer.GaugeAction
import Canon.Lemmas.InstantonFloer.SobolevIndependence
import Canon.Lemmas.InstantonFloer.SobolevOrder

/-!
# Tests for `singularConnectionSpace` and `sobolevGaugeGroup`

* The model connection plus a smooth orbifold 1-form is a singular connection; the model
  connection itself, also one that is not zero, is one.
* `1` and `-1` have squared distance `32π²` in every Sobolev norm: four times the volume.
* A singular connection differs from the model by a field that is continuous in every chart and
  is turned by the change of frames under the covering involution, so that a discontinuous field
  and a constant one that is not turned are none.
* On the two spheres the exact form whose profile has `k + 1` continuous derivatives is of class
  `Ľ²_k`, and one of them is not of class `Ľ²_{k+1}`; in the same way for gauge transformations.
  So `C_k` and `G_k` are strictly larger than `C_{k+1}` and `G_{k+1}`, and than the smooth
  connections and gauge transformations.
* Smooth gauge transformations, for instance `-1` and a constant one along the axis of the half
  turn, are Sobolev gauge transformations; a constant one across the axis is none, and neither
  is a discontinuous one.
-/

namespace SobolevConnectionsSanity

open Matrix InstantonFloer ConeBundleSanity Filter Metric MeasureTheory
open SobolevRough SobolevOrder GaugeRough
open scoped ContDiff Topology ENNReal Quaternion

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

theorem sobolevNormSq_zero' (p k : ℕ) : B.sobolevNormSq (p := p) k 0 = 0 := by
  have hz : ∀ G A, ∀ l, iterCovDeriv G A (0 : TensorField p) l = 0 := by
    intro G A l
    induction l with
    | zero => rfl
    | succ l ih =>
      funext r idx
      simp [iterCovDeriv, covDeriv, ih, partialDeriv]
  refine Finset.sum_eq_zero fun l _ => ?_
  have he : B.energyDensity l (0 : B.Index → TensorField p) = 0 := by
    funext x
    simp [ConeBundle.energyDensity, hz, tensorLengthSq]
  simp [he]

/-- The smooth orbifold forms are of every class `Ľ²_k`. -/
theorem forms_le_sobolevForms (p k : ℕ) : B.forms p ≤ B.sobolevForms p k :=
  B.forms_le_sobolevForms p k

/-- The space is independent of the reference: with `Ǎ₁ + a₀` in the place of `Ǎ₁`, in the base
point and in the norm of the completion, it is the same space. -/
theorem singularConnectionSpace_reference (a₀ : B.forms 1) (k : ℕ) :
    singularConnectionSpace (B.shift a₀) k = singularConnectionSpace B k :=
  singularConnectionSpace_shift B a₀ k

/-- The norms of two references are equivalent on the smooth forms. -/
theorem sobolevNormSq_reference (a₀ : B.forms 1) (k p : ℕ) :
    ∃ C : NNReal, ∀ a ∈ B.forms p, (B.shift a₀).sobolevNormSq k a ≤ C * B.sobolevNormSq k a ∧
      B.sobolevNormSq k a ≤ C * (B.shift a₀).sobolevNormSq k a :=
  B.exists_sobolevNormSq_shift_le a₀ k p

/-- The model connection is a singular connection. -/
theorem connection_mem (k : ℕ) :
    B.connection ∈ singularConnectionSpace B k :=
  AffineSubspace.self_mem_mk' _ _

/-- The model connection plus a smooth orbifold 1-form is a singular connection. -/
theorem connection_add_mem (k : ℕ) (a : B.forms 1) :
    (fun i x μ => B.connection i x μ + (a : B.Index → TensorField 1) i x ![μ]) ∈
      singularConnectionSpace B k := by
  refine AffineSubspace.mem_mk'.2 ⟨a, forms_le_sobolevForms B 1 k a.2, ?_⟩
  funext i x μ s
  simp [ConeBundle.components]

/-- A singular connection differs from the model by a continuous field. -/
theorem continuousOn_sub {k : ℕ} {A : B.Index → Coord → Fin 4 → Fin 3 → ℝ}
    (hA : A ∈ singularConnectionSpace B k) (i : B.Index) (μ : Fin 4) :
    ContinuousOn (fun x => A i x μ - B.connection i x μ) (B.coverDomain i) := by
  obtain ⟨b, hb, e⟩ := AffineSubspace.mem_mk'.1 hA
  have h : ∀ idx, ContinuousOn (fun x => b i x idx) (B.coverDomain i) := by
    clear e
    induction hb using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨-, a, -, ha⟩ := hc
      exact fun idx => (ha i idx).continuousOn
        ((Eventually.of_forall fun n =>
          continuousOn_pi.2 fun s => ((a n).2.1 i idx s).continuousOn).frequently)
    | zero => exact fun _ => continuousOn_const
    | add c d _ _ hc hd => exact fun idx => (hc idx).add (hd idx)
    | smul t c _ hc => exact fun idx => (hc idx).const_smul t
  have he : (fun x => A i x μ - B.connection i x μ) = fun x => b i x ![μ] :=
    funext fun x => (congrFun (congrFun (congrFun e i) x) μ).symm
  exact he ▸ h _

/-- Outside the charts a singular connection is the model connection. -/
theorem eq_connection_outside {k : ℕ} {A : B.Index → Coord → Fin 4 → Fin 3 → ℝ}
    (hA : A ∈ singularConnectionSpace B k) (i : B.Index) {x : Coord}
    (hx : x ∉ B.coverDomain i) : A i x = B.connection i x := by
  obtain ⟨b, hb, e⟩ := AffineSubspace.mem_mk'.1 hA
  have h : b i x = 0 := by
    clear e
    induction hb using Submodule.span_induction with
    | mem c hc => exact hc.1 i x hx
    | zero => rfl
    | add c d _ _ hc hd => simp [hc, hd]
    | smul t c _ hc => simp [hc]
  funext μ
  have := congrFun (congrFun (congrFun e i) x) μ
  simp [ConeBundle.components, h] at this
  exact sub_eq_zero.1 this.symm

/-- The spaces `C_k` decrease with `k`. -/
theorem antitone_singularConnectionSpace : Antitone (singularConnectionSpace B) := by
  have h : Antitone (B.sobolevForms 1) := antitone_nat_of_succ_le fun k => Submodule.span_mono
    fun b ⟨h0, a, ha, hl⟩ => ⟨h0, a, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun _ => zero_le) fun _ => Finset.sum_le_sum_of_subset
        (Finset.range_subset_range.2 (Nat.le_succ _)), hl⟩
  exact fun k m hkm A hA =>
    AffineSubspace.mem_mk'.2 (Submodule.map_mono (h hkm) (AffineSubspace.mem_mk'.1 hA))

/-- On the two spheres an exact form whose profile has `k + 1` continuous derivatives gives a
singular connection of class `Ľ²_k`. -/
theorem add_field_mem {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    spheres.connection + spheres.components (field (primitive^[k + 1] f)) ∈
      singularConnectionSpace spheres k :=
  AffineSubspace.mem_mk'.2
    ⟨_, field_iterate_primitive_mem hf k, (add_sub_cancel_left _ _).symm⟩

/-- It is not of class `Ľ²_{k+1}` if the last of these derivatives is the fourth root of the
distance from a point. -/
theorem add_field_notMem (k : ℕ) :
    spheres.connection + spheres.components (field (primitive^[k + 1] fourthRoot)) ∉
      singularConnectionSpace spheres (k + 1) := fun h => by
  obtain ⟨b, hb, e⟩ := AffineSubspace.mem_mk'.1 h
  have e' := e.trans (add_sub_cancel_left _ _)
  exact not_isLocalSobolev_field k ((isLocalSobolev_of_mem hb ![0] 2).congr fun x =>
    (congrFun (congrFun (congrFun (congrFun e' firstChart) x) 0) 2).symm)

/-- On the two spheres the spaces `C_k` decrease strictly. -/
theorem strictAnti_singularConnectionSpace : StrictAnti (singularConnectionSpace spheres) :=
  strictAnti_nat_of_succ_lt fun k => (AffineSubspace.lt_iff_le_and_exists _ _).2
    ⟨antitone_singularConnectionSpace _ k.le_succ, _, add_field_mem continuous_fourthRoot k,
      add_field_notMem k⟩

/-- On the two spheres some singular connection is not the model plus a smooth orbifold form:
the completion is strictly larger than the smooth forms. -/
theorem exists_mem_ne_add_form (k : ℕ) :
    ∃ A ∈ singularConnectionSpace spheres k, ∀ a ∈ spheres.forms 1,
      A ≠ spheres.connection + spheres.components a :=
  ⟨_, add_field_mem continuous_fourthRoot k, fun a ha e =>
    add_field_notMem k (e ▸ connection_add_mem spheres (k + 1) ⟨a, ha⟩)⟩

/-- The two spheres have references other than the model connection. -/
theorem exists_shift_ne :
    ∃ a₀ : spheres.forms 1, (spheres.shift a₀).connection ≠ spheres.connection := by
  refine ⟨⟨SobolevRough.field id, SobolevRough.field_mem_forms contDiff_id⟩, fun e => ?_⟩
  have h := congrFun (congrFun (congrFun (congrFun e ((false, false) : Bool × Bool))
    ![2, 0, 1, 0]) 0) 2
  change 0 + SobolevRough.field id ((false, false) : Bool × Bool) ![2, 0, 1, 0] ![0] 2 = 0 at h
  simp [SobolevRough.field, partialDeriv,
    (SobolevRough.potential_eventuallyEq id).fderiv_eq, SobolevRough.axisVec,
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (0 : Fin 4) ![2, 0, 1, 0]).fderiv] at h

theorem contDiff_coverInvolution : ContDiff ℝ ∞ coverInvolution := by
  refine contDiff_pi.2 fun s => ?_
  fin_cases s <;> simp [coverInvolution] <;>
    first | exact (contDiff_apply ℝ ℝ _).neg | exact contDiff_apply ℝ ℝ _

/-- On the two spheres the difference from the model is turned by the half turn under the
covering involution along the first coordinate. -/
theorem sub_involution {k : ℕ}
    {A : spheres.Index → Coord → Fin 4 → Fin 3 → ℝ}
    (hA : A ∈ singularConnectionSpace spheres k) (i : spheres.Index) (x : Coord)
    (hS : spheres.coverChart i x ∉ surface) :
    A i (coverInvolution x) 0 = halfTurn *ᵥ A i x 0 := by
  obtain ⟨b, hb, e⟩ := AffineSubspace.mem_mk'.1 hA
  have h : b i (coverInvolution x) ![0] = halfTurn *ᵥ b i x ![0] := by
    clear e
    induction hb using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨-, a, -, ha⟩ := hc
      have h1 := (ha i ![0]).tendsto_at (a := coverInvolution x) trivial
      have h2 := (ha i ![0]).tendsto_at (a := x) trivial
      have h3 := ((halfTurn.mulVecLin).continuous_of_finiteDimensional.tendsto _).comp h2
      refine tendsto_nhds_unique (h1.congr fun n => ?_) h3
      have hl : ∀ r, spheres.coverChart i (coverInvolution r) = spheres.coverChart i r :=
        fun r => by
          change spheres.chart i (branchedCover _) = spheres.chart i _
          congr 1
          funext s; fin_cases s <;> simp [branchedCover, coverInvolution]
      have h' := (a n).2.2.2.2 i i Set.univ coverInvolution isOpen_univ (Set.subset_univ _)
        (Set.mapsTo_univ _ _) contDiff_coverInvolution.contDiffOn (fun r _ => hl r) x trivial hS
        ![0]
      rw [(spheres.transition_self i x trivial hS).2] at h'
      have hj : ∀ ν, jacobian coverInvolution x ν 0 = if ν = 0 then 1 else 0 := fun ν => by
        have hd : HasFDerivAt coverInvolution (ContinuousLinearMap.pi fun s : Fin 4 =>
            ((![1, 1, -1, -1] : Fin 4 → ℝ) s) • ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin 4 => ℝ) s) x := by
          refine hasFDerivAt_pi.2 fun s => ?_
          have := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) s x).const_smul
            ((![1, 1, -1, -1] : Fin 4 → ℝ) s)
          refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
          fin_cases s <;> simp [coverInvolution]
        simp only [jacobian, of_apply, hd.fderiv]
        fin_cases ν <;> simp
      rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp] at h'
      simp [hj, uniqueElim_const] at h'
      rw [Function.comp_apply, Matrix.mulVecLin_apply]
      have e0 : (uniqueElim 0 : Fin 1 → Fin 4) = ![0] := by
        funext s; fin_cases s; simp [uniqueElim_const]
      rw [e0] at h'
      exact h'
    | zero => simp
    | add c d _ _ hc hd => simp [hc, hd, mulVec_add]
    | smul t c _ hc => simp [hc, mulVec_smul]
  have e1 := congrFun (congrFun (congrFun e i) (coverInvolution x)) 0
  have e2 := congrFun (congrFun (congrFun e i) x) 0
  change b i (coverInvolution x) ![0] = A i (coverInvolution x) 0 - 0 at e1
  change b i x ![0] = A i x 0 - 0 at e2
  rw [sub_zero] at e1 e2
  rw [← e1, ← e2, h]

/-- A constant field across the axis is no singular connection on the two spheres. -/
theorem across_notMem (k : ℕ) :
    (fun (_ : spheres.Index) (_ : Coord) (_ : Fin 4) => ![(1 : ℝ), 0, 0]) ∉
      singularConnectionSpace spheres k := by
  intro h
  have hS : spheres.coverChart (false, false) ![0, 0, 1, 0] ∉ surface := fun e =>
    pow_ne_zero 2 (by simp [complexW, Complex.ext_iff] : complexW ![0, 0, 1, 0] ≠ 0)
      ((complexW_cover _).symm.trans ((affine_mem (b := false)).1 e))
  have := congrFun (sub_involution h (false, false) ![0, 0, 1, 0] hS) 0
  simp [halfTurn, mulVec_diagonal] at this
  linarith

/-- A discontinuous field is no singular connection on the two spheres. -/
theorem jump_notMem (k : ℕ) :
    (fun (_ : spheres.Index) (x : Coord) (_ : Fin 4) =>
      if x 0 = 0 then ![(0 : ℝ), 0, 1] else 0) ∉ singularConnectionSpace spheres k := by
  intro h
  have hc := continuousOn_sub spheres h (false, false) 0
  have h1 : ContinuousOn (fun t : ℝ => (if t = 0 then (1 : ℝ) else 0)) Set.univ := by
    have hg : Continuous fun t : ℝ => (Pi.single 0 t : Coord) :=
      continuous_single (A := fun _ : Fin 4 => ℝ) 0
    have h2 := (continuous_apply (2 : Fin 3)).comp_continuousOn
      (hc.comp (hg.continuousOn (s := Set.univ)) (Set.mapsTo_univ _ _))
    refine h2.congr fun t _ => ?_
    simp only [Function.comp_apply, spheres, Pi.single_eq_same, sub_zero, Pi.zero_apply]
    split_ifs <;> simp
  have h3 := (continuousOn_univ.1 h1).tendsto 0 |>.mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h4 : Tendsto (fun t : ℝ => (if t = 0 then (1 : ℝ) else 0)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
      (if_neg ht).symm)
  have := tendsto_nhds_unique h3 h4
  simp at this

/-- The model connection that is not zero is a singular connection of its bundle, and the zero
form is not equal to it. -/
theorem twisted_mem (k : ℕ) :
    twistedSpheres.connection ∈ singularConnectionSpace twistedSpheres k :=
  connection_mem _ k

theorem scalarEnergyDensity_zero (l : ℕ) : B.scalarEnergyDensity l 0 = 0 := by
  funext x
  have hz : ∀ G, ∀ l, iterCovDeriv G 0 (0 : TensorField 0) l = 0 := by
    intro G l
    induction l with
    | zero => rfl
    | succ l ih =>
      funext r idx
      simp [iterCovDeriv, covDeriv, ih, partialDeriv]
  have h0 : (fun (_ : Coord) (_ : Fin 0 → Fin 4) => ![(0 : ℝ), 0, 0]) = 0 := by
    funext y idx s; fin_cases s <;> simp
  simp [ConeBundle.scalarEnergyDensity, h0, hz, tensorLengthSq]

/-- The smooth gauge transformations are Sobolev gauge transformations. -/
theorem smoothGaugeGroup_le (k : ℕ) :
    B.smoothGaugeGroup ≤ sobolevGaugeGroup B k := fun g hg =>
  Subgroup.subset_closure ⟨hg.2.1, fun _ => ⟨g, hg⟩, by
    have h : B.gaugeDistSq k g g = 0 := by
      have e1 : (fun i r => (g i r : ℍ[ℝ]).re - (g i r : ℍ[ℝ]).re) = 0 := by
        funext i r; simp
      have e2 : (fun i r (_ : Fin 0 → Fin 4) => imVector (g i r) - imVector (g i r)) =
          (0 : B.Index → TensorField 0) := by
        funext i r idx; simp
      simp only [ConeBundle.gaugeDistSq, e1, e2, sobolevNormSq_zero', scalarEnergyDensity_zero]
      simp
    simp only [h]
    exact tendsto_const_nhds, fun i => TendstoUniformlyOn.tendstoLocallyUniformlyOn
      fun u hu => Eventually.of_forall fun _ x _ => refl_mem_uniformity hu⟩

/-- A smooth gauge transformation `g` acts on the singular connections by
`g A g⁻¹ - (dg) g⁻¹`. -/
theorem gauge_action_mem (g : B.smoothGaugeGroup) {k : ℕ}
    {A : B.Index → Coord → Fin 4 → Fin 3 → ℝ} (hA : A ∈ singularConnectionSpace B k) :
    ∃ A' ∈ singularConnectionSpace B k, ∀ i, ∀ x ∈ B.coverDomain i, ∀ μ,
      A' i x μ = gaugeConnection (fun y => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i y) (A i) x
        μ :=
  exists_gaugeTransform_mem B g hA

/-- The gauge transformation `-1` fixes every connection. -/
theorem gaugeConnection_neg_one (A : Coord → Fin 4 → Fin 3 → ℝ) :
    gaugeConnection (fun _ => -1) A = A := by
  have h : ∀ c : ℝ, imVector (c : ℍ[ℝ]) = 0 := fun c => by
    funext s; fin_cases s <;> simp [imVector]
  have h1 : imVector (-1 : ℍ[ℝ]) = 0 := by simpa using h (-1)
  have h0 : imVector (0 : ℍ[ℝ]) = 0 := by simpa using h 0
  funext x μ
  simp [gaugeConnection, adjointMatrix_parts, partialDeriv, h0, h1]

/-- A Sobolev gauge transformation is continuous in every chart and `1` outside it. -/
theorem continuousOn_gauge {k : ℕ}
    {g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1} (hg : g ∈ sobolevGaugeGroup B k)
    (i : B.Index) :
    ContinuousOn (g i) (B.coverDomain i) ∧ ∀ x ∉ B.coverDomain i, g i x = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨h1, gs, -, hgs⟩ := hh
    exact ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((hgs i).continuousOn
      ((Eventually.of_forall fun n => ((gs n).2.1 i).continuousOn).frequently)), h1 i⟩
  | one => exact ⟨continuousOn_const, fun _ _ => rfl⟩
  | mul a b _ _ ha hb =>
    exact ⟨ha.1.mul hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
  | inv a _ ha => exact ⟨ha.1.inv, fun x hx => by simp [ha.2 x hx]⟩

/-- On the two spheres the imaginary part of a Sobolev gauge transformation is turned by the half
turn under the covering involution, and the real part is kept. -/
theorem gauge_involution {k : ℕ}
    {g : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1} (hg : g ∈ sobolevGaugeGroup spheres k)
    (i : spheres.Index) (x : Coord) (hS : spheres.coverChart i x ∉ surface) :
    (g i (coverInvolution x) : ℍ[ℝ]).re = (g i x : ℍ[ℝ]).re ∧
      imVector (g i (coverInvolution x)) = halfTurn *ᵥ imVector (g i x) := by
  have hl : spheres.coverChart i x = spheres.coverChart i (coverInvolution x) := by
    change spheres.chart i _ = spheres.chart i _
    congr 1
    funext s; fin_cases s <;> simp [branchedCover, coverInvolution]
  induction hg using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨-, gs, -, hgs⟩ := hh
    have h1 := (hgs i).tendsto_at (a := coverInvolution x) trivial
    have h2 := (hgs i).tendsto_at (a := x) trivial
    have hn := fun n => (gs n).2.2.2 i i x trivial (coverInvolution x) trivial hl hS
    rw [(spheres.transition_self i x trivial hS).2] at hn
    have hre : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
    have him : Continuous imVector := continuous_pi fun s => by
      fin_cases s
      · exact Quaternion.continuous_imI
      · exact Quaternion.continuous_imJ
      · exact Quaternion.continuous_imK
    exact ⟨tendsto_nhds_unique (((hre.tendsto _).comp h1).congr fun n => (hn n).1)
        ((hre.tendsto _).comp h2),
      tendsto_nhds_unique (((him.tendsto _).comp h1).congr fun n => (hn n).2)
        (((halfTurn.mulVecLin).continuous_of_finiteDimensional.comp him).tendsto _ |>.comp h2)⟩
  | one =>
    have h1 : imVector ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 0 := by
      funext s; fin_cases s <;> simp [imVector]
    simp only [Pi.one_apply, h1, mulVec_zero, and_self]
  | mul a b _ _ ha hb =>
    obtain ⟨e₁, e₂⟩ := rotation_mulVec halfTurn_mem (imVector (a i x)) (imVector (b i x))
    simp only [Pi.mul_apply, Metric.unitSphere.coe_mul, imVector_mul, re_mul_imVector, ha.1, ha.2,
      hb.1, hb.2, e₁, e₂, mulVec_add, mulVec_smul, and_self]
  | inv a _ ha =>
    have hinv : ∀ u : sphere (0 : ℍ[ℝ]) 1,
        ((u⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = star (u : ℍ[ℝ]) := fun u => by
      have hu : ‖(u : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      rw [Metric.unitSphere.coe_inv, inv_eq_of_mul_eq_one_right]
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
      simp
    have hs : ∀ q : ℍ[ℝ], imVector (star q) = -imVector q := fun q => by
      funext s; fin_cases s <;> simp [imVector]
    simp only [Pi.inv_apply, hinv, Quaternion.re_star, ha.1, hs, ha.2, mulVec_neg, and_self]

/-- The unit quaternion with the real part `c` and the part `s` along the axis. -/
def axisUnit (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨(⟨c, 0, 0, s⟩ : ℍ[ℝ]), mem_sphere_zero_iff_norm.2 <| by
    show ‖(show ℍ[ℝ] from ⟨c, 0, 0, s⟩)‖ = 1
    have h1 : ‖(show ℍ[ℝ] from ⟨c, 0, 0, s⟩)‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simpa using h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1⟩

/-- A constant unit quaternion along the axis of the half turn, such as `-1` or `k`, is a Sobolev
gauge transformation of the two spheres. -/
theorem axis_mem (k : ℕ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (fun (_ : spheres.Index) (_ : Coord) => axisUnit c s h) ∈
      sobolevGaugeGroup spheres k := by
  refine smoothGaugeGroup_le _ k ⟨fun _ => contDiffOn_const, fun i x hx => absurd trivial hx,
    fun i j x _ y _ _ _ => ⟨rfl, ?_⟩⟩
  change _ = frames i j x y *ᵥ _
  unfold frames
  split_ifs
  · rw [one_mulVec]
  · funext t; fin_cases t <;> simp [imVector, axisUnit, halfTurn, mulVec_diagonal]

/-- The constant `i`, across the axis, is no Sobolev gauge transformation of the two spheres. -/
theorem across_gauge_notMem (k : ℕ) (u : sphere (0 : ℍ[ℝ]) 1)
    (hu : (u : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩) :
    (fun (_ : spheres.Index) (_ : Coord) => u) ∉ sobolevGaugeGroup spheres k := by
  intro h
  have hS : spheres.coverChart (false, false) ![0, 0, 1, 0] ∉ surface := fun e =>
    pow_ne_zero 2 (by simp [complexW, Complex.ext_iff] : complexW ![0, 0, 1, 0] ≠ 0)
      ((complexW_cover _).symm.trans ((affine_mem (b := false)).1 e))
  have := congrFun (gauge_involution h (false, false) ![0, 0, 1, 0] hS).2 0
  simp [hu, imVector, halfTurn, mulVec_diagonal] at this
  linarith

/-- A discontinuous field of signs is no Sobolev gauge transformation of the two spheres. -/
theorem jump_gauge_notMem (k : ℕ) :
    (fun (_ : spheres.Index) (x : Coord) =>
      if x 0 = 0 then axisUnit (-1) 0 (by norm_num) else 1) ∉
      sobolevGaugeGroup spheres k := by
  intro h
  have hc : ContinuousOn _ (spheres.coverDomain (false, false)) :=
    (continuousOn_gauge spheres h (false, false)).1
  have hg : Continuous fun t : ℝ => (Pi.single 0 t : Coord) :=
    continuous_single (A := fun _ : Fin 4 => ℝ) 0
  have h1 : ContinuousOn (fun t : ℝ => (if t = 0 then (-1 : ℝ) else 1)) Set.univ := by
    have h2 := (Quaternion.continuous_re.comp continuous_subtype_val).comp_continuousOn
      (hc.comp (hg.continuousOn (s := Set.univ)) (Set.mapsTo_univ _ _))
    refine h2.congr fun t _ => ?_
    simp only [Function.comp_apply, Pi.single_eq_same]
    split_ifs <;> simp [axisUnit]
  have h3 := (continuousOn_univ.1 h1).tendsto 0 |>.mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h4 : Tendsto (fun t : ℝ => (if t = 0 then (-1 : ℝ) else 1)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
      (if_neg ht).symm)
  have := tendsto_nhds_unique h3 h4
  norm_num at this

/-- The squared distance of `1` and `-1` on the two spheres is `32π²` in every Sobolev norm. -/
theorem gaugeDistSq_one_neg (k : ℕ) :
    spheres.gaugeDistSq k 1 (fun _ _ => axisUnit (-1) 0 (by norm_num)) =
      ENNReal.ofReal (32 * Real.pi ^ 2) := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have e1 : (fun (i : spheres.Index) r => ((1 : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i r :
      ℍ[ℝ]).re - (axisUnit (-1) 0 (by norm_num) : ℍ[ℝ]).re) = fun _ _ => (2 : ℝ) := by
    funext i r; simp [axisUnit]; norm_num
  have e2 : (fun (i : spheres.Index) r (_ : Fin 0 → Fin 4) =>
      imVector ((1 : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i r) -
        imVector (axisUnit (-1) 0 (by norm_num) : ℍ[ℝ])) =
      (0 : spheres.Index → TensorField 0) := by
    funext i r idx s; fin_cases s <;> simp [imVector, axisUnit]
  have hd : ∀ l x, spheres.scalarEnergyDensity l (fun _ _ => (2 : ℝ)) x =
      if l = 0 then 4 else 0 := by
    intro l x
    obtain ⟨i, r, hr, -⟩ := ConeSobolevSanity.exists_rep x
    rcases l with - | l
    · refine le_antisymm ?_ ?_
      · refine iSup_le fun j => iSup_le fun r => iSup_le fun _ => iSup_le fun _ => ?_
        simp [iterCovDeriv, tensorLengthSq, dotProduct, Fin.sum_univ_three]
        norm_num
      · refine le_iSup_of_le i (le_iSup_of_le r (le_iSup_of_le trivial (le_iSup_of_le hr ?_)))
        simp [iterCovDeriv, tensorLengthSq, dotProduct, Fin.sum_univ_three]
        norm_num
    · have hi : ∀ G l, iterCovDeriv G 0 (fun _ (_ : Fin 0 → Fin 4) => ![(2 : ℝ), 0, 0])
          (l + 1) = 0 := by
        intro G l
        induction l with
        | zero => funext y idx; simp [iterCovDeriv, covDeriv, partialDeriv]
        | succ l ih =>
          rw [iterCovDeriv, ih]
          funext y idx
          simp [covDeriv, partialDeriv]
      refine le_antisymm (iSup_le fun j => iSup_le fun r => iSup_le fun _ => iSup_le fun _ => ?_)
        bot_le
      simp [hi, tensorLengthSq]
  simp only [ConeBundle.gaugeDistSq, e1, e2, sobolevNormSq_zero', add_zero, hd]
  rw [Finset.sum_eq_single 0 (by simp +contextual) (by simp)]
  simp only [if_true, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ConeSobolevSanity.volume_compl_eq]
  rw [show (32 : ℝ) * Real.pi ^ 2 = 4 * (8 * Real.pi ^ 2) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Also in the norm of index zero the two central elements have a positive distance. -/
theorem gaugeDistSq_zero_neg_ne :
    spheres.gaugeDistSq 0 1 (fun _ _ => -1) ≠ 0 := by
  have e : (fun (_ : spheres.Index) (_ : Coord) => (-1 : sphere (0 : ℍ[ℝ]) 1)) =
      fun _ _ => axisUnit (-1) 0 (by norm_num) := by
    funext i r
    ext <;> simp [axisUnit]
  rw [e, gaugeDistSq_one_neg]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- The groups `G_k` decrease with `k`. -/
theorem antitone_sobolevGaugeGroup : Antitone (sobolevGaugeGroup B) :=
  antitone_nat_of_succ_le fun _ => Subgroup.closure_mono fun _ ⟨h0, gs, ha, hl⟩ =>
    ⟨h0, gs, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => zero_le)
      fun _ => add_le_add
        (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 (Nat.le_succ _)))
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _))), hl⟩

/-- On the two spheres turning about the axis of the half turn by a smooth function of a profile
with `k` continuous derivatives is a gauge transformation of class `Ľ²_k`. -/
theorem turnField_primitive_mem {α f : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hf : Continuous f) (k : ℕ) :
    turnField α (primitive^[k] f) ∈ sobolevGaugeGroup spheres k :=
  turnField_iterate_primitive_mem hα hf k

/-- For a suitable angle it is not of class `Ľ²_{k+1}` if the last of these derivatives is the
fourth root of the distance from a point. -/
theorem exists_turnField_primitive_notMem : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧
    ∀ k, turnField α (primitive^[k] fourthRoot) ∉ sobolevGaugeGroup spheres (k + 1) :=
  exists_turnField_notMem

/-- On the two spheres the groups `G_k` decrease strictly. -/
theorem strictAnti_sobolevGaugeGroup : StrictAnti (sobolevGaugeGroup spheres) :=
  let ⟨_, hα, h⟩ := exists_turnField_notMem
  strictAnti_nat_of_succ_lt fun k => SetLike.lt_iff_le_and_exists.2
    ⟨antitone_sobolevGaugeGroup _ k.le_succ, _,
      turnField_primitive_mem hα continuous_fourthRoot k, h k⟩

/-- The completion is larger than the smooth group: on the two spheres some Sobolev gauge
transformation is not smooth. -/
theorem exists_mem_sobolevGaugeGroup_notMem_smooth :
    ∀ k : ℕ,
      ∃ g ∈ sobolevGaugeGroup spheres k, g ∉ spheres.smoothGaugeGroup := fun k =>
  let ⟨_, hα, h⟩ := exists_turnField_notMem
  ⟨_, turnField_primitive_mem hα continuous_fourthRoot k, fun hg =>
    h k (smoothGaugeGroup_le spheres (k + 1) hg)⟩

end

end SobolevConnectionsSanity
