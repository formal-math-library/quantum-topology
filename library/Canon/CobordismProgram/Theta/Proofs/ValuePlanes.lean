import Canon.CobordismProgram.Theta.Proofs.LinearStructure
import Canon.CobordismProgram.Theta.Proofs.ValueKind

/-!
# Planes with a value of a tangential structure

The two ways of recording a `θ`-structure on a linear plane of `ℝ^N` agree: the linear map of the
plane onto the plane of the point, or its inverse composed with the projection.  Both translations
are continuous, by the charts of the tautological bundle.

## Main results

* `CobordismProgram.Theta.continuous_valueColumns`,
  `CobordismProgram.Theta.continuous_structureColumn`:
  the two translations are continuous.
-/

open TopCat Set Topology Module
open CobordismProgram.Submanifolds

noncomputable section

namespace CobordismProgram.Theta

variable {d N : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The space of linear `d`-planes of `ℝ^N` with a value of the structure. -/
abbrev ValuePlane (N : ℕ) : Type :=
  {p : RealGrassmannian d (EuclideanSpace ℝ (Fin N)) × X × (ℕ → EuclideanSpace ℝ (Fin N)) //
    IsThetaValue θ p.1.toSubmodule p.2}

variable {θ}

/-- Vectors of a plane with equal images under its structure are equal. -/
theorem structure_injective {L : RealGrassmannian d (EuclideanSpace ℝ (Fin N))} {x : X}
    {A : Fin N → ℕ → ℝ} (h : IsStructure θ L x A) {u v : EuclideanSpace ℝ (Fin N)}
    (hu : L.1 u = u) (hv : L.1 v = v) (huv : combine A u = combine A v) : u = v := by
  have h0 := h.2.2 (u - v) (by rw [map_sub, huv, sub_self])
  rw [map_sub, hu, hv] at h0
  exact sub_eq_zero.1 h0

/-- The vectors of the plane which a structure maps to the columns of the projection. -/
def valueColumns (p : LinearPlane θ N) (m : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (structure_range θ p.2 (projColumn_spec (θ p.1.2.1) m).1).choose

/-- The columns of a value project to those of the point. -/
theorem valueColumns_spec (p : LinearPlane θ N) (m : ℕ) :
    p.1.1.1 (valueColumns p m) = valueColumns p m ∧
      combine p.1.2.2 (valueColumns p m) = ⇑(projColumn (θ p.1.2.1) m) :=
  (structure_range θ p.2 (projColumn_spec (θ p.1.2.1) m).1).choose_spec

/-- The inverse of a structure sends a vector of the plane of the point back. -/
theorem columnsMap_valueColumns (p : LinearPlane θ N) {w : ℕ →₀ ℝ} (hw : w ∈ (θ p.1.2.1).1) :
    p.1.1.1 (columnsMap (valueColumns p) w) = columnsMap (valueColumns p) w ∧
      combine p.1.2.2 (columnsMap (valueColumns p) w) = ⇑w := by
  have hsum : columnsMap (valueColumns p) w = ∑ m ∈ w.support, w m • valueColumns p m :=
    Finsupp.linearCombination_apply ℝ w
  rw [hsum]
  simp only [map_sum, map_smul, (valueColumns_spec p _).1, (valueColumns_spec p _).2, true_and]
  refine funext fun n => ?_
  rw [Finset.sum_apply]
  have h : (∑ m ∈ w.support, w m • projColumn (θ p.1.2.1) m) = w := by
    refine eq_of_dot_eq (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (projColumn_spec _ m).1) hw fun u hu => ?_
    have hd : ∀ m, dot (w m • projColumn (θ p.1.2.1) m) u =
        w m * dot (projColumn (θ p.1.2.1) m) u := fun m => by
      simp only [dot]
      rw [Finsupp.sum_smul_index (fun a => zero_mul _), Finsupp.mul_sum]
      simp [mul_assoc]
    rw [show dot (∑ m ∈ w.support, w m • projColumn (θ p.1.2.1) m) u =
        ∑ m ∈ w.support, dot (w m • projColumn (θ p.1.2.1) m) u from
      (Finsupp.sum_finsetSum_index (h := fun a x => x * u a) (fun a => zero_mul _)
        fun a b₁ b₂ => add_mul b₁ b₂ _).symm]
    exact Finset.sum_congr rfl fun m _ => by rw [hd, (projColumn_spec _ m).2 u hu]
  conv_rhs => rw [← h, Finsupp.finsetSum_apply]
  rfl

/-- The inverse of a structure is a value. -/
theorem isThetaValue_valueColumns (p : LinearPlane θ N) :
    IsThetaValue θ p.1.1.toSubmodule (p.1.2.1, valueColumns p) := by
  refine ⟨fun m => ?_, le_antisymm ?_ ?_, fun w hw h0 => ?_⟩
  · have h := columnsMap_valueColumns p (projColumn_spec (θ p.1.2.1) m).1
    exact structure_injective p.2 h.1 (valueColumns_spec p m).1
      (h.2.trans (valueColumns_spec p m).2.symm)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, (columnsMap_valueColumns p hw).1⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw, hwu⟩ := p.2.2.1 u
    refine ⟨w, hw, structure_injective p.2 (columnsMap_valueColumns p hw).1
      (projection_idem p.1.1 u) ?_⟩
    rw [(columnsMap_valueColumns p hw).2, hwu]
    exact (p.2.1 u).symm
  · change columnsMap (valueColumns p) w = 0 at h0
    have h := (columnsMap_valueColumns p hw).2
    rw [h0, map_zero] at h
    exact DFunLike.coe_injective (h.symm.trans Finsupp.coe_zero.symm)

/-- The vector of the plane of the point which a value maps to the projection of a unit vector. -/
def structureColumn (p : ValuePlane θ N) (i : Fin N) : ℕ →₀ ℝ :=
  ((Submodule.mem_map).1 (show p.1.1.1 (EuclideanSpace.single i 1) ∈
    (θ p.1.2.1).1.map (columnsMap p.1.2.2) by rw [p.2.2.1]; exact ⟨_, rfl⟩)).choose

/-- The columns of the structure lie in the plane and give the projection. -/
theorem structureColumn_spec (p : ValuePlane θ N) (i : Fin N) :
    structureColumn p i ∈ (θ p.1.2.1).1 ∧
      columnsMap p.1.2.2 (structureColumn p i) = p.1.1.1 (EuclideanSpace.single i 1) :=
  ((Submodule.mem_map).1 (show p.1.1.1 (EuclideanSpace.single i 1) ∈
    (θ p.1.2.1).1.map (columnsMap p.1.2.2) by rw [p.2.2.1]; exact ⟨_, rfl⟩)).choose_spec

/-- Vectors of the plane of the point with equal images under a value are equal. -/
theorem value_injective (p : ValuePlane θ N) {w w' : ℕ →₀ ℝ} (hw : w ∈ (θ p.1.2.1).1)
    (hw' : w' ∈ (θ p.1.2.1).1) (h : columnsMap p.1.2.2 w = columnsMap p.1.2.2 w') : w = w' :=
  sub_eq_zero.1 (p.2.2.2 _ ((θ p.1.2.1).1.sub_mem hw hw') (by rw [map_sub, h, sub_self]))

/-- The structure of a value, evaluated on a vector. -/
theorem combine_structureColumn (p : ValuePlane θ N) (u : EuclideanSpace ℝ (Fin N)) :
    ∃ w ∈ (θ p.1.2.1).1, ⇑w = combine (fun i => ⇑(structureColumn p i)) u ∧
      columnsMap p.1.2.2 w = p.1.1.1 u := by
  refine ⟨∑ i, u i • structureColumn p i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (structureColumn_spec p i).1, ?_, ?_⟩
  · funext n
    rw [Finsupp.finsetSum_apply, combine_apply]
    rfl
  · simp only [map_sum, map_smul, (structureColumn_spec p _).2]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr u]
    simp [map_sum, map_smul]

/-! ### Continuity -/

section Continuity

open ContinuousLinearMap

variable {q₀ : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q₀))

/-- A structure followed by a chart. -/
def chartStructure (A : Fin N → ℕ → ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i, (EuclideanSpace.proj i).smulRight (WithLp.toLp 2 (pairing b (A i)))

/-- The structure in a chart, evaluated. -/
theorem chartStructure_apply (A : Fin N → ℕ → ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    chartStructure b A u = WithLp.toLp 2 (pairing b (combine A u)) := by
  ext j
  simp only [chartStructure, combine, sum_apply, LinearMap.sum_apply, map_sum]
  simp [map_smul]

/-- The structure in a chart is continuous. -/
theorem continuous_chartStructure : Continuous (chartStructure (N := N) b) :=
  continuous_finsetSum _ fun i _ => (ContinuousLinearMap.smulRightL ℝ _ _
    (EuclideanSpace.proj i)).continuous.comp ((PiLp.continuous_toLp 2 _).comp
      ((pairing b).continuous.comp (continuous_apply i)))

/-- In a chart the inverse of a structure is given by the left inverse of the chart structure. -/
theorem valueColumns_eq (p : LinearPlane θ N) (hp : θ p.1.2.1 ∈ chartSet b) (m : ℕ) :
    valueColumns p m = leftInverseOn (chartStructure b p.1.2.2) p.1.1.1
      (WithLp.toLp 2 (pairing b (projColumn (θ p.1.2.1) m))) := by
  have hGP : chartStructure b p.1.2.2 ∘L p.1.1.1 = chartStructure b p.1.2.2 :=
    ContinuousLinearMap.ext fun u => by
      rw [ContinuousLinearMap.comp_apply, chartStructure_apply, chartStructure_apply, p.2.1 u]
  have hinj : ∀ u, chartStructure b p.1.2.2 u = 0 → p.1.1.1 u = 0 := fun u hu => by
    obtain ⟨w, hw, hwu⟩ := p.2.2.1 u
    rw [chartStructure_apply, ← hwu] at hu
    have h0 : pairing b (w : ℕ → ℝ) = 0 := congrArg WithLp.ofLp hu
    have h1 := chartLift_pairing b hp hw
    rw [h0, chartLift_eq_sum] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h1
    exact p.2.2.2 u (hwu ▸ h1.symm)
  have h := leftInverseOn_apply p.1.1.2.1 hGP hinj (valueColumns p m)
  rw [chartStructure_apply, (valueColumns_spec p m).2, (valueColumns_spec p m).1] at h
  exact h.symm

/-- The value of a frame of the chart under a value. -/
def chartValue (y : ℕ → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∑ j, (EuclideanSpace.proj j).smulRight (∑ m : Fin q₀, b j m • y m)

/-- The value in a chart is continuous. -/
theorem continuous_chartValue : Continuous (chartValue (N := N) b) :=
  continuous_finsetSum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ _ _
    (EuclideanSpace.proj j)).continuous.comp
      (continuous_finsetSum _ fun m _ => Continuous.fun_const_smul
        (continuous_apply (A := fun _ : ℕ => EuclideanSpace ℝ (Fin N)) (m : ℕ)) (b j m))

/-- The projection of a combination of the frame of the chart onto a plane. -/
def chartProjection (W : infiniteGrassmannian d) (a : EuclideanSpace ℝ (Fin d)) : ℕ →₀ ℝ :=
  ∑ j, a j • ∑ m : Fin q₀, b j m • projColumn W m

/-- The projection in a chart lies in the plane. -/
theorem chartProjection_mem (W : infiniteGrassmannian d) (a : EuclideanSpace ℝ (Fin d)) :
    chartProjection b W a ∈ W.1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (projColumn_spec _ _).1

/-- The value in a chart, evaluated. -/
theorem chartValue_apply (p : ValuePlane θ N) (a : EuclideanSpace ℝ (Fin d)) :
    chartValue b p.1.2.2 a = columnsMap p.1.2.2 (chartProjection b (θ p.1.2.1) a) := by
  simp [chartValue, chartProjection, map_sum, map_smul, p.2.1]

/-- The projection in a chart against vectors of the plane. -/
theorem dot_chartProjection (W : infiniteGrassmannian d) (a : EuclideanSpace ℝ (Fin d))
    {w : ℕ →₀ ℝ} (hw : w ∈ W.1) :
    dot (chartProjection b W a) w = ∑ j, a j * pairing b w j := by
  have hsum : ∀ (n : ℕ) (c : Fin n → ℝ) (g : Fin n → ℕ →₀ ℝ),
      dot (∑ i, c i • g i) w = ∑ i, c i * dot (g i) w := fun n c g => by
    unfold dot
    rw [← Finsupp.sum_finsetSum_index (h := fun i x => x * w i) (fun i => zero_mul _)
      fun i b₁ b₂ => add_mul b₁ b₂ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_smul_index (fun i => zero_mul _), Finsupp.mul_sum]
    simp [mul_assoc]
  simp only [chartProjection, hsum, (projColumn_spec W _).2 w hw, pairing_apply]

/-- In a chart a value is injective on the projected frame. -/
theorem chartValue_eq_zero (p : ValuePlane θ N) (hp : θ p.1.2.1 ∈ chartSet b)
    {a : EuclideanSpace ℝ (Fin d)} (ha : chartValue b p.1.2.2 a = 0) : a = 0 := by
  rw [chartValue_apply] at ha
  have h0 := p.2.2.2 _ (chartProjection_mem b _ a) ha
  obtain ⟨⟨w, hw⟩, hwa⟩ := hp.2 (WithLp.ofLp a)
  have h1 := dot_chartProjection b (θ p.1.2.1) a hw
  rw [h0] at h1
  have h2 : pairing b (w : ℕ → ℝ) = WithLp.ofLp a := hwa
  rw [h2] at h1
  have h3 : ∑ j, a j * a j = 0 := h1.symm.trans Finsupp.sum_zero_index
  ext j
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => mul_self_nonneg (a i)).1 h3 j (Finset.mem_univ _))

/-- In a chart the inverse of a value is given by the left inverse of the chart value. -/
theorem structureColumn_eq (p : ValuePlane θ N) (hp : θ p.1.2.1 ∈ chartSet b) (i : Fin N) :
    structureColumn p i = chartProjection b (θ p.1.2.1)
      (leftInverseOn (chartValue b p.1.2.2) 1 (p.1.1.1 (EuclideanSpace.single i 1))) := by
  have hinj : Function.Injective (chartValue b p.1.2.2) := (injective_iff_map_eq_zero _).2
    fun a ha => chartValue_eq_zero b p hp ha
  have hrange : (chartValue b p.1.2.2).range = p.1.1.toSubmodule := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨a, rfl⟩
      rw [← p.2.2.1]
      exact ⟨_, chartProjection_mem b _ a, (chartValue_apply b p a).symm⟩
    · exact (LinearMap.finrank_range_of_inj hinj).trans
        (finrank_euclideanSpace_fin.trans p.1.1.2.2.symm)
  obtain ⟨a, ha⟩ : p.1.1.1 (EuclideanSpace.single i 1) ∈ (chartValue b p.1.2.2).range := by
    rw [hrange]
    exact ⟨_, rfl⟩
  refine value_injective p (structureColumn_spec p i).1 (chartProjection_mem b _ _) ?_
  rw [(structureColumn_spec p i).2, ← chartValue_apply, ← ha]
  refine congrArg (chartValue b p.1.2.2) ?_
  exact (leftInverseOn_apply (P := 1) (IsStarProjection.one _) (comp_id _)
    (fun u hu => chartValue_eq_zero b p hp hu) a).symm

end Continuity

/-- The inverse of a structure depends continuously on it. -/
theorem continuous_valueColumns (m : ℕ) :
    Continuous fun p : LinearPlane θ N => valueColumns p m := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨q, b, hb⟩ := exists_mem_chartSet (θ p₀.1.2.1)
  let U : Set (LinearPlane θ N) := {p | θ p.1.2.1 ∈ chartSet b}
  have hval : Continuous fun p : LinearPlane θ N => p.1 := continuous_subtype_val
  have hU : IsOpen U := (isOpen_chartSet b).preimage (θ.continuous.comp hval.snd.fst)
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hb)
  refine ContinuousOn.congr ?_ fun p hp => valueColumns_eq b p hp m
  refine ContinuousOn.clm_apply ?_ ?_
  · have hpair : Continuous fun p : LinearPlane θ N => (chartStructure b p.1.2.2, p.1.1.1) :=
      ((continuous_chartStructure b).comp hval.snd.snd).prodMk
        (continuous_subtype_val.comp hval.fst)
    refine ContinuousOn.comp (g := fun z => leftInverseOn z.1 z.2)
      (f := fun p : LinearPlane θ N => (chartStructure b p.1.2.2, p.1.1.1))
      continuousOn_leftInverseOn hpair.continuousOn fun p hp => ⟨p.1.1.2.1, ?_, ?_⟩
    · exact ContinuousLinearMap.ext fun u => by
        simp only [ContinuousLinearMap.comp_apply, chartStructure_apply, p.2.1 u]
    · intro u hu
      obtain ⟨w, hw, hwu⟩ := p.2.2.1 u
      simp only [chartStructure_apply, ← hwu] at hu
      have h1 := chartLift_pairing b hp hw
      rw [show pairing b (w : ℕ → ℝ) = 0 from congrArg WithLp.ofLp hu, chartLift_eq_sum] at h1
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h1
      exact p.2.2.2 u (hwu ▸ h1.symm)
  · exact ((PiLp.continuous_toLp 2 _).comp ((pairing b).continuous.comp (continuous_pi fun n =>
      (continuous_projColumn m n).comp (θ.continuous.comp hval.snd.fst)))).continuousOn

/-- The inverse of a value depends continuously on it. -/
theorem continuous_structureColumn (i : Fin N) :
    Continuous fun p : ValuePlane θ N => ⇑(structureColumn p i) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨q, b, hb⟩ := exists_mem_chartSet (θ p₀.1.2.1)
  let U : Set (ValuePlane θ N) := {p | θ p.1.2.1 ∈ chartSet b}
  have hval : Continuous fun p : ValuePlane θ N => p.1 := continuous_subtype_val
  have hU : IsOpen U := (isOpen_chartSet b).preimage (θ.continuous.comp hval.snd.fst)
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hb)
  refine ContinuousOn.congr ?_ fun p hp =>
    congrArg (fun w : ℕ →₀ ℝ => ⇑w) (structureColumn_eq b p hp i)
  have hli : ContinuousOn (fun p : ValuePlane θ N => leftInverseOn (chartValue b p.1.2.2) 1
      (p.1.1.1 (EuclideanSpace.single i 1))) U := by
    refine ContinuousOn.clm_apply ?_
      ((continuous_subtype_val.comp hval.fst).clm_apply continuous_const).continuousOn
    have hpair : Continuous fun p : ValuePlane θ N => (chartValue b p.1.2.2,
        (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :=
      ((continuous_chartValue b).comp hval.snd.snd).prodMk continuous_const
    exact ContinuousOn.comp (g := fun z => leftInverseOn z.1 z.2)
      (f := fun p : ValuePlane θ N => (chartValue b p.1.2.2, 1))
      continuousOn_leftInverseOn hpair.continuousOn fun p hp => ⟨IsStarProjection.one _,
        ContinuousLinearMap.comp_id _, fun u hu => chartValue_eq_zero b p hp hu⟩
  refine continuousOn_pi.2 fun n => ?_
  simp only [chartProjection, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact continuousOn_finsetSum _ fun j _ =>
    ((PiLp.continuous_apply 2 _ j).comp_continuousOn hli).mul (continuousOn_finsetSum _ fun m _ =>
      continuousOn_const.mul
        (((continuous_projColumn (m : ℕ) n).comp (θ.continuous.comp hval.snd.fst)).continuousOn))

end CobordismProgram.Theta
