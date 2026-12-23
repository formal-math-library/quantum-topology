import Canon.CobordismProgram.Theta.Proofs.StageEmbedding

/-!
# Moving values to values of points over `ℝ^N`

A value whose columns and point lie over `ℝ^M`, seen in `ℝ^N` with `2M ≤ N`, is moved linearly to
the value of its point; a shift by `M` coordinates, proportional to the distance between the two,
keeps the moving columns injective on the plane of the point.

## Main definitions

* `CobordismProgram.Submanifolds.IsSupported`: the point and the columns lie over `ℝ^M`.

## Main results

* `CobordismProgram.Submanifolds.exists_columnHomotopy`
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {N : ℕ}

/-- The point of a value. -/
def valuePoint (y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) : X :=
  (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).1

/-- The columns of a value. -/
def valueVectors (y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).2

/-- The point of a value is continuous. -/
theorem continuous_valuePoint :
    Continuous (valuePoint : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d → X) :=
  continuous_fst.comp (continuous_subtype_val :
    Continuous fun y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d ↦
      (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))))

/-- The vectors of a value are continuous. -/
theorem continuous_valueVectors :
    Continuous (valueVectors :
      PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d → ℕ → EuclideanSpace ℝ (Fin N)) :=
  continuous_snd.comp (continuous_subtype_val :
    Continuous fun y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d ↦
      (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))))

variable (M : ℕ) in
/-- The point and the columns of a value lie over `ℝ^M`. -/
def IsSupported (y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) : Prop :=
  valuePoint y ∈ MadsenTillmann.stage θ M ∧
    ∀ (m : ℕ) (i : Fin N), M ≤ (i : ℕ) → valueVectors y m i = 0

/-- The shift of the coordinates by `M`. -/
def shiftCoordinates (M N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦
        if M ≤ (i : ℕ) then u ⟨i - M, (Nat.sub_le _ _).trans_lt i.2⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : M ≤ (i : ℕ) <;> simp [h]
      map_smul' := fun c u ↦ by ext i; by_cases h : M ≤ (i : ℕ) <;> simp [h] }

/-- The coordinates of a shifted vector. -/
theorem shiftCoordinates_apply (M : ℕ) (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    shiftCoordinates M N u i =
      if M ≤ (i : ℕ) then u ⟨i - M, (Nat.sub_le _ _).trans_lt i.2⟩ else 0 :=
  rfl

variable (θ N) in
/-- A supported value moves to the value of its point over that point, staying if it is that value
already. -/
theorem exists_columnHomotopy {M : ℕ} (hN : 2 * M ≤ N) :
    ∃ H : C({y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d // IsSupported M y} × I,
        PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d),
      (∀ y, H (y, 0) = y.1) ∧ (∀ y, IsStageValue θ N (H (y, 1))) ∧
      (∀ y, IsStageValue θ N y.1 → ∀ t, H (y, t) = y.1) ∧
      ∀ z, valuePoint (H z) = valuePoint z.1.1 := by
  let E := EuclideanSpace ℝ (Fin N)
  let Y := {y : PlaneValue (thetaKind θ E) d // IsSupported M y}
  let b : Y → ℕ → E := fun y ↦ valueVectors y.1
  let e : Y → ℕ → E := fun y ↦ stageColumns θ N (valuePoint y.1)
  let ρ : Y → ℝ := fun y ↦ ∑ m ∈ Finset.range M, ‖b y m - e y m‖
  let c : Y × I → ℕ → E := fun q m ↦ (1 - (q.2 : ℝ)) • b q.1 m + (q.2 : ℝ) • e q.1 m +
    ((q.2 : ℝ) * (1 - q.2) * ρ q.1) • shiftCoordinates M N (e q.1 m)
  have hb : Continuous b := continuous_valueVectors.comp continuous_subtype_val
  have he : Continuous e :=
    (continuous_stageColumns θ N).comp (continuous_valuePoint.comp continuous_subtype_val)
  have hρ : Continuous ρ := continuous_finsetSum _ fun m _ ↦
    (((continuous_apply m).comp hb).sub ((continuous_apply m).comp he)).norm
  have hc : Continuous c := continuous_pi fun m ↦ by
    have ht : Continuous fun q : Y × I ↦ (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have hbm : Continuous fun q : Y × I ↦ b q.1 m :=
      (continuous_apply m).comp (hb.comp continuous_fst)
    have hem : Continuous fun q : Y × I ↦ e q.1 m :=
      (continuous_apply m).comp (he.comp continuous_fst)
    exact (((continuous_const.sub ht).smul hbm).add (ht.smul hem)).add
      (((ht.mul (continuous_const.sub ht)).mul (hρ.comp continuous_fst)).smul
        ((shiftCoordinates M N).continuous.comp hem))
  -- the two ends are values at planes
  have hstage : ∀ y : Y, valuePoint y.1 ∈ MadsenTillmann.stage θ N := fun y ↦
    MadsenTillmann.stage_mono θ (le_trans (by omega) hN) y.2.1
  have hbW : ∀ y : Y, ∃ W, IsThetaValue θ W (valuePoint y.1, b y) := fun y ↦
    y.1.2.imp fun W hW ↦ hW.2
  have heW : ∀ y : Y, ∃ W, IsThetaValue θ W (valuePoint y.1, e y) := fun y ↦
    ⟨_, isThetaValue_stageColumns (hstage y)⟩
  -- columns vanish from `M` on, in both indices
  have hzero : ∀ (y : Y) (a : ℕ → E), (∃ W, IsThetaValue θ W (valuePoint y.1, a)) →
      ∀ m, M ≤ m → a m = 0 := fun y a ⟨W, hW⟩ m hm ↦ by
    have hcol : projColumn (θ (valuePoint y.1)) m = 0 := by
      refine eq_of_dot_eq (projColumn_spec _ m).1 (Submodule.zero_mem _) fun w hw ↦ ?_
      obtain ⟨u, rfl⟩ := y.2.1 hw
      rw [(projColumn_spec _ m).2 _ hw, TopCat.finiteCoordinates_apply, dif_neg (not_lt.2 hm)]
      simp [dot]
    show a m = 0
    rw [show a m = columnsMap a (projColumn (θ (valuePoint y.1)) m) from (hW.1 m).symm, hcol,
      map_zero]
  have hecoord : ∀ (y : Y) (m : ℕ) (i : Fin N), M ≤ (i : ℕ) → e y m i = 0 := fun y m i hi ↦
    (mem_stage_iff θ M _).1 y.2.1 m i hi
  have hfix : ∀ y, ρ y = 0 → b y = e y := fun y h ↦ funext fun m ↦ by
    rcases lt_or_ge m M with hm | hm
    · exact sub_eq_zero.1 (norm_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).1 h m (Finset.mem_range.2 hm)))
    · rw [hzero y _ (hbW y) m hm, hzero y _ (heW y) m hm]
  -- the moving columns
  have hmap : ∀ q, columnsMap (c q) = (1 - (q.2 : ℝ)) • columnsMap (b q.1) +
      (q.2 : ℝ) • columnsMap (e q.1) + ((q.2 : ℝ) * (1 - q.2) * ρ q.1) •
        (shiftCoordinates M N).toLinearMap ∘ₗ columnsMap (e q.1) := fun q ↦
    Finsupp.lhom_ext fun m a ↦ by simp [columnsMap, c, smul_comm a]
  have hinj : ∀ q : Y × I, ∀ w ∈ (θ (valuePoint q.1.1)).1, columnsMap (c q) w = 0 → w = 0 := by
    rintro ⟨y, t⟩ w hw h0
    obtain ⟨W, hW⟩ := hbW y
    obtain ⟨W', hW'⟩ := heW y
    rw [hmap] at h0
    replace h0 : (1 - (t : ℝ)) • columnsMap (b y) w + (t : ℝ) • columnsMap (e y) w +
        ((t : ℝ) * (1 - t) * ρ y) • shiftCoordinates M N (columnsMap (e y) w) = 0 := h0
    by_cases ht : (t : ℝ) = 0 ∨ ρ y = 0
    · refine hW.2.2 w hw ?_
      rcases ht with ht | ht
      · rwa [ht, sub_zero, one_smul, zero_smul, add_zero, zero_mul, zero_mul, zero_smul,
          add_zero] at h0
      · rwa [← hfix y ht, ← add_smul, sub_add_cancel, one_smul, ht, mul_zero, zero_smul,
          add_zero] at h0
    by_cases ht1 : (t : ℝ) = 1
    · refine hW'.2.2 w hw ?_
      rwa [ht1, sub_self, zero_smul, zero_add, one_smul, mul_zero, zero_mul, zero_smul,
        add_zero] at h0
    refine hW'.2.2 w hw (PiLp.ext fun i ↦ ?_)
    have hcoord : ∀ a : ℕ → E, (∀ (m : ℕ) (j : Fin N), M ≤ (j : ℕ) → a m j = 0) →
        ∀ (j : Fin N), M ≤ (j : ℕ) → columnsMap a w j = 0 := fun a ha j hj ↦ by
      rw [columnsMap, Finsupp.linearCombination_apply, Finsupp.sum, WithLp.ofLp_sum,
        Finset.sum_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, ha m j hj, smul_zero]
    show columnsMap (e y) w i = 0
    rcases lt_or_ge (i : ℕ) M with hi | hi
    · let j : Fin N := ⟨i + M, by omega⟩
      have hj : M ≤ (j : ℕ) := Nat.le_add_left M i
      have hji : (⟨j - M, (Nat.sub_le _ _).trans_lt j.2⟩ : Fin N) = i :=
        Fin.ext (Nat.add_sub_cancel i M)
      let π : E →L[ℝ] ℝ := EuclideanSpace.proj j
      have hπb : π (columnsMap (b y) w) = 0 := hcoord (b y) y.2.2 j hj
      have hπe : π (columnsMap (e y) w) = 0 := hcoord (e y) (hecoord y) j hj
      have hπs : π (shiftCoordinates M N (columnsMap (e y) w)) = columnsMap (e y) w i := by
        show shiftCoordinates M N (columnsMap (e y) w) j = _
        rw [shiftCoordinates_apply, if_pos hj, hji]
      have h := congrArg π h0
      simp only [map_add, map_smul, map_zero, hπb, hπe, hπs, smul_eq_mul, mul_zero,
        zero_add] at h
      rw [not_or] at ht
      exact (mul_eq_zero.1 h).resolve_left
        (mul_ne_zero (mul_ne_zero ht.1 (sub_ne_zero.2 (Ne.symm ht1))) ht.2)
    · exact hcoord (e y) (hecoord y) i hi
  have hvalue : ∀ q : Y × I, IsThetaValue θ
      ((θ (valuePoint q.1.1)).1.map (columnsMap (c q))) (valuePoint q.1.1, c q) := fun q ↦ by
    obtain ⟨W, hW⟩ := hbW q.1
    obtain ⟨W', hW'⟩ := heW q.1
    refine ⟨fun m ↦ ?_, rfl, hinj q⟩
    show columnsMap (c q) _ = _
    rw [hmap]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [hW.1 m, hW'.1 m]
  let F : Y × I → PlaneValue (thetaKind θ E) d := fun q ↦
    ⟨(valuePoint q.1.1, c q), _, (hvalue q).finrank_eq, hvalue q⟩
  have hF : Continuous F := ((continuous_valuePoint.comp (continuous_subtype_val.comp
    continuous_fst)).prodMk hc).subtype_mk _
  refine ⟨⟨F, hF⟩, fun y ↦ Subtype.ext (Prod.ext rfl ?_), fun y ↦ ⟨hstage y, ?_⟩,
    fun y hy t ↦ Subtype.ext (Prod.ext rfl ?_), fun _ ↦ rfl⟩
  · funext m
    simp [F, c, b, valueVectors]
  · funext m
    simp [F, c, e]
  · funext m
    have hbe : b y = e y := hy.2
    have hρ0 : ρ y = 0 := Finset.sum_eq_zero fun m _ ↦ by rw [hbe, sub_self, norm_zero]
    show c (y, t) m = b y m
    simp [c, hρ0, ← hbe, ← add_smul]

end CobordismProgram.Submanifolds
