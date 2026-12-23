import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.TimeChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily

/-!
# Sheets over a closed curve

A framed curve thickened by a second time, with no point over the cuts of its first time,
submerses onto the second time.  A sheet in two times, whose second time a clock carries to that
of the curve, gives a bordism in three times over the curve: its height is that of the sheet in
the two later times, and what lies beside the height is a point of the curve.

## Main definitions

* `HigherFusion.Sheets.Clock`: changes of the second time of a sheet into that of a family.
* `HigherFusion.Sheets.curveSet`: the points over the curve and the sheet.
* `HigherFusion.Sheets.curveLift`: a time vector and a vector of the curve over it, as one vector.
* `HigherFusion.Sheets.Clock.family`: the framed family over a closed curve and a sheet.

## Main results

* `HigherFusion.Sheets.verticalTangent_curveSet`: the tangent spaces.
* `HigherFusion.Sheets.isBordismFamily_curveSet`: the points form a family of bordisms.
* `HigherFusion.Sheets.Clock.isAdmissible_family`: the family has the side condition of the wall.
* `HigherFusion.Sheets.Clock.family_reindex`, `family_congr`: naturality and extensionality.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismProgram.Excision (IsAdmissible)
open CobordismProgram.Wall (wallSide)
open scoped ContDiff Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {k₀ k : Fin 2 → ℕ} {l : ℕ} {a b : SimplexCategory}

/-- A change of the second time of a grid, increasing, which carries its box into that of `I`. -/
structure Clock (I : IntervalGrid k₀ 0) (J : IntervalGrid k l) where
  /-- The new second time. -/
  toFun : ℝ × TopologicalSimplex l → ℝ
  smooth : IsSmoothAlongFibres toFun univ
  increasing : ∀ x, 0 < fibreDeriv toFun x 1
  mapsTo : ∀ x ∈ J.box,
    toFun (x.1 1, x.2) ∈ Ioo ((I 1).lo 0 default) ((I 1).hi (Fin.last _) default)

namespace Clock

variable {I : IntervalGrid k₀ 0} {J : IntervalGrid k l} (c : Clock I J)

/-- The rate of a clock. -/
def rate (x : ℝ × TopologicalSimplex l) : ℝ :=
  fibreDeriv c.toFun x 1

/-- The derivative of a clock is the multiplication by its rate. -/
theorem fibreDeriv_apply (x : ℝ × TopologicalSimplex l) (v : ℝ) :
    fibreDeriv c.toFun x v = c.rate x * v := by
  have h := (fibreDeriv c.toFun x).map_smul v 1
  rw [smul_eq_mul, mul_one] at h
  rw [h, smul_eq_mul, mul_comm]
  rfl

end Clock

/-- The grid with the intervals of the first direction of `I` before those of `J`. -/
def curveGrid (I : IntervalGrid k₀ 0) (J : IntervalGrid k l) :
    IntervalGrid (Fin.cons (k₀ 0) k : Fin 3 → ℕ) l :=
  Fin.cases
    { lo := fun j _ ↦ (I 0).lo j default
      hi := fun j _ ↦ (I 0).hi j default
      continuous_lo := fun _ ↦ continuous_const
      continuous_hi := fun _ ↦ continuous_const
      lo_lt_hi := fun j _ ↦ (I 0).lo_lt_hi j default
      monotone_lo := fun _ ↦ (I 0).monotone_lo default
      monotone_hi := fun _ ↦ (I 0).monotone_hi default }
    J

section Set

variable {I : IntervalGrid k₀ 0} (S : Sheet k l) (c : Clock I S.grid) (M : Set (Point 2 0))

/-- The point of the times of a sheet under a point over it. -/
def sheetTime (p : Point 3 l) : (Fin 2 → ℝ) × TopologicalSimplex l :=
  (Fin.tail p.1.2, p.2)

/-- The point of the curve beside a point over the sheet. -/
def curvePoint (p : Point 3 l) : Point 2 0 :=
  ((fun j ↦ p.1.1 (j + 1), ![p.1.2 0, c.toFun (p.1.2 2, p.2)]), default)

/-- The points over the sheet beside which lies a point of the curve. -/
def curveSet : Set (Point 3 l) :=
  {p | timeParam p ∈ (curveGrid I S.grid).box ∧ p.1.1 0 = S.height (sheetTime p) ∧
    curvePoint S c p ∈ M}

/-- The vector beside a vector at a point over the sheet. -/
def sideVector (r : ℝ) (v : Ambient 3) : Ambient 2 :=
  (fun j ↦ v.1 (j + 1), ![v.2 0, r * v.2 2])

/-- The vector over the change `u` of the times of a sheet beside which lies `w`. -/
def curveLift (x : (Fin 2 → ℝ) × TopologicalSimplex l) (u : Fin 2 → ℝ) (w : Ambient 2) :
    Ambient 3 :=
  (Nat.rec (fibreDeriv S.height x u) fun j _ ↦ w.1 j, Fin.cons (w.2 0) u)

/-- The time of a sheet under a point over it varies continuously. -/
theorem continuous_sheetTime : Continuous (sheetTime (l := l)) :=
  Continuous.prodMk (continuous_pi fun i : Fin 2 ↦ by simp only [Fin.tail]; fun_prop) continuous_snd

/-- The point beside a point over the sheet varies continuously. -/
theorem continuous_curvePoint : Continuous (curvePoint S c) := by
  refine (Continuous.prodMk (continuous_pi fun j ↦ (continuous_apply (j + 1)).comp
    (continuous_fst.comp continuous_fst)) (continuous_pi fun i ↦ ?_)).prodMk continuous_const
  fin_cases i
  · show Continuous fun p : Point 3 l ↦ p.1.2 0
    fun_prop
  · exact (continuousOn_univ.1 c.smooth.continuousOn).comp
      (((continuous_apply 2).comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

variable {S c M}

/-- Over the box of the curve and the sheet lies the box of the sheet. -/
theorem sheetTime_mem_box {p : Point 3 l} (hp : timeParam p ∈ (curveGrid I S.grid).box) :
    sheetTime p ∈ S.grid.box :=
  fun i ↦ hp i.succ

/-- Over the box of the curve and the sheet a point beside lies in the box of the curve. -/
theorem timeParam_curvePoint_mem {p : Point 3 l}
    (hp : timeParam p ∈ (curveGrid I S.grid).box) :
    timeParam (curvePoint S c p) ∈ I.box := fun i ↦ by
  fin_cases i
  · exact hp 0
  · exact c.mapsTo (sheetTime p) (sheetTime_mem_box hp)

variable (S c M)

/-- The finitely many coordinates of the curve beside, and the height over the sheet. -/
def sideChart (N : ℕ) (q : ((Fin (N + 1) → ℝ) × (Fin 3 → ℝ)) × TopologicalSimplex l) :
    ((Fin N → ℝ) × (Fin 2 → ℝ)) × ℝ :=
  ((fun j ↦ q.1.1 j.succ, ![q.1.2 0, c.toFun (q.1.2 2, q.2)]),
    q.1.1 0 - S.height (Fin.tail q.1.2, q.2))

/-- The derivative of the coordinates beside. -/
theorem fibreDeriv_sideChart (N : ℕ)
    {q : ((Fin (N + 1) → ℝ) × (Fin 3 → ℝ)) × TopologicalSimplex l}
    (hq : (Fin.tail q.1.2, q.2) ∈ S.grid.box) (v : (Fin (N + 1) → ℝ) × (Fin 3 → ℝ)) :
    fibreDeriv (sideChart S c N) q v =
      ((fun j ↦ v.1 j.succ, ![v.2 0, c.rate (q.1.2 2, q.2) * v.2 2]),
        v.1 0 - fibreDeriv S.height (Fin.tail q.1.2, q.2) (Fin.tail v.2)) := by
  let T := (Fin (N + 1) → ℝ) × (Fin 3 → ℝ)
  let π : Fin 3 → (T →L[ℝ] ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) (Fin 3 → ℝ))
  let ξ : Fin (N + 1) → (T →L[ℝ] ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) (Fin 3 → ℝ))
  let ζ : T →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i : Fin 2 ↦ π i.succ
  have h : HasFDerivAt (fun e : T ↦ sideChart S c N (e, q.2))
      (((ContinuousLinearMap.pi fun j : Fin N ↦ ξ j.succ).prod
        (ContinuousLinearMap.pi ![π 0, (fibreDeriv c.toFun (q.1.2 2, q.2)).comp (π 2)])).prod
        (ξ 0 - (fibreDeriv S.height (Fin.tail q.1.2, q.2)).comp ζ)) q.1 := by
    refine ((hasFDerivAt_pi.2 fun j : Fin N ↦ (ξ j.succ).hasFDerivAt).prodMk
      (hasFDerivAt_pi.2 fun i ↦ ?_)).prodMk ((ξ 0).hasFDerivAt.sub ?_)
    · fin_cases i
      · exact (π 0).hasFDerivAt
      · exact (c.smooth.hasFDerivAt (q := (q.1.2 2, q.2)) (mem_univ _)).comp q.1
          (π 2).hasFDerivAt
    · exact (S.smooth.hasFDerivAt hq).comp q.1 ζ.hasFDerivAt
  refine (DFunLike.congr_fun h.fderiv v).trans (Prod.ext (Prod.ext rfl ?_) rfl)
  funext i
  fin_cases i
  · rfl
  · exact c.fibreDeriv_apply _ _

/-- **The points over the curve in finitely many coordinates, and their tangent spaces.** -/
theorem exists_chart_curveSet (hM : IsBordismFamily I M) :
    ∃ N : ℕ, (∀ p ∈ curveSet S c M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold 3 (inclPoint N ⁻¹' curveSet S c M) ∧
      ∀ p ∈ curveSet S c M, ∀ v : Ambient 3,
        (v ∈ verticalTangent (curveSet S c M) p ↔
          v.1 0 = fibreDeriv S.height (sheetTime p) (Fin.tail v.2) ∧
            sideVector (c.rate (p.1.2 2, p.2)) v ∈ verticalTangent M (curvePoint S c p)) := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hN' : ∀ p ∈ curveSet S c M, ∀ j, N + 1 ≤ j → p.1.1 j = 0 := fun p hp j hj ↦ by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact hN _ hp.2.2 j (by omega)
  let E := (Fin (N + 1) → ℝ) × (Fin 3 → ℝ)
  let F := (Fin N → ℝ) × (Fin 2 → ℝ)
  let L : F →L[ℝ] F × ℝ := ContinuousLinearMap.inl ℝ F ℝ
  let R : F × ℝ →L[ℝ] F := ContinuousLinearMap.fst ℝ F ℝ
  let A : Set ((F × ℝ) × TopologicalSimplex 0) := Prod.map L id '' (inclPoint N ⁻¹' M)
  have hA : IsFibrewiseSubmanifold 2 A := hfam.image_of_retraction L R fun _ ↦ rfl
  have hAfib : ∀ s, {x | (x, s) ∈ A} = L '' {e | (e, s) ∈ inclPoint N ⁻¹' M} := fun s ↦ Set.ext
    fun x ↦ ⟨fun ⟨y, hy, e⟩ ↦ by
      obtain rfl : y.2 = s := congrArg Prod.snd e
      exact ⟨y.1, hy, congrArg Prod.fst e⟩,
      fun ⟨e, he, hx⟩ ↦ ⟨(e, s), he, Prod.ext hx rfl⟩⟩
  let V : Set (E × TopologicalSimplex l) :=
    inclPoint (N + 1) ⁻¹' (timeParam ⁻¹' (curveGrid I S.grid).box)
  have hV : IsOpen V := ((curveGrid I S.grid).isOpen_box.preimage
    (((continuous_snd.comp continuous_fst).prodMk continuous_snd) :
      Continuous (timeParam (n := 3) (l := l)))).preimage (continuous_inclPoint (N + 1))
  have hbox : ∀ q ∈ V, (Fin.tail q.1.2, q.2) ∈ S.grid.box := fun q hq ↦
    sheetTime_mem_box (p := inclPoint (N + 1) q) hq
  have hΨ : IsSmoothAlongFibres (sideChart S c N) V := by
    let π : Fin 3 → (E →L[ℝ] ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) (Fin 3 → ℝ))
    let ξ : Fin (N + 1) → (E →L[ℝ] ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) (Fin 3 → ℝ))
    have h₁ : ∀ f : E →L[ℝ] ℝ, IsSmoothAlongFibres (fun q ↦ f q.1) V := fun f ↦
      IsSmoothAlongFibres.of_contDiff f.contDiff
    have h₂ : IsSmoothAlongFibres (fun q : E × TopologicalSimplex l ↦
        c.toFun (π 2 q.1, q.2)) V := (c.smooth.comp_right isOpen_univ (π 2)).mono
      fun _ _ ↦ mem_univ _
    have h₃ : IsSmoothAlongFibres (fun q : E × TopologicalSimplex l ↦
        S.height (Fin.tail q.1.2, q.2)) V :=
      (S.smooth.comp_right S.grid.isOpen_box
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ π i.succ)).mono hbox
    refine ((IsSmoothAlongFibres.pi fun j : Fin N ↦ h₁ (ξ j.succ)).prodMk
      (IsSmoothAlongFibres.pi fun i ↦ ?_)).prodMk ((h₁ (ξ 0)).add
        (h₃.comp_left (-ContinuousLinearMap.id ℝ ℝ)) |>.congr hV fun q _ ↦ ?_)
    · fin_cases i
      · exact h₁ (π 0)
      · exact h₂
    · exact sub_eq_add_neg _ _
  obtain ⟨hsub, htan⟩ := hA.preimage_transverse (E := E)
    (g := fun _ ↦ (default : TopologicalSimplex 0)) (d' := 3) continuous_const hV hΨ
    (by simp [E, F]; omega) fun q hq _ ↦ by
      refine eq_top_iff.2 fun w _ ↦ Submodule.mem_sup_left ?_
      let u := w.1.2 1 / c.rate (q.1.2 2, q.2)
      let D := fibreDeriv S.height (Fin.tail q.1.2, q.2) ![0, u]
      refine LinearMap.mem_range.2 ⟨(Fin.cons (w.2 + D) w.1.1, ![w.1.2 0, 0, u]), ?_⟩
      rw [ContinuousLinearMap.coe_coe, fibreDeriv_sideChart S c N (hbox q hq)]
      refine Prod.ext (Prod.ext (funext fun j ↦ rfl) (funext fun i ↦ ?_)) ?_
      · fin_cases i
        · rfl
        · exact mul_div_cancel₀ _ (c.increasing _).ne'
      · exact add_sub_cancel_right _ _
  have hpt : ∀ q, curvePoint S c (inclPoint (N + 1) q) =
      inclPoint N ((sideChart S c N q).1, default) := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N <;> simp [curvePoint, inclPoint, sideChart, hj, Fin.succ_mk]
  have hset : inclPoint (N + 1) ⁻¹' curveSet S c M =
      V ∩ (fun q ↦ (sideChart S c N q, (default : TopologicalSimplex 0))) ⁻¹' A := by
    ext q
    refine and_congr_right fun hq ↦ ?_
    rw [hpt]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨_, h, Prod.ext (Prod.ext rfl ?_) rfl⟩
      exact (sub_eq_zero.2 h0).symm
    · rintro ⟨y, hy, e⟩
      have e₁ : y.1 = (sideChart S c N q).1 := congrArg (fun z ↦ z.1.1) e
      have e₂ : y = ((sideChart S c N q).1, default) := Prod.ext e₁ (congrArg (fun z ↦ z.2) e :)
      exact ⟨sub_eq_zero.1 (congrArg (fun z ↦ z.1.2) e).symm, e₂ ▸ hy⟩
  refine ⟨N + 1, hN', hset ▸ hsub, fun p hp v ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
  have hqV : q ∈ V := hp.1
  rw [verticalTangent_inclPoint hN', hpt, verticalTangent_inclPoint hN, hset,
    htan q (hset ▸ hp : q ∈ V ∩ _), hAfib]
  have hy : (sideChart S c N q) = L (sideChart S c N q).1 :=
    Prod.ext rfl (sub_eq_zero.2 hp.2.1)
  rw [hy, tangentConeAt_image L R (fun _ ↦ rfl), ← hy, ← ContinuousLinearMap.coe_coe L,
    ← Submodule.map_span]
  constructor
  · rintro ⟨e, ⟨t, ht, hte⟩, rfl⟩
    have hd := (fibreDeriv_sideChart S c N (hbox q hqV) e).symm.trans hte.symm
    refine ⟨?_, t, ht, ?_⟩
    · have h := congrArg Prod.snd hd
      simpa [inclLinear, sheetTime, inclPoint, sub_eq_zero, L] using h
    · rw [show t = _ from (congrArg Prod.fst hd).symm]
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hj : j < N <;> simp [inclLinear, sideVector, hj, Fin.succ_mk]
  · rintro ⟨h0, t, ht, htv⟩
    have hv : ∀ j, N + 1 ≤ j → v.1 j = 0 := fun j hj ↦ by
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := congrFun (congrArg Prod.fst htv) j
      simpa [inclLinear, sideVector, show ¬ j < N by omega] using this.symm
    have he : inclLinear 3 (N + 1) (fun j ↦ v.1 j, v.2) = v := by
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hj : j ≤ N
      · simp [inclLinear, hj]
      · simp [inclLinear, hj, hv j (not_le.1 hj)]
    refine ⟨(fun j ↦ v.1 j, v.2), ⟨t, ht, ?_⟩, he⟩
    refine Eq.trans ?_ (fibreDeriv_sideChart S c N (hbox q hqV) _).symm
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) ?_
    · have := congrFun (congrArg Prod.fst htv) (j : ℕ)
      simpa [inclLinear, sideVector, L] using this
    · exact (congrArg Prod.snd htv :)
    · simpa [L, sheetTime, inclPoint] using (sub_eq_zero.2 h0).symm

/-- The tangent spaces over the curve and the sheet. -/
theorem verticalTangent_curveSet (hM : IsBordismFamily I M) {p : Point 3 l}
    (hp : p ∈ curveSet S c M) (v : Ambient 3) :
    v ∈ verticalTangent (curveSet S c M) p ↔
      v.1 0 = fibreDeriv S.height (sheetTime p) (Fin.tail v.2) ∧
        sideVector (c.rate (p.1.2 2, p.2)) v ∈ verticalTangent M (curvePoint S c p) :=
  let ⟨_, _, _, h⟩ := exists_chart_curveSet S c M hM
  h p hp v

variable {S c M}

/-- A lift is tangent when what lies beside it is, over the rate. -/
theorem curveLift_mem (hM : IsBordismFamily I M) {p : Point 3 l} (hp : p ∈ curveSet S c M)
    {u : Fin 2 → ℝ} {w : Ambient 2} (hw : w ∈ verticalTangent M (curvePoint S c p))
    (hu : w.2 1 = c.rate (p.1.2 2, p.2) * u 1) :
    curveLift S (sheetTime p) u w ∈ verticalTangent (curveSet S c M) p := by
  refine (verticalTangent_curveSet S c M hM hp _).2 ⟨rfl, ?_⟩
  have e : sideVector (c.rate (p.1.2 2, p.2)) (curveLift S (sheetTime p) u w) = w :=
    Prod.ext rfl (funext fun i ↦ by
      fin_cases i
      · rfl
      · exact hu.symm)
  rwa [e]

/-- **The points over a closed curve and a sheet form a family of bordisms.** -/
theorem isBordismFamily_curveSet (hM : IsBordismFamily I M) (hk : k₀ 1 = 0)
    (hclosed : ∀ p ∈ M, ∀ j, p.1.2 0 ∉ Icc ((I 0).lo j default) ((I 0).hi j default)) :
    IsBordismFamily (curveGrid I S.grid) (curveSet S c M) := by
  obtain ⟨N, hN, hfam, -⟩ := exists_chart_curveSet S c M hM
  have hb : ∀ p ∈ closure (curveSet S c M), timeParam p ∈ (curveGrid I S.grid).box →
      p ∈ curveSet S c M := fun p hp hbox ↦ by
    refine ⟨hbox, ?_, hM.isClosed _ ?_ (timeParam_curvePoint_mem hbox)⟩
    · by_contra hne
      have hc : ContinuousAt (fun q : Point 3 l ↦ q.1.1 0 - S.height (sheetTime q)) p :=
        (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).continuousAt).sub
          (((S.smooth.continuousOn).continuousAt (S.grid.isOpen_box.mem_nhds
            (sheetTime_mem_box hbox))).comp continuous_sheetTime.continuousAt)
      obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 hp _
        (hc.eventually_ne (sub_ne_zero.2 hne))
      exact hq (sub_eq_zero.2 hq'.2.1)
    · exact map_mem_closure (continuous_curvePoint S c) hp fun q hq ↦ hq.2.2
  have hbd : Bornology.IsBounded ((fun p : Point 3 l ↦ p.1.1) '' curveSet S c M) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    cases j with
    | zero =>
      obtain ⟨C, hC⟩ := S.bounded
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C)).subset ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      simp only [Function.eval, hp.2.1, mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hC _ (sheetTime_mem_box hp.1)
    | succ j =>
      refine (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j).subset ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, ⟨curvePoint S c p, hp.2.2, rfl⟩, rfl⟩
  exact
    { mem_box := fun p hp ↦ hp.1
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hb
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hb hbd hK hKb
      bounded := hbd
      submersive := fun p hp i j hij w ↦ by
        cases i using Fin.cases with
        | zero => exact absurd hij (hclosed _ hp.2.2 j)
        | succ i =>
          have hs := timeParam_curvePoint_mem (c := c) hp.1 1
          obtain ⟨e, he, hew⟩ := hM.submersive _ hp.2.2 1 0 ⟨hs.1.le, le_of_lt (hs.2.trans_eq
            (by rw [show Fin.last (k₀ 1) = 0 from Fin.ext (by simp [hk])]; rfl))⟩
              ![0, c.rate (p.1.2 2, p.2) * w 2]
          refine ⟨_, curveLift_mem hM hp (u := Fin.tail w) he ?_, fun r hr ↦ ?_⟩
          · simpa [Fin.tail] using hew 1 le_rfl
          · cases r using Fin.cases with
            | zero => exact absurd hr (not_le.2 (Fin.succ_pos i))
            | succ r => rfl }

end Set

/-- A framed family in two times without cuts in the second, none of whose points lies over a cut
of the first: a closed curve thickened by a line. -/
structure IsClosedCurve (T : StructuredFamily (fieldStructure (frameType 2 2)) 1 k₀
    ⦋0⦌) : Prop where
  cuts_eq_zero : k₀ 1 = 0
  notMem_cut : ∀ p ∈ T.family.total, ∀ j,
    p.1.2 0 ∉ Icc ((T.family.intervals 0).lo j default) ((T.family.intervals 0).hi j default)

section Family

variable {T : StructuredFamily (fieldStructure (frameType 2 2)) 1 k₀ ⦋0⦌}

/-- A vector of the frame of a curve is over a change of the second time. -/
theorem IsClosedCurve.rise_ne_zero (hT : IsClosedCurve T) (y : T.family.total) :
    0 < (value T y 0).2 1 ^ 2 + (value T y 1).2 1 ^ 2 := by
  have hM := T.family.isBordismFamily_total
  have hb := hM.mem_box _ y.2 1
  obtain ⟨e, he, he1⟩ := hM.submersive _ y.2 1 0 ⟨hb.1.le, le_of_lt (hb.2.trans_eq
    (by rw [show Fin.last (k₀ 1) = 0 from Fin.ext (by simp [hT.cuts_eq_zero])]; rfl))⟩ fun _ ↦ 1
  obtain ⟨hd, hfin⟩ := hM.finrank_verticalTangent y.2
  obtain ⟨hli, hmem⟩ : LinearIndependent ℝ (value T y) ∧
      ∀ i, value T y i ∈ verticalTangent T.family.total y.1 :=
    (T.str : TangentField (frameType 2 2) T.family.total).isAdmissible y
  have hspan : Submodule.span ℝ (range (value T y)) = verticalTangent T.family.total y.1 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hmem))
      (by rw [finrank_span_eq_card hli, hd, Fintype.card_fin])
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan.symm ▸ he)
  by_contra hle
  have h1 := he1 1 le_rfl
  rw [← hg, Fin.sum_univ_two] at h1
  have ha : (value T y 0).2 1 = 0 := by nlinarith [sq_nonneg ((value T y 1).2 1)]
  have hb : (value T y 1).2 1 = 0 := by nlinarith [sq_nonneg ((value T y 0).2 1)]
  simp [ha, hb] at h1

/-- The combination of the frame of a curve which changes the second time at speed one. -/
def rise (T : StructuredFamily (fieldStructure (frameType 2 2)) 1 k₀ ⦋0⦌) (y : T.family.total) :
    Ambient 2 :=
  ((value T y 0).2 1 ^ 2 + (value T y 1).2 1 ^ 2)⁻¹ •
    ((value T y 0).2 1 • value T y 0 + (value T y 1).2 1 • value T y 1)

/-- It is tangent to the curve. -/
theorem rise_mem (y : T.family.total) : rise T y ∈ verticalTangent T.family.total y.1 :=
  have hmem := ((T.str : TangentField (frameType 2 2) T.family.total).isAdmissible y).2
  Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hmem 0))
    (Submodule.smul_mem _ _ (hmem 1)))

/-- It changes the second time at speed one. -/
theorem IsClosedCurve.rise_snd_one (hT : IsClosedCurve T) (y : T.family.total) :
    (rise T y).2 1 = 1 := by
  have h := (hT.rise_ne_zero y).ne'
  simp only [rise, Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp

variable {S : Sheet k a.len} (c : Clock T.family.intervals S.grid)

/-- The point of the curve beside a point over the sheet. -/
def Clock.beside (p : curveSet S c T.family.total) : T.family.total :=
  ⟨curvePoint S c p.1, p.2.2.2⟩

/-- The vectors of the frame of a curve, changing the times along the first vector of the frame of
the sheet, followed by its last vector over the combination which changes the second time. -/
def Clock.frameVec (p : curveSet S c T.family.total) : Fin 3 → Ambient 3 :=
  let x := sheetTime p.1
  let y := c.beside p
  let r := c.rate (p.1.1.2 2, p.1.2)
  Fin.lastCases (curveLift S x (S.frame x 1) ((r * S.frame x 1 1) • rise T y))
    fun i ↦ curveLift S x ((value T y i).2 1 • S.frame x 0)
      (value T y i + ((value T y i).2 1 * (r * S.frame x 0 1 - 1)) • rise T y)

/-- The last vector of the frame. -/
theorem Clock.frameVec_last (p : curveSet S c T.family.total) :
    c.frameVec p (Fin.last 2) = curveLift S (sheetTime p.1) (S.frame (sheetTime p.1) 1)
      ((c.rate (p.1.1.2 2, p.1.2) * S.frame (sheetTime p.1) 1 1) • rise T (c.beside p)) :=
  Fin.lastCases_last (motive := fun _ : Fin (2 + 1) ↦ Ambient 3) ..

/-- The other vectors of the frame. -/
theorem Clock.frameVec_castSucc (p : curveSet S c T.family.total) (i : Fin 2) :
    c.frameVec p i.castSucc =
      curveLift S (sheetTime p.1) ((value T (c.beside p) i).2 1 • S.frame (sheetTime p.1) 0)
        (value T (c.beside p) i + ((value T (c.beside p) i).2 1 *
          (c.rate (p.1.1.2 2, p.1.2) * S.frame (sheetTime p.1) 0 1 - 1)) •
            rise T (c.beside p)) :=
  Fin.lastCases_castSucc (motive := fun _ : Fin (2 + 1) ↦ Ambient 3) ..

/-- The frame varies continuously. -/
theorem Clock.continuous_frameVec (hT : IsClosedCurve T) : Continuous c.frameVec := by
  have hx : Continuous fun p : curveSet S c T.family.total ↦ sheetTime p.1 :=
    continuous_sheetTime.comp continuous_subtype_val
  have hxS : ∀ p : curveSet S c T.family.total, sheetTime p.1 ∈ S.grid.box :=
    fun p ↦ sheetTime_mem_box p.2.1
  have hy : Continuous c.beside :=
    ((continuous_curvePoint S c).comp continuous_subtype_val).subtype_mk _
  have hr : Continuous fun p : curveSet S c T.family.total ↦ c.rate (p.1.1.2 2, p.1.2) :=
    ((continuousOn_univ.1 (c.smooth.fibreDeriv isOpen_univ).continuousOn).clm_apply
      continuous_const).comp (by fun_prop)
  have hv : ∀ i, Continuous fun p ↦ value T (c.beside p) i := fun i ↦ (continuous_apply i).comp
    ((T.str : TangentField (frameType 2 2) T.family.total).continuous_value.comp hy)
  have hs : ∀ i, Continuous fun p ↦ (value T (c.beside p) i).2 1 := fun i ↦
    (continuous_apply 1).comp (continuous_snd.comp (hv i))
  have hη : Continuous fun p ↦ rise T (c.beside p) :=
    ((((hs 0).pow 2).add ((hs 1).pow 2)).inv₀ fun p ↦ (hT.rise_ne_zero _).ne').smul
      (((hs 0).smul (hv 0)).add ((hs 1).smul (hv 1)))
  have he : ∀ i, Continuous fun p : curveSet S c T.family.total ↦ S.frame (sheetTime p.1) i :=
    fun i ↦ (continuous_apply i).comp (S.continuousOn_frame.comp_continuous hx hxS)
  have hD : Continuous fun p : curveSet S c T.family.total ↦
      fibreDeriv S.height (sheetTime p.1) :=
    ((S.smooth.fibreDeriv S.grid.isOpen_box).continuousOn).comp_continuous hx hxS
  have hlift : ∀ {u : curveSet S c T.family.total → Fin 2 → ℝ}
      {w : curveSet S c T.family.total → Ambient 2}, Continuous u → Continuous w →
      Continuous fun p ↦ curveLift S (sheetTime p.1) (u p) (w p) := fun hu hw ↦ by
    refine (continuous_pi fun j ↦ ?_).prodMk (continuous_pi fun j ↦ ?_)
    · cases j with
      | zero => exact hD.clm_apply hu
      | succ j => exact (continuous_apply j).comp (continuous_fst.comp hw)
    · cases j using Fin.cases with
      | zero => exact ((continuous_apply (0 : Fin 2)).comp (continuous_snd.comp hw) :)
      | succ j => exact ((continuous_apply j).comp hu :)
  refine continuous_pi fun j ↦ ?_
  cases j using Fin.lastCases with
  | last =>
    simp only [c.frameVec_last]
    exact hlift (he 1) ((hr.mul ((continuous_apply 1).comp (he 1))).smul hη)
  | cast i =>
    simp only [c.frameVec_castSucc]
    exact hlift ((hs i).smul (he 0)) ((hv i).add (((hs i).mul ((hr.mul
      ((continuous_apply 1).comp (he 0))).sub continuous_const)).smul hη))

/-- The frame is a frame of the tangent space. -/
theorem Clock.isAdmissible_frameVec (hT : IsClosedCurve T) (p : curveSet S c T.family.total) :
    (frameType 3 3).IsAdmissible (verticalTangent (curveSet S c T.family.total) p.1)
      (c.frameVec p) := by
  have hM := T.family.isBordismFamily_total
  obtain ⟨hli, hmem⟩ : LinearIndependent ℝ (value T (c.beside p)) ∧
      ∀ i, value T (c.beside p) i ∈ verticalTangent T.family.total (c.beside p).1 :=
    (T.str : TangentField (frameType 2 2) T.family.total).isAdmissible (c.beside p)
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, c.frameVec_last, c.frameVec_castSucc,
      c.frameVec_castSucc] at hg
    have he := S.frame_indep _ (sheetTime_mem_box p.2.1)
    have ht := congrArg (fun v : Ambient 3 ↦ Fin.tail v.2) hg
    have h0 := Fintype.linearIndependent_iff.1 he
      ![g (Fin.castSucc 0) * (value T (c.beside p) 0).2 1 +
          g (Fin.castSucc 1) * (value T (c.beside p) 1).2 1, g (Fin.last 2)] (by
        rw [Fin.sum_univ_two]
        refine Eq.trans ?_ ht
        funext r
        simp [Fin.tail, curveLift]
        ring)
    have hsum : g 0 * (value T (c.beside p) 0).2 1 + g 1 * (value T (c.beside p) 1).2 1 = 0 := h0 0
    have hlast : g 2 = 0 := h0 1
    have h1 := Fintype.linearIndependent_iff.1 hli ![g (Fin.castSucc 0), g (Fin.castSucc 1)] (by
      rw [Fin.sum_univ_two]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
      · have := congrFun (congrArg Prod.fst hg) (r + 1)
        simp [curveLift, hlast] at this ⊢
        linear_combination this - (c.rate (p.1.1.2 2, p.1.2) * S.frame (sheetTime p.1) 0 1 - 1) *
          (rise T (c.beside p)).1 r * hsum
      · fin_cases r
        · have := congrFun (congrArg Prod.snd hg) 0
          simp [curveLift, hlast] at this ⊢
          linear_combination this - (c.rate (p.1.1.2 2, p.1.2) * S.frame (sheetTime p.1) 0 1 - 1) *
            (rise T (c.beside p)).2 0 * hsum
        · simpa using hsum)
    intro j
    cases j using Fin.lastCases with
    | last => exact hlast
    | cast i =>
      fin_cases i
      · exact h1 0
      · exact h1 1
  · have hη : rise T (c.beside p) ∈ verticalTangent T.family.total (curvePoint S c p.1) :=
      rise_mem (c.beside p)
    have hv : ∀ i, (value T (c.beside p) i : Ambient 2) ∈
        verticalTangent T.family.total (curvePoint S c p.1) := hmem
    cases j using Fin.lastCases with
    | last =>
      rw [c.frameVec_last]
      refine curveLift_mem hM p.2 (Submodule.smul_mem _ _ hη) ?_
      simp [hT.rise_snd_one]
    | cast i =>
      rw [c.frameVec_castSucc]
      refine curveLift_mem hM p.2 (Submodule.add_mem _ (hv i) (Submodule.smul_mem _ _ hη)) ?_
      simp [hT.rise_snd_one]
      ring

variable (hT : IsClosedCurve T)

/-- **The framed family over a closed curve and a sheet.** -/
def Clock.family :
    StructuredFamily (fieldStructure (frameType 3 3)) 1 (Fin.cons (k₀ 0) k : Fin 3 → ℕ) a :=
  let σ : BordismFamily 3 1 (Fin.cons (k₀ 0) k : Fin 3 → ℕ) a.len :=
    { intervals := curveGrid T.family.intervals S.grid
      part := fun _ ↦ curveSet S c T.family.total
      isBordismFamily := fun _ ↦ isBordismFamily_curveSet T.family.isBordismFamily_total
        hT.cuts_eq_zero hT.notMem_cut
      disjoint := Subsingleton.pairwise }
  have h : σ.total = curveSet S c T.family.total := iUnion_const _
  let v : σ.total → (frameType 3 3).Value := fun p ↦ c.frameVec ⟨p.1, h ▸ p.2⟩
  ⟨σ, ({ value := v
         continuous_value :=
          ((c.continuous_frameVec hT).comp (continuous_subtype_val.subtype_mk _) :)
         isAdmissible := fun p ↦
          (congrArg (fun M ↦ (frameType 3 3).IsAdmissible (verticalTangent M p.1) (v p)) h).mpr
            (c.isAdmissible_frameVec hT ⟨p.1, h ▸ p.2⟩) } :
    TangentField (frameType 3 3) σ.total)⟩

/-- The points of the family. -/
theorem Clock.mem_total_family {p : Point 3 a.len} :
    p ∈ (c.family hT).family.total ↔ p ∈ curveSet S c T.family.total :=
  mem_iUnion.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨0, h⟩⟩

/-- The value at a point of the family. -/
theorem Clock.value_family (p : (c.family hT).family.total) :
    value (c.family hT) p = c.frameVec ⟨p.1, (c.mem_total_family hT).1 p.2⟩ :=
  rfl

/-- **The family has the side condition of the wall.** -/
theorem Clock.isAdmissible_family : IsAdmissible (wallSide 2) (c.family hT) := by
  have hM := T.family.isBordismFamily_total
  refine ⟨fun p hp ↦ ?_, fun i j p hij h0 d w ↦ ?_⟩
  · rw [c.value_family hT p, c.frameVec_last]
    have hp' := (c.mem_total_family hT).1 p.2
    exact S.inward _ (sheetTime_mem_box hp'.1) (hp'.2.1 ▸ hp) 1 rfl
  · have hp' := (c.mem_total_family hT).1 p.2
    cases i using Fin.cases with
    | zero => exact absurd hij (hT.notMem_cut _ hp'.2.2 j)
    | succ i =>
      obtain ⟨d', hd', hne⟩ := S.crosses _ (sheetTime_mem_box hp'.1) (hp'.2.1 ▸ h0) i j hij
      obtain rfl : i = 1 := by revert hd'; fin_cases i <;> simp
      obtain rfl : d' = 0 := by revert hd'; fin_cases d' <;> simp
      let x := sheetTime p.1
      let r := c.rate (p.1.1.2 2, p.1.2)
      let α := (d - fibreDeriv S.height x ![0, w 2]) / fibreDeriv S.height x (Pi.single 0 1)
      refine ⟨curveLift S x (![0, w 2] + α • Pi.single 0 1)
        ((r * w 2) • rise T (c.beside ⟨p.1, hp'⟩)), ?_, ?_, fun i' hi' ↦ ?_⟩
      · refine (congrArg (fun M ↦ curveLift S x _ _ ∈ verticalTangent M p.1)
          (iUnion_const _ : (c.family hT).family.total = curveSet S c T.family.total)).mpr ?_
        refine curveLift_mem hM hp' (Submodule.smul_mem _ _ (rise_mem (c.beside ⟨p.1, hp'⟩))) ?_
        simp [hT.rise_snd_one, r]
      · show fibreDeriv S.height x _ = d
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, add_sub_cancel]
      · obtain rfl : i' = 2 := by revert hi'; fin_cases i' <;> simp
        show (![0, w 2] + α • Pi.single 0 1 : Fin 2 → ℝ) 1 = w 2
        simp

end Family

section Natural

variable {T : StructuredFamily (fieldStructure (frameType 2 2)) 1 k₀ ⦋0⦌} {k' : Fin 2 → ℕ}
  (hT : IsClosedCurve T)

/-- A clock read along maps of interval indices and of parameters. -/
def Clock.reindex {S : Sheet k b.len} (c : Clock T.family.intervals S.grid)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    Clock T.family.intervals (S.reindex g u).grid where
  toFun x := c.toFun (x.1, TopologicalSimplex.map u x.2)
  smooth := (c.smooth.pullback (TopologicalSimplex.map u).continuous).mono fun _ _ ↦ mem_univ _
  increasing x := c.increasing (x.1, TopologicalSimplex.map u x.2)
  mapsTo x hx := c.mapsTo (x.1, TopologicalSimplex.map u x.2) (S.grid.mapsTo_box_reindex g u hx)

/-- **The family over sheets with equal grids, heights and frames, and equal clocks, is one.** -/
theorem Clock.family_congr {S S' : Sheet k a.len} (c : Clock T.family.intervals S.grid)
    (c' : Clock T.family.intervals S'.grid) (hgrid : S.grid = S'.grid)
    (hh : EqOn S.height S'.height S.grid.box) (hf : EqOn S.frame S'.frame S.grid.box)
    (hc : c.toFun = c'.toFun) : c.family hT = c'.family hT := by
  have hpt : ∀ p, curvePoint S c p = curvePoint S' c' p := fun p ↦ by
    simp only [curvePoint, hc]
  have hbox : ∀ p : Point 3 a.len, timeParam p ∈ (curveGrid T.family.intervals S.grid).box →
      sheetTime p ∈ S.grid.box := fun _ hp ↦ sheetTime_mem_box hp
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext
    (congrArg (curveGrid T.family.intervals) hgrid) (funext fun _ ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · show p ∈ curveSet S c _ ↔ p ∈ curveSet S' c' _
    simp only [curveSet, mem_ofPred_eq, hpt, ← hgrid]
    exact and_congr_right fun hb ↦ by rw [hh (hbox p hb)]
  · have hb := hbox p ((c.mem_total_family hT).1 hp).1
    have hev : (fun e ↦ S.height (e, p.2)) =ᶠ[𝓝 (sheetTime p).1] fun e ↦ S'.height (e, p.2) :=
      Filter.eventually_of_mem ((S.grid.isOpen_box.preimage
        (Continuous.prodMk_left p.2)).mem_nhds hb) fun e he ↦ hh he
    have hd : fibreDeriv S.height (sheetTime p) = fibreDeriv S'.height (sheetTime p) :=
      hev.fderiv_eq
    refine (c.value_family hT ⟨p, hp⟩).trans (Eq.trans ?_ (c'.value_family hT ⟨p, hp'⟩).symm)
    simp only [Clock.frameVec, Clock.beside, Clock.rate, curveLift, hpt, hc, hd, hf hb]
    rfl

/-- **The family over a sheet read along maps is the family read along them.** -/
theorem Clock.family_reindex {S : Sheet k b.len} (c : Clock T.family.intervals S.grid)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    (c.reindex g u).family hT = (c.family hT).reindex some
      (Fin.cases OrderHom.id g :
        ∀ i : Fin 3, Fin ((Fin.cons (k₀ 0) k' : Fin 3 → ℕ) i + 1) →o
          Fin ((Fin.cons (k₀ 0) k : Fin 3 → ℕ) i + 1)) u := by
  let g' : ∀ i : Fin 3, Fin ((Fin.cons (k₀ 0) k' : Fin 3 → ℕ) i + 1) →o
      Fin ((Fin.cons (k₀ 0) k : Fin 3 → ℕ) i + 1) := Fin.cases OrderHom.id g
  have hI : curveGrid T.family.intervals (S.reindex g u).grid =
      (curveGrid T.family.intervals S.grid).reindex g' u := by
    funext i
    cases i using Fin.cases <;> rfl
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦
    ?_)) fun p hp hp' ↦ ?_
  · constructor
    · rintro ⟨hb, h0, h⟩
      have hb' : timeParam p ∈ ((curveGrid T.family.intervals S.grid).reindex g' u).box := hI ▸ hb
      exact ⟨hb', β, rfl, (curveGrid T.family.intervals S.grid).mapsTo_box_reindex g' u
        (x := timeParam p) hb', h0, h⟩
    · rintro ⟨hb, β', -, -, h0, h⟩
      exact ⟨hI.symm ▸ hb, h0, h⟩
  · let q := CobordismLow.Opens.basePoint (c.family hT) some g' u ⟨p, hp'⟩
    refine ((c.reindex g u).value_family hT ⟨p, hp⟩).trans
      (Eq.trans ?_ (c.value_family hT q).symm)
    rfl

end Natural

end HigherFusion.Sheets
