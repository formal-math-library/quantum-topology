import Canon.Export.TQFT.CollarSign
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.PlanarSign
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.WRT.CliffordVectors

/-!
# Values and invariance of collar signs

The sign of a system of curves on a Heegaard surface is a homotopy invariant character of the
maps of the first handlebody to the circle, it does not depend on the height of the push inside
that handlebody or on the directions of the curves, and it takes the value `-1` on the longitude
of the standard solid torus of the sphere and `1` on its meridian.

## Main results

* `Export.collarSign_of_isEmpty`, `Export.collarSign_mul`, `Export.collarSign_const`
* `Export.collarSign_eq_of_homotopic`
* `Export.collarSign_eq_of_height`
* `Export.collarSign_eq_of_reverse`
* `Export.exists_collarSign_longitude_meridian`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}
  (s : WRT.HeegaardSplitting oF g) {n : ℕ} (C : Knot.Link J F n)

/-- The pushed loop at `exp (t i)` is the point of the collar at height `-1/2` over the curve. -/
theorem coe_pushedLoop_exp (i : Fin n) (t : ℝ) :
    (pushedLoop s C i (Circle.exp t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (C i t, -1 / 2) := by
  exact congrArg Subtype.val (Knot.curveLoop_exp _ _ _ t)

/-- The empty system has the sign `1` at every map. -/
theorem collarSign_of_isEmpty [IsEmpty (Fin n)] (f : C(s.lower, Circle)) :
    collarSign s C f = 1 := by
  simp [collarSign]

/-- The sign is multiplicative in the map to the circle. -/
theorem collarSign_mul (f f' : C(s.lower, Circle)) :
    collarSign s C (f * f') = collarSign s C f * collarSign s C f' := by
  rw [collarSign, collarSign, collarSign, ← zpow_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have h := Circle.degree_zpow_mul_zpow (f.comp (pushedLoop s C i)) (f'.comp (pushedLoop s C i)) 1 1
  rw [one_mul, one_mul] at h
  rw [← h]
  congr 1
  ext z
  simp

/-- A constant map has the sign `1`. -/
theorem collarSign_const (c : Circle) : collarSign s C (ContinuousMap.const _ c) = 1 := by
  rw [collarSign, Finset.sum_eq_zero fun i _ => ?_, zpow_zero]
  rw [ContinuousMap.const_comp, Circle.degree_const]

/-- Homotopic maps to the circle have the same sign. -/
theorem collarSign_eq_of_homotopic {f f' : C(s.lower, Circle)} (h : f.Homotopic f') :
    collarSign s C f = collarSign s C f' := by
  rw [collarSign, collarSign]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact Circle.degree_eq_of_homotopic (h.comp (ContinuousMap.Homotopic.refl _))

/-- The curves pushed to any negative height give the same sign. -/
theorem collarSign_eq_of_height (f : C(s.lower, Circle)) {τ : ℝ} (hτ : τ < 0)
    (ℓ : Fin n → C(Circle, s.lower))
    (hℓ : ∀ i t, (ℓ i (Circle.exp t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (C i t, τ)) :
    collarSign s C f = (-1) ^ ∑ i, Circle.degree (f.comp (ℓ i)) := by
  rw [collarSign]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  refine Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp ?_)
  let c : C(Circle, F) := Knot.curveLoop (C i) (C.contMDiff i).continuous (C.periodic i)
  let height : unitInterval → ℝ := fun r => (1 - (r : ℝ)) * (-1 / 2) + (r : ℝ) * τ
  have hheight : ∀ r, height r < 0 := fun r => by
    simp only [height]
    rcases eq_or_lt_of_le r.2.1 with h | h
    · rw [← h]; norm_num
    · nlinarith [r.2.2, mul_neg_of_pos_of_neg h hτ]
  have hc : Continuous fun p : unitInterval × Circle => s.bicollar (c p.2, height p.1) :=
    s.isLocalDiffeomorph.contMDiff.continuous.comp
      ((c.continuous.comp continuous_snd).prodMk (by fun_prop))
  refine ⟨{ toFun := fun p => ⟨s.bicollar (c p.2, height p.1), s.mem_lower _ _ (hheight p.1)⟩
            continuous_toFun := hc.subtype_mk _
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    refine Subtype.ext ?_
    rw [coe_pushedLoop_exp]
    simp [c, height, Knot.curveLoop_exp]
  · obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    refine Subtype.ext ?_
    rw [hℓ]
    simp [c, height, Knot.curveLoop_exp]

/-- Changing the directions of some of the curves does not change the sign. -/
theorem collarSign_eq_of_reverse (C' : Knot.Link J F n) (f : C(s.lower, Circle))
    (h : ∀ i, (∀ t, C' i t = C i t) ∨ ∀ t, C' i t = C i (-t)) :
    collarSign s C' f = collarSign s C f := by
  have hpow : ∀ a b : Fin n → ℤ, (∀ i, a i = b i ∨ a i = -b i) →
      (-1 : ℤˣ) ^ ∑ i, a i = (-1) ^ ∑ i, b i := by
    intro a b hab
    rw [← sub_add_cancel (∑ i, a i) (∑ i, b i), ← Finset.sum_sub_distrib, zpow_add]
    have heven : Even (∑ i, (a i - b i)) := Finset.even_sum _ fun i _ => by
      rcases hab i with h | h
      · simp [h]
      · exact ⟨-b i, by rw [h]; ring⟩
    rw [heven.neg_one_zpow, one_mul]
  rw [collarSign, collarSign]
  refine hpow _ _ fun i => ?_
  rcases h i with h | h
  · left
    congr 2
    ext1 z
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    exact Subtype.ext (by rw [coe_pushedLoop_exp, coe_pushedLoop_exp, h])
  · right
    have e : pushedLoop s C' i = (pushedLoop s C i).comp Circle.invMap := by
      ext1 z
      obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
      refine Subtype.ext ?_
      rw [ContinuousMap.comp_apply, Circle.invMap_apply, ← Circle.exp_neg, coe_pushedLoop_exp,
        coe_pushedLoop_exp, h]
    rw [e, ← ContinuousMap.comp_assoc, Circle.degree_comp]
    have : Circle.degree Circle.invMap = -1 := by
      rw [← ContinuousMap.comp_id Circle.invMap, Circle.degree_invMap_comp, Circle.degree_id]
    rw [this]
    ring

/-- For the Clifford splitting of the sphere the longitude has the sign `-1` and the meridian the
sign `1` at one map of the solid torus to the circle. -/
theorem exists_collarSign_longitude_meridian :
    ∃ (s : WRT.HeegaardSplitting Surface.torusOrientation 1)
      (Lo Me : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) (f : C(s.lower, Circle)),
      (∀ t, Lo 0 t = (Circle.exp t, 1)) ∧ (∀ t, Me 0 t = (1, Circle.exp t)) ∧
        collarSign s Lo f = -1 ∧ collarSign s Me f = 1 := by
  obtain ⟨s, hl, -, hb⟩ := WRT.Clifford.exists_heegaardSplitting
  have hinj : ∀ a b : ℝ, Circle.exp a = Circle.exp b → ∃ k : ℤ, a - b = k * (2 * Real.pi) :=
    fun a b h => (Circle.exp_eq_exp.1 h).imp fun m hm => by rw [hm]; ring
  have hexp : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp : ℝ → Circle) :=
    (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp)
  let Lo : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 :=
    { toFun := fun _ t => (Circle.exp t, 1)
      contMDiff' := fun _ => contMDiff_circleExp.prodMk contMDiff_const
      periodic' := fun _ t => by simp
      mfderiv_ne_zero' := fun _ t h =>
        Manifold.mfderiv_circleExp_ne_zero t <| ContinuousLinearMap.ext fun v => by
          rw [mfderiv_prodMk (hexp t) mdifferentiableAt_const] at h
          exact congrArg Prod.fst (ContinuousLinearMap.ext_iff.1 h v)
      injective' := fun i j a b h => ⟨Subsingleton.elim i j, hinj a b (congrArg Prod.fst h)⟩ }
  let Me : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 :=
    { toFun := fun _ t => (1, Circle.exp t)
      contMDiff' := fun _ => contMDiff_const.prodMk contMDiff_circleExp
      periodic' := fun _ t => by simp
      mfderiv_ne_zero' := fun _ t h =>
        Manifold.mfderiv_circleExp_ne_zero t <| ContinuousLinearMap.ext fun v => by
          rw [mfderiv_prodMk mdifferentiableAt_const (hexp t)] at h
          exact congrArg Prod.snd (ContinuousLinearMap.ext_iff.1 h v)
      injective' := fun i j a b h => ⟨Subsingleton.elim i j, hinj a b (congrArg Prod.snd h)⟩ }
  let u : C(s.lower, ℂ) :=
    ⟨fun x => WRT.Clifford.coord₁ ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)), by
      have h : Continuous WRT.Clifford.coord₁ :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).prodMk
            (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1))
      exact h.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  have hu : ∀ x, u x ≠ 0 := fun x => by
    have hx : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ WRT.Clifford.lower :=
      hl ▸ x.2
    refine (WRT.Clifford.normSq₁_pos_iff _).1 (lt_of_le_of_lt ?_ hx)
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨s, Lo, Me, Circle.unitDirection u hu, fun t => rfl, fun t => rfl, ?_, ?_⟩
  all_goals rw [collarSign, Fin.sum_univ_one]
  · have : (Circle.unitDirection u hu).comp (pushedLoop s Lo 0) = ContinuousMap.id Circle := by
      ext1 z
      obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
      refine Circle.ext ?_
      rw [ContinuousMap.comp_apply, Circle.coe_unitDirection, ContinuousMap.id_apply]
      have hpos : 0 < √(1 - WRT.Clifford.weight (-1 / 2)) :=
        Real.sqrt_pos.2 (by linarith [WRT.Clifford.weight_lt_one (-1 / 2)])
      simp only [u, ContinuousMap.coe_mk, coe_pushedLoop_exp, hb, WRT.Clifford.coord₁_bicollar]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
    rw [this, Circle.degree_id, zpow_one]
  · have : (Circle.unitDirection u hu).comp (pushedLoop s Me 0) = ContinuousMap.const _ 1 := by
      ext1 z
      obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
      refine Circle.ext ?_
      rw [ContinuousMap.comp_apply, Circle.coe_unitDirection, ContinuousMap.const_apply]
      have hpos : 0 < √(1 - WRT.Clifford.weight (-1 / 2)) :=
        Real.sqrt_pos.2 (by linarith [WRT.Clifford.weight_lt_one (-1 / 2)])
      simp only [u, ContinuousMap.coe_mk, coe_pushedLoop_exp, hb, WRT.Clifford.coord₁_bicollar,
        Me, Circle.coe_one, mul_one]
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self (Complex.ofReal_ne_zero.2 hpos.ne')]
    rw [this, Circle.degree_const, zpow_zero]

end Export

end
