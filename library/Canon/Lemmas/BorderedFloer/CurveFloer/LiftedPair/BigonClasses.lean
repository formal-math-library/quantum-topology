/-
Bigons up to homotopy.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Developed
import Mathlib.Topology.Connected.PathConnected

/-!
# Homotopy classes of bigons

Bigons of two closed curves in the punctured torus are continuous maps of the model bigon whose
sides run along the curves.  Two of them from one crossing to another are homotopic through such
maps exactly if their sides end at the same parameters of the lifted curves, so that the
differential of the intersection complex is a sum over homotopy classes.

## Main definitions

* `BorderedFloer.CurveFloer.bigonMaps`: the bigons from one crossing to another.
* `BorderedFloer.CurveFloer.IsImmersedBigon`: those that are immersions.

## Main results

* `BorderedFloer.CurveFloer.joinedIn_bigonMaps_iff`: the homotopy classes.
* `BorderedFloer.CurveFloer.isBigon_iff_exists_mem_bigonMaps`: the classes with an immersed member.
* `BorderedFloer.CurveFloer.exists_turns_bigonMatrix_eq_finsum`: the differential as a sum over
  them.
-/

open Set Filter Topology unitInterval
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open PuncturedTorus CurvePosition

/-! ### The sides of the model bigon -/

/-- The parameters of a side of the model bigon. -/
abbrev SideParam : Type := Icc (-1 : ℝ) 1

/-- The first end of a side. -/
def firstEnd : SideParam := ⟨-1, by simp⟩

/-- The last end of a side. -/
def lastEnd : SideParam := ⟨1, by simp⟩

/-- The lower side of the model bigon. -/
def lowerSide : C(SideParam, lens) :=
  ⟨fun u => ⟨(u, -lensHeight u), lowerPoint_mem_lens u.2⟩, by unfold lensHeight; fun_prop⟩

/-- The upper side of the model bigon. -/
def upperSide : C(SideParam, lens) :=
  ⟨fun u => ⟨(u, lensHeight u), upperPoint_mem_lens u.2⟩, by unfold lensHeight; fun_prop⟩

/-- The two sides meet at their first ends. -/
theorem upperSide_firstEnd : upperSide firstEnd = lowerSide firstEnd := by
  simp [upperSide, lowerSide, firstEnd, lensHeight]

/-- The sides have height zero at their ends alone. -/
theorem eq_end_of_lensHeight_eq_zero {u : SideParam} (h : lensHeight u = 0) :
    u = firstEnd ∨ u = lastEnd := by
  have h1 : ((u : ℝ) + 1) * ((u : ℝ) - 1) = 0 := by
    unfold lensHeight at h
    linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact .inl (Subtype.ext (by simp only [firstEnd]; linarith))
  · exact .inr (Subtype.ext (by simp only [lastEnd]; linarith))

/-- Two errors along the sides of the model bigon that vanish at its corners are the values of one
continuous map on the model bigon. -/
theorem exists_continuous_of_sides {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : T → SideParam → E} (ha : Continuous fun q : T × SideParam => a q.1 q.2)
    (hb : Continuous fun q : T × SideParam => b q.1 q.2)
    (h0 : ∀ τ, a τ firstEnd = 0 ∧ b τ firstEnd = 0 ∧ a τ lastEnd = 0 ∧ b τ lastEnd = 0) :
    ∃ C : T × lens → E, Continuous C ∧ (∀ τ u, C (τ, lowerSide u) = a τ u ∧
      C (τ, upperSide u) = b τ u) ∧ ∀ τ, a τ = 0 → b τ = 0 → ∀ z, C (τ, z) = 0 := by
  have h0' : ∀ τ (u : SideParam), lensHeight u = 0 → a τ u = 0 ∧ b τ u = 0 := fun τ u hu => by
    rcases eq_end_of_lensHeight_eq_zero hu with rfl | rfl
    exacts [⟨(h0 τ).1, (h0 τ).2.1⟩, (h0 τ).2.2]
  let fst : lens → SideParam := fun z => ⟨z.1.1, fst_mem_Icc_of_mem_lens z.2⟩
  have hfst : Continuous fst := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let r : lens → ℝ := fun z => z.1.2 / lensHeight z.1.1
  have hr : ∀ z, -1 ≤ r z ∧ r z ≤ 1 := fun z => by
    rw [← abs_le, abs_div]
    exact div_le_one_of_le₀ (z.2.trans (le_abs_self _)) (abs_nonneg _)
  let C : T × lens → E := fun q => ((1 - r q.2) / 2) • a q.1 (fst q.2) +
    ((1 + r q.2) / 2) • b q.1 (fst q.2)
  refine ⟨C, continuous_iff_continuousAt.2 fun ⟨τ, z⟩ => ?_, fun τ u => ?_,
    fun τ h1 h2 z => by simp [C, h1, h2]⟩
  · have ha' : ContinuousAt (fun q : T × lens => a q.1 (fst q.2)) (τ, z) :=
      (ha.comp (continuous_fst.prodMk (hfst.comp continuous_snd))).continuousAt
    have hb' : ContinuousAt (fun q : T × lens => b q.1 (fst q.2)) (τ, z) :=
      (hb.comp (continuous_fst.prodMk (hfst.comp continuous_snd))).continuousAt
    by_cases hz : lensHeight z.1.1 = 0
    · obtain ⟨e1, e2⟩ := h0' τ (fst z) hz
      have hC : C (τ, z) = 0 := by simp [C, e1, e2]
      rw [ContinuousAt, hC]
      have h1 : Tendsto (fun q : T × lens => ‖a q.1 (fst q.2)‖ + ‖b q.1 (fst q.2)‖) (𝓝 (τ, z))
          (𝓝 0) := by
        have h2 : ‖a τ (fst z)‖ + ‖b τ (fst z)‖ = 0 := by rw [e1, e2, norm_zero, add_zero]
        exact h2 ▸ (ha'.norm.add hb'.norm).tendsto
      refine squeeze_zero_norm (fun q => ?_) h1
      obtain ⟨h2, h3⟩ := hr q.2
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      · exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    · have hr' : ContinuousAt (fun q : T × lens => r q.2) (τ, z) := by
        refine ContinuousAt.comp (f := fun q : T × lens => q.2) (g := r) ?_ continuousAt_snd
        refine ContinuousAt.div (by fun_prop) (Continuous.continuousAt ?_) hz
        unfold lensHeight
        fun_prop
      exact (((continuousAt_const.sub hr').div_const 2).smul ha').add
        (((continuousAt_const.add hr').div_const 2).smul hb')
  · by_cases hz : lensHeight u = 0
    · obtain ⟨e1, e2⟩ := h0' τ u hz
      constructor <;> simp [C, fst, lowerSide, upperSide, e1, e2]
    · constructor <;> simp [C, fst, r, lowerSide, upperSide, hz]

/-! ### Bigons as continuous maps -/

/-- The bigons from the crossing with parameters `x` to that with parameters `y`: the continuous
maps of the model bigon to the plane without the lattice whose lower side runs along the first curve
and whose upper side along a translate of the second, with the parameters of the two sides. -/
def bigonMaps (γ γ' : ℝ → ℝ × ℝ) (x y : ℝ × ℝ) :
    Set (C(lens, ℝ × ℝ) × C(SideParam, ℝ) × C(SideParam, ℝ)) :=
  {b | (∀ z, Off (b.1 z)) ∧ (b.2.1 firstEnd, b.2.2 firstEnd) = x ∧
    (∃ n : ℤ × ℤ, (b.2.1 lastEnd, b.2.2 lastEnd) = y + latticePoint n) ∧
    ∃ p, ∀ u, b.1 (lowerSide u) = γ (b.2.1 u) ∧ b.1 (upperSide u) = γ' (b.2.2 u) + latticePoint p}

variable {γ γ' : ℝ → ℝ × ℝ} {x y : ℝ × ℝ}

/-- A bigon lifts to the disc, its sides on the first line and on the translate of the second by
the label of its first corner. -/
theorem LiftedPair.exists_lift_of_mem_bigonMaps (L : LiftedPair γ γ') {c : ℤ × ℤ}
    (hc : ∀ t, proj (L.lift₁ t) = γ t + latticePoint c)
    {b : C(lens, ℝ × ℝ) × C(SideParam, ℝ) × C(SideParam, ℝ)} (hb : b ∈ bigonMaps γ γ' x y) :
    ∃ F : lens → ℝ × ℝ, Continuous F ∧ (∀ z, F z ∈ disc) ∧
      (∀ z, proj (F z) = b.1 z + latticePoint c) ∧
      ∀ u, F (lowerSide u) = L.lift₁ (b.2.1 u) ∧
        F (upperSide u) = act (L.label x) (L.lift₂ (b.2.2 u)) := by
  obtain ⟨hoff, hx, -, p, hside⟩ := hb
  have := convex_lens.locallyPathConnectedSpace
  have := convex_lens.contractibleSpace ⟨0, by norm_num [lens, lensHeight]⟩
  have : PreconnectedSpace SideParam := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨v, hv⟩ := exists_isSheet b.1.continuous hoff
  have hlow : IsSheet (fun u => γ (b.2.1 u)) fun u => v (lowerSide u) := by
    rw [show (fun u => γ (b.2.1 u)) = fun u => b.1 (lowerSide u) from
      funext fun u => (hside u).1.symm]
    exact hv.comp lowerSide.continuous
  have hupp : IsSheet (fun u => γ' (b.2.2 u) + latticePoint p) fun u => v (upperSide u) := by
    rw [show (fun u => γ' (b.2.2 u) + latticePoint p) = fun u => b.1 (upperSide u) from
      funext fun u => (hside u).2.symm]
    exact hv.comp upperSide.continuous
  set a := v (lowerSide firstEnd) * (L.sheet₁ x.1)⁻¹
  have ea : ∀ u, v (lowerSide u) = a * L.sheet₁ (b.2.1 u) := fun u => by
    have h := (L.isSheet₁.comp b.2.1.continuous).mul_inv_eq hlow (q := 0)
      (fun w => by simp) (fun w => L.closed₁.2.2 _) u firstEnd
    have h1 : b.2.1 firstEnd = x.1 := congrArg Prod.fst hx
    simp only [h1] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  have eb : ∀ u, v (upperSide u) = a * L.label x * L.sheet₂ (b.2.2 u) := fun u => by
    have h := (isSheet_add_latticePoint (L.isSheet₂.comp b.2.2.continuous) p).mul_inv_eq
      hupp (q := 0) (fun w => by simp) (fun w q hq => L.closed₂.2.2 (b.2.2 w) (q - p) (by
        rw [sub_eq_add_neg, PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_neg, ← hq]
        abel)) u firstEnd
    have h1 : b.2.2 firstEnd = x.2 := congrArg Prod.snd hx
    simp only [h1, upperSide_firstEnd] at h
    rw [mul_inv_eq_iff_eq_mul.1 h]
    simp only [a, label]
    group
  have hlow' : ∀ u, dev (a⁻¹ * v (lowerSide u)) (b.1 (lowerSide u)) = L.lift₁ (b.2.1 u) :=
    fun u => by
      rw [ea, inv_mul_cancel_left, (hside u).1]
      rfl
  have hv' : IsSheet b.1 fun z => a⁻¹ * v z := fun z i hi => by
    filter_upwards [hv z i hi] with w hw
    rw [mul_assoc, mul_assoc, hw]
  refine ⟨fun z => dev (a⁻¹ * v z) (b.1 z), continuous_dev_comp hv' b.1.continuous hoff,
    fun z => dev_mem_disc _ (hoff z), ?_, fun u => ⟨hlow' u, ?_⟩⟩
  · obtain ⟨c', hc'⟩ := exists_proj_dev_comp hv' b.1.continuous hoff
    have h1 := hc' (lowerSide firstEnd)
    rw [hlow', hc, ← (hside firstEnd).1] at h1
    rw [← add_left_cancel h1] at hc'
    exact hc'
  · change dev (a⁻¹ * v (upperSide u)) (b.1 (upperSide u)) = _
    rw [eb, mul_assoc, inv_mul_cancel_left, (hside u).2,
      dev_mul_add _ _ (L.closed₂.2.2 (b.2.2 u)) p]
    rfl

/-- Bigons between the same crossings whose sides end at the same parameters are homotopic. -/
theorem joinedIn_bigonMaps (h : IsClosedCurve γ) (h' : IsClosedCurve γ')
    {b b' : C(lens, ℝ × ℝ) × C(SideParam, ℝ) × C(SideParam, ℝ)} (hb : b ∈ bigonMaps γ γ' x y)
    (hb' : b' ∈ bigonMaps γ γ' x y) (e₁ : b.2.1 lastEnd = b'.2.1 lastEnd)
    (e₂ : b.2.2 lastEnd = b'.2.2 lastEnd) : JoinedIn (bigonMaps γ γ' x y) b b' := by
  obtain ⟨L⟩ := nonempty_liftedPair h h'
  obtain ⟨c, hc⟩ := L.exists_proj_lift₁
  obtain ⟨c', hc'⟩ := L.exists_proj_lift₂
  obtain ⟨F, hF, hFd, hFp, hFs⟩ := L.exists_lift_of_mem_bigonMaps hc hb
  obtain ⟨G, hG, hGd, hGp, hGs⟩ := L.exists_lift_of_mem_bigonMaps hc hb'
  obtain ⟨Φ⟩ := nonempty_discChart (FreeGroup.of_ne_one (0 : Fin 2))
  have hΦ : ContinuousOn Φ.toFun disc := fun z hz =>
    (Φ.contDiffAt_toFun z hz).continuousAt.continuousWithinAt
  have hact : ContinuousOn (act (L.label x)) disc := fun z hz =>
    (exists_hasFDerivAt_act _ hz).1.continuousAt.continuousWithinAt
  have hproj : ContinuousOn proj disc := fun z hz =>
    (exists_hasFDerivAt_proj hz).1.continuousAt.continuousWithinAt
  obtain ⟨hc₁, hd₁, -⟩ := L.isEquivariantCurve_lift₁
  obtain ⟨hc₂, hd₂, -⟩ := L.isEquivariantCurve_lift₂
  have hd₂' : ∀ t, act (L.label x) (L.lift₂ t) ∈ disc := fun t => act_mem_disc _ (hd₂ t)
  have hα := hΦ.comp_continuous hc₁ hd₁
  have hβ := hΦ.comp_continuous (hact.comp_continuous hc₂ hd₂) hd₂'
  obtain ⟨-, hx, ⟨n, hn⟩, -⟩ := hb
  have hx' := hx.trans hb'.2.1.symm
  let φ : C(I × SideParam, ℝ) := ⟨fun q => (1 - q.1) * b.2.1 q.2 + q.1 * b'.2.1 q.2, by fun_prop⟩
  let ψ : C(I × SideParam, ℝ) := ⟨fun q => (1 - q.1) * b.2.2 q.2 + q.1 * b'.2.2 q.2, by fun_prop⟩
  let M : I × lens → ℝ × ℝ := fun q =>
    (1 - q.1 : ℝ) • Φ.toFun (F q.2) + (q.1 : ℝ) • Φ.toFun (G q.2)
  have ht : Continuous fun q : I × lens => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hM : Continuous M :=
    ((continuous_const.sub ht).smul ((hΦ.comp_continuous hF hFd).comp continuous_snd)).add
      (ht.smul ((hΦ.comp_continuous hG hGd).comp continuous_snd))
  have hφ : ∀ τ u, b.2.1 u = b'.2.1 u → φ (τ, u) = b.2.1 u ∧
      Φ.toFun (L.lift₁ (φ (τ, u))) - M (τ, lowerSide u) = 0 := fun τ u e => by
    have h1 : φ (τ, u) = b.2.1 u := by
      simp only [φ, ContinuousMap.coe_mk, ← e]
      ring
    refine ⟨h1, ?_⟩
    simp only [h1, M, (hFs u).1, (hGs u).1, ← e, ← add_smul, sub_add_cancel, one_smul, sub_self]
  have hψ : ∀ τ u, b.2.2 u = b'.2.2 u → ψ (τ, u) = b.2.2 u ∧
      Φ.toFun (act (L.label x) (L.lift₂ (ψ (τ, u)))) - M (τ, upperSide u) = 0 := fun τ u e => by
    have h1 : ψ (τ, u) = b.2.2 u := by
      simp only [ψ, ContinuousMap.coe_mk, ← e]
      ring
    refine ⟨h1, ?_⟩
    simp only [h1, M, (hFs u).2, (hGs u).2, ← e, ← add_smul, sub_add_cancel, one_smul, sub_self]
  have hx₁ : b.2.1 firstEnd = b'.2.1 firstEnd := congrArg Prod.fst hx'
  have hx₂ : b.2.2 firstEnd = b'.2.2 firstEnd := congrArg Prod.snd hx'
  obtain ⟨C, hC, hCs, hC0⟩ := exists_continuous_of_sides (T := I) (E := ℝ × ℝ)
    (a := fun τ u => Φ.toFun (L.lift₁ (φ (τ, u))) - M (τ, lowerSide u))
    (b := fun τ u => Φ.toFun (act (L.label x) (L.lift₂ (ψ (τ, u)))) - M (τ, upperSide u))
    ((hα.comp φ.continuous).sub
      (hM.comp (continuous_fst.prodMk (lowerSide.continuous.comp continuous_snd))))
    ((hβ.comp ψ.continuous).sub
      (hM.comp (continuous_fst.prodMk (upperSide.continuous.comp continuous_snd)))) fun τ =>
      ⟨(hφ τ _ hx₁).2, (hψ τ _ hx₂).2, (hφ τ _ e₁).2, (hψ τ _ e₂).2⟩
  let K : C(I × lens, ℝ × ℝ) := ⟨fun q => proj (Φ.invFun (M q + C q)) - latticePoint c,
    (hproj.comp_continuous (Φ.contDiff_invFun.continuous.comp (hM.add hC))
      fun q => Φ.invFun_mem _).sub continuous_const⟩
  refine ⟨⟨⟨fun τ => (K.curry τ, φ.curry τ, ψ.curry τ), by fun_prop⟩, ?_, ?_⟩, fun τ =>
    ⟨fun z q hq => ?_, ?_, ⟨n, ?_⟩, c' + ab (L.label x) - c, fun u => ⟨?_, ?_⟩⟩⟩
  · refine Prod.ext (ContinuousMap.ext fun z => ?_) (Prod.ext (ContinuousMap.ext fun u => ?_)
      (ContinuousMap.ext fun u => ?_))
    · have h0 : C (0, z) = 0 := hC0 0 (funext fun u => ?_) (funext fun u => ?_) z
      · simp [K, M, h0, Φ.left_inv _ (hFd z), hFp]
      · simp [M, φ, (hFs u).1]
      · simp [M, ψ, (hFs u).2]
    · simp [φ]
    · simp [ψ]
  · refine Prod.ext (ContinuousMap.ext fun z => ?_) (Prod.ext (ContinuousMap.ext fun u => ?_)
      (ContinuousMap.ext fun u => ?_))
    · have h0 : C (1, z) = 0 := hC0 1 (funext fun u => ?_) (funext fun u => ?_) z
      · simp [K, M, h0, Φ.left_inv _ (hGd z), hGp]
      · simp [M, φ, (hGs u).1]
      · simp [M, ψ, (hGs u).2]
    · simp [φ]
    · simp [ψ]
  · refine off_proj (Φ.invFun_mem (M (τ, z) + C (τ, z))) (q + c) ?_
    rw [PuncturedTorus.latticePoint_add, ← hq]
    simp [K]
  · exact (Prod.ext (hφ τ _ hx₁).1 (hψ τ _ hx₂).1).trans hx
  · exact (Prod.ext (hφ τ _ e₁).1 (hψ τ _ e₂).1).trans hn
  · simp [K, (hCs τ u).1, Φ.left_inv _ (hd₁ _), hc]
  · change proj (Φ.invFun (M (τ, upperSide u) + C (τ, upperSide u))) - latticePoint c =
      γ' (ψ (τ, u)) + _
    rw [(hCs τ u).2, add_sub_cancel, Φ.left_inv _ (hd₂' _), proj_act _ (hd₂ _), hc',
      sub_eq_add_neg _ c, PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_add,
      PuncturedTorus.latticePoint_neg]
    abel

/-- Two bigons from one crossing to another are homotopic exactly if their sides end at the same
parameters of the lifted curves. -/
theorem joinedIn_bigonMaps_iff (h : IsClosedCurve γ) (h' : IsClosedCurve γ')
    {b b' : C(lens, ℝ × ℝ) × C(SideParam, ℝ) × C(SideParam, ℝ)} (hb : b ∈ bigonMaps γ γ' x y)
    (hb' : b' ∈ bigonMaps γ γ' x y) : JoinedIn (bigonMaps γ γ' x y) b b' ↔
      b.2.1 lastEnd = b'.2.1 lastEnd ∧ b.2.2 lastEnd = b'.2.2 lastEnd := by
  refine ⟨fun ⟨p, hp⟩ => ?_, fun e => joinedIn_bigonMaps h h' hb hb' e.1 e.2⟩
  have hd : IsDiscrete (range fun n : ℤ × ℤ => y + latticePoint n) := by
    rw [← image_univ]
    exact IsDiscrete.univ.image ((Homeomorph.addLeft y).isInducing.comp
      (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real).isInducing)
  have hc : Continuous fun τ => ((p τ).2.1 lastEnd, (p τ).2.2 lastEnd) := by fun_prop
  have h1 := isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn (fun τ _ =>
    let ⟨n, hn⟩ := (hp τ).2.2.1
    ⟨n, hn.symm⟩) (mem_univ 0) (mem_univ 1)
  simpa using h1

/-! ### The differential as a sum over homotopy classes -/

/-- The bigon is an orientation preserving immersion with smooth sides. -/
def IsImmersedBigon (b : C(lens, ℝ × ℝ) × C(SideParam, ℝ) × C(SideParam, ℝ)) : Prop :=
  ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
    (∀ z : lens, b.1 z = f z ∧ 0 < cross (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))) ∧
    ∀ u : SideParam, b.2.1 u = φ u ∧ b.2.2 u = ψ u

/-- There is a bigon with given ends of its sides exactly if one of the continuous maps with these
ends is an immersion. -/
theorem isBigon_iff_exists_mem_bigonMaps {n : ℤ × ℤ} :
    IsBigon γ γ' x.1 (y.1 + n.1) x.2 (y.2 + n.2) ↔ ∃ b ∈ bigonMaps γ γ' x y,
      IsImmersedBigon b ∧ (b.2.1 lastEnd, b.2.2 lastEnd) = y + latticePoint n := by
  constructor
  · rintro ⟨f, φ, ψ, p, hf, hφ, hψ, e1, e2, e3, e4, himm, hside⟩
    have e : (φ 1, ψ 1) = y + latticePoint n := Prod.ext e2 e4
    exact ⟨⟨⟨fun z => f z, hf.continuous.comp continuous_subtype_val⟩,
        ⟨fun u => φ u, hφ.continuous.comp continuous_subtype_val⟩,
        ⟨fun u => ψ u, hψ.continuous.comp continuous_subtype_val⟩⟩,
      ⟨fun z => (himm z z.2).2, Prod.ext e1 e3, ⟨n, e⟩, p, fun u => hside u u.2⟩,
      ⟨f, φ, ψ, hf, hφ, hψ, fun z => ⟨rfl, (himm z z.2).1⟩, fun u => ⟨rfl, rfl⟩⟩, e⟩
  · rintro ⟨b, ⟨hoff, hx, -, p, hside⟩, ⟨f, φ, ψ, hf, hφ, hψ, hb, hs⟩, e⟩
    refine ⟨f, φ, ψ, p, hf, hφ, hψ, (hs firstEnd).1.symm.trans (congrArg Prod.fst hx),
      (hs lastEnd).1.symm.trans (congrArg Prod.fst e),
      (hs firstEnd).2.symm.trans (congrArg Prod.snd hx),
      (hs lastEnd).2.symm.trans (congrArg Prod.snd e),
      fun z hz => ⟨(hb ⟨z, hz⟩).2, fun q hq => hoff ⟨z, hz⟩ q ((hb ⟨z, hz⟩).1.trans hq)⟩,
      fun u hu => ?_⟩
    have h1 := hside ⟨u, hu⟩
    rw [(hs ⟨u, hu⟩).1, (hs ⟨u, hu⟩).2] at h1
    exact ⟨(hb (lowerSide ⟨u, hu⟩)).1.symm.trans h1.1, (hb (upperSide ⟨u, hu⟩)).1.symm.trans h1.2⟩

/-- The coefficients of the differential are sums over the homotopy classes of bigons with an
immersed member: every class has a pair of numbers of turns of its sides, different classes have
different pairs, and a class contributes the transport of the local systems along its sides. -/
theorem exists_turns_bigonMatrix_eq_finsum (c c' : DecoratedCurve)
    (x y : intersectionParameters c.curve c'.curve) :
    ∃ turns : ZerothHomotopy (bigonMaps c.curve c'.curve x y) → ℤ × ℤ, turns.Injective ∧
      (∀ b, (b.1.2.1 lastEnd, b.1.2.2 lastEnd) = y + latticePoint (turns (.mk b))) ∧
      ∀ i j, bigonMatrix c c' (x, i) (y, j) =
        ∑ᶠ q ∈ ZerothHomotopy.mk '' {b | IsImmersedBigon b.1},
          ((c'.monodromy ^ (turns q).2 : GL (Fin c'.rank) (ZMod 2)) :
              Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) j.1 i.1 *
            ((c.monodromy ^ (turns q).1 : GL (Fin c.rank) (ZMod 2)) :
              Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) j.2 i.2 := by
  classical
  choose n hn using fun b : bigonMaps c.curve c'.curve x y => b.2.2.2.1
  have key : ∀ b b', Joined b b' ↔ n b = n b' := fun b b' => by
    rw [← joinedIn_iff_joined b.2 b'.2,
      joinedIn_bigonMaps_iff c.isImmersed.1 c'.isImmersed.1 b.2 b'.2, ← Prod.mk_inj, hn b, hn b',
      add_right_inj, latticePoint_injective.eq_iff]
  let turns : ZerothHomotopy (bigonMaps c.curve c'.curve x y) → ℤ × ℤ :=
    Quotient.lift n fun b b' h => (key b b').1 h
  have hinj : turns.Injective := by
    rintro ⟨b⟩ ⟨b'⟩ h
    exact Quotient.sound ((key b b').2 h)
  refine ⟨turns, hinj, hn, fun i j => ?_⟩
  rw [← finsum_mem_image (g := turns) (f := fun n =>
      ((c'.monodromy ^ n.2 : GL (Fin c'.rank) (ZMod 2)) :
          Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) j.1 i.1 *
        ((c.monodromy ^ n.1 : GL (Fin c.rank) (ZMod 2)) :
          Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) j.2 i.2) hinj.injOn, finsum_mem_def,
    bigonMatrix]
  refine finsum_congr fun m => ?_
  rw [indicator_apply]
  refine if_congr (isBigon_iff_exists_mem_bigonMaps.trans ?_) rfl rfl
  rw [image_image, mem_image]
  constructor
  · rintro ⟨b, hb, himm, e⟩
    exact ⟨⟨b, hb⟩, himm, latticePoint_injective (add_left_cancel ((hn ⟨b, hb⟩).symm.trans e))⟩
  · rintro ⟨b, himm, rfl⟩
    exact ⟨b, b.2, himm, hn b⟩

end BorderedFloer.CurveFloer
