/-
Lifts of simple closed curves to a universal covering and their deck transformations.
-/
import Canon.Surface.CurveGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Topology.DiscCone
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Deck transformations of curves

Let `p : X → S` be a quotient covering by a group `G` with `X` simply connected.  A simple closed
curve lifts to a line `L` with `L (t + 1) = γ • L t`.  Its conjugacy class up to inversion depends
only on the isotopy class of the curve, and the curve bounds a disc when `γ = 1`.

* `Surface.IsDeckLift G p C L γ`: a lift; existence, isotopies, translates, reversal.
* `Surface.IsDeckLift.exists_conj_eq`: two lifts of one curve.
* `Surface.IsDeckLift.exists_conj_eq_of_mem`: two lifts in one class of the curve graph.
* `Surface.IsDeckLift.boundsDisk`, `Surface.IsDeckLift.ne_one`.
-/

open Set Function Topology

namespace Surface

variable {G X S : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  {p : X → S}

/-- The line `L` is a lift of the simple closed curve `C`, moved by `γ` over each period. -/
structure IsDeckLift (G : Type*) [Group G] [MulAction G X] (p : X → S) (C : Set S) (L : ℝ → X)
    (γ : G) : Prop where
  continuous : Continuous L
  map_add_one : ∀ t, L (t + 1) = γ • L t
  range_eq : range (p ∘ L) = C
  eq_imp : ∀ t t', p (L t) = p (L t') → ∃ n : ℤ, t' = t + n

omit [TopologicalSpace X] in
/-- A line moved by `γ` over one period is moved by its powers over several. -/
theorem map_add_intCast_deck {L : ℝ → X} {γ : G} (h : ∀ t, L (t + 1) = γ • L t) (t : ℝ) (n : ℤ) :
    L (t + n) = γ ^ n • L t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h, ih, smul_smul, add_comm, zpow_one_add]
  | pred m ih =>
    have e := h (t + ((-(m : ℤ) - 1 : ℤ) : ℝ))
    have harg : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(m : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [harg, ih] at e
    rw [eq_comm, ← eq_inv_smul_iff, smul_smul] at e
    rw [e, sub_eq_neg_add, zpow_add, zpow_neg_one]

namespace IsDeckLift

variable {C : Set S} {L L' : ℝ → X} {γ γ' : G}

/-- The projection of a lift has period one. -/
theorem periodic (h : IsDeckLift G p C L γ) (hp : IsQuotientCoveringMap p G) (t : ℝ) :
    p (L (t + 1)) = p (L t) := by
  rw [h.map_add_one, hp.map_smul]

end IsDeckLift

section Lifting

variable [SimplyConnectedSpace X]

omit [SimplyConnectedSpace X] in
/-- A simple closed curve has a lift. -/
theorem exists_isDeckLift (hp : IsQuotientCoveringMap p G) {C : Set S}
    (hC : IsSimpleClosedCurve C) : ∃ L γ, IsDeckLift G p C L γ := by
  obtain ⟨c, hc, rfl⟩ := hC
  obtain ⟨e₀, he₀⟩ := hp.surjective (c (Circle.exp (2 * Real.pi * 0)))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun t => c (Circle.exp (2 * Real.pi * t)), hc.continuous.comp (by fun_prop)⟩ : C(ℝ, S))
    0 e₀ he₀
  have hLp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)) := congrFun hL
  have hper : ∀ t, p (L (t + 1)) = p (L t) := fun t => by
    rw [hLp, hLp, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (hper 0)
  refine ⟨L, γ, L.continuous, congrFun (hp.isCoveringMap.eq_of_comp_eq
    (L.continuous.comp (continuous_add_const 1))
    ((hp.toContinuousConstSMul.continuous_const_smul γ).comp L.continuous)
    (funext fun t => (hper t).trans (hp.map_smul γ).symm) 0 hγ.symm), ?_, fun t t' e => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (hLp t).symm⟩)
      (range_subset_iff.2 fun w => ?_)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    refine ⟨s / (2 * Real.pi), ?_⟩
    rw [Function.comp_apply, hLp, mul_div_cancel₀ _ (by positivity)]
  · rw [hLp, hLp] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective e.symm)
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩

namespace IsDeckLift

variable {C D : Set S} {L L' : ℝ → X} {γ γ' : G}

omit [SimplyConnectedSpace X] in
/-- An isotopy carries a lift along, with the same deck transformation. -/
theorem exists_of_isotopicB (h : IsDeckLift G p C L γ) (hp : IsQuotientCoveringMap p G)
    (hCD : IsotopicB C D) : ∃ L', IsDeckLift G p D L' γ := by
  obtain ⟨F, hF, hemb, hF0, hF1⟩ := hCD
  set x : ℝ → C := fun t => ⟨p (L t), h.range_eq.subset (mem_range_self t)⟩
  have hxc : Continuous x := (hp.isCoveringMap.continuous.comp h.continuous).subtype_mk _
  have hxs : Surjective x := fun y => by
    obtain ⟨t, ht⟩ := h.range_eq.symm.subset y.2
    exact ⟨t, Subtype.ext ht⟩
  have hxp : ∀ t, x (t + 1) = x t := fun t => Subtype.ext (h.periodic hp t)
  set H : C(ℝ × ℝ, S) := ⟨fun y => F (projIcc 0 1 zero_le_one y.1, x y.2),
    hF.comp ((continuous_projIcc.comp continuous_fst).prodMk (hxc.comp continuous_snd))⟩ with hH
  have h0 : ∀ t, p (L t) = H (0, t) := fun t => by
    simp only [hH, ContinuousMap.coe_mk, projIcc_left]
    exact (hF0 (x t)).symm
  obtain ⟨M, ⟨hM0, hM⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts H (0, 0) (L 0) (h0 0)
  have hMp : ∀ y, p (M y) = H y := congrFun hM
  have hz : ∀ t, M (0, t) = L t := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (M.continuous.comp (continuous_const.prodMk continuous_id)) h.continuous
    (funext fun t => (hMp _).trans (h0 t).symm) 0 hM0)
  have hMγ : ∀ u t, M (u, t + 1) = γ • M (u, t) := fun u t => congrFun
    (hp.isCoveringMap.eq_of_comp_eq (g₁ := fun y : ℝ × ℝ => M (y.1, y.2 + 1))
      (g₂ := fun y : ℝ × ℝ => γ • M y) (by fun_prop)
      ((hp.toContinuousConstSMul.continuous_const_smul γ).comp M.continuous)
      (funext fun y => by
        simp only [Function.comp_apply, hMp, hp.map_smul, hH, ContinuousMap.coe_mk, hxp])
      (0, 0) (by simp only [hz, h.map_add_one])) (u, t)
  have hM1 : ∀ t, p (M (1, t)) = F (1, x t) := fun t => by
    rw [hMp]
    simp only [hH, ContinuousMap.coe_mk, projIcc_right]
    rfl
  refine ⟨fun t => M (1, t), M.continuous.comp (continuous_const.prodMk continuous_id),
    fun t => hMγ 1 t, ?_, fun t t' e => ?_⟩
  · rw [← hF1, ← hxs.range_comp fun y => F (1, y)]
    exact congrArg range (funext hM1)
  · rw [hM1, hM1] at e
    exact h.eq_imp t t' (congrArg Subtype.val ((hemb 1).injective e))

omit [SimplyConnectedSpace X] in
/-- The deck transformations of two lifts of one curve are conjugate up to inversion. -/
theorem exists_conj_eq [T2Space S] (h : IsDeckLift G p C L γ) (h' : IsDeckLift G p C L' γ')
    (hp : IsQuotientCoveringMap p G) :
    ∃ j, γ' = j * γ * j⁻¹ ∨ γ' = j * γ⁻¹ * j⁻¹ := by
  have hper : Periodic (fun t => p (L t)) 1 := h.periodic hp
  set c : AddCircle (1 : ℝ) → S := hper.lift with hc
  have hcc : Continuous c := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact hp.isCoveringMap.continuous.comp h.continuous
  have hci : Injective c := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro e
    obtain ⟨n, hn⟩ := h.eq_imp a b e
    rw [hn]
    simp
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hemb : IsEmbedding c := (hcc.isClosedEmbedding hci).isEmbedding
  have hmem : ∀ t, p (L' t) ∈ range c := fun t => by
    obtain ⟨s, hs⟩ := (h.range_eq.trans h'.range_eq.symm).symm.subset ⟨t, rfl⟩
    exact ⟨(s : AddCircle (1 : ℝ)), hs⟩
  set φ : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t => hemb.toHomeomorph.symm ⟨p (L' t), hmem t⟩,
    hemb.toHomeomorph.symm.continuous.comp
      ((hp.isCoveringMap.continuous.comp h'.continuous).subtype_mk hmem)⟩
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (φ 0)
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts φ 0 s₀ hs₀
  have hpτ : ∀ t, p (L (τ t)) = p (L' t) := fun t =>
    (congrArg c (congrFun hτ t)).trans
      (congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨p (L' t), hmem t⟩))
  obtain ⟨j, hj⟩ := hp.apply_eq_iff_mem_orbit.1 (hpτ 0).symm
  have hall : ∀ t, j • L (τ t) = L' t := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (((hp.toContinuousConstSMul.continuous_const_smul j).comp h.continuous).comp τ.continuous)
    h'.continuous (funext fun t => (hp.map_smul j).trans (hpτ t)) 0 hj)
  obtain ⟨d, hd⟩ := h.eq_imp (τ 0) (τ 1) (by rw [hpτ, hpτ, ← h'.periodic hp 0, zero_add])
  have hconj : γ' = j * γ ^ d * j⁻¹ := by
    refine inv_mul_eq_one.1 (hp.eq_one_of_smul_eq
      (e := L' 0) (g := (j * γ ^ d * j⁻¹)⁻¹ * γ') ?_) |>.symm
    rw [mul_smul, inv_smul_eq_iff, ← h'.map_add_one, zero_add, ← hall 1, hd,
      map_add_intCast_deck h.map_add_one, ← hall 0, smul_smul, smul_smul,
      mul_assoc (j * γ ^ d), inv_mul_cancel, mul_one]
  -- the parameter change has degree one
  have hinjτ : ∀ t t' : ℝ, (∃ m : ℤ, τ t' = τ t + m) → ∃ n : ℤ, t' = t + n :=
    fun t t' ⟨m, hm⟩ => h'.eq_imp t t' (by
      rw [← hpτ, ← hpτ, hm, map_add_intCast_deck h.map_add_one, hp.map_smul])
  have hd1 : d = 1 ∨ d = -1 := by
    rcases lt_trichotomy d 0 with hlt | rfl | hgt
    · by_contra hcon
      have hd2 : (d : ℝ) ≤ -2 := by exact_mod_cast (show d ≤ -2 by omega)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one τ.continuous.continuousOn
        (show τ 0 - 1 ∈ Icc (τ 1) (τ 0) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hinjτ 0 t ⟨-1, by rw [he]; push_cast; ring⟩
      rw [zero_add] at hk
      subst hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by
        have h1 : (0 : ℤ) ≤ k := by exact_mod_cast ht.1
        have h2 : k ≤ 1 := by exact_mod_cast ht.2
        omega
      · push_cast at he; linarith
      · push_cast at he; linarith
    · exfalso
      rw [Int.cast_zero, add_zero] at hd
      set f := fun t => τ (t + 1 / 2) - τ t with hf
      have hfc : Continuous f := by fun_prop
      obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ f '' uIcc 0 (1 / 2) :=
        intermediate_value_uIcc hfc.continuousOn (by
          have hf0 : f (1 / 2) = -f 0 := by simp only [hf]; norm_num; linarith
          rw [hf0, mem_uIcc]
          rcases le_total (f 0) 0 with h0 | h0
          · exact .inl ⟨h0, by linarith⟩
          · exact .inr ⟨by linarith, h0⟩)
      obtain ⟨k, hk⟩ := hinjτ t (t + 1 / 2) ⟨0, by simp only [hf] at ht; push_cast; linarith⟩
      have hk' : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
      omega
    · by_contra hcon
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one τ.continuous.continuousOn
        (show τ 0 + 1 ∈ Icc (τ 0) (τ 1) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hinjτ 0 t ⟨1, by rw [he]; push_cast; ring⟩
      rw [zero_add] at hk
      subst hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by
        have h1 : (0 : ℤ) ≤ k := by exact_mod_cast ht.1
        have h2 : k ≤ 1 := by exact_mod_cast ht.2
        omega
      · push_cast at he; linarith
      · push_cast at he; linarith
  refine ⟨j, ?_⟩
  rcases hd1 with rfl | rfl
  · exact Or.inl (by rw [hconj, zpow_one])
  · exact Or.inr (by rw [hconj, zpow_neg_one])

omit [SimplyConnectedSpace X] in
/-- The deck transformations of two members of one class are conjugate up to inversion. -/
theorem exists_conj_eq_of_mem [T2Space S] (h : IsDeckLift G p C L γ)
    (h' : IsDeckLift G p D L' γ') (hp : IsQuotientCoveringMap p G) {a : EssentialCurveClass S}
    (hC : C ∈ a) (hD : D ∈ a) : ∃ j, γ' = j * γ * j⁻¹ ∨ γ' = j * γ⁻¹ * j⁻¹ := by
  obtain ⟨hC', rfl⟩ := hC
  obtain ⟨hD', e⟩ := hD
  obtain ⟨L'', h''⟩ := h.exists_of_isotopicB hp
    (((MulticurveClass.mk_eq_mk_iff _ _).1 (congrArg Subtype.val e)).symm)
  exact h''.exists_conj_eq h' hp

/-- **A curve with a closed lift bounds a disc.** -/
theorem boundsDisk [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (h : IsDeckLift G p C L γ) (hp : IsQuotientCoveringMap p G) (hγ : γ = 1) :
    BoundsDisk C := by
  subst hγ
  have hper : Periodic L 1 := fun t => by rw [h.map_add_one, one_smul]
  have hlc : Continuous hper.lift := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact h.continuous
  set e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  set ℓ : C(Circle, X) := ⟨fun w => hper.lift (e.symm w), hlc.comp e.symm.continuous⟩
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic
    (CurveSystem.nullhomotopic_of_simplyConnectedSpace ℓ)
  classical
  set F : ℂ → S := fun z =>
    if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then p (g ⟨z, hz⟩) else p (L 0) with hF
  have hFv : ∀ z : Metric.closedBall (0 : ℂ) 1, F z = p (g z) := fun z => dif_pos z.2
  have hFc : ContinuousOn F (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hp.isCoveringMap.continuous.comp g.continuous).congr fun z => (hFv z).symm
  have hFs : ∀ w : Circle, F w = p (ℓ w) := fun w =>
    (hFv (Circle.toClosedBall w)).trans (congrArg p (hg w))
  have hℓi : Injective fun w => p (ℓ w) := by
    intro a b hab
    refine e.symm.injective ?_
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e.symm a)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm b)
    rw [← hs, ← ht]
    simp only [ℓ, ContinuousMap.coe_mk, ← hs, ← ht] at hab
    obtain ⟨n, hn⟩ := h.eq_imp s t hab
    rw [hn]
    simp
  have hcharts : Canon.HasPlaneCharts S := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, mem_chart_source _ x⟩
  obtain ⟨D, hD, hDs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hcharts hFc (by
    intro a ha b hb hab
    exact congrArg Subtype.val (hℓi (((hFs ⟨a, ha⟩).symm.trans hab).trans (hFs ⟨b, hb⟩))))
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => D z, ((continuousOn_iff_continuous_domRestrict.1
    hD.continuousOn).isClosedEmbedding
    fun a b hab => Subtype.ext (hD.injOn a.2 b.2 hab)).isEmbedding, ?_⟩
  have himg : (fun z : Metric.closedBall (0 : ℂ) 1 => D z) '' {z | ‖(z : ℂ)‖ = 1} =
      D '' Metric.sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, Metric.sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  rw [himg, hDs, ← h.range_eq]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e.symm ⟨z, hz⟩)
    refine ⟨s, ?_⟩
    rw [hFs ⟨z, hz⟩]
    simp only [ℓ, ContinuousMap.coe_mk, ← hs]
    rfl
  · rintro ⟨t, rfl⟩
    refine ⟨e (t : AddCircle (1 : ℝ)), (e (t : AddCircle (1 : ℝ))).2, ?_⟩
    rw [hFs]
    simp only [ℓ, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    rfl

/-- The deck transformation of an essential curve is not trivial. -/
theorem ne_one [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (h : IsDeckLift G p C L γ) (hp : IsQuotientCoveringMap p G) (hC : IsEssentialCurve C) :
    γ ≠ 1 :=
  fun hγ => hC.2.1 (h.boundsDisk hp hγ)

end IsDeckLift

end Lifting

end Surface
