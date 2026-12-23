/-
The degrees of an embedding of the open solid torus into itself that keeps the core.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tube.Torus
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap

/-!
# Embeddings of the solid torus that keep the core

An open embedding of `S¹ × ℂ` into itself that carries the core onto the core acts on a torus about
the core, up to homotopy, by a matrix that is inverted by a linear motion of the solid torus.

Route: the embedding and its inverse near the core are composed; both matrices are triangular,
so their diagonal entries are units.  No homology is used.

## Main results

* `Canon.CoreStraightening.turn`: the linear motions of the solid torus;
* `Canon.CoreStraightening.exists_turn_homotopic_id`.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.CoreStraightening

open Manifold.CollaredDisc (direction)

attribute [local instance] finrank_real_complex_fact'

/-- Conjugation or the identity, after the sign. -/
def signConj (c : ℤ) : ℂ ≃L[ℝ] ℂ :=
  if c = 1 then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

/-- Doing it twice gives the identity. -/
theorem signConj_signConj (c : ℤ) (w : ℂ) : signConj c (signConj c w) = w := by
  by_cases h : c = 1 <;> simp [signConj, h]

/-- It keeps the absolute value. -/
theorem norm_signConj (c : ℤ) (w : ℂ) : ‖signConj c w‖ = ‖w‖ := by
  by_cases h : c = 1 <;> simp [signConj, h]

/-- On the circle it is the power by the sign. -/
theorem signConj_coe {c : ℤ} (hc : c = 1 ∨ c = -1) (u : Circle) :
    signConj c u = ((u ^ c : Circle) : ℂ) := by
  rcases hc with rfl | rfl <;> simp [signConj, ← Circle.coe_inv_eq_conj]

/-- The power maps of the circle are smooth. -/
theorem contMDiff_zpow (a : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ a := by
  cases a with
  | ofNat n => simpa using (contMDiff_pow (I := 𝓡 1) (n := ∞) (G := Circle) n)
  | negSucc n =>
    simpa [zpow_negSucc] using (contMDiff_pow (I := 𝓡 1) (n := ∞) (G := Circle) (n + 1)).inv

/-- The linear motion `(z, w) ↦ (z ^ a, z ^ b σ w)` of the solid torus, `σ` the identity for
`c = 1` and the conjugation otherwise, for a unit `a`. -/
def turn {a : ℤ} (ha : a = 1 ∨ a = -1) (b c : ℤ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1 ^ a, ((p.1 ^ b : Circle) : ℂ) * signConj c p.2)
  invFun p := (p.1 ^ a, signConj c (((p.1 ^ (-(a * b)) : Circle) : ℂ) * p.2))
  left_inv p := by
    have haa : (p.1 ^ a) ^ a = p.1 := by rcases ha with rfl | rfl <;> simp
    refine Prod.ext haa ?_
    show signConj c (_ * (_ * signConj c p.2)) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, show (p.1 ^ a) ^ (-(a * b)) * p.1 ^ b = 1 by
      rw [← zpow_mul, ← zpow_add]
      rcases ha with rfl | rfl <;> simp]
    simp [signConj_signConj]
  right_inv p := by
    have haa : (p.1 ^ a) ^ a = p.1 := by rcases ha with rfl | rfl <;> simp
    refine Prod.ext haa ?_
    show _ * signConj c (signConj c _) = p.2
    rw [signConj_signConj, ← mul_assoc, ← Circle.coe_mul,
      show (p.1 ^ a) ^ b * p.1 ^ (-(a * b)) = 1 by rw [← zpow_mul, ← zpow_add]; simp]
    simp
  contMDiff_toFun := ((contMDiff_zpow a).comp contMDiff_fst).prodMk
    (contDiff_mul.contMDiff.comp
      ((contMDiff_coe_sphere.comp ((contMDiff_zpow b).comp contMDiff_fst)).prodMk_space
        ((signConj c).contDiff.contMDiff.comp contMDiff_snd)))
  contMDiff_invFun := ((contMDiff_zpow a).comp contMDiff_fst).prodMk
    ((signConj c).contDiff.contMDiff.comp (contDiff_mul.contMDiff.comp
      ((contMDiff_coe_sphere.comp ((contMDiff_zpow _).comp contMDiff_fst)).prodMk_space
        contMDiff_snd)))

/-- The formula of a linear motion. -/
theorem turn_apply {a : ℤ} (ha : a = 1 ∨ a = -1) (b c : ℤ) (p : Circle × ℂ) :
    turn ha b c p = (p.1 ^ a, ((p.1 ^ b : Circle) : ℂ) * signConj c p.2) := rfl

/-- A linear motion keeps the distance from the core. -/
theorem norm_turn_snd {a : ℤ} (ha : a = 1 ∨ a = -1) (b c : ℤ) (p : Circle × ℂ) :
    ‖(turn ha b c p).2‖ = ‖p.2‖ := by
  rw [turn_apply, norm_mul, Circle.norm_coe, one_mul, norm_signConj]

/-- The point of the solid torus at distance one from the core. -/
def rim (t : Torus) : Circle × ℂ := (t.1, (t.2 : ℂ))

/-- The points of distance one depend continuously on their parameters. -/
theorem continuous_rim : Continuous rim :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

/-- On the torus a linear motion is a matrix. -/
theorem turn_rim {a : ℤ} (ha : a = 1 ∨ a = -1) (b : ℤ) {c : ℤ} (hc : c = 1 ∨ c = -1) (t : Torus) :
    turn ha b c (rim t) = rim (torusMatrixMap a 0 b c t) := by
  simp [turn_apply, rim, signConj_coe hc, torusMatrixMap, torusCharacter]

/-- The matrix of the composite of two triangular maps of the torus. -/
theorem torusMatrixMap_comp (a c d a' c' d' : ℤ) :
    (torusMatrixMap a' 0 c' d').comp (torusMatrixMap a 0 c d) =
      torusMatrixMap (a' * a) 0 (c' * a + d' * c) (d' * d) := by
  refine ContinuousMap.ext fun t => Prod.ext ?_ ?_ <;>
    simp [torusMatrixMap, torusCharacter, ← zpow_mul, mul_zpow, zpow_add, mul_comm _ a,
      mul_comm _ c, mul_comm _ d, mul_assoc]

/-- Points off the core read as pairs of angles. -/
def toTorus : C({p : Circle × ℂ // p.2 ≠ 0}, Torus) :=
  ⟨fun p => (p.1.1, direction p.1.2), (continuous_fst.comp continuous_subtype_val).prodMk
    (Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) fun p => p.2)⟩

/-- An open embedding of the solid torus into itself that keeps the core acts on the torus of
radius `ε` by a triangular matrix. -/
theorem exists_homotopic_triangular (G : C(Circle × ℂ, Circle × ℂ))
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ a c d, (transitionTorusMap G hε hG).Homotopic (torusMatrixMap a 0 c d) := by
  obtain ⟨θ, a, hk⟩ :=
    exists_eq_exp_mul_zpow (⟨fun z => (G (z, 0)).1, by fun_prop⟩ : C(Circle, Circle))
  obtain ⟨a', b, c, d, hM⟩ := exists_homotopic_torusMatrixMap (transitionTorusMap G hε hG)
  have hka : ((⟨fun z => (G (z, 0)).1, by fun_prop⟩ : C(Circle, Circle)).comp
      ContinuousMap.fst).Homotopic (torusCharacter a 0) :=
    ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * θ x.2.1) * x.2.1 ^ a, by fun_prop⟩,
      fun p => by simpa using (hk p.1).symm, fun p => by simp [torusCharacter]⟩⟩
  have hfst : (torusCharacter a' b).Homotopic (torusCharacter a 0) :=
    (((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hM).symm.trans
      (homotopic_fst_transitionTorusMap hε hG)).trans hka
  obtain ⟨rfl, rfl⟩ := torusCharacter_inj hfst
  exact ⟨a', c, d, hM⟩

/-- **The torus about the kept core.**  After a linear motion, an open embedding of the solid
torus into itself that carries the core onto the core is, on the torus of radius one and read in
angles, homotopic to the identity. -/
theorem exists_turn_homotopic_id {G : Circle × ℂ → Circle × ℂ} (hG : IsOpenEmbedding G)
    (hcore : ∀ p, (G p).2 = 0 ↔ p.2 = 0) (hsurj : ∀ z, ∃ z', G (z', 0) = (z, 0)) :
    ∃ (a b c : ℤ) (ha : a = 1 ∨ a = -1), (c = 1 ∨ c = -1) ∧
      ∀ M : C(Torus, {p : Circle × ℂ // p.2 ≠ 0}),
        (∀ t, (M t : Circle × ℂ) = G (turn ha b c (rim t))) →
          (toTorus.comp M).Homotopic (ContinuousMap.id Torus) := by
  let G₁ : C(Circle × ℂ, Circle × ℂ) := ⟨G, hG.continuous⟩
  have hG₁ : ∀ z w, (G₁ (z, w)).2 = 0 ↔ w = 0 := fun z w => hcore (z, w)
  -- an inverse near the core
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) hG.isOpen_range (by
      rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
      obtain ⟨z', hz'⟩ := hsurj z
      exact ⟨_, hz'⟩)
  obtain ⟨ε, hε, hεv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hv0 rfl))
  have hrange : ∀ z w, ‖w‖ ≤ ε → (z, w) ∈ range G := fun z w hw =>
    huv ⟨hu (mem_univ z), hεv (mem_closedBall_zero_iff.2 hw)⟩
  let e : Circle × ℂ ≃ₜ range G := hG.isEmbedding.toHomeomorph
  let cl : Circle × ℂ → Circle × ℂ := fun p => (p.1, (ε / max ε ‖p.2‖) • p.2)
  have hcl : Continuous cl := by
    refine continuous_fst.prodMk (Continuous.smul (Continuous.div₀ continuous_const
      (continuous_const.max continuous_snd.norm) fun p => ?_) continuous_snd)
    exact (lt_max_of_lt_left hε).ne'
  have hclm : ∀ p, cl p ∈ range G := fun p => hrange _ _ (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (lt_max_of_lt_left hε)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)
  have hclid : ∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → cl p = p := fun p hp => by
    simp [cl, max_eq_left hp, hε.ne']
  let H : C(Circle × ℂ, Circle × ℂ) :=
    ⟨fun p => e.symm ⟨cl p, hclm p⟩, e.symm.continuous.comp (hcl.subtype_mk hclm)⟩
  have hGH : ∀ p, G (H p) = cl p := fun p => by
    have h := congrArg Subtype.val (e.apply_symm_apply ⟨cl p, hclm p⟩)
    exact h
  have hHG : ∀ p, ‖(G p).2‖ ≤ ε → H (G p) = p := fun p hp =>
    hG.injective ((hGH _).trans (hclid _ hp))
  have hH : ∀ z w, (H (z, w)).2 = 0 ↔ w = 0 := fun z w => by
    rw [← hcore, hGH]
    simp [cl, hε.ne', (lt_max_of_lt_left hε (c := ‖w‖)).ne']
  -- the two matrices
  obtain ⟨a, c, d, hMG⟩ := exists_homotopic_triangular G₁ hG₁ one_ne_zero
  obtain ⟨a', c', d', hMH⟩ := exists_homotopic_triangular H hH hε.ne'
  obtain ⟨δ, hδ, hδ1, hsmall⟩ : ∃ δ > 0, δ ≤ 1 ∧
      ∀ z w, ‖w‖ ≤ δ → ‖(G (z, w)).2‖ ≤ ε := by
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ)))
      (isOpen_lt (continuous_snd.comp hG.continuous).norm (continuous_const (y := ε))) (by
        rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
        simp [(hcore (z, 0)).2 rfl, hε])
    obtain ⟨δ, hδ, hδv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hv0 rfl))
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun z w hw => ?_⟩
    have h : (z, w) ∈ u ×ˢ v :=
      ⟨hu (mem_univ z), hδv (mem_closedBall_zero_iff.2 (hw.trans (min_le_left _ _)))⟩
    exact le_of_lt (show ‖(G (z, w)).2‖ < ε from huv h)
  have hδh : (transitionTorusMap G₁ one_ne_zero hG₁).Homotopic
      (transitionTorusMap G₁ hδ.ne' hG₁) := by
    have hpos : ∀ t : unitInterval, (1 - (t : ℝ)) + t * δ ≠ 0 := fun t => by
      rcases t.2.2.lt_or_eq with h | h
      · nlinarith [t.2.1]
      · rw [h]; linarith
    have hne : ∀ x : unitInterval × Torus,
        (G (x.2.1, ((1 - (x.1 : ℝ)) + x.1 * δ) • (x.2.2 : ℂ))).2 ≠ 0 := fun x h =>
      smul_ne_zero (hpos x.1) (Circle.coe_ne_zero _) ((hcore _).1 h)
    refine ⟨⟨⟨fun x => toTorus ⟨_, hne x⟩,
      toTorus.continuous.comp ((hG.continuous.comp (by fun_prop)).subtype_mk _)⟩,
      fun p => ?_, fun p => ?_⟩⟩ <;>
    simp [transitionTorusMap, toTorus, G₁]
  have hback : ((transitionTorusMap H hε.ne' hH).comp
      (transitionTorusMap G₁ hδ.ne' hG₁)).Homotopic (ContinuousMap.id Torus) := by
    let w : Torus → Circle × ℂ := fun p => G (p.1, δ • (p.2 : ℂ))
    have hwc : Continuous w := hG.continuous.comp (by fun_prop)
    have hw : ∀ p, (w p).2 ≠ 0 := fun p h =>
      smul_ne_zero hδ.ne' (Circle.coe_ne_zero _) ((hcore _).1 h)
    have hwn : ∀ p, ‖(w p).2‖ ≤ ε := fun p => hsmall _ _ (by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, Circle.norm_coe, mul_one])
    let r : unitInterval × Torus → ℝ := fun x => (1 - (x.1 : ℝ)) * (ε / ‖(w x.2).2‖) + x.1
    have hr : ∀ x, 0 < r x := fun x => by
      have := div_pos hε (norm_pos_iff.2 (hw x.2))
      rcases x.1.2.2.lt_or_eq with h | h
      · nlinarith [x.1.2.1]
      · simp [r, h]
    have hrc : Continuous r := by
      refine Continuous.add (Continuous.mul (by fun_prop) ?_) (by fun_prop)
      exact continuous_const.div₀ (hwc.comp continuous_snd).snd.norm
        fun x => norm_ne_zero_iff.2 (hw x.2)
    let P : unitInterval × Torus → Circle × ℂ := fun x => ((w x.2).1, r x • (w x.2).2)
    have hPc : Continuous P := (hwc.comp continuous_snd).fst.prodMk
      (hrc.smul (hwc.comp continuous_snd).snd)
    have hne : ∀ x, (H (P x)).2 ≠ 0 := fun x h =>
      smul_ne_zero (hr x).ne' (hw x.2) ((hH (P x).1 (P x).2).1 h)
    refine ⟨⟨⟨fun x => toTorus ⟨H (P x), hne x⟩,
      toTorus.continuous.comp ((H.continuous.comp hPc).subtype_mk _)⟩, fun p => ?_, fun p => ?_⟩⟩
    · have hd := Manifold.CollaredDisc.coe_direction (hw p)
      have e : P (0, p) = ((w p).1, ε • (direction (w p).2 : ℂ)) := by
        simp [P, r, hd, div_eq_mul_inv, mul_assoc]
      simp [transitionTorusMap, toTorus, G₁, e, w]
    · have e : H (P (1, p)) = (p.1, δ • (p.2 : ℂ)) := by
        have : P (1, p) = w p := by simp [P, r]
        rw [this]
        exact hHG _ (hwn p)
      have hdir : direction (δ • (p.2 : ℂ)) = p.2 := Subtype.ext (by
        rw [Manifold.CollaredDisc.coe_direction (smul_ne_zero hδ.ne' (Circle.coe_ne_zero _)),
          norm_smul, Real.norm_of_nonneg hδ.le, Circle.norm_coe, mul_one, smul_smul,
          inv_mul_cancel₀ hδ.ne', one_smul])
      rw [Complex.real_smul] at hdir
      simp [toTorus, e, hdir]
  have hprod : (torusMatrixMap (a' * a) 0 (c' * a + d' * c) (d' * d)).Homotopic
      (torusMatrixMap 1 0 0 1) := by
    rw [← torusMatrixMap_comp, show torusMatrixMap 1 0 0 1 = ContinuousMap.id Torus from
      ContinuousMap.ext fun t => by simp [torusMatrixMap, torusCharacter]]
    exact (hMH.symm.comp ((hMG.symm).trans hδh)).trans hback
  have hu₁ := (torusCharacter_inj
    (show (torusCharacter (a' * a) 0).Homotopic (torusCharacter 1 0) from
      (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hprod)).1
  have hu₂ := (torusCharacter_inj
    (show (torusCharacter (c' * a + d' * c) (d' * d)).Homotopic (torusCharacter 0 1) from
      (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hprod)).2
  have ha : a = 1 ∨ a = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hu₁)
  have hd : d = 1 ∨ d = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hu₂)
  refine ⟨a, -(a * c * d), d, ha, hd, fun M hM => ?_⟩
  have hcomp : toTorus.comp M =
      (transitionTorusMap G₁ one_ne_zero hG₁).comp (torusMatrixMap a 0 (-(a * c * d)) d) := by
    refine ContinuousMap.ext fun t => ?_
    show toTorus (M t) = _
    have hMt : (M t : Circle × ℂ) = G (rim (torusMatrixMap a 0 (-(a * c * d)) d t)) := by
      rw [hM, turn_rim ha _ hd]
    simp [toTorus, hMt, transitionTorusMap, G₁, rim]
  rw [hcomp]
  have := hMG.comp (ContinuousMap.Homotopic.refl (torusMatrixMap a 0 (-(a * c * d)) d))
  refine this.trans ?_
  rw [torusMatrixMap_comp]
  have h1 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have h2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have h3 : c * a + d * -(a * c * d) = 0 := by linear_combination (-(a * c)) * h2
  rw [h1, h2, h3, show torusMatrixMap 1 0 0 1 = ContinuousMap.id Torus from
    ContinuousMap.ext fun t => by simp [torusMatrixMap, torusCharacter]]

end Canon.CoreStraightening

end
