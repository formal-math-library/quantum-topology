/-
The roots over the ball near a slice disc.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorHomology
import Mathlib.Analysis.Convex.Contractible

/-!
# The roots over the ball near the disc

Near the disc the branched cover of the ball by the `n`-th roots of a cut function is the product
of the closed disc with a small disc, the tube read with the root as the fibre coordinate.  So
this part is contractible, and off the disc it is path connected with the phase of the root
bijective on its first homology.

## Main definitions and results

* `Knot.ConicalTube.CutFunction.nearDisc`, `offDisc`, `offDiscPhase`.
* `Knot.ConicalTube.CutFunction.exists_nearDiscHomeomorph`.
* `Knot.ConicalTube.CutFunction.contractibleSpace_nearDisc`.
* `Knot.ConicalTube.CutFunction.bijective_map_nearPhase`.
-/

open Set Metric Function CategoryTheory AlgebraicTopology unitInterval
open SingularHomology (integralH1)
open scoped Manifold Topology

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E) (n : ℕ)

/-- The roots over the ball off the disc. -/
def offDisc : Set ↥(G.rootBall n) := {q | q.1.2 ≠ 0}

/-- The roots over the ball near the disc. -/
def nearDisc : Set ↥(G.rootBall n) := {q | ‖G.toFun q.1.1‖ < 1 / 8}

theorem isOpen_offDisc : IsOpen (G.offDisc n) :=
  isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const

theorem isOpen_nearDisc : IsOpen (G.nearDisc n) :=
  isOpen_lt (G.contDiff.continuous.comp (continuous_fst.comp continuous_subtype_val)).norm
    continuous_const

/-- The phase of the root off the disc. -/
def offDiscPhase : C(↥(G.offDisc n), Circle) :=
  ⟨fun q => ⟨q.1.1.2 / (‖q.1.1.2‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [show q.1.1.2 ≠ 0 from q.2])⟩,
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).div₀
      (Complex.continuous_ofReal.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).norm)
      fun q => by simp [show q.1.1.2 ≠ 0 from q.2]).subtype_mk _⟩

/-- The phase of the root off the disc and near it. -/
def nearPhase : C(↥(G.offDisc n ∩ G.nearDisc n), Circle) :=
  (G.offDiscPhase n).comp ⟨inclusion inter_subset_left, continuous_inclusion _⟩

/-- The closed disc and the small disc that make the part near the disc. -/
def tubeModel : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ {c : ℂ | ‖c‖ ^ n < 1 / 8}

variable {G n}

theorem norm_pow_lt_one {c : ℂ} (hc : ‖c‖ ^ n < 1 / 8) : ‖c ^ n‖ < 1 / 2 := by
  rw [norm_pow]
  linarith

variable (G n)

/-- **Near the disc the roots are a product of two discs.** -/
theorem exists_nearDiscHomeomorph :
    ∃ h : ↥(tubeModel n) ≃ₜ ↥(G.nearDisc n),
      ∀ q, (h q).1.1 = (E.toFun (q.1.1, q.1.2 ^ n), q.1.2) := by
  let e := E.openPartialHomeomorph
  have hsrc : ∀ q : ↥(tubeModel n), (q.1.1, q.1.2 ^ n) ∈ e.source := fun q =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith [norm_pow_lt_one q.2.2])⟩
  have happ : ∀ q : ↥(tubeModel n), G.toFun (E.toFun (q.1.1, q.1.2 ^ n)) = q.1.2 ^ n := fun q =>
    G.apply_tube _ _ (norm_pow_lt_one q.2.2)
  have htc : ∀ x : ↥(G.nearDisc n), x.1.1.1 ∈ e.target ∧
      (e.symm x.1.1.1).2 = x.1.1.2 ^ n ∧ E.toFun (e.symm x.1.1.1) = x.1.1.1 := fun x => by
    obtain ⟨h1, h2, h3⟩ := G.tube_coord (y := x.1.1.1)
      (lt_trans (show ‖G.toFun x.1.1.1‖ < 1 / 8 from x.2) (by norm_num))
    exact ⟨h1, h2.trans x.1.2.2.symm, h3⟩
  let f : ↥(tubeModel n) → ↥(G.nearDisc n) := fun q =>
    ⟨⟨(E.toFun (q.1.1, q.1.2 ^ n), q.1.2),
      (norm_apply_le_one_iff E (by linarith [norm_pow_lt_one q.2.2])).2
        (mem_closedBall_zero_iff.1 q.2.1), (happ q).symm⟩,
      show ‖G.toFun _‖ < 1 / 8 by rw [happ q, norm_pow]; exact q.2.2⟩
  let g : ↥(G.nearDisc n) → ↥(tubeModel n) := fun x =>
    ⟨((e.symm x.1.1.1).1, x.1.1.2), mem_closedBall_zero_iff.2 (by
      have h : ‖x.1.1.1‖ ≤ 1 := x.1.2.1
      rw [← (htc x).2.2] at h
      refine (norm_apply_le_one_iff E (z := (e.symm x.1.1.1).1) (w := (e.symm x.1.1.1).2) ?_).1 h
      exact mem_ball_zero_iff.1 (e.map_target (htc x).1).2),
      show ‖x.1.1.2‖ ^ n < 1 / 8 by rw [← norm_pow, x.1.2.2]; exact x.2⟩
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun q => Subtype.ext (Prod.ext ?_ rfl)
    right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun q => rfl⟩
  · have h1 := congrArg Prod.fst (e.left_inv (hsrc q))
    exact h1
  · show E.toFun ((e.symm x.1.1.1).1, x.1.1.2 ^ n) = x.1.1.1
    rw [← (htc x).2.1]
    exact (htc x).2.2
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact E.contDiffOn.continuousOn.comp_continuous
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).pow n)) hsrc
    · exact continuous_snd.comp continuous_subtype_val
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (e.continuousOn_symm.comp_continuous
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        fun x => (htc x).1)
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem convex_tubeModel : Convex ℝ (tubeModel n) := by
  refine (convex_closedBall _ _).prod fun a ha b hb s t hs ht hst => ?_
  refine lt_of_le_of_lt (b := max ‖a‖ ‖b‖ ^ n) (pow_le_pow_left₀ (norm_nonneg _) ?_ n) ?_
  · exact (convexOn_norm convex_univ).le_max_of_mem_segment (mem_univ a) (mem_univ b)
      ⟨s, t, hs, ht, hst, rfl⟩
  · rcases max_choice ‖a‖ ‖b‖ with h | h <;> rw [h]
    exacts [ha, hb]

variable [NeZero n]

/-- **The part near the disc is contractible.** -/
theorem contractibleSpace_nearDisc : ContractibleSpace ↥(G.nearDisc n) := by
  obtain ⟨h, -⟩ := G.exists_nearDiscHomeomorph n
  have := (convex_tubeModel (n := n)).contractibleSpace
    ⟨(0, 0), mem_closedBall_self zero_le_one, by simp [zero_pow (NeZero.ne n)]⟩
  exact h.symm.contractibleSpace

theorem norm_div_nine_pow_lt (a : Circle) : ‖(a : ℂ) / 9‖ ^ n < 1 / 8 := by
  rw [norm_div, Circle.norm_coe, Complex.norm_ofNat]
  exact (pow_le_of_le_one (by norm_num) (by norm_num) (NeZero.ne n)).trans_lt (by norm_num)

/-- The phase of the root has a section near the disc that is inverse to it up to homotopy. -/
theorem exists_nearPhase_homotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(G.offDisc n ∩ G.nearDisc n) Circle,
      e.toFun = G.nearPhase n := by
  obtain ⟨h, hh⟩ := G.exists_nearDiscHomeomorph n
  let P := ↥(G.offDisc n ∩ G.nearDisc n)
  let k : P → ↥(G.nearDisc n) := fun x => ⟨x.1, x.2.2⟩
  have hk : ∀ x : P, (h.symm (k x)).1.2 = x.1.1.2 := fun x => by
    have h1 := hh (h.symm (k x))
    rw [h.apply_symm_apply] at h1
    exact (congrArg Prod.snd h1).symm
  have hne : ∀ x : P, x.1.1.2 ≠ 0 := fun x => x.2.1
  let lam : I × P → ℝ := fun p => (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (9 * ‖p.2.1.1.2‖)⁻¹
  have hlam : ∀ p, 0 < lam p := fun p => by
    have h0 : 0 < (9 * ‖p.2.1.1.2‖)⁻¹ :=
      inv_pos.2 (mul_pos (by norm_num) (norm_pos_iff.2 (hne p.2)))
    rcases p.1.2.1.lt_or_eq with h1 | h1
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h1 h0)
    · simp [lam, ← h1]
  have hmem : ∀ p : I × P, (((1 - (p.1 : ℝ)) • (h.symm (k p.2)).1.1, lam p • p.2.1.1.2) : ℂ × ℂ) ∈
      tubeModel n := fun p => by
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
      exact mul_le_one₀ (by linarith [p.1.2.1]) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 (h.symm (k p.2)).2.1)
    · have h1 : ‖lam p • p.2.1.1.2‖ ≤ max ‖p.2.1.1.2‖ (1 / 9) := by
        rw [norm_smul, Real.norm_of_nonneg (hlam p).le]
        have hc := norm_ne_zero_iff.2 (hne p.2)
        have h2 : lam p * ‖p.2.1.1.2‖ = (1 - (p.1 : ℝ)) * ‖p.2.1.1.2‖ + (p.1 : ℝ) * (1 / 9) := by
          simp only [lam]
          field_simp
        rw [h2]
        calc _ ≤ (1 - (p.1 : ℝ)) * max ‖p.2.1.1.2‖ (1 / 9) +
              (p.1 : ℝ) * max ‖p.2.1.1.2‖ (1 / 9) := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 p.1.2.2))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) p.1.2.1)
          _ = _ := by ring
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 n).trans_lt ?_
      rcases max_choice ‖p.2.1.1.2‖ (1 / 9 : ℝ) with h2 | h2 <;> rw [h2]
      · rw [← hk p.2]
        exact (h.symm (k p.2)).2.2
      · exact (pow_le_of_le_one (by norm_num) (by norm_num) (NeZero.ne n)).trans_lt (by norm_num)
  have hin : ∀ q : ↥(tubeModel n), q.1.2 ≠ 0 → (h q).1 ∈ G.offDisc n ∩ G.nearDisc n :=
    fun q hq => ⟨fun h0 => hq ((congrArg Prod.snd (hh q)).symm.trans h0), (h q).2⟩
  let H : C(I × P, P) := ⟨fun p => ⟨(h ⟨_, hmem p⟩).1,
      hin _ (smul_ne_zero (hlam p).ne' (hne p.2))⟩, by
    have hc : Continuous lam := by
      refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (Continuous.inv₀ ?_ fun p => ?_))
      · exact continuous_const.mul (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))).norm
      · exact (mul_pos (by norm_num) (norm_pos_iff.2 (hne p.2))).ne'
    refine Continuous.subtype_mk (continuous_subtype_val.comp (h.continuous.comp
      (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _))) _
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_fst.comp (continuous_subtype_val.comp (h.symm.continuous.comp
          (((continuous_subtype_val.comp continuous_snd)).subtype_mk _))))
    · exact hc.smul (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))⟩
  let s : C(Circle, P) := ⟨fun a => ⟨(h ⟨(0, (a : ℂ) / 9),
      mem_closedBall_self zero_le_one, norm_div_nine_pow_lt n a⟩).1,
      hin _ (div_ne_zero a.coe_ne_zero (by norm_num))⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp (h.continuous.comp
      ((continuous_const.prodMk (continuous_subtype_val.div_const 9)).subtype_mk _))) _⟩
  have hs : ∀ a, G.nearPhase n (s a) = a := fun a => by
    refine Subtype.ext ?_
    show (s a).1.1.2 / (‖(s a).1.1.2‖ : ℂ) = (a : ℂ)
    rw [show (s a).1.1.2 = (a : ℂ) / 9 from congrArg Prod.snd (hh _), norm_div, Circle.norm_coe,
      Complex.norm_ofNat]
    push_cast
    field_simp
  have h0 : ∀ x, H (0, x) = x := fun x => by
    refine Subtype.ext ?_
    show (h ⟨_, hmem (0, x)⟩).1 = (k x).1
    refine congrArg Subtype.val ((congrArg h (Subtype.ext ?_)).trans (h.apply_symm_apply (k x)))
    show ((1 - ((0 : I) : ℝ)) • (h.symm (k x)).1.1, lam (0, x) • x.1.1.2) = (h.symm (k x)).1
    simp [lam, ← hk x]
  have h1 : ∀ x, H (1, x) = s (G.nearPhase n x) := fun x => by
    refine Subtype.ext ?_
    show (h ⟨_, hmem (1, x)⟩).1 = (h ⟨_, _⟩).1
    refine congrArg Subtype.val (congrArg h (Subtype.ext ?_))
    show ((1 - ((1 : I) : ℝ)) • (h.symm (k x)).1.1, lam (1, x) • x.1.1.2) =
      ((0 : ℂ), x.1.1.2 / (‖x.1.1.2‖ : ℂ) / 9)
    simp only [lam, Icc.coe_one, sub_self, zero_smul, zero_add, one_mul, Prod.mk.injEq, true_and]
    rw [Complex.real_smul, div_div, mul_inv, mul_comm (‖x.1.1.2‖ : ℂ)]
    push_cast
    ring
  refine ⟨⟨G.nearPhase n, s, ContinuousMap.Homotopic.symm ?_, ?_⟩, rfl⟩
  · exact ⟨{ toFun := H
             map_zero_left := h0
             map_one_left := h1 }⟩
  · rw [show (G.nearPhase n).comp s = ContinuousMap.id Circle from ContinuousMap.ext hs]

/-- Off the disc and near it the roots are path connected. -/
theorem pathConnectedSpace_offDisc_inter_nearDisc :
    PathConnectedSpace ↥(G.offDisc n ∩ G.nearDisc n) := by
  obtain ⟨e, -⟩ := G.exists_nearPhase_homotopyEquiv n
  refine ⟨(inferInstance : Nonempty Circle).map e.invFun, fun x y => ?_⟩
  obtain ⟨F⟩ := e.left_inv
  exact ⟨(F.evalAt x).symm.trans (((PathConnectedSpace.somePath (e.toFun x) (e.toFun y)).map
    e.invFun.continuous).trans (F.evalAt y))⟩

/-- **The phase of the root is bijective on the first homology off the disc and near it.** -/
theorem bijective_map_nearPhase : Bijective (integralH1.map (G.nearPhase n)) := by
  obtain ⟨e, he⟩ := G.exists_nearPhase_homotopyEquiv n
  rw [← he]
  exact (singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).bijective

end Knot.ConicalTube.CutFunction

end
