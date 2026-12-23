/-
Real changes of frame with even loops on the edges have the sign one.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Model.SmoothLoop
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeUnique
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.EdgeLoops
import Canon.Lemmas.Links3.Manifold.FrameLoops
import Canon.Lemmas.Matrix.DetPosFundamentalGroup

/-!
# Real changes of frame with even edges

The loops of real matrices of positive determinant on the two edges of a real change of frame may be
prescribed.  The change keeps the orientations of normal forms if both are even, that is, if the
homomorphism that is `-1` on the turns of coordinate planes is one on their classes: an even class
is a square, so up to null-homotopic edges the change is one too.

## Main definition

* `FloerAnalysis.Orientation.IsEvenClass`: the even classes.

## Main results

* `FloerAnalysis.Orientation.eq_zero_of_real_edges`: real edges leave no turn at the end.
* `FloerAnalysis.Orientation.exists_hasEdgeClass`: a real change with an edge in a given class.
* `FloerAnalysis.Orientation.IsRealChange.hasChangeSign_one`: even edges.
-/

open Set HeegaardFloer Matrix unitInterval
open scoped ContDiff Topology Matrix.Norms.Elementwise

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {e : ℝ}

/-- Near one, a complex number is also near its absolute value. -/
theorem norm_div_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1 / 2) : ‖z / ‖z‖ - 1‖ < 1 := by
  have h0 : 0 < ‖z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h1 : ‖z / ‖z‖ - z‖ = |1 - ‖z‖| := by
    have : z / ‖z‖ - z = ((1 - ‖z‖ : ℝ) : ℂ) * (z / ‖z‖) := by
      have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
      push_cast
      field_simp
    rw [this, norm_mul, Complex.norm_real, norm_div, Complex.norm_real, norm_norm, div_self h0.ne',
      mul_one, Real.norm_eq_abs]
  have h2 : |1 - ‖z‖| ≤ ‖z - 1‖ := by
    rw [abs_sub_comm]
    simpa using abs_norm_sub_norm_le z 1
  calc ‖z / ‖z‖ - 1‖ ≤ ‖z / ‖z‖ - z‖ + ‖z - 1‖ := by
        simpa using norm_add_le (z / ‖z‖ - z) (z - 1)
    _ < 1 := by linarith

/-- A field of invertible complex linear maps that is real and positive on the edges and one at the
left end does not turn at the right end. -/
theorem eq_zero_of_real_edges (hd : 0 < d) {n : ℤ} (hM : ContinuousOn M strip)
    (hu : ∀ p ∈ strip, IsUnit (M p) ∧ Commute (M p) (Gauge.mulI d))
    (he : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∃ A ∈ DetPos (Fin d), M p = ofRealMatrix d A)
    (hl : EndLimit M (fun _ => 1) (-1)) (hr : EndLimit M (zeroRotation d n) 1) : n = 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  set D : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℂ := fun A => (toMatrixC A).det with hD
  have hDc : Continuous D :=
    (CR.contDiff_matrix_det (A := fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => toMatrixC A)
      (contDiff_toMatrixC contDiff_id)).continuous
  have hD1 : D 1 = 1 := by
    rw [← ofRealMatrix_one]
    exact (det_toMatrixC_ofRealMatrix 1).trans (by simp)
  have hD0 : ∀ p ∈ strip, D (M p) ≠ 0 := fun p hp => det_toMatrixC_ne_zero (hu p hp).2 (hu p hp).1
  have hDe : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → D (M p) / ‖D (M p)‖ = 1 := fun p hp h => by
    obtain ⟨A, hA, e⟩ := he p hp h
    have hA0 : 0 < A.det := hA
    rw [e, hD]
    simp only [det_toMatrixC_ofRealMatrix, Complex.norm_real, Real.norm_of_nonneg hA0.le]
    exact div_self (Complex.ofReal_ne_zero.2 hA0.ne')
  obtain ⟨δ, hδ, hδD⟩ := Metric.continuous_iff.1 hDc 1 (1 / 2) one_half_pos
  have hz : EndLimit (fun p : ℝ × ℝ => zeroRotation d (-n) p.1) (zeroRotation d (-n)) 1 :=
    EndLimit.of_fst (contDiffOn_rotation _) 1
  obtain ⟨T, hT⟩ := ((hr.mul hz).congr_limit (m := fun _ => 1) fun s _ => by
    simp [zeroRotation_mul, zeroRotation_zero]).exists_norm_sub_le (half_pos hδ)
  obtain ⟨T', hT'⟩ := hl.exists_norm_sub_le (half_pos hδ)
  refine eq_zero_of_winding (f := fun p => D (M p) / ‖D (M p)‖) (T := T) (T' := -T')
    ((hDc.comp_continuousOn hM).div (Complex.continuous_ofReal.comp_continuousOn
      (hDc.comp_continuousOn hM).norm) fun p hp => by simpa using hD0 p hp)
    (fun p hp => div_ne_zero (hD0 p hp) (by simpa using hD0 p hp))
    (fun t => ⟨hDe _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (.inl rfl),
      hDe _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (.inr rfl)⟩) (fun s hs => ?_) fun s hs => ?_
  · have h := hδD _ ((dist_eq_norm _ _).trans_lt ((hT (s, T) ⟨hs, mem_univ _⟩ (by simp)).trans_lt
      (half_lt_self hδ)))
    rw [hD1, dist_eq_norm] at h
    have hm : D (M (s, T) * zeroRotation d (-n) s) =
        D (M (s, T)) * Complex.exp (2 * Real.pi * n * s * Complex.I) := by
      simp only [hD, toMatrixC_mul (hu (s, T) ⟨hs, mem_univ _⟩).2 (commute_endRotation _ _),
        Matrix.det_mul]
      rw [show (toMatrixC (zeroRotation d (-n) s)).det = _ from det_zeroRotation (-n) s]
      push_cast
      ring_nf
    have hn : ‖Complex.exp (2 * Real.pi * n * s * Complex.I)‖ = 1 := by
      rw [show (2 * Real.pi * n * s * Complex.I : ℂ) = (2 * Real.pi * n * s : ℝ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have := norm_div_norm_sub_one_lt h
    simp only [hm, norm_mul, hn, mul_one] at this
    rwa [mul_div_right_comm] at this
  · have h := hδD _ ((dist_eq_norm _ _).trans_lt ((hT' (s, -T') ⟨hs, mem_univ _⟩ (by simp)).trans_lt
      (half_lt_self hδ)))
    rw [hD1, dist_eq_norm] at h
    exact norm_div_norm_sub_one_lt h

/-- **Given edges.** Smooth loops of real matrices of positive determinant are the edges of a real
change. -/
theorem exists_isRealChange {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hA0 : ∀ t, A t ∈ DetPos (Fin d)) (hB0 : ∀ t, B t ∈ DetPos (Fin d))
    (hA1 : ∀ t, T ≤ |t| → A t = 1) (hB1 : ∀ t, T ≤ |t| → B t = 1) :
    ∃ N, IsRealChange N ∧
      ∀ t, N (0, t) = ofRealMatrix d (A t) ∧ N (1, t) = ofRealMatrix d (B t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun _ => 1, isRealChange_of_real contDiffOn_const
      (fun _ _ => ⟨1, one_mem_detPos, ofRealMatrix_one.symm⟩) fun ε => EndLimit.const 1 ε,
      fun t => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hfill : ∀ {A : ℝ → Matrix (Fin d) (Fin d) ℝ}, (∀ t, T ≤ |t| → A t = 1) → ∀ ε : ℤˣ,
      EndLimit (fun p : ℝ × ℝ => ofRealMatrix d (A p.2)) (fun _ => 1) ε := fun {A} hA ε =>
    (EndLimit.const 1 ε).congr (T₀ := T) fun p _ hp => by
      rw [hA, ofRealMatrix_one]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact (by simpa using hp : T ≤ p.2).trans (le_abs_self _)
      · exact (by simpa using hp : T ≤ -p.2).trans (neg_le_abs _)
  have h0 : ∀ s, (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1 * TR.endRotation 0 s := fun s => by
    ext v k
    simp
  obtain ⟨k, W, hW, hWu, hWe, hWl, hWr, -⟩ := exists_fill (a := fun p => ofRealMatrix d (A p.2))
    (b := fun p => ofRealMatrix d (B p.2)) ((ofRealMatrix d).contDiff.comp (hA.comp contDiff_snd))
    ((ofRealMatrix d).contDiff.comp (hB.comp contDiff_snd)) (fun _ => rfl) (fun _ => rfl)
    (fun p => ⟨isUnit_ofRealMatrix (hA0 _), commute_ofMatrix _⟩)
    (fun p => ⟨isUnit_ofRealMatrix (hB0 _), commute_ofMatrix _⟩) (hfill hA1 _) (hfill hB1 _)
    (hfill hA1 _) (hfill hB1 _) isUnit_one isUnit_one (h0 1) (h0 1)
  have hreal : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∃ A ∈ DetPos (Fin d), W p = ofRealMatrix d A := by
    rintro ⟨s, t⟩ - (h | h) <;> obtain rfl : s = _ := h
    exacts [⟨_, hA0 t, (hWe t).1⟩, ⟨_, hB0 t, (hWe t).2⟩]
  replace hWl := hWl.congr_limit (m := fun _ => 1) fun s _ => h0 s
  obtain rfl : k = 0 := neg_eq_zero.1 <| eq_zero_of_real_edges hd hW.continuousOn hWu hreal hWl <|
    hWr.congr_limit fun s _ => by rw [zeroRotation, neg_neg]; exact (one_mul _).symm
  replace hWr := hWr.congr_limit (m := fun _ => 1) fun s _ => by rw [shiftEnd_zero]; exact h0 s
  refine ⟨W, ⟨hW, fun p hp => (hWu p hp).1, fun p hp => (hWu p hp).2, fun p hp hs v hv => ?_,
    fun ε => ?_⟩, hWe⟩
  · obtain ⟨A, -, e⟩ := hreal p hp hs
    exact e ▸ ofRealMatrix_mem_realVectors A hv
  · rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [hWr, hWl]

/-- **Given classes.** Every class of loops is that of an edge of a real change that is one on the
other edge. -/
theorem exists_hasEdgeClass (he : e = 0 ∨ e = 1) (x : FundamentalGroup ↥(DetPos (Fin d)) 1) :
    ∃ N, IsRealChange N ∧ HasEdgeClass N e x ∧ ∀ t, N (1 - e, t) = 1 := by
  have hU : IsOpen (DetPos (Fin d)) := isOpen_lt continuous_const continuous_id.matrix_det
  obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  obtain ⟨f, hf, hf0, hf1, hfU, ℓ', hℓ', hf', h⟩ := FarTopology.Rank.exists_smooth_loop hU
    (ℓ.map continuous_subtype_val) fun t => (ℓ t).2
  have hfT : ∀ t, 1 ≤ |t| → f t = 1 := fun t ht => by
    rcases le_abs.1 ht with h | h
    exacts [hf1 t h, hf0 t (by linarith)]
  let φ : Path (0 : I) 1 := Supplements.linePath (f := projIcc 0 1 zero_le_one) continuous_projIcc
    (tendsto_const_nhds.congr' ((Filter.eventually_le_atBot 0).mono fun t ht =>
      (projIcc_of_le_left zero_le_one ht).symm))
    (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun t ht =>
      (projIcc_of_right_le zero_le_one ht).symm))
  let q : Path (1 : ↥(DetPos (Fin d))) 1 := ℓ'.subtypeMk hℓ'
  have hfq : ∀ t, f t = (q.reparam φ φ.continuous φ.source φ.target (sigmoid t)).1 := fun t => by
    rw [Path.coe_reparam, Function.comp_apply, Supplements.linePath_sigmoid]
    show f t = ℓ' (projIcc 0 1 zero_le_one t)
    rw [hf']
    rcases le_total t 0 with ht | ht
    · rw [projIcc_of_le_left _ ht, hf0 t ht, hf0 _ le_rfl]
    · rcases le_total 1 t with ht' | ht'
      · rw [projIcc_of_right_le _ ht', hf1 t ht', hf1 _ le_rfl]
      · rw [projIcc_of_mem _ ⟨ht, ht'⟩]
  have hx : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (q.reparam φ φ.continuous φ.source φ.target)) = Path.Homotopic.Quotient.mk ℓ :=
    Path.Homotopic.Quotient.eq.2 <| (show q.Homotopic _ from
      ⟨Path.Homotopy.reparam q φ φ.continuous φ.source φ.target⟩).symm.trans h.symm
  have h1 : ∀ t : ℝ, (1 : Matrix (Fin d) (Fin d) ℝ) ∈ DetPos (Fin d) := fun _ => one_mem_detPos
  rcases he with rfl | rfl
  · obtain ⟨N, hN, hNe⟩ := exists_isRealChange hf contDiff_const hfU h1 hfT fun _ _ => rfl
    exact ⟨N, hN, ⟨_, hx, fun t => by rw [(hNe t).1, hfq]⟩, fun t => by
      rw [sub_zero, (hNe t).2, ofRealMatrix_one]⟩
  · obtain ⟨N, hN, hNe⟩ := exists_isRealChange contDiff_const hf h1 hfU (fun _ _ => rfl) hfT
    exact ⟨N, hN, ⟨_, hx, fun t => by rw [(hNe t).2, hfq]⟩, fun t => by
      rw [sub_self, (hNe t).1, ofRealMatrix_one]⟩

/-- The class `x` of loops is **even**: the homomorphism that is `-1` on the turns of coordinate
planes is one there. -/
def IsEvenClass {n : ℕ} (x : FundamentalGroup ↥(DetPos (Fin n)) 1) : Prop :=
  ∃ χ : FundamentalGroup ↥(DetPos (Fin n)) 1 →* ℤˣ,
    (∀ i j h, χ (rotationClass i j h) = -1) ∧ χ x = 1

/-- Even classes are squares. -/
theorem IsEvenClass.exists_mul_self {n : ℕ} {x : FundamentalGroup ↥(DetPos (Fin n)) 1}
    (hx : IsEvenClass x) : ∃ y, x = y * y := by
  obtain ⟨χ, hχ, hx⟩ := hx
  rcases lt_or_ge n 2 with hn | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    have : IsEmpty {q : Fin n × Fin n // q.1 ≠ q.2} := ⟨fun q => q.2 (Subsingleton.elim _ _)⟩
    have h := DetPos.closure_rotationClass n
    rw [range_eq_empty, Subgroup.closure_empty] at h
    exact ⟨1, by simpa using (h ▸ Subgroup.mem_top x : x ∈ (⊥ : Subgroup _))⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hrep : ∀ (k l : Fin n) (h : k ≠ l),
      (rotationClass k l h).RepresentsLoop (rotationLoop k l h) :=
    fun k l h => FundamentalGroup.representsLoop_cast_circleLoop (rotationLoop k l h)
      (rotationLoop_one k l h).symm
  have hconj : ∀ {u v : FundamentalGroup ↥(DetPos (Fin n)) 1}, IsConj u v → u = v := fun h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    rw [fundamentalGroup_detPos_mul_comm c, mul_inv_cancel_right]
  have hz : ∀ k l (h : k ≠ l), rotationClass k l h ∈ Subgroup.zpowers (rotationClass i j hij) :=
    fun k l h => by
    rcases rotationLoop_homotopic_or h hij with H | H
    · rw [hconj ((hrep k l h).isConj ((hrep i j hij).of_homotopic H.symm))]
      exact Subgroup.mem_zpowers _
    · rw [← Subgroup.inv_mem_iff, hconj (((hrep k l h).inv (rotationLoop_swap h)).isConj
        ((hrep i j hij).of_homotopic H.symm))]
      exact Subgroup.mem_zpowers _
  have hx' : x ∈ Subgroup.zpowers (rotationClass i j hij) := by
    refine (Subgroup.closure_le _).2 ?_ (DetPos.closure_rotationClass n ▸ Subgroup.mem_top x)
    rintro _ ⟨q, rfl⟩
    exact hz _ _ q.2
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx'
  rw [map_zpow, hχ] at hx
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨_, _root_.zpow_add _ k k⟩
  · rw [_root_.zpow_add, _root_.zpow_mul, zpow_ofNat, neg_one_sq, _root_.one_zpow, one_mul,
      zpow_one] at hx
    exact absurd hx (by decide)

section Signs

variable {a b : Fin d → ℝ} {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- A real change that has an even loop on one edge and is one on the other edge. -/
theorem exists_change_of_isEvenClass (ha : IsGeneric a) (hb : IsGeneric b)
    (hs : IsModelSign a b sgn) (he : e = 0 ∨ e = 1) {x : FundamentalGroup ↥(DetPos (Fin d)) 1}
    (hx : IsEvenClass x) : ∃ N, IsRealChange N ∧ HasEdgeClass N e x⁻¹ ∧ (∀ t, N (1 - e, t) = 1) ∧
      HasChangeSign a b sgn N 1 := by
  obtain ⟨y, rfl⟩ := hx.exists_mul_self
  obtain ⟨N, hN, hNe, hN1⟩ := exists_hasEdgeClass he y⁻¹
  obtain ⟨η, hη, hNη⟩ := hN.exists_hasChangeSign ha hb hs
  have h := hNη.mul ha hb hs hNη hN hN
  rw [show η * η = 1 by rcases hη with rfl | rfl <;> rfl] at h
  exact ⟨_, hN.mul hN, mul_inv_rev y y ▸ hNe.mul hNe, fun t => by simp [hN1], h⟩

/-- **Even edges.** A real change whose loops on the two edges are even keeps the orientations of
normal forms. -/
theorem IsRealChange.hasChangeSign_one (ha : IsGeneric a) (hb : IsGeneric b)
    (hs : IsModelSign a b sgn) (hM : IsRealChange M)
    (h : ∀ e : ℝ, e = 0 ∨ e = 1 → ∃ x, HasEdgeClass M e x ∧ IsEvenClass x) :
    HasChangeSign a b sgn M 1 := by
  obtain ⟨x, hx, hxe⟩ := h 0 (.inl rfl)
  obtain ⟨y, hy, hye⟩ := h 1 (.inr rfl)
  obtain ⟨N, hN, hNx, hN1, hNs⟩ := exists_change_of_isEvenClass ha hb hs (.inl rfl) hxe
  obtain ⟨P, hP, hPy, hP0, hPs⟩ := exists_change_of_isEvenClass ha hb hs (.inr rfl) hye
  have hone : ∀ {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {e : ℝ}, (∀ t, Q (e, t) = 1) →
      HasEdgeClass Q e 1 := fun h => ⟨.refl 1, rfl, fun t => (h t).trans ofRealMatrix_one.symm⟩
  rw [sub_zero] at hN1
  rw [sub_self] at hP0
  have h0 := hx.mul (hNx.mul (hone hP0))
  have h1 := hy.mul ((hone hN1).mul hPy)
  rw [mul_one, mul_inv_cancel] at h0
  rw [one_mul, mul_inv_cancel] at h1
  have hNP := hN.mul hP
  obtain ⟨η, -, hMη⟩ := hM.exists_hasChangeSign ha hb hs
  have hη := (hMη.mul ha hb hs (hNs.mul ha hb hs hPs hN hP) hM hNP).unique ha hb hs
    (HasChangeSign.of_edgeClass_one ha hb hs (hM.mul hNP) h0 h1)
  rw [mul_one, mul_one] at hη
  exact hη ▸ hMη

end Signs

end FloerAnalysis.Orientation
