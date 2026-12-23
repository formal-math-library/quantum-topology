/-
Tubes and handles put into a surface in the window of a line are surfaces.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeTheory
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Changing a surface in a window

In a tube theory a surface may be replaced in a window by any closed surface that agrees with it
outside a compact set.  In particular two of the planes of the window of a line may be joined by a
tube, and a handle may be put on one of them.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.isSurface_implant`: changing a surface in a window.
* `RefinedNotions.EmbeddedLocal.TubeTheory.isSurface_implant_tubedPlanes`,
  `RefinedNotions.EmbeddedLocal.TubeTheory.isSurface_implant_handledPlanes`: the tube and the handle.
* `RefinedNotions.EmbeddedLocal.exists_planeWindow_handledPlanes`: the handle is one that is put in by
  a window about a point of the plane.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {q : ℂ × ℝ} {m i : ℕ}

/-! ### The tube -/

/-- The function whose zero set is the tube. -/
def tubeFn (q : ℂ × ℝ) : ℝ := (q.1.re - 1) * (q.1.re - 2) + handleCut (q.1.im ^ 2 + q.2 ^ 2) / 2

theorem contDiff_tubeFn : ContDiff ℝ ∞ tubeFn := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact ((h1.sub contDiff_const).mul (h1.sub contDiff_const)).add
    ((contDiff_handleCut.comp ((h2.pow 2).add (contDiff_snd.pow 2))).div_const 2)

theorem isClosed_tube : IsClosed tube :=
  isClosed_eq contDiff_tubeFn.continuous continuous_const

/-- The derivative of the function along a line. -/
theorem fderiv_tubeFn (q : ℂ × ℝ) (u v w : ℝ) :
    fderiv ℝ tubeFn q (⟨u, v⟩, w) = (2 * q.1.re - 3) * u +
      (q.1.im * v + q.2 * w) * deriv handleCut (q.1.im ^ 2 + q.2 ^ 2) := by
  have h1 : HasDerivAt (fun s : ℝ => tubeFn (q + s • (⟨u, v⟩, w)))
      (fderiv ℝ tubeFn q (⟨u, v⟩, w)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => q + s • ((⟨u, v⟩ : ℂ), w)) (⟨u, v⟩, w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((⟨u, v⟩ : ℂ), w)).const_add q
    have h3 : HasFDerivAt tubeFn (fderiv ℝ tubeFn q) (q + (0 : ℝ) • (⟨u, v⟩, w)) := by
      rw [zero_smul, add_zero]
      exact (contDiff_tubeFn.differentiable (by simp) q).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  have hr : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hc : HasDerivAt (fun s : ℝ => handleCut ((q.1.im + s * v) ^ 2 + (q.2 + s * w) ^ 2))
      (deriv handleCut (q.1.im ^ 2 + q.2 ^ 2) * (2 * (q.1.im * v + q.2 * w))) 0 := by
    have h3 : HasDerivAt handleCut (deriv handleCut (q.1.im ^ 2 + q.2 ^ 2))
        ((q.1.im + 0 * v) ^ 2 + (q.2 + 0 * w) ^ 2) := by
      rw [zero_mul, zero_mul, add_zero, add_zero]
      exact (contDiff_handleCut.differentiable (by simp) _).hasDerivAt
    refine (HasDerivAt.comp (h₂ := handleCut) (0 : ℝ) h3
      (((hr q.1.im v).pow 2).add ((hr q.2 w).pow 2))).congr_deriv (congrArg _ ?_)
    simp
    ring
  have h2 := (((hr q.1.re u).sub_const 1).mul ((hr q.1.re u).sub_const 2)).add (hc.div_const 2)
  refine h1.unique ((h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_))
  · simp
    ring
  · simp [tubeFn]

/-- The tube is a regular zero set. -/
theorem fderiv_tubeFn_ne_zero (hq : q ∈ tube) : fderiv ℝ tubeFn q ≠ 0 := fun h => by
  have hd : ∀ u v w : ℝ, (2 * q.1.re - 3) * u +
      (q.1.im * v + q.2 * w) * deriv handleCut (q.1.im ^ 2 + q.2 ^ 2) = 0 := fun u v w => by
    rw [← fderiv_tubeFn, h]
    rfl
  have h0 : (q.1.re - 1) * (q.1.re - 2) + handleCut (q.1.im ^ 2 + q.2 ^ 2) / 2 = 0 := hq
  have h1 := hd 1 0 0
  have h2 := hd 0 q.1.im q.2
  have h3 : q.1.re = 3 / 2 := by linarith
  rw [h3] at h0
  have h4 : handleCut (q.1.im ^ 2 + q.2 ^ 2) = 1 / 2 := by linarith
  have h5 : q.1.im ^ 2 + q.2 ^ 2 = 3 / 4 := by
    have := Real.smoothTransition_eq_half_iff.1
      (by rw [handleCut] at h4; linarith : Real.smoothTransition (2 * (q.1.im ^ 2 + q.2 ^ 2) - 1) =
        1 / 2)
    linarith
  have h6 : HasDerivAt handleCut (-(2 * 2)) (3 / 4) := by
    have h7 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 (3 / 4) := by
      simpa using ((hasDerivAt_id (3 / 4 : ℝ)).const_mul 2).sub_const 1
    have h8 : HasDerivAt Real.smoothTransition 2 (2 * (3 / 4) - 1) := by
      convert Real.smoothTransition_hasDerivAt_half using 1
      norm_num
    exact (HasDerivAt.comp (3 / 4 : ℝ) h8 h7).const_sub 1
  rw [h5, h6.deriv] at h2
  nlinarith

/-- The tube is a smooth surface. -/
theorem isSurfaceAt_tube (hq : q ∈ tube) : IsSurfaceAt tube q :=
  ⟨univ, tubeFn, isOpen_univ, mem_univ q, contDiff_tubeFn.contDiffOn, fun _ _ => Iff.rfl,
    fderiv_tubeFn_ne_zero hq⟩

/-- Away from its axis the tube consists of the two planes. -/
theorem mem_tube_of_ge (h : 1 ≤ q.1.im ^ 2 + q.2 ^ 2) : q ∈ tube ↔ q.1.re = 1 ∨ q.1.re = 2 := by
  rw [tube, mem_ofPred_eq, handleCut_of_ge h, zero_div, add_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- The tube lies between the two planes. -/
theorem re_mem_Icc_of_mem_tube (h : q ∈ tube) : q.1.re ∈ Icc (1 : ℝ) 2 := by
  have h0 : (q.1.re - 1) * (q.1.re - 2) + handleCut (q.1.im ^ 2 + q.2 ^ 2) / 2 = 0 := h
  have h1 := handleCut_nonneg (q.1.im ^ 2 + q.2 ^ 2)
  constructor <;> nlinarith

/-! ### Planes with a tube or a handle -/

/-- Some of the planes `re z = 1, …, m`. -/
def somePlanes (m : ℕ) (P : ℕ → Prop) : Set (ℂ × ℝ) := {q | ∃ j : Fin m, P j ∧ q.1.re = j + 1}

theorem isClosed_somePlanes (P : ℕ → Prop) : IsClosed (somePlanes m P) := by
  have : somePlanes m P =
      ⋃ j : {j : Fin m // P j}, {q : ℂ × ℝ | q.1.re = ((j : Fin m) : ℝ) + 1} := by
    ext q
    simp [somePlanes]
  rw [this]
  exact isClosed_iUnion_of_finite fun j =>
    isClosed_eq (Complex.continuous_re.comp continuous_fst) continuous_const

theorem isSurfaceAt_somePlanes {P : ℕ → Prop} (hq : q ∈ somePlanes m P) :
    IsSurfaceAt (somePlanes m P) q := by
  obtain ⟨j, hj, hqj⟩ := hq
  have hc : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  let f : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  refine ⟨{q | q.1.re ∈ Ioo (j : ℝ) (j + 2)}, fun q => f q - (j + 1), isOpen_Ioo.preimage hc,
    by constructor <;> linarith, (f.contDiff.sub contDiff_const).contDiffOn, fun x hx => ?_,
    fun h => ?_⟩
  · refine ⟨fun ⟨k, _, hk⟩ => ?_, fun h => ⟨j, hj, sub_eq_zero.1 h⟩⟩
    have h1 : (j : ℝ) < k + 1 := by rw [← hk]; exact hx.1
    have h2 : (k : ℝ) + 1 < j + 2 := by rw [← hk]; exact hx.2
    have h3 : (j : ℕ) < k + 1 := by exact_mod_cast h1
    have h4 : (k : ℕ) + 1 < j + 2 := by exact_mod_cast h2
    have h5 : k = j := Fin.ext (by omega)
    rw [← h5]
    exact sub_eq_zero.2 hk
  · have h1 := DFunLike.congr_fun h ((1 : ℂ), (0 : ℝ))
    rw [fderiv_sub_const, f.fderiv] at h1
    exact one_ne_zero h1

/-- Two disjoint closed surfaces form a surface. -/
theorem isSurfaceAt_union {A B : Set (ℂ × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (h : ∀ p ∈ A, IsSurfaceAt A p) (h' : ∀ p ∈ B, IsSurfaceAt B p) {p : ℂ × ℝ}
    (hp : p ∈ A ∪ B) : IsSurfaceAt (A ∪ B) p := by
  rcases hp with hp | hp
  · exact (h p hp).congr hB.isOpen_compl (disjoint_left.1 hd hp)
      fun x hx => or_iff_left hx
  · exact (h' p hp).congr hA.isOpen_compl (disjoint_right.1 hd hp)
      fun x hx => or_iff_right hx

theorem tubedPlanes_eq (m i : ℕ) : tubedPlanes m i =
    somePlanes m (fun j => j ≠ i ∧ j ≠ i + 1) ∪ (fun q : ℂ × ℝ => (q.1 - i, q.2)) ⁻¹' tube := by
  ext q
  simp [tubedPlanes, somePlanes, and_assoc]

theorem isClosed_tubedPlanes (m i : ℕ) : IsClosed (tubedPlanes m i) := by
  rw [tubedPlanes_eq]
  exact (isClosed_somePlanes _).union (isClosed_tube.preimage (by fun_prop))

theorem isSurfaceAt_tubedPlanes (hq : q ∈ tubedPlanes m i) : IsSurfaceAt (tubedPlanes m i) q := by
  rw [tubedPlanes_eq] at hq ⊢
  refine isSurfaceAt_union (isClosed_somePlanes _) (isClosed_tube.preimage (by fun_prop)) ?_
    (fun p => isSurfaceAt_somePlanes) (fun p hp => ?_) hq
  · refine disjoint_left.2 ?_
    rintro p ⟨j, ⟨h1, h2⟩, hj⟩ hp
    obtain ⟨h3, h4⟩ := re_mem_Icc_of_mem_tube hp
    rw [Complex.sub_re, Complex.natCast_re, hj] at h3 h4
    have h5 : (i : ℝ) ≤ j := by linarith
    have h6 : (j : ℝ) ≤ i + 1 := by linarith
    have h7 : i ≤ (j : ℕ) := by exact_mod_cast h5
    have h8 : (j : ℕ) ≤ i + 1 := by exact_mod_cast h6
    omega
  · have h1 : HasFDerivAt (fun q : ℂ × ℝ => (q.1 - (i : ℂ), q.2)) (.id ℝ (ℂ × ℝ)) p :=
      ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const ((i : ℂ), (0 : ℝ))).congr_of_eventuallyEq
        (.of_forall fun q => by simp [Prod.ext_iff])
    refine (isSurfaceAt_tube hp).preimage isOpen_univ (mem_univ p)
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn ?_
    rw [h1.fderiv]
    exact surjective_id

/-- Outside a ball the planes with a tube are the planes. -/
theorem mem_tubedPlanes_iff (hi : i + 1 < m) (hq : q ∉ closedBall (0 : ℂ × ℝ) (i + 3)) :
    q ∈ tubedPlanes m i ↔ q ∈ planes m := by
  have key : (q.1 - i, q.2) ∈ tube ↔ q.1.re = i + 1 ∨ q.1.re = i + 2 := by
    rcases le_or_gt 1 (q.1.im ^ 2 + q.2 ^ 2) with h | h
    · rw [mem_tube_of_ge (by simpa using h)]
      simp [sub_eq_iff_eq_add, add_comm]
    · have h1 : |q.1.im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg q.2])
      have h2 : |q.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg q.1.im])
      have h3 : ¬|q.1.re| ≤ i + 2 := fun h => hq <| by
        rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
        exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by linarith),
          by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
      have h4 : ∀ x : ℝ, (i : ℝ) + 1 ≤ x → x ≤ i + 2 → |x| ≤ i + 2 := fun x hx hx' => by
        rwa [abs_of_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
      refine iff_of_false (fun h => h3 ?_) fun h => h3 ?_
      · obtain ⟨h5, h6⟩ := re_mem_Icc_of_mem_tube h
        rw [Complex.sub_re, Complex.natCast_re] at h5 h6
        exact h4 _ (by linarith) (by linarith)
      · rcases h with h | h <;> exact h4 _ (by linarith) (by linarith)
  rw [tubedPlanes, mem_ofPred_eq, key, planes, mem_ofPred_eq]
  constructor
  · rintro (⟨j, -, -, hj⟩ | h | h)
    exacts [⟨j, hj⟩, ⟨⟨i, by omega⟩, h⟩, ⟨⟨i + 1, hi⟩, by push_cast; linarith⟩]
  · rintro ⟨j, hj⟩
    rcases eq_or_ne (j : ℕ) i with h | h
    · exact Or.inr (Or.inl (by rw [hj, h]))
    rcases eq_or_ne (j : ℕ) (i + 1) with h' | h'
    · exact Or.inr (Or.inr (by rw [hj, h']; push_cast; ring))
    · exact Or.inl ⟨j, h, h', hj⟩

/-- The affine map that carries the plane `re z = i + 1` to the plane at height `0`. -/
def toPlane (i : ℕ) (q : ℂ × ℝ) : ℂ × ℝ := (⟨2 * q.1.im, 2 * q.2⟩, 2 * (q.1.re - (i + 1)))

theorem handledPlanes_eq (m i : ℕ) : handledPlanes m i =
    somePlanes m (fun j => j ≠ i) ∪ toPlane i ⁻¹' handle := by
  ext q
  simp [handledPlanes, somePlanes, toPlane]

theorem contDiff_toPlane (i : ℕ) : ContDiff ℝ ∞ (toPlane i) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul h2).prodMk (contDiff_const.mul contDiff_snd))).prodMk
      (contDiff_const.mul (h1.sub contDiff_const))

/-- The inverse of the affine map. -/
def ofPlane (i : ℕ) (q : ℂ × ℝ) : ℂ × ℝ := (⟨q.2 / 2 + (i + 1), q.1.re / 2⟩, q.1.im / 2)

theorem contDiff_ofPlane (i : ℕ) : ContDiff ℝ ∞ (ofPlane i) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_snd.div_const 2).add contDiff_const).prodMk (h1.div_const 2))).prodMk
      (h2.div_const 2)

theorem ofPlane_toPlane (i : ℕ) (q : ℂ × ℝ) : ofPlane i (toPlane i q) = q := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [ofPlane, toPlane]

theorem toPlane_ofPlane (i : ℕ) (q : ℂ × ℝ) : toPlane i (ofPlane i q) = q := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [ofPlane, toPlane] <;> ring

theorem isWindow_toPlane (i : ℕ) : IsWindow univ (toPlane i) :=
  IsWindow.comp_of_inverse (e := id)
    ⟨contDiff_id, injective_id, fun q => by rw [fderiv_id]; exact bijective_id, subset_univ _⟩
    (contDiff_toPlane i) (contDiff_ofPlane i) (ofPlane_toPlane i) (toPlane_ofPlane i)

/-- The planes `re z = 1, …, m` that stay are disjoint from the plane with the handle. -/
theorem re_toPlane_of_mem {j : ℕ} (hj : q.1.re = j + 1) : (toPlane i q).2 = 2 * ((j : ℝ) - i) := by
  rw [toPlane, hj]
  ring

theorem notMem_handle {t : ℝ} {z : ℂ} (ht : 1 < |t|) : (z, t) ∉ handle := fun h => by
  have h1 : (z, t) ∉ closedBall (0 : ℂ × ℝ) 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or]
    exact Or.inr (not_le.2 ht)
  have h2 : t = 0 := (isPlaneModel_handle.mem_iff _ h1).1 h
  norm_num [h2] at ht

theorem one_lt_abs_toPlane {j : ℕ} (hj : q.1.re = j + 1) (hij : j ≠ i) :
    1 < |(toPlane i q).2| := by
  rw [re_toPlane_of_mem hj, abs_mul, abs_two]
  have h1 : (1 : ℤ) ≤ |(j : ℤ) - i| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |(j : ℝ) - i| := by exact_mod_cast h1
  linarith

theorem isClosed_handledPlanes (m i : ℕ) : IsClosed (handledPlanes m i) := by
  rw [handledPlanes_eq]
  exact (isClosed_somePlanes _).union (isClosed_handle.preimage (contDiff_toPlane i).continuous)

theorem isSurfaceAt_handledPlanes (hq : q ∈ handledPlanes m i) :
    IsSurfaceAt (handledPlanes m i) q := by
  rw [handledPlanes_eq] at hq ⊢
  refine isSurfaceAt_union (isClosed_somePlanes _)
    (isClosed_handle.preimage (contDiff_toPlane i).continuous) ?_
    (fun p => isSurfaceAt_somePlanes) (fun p hp => (isSurfaceAt_handle hp).preimage isOpen_univ
      (mem_univ p) (contDiff_toPlane i).contDiffOn ((isWindow_toPlane i).bijective_fderiv p).2) hq
  refine disjoint_left.2 ?_
  rintro p ⟨j, h1, hj⟩
  exact notMem_handle (one_lt_abs_toPlane hj h1)

/-- Outside a ball the planes with a handle are the planes. -/
theorem mem_handledPlanes_iff (hi : i < m) (hq : q ∉ closedBall (0 : ℂ × ℝ) (i + 3)) :
    q ∈ handledPlanes m i ↔ q ∈ planes m := by
  have key : toPlane i q ∈ handle ↔ q.1.re = i + 1 := by
    rw [isPlaneModel_handle.mem_iff, toPlane, mul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero]
    refine fun h => hq ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs] at h ⊢
    have h1 : |2 * q.1.im| ≤ 1 := (Complex.abs_re_le_norm _).trans h.1
    have h2 : |2 * q.2| ≤ 1 := (Complex.abs_im_le_norm _).trans h.1
    have h3 : |2 * (q.1.re - (i + 1))| ≤ 1 := h.2
    rw [abs_mul, abs_two] at h1 h2 h3
    have h4 : |q.1.re| ≤ i + 2 := by
      have := abs_sub_abs_le_abs_sub q.1.re (i + 1)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)] at this
      linarith
    exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by linarith),
      by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  rw [handledPlanes_eq, mem_union, mem_preimage, key, planes, mem_ofPred_eq]
  constructor
  · rintro (⟨j, -, hj⟩ | h)
    exacts [⟨j, hj⟩, ⟨⟨i, hi⟩, h⟩]
  · rintro ⟨j, hj⟩
    rcases eq_or_ne (j : ℕ) i with h | h
    exacts [Or.inr (by rw [hj, h]), Or.inl ⟨j, h, hj⟩]

/-- An increasing function with values between `-2` and `2` that is the identity between `-1` and
`1`. -/
theorem exists_bounded_eq_self : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, σ t = t) ∧ ∀ t, |σ t| < 2 := by
  have ha : ∀ c : ℝ, ContDiff ℝ ∞ (fun t => c + Real.arctan t / Real.pi) ∧
      ∀ t, 0 < deriv (fun t => c + Real.arctan t / Real.pi) t := fun c => by
    refine ⟨contDiff_const.add (Real.contDiff_arctan.div_const _), fun t => ?_⟩
    rw [(((Real.hasDerivAt_arctan t).div_const Real.pi).const_add c).deriv]
    positivity
  have hb : ∀ t, |Real.arctan t / Real.pi| < 1 / 2 := fun t => by
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos, abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t]
  obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue (f := fun t => t)
    contDiff_id (ha (3 / 2)).1 (fun t => by simp) (ha (3 / 2)).2 one_lt_two
    (by linarith [(abs_lt.1 (hb 2)).1])
  obtain ⟨σ, hσ, hσ', hσl, hσr⟩ := RibbonGraphB.exists_smooth_increasing_glue (ha (-(3 / 2))).1 hh
    (ha (-(3 / 2))).2 hh' (by norm_num : (-2 : ℝ) < -1)
    (by rw [hl (-1) (by norm_num)]; linarith [(abs_lt.1 (hb (-2))).2])
  have hm : Monotone σ := (strictMono_of_deriv_pos hσ').monotone
  refine ⟨σ, hσ, hσ', fun t ht => by rw [hσr t ht.1, hl t ht.2], fun t => abs_lt.2 ⟨?_, ?_⟩⟩
  · refine lt_of_lt_of_le ?_ (hm (min_le_left t (-2)))
    rw [hσl _ (min_le_right _ _)]
    linarith [(abs_lt.1 (hb (min t (-2)))).1]
  · refine (hm (le_max_left t 2)).trans_lt ?_
    rw [hσr _ (by linarith [le_max_right t 2]), hr _ (le_max_right _ _)]
    linarith [(abs_lt.1 (hb (max t 2))).2]

/-- The handle on a plane of the window of a line is the handle that is put in by some window about
the point of the plane on the axis. -/
theorem exists_planeWindow_handledPlanes {Ω U : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes m) (hi : i < m) : ∃ e, IsWindow Ω e ∧ e 0 = f (i + 1, 0) ∧
      (∀ q, e q ∈ U ↔ q.2 = 0) ∧ implant e U handle = implant f U (handledPlanes m i) := by
  obtain ⟨σ, hσ, hσ', hσ1, hσ2⟩ := exists_bounded_eq_self
  have hm := strictMono_of_deriv_pos hσ'
  have hσ0 : σ 0 = 0 := hσ1 0 (by simp)
  set g : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, σ q.2) with hg
  have hgw : IsWindow univ g := by
    refine ⟨contDiff_fst.prodMk (hσ.comp contDiff_snd), fun x y hxy => ?_, fun q => ?_,
      subset_univ _⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
      exact Prod.ext h1 (hm.injective h2)
    · have h1 : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
          (deriv σ q.2 • ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
        hasFDerivAt_fst.prodMk (((hσ.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q
          hasFDerivAt_snd)
      rw [h1.fderiv]
      have h2 := (hσ' q.2).ne'
      refine ⟨fun x y hxy => ?_, fun y => ⟨(y.1, (deriv σ q.2)⁻¹ * y.2), ?_⟩⟩
      · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hxy
        exact Prod.ext h3 (mul_left_cancel₀ h2 h4)
      · simp [h2]
  have hp : IsWindow univ (ofPlane i) := IsWindow.comp_of_inverse (e := id)
    ⟨contDiff_id, injective_id, fun q => by rw [fderiv_id]; exact bijective_id, subset_univ _⟩
    (contDiff_ofPlane i) (contDiff_toPlane i) (toPlane_ofPlane i) (ofPlane_toPlane i)
  have hc : ∀ {O : Set (ℂ × ℝ)} {a b : ℂ × ℝ → ℂ × ℝ}, IsWindow O a → IsWindow univ b →
      IsWindow O (a ∘ b) := fun {O a b} ha hb => by
    refine ⟨ha.contDiff.comp hb.contDiff, ha.injective.comp hb.injective, fun q => ?_,
      (range_comp_subset_range b a).trans ha.range_subset⟩
    rw [fderiv_comp q (ha.contDiff.differentiable (by simp) _)
      (hb.contDiff.differentiable (by simp) _), ContinuousLinearMap.coe_comp]
    exact (ha.bijective_fderiv _).comp (hb.bijective_fderiv q)
  have he := hc (hc hf hp) hgw
  have hpl : ∀ q, q ∈ planes m → |(toPlane i q).2| < 2 → (toPlane i q).2 = 0 := by
    rintro q ⟨j, hj⟩ hq
    rw [re_toPlane_of_mem hj, abs_mul, abs_two] at hq
    have h1 : |(j : ℝ) - i| < 1 := by linarith
    have h2 : |((j : ℕ) : ℤ) - i| < 1 := by exact_mod_cast h1
    have h3 : (j : ℕ) = i := by
      have := Int.abs_lt_one_iff.1 h2
      omega
    rw [re_toPlane_of_mem hj, h3, sub_self, mul_zero]
  have hpl' : ∀ q, (toPlane i q).2 = 0 → q ∈ planes m := fun q hq => by
    refine ⟨⟨i, hi⟩, ?_⟩
    have : 2 * (q.1.re - (i + 1)) = 0 := hq
    linarith
  have heU : ∀ q, ((f ∘ ofPlane i) ∘ g) q ∈ U ↔ q.2 = 0 := fun q => by
    have h1 : toPlane i (ofPlane i (g q)) = (q.1, σ q.2) := toPlane_ofPlane i _
    have h2 : ((f ∘ ofPlane i) ∘ g) q ∈ U ↔ ofPlane i (g q) ∈ planes m := by
      rw [← h]
      rfl
    rw [h2]
    refine ⟨fun h3 => hm.injective ?_, fun h3 => hpl' _ ?_⟩
    · have := hpl _ h3 (by rw [h1]; exact hσ2 _)
      rw [h1] at this
      rw [hσ0]
      exact this
    · rw [h1, h3]
      exact hσ0
  refine ⟨_, he, ?_, heU, ?_⟩
  · simp only [comp_apply, hg, ofPlane]
    refine congrArg f (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [hσ0]
  ext p
  by_cases hp1 : p ∈ range f
  swap
  · rw [mem_implant_of_notMem hp1, mem_implant_of_notMem fun h' =>
      hp1 ((range_comp_subset_range _ _).trans (range_comp_subset_range _ _) h')]
  obtain ⟨q, rfl⟩ := hp1
  rw [mem_implant hf.injective, handledPlanes_eq, mem_union, mem_preimage]
  have hsp : ∀ {q}, |(toPlane i q).2| < 2 → q ∉ somePlanes m (fun j => j ≠ i) := by
    rintro q hq ⟨j, hj, hqj⟩
    have h1 := hpl q ⟨j, hqj⟩ hq
    have h2 := one_lt_abs_toPlane hqj hj
    norm_num [h1] at h2
  by_cases hq : ∃ t, σ t = (toPlane i q).2
  · obtain ⟨t, ht⟩ := hq
    have h1 : f q = ((f ∘ ofPlane i) ∘ g) ((toPlane i q).1, t) := by
      simp only [comp_apply, hg, ht]
      rw [Prod.mk.eta, ofPlane_toPlane]
    rw [h1, mem_implant he.injective, or_iff_right (hsp (by rw [← ht]; exact hσ2 t))]
    have h2 : toPlane i q = ((toPlane i q).1, σ t) := by rw [ht]
    rw [h2]
    by_cases ht1 : t ∈ Icc (-1 : ℝ) 1
    · rw [hσ1 t ht1]
    · have h3 : 1 < |t| := by
        rwa [mem_Icc, ← abs_le, not_le] at ht1
      refine iff_of_false (notMem_handle h3) (notMem_handle ?_)
      rcases lt_abs.1 h3 with h4 | h4
      · have := hm h4
        rw [hσ1 1 (by simp)] at this
        exact lt_abs.2 (Or.inl this)
      · have := hm (by linarith : t < -1)
        rw [hσ1 (-1) (by simp)] at this
        exact lt_abs.2 (Or.inr (by linarith))
  · have h1 : f q ∉ range ((f ∘ ofPlane i) ∘ g) := by
      rintro ⟨x, hx⟩
      have h2 : ofPlane i (g x) = q := hf.injective hx
      exact hq ⟨x.2, by rw [← h2, toPlane_ofPlane]⟩
    have h2 : 1 < |(toPlane i q).2| := by
      by_contra! h3
      exact hq ⟨_, hσ1 _ (abs_le.1 h3)⟩
    rw [mem_implant_of_notMem h1, or_iff_left (notMem_handle h2), ← mem_preimage, h]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, fun h3 => ?_, hj⟩
      rw [re_toPlane_of_mem hj, h3] at h2
      norm_num at h2
    · rintro ⟨j, -, hj⟩
      exact ⟨j, hj⟩

/-! ### Changing a surface in a window -/

namespace TubeTheory

variable {Ω : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)
  {e f : ℂ × ℝ → ℂ × ℝ} {U M K : Set (ℂ × ℝ)}

/-- **Changing a surface in a window.**  A surface may be replaced in a window by a closed surface
that agrees with it outside a compact set. -/
theorem isSurface_implant (hU : L.IsSurface U) (he : IsWindow Ω e) (hM : IsClosed M)
    (hs : ∀ p ∈ M, IsSurfaceAt M p) (hK : IsCompact K) (h : ∀ q ∉ K, q ∈ M ↔ e q ∈ U) :
    L.IsSurface (implant e U M) := by
  obtain ⟨hro, g, hg, hge, hgd⟩ := he.exists_inverse
  have hout : ∀ p ∉ e '' K, p ∈ implant e U M ↔ p ∈ U := fun p hp => by
    by_cases hpe : p ∈ range e
    · obtain ⟨q, rfl⟩ := hpe
      rw [mem_implant he.injective, h q fun h => hp (mem_image_of_mem e h)]
    · exact mem_implant_of_notMem hpe
  have hKc : IsCompact (e '' K) := hK.image he.contDiff.continuous
  have hin : ∀ x ∈ range e, x ∈ implant e U M ↔ x ∈ g ⁻¹' M := by
    rintro _ ⟨q, rfl⟩
    rw [mem_implant he.injective, mem_preimage, hge]
  refine L.change hU ?_ (fun p hp => ?_) hKc ((image_subset_range _ _).trans he.range_subset) hout
  · have h1 : (implant e U M)ᶜ = (range e ∩ g ⁻¹' Mᶜ) ∪ (U ∪ e '' K)ᶜ := by
      ext p
      by_cases hpK : p ∈ e '' K
      · have hpe := image_subset_range _ _ hpK
        simp [hin p hpe, hpe, hpK]
      · by_cases hpe : p ∈ range e
        · simp [hin p hpe, hpe, hpK, ← hout p hpK]
        · simp [hout p hpK, hpe, hpK]
    rw [← isOpen_compl_iff, h1]
    exact (hg.continuousOn.isOpen_inter_preimage hro hM.isOpen_compl).union
      ((L.isClosed hU).union hKc.isClosed).isOpen_compl
  · by_cases hpe : p ∈ range e
    · exact ((hs _ ((hin p hpe).1 hp.1)).preimage hro hpe hg (hgd p hpe)).congr hro hpe hin
    · have hpK : p ∉ e '' K := fun h => hpe (image_subset_range _ _ h)
      exact (L.isSurfaceAt hU p ⟨(hout p hpK).1 hp.1, hp.2⟩).congr hKc.isClosed.isOpen_compl hpK
        hout

/-- Two consecutive planes of the window of a line may be joined by a tube. -/
theorem isSurface_implant_tubedPlanes (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes m) (hi : i + 1 < m) : L.IsSurface (implant f U (tubedPlanes m i)) :=
  L.isSurface_implant hU hf (isClosed_tubedPlanes m i) (fun _ => isSurfaceAt_tubedPlanes)
    (isCompact_closedBall 0 (i + 3)) fun q hq => by
      rw [mem_tubedPlanes_iff hi hq, ← h, mem_preimage]

/-- A small handle may be put on a plane of the window of a line. -/
theorem isSurface_implant_handledPlanes (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes m) (hi : i < m) : L.IsSurface (implant f U (handledPlanes m i)) :=
  L.isSurface_implant hU hf (isClosed_handledPlanes m i) (fun _ => isSurfaceAt_handledPlanes)
    (isCompact_closedBall 0 (i + 3)) fun q hq => by
      rw [mem_handledPlanes_iff hi hq, ← h, mem_preimage]

/-- A small handle may be put on a surface in a window about one of its points. -/
theorem isSurface_implant_handle (hU : L.IsSurface U) (he : IsWindow Ω e)
    (h : ∀ q, e q ∈ U ↔ q.2 = 0) : L.IsSurface (implant e U handle) :=
  L.isSurface_implant hU he isClosed_handle (fun _ => isSurfaceAt_handle)
    (isCompact_closedBall 0 1) fun q hq => by
      rw [isPlaneModel_handle.mem_iff q hq, h]

end TubeTheory

end RefinedNotions.EmbeddedLocal
