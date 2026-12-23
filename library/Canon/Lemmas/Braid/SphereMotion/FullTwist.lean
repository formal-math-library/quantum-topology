/-
The full twist of the points of the sphere is isotopic to the identity.
-/
import Canon.Lemmas.Braid.SphereMotion.ChainTrack
import Mathlib.Analysis.Complex.Isometry

/-!
# The full twist is isotopic to the identity on the marked sphere

The chain of half twists `(0, b), …, (n - 2, b)` is isotopic, through homeomorphisms that fix `∞`
and map `0, …, n - 1` onto themselves, to the rotation by `2π / n` of the regular `n`-gon carried
to these points.  So its `n`-th power, the full twist, is isotopic to the identity through such
homeomorphisms.

## Main results

* `Braid.SphereMotion.isotopicThrough_wordSphere_chain_pow`: the statement for either sign.
* `Braid.SphereMotion.isotopicThrough_prod_letterSphere_pow`: the same for the product
  `σ₀ ⋯ σ_{n-2}` of the half twists.
-/

open Set Filter Topology OnePoint ConfigurationSpace
open scoped unitInterval

namespace Braid

namespace SphereMotion

variable {n m : ℕ}

/-! ### The regular polygon -/

/-- The point of the unit circle at the angle `u`, measured clockwise from the bottom. -/
noncomputable def circPoint (u : ℝ) : ℂ :=
  ⟨-Real.sin u, -Real.cos u⟩

/-- Rotations shift the angle. -/
theorem exp_mul_circPoint (θ u : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * circPoint u = circPoint (u - θ) := by
  apply Complex.ext <;>
    simp [circPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub,
      Real.cos_sub] <;>
    ring

/-- A full turn does not move a point of the circle. -/
theorem circPoint_add_two_pi (u : ℝ) : circPoint (u + 2 * Real.pi) = circPoint u := by
  simp [circPoint]

/-- An angle near the bottom is below an angle further from the bottom. -/
theorem circPoint_im_le {a b : ℝ} (h1 : |a| ≤ b) (h2 : b ≤ 2 * Real.pi - |a|) :
    (circPoint a).im ≤ (circPoint b).im := by
  simp only [circPoint, neg_le_neg_iff]
  rw [← Real.cos_abs a]
  rcases le_total b Real.pi with hb | hb
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) hb h1
  · rw [← Real.cos_two_pi_sub b]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith) (by linarith)

/-- Of two points of the circle at the same height the one with the larger angle is on the
right. -/
theorem circPoint_re_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 2 * Real.pi)
    (h : (circPoint a).im = (circPoint b).im) : (circPoint a).re < (circPoint b).re := by
  simp only [circPoint, neg_inj, neg_lt_neg_iff] at h ⊢
  rcases le_or_gt b Real.pi with hb' | hb'
  · exact absurd h (Real.cos_lt_cos_of_nonneg_of_le_pi ha.le hb' hab).ne'
  rcases le_or_gt Real.pi a with ha' | ha'
  · rw [← Real.cos_two_pi_sub a, ← Real.cos_two_pi_sub b] at h
    exact absurd h (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
      (by linarith)).ne
  have h3 : Real.sin b < 0 := by
    rw [← neg_pos, ← Real.sin_two_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith [Real.sin_pos_of_pos_of_lt_pi ha ha']

/-- The angle of the vertex `k` of the polygon, turned back by the fraction `t` of a step. -/
noncomputable def angle (m : ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.pi * (2 * (k : ℝ) + 1 - 2 * t) / ((m : ℝ) + 1)

/-- The angles of the vertices increase. -/
theorem angle_lt_angle {j k : ℕ} (h : j < k) (t : ℝ) : angle m j t < angle m k t := by
  have hjk : (j : ℝ) < k := by exact_mod_cast h
  unfold angle
  gcongr

/-- The angles of the vertices lie in one turn. -/
theorem angle_mem {k : ℕ} (hk : k < m + 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -(Real.pi / ((m : ℝ) + 1)) ≤ angle m k t ∧
      angle m k t ≤ 2 * Real.pi - Real.pi / ((m : ℝ) + 1) ∧
      (0 < k → Real.pi / ((m : ℝ) + 1) ≤ angle m k t) ∧
      (k = 0 → angle m k t ≤ Real.pi / ((m : ℝ) + 1)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [angle, ← neg_div, div_le_div_iff_of_pos_right hm]
    nlinarith
  · rw [angle, le_sub_iff_add_le, ← add_div, div_le_iff₀ hm]
    nlinarith
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h
    rw [angle, div_le_div_iff_of_pos_right hm]
    nlinarith
  · rw [angle, h, div_le_div_iff_of_pos_right hm]
    push_cast
    nlinarith

/-- The vertex `k` of the regular polygon. -/
noncomputable def circ (m : ℕ) (k : Fin (m + 1)) : ℂ :=
  circPoint (angle m k 0)

/-- Of two vertices at the same height the later one is on the right. -/
theorem circ_re_lt {j k : Fin (m + 1)} (h : j < k) (him : (circ m j).im = (circ m k).im) :
    (circ m j).re < (circ m k).re := by
  have hm : (0 : ℝ) < Real.pi / ((m : ℝ) + 1) := by positivity
  obtain ⟨-, h2, -, -⟩ := angle_mem k.isLt le_rfl zero_le_one (m := m)
  refine circPoint_re_lt ?_ (angle_lt_angle h 0) (by linarith) him
  rw [angle, mul_zero, sub_zero]
  positivity

/-- The first and the last vertex are the lowest. -/
theorem circ_im_le {j : Fin (m + 1)} (hj : j.val = 0 ∨ j.val = m) (k : Fin (m + 1)) :
    (circ m j).im ≤ (circ m k).im := by
  have hπ : (0 : ℝ) < Real.pi / ((m : ℝ) + 1) := by positivity
  have hlow : (circ m j).im = (circPoint (Real.pi / ((m : ℝ) + 1))).im := by
    rcases hj with hj | hj
    · simp [circ, angle, hj]
    · rw [circ, show angle m j 0 = -(Real.pi / ((m : ℝ) + 1)) + 2 * Real.pi by
        rw [angle, hj]; field_simp; ring, circPoint_add_two_pi]
      simp [circPoint]
  obtain ⟨-, h2, h3, -⟩ := angle_mem k.isLt le_rfl zero_le_one (m := m)
  rw [hlow]
  refine circPoint_im_le ?_ ?_ <;> rw [abs_of_pos hπ]
  · rcases Nat.eq_zero_or_pos k.val with h | h
    · simp [angle, h]
    · exact h3 h
  · exact h2

/-- A point on the segment from `k` to the vertex `k`. -/
noncomputable def segPoint (m : ℕ) (t : ℝ) (k : Fin (m + 1)) : ℂ :=
  ((1 - t : ℝ) : ℂ) * (k.val : ℂ) + (t : ℂ) * circ m k

/-- Of two points of the segments at the same height the later one is on the right. -/
theorem segPoint_re_lt {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {j k : Fin (m + 1)} (h : j < k)
    (him : (segPoint m t j).im = (segPoint m t k).im) :
    (segPoint m t j).re < (segPoint m t k).re := by
  have hjk : (j.val : ℝ) < k.val := by exact_mod_cast h
  simp only [segPoint, Complex.add_im, Complex.im_ofReal_mul, Complex.natCast_im, mul_zero,
    zero_add] at him
  simp only [segPoint, Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re]
  rcases ht.eq_or_lt with rfl | ht0
  · simpa using hjk
  · have h1 := circ_re_lt h (mul_left_cancel₀ ht0.ne' him)
    nlinarith [mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 hjk.le), mul_lt_mul_of_pos_left h1 ht0]

/-- The points of the segments at one time are distinct. -/
theorem segPoint_injective {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Function.Injective (segPoint m t) := by
  intro j k h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact (segPoint_re_lt ht ht' h' (by rw [h])).ne (by rw [h])
  · exact (segPoint_re_lt ht ht' h' (by rw [h])).ne (by rw [h])

/-- The configuration of the vertices, with the labels permuted by `α`. -/
noncomputable def circConf (α : Equiv.Perm (Fin (m + 1))) : Tuples (m + 1) :=
  ⟨fun k => segPoint m 1 (α k), (segPoint_injective zero_le_one le_rfl).comp α.injective⟩

/-- A point of the configuration of the vertices. -/
theorem circConf_apply (α : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    (circConf α).1 k = circ m (α k) := by
  simp [circConf, segPoint]

/-- The segments as a path of configurations. -/
noncomputable def segCirc (α : Equiv.Perm (Fin (m + 1))) : Path (natConf α) (circConf α) where
  toFun t := ⟨fun k => segPoint m t (α k), (segPoint_injective t.2.1 t.2.2).comp α.injective⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k => by
    dsimp only [Function.comp_def, segPoint]
    fun_prop)
  source' := Subtype.ext (funext fun k => by simp [segPoint, natConf_apply])
  target' := Subtype.ext (funext fun k => by simp [segPoint, circConf])

/-- Along the segments of the standard labelling, or of the shifted one, the first point stays
underneath. -/
theorem underneath_segCirc {α : Equiv.Perm (Fin (m + 1))}
    (h0 : ∀ j : Fin (m + 1), j.val = 0 → (α j).val = 0 ∨ (α j).val = m)
    (hmono : ∀ j k : Fin (m + 1), 0 < j.val → j < k → α j < α k) (t : I) :
    Underneath (segCirc α t).1 := by
  refine ⟨fun j k hj => ?_, fun j k hj hjk him =>
    segPoint_re_lt t.2.1 t.2.2 (hmono j k hj hjk) him⟩
  show (segPoint m t (α j)).im ≤ (segPoint m t (α k)).im
  simp only [segPoint, Complex.add_im, Complex.im_ofReal_mul, Complex.natCast_im, mul_zero,
    zero_add]
  exact mul_le_mul_of_nonneg_left (circ_im_le (h0 j hj) _) t.2.1

/-! ### The rotation -/

/-- The rotation of the sphere about `0` and `∞` by the angle `θ`. -/
noncomputable def rotSphere (θ : ℝ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (MarkedSurface.affineHomeomorph (Complex.exp ((θ : ℂ) * Complex.I)) 0
    (Complex.exp_ne_zero _)).onePointCongr

/-- The rotation on the points of the plane. -/
theorem rotSphere_coe (θ : ℝ) (z : ℂ) :
    rotSphere θ z = ((Complex.exp ((θ : ℂ) * Complex.I) * z : ℂ) : OnePoint ℂ) := by
  simp [rotSphere, MarkedSurface.affineHomeomorph_apply]

/-- The rotation by the angle zero is the identity. -/
theorem rotSphere_zero : rotSphere 0 = 1 := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [rotSphere_coe]

/-- The rotation by a full turn is the identity. -/
theorem rotSphere_two_pi : rotSphere (2 * Real.pi) = 1 := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [rotSphere_coe, Complex.exp_two_pi_mul_I]

/-- Powers of rotations. -/
theorem rotSphere_pow (θ : ℝ) (i : ℕ) : rotSphere θ ^ i = rotSphere (i * θ) := by
  induction i with
  | zero => simp [rotSphere_zero]
  | succ i ih =>
    rw [pow_succ, ih]
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show rotSphere ((i : ℝ) * θ) (rotSphere θ (z : OnePoint ℂ)) =
        rotSphere (((i + 1 : ℕ) : ℝ) * θ) (z : OnePoint ℂ)
      rw [rotSphere_coe, rotSphere_coe, rotSphere_coe, ← mul_assoc, ← Complex.exp_add]
      push_cast
      rw [add_mul (i : ℂ) 1, one_mul, add_mul]

/-- The rotation by the steps of the polygon carries the vertices along themselves. -/
theorem exists_rotPath_polygon (m : ℕ) :
    ∃ γ : Path (circConf (1 : Equiv.Perm (Fin (m + 1)))) (circConf (shift m)),
      (∀ t : I, Underneath (γ t).1) ∧
        Follows (fun t : I => rotSphere (2 * Real.pi * (t : ℝ) / ((m : ℝ) + 1))) γ := by
  have hval : ∀ (t : ℝ) (k : Fin (m + 1)),
      Complex.exp (((2 * Real.pi * t / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) * circ m k =
        circPoint (angle m k t) := by
    intro t k
    rw [circ, exp_mul_circPoint]
    congr 1
    simp only [angle]
    ring
  refine ⟨{
    toFun := fun t => ⟨fun k =>
      Complex.exp (((2 * Real.pi * t / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) * circ m k,
      fun j k h => ?inj⟩
    continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k => by
      dsimp only [Function.comp_def]
      fun_prop)
    source' := Subtype.ext (funext fun k => by simp [circConf_apply])
    target' := Subtype.ext (funext fun k => ?tgt) }, fun t => ?_, ?_⟩
  case inj =>
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero _) h
    have h'' : (circConf (1 : Equiv.Perm (Fin (m + 1)))).1 j =
        (circConf (1 : Equiv.Perm (Fin (m + 1)))).1 k := by
      simpa [circConf_apply] using h'
    exact (circConf 1).2 h''
  case tgt =>
    show Complex.exp _ * circ m k = (circConf (shift m)).1 k
    rw [Set.Icc.coe_one, hval, circConf_apply, circ]
    by_cases hk : k.val = 0
    · rw [hk, shift_val_of_eq hk, ← circPoint_add_two_pi (angle m 0 1)]
      congr 1
      simp only [angle, CharP.cast_eq_zero]
      field_simp
      ring
    · rw [shift_val_of_ne hk]
      congr 1
      simp only [angle]
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk)]
      push_cast
      ring
  · refine ⟨fun j k hj => ?_, fun j k hj hjk him => ?_⟩
    · simp only [Path.coe_mk_mk, hval]
      obtain ⟨h1, h2, h3, h4⟩ := angle_mem j.isLt t.2.1 t.2.2 (m := m)
      obtain ⟨-, g2, g3, -⟩ := angle_mem k.isLt t.2.1 t.2.2 (m := m)
      rcases Nat.eq_zero_or_pos k.val with hk | hk
      · rw [hj, hk]
      · have habs : |angle m j t| ≤ Real.pi / ((m : ℝ) + 1) := abs_le.2 ⟨h1, h4 hj⟩
        exact circPoint_im_le (habs.trans (g3 hk)) (by linarith)
    · simp only [Path.coe_mk_mk, hval] at him ⊢
      have hπ : (0 : ℝ) < Real.pi / ((m : ℝ) + 1) := by positivity
      obtain ⟨-, -, h3, -⟩ := angle_mem j.isLt t.2.1 t.2.2 (m := m)
      obtain ⟨-, g2, -, -⟩ := angle_mem k.isLt t.2.1 t.2.2 (m := m)
      exact circPoint_re_lt (hπ.trans_le (h3 hj)) (angle_lt_angle hjk _) (by linarith) him
  · refine ⟨MarkedSurface.continuous_onePointCongr_affine
      (fun t : I => Complex.exp (((2 * Real.pi * t / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      (fun _ => 0) (by fun_prop) continuous_const fun _ => Complex.exp_ne_zero _, ?_,
      fun t => rfl, fun t k => ?_⟩
    · simp [rotSphere_zero]
    · rw [circConf_apply, Equiv.Perm.one_apply, rotSphere_coe]
      rfl

/-! ### The chain -/

/-- The map of a word moves no point further than twice its length. -/
theorem norm_wordMap_sub_le (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    ‖Straighten.wordMap w s p - p‖ ≤ 2 * w.length := by
  induction w generalizing s p with
  | nil => simp [Straighten.wordMap_nil]
  | cons a w ih =>
    show ‖Straighten.wordMap w (s - 1) (Straighten.letterMap a s p) - p‖ ≤ _
    have h1 := ih (s - 1) (Straighten.letterMap a s p)
    have h2 : ‖Straighten.letterMap a s p - p‖ ≤ 2 := norm_twist_sub_le _ _ _
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Straighten.wordMap w (s - 1)
      (Straighten.letterMap a s p)) (Straighten.letterMap a s p) p
    rw [List.length_cons]
    push_cast
    linarith

/-- The chain of negative half twists is the end of an isotopy that keeps the first point
underneath. -/
theorem exists_follows_chain (m : ℕ) :
    ∃ (γ : Path (natConf (1 : Equiv.Perm (Fin (m + 1)))) (natConf (shift m)))
      (A : I → OnePoint ℂ ≃ₜ OnePoint ℂ), Follows A γ ∧ (∀ t, Underneath (γ t).1) ∧
        A 1 = wordSphere (chain (m + 1) false) := by
  set w := chain (m + 1) false with hw
  have hfun : ∀ (t : I) (k : Fin (m + 1)),
      Straighten.wordMap w ((t : ℝ) * w.length) (k.val : ℂ) = strand w k ((t : ℝ) * w.length) :=
    fun t k => Straighten.wordMap_natCast w k _
  refine ⟨{
    toFun := fun t => ⟨fun k => Straighten.wordMap w ((t : ℝ) * w.length) (k.val : ℂ),
      fun j k h => ?inj⟩
    continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
      (Straighten.continuous_wordMap_prod w).comp
        (Continuous.prodMk (f := fun t : I => (t : ℝ) * w.length) (by fun_prop)
          (g := fun _ : I => (k.val : ℂ)) continuous_const))
    source' := Subtype.ext (funext fun k => ?src)
    target' := Subtype.ext (funext fun k => ?tgt) },
    fun t => ({
      toFun := Straighten.wordMap w ((t : ℝ) * w.length)
      invFun := Straighten.wordInv w ((t : ℝ) * w.length)
      left_inv := Straighten.wordInv_wordMap w _
      right_inv := Straighten.wordMap_wordInv w _
      continuous_toFun := Straighten.continuous_wordMap w _
      continuous_invFun := (Straighten.continuous_wordInv_prod w).comp
        (Continuous.prodMk_right _) } : ℂ ≃ₜ ℂ).onePointCongr, ⟨?_, ?_, fun t => rfl, ?_⟩,
    fun t => ?_, ?_⟩
  case inj =>
    have h' := congrArg (Straighten.wordInv w ((t : ℝ) * w.length)) h
    simp only [Straighten.wordInv_wordMap] at h'
    exact Fin.val_injective (Nat.cast_injective h')
  case src =>
    simp [natConf_apply, Straighten.wordMap_of_nonpos]
  case tgt =>
    show Straighten.wordMap w (((1 : I) : ℝ) * w.length) (k.val : ℂ) = _
    rw [hfun, natConf_apply, Set.Icc.coe_one, one_mul, hw, strand_chain_end m k le_rfl]
  · exact continuous_map_of_norm_sub_le
      (G := fun p : I × ℂ => Straighten.wordMap w ((p.1 : ℝ) * w.length) p.2)
      ((Straighten.continuous_wordMap_prod w).comp
        (Continuous.prodMk (f := fun p : I × ℂ => (p.1 : ℝ) * w.length) (by fun_prop)
          continuous_snd)) (C := 2 * w.length) fun p => norm_wordMap_sub_le w _ _
  · ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      exact congrArg ((↑) : ℂ → OnePoint ℂ) (Straighten.wordMap_of_nonpos w (by simp) z)
  · intro t k
    rw [natConf_apply, Equiv.Perm.one_apply]
    rfl
  · have h := underneath_strand (m + 1) ((t : ℝ) * w.length)
    show Underneath fun k : Fin (m + 1) =>
      Straighten.wordMap w ((t : ℝ) * w.length) (k.val : ℂ)
    rw [show (fun k : Fin (m + 1) => Straighten.wordMap w ((t : ℝ) * w.length) (k.val : ℂ)) =
      fun k => strand w k ((t : ℝ) * w.length) from funext (hfun t), hw]
    exact h
  · ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
      show Straighten.wordMap w (((1 : I) : ℝ) * w.length) z = _
      rw [Set.Icc.coe_one, one_mul]
      rfl

/-- A property that holds along two paths holds along their composite. -/
theorem forall_trans {X : Type*} [TopologicalSpace X] {a b c : X} {P : X → Prop}
    {γ : Path a b} {γ' : Path b c} (h : ∀ t, P (γ t)) (h' : ∀ t, P (γ' t)) (t : I) :
    P (γ.trans γ' t) := by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- Isotopy through a group is compatible with powers. -/
theorem isotopicThrough_pow {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)}
    {f g : X ≃ₜ X} (h : Homeomorph.IsotopicThrough G f g) (i : ℕ) :
    Homeomorph.IsotopicThrough G (f ^ i) (g ^ i) := by
  induction i with
  | zero => simpa using Homeomorph.IsotopicThrough.refl (one_mem G)
  | succ i ih => simpa only [pow_succ] using ih.mul h

/-- The full twist by negative half twists is isotopic to the identity rel the marked points. -/
theorem isotopicThrough_chain_false_pow (m : ℕ) :
    Homeomorph.IsotopicThrough (planeGroup (natPoints (m + 1)))
      (wordSphere (chain (m + 1) false) ^ (m + 1)) 1 := by
  obtain ⟨γ, A, hA, hu, hA1⟩ := exists_follows_chain m
  obtain ⟨ρ, hρu, hρ⟩ := exists_rotPath_polygon m
  obtain ⟨S, hS⟩ := exists_follows (segCirc (1 : Equiv.Perm (Fin (m + 1))))
  -- the last piece goes back along the segments
  have hB : Follows (fun t : I => S (unitInterval.symm t) * (S 1)⁻¹) (segCirc (shift m)).symm := by
    refine ⟨hS.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((S 1).symm.continuous.comp continuous_snd)), ?_, fun t => ?_, fun t k => ?_⟩
    · rw [unitInterval.symm_zero, mul_inv_cancel]
    · show S _ ((S 1).symm ∞) = ∞
      rw [(Homeomorph.symm_apply_eq _).2 (hS.infty 1).symm, hS.infty]
    · show S _ ((S 1).symm _) = _
      have h1 : (S 1).symm (((circConf (shift m)).1 k : ℂ) : OnePoint ℂ) =
          (((natConf (1 : Equiv.Perm (Fin (m + 1)))).1 (shift m k) : ℂ) : OnePoint ℂ) := by
        rw [Homeomorph.symm_apply_eq, hS.apply, Path.target]
        rfl
      rw [h1, hS.apply]
      rfl
  have htot := hS.trans (hρ.trans hB)
  have hid : ∀ j k : Fin (m + 1), 0 < j.val → j < k → (1 : Equiv.Perm (Fin (m + 1))) j <
      (1 : Equiv.Perm (Fin (m + 1))) k := fun _ _ _ h => h
  have hsh : ∀ j k : Fin (m + 1), 0 < j.val → j < k → shift m j < shift m k := by
    intro j k hj hjk
    have hjk' : j.val < k.val := hjk
    rw [Fin.lt_def, shift_val_of_ne hj.ne', shift_val_of_ne (by omega)]
    omega
  have hu' : ∀ t, Underneath
      (((segCirc (1 : Equiv.Perm (Fin (m + 1)))).trans
        (ρ.trans (segCirc (shift m)).symm)) t).1 :=
    forall_trans (P := fun q : Tuples (m + 1) => Underneath q.1)
      (underneath_segCirc (fun j hj => Or.inl hj) hid)
      (forall_trans (P := fun q : Tuples (m + 1) => Underneath q.1) hρu fun t =>
        underneath_segCirc (fun j hj => Or.inr (shift_val_of_eq hj)) hsh _)
  have h := hA.isotopicThrough_of_homotopic htot (homotopic_of_underneath _ _ hu hu')
    (range_natConf 1) (range_natConf (shift m))
  have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 - 1 : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
  have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
  simp only [e1, e2, unitInterval.symm_one, hS.zero, one_mul, hA1, Set.Icc.coe_one, mul_one] at h
  have h2 := isotopicThrough_pow h (m + 1)
  have h3 : ((S 1)⁻¹ * rotSphere (2 * Real.pi / ((m : ℝ) + 1)) * S 1) ^ (m + 1) = 1 := by
    have h4 : ((S 1)⁻¹ * rotSphere (2 * Real.pi / ((m : ℝ) + 1)) * (S 1)⁻¹⁻¹) ^ (m + 1) = 1 := by
      rw [conj_pow, rotSphere_pow, show (((m + 1 : ℕ) : ℝ) * (2 * Real.pi / ((m : ℝ) + 1))) =
        2 * Real.pi by push_cast; field_simp, rotSphere_two_pi, mul_one, mul_inv_cancel]
    simpa using h4
  rwa [h3] at h2

/-- Complex conjugation on the sphere. -/
noncomputable def conjSphere : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjLIE.toHomeomorph.onePointCongr

/-- Complex conjugation turns the map of a word into the map of the word of the opposite
signs. -/
theorem conjSphere_mul_wordSphere (w : List (Fin (n - 1) × Bool)) :
    conjSphere * wordSphere w * conjSphere⁻¹ = wordSphere (w.map fun a => (a.1, !a.2)) := by
  have hK : ∀ p : ℂ, conjSphere.symm (p : OnePoint ℂ) = ((starRingEnd ℂ p : ℂ) : OnePoint ℂ) :=
    fun p => rfl
  have hL : ∀ a : Fin (n - 1) × Bool,
      conjSphere * letterSphere a * conjSphere⁻¹ = letterSphere (a.1, !a.2) := by
    intro a
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      show conjSphere (letterSphere a (conjSphere.symm p)) = _
      rw [hK]
      refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
      show starRingEnd ℂ (Straighten.twist (Straighten.centre a) (turnAngle a.2 1)
          (starRingEnd ℂ p)) =
        Straighten.twist (Straighten.centre a) (turnAngle (!a.2) 1) p
      have hc : starRingEnd ℂ (Straighten.centre a) = Straighten.centre a := by
        simp [Straighten.centre, map_add, map_ofNat]
      have hn : ‖starRingEnd ℂ p - Straighten.centre a‖ = ‖p - Straighten.centre a‖ := by
        conv_lhs => rw [← hc, ← map_sub, Complex.norm_conj]
      have hneg : turnAngle (!a.2) 1 = -turnAngle a.2 1 := by
        cases a.2 <;> simp [turnAngle]
      simp only [Straighten.twist, hn, hneg, map_add, map_mul, map_sub, hc, ← Complex.exp_conj,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
      push_cast
      ring_nf
  induction w with
  | nil => simp [wordSphere_nil]
  | cons a w ih =>
    rw [List.map_cons, wordSphere_cons, wordSphere_cons, ← ih, ← hL]
    group

/-- Complex conjugation fixes the marked points. -/
theorem conjSphere_mem_planeGroup (n : ℕ) : conjSphere ∈ planeGroup (natPoints n) := by
  refine mem_planeGroup.2 ⟨rfl, ?_⟩
  rw [natPoints, ← range_comp, ← range_comp]
  refine congrArg range (funext fun k => congrArg ((↑) : ℂ → OnePoint ℂ) ?_)
  simp

/-- **The full twist.** The `n`-th power of a chain of half twists of one sign is isotopic to the
identity through homeomorphisms of the sphere that fix `∞` and map `0, …, n - 1` onto
themselves. -/
theorem isotopicThrough_wordSphere_chain_pow (n : ℕ) (b : Bool) :
    Homeomorph.IsotopicThrough (planeGroup (natPoints n)) (wordSphere (chain n b) ^ n) 1 := by
  cases n with
  | zero => simpa using Homeomorph.IsotopicThrough.refl (one_mem (planeGroup (natPoints 0)))
  | succ m =>
    have h := isotopicThrough_chain_false_pow m
    cases b with
    | false => exact h
    | true =>
      have h1 := h.conj (conjSphere_mem_planeGroup (m + 1))
      rw [← conj_pow, conjSphere_mul_wordSphere] at h1
      simpa [chain, List.map_map, Function.comp_def] using h1

/-- Opposite letters give inverse half twists. -/
theorem letterSphere_not (i : Fin (n - 1)) (b : Bool) :
    letterSphere (i, !b) = (letterSphere (i, b))⁻¹ := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p =>
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    show Straighten.twist _ (turnAngle (!b) 1) p = Straighten.twist _ (-turnAngle b 1) p
    cases b <;> simp [turnAngle, Straighten.centre]

/-- The map of a word is the product of the half twists of its letters in the opposite order. -/
theorem wordSphere_eq_prod (w : List (Fin (n - 1) × Bool)) :
    wordSphere w = ((w.map letterSphere).reverse).prod := by
  induction w with
  | nil => simp [wordSphere_nil]
  | cons a w ih => simp [wordSphere_cons, ih]

/-- **The full twist as a product.** The `n`-th power of `σ₀ ⋯ σ_{n-2}` is isotopic to the
identity through the group of the marked points. -/
theorem isotopicThrough_prod_letterSphere_pow (n : ℕ) (b : Bool) :
    Homeomorph.IsotopicThrough (planeGroup (natPoints n))
      (((List.finRange (n - 1)).map fun i => letterSphere (i, b)).prod ^ n) 1 := by
  have h := (isotopicThrough_wordSphere_chain_pow n (!b)).inv_one
  rw [← inv_pow, wordSphere_eq_prod, List.prod_inv_reverse] at h
  simpa [chain, List.map_map, Function.comp_def, letterSphere_not] using h

end SphereMotion

end Braid
