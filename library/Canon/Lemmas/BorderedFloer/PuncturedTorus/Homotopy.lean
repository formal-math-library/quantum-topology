import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
# Free homotopy of closed curves in the punctured torus

Free homotopy of lifts of closed curves is an equivalence relation; curves that are joined by
segments free of lattice points, curves that differ by a vector of the lattice, and curves that
differ by a monotone or affine change of parameter are homotopic.

## Main results

* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_refl`,
  `BorderedFloer.PuncturedTorus.isFreelyHomotopic_symm`,
  `BorderedFloer.PuncturedTorus.isFreelyHomotopic_trans`.
* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_of_segment`.
* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_comp`: changes of parameter.
-/

open Set

namespace BorderedFloer.PuncturedTorus

variable {γ γ' γ'' : ℝ → ℝ × ℝ}

/-- The sum of two lattice vectors. -/
theorem latticePoint_add (p q : ℤ × ℤ) :
    latticePoint (p + q) = latticePoint p + latticePoint q := by
  simp [latticePoint]

/-- The negative of a lattice vector. -/
theorem latticePoint_neg (p : ℤ × ℤ) : latticePoint (-p) = -latticePoint p := by
  simp [latticePoint]

/-- The zero lattice vector. -/
@[simp] theorem latticePoint_zero : latticePoint 0 = 0 := by
  simp [latticePoint]

/-- A lattice vector determines its coordinates. -/
theorem latticePoint_injective : Function.Injective latticePoint := fun p q h => by
  simpa [latticePoint, Prod.ext_iff] using h

/-- A multiple of a lattice vector. -/
theorem latticePoint_zsmul (n : ℤ) (p : ℤ × ℤ) :
    latticePoint (n • p) = (n : ℝ) • latticePoint p := by
  simp [latticePoint]

/-- A closed curve moved by a lattice vector is a closed curve. -/
theorem isClosedCurve_add (h : IsClosedCurve γ) (q : ℤ × ℤ) :
    IsClosedCurve fun t => γ t + latticePoint q := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  refine ⟨hc.add continuous_const, ⟨p, fun t => by simp only [hp]; abel⟩, fun t k e => ha t (k - q) ?_⟩
  rw [sub_eq_add_neg, latticePoint_add, latticePoint_neg, ← e, add_neg_cancel_right]

/-- A closed curve moves by the same vector over every whole number of periods. -/
theorem apply_add_intCast {p : ℤ × ℤ} (hp : ∀ t, γ (t + 1) = γ t + latticePoint p) (t : ℝ) (n : ℤ) :
    γ (t + n) = γ t + (n : ℝ) • latticePoint p := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hp, ih, add_smul, one_smul, add_assoc]
  | pred n ih =>
    push_cast at ih ⊢
    have h := hp (t + (-(n : ℝ) - 1))
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at h
    rw [sub_smul, one_smul]
    calc γ (t + (-(n : ℝ) - 1)) = γ (t + (-(n : ℝ) - 1)) + latticePoint p - latticePoint p := by abel
    _ = _ := by rw [← h]; abel

/-- A family of curves with lattice displacements moves by one vector. -/
theorem exists_displacement {F : ℝ → ℝ → ℝ × ℝ} (hF : Continuous (Function.uncurry F))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ q, ∀ t, F u (t + 1) = F u t + latticePoint q) :
    ∃ q, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, F u (t + 1) = F u t + latticePoint q := by
  obtain ⟨q₀, hq₀⟩ := h 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨q₀, fun u hu t => ?_⟩
  obtain ⟨q, hq⟩ := h u hu
  let f : ℝ → ℝ × ℝ := fun u => F u 1 - F u 0
  have hcont : Continuous f :=
    (hF.comp (continuous_id.prodMk continuous_const)).sub
      (hF.comp (continuous_id.prodMk continuous_const))
  have hval : MapsTo f (Icc 0 1) (range latticePoint) := fun v hv => by
    obtain ⟨k, hk⟩ := h v hv
    exact ⟨k, by have h' := hk 0; rw [zero_add] at h'; simp [f, h']⟩
  have hss : (f '' Icc (0 : ℝ) 1).Subsingleton :=
    ((countable_range latticePoint).mono hval.image_subset).isTotallyDisconnected _ subset_rfl
      (isPreconnected_Icc.image f hcont.continuousOn)
  have he := hss (mem_image_of_mem f hu) (mem_image_of_mem f (left_mem_Icc.2 zero_le_one))
  have e1 := hq 0
  have e0 := hq₀ 0
  rw [zero_add] at e1 e0
  simp only [f, e1, e0, add_sub_cancel_left] at he
  rw [hq t, he]

/-- A closed curve is freely homotopic to itself. -/
theorem isFreelyHomotopic_refl (h : IsClosedCurve γ) : IsFreelyHomotopic γ γ :=
  ⟨fun _ => γ, 0, h.1.comp continuous_snd, fun _ _ => h.2, rfl, fun t => by simp⟩

/-- Two closed curves joined by segments free of lattice points, with one displacement, are freely
homotopic. -/
theorem isFreelyHomotopic_of_segment {p : ℤ × ℤ} (hc : Continuous γ) (hc' : Continuous γ')
    (hp : ∀ t, γ (t + 1) = γ t + latticePoint p) (hp' : ∀ t, γ' (t + 1) = γ' t + latticePoint p)
    (h : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q, (1 - u) • γ t + u • γ' t ≠ latticePoint q) :
    IsFreelyHomotopic γ γ' := by
  refine ⟨fun u t => (1 - u) • γ t + u • γ' t, 0, ?_, fun u hu => ⟨⟨p, fun t => ?_⟩, fun t =>
    h t u hu⟩, funext fun t => by simp, fun t => by simp⟩
  · exact ((continuous_const.sub continuous_fst).smul (hc.comp continuous_snd)).add
      (continuous_fst.smul (hc'.comp continuous_snd))
  · simp only [hp, hp', smul_add, sub_smul, one_smul]
    abel

/-- The curves at the ends of a free homotopy are closed curves. -/
theorem isClosedCurve_of_isFreelyHomotopic (h : IsFreelyHomotopic γ γ') :
    IsClosedCurve γ ∧ IsClosedCurve γ' := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  have hcurve : ∀ u ∈ Icc (0 : ℝ) 1, IsClosedCurve (F u) := fun u hu =>
    ⟨hF.comp (continuous_const.prodMk continuous_id), hc u hu⟩
  refine ⟨h0 ▸ hcurve 0 (left_mem_Icc.2 zero_le_one), ?_⟩
  have := isClosedCurve_add (hcurve 1 (right_mem_Icc.2 zero_le_one)) (-p)
  simp only [h1, latticePoint_neg, add_neg_cancel_right] at this
  exact this

/-- Free homotopy is symmetric. -/
theorem isFreelyHomotopic_symm (h : IsFreelyHomotopic γ γ') : IsFreelyHomotopic γ' γ := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  refine ⟨fun u t => F (1 - u) t + latticePoint (-p), -p, ?_, fun u hu => ?_, funext fun t => ?_,
    fun t => ?_⟩
  · exact (hF.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).add
      continuous_const
  · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact (isClosedCurve_add
      ⟨hF.comp (continuous_const.prodMk continuous_id), hc _ hu'⟩ (-p)).2
  · simp [h1, latticePoint_neg]
  · simp [h0]

/-- Free homotopy is transitive. -/
theorem isFreelyHomotopic_trans (h : IsFreelyHomotopic γ γ') (h' : IsFreelyHomotopic γ' γ'') :
    IsFreelyHomotopic γ γ'' := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  obtain ⟨G, q, hG, hd, g0, g1⟩ := h'
  let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hcl : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let K : ℝ → ℝ → ℝ × ℝ := fun u t =>
    F (cl (2 * u)) t + (G (cl (2 * u - 1)) t + latticePoint p - F 1 t)
  have hleft : ∀ u, u ≤ 1 / 2 → ∀ t, K u t = F (cl (2 * u)) t := fun u hu t => by
    have : cl (2 * u - 1) = 0 := by simp only [cl]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [K, this, g0, h1]
  have hright : ∀ u, 1 / 2 ≤ u → ∀ t, K u t = G (cl (2 * u - 1)) t + latticePoint p :=
    fun u hu t => by
    have : cl (2 * u) = 1 := by simp only [cl]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [K, this]
  refine ⟨K, p + q, ?_, fun u _ => ?_, funext fun t => ?_, fun t => ?_⟩
  · have hcont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    exact (hF.comp (((hcont.comp (continuous_const.mul continuous_fst))).prodMk continuous_snd)).add
      (((hG.comp ((hcont.comp ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk
        continuous_snd)).add continuous_const).sub
        (hF.comp (continuous_const.prodMk continuous_snd)))
  · rcases le_total u (1 / 2) with hu | hu
    · rw [funext (hleft u hu)]
      exact hc _ (hcl _)
    · rw [funext (hright u hu)]
      exact (isClosedCurve_add
        ⟨hG.comp (continuous_const.prodMk continuous_id), hd _ (hcl _)⟩ p).2
  · rw [hleft 0 (by norm_num), show cl (2 * 0) = 0 by simp [cl], h0]
  · rw [hright 1 (by norm_num), show cl (2 * 1 - 1) = 1 by simp [cl]; norm_num, g1,
      latticePoint_add]
    abel

/-- A curve moved by a lattice vector is freely homotopic to it. -/
theorem isFreelyHomotopic_add (h : IsClosedCurve γ) (q : ℤ × ℤ) :
    IsFreelyHomotopic γ fun t => γ t + latticePoint q :=
  ⟨fun _ => γ, -q, h.1.comp continuous_snd, fun _ _ => h.2, rfl,
    fun t => by simp [latticePoint_neg]⟩

/-- A change of parameter that commutes with the period gives a freely homotopic curve. -/
theorem isFreelyHomotopic_comp (h : IsClosedCurve γ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hper : ∀ t, φ (t + 1) = φ t + 1) : IsFreelyHomotopic γ fun t => γ (φ t) := by
  obtain ⟨p, hp⟩ := h.2.1
  refine ⟨fun u t => γ ((1 - u) * t + u * φ t), 0, ?_, fun u _ => ⟨⟨p, fun t => ?_⟩, fun t q =>
    h.2.2 _ q⟩, funext fun t => by simp, fun t => by simp⟩
  · exact h.1.comp (((continuous_const.sub continuous_fst).mul continuous_snd).add
      (continuous_fst.mul (hφ.comp continuous_snd)))
  · simp only [hper]
    rw [← hp]
    congr 1
    ring

/-- A curve with a shifted parameter is freely homotopic to it. -/
theorem isFreelyHomotopic_comp_add (h : IsClosedCurve γ) (s : ℝ) :
    IsFreelyHomotopic γ fun t => γ (t + s) :=
  isFreelyHomotopic_comp h (continuous_id.add continuous_const) fun t => by ring

/-- The curve run backwards is a closed curve. -/
theorem isClosedCurve_reverse (h : IsClosedCurve γ) : IsClosedCurve fun t => γ (-t) := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  refine ⟨hc.comp continuous_neg, ⟨-p, fun t => ?_⟩, fun t => ha (-t)⟩
  have := hp (-(t + 1))
  rw [show -(t + 1) + 1 = -t by ring] at this
  simp only [this, latticePoint_neg, add_neg_cancel_right]

/-- Free homotopy is preserved when both curves are run backwards. -/
theorem isFreelyHomotopic_reverse (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => γ (-t)) fun t => γ' (-t) := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  refine ⟨fun u t => F u (-t), p, hF.comp (continuous_fst.prodMk continuous_snd.neg), fun u hu =>
    (isClosedCurve_reverse ⟨hF.comp (continuous_const.prodMk continuous_id), hc u hu⟩).2,
    funext fun t => by simp [h0], fun t => h1 (-t)⟩

/-- The curve run `n` times round is a closed curve. -/
theorem isClosedCurve_comp_mul (h : IsClosedCurve γ) (n : ℕ) :
    IsClosedCurve fun t => γ (n * t) := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  refine ⟨hc.comp (continuous_const.mul continuous_id), ⟨(n : ℤ) • p, fun t => ?_⟩, fun t => ha _⟩
  simp only [mul_add, mul_one, latticePoint_zsmul]
  exact_mod_cast apply_add_intCast hp (n * t) n

/-- Free homotopy is preserved when both curves are run `n` times round. -/
theorem isFreelyHomotopic_comp_mul (h : IsFreelyHomotopic γ γ') (n : ℕ) :
    IsFreelyHomotopic (fun t => γ (n * t)) fun t => γ' (n * t) := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  exact ⟨fun u t => F u (n * t), p,
    hF.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)), fun u hu =>
    (isClosedCurve_comp_mul ⟨hF.comp (continuous_const.prodMk continuous_id), hc u hu⟩ n).2,
    funext fun t => by simp [h0], fun t => h1 (n * t)⟩

end BorderedFloer.PuncturedTorus
