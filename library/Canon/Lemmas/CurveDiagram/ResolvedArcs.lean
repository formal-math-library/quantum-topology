/-
The two resolutions of the crossed arcs in the plane.
-/
import Canon.Skein.Diagram.Curve
import Canon.Lemmas.CurveDiagram.TurnProfile
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The two resolutions of the crossed arcs

In the plane `ℂ` with the four marks `1`, `-1`, `i`, `-i`, the two diameters of the unit disc
cross at the centre.  A resolution of the crossing joins the four ends in pairs by two disjoint
arcs: the mark `1` to the mark `u` and the mark `-1` to the mark `-u`, for `u = i` or `u = -i`.
With the profile `ρ` of a smooth turn the first arc is `t ↦ ρ(-t) + ρ(t) u` for `-2 ≤ t ≤ 2`: it
leaves `1` along the real axis, turns inside the square with the half side `ρ(1)` and arrives at
`u` along the imaginary axis.  The second arc is the first one reflected in the centre.

## Main definitions and results

* `CurveDiagram.resolvedPoint`: the point `ρ(-t) + ρ(t) u`.
* `CurveDiagram.resolvedArcs`: the curve diagram of the two arcs.
* `CurveDiagram.cross_resolvedArcs`: the two arcs have no double point.
* `CurveDiagram.support_resolvedArcs`: the set that the two arcs cover.
-/

open Set Complex
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### The profile -/

/-- The profile takes no negative value. -/
theorem turnProfile_nonneg (t : ℝ) : 0 ≤ turnProfile t := by
  rcases le_or_gt t (-1) with h | h
  · exact (turnProfile_of_le h).ge
  · exact (turnProfile_pos h).le

/-- The profile stays below `1` before the parameter `2`. -/
theorem turnProfile_lt_one {t : ℝ} (h : t < 2) : turnProfile t < 1 := by
  rcases le_or_gt t (-1) with h' | h'
  · rw [turnProfile_of_le h']
    exact one_pos
  · rw [← turnProfile_two]
    exact strictMonoOn_turnProfile h'.le (by norm_num) h

/-- The profile is at most `1` up to the parameter `2`. -/
theorem turnProfile_le_one {t : ℝ} (h : t ≤ 2) : turnProfile t ≤ 1 := by
  rcases h.lt_or_eq with h | rfl
  · exact (turnProfile_lt_one h).le
  · exact turnProfile_two.le

/-- The profile vanishes exactly up to the parameter `-1`. -/
theorem turnProfile_eq_zero_iff {t : ℝ} : turnProfile t = 0 ↔ t ≤ -1 :=
  ⟨fun h => not_lt.1 fun h' => (turnProfile_pos h').ne' h, turnProfile_of_le⟩

/-- At every parameter one of the two coordinates of the turn is positive. -/
theorem turnProfile_neg_add_pos (t : ℝ) : 0 < turnProfile (-t) + turnProfile t := by
  rcases le_or_gt t 0 with h | h
  · exact add_pos_of_pos_of_nonneg (turnProfile_pos (by linarith)) (turnProfile_nonneg t)
  · exact add_pos_of_nonneg_of_pos (turnProfile_nonneg _) (turnProfile_pos (by linarith))

/-- The two coordinates of the turn determine the parameter. -/
theorem eq_of_turnProfile_eq {t t' : ℝ} (h₁ : turnProfile (-t) = turnProfile (-t'))
    (h₂ : turnProfile t = turnProfile t') : t = t' := by
  have key : ∀ {s s' : ℝ}, s < s' → turnProfile (-s) = turnProfile (-s') →
      turnProfile s = turnProfile s' → False := by
    intro s s' hlt e₁ e₂
    rcases le_or_gt s' 1 with h | h
    · exact (strictMonoOn_turnProfile (show (-1 : ℝ) ≤ -s' by linarith)
        (show (-1 : ℝ) ≤ -s by linarith) (neg_lt_neg hlt)).ne e₁.symm
    · rcases le_or_gt s (-1) with h' | h'
      · rw [turnProfile_of_le h'] at e₂
        exact (turnProfile_pos (by linarith)).ne e₂
      · exact (strictMonoOn_turnProfile h'.le (show (-1 : ℝ) ≤ s' by linarith) hlt).ne e₂
  rcases lt_trichotomy t t' with h | h | h
  · exact (key h h₁ h₂).elim
  · exact h
  · exact (key h h₁.symm h₂.symm).elim

/-- The profile is differentiable. -/
theorem hasDerivAt_deriv_turnProfile (t : ℝ) : HasDerivAt turnProfile (deriv turnProfile t) t :=
  (contDiff_turnProfile.differentiable (by simp) t).hasDerivAt

/-! ### The points of a resolution -/

/-- The point `ρ(-t) + ρ(t) u` of the turn from the mark `1` to the mark `u`. -/
noncomputable def resolvedPoint (u : ℂ) (t : ℝ) : ℂ := turnProfile (-t) + turnProfile t * u

/-- The real part of a point of the turn. -/
theorem resolvedPoint_re {u : ℂ} (hu : u = I ∨ u = -I) (t : ℝ) :
    (resolvedPoint u t).re = turnProfile (-t) := by
  rcases hu with rfl | rfl <;> simp [resolvedPoint]

/-- The imaginary part of a point of the turn. -/
theorem resolvedPoint_im {u : ℂ} (hu : u = I ∨ u = -I) (t : ℝ) :
    (resolvedPoint u t).im = turnProfile t * u.im := by
  rcases hu with rfl | rfl <;> simp [resolvedPoint]

/-- The directions `i` and `-i` have a non-zero imaginary part. -/
theorem im_ne_zero_of_eq {u : ℂ} (hu : u = I ∨ u = -I) : u.im ≠ 0 := by
  rcases hu with rfl | rfl <;> simp

/-- The turn starts at the mark `1`. -/
theorem resolvedPoint_neg_two (u : ℂ) : resolvedPoint u (-2) = 1 := by
  simp [resolvedPoint, turnProfile_two, turnProfile_of_le]

/-- The turn ends at the mark `u`. -/
theorem resolvedPoint_two (u : ℂ) : resolvedPoint u 2 = u := by
  have h : turnProfile (-2) = 0 := turnProfile_of_le (by norm_num)
  simp [resolvedPoint, turnProfile_two, h]

/-- On the first stretch the turn runs along the real axis. -/
theorem resolvedPoint_of_le (u : ℂ) {t : ℝ} (h : t ≤ -1) :
    resolvedPoint u t = turnProfile (-t) := by
  simp [resolvedPoint, turnProfile_of_le h]

/-- On the last stretch the turn runs along the axis of `u`. -/
theorem resolvedPoint_of_ge (u : ℂ) {t : ℝ} (h : 1 ≤ t) :
    resolvedPoint u t = turnProfile t * u := by
  have h' : turnProfile (-t) = 0 := turnProfile_of_le (by linarith)
  simp [resolvedPoint, h']

/-- The turn passes through no point twice. -/
theorem resolvedPoint_injective {u : ℂ} (hu : u = I ∨ u = -I) :
    Function.Injective (resolvedPoint u) := by
  intro t t' h
  have hre := congrArg re h
  have him := congrArg im h
  rw [resolvedPoint_re hu, resolvedPoint_re hu] at hre
  rw [resolvedPoint_im hu, resolvedPoint_im hu] at him
  exact eq_of_turnProfile_eq hre (mul_right_cancel₀ (im_ne_zero_of_eq hu) him)

/-- The turn and its reflection in the centre are disjoint. -/
theorem resolvedPoint_ne_neg {u : ℂ} (hu : u = I ∨ u = -I) (t t' : ℝ) :
    resolvedPoint u t ≠ -resolvedPoint u t' := by
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  rw [neg_re, resolvedPoint_re hu, resolvedPoint_re hu] at hre
  rw [neg_im, resolvedPoint_im hu, resolvedPoint_im hu, ← neg_mul] at him
  have him' := mul_right_cancel₀ (im_ne_zero_of_eq hu) him
  have h1 := turnProfile_nonneg (-t)
  have h2 := turnProfile_nonneg (-t')
  have h3 := turnProfile_nonneg t
  have h4 := turnProfile_nonneg t'
  have h5 := turnProfile_neg_add_pos t
  linarith

/-- The turn misses the centre. -/
theorem resolvedPoint_ne_zero {u : ℂ} (hu : u = I ∨ u = -I) (t : ℝ) : resolvedPoint u t ≠ 0 := by
  intro h
  have h' := resolvedPoint_ne_neg hu t t
  rw [h, neg_zero] at h'
  exact h' rfl

/-- Between its ends the turn meets none of the four marks. -/
theorem resolvedPoint_notMem {u : ℂ} (hu : u = I ∨ u = -I) {t : ℝ} (h₁ : -2 < t) (h₂ : t < 2)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    ε * resolvedPoint u t ∉ (({1, -1, I, -I} : Finset ℂ) : Set ℂ) := by
  have hre := resolvedPoint_re hu t
  have him := resolvedPoint_im hu t
  have h1 := turnProfile_nonneg (-t)
  have h2 := turnProfile_nonneg t
  have h3 : turnProfile (-t) < 1 := turnProfile_lt_one (by linarith)
  have h4 : turnProfile t < 1 := turnProfile_lt_one h₂
  have h5 := turnProfile_neg_add_pos t
  have key : ∀ z : ℂ, z = 1 ∨ z = -1 ∨ z = I ∨ z = -I →
      (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨ (z.re = 0 ∧ z.im = 1) ∨
        (z.re = 0 ∧ z.im = -1) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp
  intro hmem
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hmem
  have hk := key _ hmem
  rcases hu with rfl | rfl <;> rcases hε with rfl | rfl <;>
    simp only [one_mul, neg_mul, neg_re, neg_im, hre, him, I_im, neg_im, mul_one, mul_neg] at hk <;>
    rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- The turn is smooth. -/
theorem contDiff_resolvedPoint (u : ℂ) : ContDiff ℝ ∞ (resolvedPoint u) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => ((turnProfile (-t) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_turnProfile.comp contDiff_neg)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => ((turnProfile t : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp contDiff_turnProfile
  exact h1.add (h2.mul contDiff_const)

/-- The velocity of the turn. -/
theorem hasDerivAt_resolvedPoint (u : ℂ) (t : ℝ) :
    HasDerivAt (resolvedPoint u)
      (((-deriv turnProfile (-t) : ℝ) : ℂ) + ((deriv turnProfile t : ℝ) : ℂ) * u) t := by
  have h1 : HasDerivAt (fun t : ℝ => turnProfile (-t)) (-deriv turnProfile (-t)) t := by
    have h := (hasDerivAt_deriv_turnProfile (-t)).comp t (hasDerivAt_neg t)
    rw [mul_neg_one] at h
    exact h
  exact h1.ofReal_comp.add ((hasDerivAt_deriv_turnProfile t).ofReal_comp.mul_const u)

/-- The velocity of the turn does not vanish. -/
theorem deriv_resolvedPoint_ne_zero {u : ℂ} (hu : u = I ∨ u = -I) (t : ℝ) :
    ((-deriv turnProfile (-t) : ℝ) : ℂ) + ((deriv turnProfile t : ℝ) : ℂ) * u ≠ 0 := by
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  have hu' := im_ne_zero_of_eq hu
  have e1 : deriv turnProfile (-t) = 0 := by
    rcases hu with rfl | rfl <;> simpa using hre
  have e2 : deriv turnProfile t = 0 := by
    rcases hu with rfl | rfl <;> simpa using him
  rcases le_or_gt t 0 with h' | h'
  · exact (deriv_turnProfile_pos (show (-1 : ℝ) < -t by linarith)).ne' e1
  · exact (deriv_turnProfile_pos (show (-1 : ℝ) < t by linarith)).ne' e2

/-! ### The two arcs -/

/-- The two arcs of a resolution of the crossed arcs: the arc `j` is
`s ↦ (-1)^j (ρ(2 - 4s) + ρ(4s - 2) u)`. -/
noncomputable def resolvedPath (u : ℂ) (c : Fin 2 ⊕ Fin 0) (s : ℝ) : ℂ :=
  c.elim (fun j : Fin 2 => (-1 : ℂ) ^ (j : ℕ) * resolvedPoint u (4 * s - 2)) Fin.elim0

/-- The arc `j` of a resolution. -/
theorem resolvedPath_inl (u : ℂ) (j : Fin 2) (s : ℝ) :
    resolvedPath u (.inl j) s = (-1 : ℂ) ^ (j : ℕ) * resolvedPoint u (4 * s - 2) := rfl

/-- The sign of the arc `j`. -/
theorem neg_one_pow_eq (j : Fin 2) : (-1 : ℂ) ^ (j : ℕ) = 1 ∨ (-1 : ℂ) ^ (j : ℕ) = -1 := by
  fin_cases j <;> simp

/-- Two parameters of the two arcs with one image are equal. -/
theorem resolvedPath_injective {u : ℂ} (hu : u = I ∨ u = -I) {a b : (Fin 2 ⊕ Fin 0) × ℝ}
    (h : resolvedPath u a.1 a.2 = resolvedPath u b.1 b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a
  swap
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  swap
  · exact j.elim0
  simp only [resolvedPath_inl] at h
  have key : ∀ s t : ℝ, resolvedPoint u (4 * s - 2) = resolvedPoint u (4 * t - 2) → s = t := by
    intro s t e
    have := resolvedPoint_injective hu e
    linarith
  fin_cases i <;> fin_cases j <;> simp at h
  · rw [key s t h]
  · exact absurd h (resolvedPoint_ne_neg hu _ _)
  · exact absurd h.symm (resolvedPoint_ne_neg hu _ _)
  · rw [key s t h]

/-- The two arcs are smooth. -/
theorem contDiff_resolvedPath (u : ℂ) (c : Fin 2 ⊕ Fin 0) : ContDiff ℝ ∞ (resolvedPath u c) := by
  rcases c with j | j
  · have h : ContDiff ℝ ∞ fun s : ℝ => resolvedPoint u (4 * s - 2) :=
      (contDiff_resolvedPoint u).comp (by fun_prop)
    exact contDiff_const.mul h
  · exact j.elim0

/-- The velocity of the arc `j`. -/
theorem hasDerivAt_resolvedPath (u : ℂ) (j : Fin 2) (s : ℝ) :
    HasDerivAt (resolvedPath u (.inl j))
      ((-1 : ℂ) ^ (j : ℕ) * ((4 : ℝ) • (((-deriv turnProfile (-(4 * s - 2)) : ℝ) : ℂ) +
        ((deriv turnProfile (4 * s - 2) : ℝ) : ℂ) * u))) s := by
  have h : HasDerivAt (fun s : ℝ => 4 * s - 2) 4 s := by
    simpa using ((hasDerivAt_id s).const_mul 4).sub_const 2
  exact ((hasDerivAt_resolvedPoint u (4 * s - 2)).scomp s h).const_mul _

/-- The velocity of the arc `j`, as a manifold map. -/
theorem mfderiv_resolvedPath (u : ℂ) (j : Fin 2) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (resolvedPath u (.inl j)) s (1 : ℝ) =
      (-1 : ℂ) ^ (j : ℕ) * ((4 : ℝ) • (((-deriv turnProfile (-(4 * s - 2)) : ℝ) : ℂ) +
        ((deriv turnProfile (4 * s - 2) : ℝ) : ℂ) * u)) := by
  rw [mfderiv_eq_fderiv, (hasDerivAt_resolvedPath u j s).hasFDerivAt.fderiv]
  exact one_smul ℝ _

/-- The set that the two arcs cover. -/
theorem iUnion_resolvedPath_image (u : ℂ) :
    (⋃ c : Fin 2 ⊕ Fin 0, resolvedPath u c '' dom c) =
      {z | ∃ t ∈ Icc (-2 : ℝ) 2, z = resolvedPoint u t ∨ z = -resolvedPoint u t} := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := mem_iUnion.1 hz
    rcases c with j | j
    swap
    · exact j.elim0
    obtain ⟨s, hs, rfl⟩ := hc
    have hs0 : (0 : ℝ) ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    refine ⟨4 * s - 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [resolvedPath_inl]
    rcases neg_one_pow_eq j with e | e <;> rw [e]
    · exact Or.inl (one_mul _)
    · exact Or.inr (neg_one_mul _)
  · rintro ⟨t, ht, rfl | rfl⟩
    · refine mem_iUnion.2 ⟨.inl 0, (t + 2) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [resolvedPath_inl, show 4 * ((t + 2) / 4) - 2 = t by ring]
      simp
    · refine mem_iUnion.2 ⟨.inl 1, (t + 2) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [resolvedPath_inl, show 4 * ((t + 2) / 4) - 2 = t by ring]
      simp

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The resolution of the crossed arcs in the direction `u = i` or `u = -i`: two disjoint arcs
in the plane `ℂ` with the marks `1`, `-1`, `i`, `-i`, one from `1` to `u` and one from `-1` to
`-u`. -/
noncomputable def resolvedArcs (u : ℂ) (hu : u = I ∨ u = -I) :
    CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1, -1, I, -I} : Finset ℂ) where
  nA := 2
  nL := 0
  path := resolvedPath u
  contMDiffOn c := (contDiff_resolvedPath u c).contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with j | j
    swap
    · exact j.elim0
    intro h
    have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (resolvedPath u (.inl j)) s :=
      (contDiff_resolvedPath u (.inl j)).contMDiff.mdifferentiableAt (by simp)
    have h1 := mfderiv_resolvedPath u j s
    rw [← mfderivWithin_eq_mfderiv hud hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (resolvedPath u (.inl j)) (Icc 0 1) s = 0 at h
    rw [h] at h1
    have hne : (-1 : ℂ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero hne (smul_ne_zero (by norm_num) (deriv_resolvedPoint_ne_zero hu _)) h1.symm
  periodic j := j.elim0
  end_mem j := by
    have h0 : resolvedPath u (.inl j) 0 = (-1 : ℂ) ^ (j : ℕ) := by
      rw [resolvedPath_inl, show (4 * (0 : ℝ) - 2) = -2 by norm_num, resolvedPoint_neg_two,
        mul_one]
    have h1 : resolvedPath u (.inl j) 1 = (-1 : ℂ) ^ (j : ℕ) * u := by
      rw [resolvedPath_inl, show (4 * (1 : ℝ) - 2) = 2 by norm_num, resolvedPoint_two]
    rw [h0, h1]
    rcases hu with rfl | rfl <;> fin_cases j <;> simp
  notMem c s hs := by
    rcases c with j | j
    swap
    · exact j.elim0
    have h0 : (0 : ℝ) < s := hs.1
    have h1 : s < 1 := hs.2
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    exact resolvedPoint_notMem hu (by linarith) (by linarith) _ (neg_one_pow_eq j)
  simple a b d _ _ _ hab _ := Or.inl (resolvedPath_injective hu hab)
  transverse a b _ _ hne hab := absurd (resolvedPath_injective hu hab) hne
  doublePoints_finite := finite_empty.subset fun x ⟨a, b, hne, _, _, hxa, hxb⟩ =>
    hne (resolvedPath_injective hu (hxa.trans hxb.symm))

/-- The two arcs of a resolution have no double point. -/
theorem cross_resolvedArcs (u : ℂ) (hu : u = I ∨ u = -I) : (resolvedArcs u hu).cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, hne, _, _, hxa, hxb⟩ =>
    hne (resolvedPath_injective hu (hxa.trans hxb.symm))

/-- The set that the two arcs of a resolution cover: the turn from `1` to `u` and its reflection
in the centre. -/
theorem support_resolvedArcs (u : ℂ) (hu : u = I ∨ u = -I) :
    (resolvedArcs u hu).support =
      {z | ∃ t ∈ Icc (-2 : ℝ) 2, z = resolvedPoint u t ∨ z = -resolvedPoint u t} :=
  iUnion_resolvedPath_image u

end CurveDiagram
