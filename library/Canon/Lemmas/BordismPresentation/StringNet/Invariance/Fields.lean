import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscMove
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tame piecewise-linear displacements of the plane

A tame function on the plane is Lipschitz and at each point equal to one of finitely many affine
functions with the same constant. Tame functions are closed under maxima and minima, so they can
be clamped. A small tame displacement that vanishes off the open square is a piecewise-linear
orientation-preserving homeomorphism of the plane fixed there.

## Main definitions

* `BordismPresentation.StringNets.IsTameFun`: a tame function.
* `BordismPresentation.StringNets.IsPlaneAut`: a piecewise-linear homeomorphism of the plane,
  orientation preserving and fixed off the open square.
-/

namespace BordismPresentation.StringNets

open Set
open _root_.BordismPresentation.StringNet
open scoped NNReal

/-- A function on the plane that is Lipschitz with constant `K` and at each point equal to one of
finitely many affine functions with that constant. -/
def IsTameFun (K : ℝ≥0) (f : ℂ → ℝ) : Prop :=
  LipschitzWith K f ∧
    ∃ A : Finset (ℂ →ᵃ[ℝ] ℝ), (∀ a ∈ A, LipschitzWith K a) ∧ ∀ x, ∃ a ∈ A, f x = a x

variable {K K' : ℝ≥0} {f g : ℂ → ℝ}

theorem IsTameFun.of_affine {a : ℂ →ᵃ[ℝ] ℝ} (h : ∀ x, f x = a x) (ha : LipschitzWith K a) :
    IsTameFun K f :=
  ⟨(funext h : f = a) ▸ ha, {a}, by simp [ha], fun x => ⟨a, by simp, h x⟩⟩

theorem IsTameFun.const (c : ℝ) : IsTameFun K (fun _ => c) :=
  .of_affine (a := AffineMap.const ℝ ℂ c) (fun _ => rfl) (LipschitzWith.const' c)

theorem isTameFun_re : IsTameFun 1 Complex.re :=
  .of_affine (a := Complex.reLm.toAffineMap) (fun _ => rfl)
    (LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (x - y))

theorem isTameFun_im : IsTameFun 1 Complex.im :=
  .of_affine (a := Complex.imLm.toAffineMap) (fun _ => rfl)
    (LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_im_le_norm (x - y))

theorem IsTameFun.continuous (hf : IsTameFun K f) : Continuous f :=
  hf.1.continuous

theorem IsTameFun.max (hf : IsTameFun K f) (hg : IsTameFun K g) :
    IsTameFun K fun x => max (f x) (g x) := by
  classical
  obtain ⟨hlf, A, hA, hfs⟩ := hf
  obtain ⟨hlg, B, hB, hgs⟩ := hg
  refine ⟨by simpa using hlf.max hlg, A ∪ B, fun a ha => ?_, fun x => ?_⟩
  · rcases Finset.mem_union.1 ha with h | h
    exacts [hA a h, hB a h]
  · obtain ⟨a, ha, ea⟩ := hfs x
    obtain ⟨b, hb, eb⟩ := hgs x
    rcases max_choice (f x) (g x) with h | h
    exacts [⟨a, Finset.mem_union_left _ ha, h.trans ea⟩,
      ⟨b, Finset.mem_union_right _ hb, h.trans eb⟩]

theorem IsTameFun.neg (hf : IsTameFun K f) : IsTameFun K fun x => -f x := by
  classical
  obtain ⟨hl, A, hA, hs⟩ := hf
  refine ⟨hl.neg, A.image fun a => -a, fun a ha => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact (hA b hb).neg
  · obtain ⟨a, ha, ea⟩ := hs x
    exact ⟨-a, Finset.mem_image_of_mem _ ha, by simp [ea]⟩

theorem IsTameFun.min (hf : IsTameFun K f) (hg : IsTameFun K g) :
    IsTameFun K fun x => min (f x) (g x) := by
  simpa [max_neg_neg] using (hf.neg.max hg.neg).neg

theorem IsTameFun.add (hf : IsTameFun K f) (hg : IsTameFun K' g) :
    IsTameFun (K + K') fun x => f x + g x := by
  classical
  obtain ⟨hlf, A, hA, hfs⟩ := hf
  obtain ⟨hlg, B, hB, hgs⟩ := hg
  refine ⟨hlf.add hlg, Finset.image₂ (fun a b => a + b) A B, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hc
    exact (hA a ha).add (hB b hb)
  · obtain ⟨a, ha, ea⟩ := hfs x
    obtain ⟨b, hb, eb⟩ := hgs x
    exact ⟨a + b, Finset.mem_image₂_of_mem ha hb, by simp [ea, eb]⟩

theorem IsTameFun.add_const (hf : IsTameFun K f) (c : ℝ) : IsTameFun K fun x => f x + c := by
  simpa using hf.add (IsTameFun.const (K := 0) c)

theorem IsTameFun.const_add (hf : IsTameFun K f) (c : ℝ) : IsTameFun K fun x => c + f x := by
  simpa [add_comm c] using hf.add_const c

theorem IsTameFun.const_mul (hf : IsTameFun K f) {c : ℝ} (hc : |c| * K ≤ K') :
    IsTameFun K' fun x => c * f x := by
  classical
  obtain ⟨hl, A, hA, hs⟩ := hf
  have key : ∀ p : ℂ → ℝ, LipschitzWith K p → LipschitzWith K' fun x => c * p x := fun p hp =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      refine (mul_le_mul_of_nonneg_left (hp.dist_le_mul x y) (abs_nonneg c)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc dist_nonneg
  refine ⟨key f hl, A.image fun a => c • a, fun a ha => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact key b (hA b hb)
  · obtain ⟨a, ha, ea⟩ := hs x
    exact ⟨c • a, Finset.mem_image_of_mem _ ha, by simp [ea]⟩

/-- A real number clamped between `-T` and `T`. -/
def clampTo (T t : ℝ) : ℝ :=
  max (min t T) (-T)

theorem clampTo_zero_left (t : ℝ) : clampTo 0 t = 0 := by
  simp [clampTo]

theorem clampTo_of_abs_le {T t : ℝ} (h : |t| ≤ T) : clampTo T t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [clampTo, h1, h2]

theorem abs_clampTo_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : |clampTo T t| ≤ T :=
  abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

theorem abs_clampTo_le_abs {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : |clampTo T t| ≤ |t| := by
  rcases le_total |t| T with h | h
  · rw [clampTo_of_abs_le h]
  · exact (abs_clampTo_le hT t).trans h

theorem IsTameFun.clamp (hf : IsTameFun K f) (hg : IsTameFun K g) :
    IsTameFun K fun x => clampTo (g x) (f x) :=
  (hf.min hg).max hg.neg

/-- The distance of a point to the frontier of the square, zero outside it. -/
noncomputable def rimDist (x : ℂ) : ℝ :=
  max 0 (min (min x.re (1 - x.re)) (min x.im (1 - x.im)))

theorem isTameFun_rimDist : IsTameFun 1 rimDist :=
  (IsTameFun.const 0).max
    ((isTameFun_re.min (by simpa [sub_eq_add_neg, add_comm] using isTameFun_re.neg.const_add 1)).min
      (isTameFun_im.min (by simpa [sub_eq_add_neg, add_comm] using isTameFun_im.neg.const_add 1)))

theorem rimDist_nonneg (x : ℂ) : 0 ≤ rimDist x :=
  le_max_left _ _

theorem rimDist_pos_iff {x : ℂ} : 0 < rimDist x ↔ x ∈ openUnitSquare := by
  simp [rimDist, openUnitSquare, Complex.mem_reProdIm, and_assoc]

theorem rimDist_eq_zero_of_notMem {x : ℂ} (hx : x ∉ openUnitSquare) : rimDist x = 0 :=
  le_antisymm (not_lt.1 (mt rimDist_pos_iff.1 hx)) (rimDist_nonneg x)

theorem le_rimDist_of_mem {x : ℂ} {η : ℝ}
    (h : x.re ∈ Icc η (1 - η) ∧ x.im ∈ Icc η (1 - η)) : η ≤ rimDist x :=
  le_max_of_le_right (le_min (le_min h.1.1 (by linarith [h.1.2]))
    (le_min h.2.1 (by linarith [h.2.2])))

theorem rimDist_le_of_pos {x : ℂ} (hx : x ∈ openUnitSquare) :
    rimDist x ≤ x.re ∧ rimDist x ≤ 1 - x.re ∧ rimDist x ≤ x.im ∧ rimDist x ≤ 1 - x.im := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  simp only [rimDist]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine max_le (by linarith) ?_
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- The larger of the two coordinate distances of two points. -/
def boxDist (a x : ℂ) : ℝ :=
  max |x.re - a.re| |x.im - a.im|

theorem isTameFun_boxDist (a : ℂ) : IsTameFun 1 (boxDist a) := by
  have h1 : IsTameFun 1 fun x : ℂ => |x.re - a.re| := by
    simpa [abs_eq_max_neg, sub_eq_add_neg] using
      (isTameFun_re.add_const (-a.re)).max (isTameFun_re.add_const (-a.re)).neg
  have h2 : IsTameFun 1 fun x : ℂ => |x.im - a.im| := by
    simpa [abs_eq_max_neg, sub_eq_add_neg] using
      (isTameFun_im.add_const (-a.im)).max (isTameFun_im.add_const (-a.im)).neg
  exact h1.max h2

theorem boxDist_nonneg (a x : ℂ) : 0 ≤ boxDist a x :=
  le_max_of_le_left (abs_nonneg _)

theorem boxDist_comm (a x : ℂ) : boxDist a x = boxDist x a := by
  simp [boxDist, abs_sub_comm]

theorem boxDist_triangle (a b x : ℂ) : boxDist a x ≤ boxDist a b + boxDist b x :=
  max_le ((abs_sub_le x.re b.re a.re).trans (by
      rw [add_comm]; exact add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_le x.im b.im a.im).trans (by
      rw [add_comm]; exact add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem boxDist_le_dist (a x : ℂ) : boxDist a x ≤ dist x a := by
  rw [Complex.dist_eq]
  exact max_le (by simpa using Complex.abs_re_le_norm (x - a))
    (by simpa using Complex.abs_im_le_norm (x - a))

theorem dist_le_two_mul_boxDist (a x : ℂ) : dist x a ≤ 2 * boxDist a x := by
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := le_max_left |x.re - a.re| |x.im - a.im|
  have h2 := le_max_right |x.re - a.re| |x.im - a.im|
  simp only [Complex.sub_re, Complex.sub_im, boxDist]
  linarith

/-- The point `x` moved by `f x` horizontally and `g x` vertically. -/
def disp (f g : ℂ → ℝ) (x : ℂ) : ℂ :=
  ⟨x.re + f x, x.im + g x⟩

theorem dist_disp_self (f g : ℂ → ℝ) (x : ℂ) : boxDist x (disp f g x) = max |f x| |g x| := by
  simp [boxDist, disp]

/-- A homeomorphism of the plane that is fixed off the open square and at each point equal to one
of finitely many affine maps of positive determinant. -/
structure IsPlaneAut (F : ℂ ≃ₜ ℂ) : Prop where
  fixed : ∀ x, x ∉ openUnitSquare → F x = x
  selection : ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ),
    (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧ ∀ x, ∃ a ∈ A, F x = a x

theorem IsPlaneAut.refl : IsPlaneAut (Homeomorph.refl ℂ) :=
  ⟨fun _ _ => rfl, {AffineMap.id ℝ ℂ}, by simp, fun x => ⟨_, Finset.mem_singleton_self _, rfl⟩⟩

theorem IsPlaneAut.trans {F G : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) (hG : IsPlaneAut G) :
    IsPlaneAut (F.trans G) := by
  classical
  obtain ⟨A, hA, hAs⟩ := hF.selection
  obtain ⟨B, hB, hBs⟩ := hG.selection
  refine ⟨fun x hx => by simp [hF.fixed x hx, hG.fixed x hx],
    Finset.image₂ (fun a b => b.comp a) A B, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hc
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos (hB b hb) (hA a ha)
  · obtain ⟨a, ha, ea⟩ := hAs x
    obtain ⟨b, hb, eb⟩ := hBs (F x)
    exact ⟨b.comp a, Finset.mem_image₂_of_mem ha hb, by simp [eb, ← ea]⟩

theorem IsPlaneAut.symm {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) : IsPlaneAut F.symm := by
  classical
  obtain ⟨A, hA, hAs⟩ := hF.selection
  choose! b hbz hb using fun a (ha : a ∈ A) => exists_affine_inverse (hA a ha)
  refine ⟨fun x hx => ?_, A.image b, fun c hc => ?_, fun x => ?_⟩
  · conv_lhs => rw [← hF.fixed x hx]
    exact F.symm_apply_apply x
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact hb a ha
  · obtain ⟨a, ha, ea⟩ := hAs (F.symm x)
    rw [F.apply_symm_apply] at ea
    refine ⟨b a, Finset.mem_image_of_mem b ha, ?_⟩
    conv_rhs => rw [ea]
    exact (hbz a ha _).symm

theorem IsPlaneAut.isSquareMove {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) : IsSquareMove F :=
  ⟨hF.fixed, fun _ _ =>
    let ⟨A, hA, hs⟩ := hF.selection
    ⟨1, one_pos, A, hA, fun w _ => hs w⟩⟩

theorem IsPlaneAut.mapsTo_unitSquare {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) :
    MapsTo F unitSquare unitSquare :=
  (hF.isSquareMove.mapsTo F.injective).2

theorem det_one_add_pos {a b : ℂ →ᵃ[ℝ] ℝ} (ha : LipschitzWith (1 / 4) a)
    (hb : LipschitzWith (1 / 4) b) :
    0 < LinearMap.det (LinearMap.id + a.linear.smulRight (1 : ℂ) +
      b.linear.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) := by
  refine det_id_add_pos (c := 1 / 2) (by norm_num) fun v => ?_
  have key : ∀ c : ℂ →ᵃ[ℝ] ℝ, LipschitzWith (1 / 4) c → |c.linear v| ≤ 1 / 4 * ‖v‖ :=
    fun c hc => by
      have := hc.dist_le_mul v 0
      rwa [dist_zero_right, Real.dist_eq, ← vsub_eq_sub, ← c.linearMap_vsub, vsub_eq_sub,
        sub_zero, show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by simp] at this
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := key a ha
  have h2 := key b hb
  simp
  linarith

/-- A small tame displacement that vanishes off the open square is a plane automorphism. -/
theorem exists_isPlaneAut_disp (hf : IsTameFun (1 / 4) f) (hg : IsTameFun (1 / 4) g)
    (hf0 : ∀ x, x ∉ openUnitSquare → f x = 0) (hg0 : ∀ x, x ∉ openUnitSquare → g x = 0) :
    ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ (∀ x, F x = disp f g x) ∧
      ∀ x y, dist x y ≤ 2 * dist (F x) (F y) ∧ dist (F x) (F y) ≤ 2 * dist x y := by
  classical
  set d : ℂ → ℂ := fun x => ⟨f x, g x⟩
  have hdd : ∀ x, disp f g x = x + d x := fun x => rfl
  have hd : ∀ x y, dist (d x) (d y) ≤ 1 / 2 * dist x y := fun x y => by
    have h1 := hf.1.dist_le_mul x y
    have h2 := hg.1.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1 h2
    rw [Complex.dist_eq (d x)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    change |f x - f y| + |g x - g y| ≤ _
    linarith
  have hbound : ∀ x y, dist x y ≤ 2 * dist (disp f g x) (disp f g y) ∧
      dist (disp f g x) (disp f g y) ≤ 2 * dist x y := fun x y => by
    have h := hd x y
    simp only [hdd, dist_eq_norm] at h ⊢
    have h1 := norm_sub_norm_le (x - y) (-(d x - d y))
    have h2 := norm_add_le (x - y) (d x - d y)
    rw [norm_neg] at h1
    rw [show x + d x - (y + d y) = x - y - -(d x - d y) by ring]
    rw [show x - y - -(d x - d y) = x - y + (d x - d y) by ring] at h1 ⊢
    have := norm_nonneg (x - y)
    constructor <;> linarith
  have hsurj : Function.Surjective (disp f g) := fun y => by
    have hc : ContractingWith (1 / 2) fun x => y - d x :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => by
        simpa [dist_eq_norm, norm_sub_rev] using hd x x'⟩
    refine ⟨hc.fixedPoint _, ?_⟩
    have := hc.fixedPoint_isFixedPt
    conv_lhs => rw [hdd]
    linear_combination -this.eq
  have hinj : Function.Injective (disp f g) := fun x y h => by
    have := (hbound x y).1
    rw [h, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  let e := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hc1 : Continuous (disp f g) :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by simpa using (hbound x y).2).continuous
  have hc2 : Continuous e.symm :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
      have h := (hbound (e.symm x) (e.symm y)).1
      change _ ≤ 2 * dist (e (e.symm x)) (e (e.symm y)) at h
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      simpa using h).continuous
  let F : ℂ ≃ₜ ℂ := ⟨e, hc1, hc2⟩
  refine ⟨F, ⟨fun x hx => ?_, ?_⟩, fun x => rfl, hbound⟩
  · show disp f g x = x
    simp [disp, hf0 x hx, hg0 x hx]
  · obtain ⟨-, A, hA, hAs⟩ := hf
    obtain ⟨-, B, hB, hBs⟩ := hg
    let mk : (ℂ →ᵃ[ℝ] ℝ) → (ℂ →ᵃ[ℝ] ℝ) → (ℂ →ᵃ[ℝ] ℂ) := fun a b =>
      AffineMap.id ℝ ℂ + ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight (1 : ℂ)).toAffineMap.comp a +
        ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight Complex.I).toAffineMap.comp b
    refine ⟨Finset.image₂ mk A B, fun c hc => ?_, fun x => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hc
      have e : (mk a b).linear = LinearMap.id + a.linear.smulRight (1 : ℂ) +
          b.linear.smulRight Complex.I := by
        ext; simp [mk]
      rw [e]
      exact det_one_add_pos (hA a ha) (hB b hb)
    · obtain ⟨a, ha, ea⟩ := hAs x
      obtain ⟨b, hb, eb⟩ := hBs x
      refine ⟨mk a b, Finset.mem_image₂_of_mem ha hb, ?_⟩
      show disp f g x = _
      apply Complex.ext <;> simp [mk, disp, ea, eb]

end BordismPresentation.StringNets
