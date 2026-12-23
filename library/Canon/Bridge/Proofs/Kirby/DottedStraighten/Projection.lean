/-
Spanning discs in space of round circles of the sphere over points of the second coordinate.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Caps
import Canon.Lemmas.Manifold.MovePoints
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# Moving dots and projecting caps

A diffeomorphism of the plane, the identity near the unit circle, moves distinct points of the
unit disc to `e / 2` for distinct units `e` with positive real part.  The caps of these units,
carried back, avoid the pole and project to spanning discs in space.

## Main definitions and results

* `Kirby.Straightening.rayUnit`, `Kirby.Straightening.exists_moveDots`
* `Kirby.Straightening.proj`, `Kirby.Straightening.isSpanningDiscs_proj_cap`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Kirby.Straightening

/-- Distinct units of the right half plane, one for each natural number. -/
def rayUnit (i : ℕ) : ℂ := (‖(⟨1, i⟩ : ℂ)‖⁻¹ : ℝ) • (⟨1, i⟩ : ℂ)

/-- The vector `1 + i k` is not zero. -/
theorem norm_ray_pos (i : ℕ) : 0 < ‖(⟨1, i⟩ : ℂ)‖ :=
  norm_pos_iff.2 fun h => by simpa using congrArg Complex.re h

/-- The units have length one. -/
theorem norm_rayUnit (i : ℕ) : ‖rayUnit i‖ = 1 := by
  rw [rayUnit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ray_pos i).ne']

/-- The units lie in the right half plane. -/
theorem rayUnit_re_pos (i : ℕ) : 0 < (rayUnit i).re := by
  simpa [rayUnit] using norm_ray_pos i

/-- Two units on one line are equal. -/
theorem rayUnit_smul_inj {i j : ℕ} {s t : ℝ} (hs : s ≠ 0)
    (h : s • rayUnit i = t • rayUnit j) : i = j := by
  have hi : (rayUnit i).im = i * (rayUnit i).re := by simp [rayUnit, mul_comm]
  have hj : (rayUnit j).im = j * (rayUnit j).re := by simp [rayUnit, mul_comm]
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hi, hj] at h1 h2
  have h3 : (s * (rayUnit i).re) * ((i : ℝ) - j) = 0 := by linear_combination h2 - (j : ℝ) * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (mul_ne_zero hs (rayUnit_re_pos i).ne')
  · exact_mod_cast sub_eq_zero.1 h4

/-- A diffeomorphism of the plane, fixed near the circle, moves dots to `e / 2` and keeps a finite
set of other points away from the origin. -/
theorem exists_moveDots {N : ℕ} {S : Finset (Fin N)} {c : Fin N → ℂ} (hinj : InjOn c ↑S)
    (hc : ∀ i ∈ S, ‖c i‖ < 1) {P : Finset ℂ} (hP : ∀ w ∈ P, ∀ i ∈ S, w ≠ c i) :
    ∃ (φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (a : ℝ), a < 1 ∧ (∀ w, a < ‖w‖ → φ w = w) ∧
      (∀ i ∈ S, φ (c i) = (1 / 2 : ℝ) • rayUnit i) ∧ ∀ w ∈ P, φ w ≠ 0 := by
  classical
  set P' := P.filter fun w => ‖w‖ < 1 with hP'
  obtain ⟨a, ⟨⟨ha, haP⟩, ha2⟩, ha1⟩ :
      ∃ a, (((∀ i ∈ S, ‖c i‖ < a) ∧ ∀ w ∈ P', ‖w‖ < a) ∧ 1 / 2 < a) ∧ a < 1 := by
    refine ((Eventually.and (Eventually.and (Eventually.and ?_ ?_) ?_) self_mem_nhdsWithin) :
      ∀ᶠ a in 𝓝[<] (1 : ℝ), _).exists
    · rw [Finset.eventually_all]
      exact fun i hi => (eventually_gt_nhds (hc i hi)).filter_mono nhdsWithin_le_nhds
    · rw [Finset.eventually_all]
      exact fun w hw => (eventually_gt_nhds (Finset.mem_filter.1 hw).2).filter_mono
        nhdsWithin_le_nhds
    · exact (eventually_gt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  let x : S ⊕ P' → ℂ := Sum.elim (fun i => c i) fun w => w
  let idx : S ⊕ P' → ℕ := Sum.elim (fun i => (i : Fin N)) fun w => N + P'.equivFin w
  have hx : Function.Injective x := by
    rintro (⟨i, hi⟩ | ⟨v, hv⟩) (⟨j, hj⟩ | ⟨w, hw⟩) h <;>
      simp only [x, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (hinj hi hj h))
    · exact (hP w (Finset.mem_filter.1 hw).1 i hi h.symm).elim
    · exact (hP v (Finset.mem_filter.1 hv).1 j hj h).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hidx : Function.Injective idx := by
    rintro (⟨i, hi⟩ | v) (⟨j, hj⟩ | w) h <;> simp only [idx, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Fin.val_injective h))
    · omega
    · omega
    · exact congrArg Sum.inr (P'.equivFin.injective (Fin.val_injective (by omega)))
  obtain ⟨φ, hφ, hfix, -, -⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓘(ℝ, ℂ)) (E := ℂ)
      (by rw [Complex.finrank_real_complex]; norm_num) (W := ball (0 : ℂ) a) isOpen_ball
      (convex_ball 0 a).isPreconnected (fun x _ => BoundarylessManifold.isInteriorPoint)
      (x := x) (y := fun j => (1 / 2 : ℝ) • rayUnit (idx j)) hx
      (fun i j h => hidx (rayUnit_smul_inj (by norm_num) h))
      (by rintro (i | w)
          · exact mem_ball_zero_iff.2 (ha i i.2)
          · exact mem_ball_zero_iff.2 (haP w w.2))
      fun j => by
        simp only [mem_ball_zero_iff, norm_smul, norm_rayUnit]
        norm_num
        linarith
  refine ⟨φ, a, ha1, fun w hw => hfix w (by simpa using hw.le),
    fun i hi => hφ (Sum.inl ⟨i, hi⟩), fun w hw => ?_⟩
  rcases lt_or_ge ‖w‖ 1 with h | h
  · rw [show φ w = _ from hφ (Sum.inr ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩)]
    exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by rw [norm_rayUnit]; norm_num))
  · rw [hfix w (by simp only [mem_ball_zero_iff, not_lt]; linarith)]
    exact norm_ne_zero_iff.1 (by linarith)

/-- A plane map that fixes the outside of a disc and is injective keeps the open unit disc. -/
theorem norm_lt_one_of_fixed {φ : ℂ → ℂ} (hφ : Function.Injective φ) {a : ℝ} (ha : a < 1)
    (hid : ∀ w, a < ‖w‖ → φ w = w) {w : ℂ} (hw : ‖w‖ < 1) : ‖φ w‖ < 1 := by
  by_contra h
  have h1 := hid (φ w) (ha.trans_le (not_lt.1 h))
  rw [hφ h1] at h
  exact h hw

/-- Stereographic projection from the pole `(0, 0, 0, 1)` as a map of 4-space. -/
def proj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 / (1 - x 3), x 1 / (1 - x 3), x 2 / (1 - x 3)]

/-- It extends the projection of the sphere. -/
theorem proj_coe (q : Canon.SphereThree) : proj q.1 = Canon.ofSphereThree q := rfl

/-- Projection and its inverse on a point of the sphere other than the pole. -/
theorem toSphereThree_proj {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (h3 : x 3 ≠ 1) :
    (Canon.toSphereThree (proj x)).1 = x := by
  have hq : (⟨x, mem_sphere_zero_iff_norm.2 hx⟩ : Canon.SphereThree) ≠
      Canon.SphereThree.northPole := fun h => h3 ((Canon.SphereThree.eq_northPole_iff _).1 h)
  exact congrArg Subtype.val (Canon.toSphereThree_ofSphereThree hq)

/-- Projection is smooth off the hyperplane `x₃ = 1`. -/
theorem contDiffAt_proj {x : EuclideanSpace ℝ (Fin 4)} (h3 : x 3 ≠ 1) :
    ContDiffAt ℝ ∞ proj x := by
  refine contDiffAt_piLp' 2 fun i => ?_
  have hd : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 3) x :=
    contDiffAt_const.sub (contDiff_piLp_apply 2).contDiffAt
  have hn : 1 - x 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  fin_cases i <;> exact (contDiff_piLp_apply 2).contDiffAt.div hd hn

/-- The inverse projection is smooth into 4-space. -/
theorem contDiff_toSphereThree :
    ContDiff ℝ ∞ fun y => (Canon.toSphereThree y).1 := by
  refine contDiff_piLp' 2 fun i => ?_
  have hs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => Canon.sqLength y :=
    (((contDiff_piLp_apply 2).pow 2).add ((contDiff_piLp_apply 2).pow 2)).add
      ((contDiff_piLp_apply 2).pow 2)
  have hd : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => Canon.sqLength y + 1 :=
    hs.add contDiff_const
  have hn : ∀ y, Canon.sqLength y + 1 ≠ 0 := fun y => (Canon.sqLength_add_one_pos y).ne'
  fin_cases i <;>
    first
      | exact (contDiff_const.mul (contDiff_piLp_apply 2)).div hd hn
      | exact (hs.sub contDiff_const).div hd hn

variable {φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {a : ℝ}

/-- The map over `φ` has the map over its inverse as inverse. -/
theorem fibreMap_symm_apply (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    (p : EuclideanSpace ℝ (Fin 4)) : fibreMap φ.symm (fibreMap φ p) = p :=
  fibreMap_fibreMap (φ.symm_apply_apply _) (norm_lt_one_of_fixed φ.injective ha hid)
    fun h => hid _ (ha.trans_le h)

/-- The inverse diffeomorphism fixes what `φ` fixes. -/
theorem symm_fixed (hid : ∀ w, a < ‖w‖ → φ w = w) (w : ℂ) (hw : a < ‖w‖) : φ.symm w = w := by
  conv_lhs => rw [← hid w hw]
  exact φ.symm_apply_apply w

/-- The pulled back caps lie in the sphere away from the pole. -/
theorem norm_symm_cap {e : ℂ} (he : ‖e‖ = 1) (her : 0 < e.re) (ha : a < 1)
    (hid : ∀ w, a < ‖w‖ → φ w = w) (u : ℂ) :
    ‖fibreMap φ.symm (cap e u)‖ = 1 ∧ fibreMap φ.symm (cap e u) 3 ≠ 1 := by
  have hid' := symm_fixed hid
  have hn : ‖fibreMap φ.symm (cap e u)‖ = 1 :=
    norm_fibreMap_eq_one (norm_lt_one_of_fixed φ.symm.injective ha hid')
      (fun h => hid' _ (ha.trans_le h)) (norm_cap he u)
  refine ⟨hn, fun h3 => ?_⟩
  set x := fibreMap φ.symm (cap e u) with hx
  have hw : secondCoord x = Complex.I := by
    have h : ‖x‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
    simp only [Real.norm_eq_abs, sq_abs, h3] at h
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    apply Complex.ext <;> simp [secondCoord, h2, h3]
  have hI : a < ‖Complex.I‖ := by simpa using ha
  have hc : secondCoord (cap e u) = Complex.I := by
    have h := congrArg φ hw
    rw [hx, secondCoord_fibreMap, φ.apply_symm_apply, hid _ hI] at h
    exact h
  have h1 := congrArg Complex.re hc
  have h2 := congrArg Complex.im hc
  simp only [cap, secondCoord_join, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_eq_zero, her.ne', or_false] at h1 h2
  rw [h1, zero_mul] at h2
  exact zero_ne_one h2

/-- **The projected caps are spanning discs** of a link whose marked components are the circles
`w = c i` of the sphere. -/
theorem isSpanningDiscs_proj_cap {L : Canon.Link} {S : Finset (Fin L.numComponents)}
    {c : Fin L.numComponents → ℂ}
    (hcurve : ∀ i ∈ S, range (L.curve i) =
      {y | secondCoord (Canon.toSphereThree y).1 = c i})
    (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    (hφ : ∀ i ∈ S, φ (c i) = (1 / 2 : ℝ) • rayUnit i) :
    L.IsSpanningDiscs S fun i u => proj (fibreMap φ.symm (cap (rayUnit i) u)) := by
  have hid' := symm_fixed hid
  have hF' : ContDiff ℝ ∞ (fibreMap φ.symm) := contDiff_fibreMap ha φ.symm.contMDiff.contDiff
    (fun _ => norm_lt_one_of_fixed φ.symm.injective ha hid') hid'
  have hF : ContDiff ℝ ∞ (fibreMap φ) := contDiff_fibreMap ha φ.contMDiff.contDiff
    (fun _ => norm_lt_one_of_fixed φ.injective ha hid) hid
  have hcap : ∀ (i : Fin L.numComponents) u,
      fibreMap φ (Canon.toSphereThree (proj (fibreMap φ.symm (cap (rayUnit i) u)))).1 =
        cap (rayUnit i) u := fun i u => by
    obtain ⟨h1, h3⟩ := norm_symm_cap (φ := φ) (norm_rayUnit i) (rayUnit_re_pos i) ha hid u
    rw [toSphereThree_proj h1 h3]
    exact fibreMap_fibreMap (φ.apply_symm_apply _)
      (norm_lt_one_of_fixed φ.symm.injective ha hid') fun h => hid' _ (ha.trans_le h)
  have hsm : ∀ i : Fin L.numComponents, ContDiff ℝ ∞
      fun u => proj (fibreMap φ.symm (cap (rayUnit i) u)) := fun i =>
    contDiff_iff_contDiffAt.2 fun u =>
      ContDiffAt.comp (g := proj) (f := fun u => fibreMap φ.symm (cap (rayUnit i) u)) u
        (contDiffAt_proj
          (norm_symm_cap (φ := φ) (norm_rayUnit i) (rayUnit_re_pos i) ha hid u).2)
        (hF'.comp (contDiff_cap _)).contDiffAt
  refine ⟨fun i _ => hsm i, fun i _ u _ => ?_, fun i hi => ?_,
    fun i _ j _ z hz w hw h => ?_⟩
  · have hd : DifferentiableAt ℝ (capInv (rayUnit i) ∘ fun y =>
        fibreMap φ (Canon.toSphereThree y).1) (proj (fibreMap φ.symm (cap (rayUnit i) u))) := by
      refine DifferentiableAt.comp _ ?_
        (((hF.comp contDiff_toSphereThree).differentiable (by simp)) _)
      rw [hcap]
      exact differentiableAt_capInv (norm_rayUnit i) u
    have h := (hd.hasFDerivAt.comp u ((hsm i).differentiable (by simp) u).hasFDerivAt)
      |>.congr_of_eventuallyEq (f₁ := fun v : ℂ => v) (Eventually.of_forall fun v => by
        simp only [Function.comp_apply, hcap, capInv_cap (norm_rayUnit i)])
    have heq := h.unique (hasFDerivAt_id u)
    exact Function.LeftInverse.injective (g := fderiv ℝ (capInv (rayUnit i) ∘ fun y =>
      fibreMap φ (Canon.toSphereThree y).1) _) fun v => by
        simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T v) heq
  · rw [hcurve i hi]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h := congrArg secondCoord (hcap i u)
      rw [secondCoord_fibreMap,
        ((image_cap_sphere (norm_rayUnit i)).le (mem_image_of_mem _ hu)).2, ← hφ i hi] at h
      exact φ.injective h
    · intro (hy : secondCoord _ = c i)
      have hn : ‖(Canon.toSphereThree y).1‖ = 1 :=
        mem_sphere_zero_iff_norm.1 (Canon.toSphereThree y).2
      obtain ⟨u, hu, hu'⟩ := (image_cap_sphere (norm_rayUnit i)).ge
        ⟨norm_fibreMap_eq_one (Φ := φ) (norm_lt_one_of_fixed φ.injective ha hid)
          (fun h => hid _ (ha.trans_le h)) hn, by rw [secondCoord_fibreMap, hy, hφ i hi]⟩
      refine ⟨u, hu, ?_⟩
      simp only
      rw [hu', fibreMap_symm_apply ha hid, proj_coe, Canon.ofSphereThree_toSphereThree]
  · have h' := congrArg (fun y => fibreMap φ (Canon.toSphereThree y).1) h
    simp only [hcap] at h'
    obtain ⟨-, s, hs, hs'⟩ :=
      (image_cap_closedBall (norm_rayUnit i)).le (mem_image_of_mem _ hz)
    obtain ⟨-, t, -, ht⟩ :=
      (image_cap_closedBall (norm_rayUnit j)).le (mem_image_of_mem _ hw)
    have hij : i = j := Fin.val_injective
      (rayUnit_smul_inj (by linarith) (hs'.symm.trans (h' ▸ ht)))
    subst hij
    exact ⟨rfl, by rw [← capInv_cap (norm_rayUnit i) z, h', capInv_cap (norm_rayUnit i)]⟩

end Kirby.Straightening

end
