/-
The map of the box model of a node is an embedding into the chart domain.
-/
import Canon.Bridge.Proofs.Clasper.Model.Node

/-!
# The node model embeds into the chart domain

The map of the box model of a node into its star chart is smooth, injective on a neighbourhood
of the model, has derivatives of positive determinant there and takes its values in the chart
domain.  On the far part of the first arm it is triangular, with the coordinate along the arm an
affine function.

## Main results

* `Clasper.ModelBridge.injOn_nodeStages`, `posDerivAt_nodeStages`, `contDiff_nodeStages`
* `Clasper.ModelBridge.injOn_nodeMap`, `nodeMap_mem`, `nodeMap_arm`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (nodeTurn)
open Canon.ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)

/-! ### The compression -/

theorem narrow_eq_of_le {x y : ℝ} (h : x ≤ 21 / 20) : narrow x y = y := by
  simp [narrow, step_eq_zero (by norm_num : (21 / 20 : ℝ) < 213 / 200) h]

theorem compress_eq_self {q : V} (h : along q ≤ 21 / 20) : compress q = q := by
  ext i; fin_cases i <;> simp [compress, nodeU_eq_self (by linarith : along q ≤ 213 / 200),
    narrow_eq_of_le h]

theorem along_compress (q : V) : along (compress q) = nodeU (along q) := by
  simp [along, compress]; ring

theorem across_compress (q : V) : across (compress q) = narrow (along q) (across q) := by
  simp [across, compress]; ring

theorem sum_compress (q : V) :
    compress q 0 + compress q 1 + compress q 2 = q 0 + q 1 + q 2 := by
  simp [compress]; ring

/-- Three coordinates are determined by their sum and the two plane coordinates. -/
theorem eq_of_plane_coords {p q : V} (hs : p 0 + p 1 + p 2 = q 0 + q 1 + q 2)
    (ha : along p = along q) (hb : across p = across q) : p = q := by
  simp only [along, across] at ha hb
  ext i
  fin_cases i <;> dsimp <;> linarith

theorem exists_hasDerivAt_narrow (x y : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (narrow x) d y := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := (8 : ℝ) / 5) (B := 17 / 10) (by norm_num)
    (by norm_num) y
  have h0 : 0 ≤ step (21 / 20) (213 / 200) x := step_nonneg
  have h1 : step (21 / 20) (213 / 200) x ≤ 1 := step_le_one
  refine ⟨(1 - step (21 / 20) (213 / 200) x) * 1 + step (21 / 20) (213 / 200) x * d, ?_,
    ((hasDerivAt_id y).const_mul _).add (h.const_mul _)⟩
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) d) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) d) h0, lt_min one_pos hd]

theorem abs_narrow_lt {x y : ℝ} (h : |y| < 207 / 100) : |narrow x y| < 207 / 100 := by
  have hc := (clamp_props (b := (8 : ℝ) / 5) (B := 17 / 10) (by norm_num) (by norm_num) y).2
  have h0 : 0 ≤ step (21 / 20) (213 / 200) x := step_nonneg
  have h1 : step (21 / 20) (213 / 200) x ≤ 1 := step_le_one
  rw [abs_lt] at h hc ⊢
  simp only [narrow]
  constructor <;> nlinarith

theorem injective_compress : Injective compress := by
  intro p q h
  have ha : along p = along q := strictMono_nodeU.injective <| by
    rw [← along_compress, ← along_compress, h]
  refine eq_of_plane_coords (by rw [← sum_compress p, ← sum_compress q, h]) ha ?_
  have hb : narrow (along q) (across p) = narrow (along q) (across q) := by
    rw [← across_compress q, ← h, across_compress p, ha]
  exact (strictMono_of_exists_hasDerivAt (exists_hasDerivAt_narrow _)).injective hb

/-- Far out along one slot and not far across it, a point is not far out along another slot. -/
theorem along_turn_le {q : V} (ha : 26 / 25 < along q) (hb : |across q| < 207 / 100) {k : Fin 3}
    (hk : k ≠ 0) : along (nodeTurn (-k) q) < 26 / 25 := by
  rw [abs_lt] at hb
  simp only [along, across] at ha hb ⊢
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  all_goals
    simp [nodeTurn, show (2 : Fin 3) + 2 = 1 from rfl]
    linarith

/-- The slots along which a balanced point is far out are one at most. -/
theorem IsBalanced.eq {p : V} (hp : IsBalanced p) {j k : Fin 3}
    (hj : 26 / 25 < along (nodeTurn (-j) p)) (hk : 26 / 25 < along (nodeTurn (-k) p)) : j = k := by
  by_contra h
  have := along_turn_le hj (hp j hj) (sub_ne_zero.2 (Ne.symm h))
  rw [← nodeTurn_add, show -(k - j) + -j = -k by abel] at this
  linarith

theorem injOn_patch_compress : InjOn (patch compress) {p | IsBalanced p} := by
  refine injOn_patch (Z := {q | 21 / 20 < along q})
    (T := {q | 21 / 20 < along q ∧ |across q| < 207 / 100})
    (fun q hq => compress_eq_self (not_lt.1 hq)) injective_compress.injOn
    (fun p hp k hk => ⟨hk, hp k (by linarith [mem_ofPred.1 hk])⟩) ?_ ?_ ?_
  · rintro q ⟨hq, -⟩
    show 21 / 20 < along (compress q)
    rw [along_compress]
    have := strictMono_nodeU hq
    rwa [nodeU_eq_self (by norm_num)] at this
  · exact fun p hp j k hj hk => hp.eq (by linarith [mem_ofPred.1 hj])
        (by linarith [mem_ofPred.1 hk])
  · rintro p hp j k (hj : 21 / 20 < along _) (hk : 21 / 20 < along _)
    by_contra h
    rw [patch_eq_turn (p := p) j fun i hi => compress_eq_self (not_lt.1 fun hlt =>
      hi (hp.eq (by linarith) (by linarith))), ← nodeTurn_add,
      show -k + j = -(k - j) by abel] at hk
    have h1 : 26 / 25 < along (compress (nodeTurn (-j) p)) := by
      rw [along_compress]
      have := strictMono_nodeU hj
      rw [nodeU_eq_self (by norm_num : (21 : ℝ) / 20 ≤ 213 / 200)] at this
      linarith
    have h2 : |across (compress (nodeTurn (-j) p))| < 207 / 100 := by
      rw [across_compress]; exact abs_narrow_lt (hp j (by linarith))
    linarith [along_turn_le h1 h2 (sub_ne_zero.2 (Ne.symm h))]

/-- The node stages are injective on the neighbourhood of the model. -/
theorem injOn_nodeStages : InjOn nodeStages nodeNhd := by
  intro p hp q hq h
  have h1 := injOn_patch_compress (isBalanced_patch_armShear (isSpread_stretchAll hp))
    (isBalanced_patch_armShear (isSpread_stretchAll hq)) h
  have h2 := injOn_patch_armShear (isSpread_stretchAll hp) (isSpread_stretchAll hq) h1
  ext i
  have := congrArg (fun r : V => r i) h2
  fin_cases i <;> exact strictMono_stretch.injective (by simpa [stretchAll] using this)

theorem starOf_injective : Injective starOf := by
  intro p q h
  simp only [starOf, Prod.mk.injEq, Complex.ext_iff] at h
  exact eq_of_plane_coords (by linarith [h.1]) (mul_left_cancel₀ reach_pos.ne' h.2.1)
    (mul_left_cancel₀ (by norm_num [breadth]) h.2.2)

theorem injOn_nodeMap : InjOn nodeMap nodeNhd := fun _ hp _ hq h =>
  injOn_nodeStages hp hq (starOf_injective h)

/-! ### Smoothness and orientation -/

theorem contDiff_along : ContDiff ℝ ∞ along :=
  (contDiff_coord 0).sub (((contDiff_coord 1).add (contDiff_coord 2)).div_const _)

theorem contDiff_across : ContDiff ℝ ∞ across := (contDiff_coord 1).sub (contDiff_coord 2)

theorem contDiff_narrow : ContDiff ℝ ∞ fun x : ℝ × ℝ => narrow x.1 x.2 :=
  ((contDiff_const.sub (contDiff_step.comp contDiff_fst)).mul contDiff_snd).add
    ((contDiff_step.comp contDiff_fst).mul (contDiff_clamp.comp contDiff_snd))

theorem contDiff_stretchAll : ContDiff ℝ ∞ stretchAll := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simpa [stretchAll, Function.comp_def] using contDiff_stretch.comp
      (contDiff_coord _)

theorem contDiff_armShear : ContDiff ℝ ∞ armShear := by
  have hr : ContDiff ℝ ∞ fun p : V => ramp (p 0) := contDiff_step.comp (contDiff_coord 0)
  have hB := (contDiff_coord 1).add (hr.mul (contDiff_coord 2))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [armShear]
  · simpa using (contDiff_coord 0).add
      (hr.mul (((hB.add (contDiff_coord 2)).div_const 2).add contDiff_const))
  · simpa using hB
  · simpa using contDiff_coord 2

theorem contDiff_compress : ContDiff ℝ ∞ compress := by
  have hdu : ContDiff ℝ ∞ fun p : V => nodeU (along p) - along p :=
    (contDiff_nodeU.comp contDiff_along).sub contDiff_along
  have hdv : ContDiff ℝ ∞ fun p : V => narrow (along p) (across p) - across p :=
    (contDiff_narrow.comp (contDiff_along.prodMk contDiff_across)).sub contDiff_across
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [compress]
  · simpa using (contDiff_coord 0).add (contDiff_const.mul hdu)
  · simpa using ((contDiff_coord 1).sub (contDiff_const.mul hdu)).add (hdv.div_const 2)
  · simpa using ((contDiff_coord 2).sub (contDiff_const.mul hdu)).sub (hdv.div_const 2)

theorem contDiff_nodeStages : ContDiff ℝ ∞ nodeStages :=
  (contDiff_patch contDiff_compress).comp
    ((contDiff_patch contDiff_armShear).comp contDiff_stretchAll)

theorem contDiff_nodeMap : ContDiff ℝ ∞ nodeMap :=
  ((((contDiff_coord 0).add (contDiff_coord 1)).add (contDiff_coord 2)).div_const _ |>.prodMk
    (Canon.UnknotTube.contDiff_mk (contDiff_const.mul contDiff_along)
      (contDiff_const.mul contDiff_across))).comp contDiff_nodeStages

theorem posDerivAt_stretchAll (p : V) : PosDerivAt stretchAll p := by
  refine .of_triangular (contDiff_stretchAll.differentiable (by simp) p) (Equiv.refl _)
    (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> simp [stretchAll] at hij ⊢
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_stretch (p i)
    refine ⟨d, hd, ?_⟩
    have h' : HasDerivAt (fun t : ℝ => stretch (p i + t)) d 0 :=
      HasDerivAt.comp_const_add (p i) 0 (by simpa using h)
    fin_cases i <;> simpa [stretchAll] using h'

theorem posDerivAt_armShear {q : V} (h1 : |q 1| < 101 / 100) (h2 : |q 2| < 101 / 100) :
    PosDerivAt armShear q := by
  set f₁ : V → V := fun p => !₂[p 0, p 1 + ramp (p 0) * p 2, p 2]
  set f₂ : V → V := fun p => !₂[p 0 + ramp (p 0) * ((p 1 + p 2) / 2 + 2), p 1, p 2]
  have hr : ContDiff ℝ ∞ fun p : V => ramp (p 0) := contDiff_step.comp (contDiff_coord 0)
  have e : armShear = f₂ ∘ f₁ := by
    funext p
    ext i
    fin_cases i <;> simp [armShear, f₁, f₂]
  have c₁ : ContDiff ℝ ∞ f₁ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [f₁]
    · simpa using contDiff_coord 0
    · simpa using (contDiff_coord 1).add (hr.mul (contDiff_coord 2))
    · simpa using contDiff_coord 2
  have c₂ : ContDiff ℝ ∞ f₂ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [f₂]
    · simpa using (contDiff_coord 0).add
        (hr.mul ((((contDiff_coord 1).add (contDiff_coord 2)).div_const 2).add contDiff_const))
    · simpa using contDiff_coord 1
    · simpa using contDiff_coord 2
  rw [e]
  refine PosDerivAt.comp ?_ ?_
  · refine .of_triangular (c₂.differentiable (by simp) _) (Equiv.addRight 1)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [f₁, f₂] at hij ⊢
    · fin_cases i
      · obtain ⟨s, hs, hs', -⟩ := exists_hasDerivAt_step (x := q 0)
          (show (21 / 10 : ℝ) < 61 / 10 by norm_num)
        have hm : 0 ≤ (q 1 + ramp (q 0) * q 2 + q 2) / 2 + 2 := by
          have : 0 ≤ ramp (q 0) := step_nonneg
          have : ramp (q 0) ≤ 1 := step_le_one
          rw [abs_lt] at h1 h2
          nlinarith
        have hs0 : HasDerivAt (fun t : ℝ => ramp (q 0 + t)) s 0 :=
          HasDerivAt.comp_const_add (q 0) 0 (by simpa [ramp] using hs')
        refine ⟨1 + s * ((q 1 + ramp (q 0) * q 2 + q 2) / 2 + 2),
          by linarith [mul_nonneg hs hm], ?_⟩
        simpa [f₁, f₂, Pi.add_def] using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).add
          (hs0.mul_const ((q 1 + ramp (q 0) * q 2 + q 2) / 2 + 2))
      all_goals refine ⟨1, one_pos, ?_⟩
      · simpa [f₁, f₂] using (hasDerivAt_id (0 : ℝ)).const_add (q 1 + ramp (q 0) * q 2)
      · simpa [f₁, f₂] using (hasDerivAt_id (0 : ℝ)).const_add (q 2)
  · refine .of_triangular (c₁.differentiable (by simp) _) (Equiv.swap 1 2)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ⟨1, one_pos, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [f₁, Equiv.swap_apply_def] at hij ⊢
    · fin_cases i
      · simpa [f₁] using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      · simpa [f₁] using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).add_const (ramp (q 0) * q 2)
      · simpa [f₁] using (hasDerivAt_id (0 : ℝ)).const_add (q 2)

theorem posDerivAt_compress (q : V) : PosDerivAt compress q := by
  set A : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0 + p 1 + p 2, p 0 - (p 1 + p 2) / 2, p 1 - p 2]
      map_add' := fun p r => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring } with hA
  set B : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0 / 3 + 2 * p 1 / 3, p 0 / 3 - p 1 / 3 + p 2 / 2,
        p 0 / 3 - p 1 / 3 - p 2 / 2]
      map_add' := fun p r => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring } with hB
  set f : V → V := fun p => !₂[p 0, nodeU (p 1), narrow (p 1) (p 2)]
  have hfc : ContDiff ℝ ∞ f := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [f]
    · simpa using contDiff_coord 0
    · simpa [Function.comp_def] using contDiff_nodeU.comp (contDiff_coord 1)
    · simpa [Function.comp_def] using contDiff_narrow.comp
          ((contDiff_coord 1).prodMk (contDiff_coord 2))
  have e : compress = B ∘ f ∘ A := by
    funext p
    ext i
    fin_cases i <;> simp [hA, hB, f, compress, along, across] <;> ring
  have hAd : 0 < LinearMap.det A.toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [hA, LinearMap.toMatrix_apply]
    norm_num
  have hBd : 0 < LinearMap.det B.toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [hB, LinearMap.toMatrix_apply]
    norm_num
  rw [e]
  refine (PosDerivAt.of_linear hBd _).comp (PosDerivAt.comp ?_ (.of_linear hAd q))
  refine .of_triangular (hfc.differentiable (by simp) _) (Equiv.refl _)
    (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  · fin_cases i
    · exact ⟨1, one_pos, by simpa [f] using (hasDerivAt_id (0 : ℝ)).const_add (A q 0)⟩
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_nodeU (A q 1)
      exact ⟨d, hd, by simpa [f] using HasDerivAt.comp_const_add (A q 1) 0 (by simpa using h)⟩
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_narrow (A q 1) (A q 2)
      exact ⟨d, hd, by simpa [f] using HasDerivAt.comp_const_add (A q 2) 0 (by simpa using h)⟩

/-- The node stages have positive Jacobian determinant on the neighbourhood of the model. -/
theorem posDerivAt_nodeStages {p : V} (hp : p ∈ nodeNhd) : PosDerivAt nodeStages p := by
  have hs := isSpread_stretchAll hp
  show PosDerivAt (patch compress ∘ patch armShear ∘ stretchAll) p
  refine PosDerivAt.comp ?_ (PosDerivAt.comp ?_ (posDerivAt_stretchAll p))
  · obtain hb := isBalanced_patch_armShear hs
    set r := patch armShear (stretchAll p)
    have hc : IsClosed {q : V | 21 / 20 ≤ along q} :=
      isClosed_le continuous_const contDiff_along.continuous
    by_cases h : ∃ k, 21 / 20 ≤ along (nodeTurn (-k) r)
    · obtain ⟨k, hk⟩ := h
      exact .patch hc (fun q hq => compress_eq_self (not_le.1 hq).le) k
        (fun j hj hj' => hj (hb.eq (by linarith [show 21 / 20 ≤ along (nodeTurn (-j) r) from hj'])
          (by linarith)))
        (posDerivAt_compress _)
    · exact .patch hc (fun q hq => compress_eq_self (not_le.1 hq).le) 0
        (fun j _ hj => h ⟨j, hj⟩) (posDerivAt_compress _)
  · have hc : IsClosed {q : V | 21 / 10 ≤ q 0} :=
      isClosed_le continuous_const (contDiff_coord 0).continuous
    set r := stretchAll p
    obtain ⟨k, hk⟩ : ∃ k, ∀ j, j ≠ k → r j < 101 / 100 := by
      by_cases h : ∀ i, r i < 101 / 100
      · exact ⟨0, fun j _ => h j⟩
      · obtain ⟨k, hk⟩ := not_forall.1 h
        exact ⟨k, fun j hj => (hs.2 j k hj).resolve_right hk⟩
    refine .patch hc (fun q hq => armShear_eq_self (not_le.1 hq).le) k (fun j hj hj' => ?_) ?_
    · have : 21 / 10 ≤ r j := by simpa [nodeTurn_apply_add] using hj'
      linarith [hk j hj]
    · refine posDerivAt_armShear ?_ ?_ <;> rw [nodeTurn_apply_add, abs_lt]
      · exact ⟨by linarith [hs.1 (1 + k)], hk _ (by simp)⟩
      · exact ⟨by linarith [hs.1 (2 + k)], hk _ (by simp)⟩

/-! ### The values -/

theorem norm_sq_starOf (q : V) :
    ‖(starOf q).2‖ ^ 2 = breadth ^ 2 * (4 / 3 * along q ^ 2 + across q ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [starOf]
  linear_combination along q ^ 2 * reach_sq

theorem abs_patch_armShear_lt {P : V} (hP : IsSpread P) (hu : ∀ i, P i < 71 / 5) (i : Fin 3) :
    |patch armShear P i| < 25 := by
  by_cases h : ∀ i, P i ≤ 21 / 10
  · rw [patch_armShear_eq_self h, abs_lt]
    constructor <;> linarith [hP.1 i, hu i]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [not_le] at hk
    have hs : ∀ j, j ≠ k → -101 / 100 < P j ∧ P j < 101 / 100 := fun j hj =>
      ⟨hP.1 j, (hP.2 j k hj).resolve_right (by linarith)⟩
    have ht0 : 0 ≤ ramp (P k) := step_nonneg
    have ht1 : ramp (P k) ≤ 1 := step_le_one
    rw [patch_armShear_eq hP (k := k) (by linarith), abs_lt]
    have huk := hu k
    obtain ⟨a, a'⟩ := hs (k + 1) (by simp)
    obtain ⟨b, b'⟩ := hs (k + 2) (by simp)
    have hm : 0 ≤ (P (k + 1) + ramp (P k) * P (k + 2) + P (k + 2)) / 2 + 2 ∧
        (P (k + 1) + ramp (P k) * P (k + 2) + P (k + 2)) / 2 + 2 ≤ 4 := by
      constructor <;> nlinarith
    obtain ⟨c, c'⟩ : 0 ≤ ramp (P k) * ((P (k + 1) + ramp (P k) * P (k + 2) + P (k + 2)) / 2 + 2) ∧
        ramp (P k) * ((P (k + 1) + ramp (P k) * P (k + 2) + P (k + 2)) / 2 + 2) ≤ 4 :=
      ⟨mul_nonneg ht0 hm.1, (mul_le_of_le_one_left hm.1 ht1).trans hm.2⟩
    fin_cases k <;> fin_cases i <;>
      simp [nodeTurn, armShear, show (0 : Fin 3) - 1 = 2 from rfl,
        show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at hk huk ht0 ht1 a a' b b' c c' ⊢ <;>
      constructor <;> nlinarith

/-- The node map takes the neighbourhood of the model into the chart domain of a node. -/
theorem nodeMap_mem {p : V} (hp : p ∈ nodeNhd) : nodeMap p ∈ nodeDomain := by
  have hs := isSpread_stretchAll hp
  have hb := isBalanced_patch_armShear hs
  have hu : ∀ i, stretchAll p i < 71 / 5 := fun i => by
    have := strictMono_stretch (hp.1 i)
    rw [stretch_eq_line (x := 61 / 10) (by norm_num)] at this
    fin_cases i <;> simp [stretchAll] at this ⊢ <;> linarith
  have hbd := fun i => abs_lt.1 (abs_patch_armShear_lt hs hu i)
  rw [nodeMap, nodeStages]
  set R := patch armShear (stretchAll p)
  by_cases h : ∃ k, 26 / 25 < along (nodeTurn (-k) R)
  · obtain ⟨k, hk⟩ := h
    set q := nodeTurn (-k) R
    have hq : ∀ i, -25 < q i ∧ q i < 25 := fun i => hbd _
    have ev : patch compress R = nodeTurn k (compress q) :=
      patch_eq_turn k fun j hj => compress_eq_self (not_lt.1 fun hlt =>
        hj (hb.eq (by linarith) hk))
    rw [ev, starOf_nodeTurn]
    have hacr := hb k hk
    have hsum := sum_compress q
    have hh : |(starOf (compress q)).1| < 1 := by
      simp only [starOf, hsum, abs_lt]
      constructor <;> linarith [(hq 0).1, (hq 0).2, (hq 1).1, (hq 1).2, (hq 2).1, (hq 2).2]
    rcases le_or_gt (along q) (213 / 200) with hle | hgt
    · refine .inl ⟨hh, ?_⟩
      show ‖slotDir k * (starOf (compress q)).2‖ < 3
      rw [norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
      have := norm_sq_starOf (compress q)
      rw [along_compress, across_compress, nodeU_eq_self (by linarith : along q ≤ 213 / 200)]
          at this
      have h2 := abs_narrow_lt (x := along q) hacr
      rw [abs_lt] at h2
      rw [breadth] at this
      nlinarith [norm_nonneg (starOf (compress q)).2]
    · refine .inr (mem_iUnion.2 ⟨k, _, ⟨hh, ?_, ?_, ?_⟩, rfl⟩)
      · show 0 < reach * along (compress q)
        rw [along_compress]
        have := strictMono_nodeU hgt
        rw [nodeU_eq_self (by norm_num : (213 : ℝ) / 200 ≤ 213 / 200)] at this
        exact mul_pos reach_pos (by linarith)
      · show reach * along (compress q) < 7 / 2
        rw [along_compress]
        rcases le_or_gt (29 / 20) (along q) with h29 | h29
        · rw [reach_mul_nodeU h29]
          simp only [along]
          linarith [(hq 0).2, (hq 1).1, (hq 2).1]
        · have h2 : nodeU (along q) ≤ 2 := mix_le
            (mix_le (by simpa using by linarith) (by
              linarith [(abs_lt.1 (clamp_props (b := (213 : ℝ) / 200) (B := 43 / 40)
                (by norm_num) (by norm_num) (along q)).2).2]))
            ((div_le_iff₀ reach_pos).2 (by nlinarith [reach_bounds.1]))
          nlinarith [reach_bounds.2, reach_pos]
      · show |breadth * across (compress q)| < 11 / 5
        rw [across_compress, narrow, step_eq_one (by norm_num) hgt.le]
        have hc := (clamp_props (b := (8 : ℝ) / 5) (B := 17 / 10) (by norm_num) (by norm_num)
          (across q)).2
        rw [abs_lt] at hc ⊢
        simp only [breadth]
        constructor <;> linarith
  · rw [not_exists] at h
    have h' : ∀ k, along (nodeTurn (-k) R) ≤ 26 / 25 := fun k => not_lt.1 (h k)
    rw [patch_eq_self fun k => compress_eq_self (by linarith [h' k])]
    refine .inl ⟨?_, ?_⟩
    · simp only [starOf, abs_lt]
      constructor <;> linarith [(hbd 0).1, (hbd 0).2, (hbd 1).1, (hbd 1).2, (hbd 2).1, (hbd 2).2]
    · have := norm_sq_starOf R
      have a0 := h' 0
      have a1 := h' 1
      have a2 := h' 2
      simp [along, nodeTurn, show (2 : Fin 3) + 2 = 1 from rfl] at a0 a1 a2
      simp only [along, across, breadth] at this
      nlinarith [norm_nonneg (starOf R).2, mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
        mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 a0)
            (sub_nonneg.2 a2)]

/-- The node map on the far part of the first arm. -/
theorem nodeMap_arm {p : V} (h0 : 5 / 2 ≤ p 0) (h1 : p 1 < 103 / 50) (h2 : p 2 < 103 / 50) :
    nodeMap p = ((4 + 2 * p 0 + 3 / 2 * squeeze (p 1) + 3 * squeeze (p 2)) / 100,
      ⟨419 / 200 + p 0 / 200, breadth * squeeze (p 1)⟩) := by
  set B := squeeze (p 1)
  set C := squeeze (p 2)
  have hB := abs_lt.1 (abs_squeeze_lt (p 1))
  have hC := abs_lt.1 (abs_squeeze_lt (p 2))
  have hP : stretchAll p = !₂[2 * (1 + p 0), B, C] := by
    simp [stretchAll, stretch_eq_line h0, stretch_eq_squeeze h1.le, stretch_eq_squeeze h2.le, B, C]
  set R : V := !₂[2 * (1 + p 0) + ((B + C + C) / 2 + 2), B + C, C]
  have hR : patch armShear (stretchAll p) = R := by
    rw [patch_eq_turn 0 fun j hj => armShear_eq_self ?_, hP]
    · ext i
      fin_cases i <;> simp [R, armShear, nodeTurn, ramp_eq_one
          (by linarith : 61 / 10 ≤ 2 * (1 + p 0))]
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals
        simp [hP, nodeTurn]
        linarith
  have ha : along R = 2 * p 0 + 4 := by simp [along, R]; ring
  have hc : across R = B := by simp [across, R]
  have hR' : patch compress R = compress R := by
    rw [patch_eq_turn 0 fun j hj => compress_eq_self ?_]
    · simp [nodeTurn]
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals
        simp [along, nodeTurn, R, show (2 : Fin 3) + 2 = 1 from rfl]
        linarith
  have hcl : narrow (2 * p 0 + 4) B = B := by
    rw [narrow, (clamp_props (by norm_num) (by norm_num) B).1 (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  rw [nodeMap, nodeStages, hR, hR']
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [starOf, sum_compress]
    simp [R]
    ring
  · show reach * along (compress R) = _
    rw [along_compress, ha, reach_mul_nodeU (by linarith)]
    ring
  · show breadth * across (compress R) = _
    rw [across_compress, ha, hc, hcl]

end Clasper.ModelBridge
