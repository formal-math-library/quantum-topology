/-
The move of a branch point through a sheet occurs.
-/
import Canon.Lemmas.Checks.Roseman.Branch
import Canon.Lemmas.Checks.Roseman.Ellipsoids

/-!
# The passage of a branch point through a sheet

The sphere `(x, y, x z, z)` has a branch point over `(0, 1, 0)`.  A unit sphere at another height
slides across it.

## Main results

* `Checks.Roseman.isRosemanMove_branchThroughSheet`
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The first coordinate of the moving centre. -/
def side (s : ℝ) : ℝ := 1 / 2 + s / 5

/-- The projections of the two spheres. -/
def sheetMap (s : ℝ) : Fin 2 → E3 → E3 :=
  ![foldMap Prod.fst, ellipsoid ![1, 1, 1] ![side s, 9 / 5, 0]]

/-- The normals of the two projected spheres. -/
def sheetNormal : Fin 2 → E3 → E3 := ![foldNormal Prod.fst (fun _ => 1) (fun _ => 0), id]

/-- The partial derivatives of the first coordinate are one and zero. -/
theorem hasPartials_fst : HasPartials Prod.fst (fun _ => 1) (fun _ => 0) :=
  ⟨contDiff_fst, fun _ => hasFDerivAt_fst.congr_fderiv (by ext <;> simp)⟩

/-- The projections of the two spheres depend smoothly on the time and the point. -/
theorem contDiff_sheetMap (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × E3 => sheetMap p.1 i p.2 := by
  fin_cases i
  · exact (contDiff_foldMap hasPartials_fst).comp contDiff_snd
  · refine contDiff_ellipsoid (v := fun s => ![side s, 9 / 5, 0]) fun k => ?_
    fin_cases k <;> simp [side] <;> fun_prop

/-- The projection of the second sphere is a translation, so its differential is the identity. -/
theorem hasFDerivAt_sheetMap_one (s : ℝ) (x : E3) :
    HasFDerivAt (sheetMap s 1) (ContinuousLinearMap.id ℝ E3) x := by
  have h : DifferentiableAt ℝ (sheetMap s 1) x :=
    ((contDiff_sheetMap 1).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  refine h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine (fderiv_ellipsoid_apply _ _ _ _).trans ?_
  ext k
  fin_cases k <;> simp

/-- The two spheres cross transversely, and the branch point is on the sliding sphere only at the
event. -/
theorem cross₃_sheetNormal_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x z : E3} (hx : ‖x‖ = 1)
    (hz : ‖z‖ = 1) (h : sheetMap s 0 x = sheetMap s 1 z)
    (hy : s ≠ 1 / 2 ∨ sheetMap s 0 x ≠ !₂[0, 1, 0]) :
    cross₃ (sheetNormal 0 x) (sheetNormal 1 z) ≠ 0 := by
  intro hc
  have hx := (norm_eq_one_iff x).1 hx
  have hz := (norm_eq_one_iff z).1 hz
  have h' := fun i => congrArg (fun w : E3 => w i) h
  have e0 : z 0 = x 0 - side s := by
    have := h' 0
    simp [sheetMap, foldMap, ellipsoid] at this
    linarith
  have e1 : z 1 = x 1 - 9 / 5 := by
    have := h' 1
    simp [sheetMap, foldMap, ellipsoid] at this
    linarith
  have e2 : z 2 = x 2 * x 0 := by
    have := h' 2
    simp [sheetMap, foldMap, ellipsoid] at this
    linarith
  have c0 := congrArg (fun w : E3 => w 0) hc
  have c2 := congrArg (fun w : E3 => w 2) hc
  simp [cross₃_apply_zero, cross₃_apply_two, sheetNormal, foldNormal, e0, e1, e2] at c0 c2
  rw [e0, e1, e2] at hz
  have hp : 1 / 2 ≤ side s ∧ side s ≤ 7 / 10 := by
    simp only [side]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by
    have h3 : x 2 * (9 / 5 - x 1 * (1 - x 0 ^ 2)) = 0 := by linear_combination c0
    refine (mul_eq_zero.1 h3).resolve_right fun h4 => ?_
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [h2] at hx hz c2
  have h3 : x 0 * (side s * x 1 - 9 / 5 * x 0) = 0 := by linear_combination c2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [h4] at hx hz
    have h5 : x 1 = 1 := by
      have : (x 1 - 1) * (x 1 + 1) = 0 := by linear_combination hx
      refine (mul_eq_zero.1 this).elim (fun e => by linarith) fun e => ?_
      rw [show x 1 = -1 by linarith] at hz
      nlinarith
    rw [h5] at hz
    refine hy.elim (fun e => e ?_) fun e => e ?_
    · have : side s = 3 / 5 := by nlinarith
      simp only [side] at this
      linarith
    · ext i
      fin_cases i <;> simp [sheetMap, foldMap, h2, h4, h5]
  · have h5 : (side s ^ 2 + 81 / 25) * (side s ^ 2 + 81 / 25 - 4) = 0 := by
      linear_combination (side s ^ 2 + 81 / 25 + 2 * (side s * x 0 + 9 / 5 * x 1)) * (hz - hx) +
        4 * (side s ^ 2 + 81 / 25) * hx - 4 * (side s * x 1 - 9 / 5 * x 0) * h4
    nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The two projected spheres are in general position over each point, except over `(0, 1, 0)` at
the time `1/2`. -/
theorem IsSpheres.isGenericOver_sheets {pt : M → E3} {c : M → Fin 2} (h : IsSpheres pt c)
    {L : SurfaceKnot M} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hL : ∀ a, L.shadow a = sheetMap s (c a) (pt a)) {y : E3} (hy : s ≠ 1 / 2 ∨ y ≠ !₂[0, 1, 0]) :
    L.IsGenericOver y := by
  have h01 : ∀ a, c a = 0 ∨ c a = 1 := fun a => by omega
  have hk := hasPartials_fst
  -- two points on the first sphere
  have hfold : ∀ a b, a ≠ b → c a = 0 → c b = 0 → L.shadow a = y → L.shadow b = y →
      pt b 0 = pt a 0 ∧ pt b 1 = pt a 1 ∧ pt b 2 = -pt a 2 ∧ pt a 2 ≠ 0 ∧ pt a 0 = 0 := by
    intro a b hab ca cb ha hb
    refine foldMap_eq_iff (k := Prod.fst) (h.norm_eq a) (h.norm_eq b)
      (fun e => hab (h.ext a b (ca.trans cb.symm) e)) ?_
    have h1 := hL a
    have h2 := hL b
    rw [ca, ha] at h1
    rw [cb, hb] at h2
    exact h1.symm.trans h2
  have hthree : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → c a = 0 → c b = 0 → c d = 0 → L.shadow a = y →
      L.shadow b = y → ¬ L.shadow d = y := fun a b d hab hbd had ca cb cd ha hb hd => by
    obtain ⟨-, -, e1, -, -⟩ := hfold a b hab ca cb ha hb
    obtain ⟨-, -, e2, -, -⟩ := hfold a d had ca cd ha hd
    obtain ⟨-, -, e3, e4, -⟩ := hfold b d hbd cb cd hb hd
    exact e4 (by linarith)
  have hone : ∀ a b, c a = 1 → c b = 1 → L.shadow a = y → L.shadow b = y → a = b := by
    intro a b ca cb ha hb
    refine h.ext a b (ca.trans cb.symm) ?_
    have h1 := hL a
    have h2 := hL b
    rw [ca, ha] at h1
    rw [cb, hb] at h2
    have h' := fun i => congrArg (fun w : E3 => w i) (h1.symm.trans h2)
    ext i
    fin_cases i
    · simpa [sheetMap, ellipsoid] using h' 0
    · simpa [sheetMap, ellipsoid] using h' 1
    · simpa [sheetMap, ellipsoid] using h' 2
  have hcross : ∀ a b, c a = 0 → c b = 1 → L.shadow a = y → L.shadow b = y →
      cross₃ (sheetNormal (c a) (pt a)) (sheetNormal (c b) (pt b)) ≠ 0 := by
    intro a b ca cb ha hb
    have h1 := hL a
    have h2 := hL b
    rw [ca, ha] at h1
    rw [cb, hb] at h2
    rw [ca, cb]
    exact cross₃_sheetNormal_ne_zero hs (h.norm_eq a) (h.norm_eq b) (h1.symm.trans h2)
      (by rwa [← h1])
  have hdf : ∀ a, c a = 0 → ∀ v, L.shadowDeriv a v = fderiv ℝ (foldMap Prod.fst) (pt a)
      (dpt pt a v) := fun a ca v => by
    have e : sheetMap s (c a) = foldMap Prod.fst := by rw [ca]; rfl
    rw [h.shadowDeriv_eq L hL (by
      rw [e]; exact (contDiff_foldMap hk).differentiable (by simp) _), e]
  have hds : ∀ a, c a = 1 → ∀ v, L.shadowDeriv a v = dpt pt a v := fun a ca v => by
    have e : HasFDerivAt (sheetMap s (c a)) (ContinuousLinearMap.id ℝ E3) (pt a) := by
      rw [ca]
      exact hasFDerivAt_sheetMap_one s (pt a)
    rw [h.shadowDeriv_eq L hL e.differentiableAt, e.fderiv]
    rfl
  have hdet : ∀ a b d, a ≠ b → c a = 0 → c b = 0 → c d = 1 → L.shadow a = y → L.shadow b = y →
      L.shadow d = y → det₃ (sheetNormal (c a) (pt a)) (sheetNormal (c b) (pt b))
        (sheetNormal (c d) (pt d)) ≠ 0 := by
    intro a b d hab ca cb cd ha hb hd h0
    obtain ⟨b0, b1, b2, a2, a0⟩ := hfold a b hab ca cb ha hb
    have h1 := hL a
    have h2 := hL d
    rw [ca, ha] at h1
    rw [cd, hd] at h2
    have h3 := congrArg (fun w : E3 => w 1) (h1.symm.trans h2)
    have hn := (norm_eq_one_iff _).1 (h.norm_eq a)
    simp [sheetMap, foldMap, ellipsoid] at h3
    simp [det₃, Matrix.det_fin_three, ca, cb, cd, sheetNormal, foldNormal, b0, b1, b2, a0] at h0
    have h4 : pt a 2 ^ 3 * pt d 1 = 0 := by linear_combination -h0 / 2
    have h5 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 3 a2)
    nlinarith [sq_nonneg (pt a 2), sq_nonneg (pt a 0)]
  refine isGenericOver_of_normal L (fun a => sheetNormal (c a) (pt a)) (fun a _ v => ?_)
    (fun a _ h0 => (injective_iff_map_eq_zero _).2 fun v hv => h.dpt_injective a ?_)
    (fun a ha h0 => ?_) (fun a b hab ha hb => ?_)
    (fun a b d hab hbd had ha hb hd => ?_) (fun p hp hall => ?_)
  · rcases h01 a with ca | ca
    · rw [hdf a ca, ca]
      exact inner_foldNormal hk (h.inner_dpt a v)
    · rw [hds a ca, ca]
      exact h.inner_dpt a v
  · rcases h01 a with ca | ca
    · rw [hdf a ca] at hv
      rw [ca] at h0
      rw [eq_zero_of_fderiv_foldMap_eq_zero hk (h.norm_eq a) (h.inner_dpt a v) h0 hv, map_zero]
    · rw [hds a ca] at hv
      rw [hv, map_zero]
  · rcases h01 a with ca | ca
    · rw [ca] at h0
      obtain ⟨e2, e0⟩ := (foldNormal_eq_zero_iff (k := Prod.fst) (k₀ := fun _ => 1)
        (k₁ := fun _ => 0) (h.norm_eq a)).1 h0
      have hs' := (norm_eq_one_iff _).1 (h.norm_eq a)
      refine ⟨h.isWhitneyUmbrella hk L hL (by rw [ca]; rfl) e2 e0 fun e1 => ?_, fun b hb => ?_⟩
      · have e0' : pt a 0 = 0 := e0
        have e1' : pt a 1 = 0 := by linarith
        simp [e0', e1', e2] at hs'
      · by_contra hne
        rcases h01 b with cb | cb
        · exact (hfold a b (Ne.symm hne) ca cb ha hb).2.2.2.1 e2
        · refine hcross a b ca cb ha hb ?_
          rw [ca, h0]
          ext i
          fin_cases i <;> simp [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two]
    · rw [ca] at h0
      have := h.norm_eq a
      rw [show pt a = 0 from h0, norm_zero] at this
      exact absurd this zero_ne_one
  · rcases h01 a with ca | ca <;> rcases h01 b with cb | cb
    · obtain ⟨b0, b1, b2, a2, a0⟩ := hfold a b hab ca cb ha hb
      intro h0
      have c1 := congrArg (fun w : E3 => w 1) h0
      simp [cross₃_apply_one, ca, cb, sheetNormal, foldNormal, b0, b1, b2, a0] at c1
      exact pow_ne_zero 3 a2 (by linear_combination -c1 / 2)
    · exact hcross a b ca cb ha hb
    · rw [cross₃_swap]
      exact neg_ne_zero.2 (hcross b a cb ca hb ha)
    · exact absurd (hone a b ca cb ha hb) hab
  · rcases h01 a with ca | ca <;> rcases h01 b with cb | cb <;> rcases h01 d with cd | cd
    · exact absurd hd (hthree a b d hab hbd had ca cb cd ha hb)
    · exact hdet a b d hab ca cb cd ha hb hd
    · exact det₃_swap_right (hdet a d b had ca cd cb ha hd hb)
    · exact absurd (hone b d cb cd hb hd) hbd
    · exact det₃_swap_left (det₃_swap_right (hdet b d a hbd cb cd ca hb hd ha))
    · exact absurd (hone a d ca cd ha hd) had
    · exact absurd (hone a b ca cb ha hb) hab
    · exact absurd (hone a b ca cb ha hb) hab
  · by_cases he : ∃ i, c (p i) = 1
    · obtain ⟨i, hi⟩ := he
      have hz : ∀ j, j ≠ i → c (p j) = 0 := fun j hj => (h01 _).resolve_right fun cj =>
        hp.ne hj (hone _ _ cj hi (hall j) (hall i))
      exact hthree (p (i + 1)) (p (i + 2)) (p (i + 3)) (hp.ne (by simp)) (hp.ne (by simp))
        (hp.ne (by simp)) (hz _ (by simp)) (hz _ (by simp)) (hz _ (by simp)) (hall _) (hall _)
        (hall _)
    · have hz : ∀ j, c (p j) = 0 := fun j => (h01 _).resolve_right fun cj => he ⟨j, cj⟩
      exact hthree (p 0) (p 1) (p 2) (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
        (hz _) (hz _) (hz _) (hall _) (hall _) (hall _)

/-! ### The event -/

/-- The factor in both coordinates of the umbrella. -/
def slope (p : ℝ × E3) : ℝ := 18 / 5 / (1 + p.2 1)

/-- The factor of the first coordinate of the umbrella. -/
def firstFactor (p : ℝ × E3) : ℝ := slope p * p.2 0 - 2 * side p.1

/-- The factor of the second coordinate of the umbrella. -/
def secondFactor (p : ℝ × E3) : ℝ := √(slope p - 1 + p.2 0 ^ 2)

/-- The coordinates of three-space at the event. -/
def throughChart (p : ℝ × E3) : E3 :=
  !₂[p.2 0 * firstFactor p + (p.2 2 ^ 2 - p.2 0 ^ 2 * (1 - p.2 0 ^ 2 - p.2 1 ^ 2)),
    (1 - p.2 0 ^ 2 - p.2 1 ^ 2) * secondFactor p ^ 2,
    p.2 2 * (firstFactor p * secondFactor p)]

/-- At the time `1/2` the first coordinate of the centre is `3/5`. -/
theorem side_half : side 2⁻¹ = 3 / 5 := by norm_num [side]

/-- The function `slope` is smooth near the event. -/
theorem contDiffAt_slope : ContDiffAt ℝ ∞ slope (1 / 2, !₂[0, 1, 0]) :=
  ContDiffAt.div (by fun_prop) (by fun_prop) (by simp)

/-- The function `firstFactor` is smooth near the event. -/
theorem contDiffAt_firstFactor : ContDiffAt ℝ ∞ firstFactor (1 / 2, !₂[0, 1, 0]) := by
  have h1 := contDiffAt_slope
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => side p.1) (1 / 2, !₂[0, 1, 0]) := by
    unfold side; fun_prop
  exact (h1.mul (by fun_prop)).sub (contDiffAt_const.mul h2)

/-- The function `secondFactor` is smooth near the event. -/
theorem contDiffAt_secondFactor : ContDiffAt ℝ ∞ secondFactor (1 / 2, !₂[0, 1, 0]) := by
  have h1 := contDiffAt_slope
  refine ContDiffAt.sqrt ((h1.sub contDiffAt_const).add (by fun_prop)) ?_
  norm_num [slope]

/-- The coordinates of three-space are smooth near the event. -/
theorem contDiffAt_throughChart : ContDiffAt ℝ ∞ throughChart (1 / 2, !₂[0, 1, 0]) := by
  have h1 := contDiffAt_firstFactor
  have h2 := contDiffAt_secondFactor
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (ContDiffAt.mul (by fun_prop) h1).add (by fun_prop)
  · exact ContDiffAt.mul (by fun_prop) (h2.pow 2)
  · exact ContDiffAt.mul (by fun_prop) (h1.mul h2)

/-- The function `firstFactor` does not vanish at the event. -/
theorem firstFactor_ne_zero : firstFactor (1 / 2, !₂[0, 1, 0]) ≠ 0 := by
  norm_num [firstFactor, side]

/-- The function `secondFactor` does not vanish at the event. -/
theorem secondFactor_ne_zero : secondFactor (1 / 2, !₂[0, 1, 0]) ≠ 0 :=
  Real.sqrt_ne_zero'.2 (by norm_num [slope])

/-- The differential of the coordinates at the event is diagonal and invertible. -/
theorem exists_hasFDerivAt_throughChart (i : Fin 3) : ∃ r : ℝ, r ≠ 0 ∧
    HasFDerivAt (fun q => throughChart (1 / 2, q) i) (r • EuclideanSpace.proj (𝕜 := ℝ) i)
      !₂[0, 1, 0] := by
  have hp := hasFDerivAt_coord !₂[0, 1, 0]
  have hin : ContDiffAt ℝ ∞ (fun q : E3 => ((1 / 2 : ℝ), q)) !₂[0, 1, 0] :=
    contDiffAt_const.prodMk contDiffAt_id
  have h1 : DifferentiableAt ℝ (fun q => firstFactor (1 / 2, q)) !₂[0, 1, 0] :=
    (contDiffAt_firstFactor.comp _ hin).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun q => secondFactor (1 / 2, q)) !₂[0, 1, 0] :=
    (contDiffAt_secondFactor.comp _ hin).differentiableAt (by simp)
  have hY := (((hp 0).pow 2).const_sub 1).fun_sub ((hp 1).pow 2)
  have e1 := firstFactor_ne_zero
  have e2 := secondFactor_ne_zero
  fin_cases i
  · refine ⟨_, e1, ((hasFDerivAt_coord_mul (by simp) h1).fun_add (((hp 2).pow 2).fun_sub
      (hasFDerivAt_mul_of_eq_zero ((hp 0).pow 2) (by simp) hY.differentiableAt))).congr_fderiv ?_⟩
    simp
  · refine ⟨_, mul_ne_zero (neg_ne_zero.2 two_ne_zero) (pow_ne_zero 2 e2),
      (hasFDerivAt_mul_of_eq_zero hY (by simp) (h2.pow 2)).congr_fderiv ?_⟩
    ext v
    simp
    ring
  · exact ⟨_, mul_ne_zero e1 e2, hasFDerivAt_coord_mul (by simp) (h1.fun_mul h2)⟩

/-- The points of the two unit spheres at the event. -/
def throughPoint : Fin 2 → E3 := ![!₂[0, 1, 0], !₂[-(3 / 5), -(4 / 5), 0]]

/-- The points over the event lie on the unit spheres. -/
theorem norm_throughPoint (i : Fin 2) : ‖throughPoint i‖ = 1 := by
  rw [norm_eq_one_iff]
  fin_cases i <;> simp [throughPoint]
  norm_num

/-- At the time `1/2` each of the unit spheres has exactly one point over the event. -/
theorem sheetMap_eq_iff {i : Fin 2} {x : E3} (hx : ‖x‖ = 1) :
    sheetMap (1 / 2) i x = !₂[0, 1, 0] ↔ x = throughPoint i := by
  fin_cases i
  · exact foldMap_eq_point_iff Prod.fst hx
  · constructor
    · intro h
      have h' := fun i => congrArg (fun z : E3 => z i) h
      have h0 := h' 0
      have h1 := h' 1
      have h2 := h' 2
      simp [sheetMap, ellipsoid, side_half] at h0 h1 h2
      ext k
      fin_cases k
      · simp [throughPoint]
        linarith
      · simp [throughPoint]
        linarith
      · simpa [throughPoint] using h2
    · intro h
      rw [h]
      ext k
      fin_cases k <;> simp [throughPoint, sheetMap, ellipsoid, side_half]
      norm_num

/-- The coordinates of the sheet with the branch point. -/
def umbrellaChart (p : ℝ × E3) : E2 :=
  !₂[p.2 0 * firstFactor (p.1, sheetMap p.1 0 p.2), p.2 2 * secondFactor (p.1, sheetMap p.1 0 p.2)]

/-- At the time `1/2` a branch point passes through a sheet over the point `(0, 1, 0)`. -/
theorem IsSpheres.hasEvent_sheets {pt : M → E3} {c : M → Fin 2} (h : IsSpheres pt c)
    {K : ℝ → SurfaceKnot M} (hK : ∀ s a, (K s).shadow a = sheetMap s (c a) (pt a)) :
    HasEvent K .branchThroughSheet !₂[0, 1, 0] := by
  choose a ha1 ha2 using fun i => h.exists_eq i _ (norm_throughPoint i)
  have hin : ∀ x : E3, ContDiffAt ℝ ∞ (fun q : E3 => ((1 / 2 : ℝ), q)) x := fun x =>
    contDiffAt_const.prodMk contDiffAt_id
  have hd : DifferentiableAt ℝ (fun q => throughChart (1 / 2, q)) !₂[0, 1, 0] :=
    (contDiffAt_throughChart.comp _ (hin _)).differentiableAt (by simp)
  -- the two projections near the event
  have hpt : ∀ i, sheetMap (1 / 2) i (pt (a i)) = !₂[0, 1, 0] := fun i =>
    (sheetMap_eq_iff (h.norm_eq _)).2 (ha2 i)
  have hpull : ∀ i, ContDiffAt ℝ ∞ (fun p : ℝ × E3 => (p.1, sheetMap p.1 i p.2))
      (1 / 2, pt (a i)) := fun i => contDiffAt_fst.prodMk (contDiff_sheetMap i).contDiffAt
  have hcomp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E3 → F},
      ContDiffAt ℝ ∞ f (1 / 2, !₂[0, 1, 0]) → ∀ i,
      ContDiffAt ℝ ∞ (fun p : ℝ × E3 => f (p.1, sheetMap p.1 i p.2)) (1 / 2, pt (a i)) :=
    fun hf i => ContDiffAt.comp (1 / 2, pt (a i)) (by rwa [hpt]) (hpull i)
  have hu : ContDiffAt ℝ ∞ umbrellaChart (1 / 2, pt (a 0)) := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ContDiffAt.mul (by fun_prop) (hcomp contDiffAt_firstFactor 0)
    · exact ContDiffAt.mul (by fun_prop) (hcomp contDiffAt_secondFactor 0)
  have hw := (coords 0 2).contDiff.contDiffAt.comp _ (hcomp contDiffAt_throughChart 1)
  refine h.hasEvent (T := .branchThroughSheet) hK (fun i => (contDiff_sheetMap i).continuous)
    (a := a) (fun i j e => by rw [← ha1 i, ← ha1 j, e]) (fun b => ?_)
    (τ := fun s => 9 / 25 - side s ^ 2) (by norm_num [side]) (by unfold side; fun_prop) ?_
    (Ψ := throughChart) contDiffAt_throughChart ?_ (fun v hv => ?_)
    (χ := ![umbrellaChart, fun p => coords 0 2 (throughChart (p.1, sheetMap p.1 1 p.2))])
    (Fin.forall_fin_two.2 ⟨hu, hw⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨fun v h1 h2 => ?_, fun v h1 h2 => ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [hK, sheetMap_eq_iff (h.norm_eq b)]
    exact ⟨fun hb => ⟨c b, h.ext _ _ (ha1 _) ((ha2 _).trans hb.symm)⟩,
      fun ⟨i, e⟩ => e ▸ (ha2 i).trans (congrArg throughPoint (ha1 i).symm)⟩
  · have h1 : HasDerivAt side (1 / 5) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 5).const_add (1 / 2)
    rw [((h1.fun_pow 2).const_sub (9 / 25)).deriv]
    norm_num [side]
  · ext i
    fin_cases i <;> simp [throughChart]
  · ext i
    obtain ⟨r, hr, h1⟩ := exists_hasFDerivAt_throughChart i
    simpa [hr] using apply_eq_zero_of_fderiv_eq_zero hd hv h1
  · ext i
    fin_cases i <;> simp [ha2, throughPoint, umbrellaChart]
  · show coords 0 2 (throughChart (1 / 2, sheetMap (1 / 2) 1 (pt (a 1)))) = 0
    rw [hpt]
    ext i
    fin_cases i <;> simp [coords_apply, throughChart]
  · have hd0 := (hu.comp _ (hin _)).differentiableAt (by simp)
    have h3 : _ * v 0 = 0 := apply_eq_zero_of_fderiv_eq_zero hd0 h2 (i := 0)
      (hasFDerivAt_coord_mul (by simp [ha2, throughPoint])
        (((hcomp contDiffAt_firstFactor 0).comp _ (hin _)).differentiableAt (by simp)))
    have h4 : _ * v 2 = 0 := apply_eq_zero_of_fderiv_eq_zero hd0 h2 (i := 1)
      (hasFDerivAt_coord_mul (by simp [ha2, throughPoint])
        (((hcomp contDiffAt_secondFactor 0).comp _ (hin _)).differentiableAt (by simp)))
    simp [PiLp.inner_apply, Fin.sum_univ_three, ha2, throughPoint] at h1
    simp only [hpt] at h3 h4
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 h3).resolve_left firstFactor_ne_zero
    · exact h1
    · exact (mul_eq_zero.1 h4).resolve_left secondFactor_ne_zero
  · have hd1 := (hw.comp _ (hin _)).differentiableAt (by simp)
    have key : ∀ (i : Fin 2) (k : Fin 3), (∀ x, coords 0 2 x i = x k) → v k = 0 := by
      intro i k hik
      obtain ⟨r, hr, h3⟩ := exists_hasFDerivAt_throughChart k
      rw [← hpt 1] at h3
      have h4 : HasFDerivAt (fun q => coords 0 2 (throughChart (1 / 2, sheetMap (1 / 2) 1 q)) i)
          (r • EuclideanSpace.proj (𝕜 := ℝ) k) (pt (a 1)) := by
        simp only [hik]
        exact h3.comp _ (hasFDerivAt_sheetMap_one (1 / 2) (pt (a 1)))
      have h5 : r * v k = 0 := apply_eq_zero_of_fderiv_eq_zero hd1 h2 h4
      exact (mul_eq_zero.1 h5).resolve_left hr
    have h3 := key 0 0 fun _ => rfl
    have h4 := key 1 2 fun _ => rfl
    simp [PiLp.inner_apply, Fin.sum_univ_three, ha2, throughPoint, h3] at h1
    ext i
    fin_cases i
    · exact h3
    · exact h1
    · exact h4
  · refine Eventually.of_forall fun p hp => ?_
    rw [ha1]
    show _ = (!₂[_, _ ^ 2, _ * _] : E3)
    have hs := (norm_eq_one_iff _).1 hp
    ext k
    fin_cases k
    · simp [throughChart, umbrellaChart, sheetMap, foldMap]
      linear_combination p.2 0 ^ 2 * hs
    · simp [throughChart, umbrellaChart, sheetMap, foldMap]
      linear_combination -secondFactor (p.1, !₂[p.2 0, p.2 1, p.2 2 * p.2 0]) ^ 2 * hs
    · simp [throughChart, umbrellaChart, sheetMap, foldMap]
      ring
  · have hpos : ∀ᶠ q : ℝ × E3 in 𝓝 (1 / 2, !₂[0, 1, 0]), 0 < slope q - 1 + q.2 0 ^ 2 ∧
        1 + q.2 1 ≠ 0 := by
      have h1 : ContinuousAt (fun q : ℝ × E3 => slope q - 1 + q.2 0 ^ 2) (1 / 2, !₂[0, 1, 0]) :=
        (contDiffAt_slope.continuousAt.sub continuousAt_const).add (by fun_prop)
      have h2 : ContinuousAt (fun q : ℝ × E3 => 1 + q.2 1) (1 / 2, !₂[0, 1, 0]) := by fun_prop
      exact (h1.eventually (lt_mem_nhds (by norm_num [slope]))).and (h2.eventually_ne (by simp))
    have hl := (hpull 1).continuousAt.tendsto
    rw [hpt] at hl
    filter_upwards [hl.eventually hpos] with p hp' hp
    rw [ha1]
    show _ = (!₂[_, _ - _, _] : E3)
    set X := sheetMap p.1 1 p.2
    have hs : OnEllipsoid ![1, 1, 1] ![side p.1, 9 / 5, 0] X :=
      onEllipsoid_ellipsoid ne_zero_axes _ hp
    simp [OnEllipsoid] at hs
    ext k
    fin_cases k
    · rfl
    · have hA : slope (p.1, X) * (1 + X 1) = 18 / 5 := div_mul_cancel₀ _ hp'.2
      have hB : secondFactor (p.1, X) ^ 2 = slope (p.1, X) - 1 + X 0 ^ 2 := Real.sq_sqrt hp'.1.le
      show (1 - X 0 ^ 2 - X 1 ^ 2) * secondFactor (p.1, X) ^ 2 = 9 / 25 - side p.1 ^ 2 -
        (X 0 * (slope (p.1, X) * X 0 - 2 * side p.1) +
          (X 2 ^ 2 - X 0 ^ 2 * (1 - X 0 ^ 2 - X 1 ^ 2)))
      rw [hB]
      linear_combination hs + (1 - X 1) * hA
    · rfl

/-! ### The move -/

/-- The two spheres in four-space. -/
def sheetLift : Fin 2 → E3 → E4 :=
  ![foldLift Prod.fst, lifted ![1, 1, 1] ![side 0, 9 / 5, 0] 2]

/-- The first sphere is below the height at which the second one slides. -/
theorem apply_two_le_one {x : E3} (hx : ‖x‖ = 1) : x 2 ≤ 1 := by
  have := (norm_eq_one_iff x).1 hx
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The two spheres as a surface-knot. -/
def sheetKnot : SurfaceKnot (ThreeSpheres.S ⊕ ThreeSpheres.S) :=
  isSpheres_one.cons.knot (ThreeSpheres.sumOrientation (Manifold.sphereOrientation 2)
      (Manifold.sphereOrientation 2)) sheetLift
    (Fin.forall_fin_two.2 ⟨contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp [sheetLift, foldLift] <;> fun_prop,
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [sheetLift, lifted] <;> fun_prop⟩)
    ![fun X => !₂[X 0, X 1, X 3], fun X => !₂[X 0 - side 0, X 1 - 9 / 5, X 2]]
    (Fin.forall_fin_two.2 ⟨differentiable_euclidean.2 fun i => by
        fin_cases i <;> simp <;> fun_prop,
      differentiable_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop⟩)
    (Fin.forall_fin_two.2 ⟨fun x => by ext i; fin_cases i <;> simp [sheetLift, foldLift],
      fun x => by ext i; fin_cases i <;> simp [sheetLift, lifted]⟩)
    (fun i j x y hx hy e => by
      have h3 := congrArg (fun w : E4 => w 3) e
      have h1 := apply_two_le_one hx
      have h2 := apply_two_le_one hy
      fin_cases i <;> fin_cases j
      · rfl
      · simp [sheetLift, foldLift, lifted] at h3
        linarith
      · simp [sheetLift, foldLift, lifted] at h3
        linarith
      · rfl)

/-- **A branch point passes through a sheet.** -/
theorem isRosemanMove_branchThroughSheet :
    ∃ K K' : SurfaceKnot (ThreeSpheres.S ⊕ ThreeSpheres.S),
      IsRosemanMove .branchThroughSheet K K' := by
  set ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) := fun s =>
    slide (contDiff_top 2) ![side s - side 0, 0, 0] with hψ
  have hsh : ∀ s a, (sheetKnot.moved (ψ s)).shadow a =
      sheetMap s (consIndex (fun _ => (0 : Fin 1)) a) (consPt Subtype.val a) := fun s a => by
    have key : ∀ i x, ‖x‖ = 1 → (!₂[ψ s (sheetLift i x) 0, ψ s (sheetLift i x) 1,
        ψ s (sheetLift i x) 2] : E3) = sheetMap s i x := fun i x hx => by
      simp only [hψ, slide_apply]
      fin_cases i
      · have h0 : top 2 (x 2) = 0 := Real.smoothTransition.zero_of_nonpos (by
          have := apply_two_le_one hx
          norm_num
          linarith)
        ext k
        fin_cases k <;> simp [sheetLift, foldLift, sheetMap, foldMap, h0]
      · have h1 : top 2 2 = 1 := by simp [top]
        ext k
        fin_cases k <;> simp [sheetLift, lifted, sheetMap, ellipsoid, h1]
    rw [sheetKnot, IsSpheres.shadow_moved_knot]
    exact key _ _ (isSpheres_one.cons.norm_eq a)
  refine ⟨sheetKnot, sheetKnot.moved (ψ 1), ψ, ?_, ?_, ⟨Diffeomorph.refl _ _ _,
      Manifold.Orientation.Preserves.id _, rfl⟩,
    fun s hs hne y => isSpheres_one.cons.isGenericOver_sheets hs (hsh s) (.inl hne), !₂[0, 1, 0],
    isSpheres_one.cons.hasEvent_sheets hsh, fun y hy =>
      isSpheres_one.cons.isGenericOver_sheets ⟨by norm_num, by norm_num⟩ (hsh _) (.inr hy)⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × E4 => top 2 (p.2 3) := (contDiff_top 2).comp (by fun_prop)
    simp only [hψ, slide_apply]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [side] <;> fun_prop
  · refine Diffeomorph.ext fun X => ?_
    simp only [hψ, slide_apply]
    ext k
    fin_cases k <;> simp

end Checks.Roseman

end
