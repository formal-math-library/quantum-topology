/-
The two Roseman moves of one sheet occur: a folded sphere that unfolds.
-/
import Canon.Lemmas.Checks.Roseman.Event
import Canon.Lemmas.Checks.Roseman.Fold
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The moves of one sheet

The folded sphere `(x, y, z k(x, y), z)` moves with the function `k`.  When the zeros of `k` leave
the unit disc at a point, a segment of double points with its two branch points disappears, which
is the branch bubble; when they touch the unit circle from inside, this is the branch saddle.

## Main results

* `Checks.Roseman.isRosemanMove_branchBubble`, `Checks.Roseman.isRosemanMove_branchSaddle`.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-! ### General position -/

/-- Two points of the unit sphere over one point of the fold are mirror images. -/
theorem foldMap_eq_iff {k : ℝ × ℝ → ℝ} {x x' : E3} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hne : x ≠ x')
    (h : foldMap k x = foldMap k x') :
    x' 0 = x 0 ∧ x' 1 = x 1 ∧ x' 2 = -x 2 ∧ x 2 ≠ 0 ∧ k (x 0, x 1) = 0 := by
  have h' := fun i => congrArg (fun z : E3 => z i) h
  have h0 : x 0 = x' 0 := by simpa [foldMap] using h' 0
  have h1 : x 1 = x' 1 := by simpa [foldMap] using h' 1
  have h2 : x 2 * k (x 0, x 1) = x' 2 * k (x' 0, x' 1) := by simpa [foldMap] using h' 2
  have hs := (norm_eq_one_iff x).1 hx
  have hs' := (norm_eq_one_iff x').1 hx'
  have hne2 : x 2 ≠ x' 2 := fun e => hne (by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact e)
  rw [← h0, ← h1] at hs' h2
  have e : (x 2 - x' 2) * (x 2 + x' 2) = 0 := by linear_combination hs - hs'
  have e2 := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hne2)
  have e3 : (x 2 - x' 2) * k (x 0, x 1) = 0 := by linear_combination h2
  exact ⟨h0.symm, h1.symm, by linarith, fun e4 => hne2 (by linarith),
    (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hne2)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- One folded sphere is in general position over a point, when the function `k` is not critical
at its zeros over the point, nor along the unit circle if these are there. -/
theorem IsSpheres.isGenericOver_fold {pt : M → E3} {c : M → Fin 1} (h : IsSpheres pt c)
    {L : SurfaceKnot M} {k k₀ k₁ : ℝ × ℝ → ℝ} (hk : HasPartials k k₀ k₁)
    (hL : ∀ a, L.shadow a = foldMap k (pt a)) {y : E3}
    (h1 : ∀ p, k p = 0 → k₀ p ≠ 0 ∨ k₁ p ≠ 0)
    (h2 : ∀ x : E3, foldMap k x = y → x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 = 0 → k (x 0, x 1) = 0 →
      k₁ (x 0, x 1) * x 0 ≠ k₀ (x 0, x 1) * x 1) : L.IsGenericOver y := by
  have hinj : ∀ a b, pt a = pt b → a = b := fun a b => h.ext a b (Subsingleton.elim _ _)
  have hfib : ∀ a b, a ≠ b → L.shadow a = y → L.shadow b = y →
      pt b 0 = pt a 0 ∧ pt b 1 = pt a 1 ∧ pt b 2 = -pt a 2 ∧ pt a 2 ≠ 0 ∧
        k (pt a 0, pt a 1) = 0 := fun a b hab ha hb =>
    foldMap_eq_iff (h.norm_eq a) (h.norm_eq b) (fun e => hab (hinj a b e))
      (by rw [← hL, ← hL, ha, hb])
  have hthree : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → L.shadow a = y → L.shadow b = y →
      ¬ L.shadow d = y := fun a b d hab hbd had ha hb hd => by
    obtain ⟨-, -, e1, -, -⟩ := hfib a b hab ha hb
    obtain ⟨-, -, e2, -, -⟩ := hfib a d had ha hd
    obtain ⟨-, -, e3, e4, -⟩ := hfib b d hbd hb hd
    exact e4 (by linarith)
  have hd : ∀ a v, L.shadowDeriv a v = fderiv ℝ (foldMap k) (pt a) (dpt pt a v) := fun a v =>
    h.shadowDeriv_eq L (g := fun _ => foldMap k) hL
      ((contDiff_foldMap hk).differentiable (by simp) _) v
  refine isGenericOver_of_normal L (fun a => foldNormal k k₀ k₁ (pt a)) (fun a _ v => ?_)
    (fun a _ h0 => ?_) (fun a ha h0 => ?_) (fun a b hab ha hb h0 => ?_)
    (fun a b d hab hbd had ha hb hd' => absurd hd' (hthree a b d hab hbd had ha hb))
    (fun p hp hall => hthree (p 0) (p 1) (p 2) (hp.ne (by decide)) (hp.ne (by decide))
      (hp.ne (by decide)) (hall 0) (hall 1) (hall 2))
  · rw [hd]
    exact inner_foldNormal hk (h.inner_dpt a v)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => h.dpt_injective a ?_
    rw [hd] at hv
    rw [eq_zero_of_fderiv_foldMap_eq_zero hk (h.norm_eq a) (h.inner_dpt a v) h0 hv, map_zero]
  · obtain ⟨e2, e0⟩ := (foldNormal_eq_zero_iff (h.norm_eq a)).1 h0
    have hs := (norm_eq_one_iff _).1 (h.norm_eq a)
    refine ⟨h.isWhitneyUmbrella hk L (g := fun _ => foldMap k) hL rfl e2 e0
      (h2 (pt a) (by rw [← hL, ha]) (by rw [e2] at hs; linarith) e2 e0), fun b hb => ?_⟩
    by_contra hne
    exact (hfib a b (Ne.symm hne) ha hb).2.2.2.1 e2
  · obtain ⟨b0, b1, b2, a2, ka⟩ := hfib a b hab ha hb
    have c0 := congrArg (fun z : E3 => z 0) h0
    have c1 := congrArg (fun z : E3 => z 1) h0
    simp only [cross₃_apply_zero, cross₃_apply_one, foldNormal, b0, b1, b2, ka, zero_mul,
      zero_sub, PiLp.zero_apply] at c0 c1
    simp at c0 c1
    rcases h1 _ ka with h5 | h5
    · exact mul_ne_zero (pow_ne_zero 3 a2) h5 (by linear_combination -c1 / 2)
    · exact mul_ne_zero (pow_ne_zero 3 a2) h5 (by linear_combination c0 / 2)

/-! ### Moving the fold -/

/-- The map of three-space to four-space behind the folded sphere. -/
def foldLift (k : ℝ × ℝ → ℝ) (x : E3) : E4 := !₂[x 0, x 1, x 2 * k (x 0, x 1), x 2]

/-- The folded sphere as a surface-knot. -/
def foldKnot (k : ℝ × ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : SurfaceKnot ThreeSpheres.S :=
  isSpheres_one.knot (Manifold.sphereOrientation 2) (fun _ => foldLift k)
    (fun _ => contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [foldLift] <;> fun_prop)
    (fun _ X => !₂[X 0, X 1, X 3])
    (fun _ => differentiable_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun _ x => by ext i; fin_cases i <;> simp [foldLift])
    (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)

/-- The shear of four-space that moves the third coordinate by the fourth one times a function of
the first two. -/
def foldShear (q : ℝ × ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toFun X := X + (X 3 * q (X 0, X 1)) • EuclideanSpace.single 2 1
  invFun X := X - (X 3 * q (X 0, X 1)) • EuclideanSpace.single 2 1
  left_inv X := by ext i; fin_cases i <;> simp
  right_inv X := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    have : ContDiff ℝ ∞ fun X : E4 =>
        X + (X 3 * q (X 0, X 1)) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by fun_prop
    exact this.contMDiff
  contMDiff_invFun := by
    have : ContDiff ℝ ∞ fun X : E4 =>
        X - (X 3 * q (X 0, X 1)) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by fun_prop
    exact this.contMDiff

/-- The shear, written out. -/
theorem foldShear_apply {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (X : E4) :
    foldShear q hq X = X + (X 3 * q (X 0, X 1)) • EuclideanSpace.single 2 1 := rfl

/-- The folded sphere moved by a shear is the folded sphere of the sum. -/
theorem shadow_moved_foldKnot {k q : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hq : ContDiff ℝ ∞ q)
    (a : ThreeSpheres.S) :
    ((foldKnot k hk).moved (foldShear q hq)).shadow a = foldMap (k + q) a.1 := by
  rw [foldKnot, isSpheres_one.shadow_moved_knot]
  ext i
  fin_cases i <;> simp [foldShear_apply, foldLift, foldMap]
  ring

/-- **Moves of a folded sphere.**  A family of folded spheres, generic but at one time and there
over all points but one, is a move of the type of its event. -/
theorem isRosemanMove_foldKnot {T : RosemanMoveType} {k : ℝ → ℝ × ℝ → ℝ}
    (hk : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => k p.1 p.2) (hk' : ∀ s, ContDiff ℝ ∞ (k s)) (x : E3)
    (hgen : ∀ L : SurfaceKnot ThreeSpheres.S, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ a, L.shadow a = foldMap (k s) a.1) → ∀ y, (s ≠ 1 / 2 ∨ y ≠ x) → L.IsGenericOver y)
    (hev : ∀ K : ℝ → SurfaceKnot ThreeSpheres.S, (∀ s a, (K s).shadow a = foldMap (k s) a.1) →
      HasEvent K T x) :
    IsRosemanMove T (foldKnot (k 0) (hk' 0)) (foldKnot (k 1) (hk' 1)) := by
  have hq : ∀ s, ContDiff ℝ ∞ (k s - k 0) := fun s => (hk' s).sub (hk' 0)
  have hsh : ∀ s a, ((foldKnot (k 0) (hk' 0)).moved (foldShear (k s - k 0) (hq s))).shadow a =
      foldMap (k s) a.1 := fun s a => by
    rw [shadow_moved_foldKnot, add_sub_cancel]
  refine ⟨fun s => foldShear (k s - k 0) (hq s), ?_, ?_,
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, ?_⟩,
    fun s hs hne y => hgen _ s hs (hsh s) y (.inl hne), x, hev _ hsh,
    fun y hy => hgen _ _ ⟨by norm_num, by norm_num⟩ (hsh _) y (.inr hy)⟩
  · simp only [foldShear_apply, Pi.sub_apply]
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E4 => k p.1 (p.2 0, p.2 1) :=
      hk.comp (contDiff_fst.prodMk (by fun_prop))
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E4 => k 0 (p.2 0, p.2 1) :=
      (hk' 0).comp (by fun_prop)
    fun_prop
  · exact Diffeomorph.ext fun X => by simp [foldShear_apply]
  · funext a
    show foldShear _ _ (foldLift (k 0) a.1) = foldLift (k 1) a.1
    ext i
    fin_cases i <;> simp [foldShear_apply, foldLift]
    ring

/-- The point of the unit sphere at which the moves take place. -/
def north : ThreeSpheres.S := ⟨!₂[0, 1, 0], by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]
  simp⟩

/-- The point is alone over its image under a fold. -/
theorem foldMap_eq_point_iff (k : ℝ × ℝ → ℝ) {x : E3} (hx : ‖x‖ = 1) :
    foldMap k x = !₂[0, 1, 0] ↔ x = !₂[0, 1, 0] := by
  constructor
  · intro h
    have h' := fun i => congrArg (fun z : E3 => z i) h
    have h0 : x 0 = 0 := by simpa [foldMap] using h' 0
    have h1 : x 1 = 1 := by simpa [foldMap] using h' 1
    have h2 := (norm_eq_one_iff _).1 hx
    rw [h0, h1] at h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith : x 2 ^ 2 = 0)
  · rintro rfl
    ext i
    fin_cases i <;> simp [foldMap]

/-- The folded sphere passes through the point `(0, 1, 0)` at the north point alone. -/
theorem foldMap_eq_north_iff (k : ℝ × ℝ → ℝ) (d : ThreeSpheres.S) :
    foldMap k d.1 = !₂[0, 1, 0] ↔ north = d :=
  (foldMap_eq_point_iff k (norm_eq_of_mem_sphere d)).trans
    ⟨fun e => Subtype.ext e.symm, fun e => congrArg Subtype.val e.symm⟩

/-! ### The branch bubble -/

/-- The function of the branch bubble, whose zeros are a line that leaves the unit disc. -/
def bubble (s : ℝ) (p : ℝ × ℝ) : ℝ := 1 / 2 + s - p.2

/-- The function of the branch bubble is smooth in all variables. -/
theorem contDiff_bubble : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => bubble p.1 p.2 := by
  unfold bubble
  fun_prop

/-- The partial derivatives of the function of the branch bubble. -/
theorem hasPartials_bubble (s : ℝ) : HasPartials (bubble s) (fun _ => 0) (fun _ => -1) := by
  refine ⟨by unfold bubble; fun_prop, fun p => ?_⟩
  exact (hasFDerivAt_snd.const_sub (1 / 2 + s)).congr_fderiv (by ext <;> simp)

/-- The coordinates of three-space at the branch bubble. -/
def bubbleChart (p : ℝ × E3) : E3 :=
  !₂[p.2 0, 1 - p.2 0 ^ 2 - p.2 1 ^ 2, p.2 2 * (1 / 2 + p.1 + p.2 1)]

/-- The family has the event of the branch bubble at the point `(0, 1, 0)`. -/
theorem hasEvent_branchBubble {K : ℝ → SurfaceKnot ThreeSpheres.S}
    (hK : ∀ s a, (K s).shadow a = foldMap (bubble s) a.1) :
    HasEvent K .branchBubble !₂[0, 1, 0] := by
  have hp := hasFDerivAt_coord
  have hc : ContDiff ℝ ∞ bubbleChart := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [bubbleChart] <;> fun_prop
  refine isSpheres_one.hasEvent (g := fun s _ => foldMap (bubble s)) hK (fun _ => ?_)
    (a := fun _ => north) (fun i j _ => ?_) (fun d => ?_)
    (τ := fun s => (s - 1 / 2) ^ 2 + 2 * (s - 1 / 2)) (by norm_num) (by fun_prop) ?_
    (Ψ := bubbleChart) hc.contDiffAt ?_ (fun v hv => ?_)
    (χ := fun _ p => !₂[p.2 0, p.2 2]) (fun _ => ?_) (fun _ => ?_) (fun _ v h1 h2 => ?_)
    (fun _ => Eventually.of_forall fun p hp => ?_)
  · refine (contDiff_euclidean (𝕜 := ℝ) (n := ∞).2 fun i => ?_).continuous
    fin_cases i <;> simp [foldMap, bubble] <;> fun_prop
  · exact Subsingleton.elim (α := Fin 1) i j
  · rw [hK, foldMap_eq_north_iff]
    exact ⟨fun e => ⟨(0 : Fin 1), e⟩, fun ⟨_, e⟩ => e⟩
  · have h1 := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).fun_pow 2).fun_add
      (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul 2)).deriv
    simp only [id] at h1
    rw [h1]
    norm_num
  · ext i
    fin_cases i <;> simp [bubbleChart]
  · have hd : DifferentiableAt ℝ (fun q => bubbleChart (1 / 2, q)) !₂[0, 1, 0] :=
      (hc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have h0 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 0) (hp _ 0)
    have h1 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 1)
      ((((hp _ 0).pow 2).const_sub 1).fun_sub ((hp _ 1).pow 2))
    have h2 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 2)
      ((hp _ 2).fun_mul ((hp _ 1).const_add (1 / 2 + 1 / 2)))
    simp at h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2.resolve_left (by norm_num)
  · refine (contDiff_euclidean.2 fun i => ?_).contDiffAt
    fin_cases i <;> simp <;> fun_prop
  · ext i
    fin_cases i <;> simp [north]
  · have hd : DifferentiableAt ℝ (fun q : E3 => (!₂[q 0, q 2] : E2)) north.1 := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    have h3 := apply_eq_zero_of_fderiv_eq_zero hd h2 (i := 0) (hp _ 0)
    have h4 := apply_eq_zero_of_fderiv_eq_zero hd h2 (i := 1) (hp _ 2)
    simp [PiLp.inner_apply, Fin.sum_univ_three, north] at h1 h3 h4
    ext i
    fin_cases i
    · exact h3
    · exact h1
    · exact h4
  · show bubbleChart (p.1, foldMap (bubble p.1) p.2) = !₂[_, _ ^ 2, _ * (_ ^ 2 + _ ^ 2 + _)]
    have hs := (norm_eq_one_iff _).1 hp
    ext i
    fin_cases i
    · simp [bubbleChart, foldMap]
    · simp [bubbleChart, foldMap]
      linarith
    · simp [bubbleChart, foldMap, bubble]
      linear_combination -p.2 2 * hs

/-- **The branch bubble occurs.** -/
theorem isRosemanMove_branchBubble :
    IsRosemanMove .branchBubble (foldKnot (bubble 0) (hasPartials_bubble 0).1)
      (foldKnot (bubble 1) (hasPartials_bubble 1).1) := by
  refine isRosemanMove_foldKnot contDiff_bubble (fun s => (hasPartials_bubble s).1) !₂[0, 1, 0]
    (fun L s hs hL y hy => isSpheres_one.isGenericOver_fold (hasPartials_bubble s) hL
      (fun _ _ => .inr (by norm_num)) fun x hxy hx h2 h0 => ?_) fun K hK => hasEvent_branchBubble hK
  intro h
  have hx0 : x 0 = 0 := by linarith
  simp only [bubble] at h0
  have h1 : x 1 = 1 / 2 + s := by linarith
  rw [hx0, h1] at hx
  have hs' : s = 1 / 2 := by nlinarith [hs.1, hs.2]
  refine hy.elim (fun e => e hs') fun e => e ?_
  rw [← hxy]
  ext i
  fin_cases i
  · simp [foldMap, hx0]
  · simp [foldMap, h1, hs']
    norm_num
  · simp [foldMap, h2]

/-! ### The branch saddle -/

/-- The size of the parabola of zeros in the branch saddle. -/
def size (s : ℝ) : ℝ := 7 / 8 + s / 4

/-- The function of the branch saddle, whose zeros are a parabola that touches the unit circle. -/
def saddle (s : ℝ) (p : ℝ × ℝ) : ℝ := size s * p.2 - size s ^ 2 + p.1 ^ 2

/-- The function of the branch saddle is smooth in all variables. -/
theorem contDiff_saddle : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => saddle p.1 p.2 := by
  unfold saddle size
  fun_prop

/-- The partial derivatives of the function of the branch saddle. -/
theorem hasPartials_saddle (s : ℝ) :
    HasPartials (saddle s) (fun p => 2 * p.1) (fun _ => size s) := by
  refine ⟨by unfold saddle; fun_prop, fun p => ?_⟩
  refine (((hasFDerivAt_snd.const_mul (size s)).sub_const (size s ^ 2)).fun_add
    (hasFDerivAt_fst.pow 2)).congr_fderiv ?_
  ext <;> simp

/-- The first coordinate of the sheets at the branch saddle. -/
def saddleCoord (s x : ℝ) : ℝ := x * √(1 - x ^ 2 / size s ^ 2)

/-- The coordinates of three-space at the branch saddle. -/
def saddleChart (p : ℝ × E3) : E3 :=
  !₂[saddleCoord p.1 (p.2 0), 1 - p.2 0 ^ 2 - p.2 1 ^ 2,
    p.2 2 * (-(size p.1 * p.2 1 + size p.1 ^ 2 - p.2 0 ^ 2) / size p.1 ^ 2)]

/-- At the time of the event the parabola of zeros has the size one. -/
theorem size_half : size 2⁻¹ = 1 := by norm_num [size]

/-- The first coordinate of the sheets is smooth near the event. -/
theorem contDiffAt_saddleCoord {x : E3} (hx : x 0 = 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E3 => saddleCoord p.1 (p.2 0)) (1 / 2, x) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => size p.1) (1 / 2, x) := by unfold size; fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => p.2 0) (1 / 2, x) := by fun_prop
  refine h2.mul (ContDiffAt.sqrt (contDiffAt_const.sub ((h2.pow 2).div (h1.pow 2) ?_)) ?_) <;>
    simp [size_half, hx]

/-- The derivative of the first coordinate of the sheets at the event. -/
theorem hasFDerivAt_saddleCoord {x : E3} (hx : x 0 = 0) :
    HasFDerivAt (fun q : E3 => saddleCoord (1 / 2) (q 0)) (EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
  have h1 : DifferentiableAt ℝ (fun q : E3 => √(1 - q 0 ^ 2 / size (1 / 2) ^ 2)) x :=
    DifferentiableAt.sqrt (by fun_prop) (by simp [hx])
  exact (hasFDerivAt_coord_mul hx h1).congr_fderiv (by simp [hx])

/-- The family has the event of the branch saddle at the point `(0, 1, 0)`. -/
theorem hasEvent_branchSaddle {K : ℝ → SurfaceKnot ThreeSpheres.S}
    (hK : ∀ s a, (K s).shadow a = foldMap (saddle s) a.1) :
    HasEvent K .branchSaddle !₂[0, 1, 0] := by
  have hp := hasFDerivAt_coord
  have hc : ContDiffAt ℝ ∞ saddleChart (1 / 2, !₂[0, 1, 0]) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => size p.1) (1 / 2, !₂[0, 1, 0]) := by
      unfold size; fun_prop
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_saddleCoord (by simp)
    · simp [saddleChart]
      fun_prop
    · refine ContDiffAt.mul (by fun_prop) (ContDiffAt.div ?_ (h1.pow 2) (by simp [size_half]))
      fun_prop
  refine isSpheres_one.hasEvent (g := fun s _ => foldMap (saddle s)) hK (fun _ => ?_)
    (a := fun _ => north) (fun i j _ => ?_) (fun d => ?_)
    (τ := fun s => size s ^ 2 - 1) (by norm_num [size]) (by unfold size; fun_prop) ?_
    (Ψ := saddleChart) hc ?_ (fun v hv => ?_)
    (χ := fun _ p => !₂[saddleCoord p.1 (p.2 0), p.2 2]) (fun _ => ?_) (fun _ => ?_)
    (fun _ v h1 h2 => ?_) (fun _ => ?_)
  · refine (contDiff_euclidean (𝕜 := ℝ) (n := ∞).2 fun i => ?_).continuous
    fin_cases i <;> simp [foldMap, saddle, size] <;> fun_prop
  · exact Subsingleton.elim (α := Fin 1) i j
  · rw [hK, foldMap_eq_north_iff]
    exact ⟨fun e => ⟨(0 : Fin 1), e⟩, fun ⟨_, e⟩ => e⟩
  · have h1 : HasDerivAt size (1 / 4) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 4).const_add (7 / 8)
    rw [((h1.fun_pow 2).sub_const 1).deriv]
    norm_num [size]
  · ext i
    fin_cases i <;> simp [saddleChart, saddleCoord]
  · have hd : DifferentiableAt ℝ (fun q => saddleChart (1 / 2, q)) !₂[0, 1, 0] :=
      (hc.comp !₂[0, 1, 0] (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have h0 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 0) (hasFDerivAt_saddleCoord (by simp))
    have h1 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 1)
      ((((hp _ 0).pow 2).const_sub 1).fun_sub ((hp _ 1).pow 2))
    have h2 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 2)
      (hasFDerivAt_coord_mul (by simp) (m := fun q =>
        -(size (1 / 2) * q 1 + size (1 / 2) ^ 2 - q 0 ^ 2) / size (1 / 2) ^ 2) (by fun_prop))
    simp [size_half] at h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_saddleCoord (by simp [north])
    · simp
      fun_prop
  · ext i
    fin_cases i <;> simp [north, saddleCoord]
  · have hd : DifferentiableAt ℝ (fun q : E3 => (!₂[saddleCoord (1 / 2) (q 0), q 2] : E2))
        north.1 := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i
      · exact (hasFDerivAt_saddleCoord (by simp [north])).differentiableAt
      · simp
        fun_prop
    have h3 := apply_eq_zero_of_fderiv_eq_zero hd h2 (i := 0)
      (hasFDerivAt_saddleCoord (by simp [north]))
    have h4 := apply_eq_zero_of_fderiv_eq_zero hd h2 (i := 1) (hp _ 2)
    simp [PiLp.inner_apply, Fin.sum_univ_three, north] at h1 h3 h4
    ext i
    fin_cases i
    · exact h3
    · exact h1
    · exact h4
  · have hpos : ∀ᶠ p : ℝ × E3 in 𝓝 (1 / 2, north.1), 0 < 1 - p.2 0 ^ 2 / size p.1 ^ 2 ∧
        size p.1 ≠ 0 := by
      have h1 : ContinuousAt (fun p : ℝ × E3 => size p.1) (1 / 2, north.1) := by
        unfold size; fun_prop
      have h2 : ContinuousAt (fun p : ℝ × E3 => 1 - p.2 0 ^ 2 / size p.1 ^ 2) (1 / 2, north.1) :=
        continuousAt_const.sub (ContinuousAt.div (by fun_prop) (h1.pow 2) (by simp [size_half]))
      exact (h2.eventually (lt_mem_nhds (by simp [north]))).and
        (h1.eventually_ne (by simp [size_half]))
    filter_upwards [hpos] with p hp' hp
    show saddleChart (p.1, foldMap (saddle p.1) p.2) = !₂[_, _ ^ 2, _ * (_ ^ 2 - _ ^ 2 + _)]
    have hs := (norm_eq_one_iff _).1 hp
    have hsq : saddleCoord p.1 (p.2 0) ^ 2 = p.2 0 ^ 2 * (1 - p.2 0 ^ 2 / size p.1 ^ 2) := by
      rw [saddleCoord, mul_pow, Real.sq_sqrt hp'.1.le]
    have hne := hp'.2
    ext i
    fin_cases i
    · simp [saddleChart, foldMap]
    · simp [saddleChart, foldMap]
      linarith
    · simp [saddleChart, foldMap, saddle, hsq]
      field_simp
      linear_combination -p.2 2 * size p.1 ^ 2 * hs

/-- **The branch saddle occurs.** -/
theorem isRosemanMove_branchSaddle :
    IsRosemanMove .branchSaddle (foldKnot (saddle 0) (hasPartials_saddle 0).1)
      (foldKnot (saddle 1) (hasPartials_saddle 1).1) := by
  refine isRosemanMove_foldKnot contDiff_saddle (fun s => (hasPartials_saddle s).1) !₂[0, 1, 0]
    (fun L s hs hL y hy => isSpheres_one.isGenericOver_fold (hasPartials_saddle s) hL
      (fun _ _ => .inr ?_) fun x hxy hx h2 h0 => ?_) fun K hK => hasEvent_branchSaddle hK
  · have := hs.1
    simp only [size]
    positivity
  · intro h
    simp only [saddle] at h0
    have h3 : x 0 * (size s - 2 * x 1) = 0 := by linear_combination h
    have hα : 7 / 8 ≤ size s ∧ size s ≤ 9 / 8 := by
      simp only [size]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases mul_eq_zero.1 h3 with hx0 | hx1
    · rw [hx0] at h0 hx
      have h4 : size s * (x 1 - size s) = 0 := by linear_combination h0
      have h5 : x 1 = size s := by
        have := (mul_eq_zero.1 h4).resolve_left (by linarith [hα.1])
        linarith
      have h6 : size s = 1 := by
        rw [h5] at hx
        nlinarith [hα.1]
      refine hy.elim (fun e => e ?_) fun e => e ?_
      · simp only [size] at h6
        linarith
      · rw [← hxy]
        ext i
        fin_cases i
        · simp [foldMap, hx0]
        · simp [foldMap, h5, h6]
        · simp [foldMap, h2]
    · have h4 : x 1 = size s / 2 := by linarith
      rw [h4] at h0 hx
      nlinarith [hα.1, hα.2]

end Checks.Roseman

end
