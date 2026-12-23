/-
Surface-knots made of ellipsoids at different heights, the highest of which moves.
-/
import Canon.Lemmas.Checks.Roseman.Event
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stacks of ellipsoids

Ellipsoids with parallel axes at different heights form a surface-knot.  Its projection is in
general position over a point when the normals of the ellipsoids through the point are
independent.  The highest ellipsoid slides by an ambient isotopy that fixes the others.

## Main definitions

* `Checks.Roseman.IsSpheres.stack`: the surface-knot of ellipsoids.

## Main results

* `Checks.Roseman.IsSpheres.isRosemanMove_stack`: moves of the highest ellipsoid.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

/-- The map of three-space that carries the unit sphere to the ellipsoid with the semi-axes `d`
about the point `v`. -/
def ellipsoid (d v : Fin 3 → ℝ) (x : E3) : E3 :=
  !₂[d 0 * x 0 + v 0, d 1 * x 1 + v 1, d 2 * x 2 + v 2]

/-- The equation of the ellipsoid. -/
def OnEllipsoid (d v : Fin 3 → ℝ) (y : E3) : Prop :=
  ((y 0 - v 0) / d 0) ^ 2 + ((y 1 - v 1) / d 1) ^ 2 + ((y 2 - v 2) / d 2) ^ 2 = 1

/-- The normal of the ellipsoid at a point. -/
def ellipsoidNormal (d v : Fin 3 → ℝ) (y : E3) : E3 :=
  !₂[(y 0 - v 0) / d 0 ^ 2, (y 1 - v 1) / d 1 ^ 2, (y 2 - v 2) / d 2 ^ 2]

/-- The ellipsoids through a point are in general position there. -/
structure AreGeneric {n : ℕ} (d v : Fin n → Fin 3 → ℝ) (y : E3) : Prop where
  /-- Two ellipsoids cross transversely. -/
  double : ∀ i j, i < j → OnEllipsoid (d i) (v i) y → OnEllipsoid (d j) (v j) y →
    cross₃ (ellipsoidNormal (d i) (v i) y) (ellipsoidNormal (d j) (v j) y) ≠ 0
  /-- Three ellipsoids cross transversely. -/
  triple : ∀ i j k, i < j → j < k → OnEllipsoid (d i) (v i) y → OnEllipsoid (d j) (v j) y →
    OnEllipsoid (d k) (v k) y → det₃ (ellipsoidNormal (d i) (v i) y)
      (ellipsoidNormal (d j) (v j) y) (ellipsoidNormal (d k) (v k) y) ≠ 0
  /-- No four ellipsoids meet. -/
  no_quadruple : ∀ i j k l, i < j → j < k → k < l → OnEllipsoid (d i) (v i) y →
    OnEllipsoid (d j) (v j) y → OnEllipsoid (d k) (v k) y → ¬ OnEllipsoid (d l) (v l) y

/-- The semi-axes of the unit sphere are not zero. -/
theorem ne_zero_axes (k : Fin 3) : (![1, 1, 1] : Fin 3 → ℝ) k ≠ 0 := by
  fin_cases k <;> simp

/-- Two unit spheres cross transversely when the distance of their centres is neither `0` nor
`2`. -/
theorem cross₃_ne_zero_of_unit {v w : Fin 3 → ℝ} {y : E3} (hv : OnEllipsoid ![1, 1, 1] v y)
    (hw : OnEllipsoid ![1, 1, 1] w y)
    (h0 : (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 ≠ 0)
    (h4 : (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 ≠ 4) :
    cross₃ (ellipsoidNormal ![1, 1, 1] v y) (ellipsoidNormal ![1, 1, 1] w y) ≠ 0 := by
  intro h
  have c0 := congrArg (fun z : E3 => z 0) h
  have c1 := congrArg (fun z : E3 => z 1) h
  have c2 := congrArg (fun z : E3 => z 2) h
  simp [OnEllipsoid, cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two, ellipsoidNormal]
    at hv hw c0 c1 c2
  set t := (y 0 - v 0) * (y 0 - w 0) + (y 1 - v 1) * (y 1 - w 1) + (y 2 - v 2) * (y 2 - w 2)
    with ht
  have h1 : (t - 1) * (t + 1) = 0 := by
    rw [ht]
    linear_combination ((y 0 - w 0) ^ 2 + (y 1 - w 1) ^ 2 + (y 2 - w 2) ^ 2) * hv + hw -
      ((y 1 - v 1) * (y 2 - w 2) - (y 2 - v 2) * (y 1 - w 1)) * c0 -
      ((y 2 - v 2) * (y 0 - w 0) - (y 0 - v 0) * (y 2 - w 2)) * c1 -
      ((y 0 - v 0) * (y 1 - w 1) - (y 1 - v 1) * (y 0 - w 0)) * c2
  have h2 : (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 = 2 - 2 * t := by
    rw [ht]
    linear_combination hv + hw
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact h0 (by rw [h2]; linarith)
  · exact h4 (by rw [h2]; linarith)

/-- The derivative of the map to the ellipsoid. -/
theorem fderiv_ellipsoid_apply (d v : Fin 3 → ℝ) (x u : E3) :
    fderiv ℝ (ellipsoid d v) x u = !₂[d 0 * u 0, d 1 * u 1, d 2 * u 2] := by
  have hf : DifferentiableAt ℝ (ellipsoid d v) x := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [ellipsoid] <;> fun_prop
  have hc : ∀ i, HasFDerivAt (fun q => ellipsoid d v q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (ellipsoid d v) x)) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt
  have hp : ∀ i, HasFDerivAt (fun q : E3 => d i * q i + v i)
      (d i • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (d i)).add_const (v i)
  ext i
  fin_cases i
  · exact DFunLike.congr_fun ((hc 0).unique (hp 0)) u
  · exact DFunLike.congr_fun ((hc 1).unique (hp 1)) u
  · exact DFunLike.congr_fun ((hc 2).unique (hp 2)) u

/-- The cross product is antisymmetric. -/
theorem cross₃_swap (a b : E3) : cross₃ b a = -cross₃ a b := by
  ext i
  fin_cases i <;> simp [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two] <;> ring

/-- The determinant of three vectors stays nonzero when the first two are exchanged. -/
theorem det₃_swap_left {a b c : E3} (h : det₃ b a c ≠ 0) : det₃ a b c ≠ 0 := fun e => h <| by
  simp [det₃, Matrix.det_fin_three] at e ⊢
  linarith

/-- The determinant of three vectors stays nonzero when the last two are exchanged. -/
theorem det₃_swap_right {a b c : E3} (h : det₃ a c b ≠ 0) : det₃ a b c ≠ 0 := fun e => h <| by
  simp [det₃, Matrix.det_fin_three] at e ⊢
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- **Ellipsoids in general position.** -/
theorem IsSpheres.isGenericOver_ellipsoids {n : ℕ} {pt : M → E3} {c : M → Fin n}
    (h : IsSpheres pt c) {L : SurfaceKnot M} {d v : Fin n → Fin 3 → ℝ} (hd : ∀ i k, d i k ≠ 0)
    (hL : ∀ a, L.shadow a = ellipsoid (d (c a)) (v (c a)) (pt a)) {y : E3}
    (hg : AreGeneric d v y) : L.IsGenericOver y := by
  have hx : ∀ a, L.shadow a = y → ∀ k, (y k - v (c a) k) / d (c a) k = pt a k := fun a ha k => by
    rw [← ha, hL]
    fin_cases k <;> simp [ellipsoid, hd]
  have hon : ∀ a, L.shadow a = y → OnEllipsoid (d (c a)) (v (c a)) y := fun a ha => by
    simp only [OnEllipsoid, hx a ha]
    exact (norm_eq_one_iff _).1 (h.norm_eq a)
  have hne : ∀ a b, a ≠ b → L.shadow a = y → L.shadow b = y → c a ≠ c b :=
    fun a b hab ha hb e => hab (h.ext a b e (by
      ext k
      rw [← hx a ha k, ← hx b hb k, e]))
  have hN : ∀ a, L.shadow a = y → ellipsoidNormal (d (c a)) (v (c a)) y =
      !₂[pt a 0 / d (c a) 0, pt a 1 / d (c a) 1, pt a 2 / d (c a) 2] := fun a ha => by
    simp only [← hx a ha, ellipsoidNormal, div_div, pow_two]
  have hdv : ∀ a u, L.shadowDeriv a u = !₂[d (c a) 0 * dpt pt a u 0, d (c a) 1 * dpt pt a u 1,
      d (c a) 2 * dpt pt a u 2] := fun a u => by
    rw [h.shadowDeriv_eq L (g := fun i => ellipsoid (d i) (v i)) hL, fderiv_ellipsoid_apply]
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [ellipsoid] <;> fun_prop
  refine isGenericOver_of_normal L (fun a => ellipsoidNormal (d (c a)) (v (c a)) y)
    (fun a ha u => ?_) (fun a ha _ => ?_) (fun a ha h0 => ?_) (fun a b hab ha hb => ?_)
    (fun a b e hab hbe hae ha hb he => ?_) (fun p hp hall => ?_)
  · have h0 := h.inner_dpt a u
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h0
    have e : ∀ k, d (c a) k * dpt pt a u k * (pt a k / d (c a) k) = dpt pt a u k * pt a k :=
      fun k => by
        have := hd (c a) k
        field_simp
    rw [hN a ha, hdv]
    simpa [PiLp.inner_apply, Fin.sum_univ_three, e] using h0
  · refine (injective_iff_map_eq_zero _).2 fun u hu => h.dpt_injective a ?_
    rw [hdv] at hu
    have h' := fun i => congrArg (fun z : E3 => z i) hu
    rw [map_zero]
    ext i
    fin_cases i
    · simpa [hd] using h' 0
    · simpa [hd] using h' 1
    · simpa [hd] using h' 2
  · exfalso
    rw [hN a ha] at h0
    have h' := fun i => congrArg (fun z : E3 => z i) h0
    have e : pt a = 0 := by
      ext i
      fin_cases i
      · simpa [hd] using h' 0
      · simpa [hd] using h' 1
      · simpa [hd] using h' 2
    simpa [e] using h.norm_eq a
  · rcases lt_or_gt_of_ne (hne a b hab ha hb) with hlt | hlt
    · exact hg.double _ _ hlt (hon a ha) (hon b hb)
    · rw [cross₃_swap]
      exact neg_ne_zero.2 (hg.double _ _ hlt (hon b hb) (hon a ha))
  · have ha' := hon a ha
    have hb' := hon b hb
    have he' := hon e he
    have key := hg.triple
    rcases lt_or_gt_of_ne (hne a b hab ha hb) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne b e hbe hb he) with h2 | h2 <;>
      rcases lt_or_gt_of_ne (hne a e hae ha he) with h3 | h3
    · exact key _ _ _ h1 h2 ha' hb' he'
    · exact absurd (h1.trans (h2.trans h3)) (lt_irrefl _)
    · exact det₃_swap_right (key _ _ _ h3 h2 ha' he' hb')
    · exact det₃_swap_right (det₃_swap_left (key _ _ _ h3 h1 he' ha' hb'))
    · exact det₃_swap_left (key _ _ _ h1 h3 hb' ha' he')
    · exact det₃_swap_left (det₃_swap_right (key _ _ _ h2 h3 hb' he' ha'))
    · exact absurd (h1.trans (h3.trans h2)) (lt_irrefl _)
    · exact det₃_swap_left (det₃_swap_right (det₃_swap_left (key _ _ _ h2 h1 he' hb' ha')))
  · have hinj : Function.Injective (c ∘ p) := fun i j e => by
      by_contra hij
      exact hne _ _ (hp.ne hij) (hall i) (hall j) e
    have hcard : (Finset.univ.image (c ∘ p)).card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    set f := (Finset.univ.image (c ∘ p)).orderEmbOfFin hcard with hf
    have hmem : ∀ i, OnEllipsoid (d (f i)) (v (f i)) y := fun i => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1
        ((Finset.univ.image (c ∘ p)).orderEmbOfFin_mem hcard i)
      rw [← hj]
      exact hon _ (hall j)
    exact hg.no_quadruple (f 0) (f 1) (f 2) (f 3) (f.strictMono (by decide))
      (f.strictMono (by decide)) (f.strictMono (by decide)) (hmem 0) (hmem 1) (hmem 2) (hmem 3)

/-! ### Sliding the highest ellipsoid -/

/-- The map of three-space to four-space behind an ellipsoid at a height. -/
def lifted (d v : Fin 3 → ℝ) (r : ℝ) (x : E3) : E4 :=
  !₂[d 0 * x 0 + v 0, d 1 * x 1 + v 1, d 2 * x 2 + v 2, r]

/-- The surface-knot of ellipsoids, each at the height of its number. -/
def IsSpheres.stack {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)
    (o : Manifold.Orientation (𝓡 2) M) {d : Fin n → Fin 3 → ℝ} (hd : ∀ i k, d i k ≠ 0)
    (v : Fin n → Fin 3 → ℝ) : SurfaceKnot M :=
  h.knot o (fun i => lifted (d i) (v i) (i : ℕ))
    (fun _ => contDiff_euclidean.2 fun j => by fin_cases j <;> simp [lifted] <;> fun_prop)
    (fun i X => !₂[(X 0 - v i 0) / d i 0, (X 1 - v i 1) / d i 1, (X 2 - v i 2) / d i 2])
    (fun _ => differentiable_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun i x => by ext j; fin_cases j <;> simp [lifted, hd])
    (fun i j x y _ _ e => by
      have := congrArg (fun z : E4 => z 3) e
      simp [lifted] at this
      exact Fin.ext this)

/-- The diffeomorphism of four-space that translates its horizontal hyperplanes by multiples of a
vector. -/
def slide {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (w : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toFun X := !₂[X 0 + q (X 3) * w 0, X 1 + q (X 3) * w 1, X 2 + q (X 3) * w 2, X 3]
  invFun X := !₂[X 0 - q (X 3) * w 0, X 1 - q (X 3) * w 1, X 2 - q (X 3) * w 2, X 3]
  left_inv X := by ext i; fin_cases i <;> simp
  right_inv X := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The diffeomorphism, written out. -/
theorem slide_apply {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (w : Fin 3 → ℝ) (X : E4) :
    slide hq w X = !₂[X 0 + q (X 3) * w 0, X 1 + q (X 3) * w 1, X 2 + q (X 3) * w 2, X 3] := rfl

/-- The function that tells the highest ellipsoid from the others. -/
def top (n : ℕ) (r : ℝ) : ℝ := Real.smoothTransition (r - n + 1)

/-- The function that tells the highest ellipsoid from the others is smooth. -/
theorem contDiff_top (n : ℕ) : ContDiff ℝ ∞ (top n) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- This function is one at the height of the highest ellipsoid and zero at the heights of the
others. -/
theorem top_eq {n : ℕ} (i : Fin (n + 1)) : top n (i : ℕ) = if i = Fin.last n then 1 else 0 := by
  split_ifs with hi
  · simp [top, hi]
  · have h1 : (i : ℕ) + 1 ≤ n := by
      have := Fin.val_lt_last hi
      omega
    have h2 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h1
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- **Moves of the highest ellipsoid.**  A family of ellipsoids of which only the highest moves,
in general position but at one time and there over all points but one, is a move of the type of
its event. -/
theorem IsSpheres.isRosemanMove_stack {n : ℕ} {pt : M → E3} {c : M → Fin (n + 1)}
    (h : IsSpheres pt c) (o : Manifold.Orientation (𝓡 2) M) {d : Fin (n + 1) → Fin 3 → ℝ}
    (hd : ∀ i k, d i k ≠ 0) {v : ℝ → Fin (n + 1) → Fin 3 → ℝ}
    (hv : ∀ k, ContDiff ℝ ∞ fun s => v s (Fin.last n) k)
    (hv' : ∀ s i, i ≠ Fin.last n → v s i = v 0 i) {T : RosemanMoveType} (x : E3)
    (hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (s ≠ 1 / 2 ∨ y ≠ x) → AreGeneric d (v s) y)
    (hev : ∀ K : ℝ → SurfaceKnot M,
      (∀ s a, (K s).shadow a = ellipsoid (d (c a)) (v s (c a)) (pt a)) → HasEvent K T x) :
    IsRosemanMove T (h.stack o hd (v 0)) (h.stack o hd (v 1)) := by
  set ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) := fun s =>
    slide (contDiff_top n) (v s (Fin.last n) - v 0 (Fin.last n)) with hψ
  have hG : ∀ s i x, ψ s (lifted (d i) (v 0 i) (i : ℕ) x) = lifted (d i) (v s i) (i : ℕ) x := by
    intro s i x
    have h3 : lifted (d i) (v 0 i) (i : ℕ) x 3 = (i : ℕ) := by simp [lifted]
    simp only [hψ, slide_apply, h3, top_eq]
    by_cases hi : i = Fin.last n
    · subst hi
      ext j
      fin_cases j <;> simp [lifted]
    · rw [hv' s i hi]
      ext j
      fin_cases j <;> simp [lifted, hi]
  have hsh : ∀ s a, ((h.stack o hd (v 0)).moved (ψ s)).shadow a =
      ellipsoid (d (c a)) (v s (c a)) (pt a) := fun s a => by
    rw [IsSpheres.stack, h.shadow_moved_knot, hG]
    rfl
  refine ⟨ψ, ?_, ?_, ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, ?_⟩,
    fun s hs hne y => h.isGenericOver_ellipsoids hd (hsh s) (hgen s hs y (.inl hne)), x,
    hev _ hsh, fun y hy => h.isGenericOver_ellipsoids hd (hsh _)
      (hgen _ ⟨by norm_num, by norm_num⟩ y (.inr hy))⟩
  · have h1 : ∀ k, ContDiff ℝ ∞ fun p : ℝ × E4 => v p.1 (Fin.last n) k := fun k =>
      (hv k).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E4 => top n (p.2 3) := (contDiff_top n).comp (by fun_prop)
    simp only [hψ, slide_apply]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine Diffeomorph.ext fun X => ?_
    simp only [hψ, slide_apply]
    ext j
    fin_cases j <;> simp
  · exact funext fun a => hG 1 (c a) (pt a)

/-! ### Events -/

/-- Two coordinates of three-space. -/
def coords (i j : Fin 3) : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x i, x j]
      map_add' := fun x y => by ext k; fin_cases k <;> simp
      map_smul' := fun r x => by ext k; fin_cases k <;> simp }

/-- The values of the projection to two coordinates. -/
theorem coords_apply (i j : Fin 3) (x : E3) : coords i j x = !₂[x i, x j] := rfl

/-- The local models are smooth. -/
theorem differentiable_model (T : RosemanMoveType) (i : Fin T.numSheets) (t : ℝ) :
    Differentiable ℝ (T.model i t) := by
  revert i
  cases T
  · exact fun i => differentiable_euclidean.2 fun j => by
      fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop
  · exact fun i => differentiable_euclidean.2 fun j => by
      fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      exact differentiable_euclidean.2 fun j => by
        fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      exact differentiable_euclidean.2 fun j => by
        fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      exact differentiable_euclidean.2 fun j => by
        fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      exact differentiable_euclidean.2 fun j => by
        fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩ <;>
      exact differentiable_euclidean.2 fun j => by
        fin_cases j <;> simp [RosemanMoveType.model] <;> fun_prop

/-- The map to an ellipsoid whose centre moves smoothly is smooth in all variables. -/
theorem contDiff_ellipsoid {d : Fin 3 → ℝ} {v : ℝ → Fin 3 → ℝ}
    (hv : ∀ k, ContDiff ℝ ∞ fun s => v s k) :
    ContDiff ℝ ∞ fun p : ℝ × E3 => ellipsoid d (v p.1) p.2 := by
  have h1 : ∀ k, ContDiff ℝ ∞ fun p : ℝ × E3 => v p.1 k := fun k => (hv k).comp contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [ellipsoid] <;> fun_prop

/-- The image of the unit sphere lies on the ellipsoid. -/
theorem onEllipsoid_ellipsoid {d : Fin 3 → ℝ} (hd : ∀ k, d k ≠ 0) (v : Fin 3 → ℝ) {x : E3}
    (hx : ‖x‖ = 1) : OnEllipsoid d v (ellipsoid d v x) := by
  simpa [OnEllipsoid, ellipsoid, hd] using (norm_eq_one_iff x).1 hx

/-- **Events of ellipsoids.**  The ellipsoids of a family all pass through the point `x` at the time
of the event, and there are coordinates `Ψ` of three-space, regular at the event, in which every
ellipsoid is the sheet of the local model with its number. -/
theorem IsSpheres.hasEvent_ellipsoids {T : RosemanMoveType} {pt : M → E3}
    {c : M → Fin T.numSheets} (h : IsSpheres pt c) {d : Fin T.numSheets → Fin 3 → ℝ}
    (hd : ∀ i k, d i k ≠ 0) {v : ℝ → Fin T.numSheets → Fin 3 → ℝ}
    (hv : ∀ i k, ContDiff ℝ ∞ fun s => v s i k) {K : ℝ → SurfaceKnot M}
    (hK : ∀ s a, (K s).shadow a = ellipsoid (d (c a)) (v s (c a)) (pt a)) {x : E3}
    (hx : ∀ i, OnEllipsoid (d i) (v (1 / 2) i) x) {τ : ℝ → ℝ} (hτ0 : τ (1 / 2) = 0)
    (hτ : ContDiffAt ℝ ∞ τ (1 / 2)) (hτ' : deriv τ (1 / 2) ≠ 0) {Ψ : ℝ × E3 → E3}
    (hΨ : ContDiffAt ℝ ∞ Ψ (1 / 2, x)) (hΨ0 : Ψ (1 / 2, x) = 0)
    (hΨ' : ∀ v, fderiv ℝ (fun q => Ψ (1 / 2, q)) x v = 0 → v = 0)
    (π : Fin T.numSheets → E3 →L[ℝ] E2)
    (hm : ∀ i, ∀ᶠ p : ℝ × E3 in 𝓝 (1 / 2, x), OnEllipsoid (d i) (v p.1 i) p.2 →
      Ψ p = T.model i (τ p.1) (π i (Ψ p))) : HasEvent K T x := by
  have hex : ∀ i, ∃ a, c a = i ∧ ellipsoid (d i) (v (1 / 2) i) (pt a) = x := fun i => by
    obtain ⟨a, h1, h2⟩ := h.exists_eq i !₂[(x 0 - v (1 / 2) i 0) / d i 0,
      (x 1 - v (1 / 2) i 1) / d i 1, (x 2 - v (1 / 2) i 2) / d i 2] (by
        rw [norm_eq_one_iff]
        exact hx i)
    refine ⟨a, h1, ?_⟩
    rw [h2]
    ext k
    have h3 := hd i
    fin_cases k <;> simp [ellipsoid] <;> field_simp [h3] <;> ring
  choose a ha1 ha2 using hex
  have hell : ∀ i, ContDiff ℝ ∞ fun p : ℝ × E3 => ellipsoid (d i) (v p.1 i) p.2 := fun i =>
    contDiff_ellipsoid (v := fun s => v s i) (hv i)
  have hpull : ∀ i, ContDiffAt ℝ ∞ (fun p : ℝ × E3 => (p.1, ellipsoid (d i) (v p.1 i) p.2))
      (1 / 2, pt (a i)) := fun i => contDiffAt_fst.prodMk (hell i).contDiffAt
  have hlim : ∀ i, Tendsto (fun p : ℝ × E3 => (p.1, ellipsoid (d i) (v p.1 i) p.2))
      (𝓝 (1 / 2, pt (a i))) (𝓝 (1 / 2, x)) := fun i => by
    have := (hpull i).continuousAt.tendsto
    rwa [ha2] at this
  have hm' : ∀ i, ∀ᶠ p : ℝ × E3 in 𝓝 (1 / 2, pt (a i)), ‖p.2‖ = 1 →
      Ψ (p.1, ellipsoid (d i) (v p.1 i) p.2) =
        T.model i (τ p.1) (π i (Ψ (p.1, ellipsoid (d i) (v p.1 i) p.2))) := fun i => by
    filter_upwards [(hlim i).eventually (hm i)] with p hp hp1
    exact hp (onEllipsoid_ellipsoid (hd i) _ hp1)
  refine h.hasEvent (g := fun s i => ellipsoid (d i) (v s i)) hK (fun i => (hell i).continuous)
    (a := a) (fun i j e => by rw [← ha1 i, ← ha1 j, e]) (fun b => ?_) hτ0 hτ hτ' hΨ hΨ0 hΨ'
    (χ := fun i p => π i (Ψ (p.1, ellipsoid (d i) (v p.1 i) p.2))) (fun i => ?_) (fun i => ?_)
    (fun i u hu h0 => ?_) (fun i => ?_)
  · rw [hK]
    constructor
    · intro hb
      refine ⟨c b, h.ext _ _ (ha1 _) ?_⟩
      have h1 := (ha2 (c b)).trans hb.symm
      have h' := fun i => congrArg (fun z : E3 => z i) h1
      ext k
      fin_cases k
      · simpa [ellipsoid, hd] using h' 0
      · simpa [ellipsoid, hd] using h' 1
      · simpa [ellipsoid, hd] using h' 2
    · rintro ⟨i, rfl⟩
      rw [ha1, ha2]
  · refine (π i).contDiff.contDiffAt.comp _ (ContDiffAt.comp (g := Ψ) _ ?_ (hpull i))
    rw [ha2]
    exact hΨ
  · simp only [ha2, hΨ0, map_zero]
  · set E := ellipsoid (d i) (v (1 / 2) i) with hE
    have hEd : HasFDerivAt E (fderiv ℝ E (pt (a i))) (pt (a i)) :=
      (((hell i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
    have hΨd : HasFDerivAt (fun q => Ψ (1 / 2, q)) (fderiv ℝ (fun q => Ψ (1 / 2, q)) x)
        (E (pt (a i))) := by
      rw [hE, ha2]
      exact ((hΨ.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp := hΨd.comp (pt (a i)) hEd
    have h1 : π i (fderiv ℝ (fun q => Ψ (1 / 2, q)) x (fderiv ℝ E (pt (a i)) u)) = 0 := by
      have := ((π i).hasFDerivAt.comp (pt (a i)) hcomp).fderiv
      rw [← h0]
      exact (DFunLike.congr_fun this u).symm
    obtain ⟨w, rfl⟩ := h.exists_dpt_eq (a i) hu
    set e := extChartAt (𝓡 2) (a i)
    have hez : pt (e.symm (e (a i))) = pt (a i) := congrArg pt (extChartAt_to_inv (a i))
    have hP := h.hasFDerivAt_chart (a i)
    have hF : HasFDerivAt (fun y => Ψ (1 / 2, E ((pt ∘ e.symm) y)))
        (((fderiv ℝ (fun q => Ψ (1 / 2, q)) x).comp (fderiv ℝ E (pt (a i)))).comp (dpt pt (a i)))
        (e (a i)) := by
      rw [← hez] at hcomp
      have := HasFDerivAt.comp (e (a i)) hcomp hP
      rwa [hez] at this
    have hev : (fun y => Ψ (1 / 2, E ((pt ∘ e.symm) y))) =ᶠ[𝓝 (e (a i))] fun y =>
        T.model i (τ (1 / 2)) (π i (Ψ (1 / 2, E ((pt ∘ e.symm) y)))) := by
      have hl : Tendsto (fun y => ((1 / 2 : ℝ), (pt ∘ e.symm) y)) (𝓝 (e (a i)))
          (𝓝 (1 / 2, pt (a i))) := by
        have := (continuousAt_const (y := (1 / 2 : ℝ))).prodMk hP.continuousAt |>.tendsto
        rwa [Function.comp_apply, hez] at this
      filter_upwards [hl.eventually (hm' i)] with y hy
      exact hy (h.norm_eq _)
    have h2 := ((differentiable_model T i (τ (1 / 2)) _).hasFDerivAt.comp (e (a i))
      ((π i).hasFDerivAt.comp (e (a i)) hF)).congr_of_eventuallyEq hev
    have h3 := DFunLike.congr_fun (hF.unique h2) w
    simp only [ContinuousLinearMap.comp_apply, h1, map_zero] at h3
    have h4 := hΨ' _ h3
    rw [hE, fderiv_ellipsoid_apply] at h4
    have h' := fun i => congrArg (fun z : E3 => z i) h4
    ext k
    fin_cases k
    · simpa [hd] using h' 0
    · simpa [hd] using h' 1
    · simpa [hd] using h' 2
  · rw [ha1]
    exact hm' i

end Checks.Roseman

end
