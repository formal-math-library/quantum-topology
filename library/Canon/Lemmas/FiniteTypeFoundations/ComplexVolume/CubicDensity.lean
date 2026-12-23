/-
The cubic trace density of a matrix valued map on hyperbolic 3-space.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantStokes

/-!
# The form `g⁻¹ dg` and its cubic density

For a map of hyperbolic 3-space to `SL(n, ℂ)` the entries of `g⁻¹ dg` are 1-forms. They satisfy
the structure equation and pull back to themselves under an isometry after which the map changes
by a constant left factor. The density of `-1/6 tr ((g⁻¹ dg)³)` is a sum of their triple products.

## Main definitions and results

* `FiniteTypeFoundations.matrixEntries`, `mcForm`, `cubicDensity`.
* `FiniteTypeFoundations.cubicDensity_eq_chernSimonsDensity`: agreement for `n = 2`.
* `FiniteTypeFoundations.curl_mcForm`: the structure equation.
* `FiniteTypeFoundations.mcForm_vecMul_jacobian`: invariance.
* `FiniteTypeFoundations.cubicDensity_eq_sum_triple`: the density by triple products.
* `FiniteTypeFoundations.heightCube_mul_cubicDensity`: invariance of the density.
* `FiniteTypeFoundations.cubicDensity_eq_zero`: triangular maps have density zero.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

variable {n : ℕ}

/-- The entries of a map to `SL(n, ℂ)` in the coordinates, zero outside the half-space. -/
def matrixEntries (f : UpperHalfSpace → SL(n, ℂ)) (x : ℂ × ℝ) : Fin n → Fin n → ℂ :=
  if h : 0 < x.2 then fun i j => f (UpperHalfSpace.mk x.1 x.2 h) i j else 0

/-- The entries at the coordinates of a point. -/
theorem matrixEntries_coords (f : UpperHalfSpace → SL(n, ℂ)) (p : UpperHalfSpace) :
    matrixEntries f (coords p) = fun i j => f p i j := dif_pos p.t_pos

/-- The entries of `g⁻¹ dg` as 1-forms. -/
def mcForm (f : UpperHalfSpace → SL(n, ℂ)) (i j : Fin n) (x : ℂ × ℝ) : Fin 3 → ℂ :=
  ∑ k, matrixEntries (fun p => (f p)⁻¹) x i k • gradient (fun y => matrixEntries f y k j) x

/-- The coefficient of `dx dy dt` of `-1/6 tr ((g⁻¹ dg)³)`. -/
def cubicDensity (f : UpperHalfSpace → SL(n, ℂ)) (x : ℂ × ℝ) : ℂ :=
  let A : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ := fun v =>
    (Matrix.of (matrixEntries f x))⁻¹ * Matrix.of (fderiv ℝ (matrixEntries f) x v);
  -(1 / 2) * (A (1, 0) * (A (Complex.I, 0) * A (0, 1) - A (0, 1) * A (Complex.I, 0))).trace

/-- For `n = 2` the density is that of the invariant of Chern and Simons. -/
theorem cubicDensity_eq_chernSimonsDensity (g : UpperHalfSpace → SL(2, ℂ)) :
    cubicDensity g = chernSimonsDensity g := rfl

variable {f : UpperHalfSpace → SL(n, ℂ)} {x : ℂ × ℝ}

/-- The determinant of a smooth matrix is smooth. -/
theorem contDiffAt_det {m : WithTop ℕ∞} {M : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiffAt ℝ m (fun y => M y i j) x) :
    ContDiffAt ℝ m (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => hM _ _

/-- The entries of the inverse of a smooth map are smooth. -/
theorem contDiffOn_matrixEntries_inv {m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ m (matrixEntries f) {x | 0 < x.2}) :
    ContDiffOn ℝ m (matrixEntries fun p => (f p)⁻¹) {x | 0 < x.2} := fun x hx =>
  ContDiffAt.contDiffWithinAt <| contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => by
    have hU := isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx)
    have hij : ∀ a b, ContDiffAt ℝ m (fun y => matrixEntries f y a b) x := fun a b =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (hf.contDiffAt hU) a) b)
    have hdet := contDiffAt_det (M := fun y =>
      (Matrix.of (matrixEntries f y)).updateRow j (Pi.single i 1)) (x := x) (m := m) fun a b => by
      by_cases ha : a = j
      · subst ha
        simp only [Matrix.updateRow_self]
        exact contDiffAt_const
      · simp only [Matrix.updateRow_ne ha, Matrix.of_apply]
        exact hij a b
    refine hdet.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    obtain ⟨q, rfl⟩ := exists_coords_eq hy
    rw [matrixEntries_coords, matrixEntries_coords]
    exact (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv (f q)) i) j).trans
      (adjugate_apply _ i j)

/-- The inverse entries are the entries of the inverse matrix. -/
theorem sum_matrixEntries_inv_mul (hx : 0 < x.2) (i j : Fin n) :
    ∑ k, matrixEntries (fun p => (f p)⁻¹) x i k * matrixEntries f x k j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  obtain ⟨q, rfl⟩ := exists_coords_eq hx
  simp only [matrixEntries_coords]
  exact (Matrix.mul_apply.symm.trans (congrFun (congrFun (congrArg Subtype.val
    (inv_mul_cancel (f q))) i) j) : _)

/-- The entries times those of the inverse matrix. -/
theorem sum_matrixEntries_mul_inv (hx : 0 < x.2) (i j : Fin n) :
    ∑ k, matrixEntries f x i k * matrixEntries (fun p => (f p)⁻¹) x k j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  obtain ⟨q, rfl⟩ := exists_coords_eq hx
  simp only [matrixEntries_coords]
  exact (Matrix.mul_apply.symm.trans (congrFun (congrFun (congrArg Subtype.val
    (mul_inv_cancel (f q))) i) j) : _)

/-- The values of `g⁻¹ dg` on the axes. -/
theorem inv_mul_fderiv_apply (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x)
    (a : Fin 3) (i j : Fin n) :
    ((Matrix.of (matrixEntries f x))⁻¹ *
      Matrix.of (fderiv ℝ (matrixEntries f) x (coordAxis a))) i j = mcForm f i j x a := by
  have hinv : (Matrix.of (matrixEntries f x))⁻¹ =
      Matrix.of (matrixEntries (fun p => (f p)⁻¹) x) :=
    Matrix.inv_eq_left_inv (Matrix.ext fun i j => sum_matrixEntries_inv_mul hx i j)
  rw [hinv, Matrix.mul_apply, mcForm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ l, DifferentiableAt ℝ (fun y => matrixEntries f y l) x := differentiableAt_pi.1 hf
  simp [gradient, covector, fderiv_pi h1, fderiv_pi (differentiableAt_pi.1 (h1 k))]

/-- **The density is a sum of triple products.** -/
theorem cubicDensity_eq_sum_triple (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x) :
    cubicDensity f x = -(1 / 6) * ∑ i, ∑ j, ∑ k,
      mcForm f i j x ⬝ᵥ (mcForm f j k x ⨯₃ mcForm f k i x) := by
  set A : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun a => Matrix.of fun i j => mcForm f i j x a
  have hA : ∀ a, (Matrix.of (matrixEntries f x))⁻¹ *
      Matrix.of (fderiv ℝ (matrixEntries f) x (coordAxis a)) = A a := fun a =>
    Matrix.ext fun i j => inv_mul_fderiv_apply hx hf a i j
  have h0 := hA 0
  have h1 := hA 1
  have h2 := hA 2
  simp only [coordAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  simp only [cubicDensity, h0, h1, h2]
  have tr3 : ∀ a b c, (A a * (A b * A c)).trace = ∑ i, ∑ j, ∑ k,
      mcForm f i j x a * (mcForm f j k x b * mcForm f k i x c) := fun a b c => by
    simp only [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  have hs : ∑ i, ∑ j, ∑ k, mcForm f i j x ⬝ᵥ (mcForm f j k x ⨯₃ mcForm f k i x) =
      (A 0 * (A 1 * A 2)).trace - (A 0 * (A 2 * A 1)).trace +
        ((A 1 * (A 2 * A 0)).trace - (A 1 * (A 0 * A 2)).trace) +
          ((A 2 * (A 0 * A 1)).trace - (A 2 * (A 1 * A 0)).trace) := by
    simp only [tr3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [hs, mul_sub, Matrix.trace_sub]
  have c1 : (A 1 * (A 2 * A 0)).trace = (A 0 * (A 1 * A 2)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  have c2 : (A 2 * (A 0 * A 1)).trace = (A 0 * (A 1 * A 2)).trace := by
    rw [trace_mul_comm, mul_assoc]
  have c3 : (A 1 * (A 0 * A 2)).trace = (A 0 * (A 2 * A 1)).trace := by
    rw [trace_mul_comm, mul_assoc]
  have c4 : (A 2 * (A 1 * A 0)).trace = (A 0 * (A 2 * A 1)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  rw [c1, c2, c3, c4]
  ring

/-- The entries of the inverse of a differentiable map are differentiable. -/
theorem differentiableAt_matrixEntries_inv (hx : 0 < x.2)
    (hf : DifferentiableAt ℝ (matrixEntries f) x) (a b : Fin n) :
    DifferentiableAt ℝ (fun y => matrixEntries (fun p => (f p)⁻¹) y a b) x := by
  have hdet : DifferentiableAt ℝ (fun y =>
      ((Matrix.of (matrixEntries f y)).updateRow b (Pi.single a 1)).det) x := by
    simp only [Matrix.det_apply']
    refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).fun_mul ?_
    refine (HasFDerivAt.finsetProd fun i _ =>
      (DifferentiableAt.hasFDerivAt (𝕜 := ℝ) ?_)).differentiableAt
    by_cases hi : σ i = b
    · simp only [hi, Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hi, Matrix.of_apply]
      exact differentiableAt_pi.1 (differentiableAt_pi.1 hf _) _
  refine hdet.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_halfSpace.mem_nhds hx] with y hy
  obtain ⟨q, rfl⟩ := exists_coords_eq hy
  rw [matrixEntries_coords, matrixEntries_coords]
  exact (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv (f q)) a) b).trans
    (adjugate_apply _ a b)

/-- The differential of the inverse. -/
theorem gradient_matrixEntries_inv (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x)
    (a b : Fin n) :
    gradient (fun y => matrixEntries (fun p => (f p)⁻¹) y a b) x =
      -∑ l, mcForm f a l x * (fun _ => matrixEntries (fun p => (f p)⁻¹) x l b) := by
  have hU := isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx)
  set G : Fin n → Fin n → ℂ × ℝ → ℂ := fun a b y => matrixEntries f y a b
  set H : Fin n → Fin n → ℂ × ℝ → ℂ := fun a b y => matrixEntries (fun p => (f p)⁻¹) y a b
  have hGd : ∀ a b, DifferentiableAt ℝ (G a b) x := fun a b =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hf a) b
  have hHd : ∀ a b, DifferentiableAt ℝ (H a b) x := fun a b =>
    differentiableAt_matrixEntries_inv hx hf a b
  have e1 : ∀ l, (0 : Fin 3 → ℂ) =
      ∑ k, (H a k x • gradient (G k l) x + G k l x • gradient (H a k) x) := fun l => by
    rw [← gradient_const (x := x) ((1 : Matrix (Fin n) (Fin n) ℂ) a l),
      ← gradient_congr (f := fun y => ∑ k, H a k y * G k l y)
        (Filter.eventually_of_mem hU fun y hy => sum_matrixEntries_inv_mul hy a l),
      gradient_sum _ fun k _ => (hHd a k).fun_mul (hGd k l)]
    exact Finset.sum_congr rfl fun k _ => gradient_mul (hHd a k) (hGd k l)
  show gradient (H a b) x = -∑ l, mcForm f a l x * (fun _ => H l b x)
  funext c
  have e2 : ∀ l, mcForm f a l x c = -∑ k, G k l x * gradient (H a k) x c := fun l => by
    have := congrFun (e1 l) c
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib] at this
    simp only [mcForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eq_neg_of_add_eq_zero_left this.symm
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.mul_apply, e2, neg_mul, Finset.sum_neg_distrib,
    neg_neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ k, ∑ l, G k l x * gradient (H a k) x c * H l b x =
      gradient (H a k) x c * (1 : Matrix (Fin n) (Fin n) ℂ) k b := fun k => by
    rw [← sum_matrixEntries_mul_inv (f := f) hx k b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [G, H]; ring
  simp only [this, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **The structure equation.** -/
theorem curl_mcForm (hx : 0 < x.2) (hf : ContDiffOn ℝ 2 (matrixEntries f) {x | 0 < x.2})
    (i j : Fin n) :
    curl (mcForm f i j) x = -∑ k, mcForm f i k x ⨯₃ mcForm f k j x := by
  have hU := isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx)
  have hG : ∀ a b, ContDiffAt ℝ 2 (fun y => matrixEntries f y a b) x := fun a b =>
    contDiffAt_pi.1 (contDiffAt_pi.1 (hf.contDiffAt hU) a) b
  have hH : ∀ a b, ContDiffAt ℝ 2 (fun y => matrixEntries (fun p => (f p)⁻¹) y a b) x := fun a b =>
    contDiffAt_pi.1 (contDiffAt_pi.1 ((contDiffOn_matrixEntries_inv hf).contDiffAt hU) a) b
  set G : Fin n → Fin n → ℂ × ℝ → ℂ := fun a b y => matrixEntries f y a b
  set H : Fin n → Fin n → ℂ × ℝ → ℂ := fun a b y => matrixEntries (fun p => (f p)⁻¹) y a b
  have hGd : ∀ a b, DifferentiableAt ℝ (G a b) x := fun a b =>
    (hG a b).differentiableAt two_ne_zero
  have hHd : ∀ a b, DifferentiableAt ℝ (H a b) x := fun a b =>
    (hH a b).differentiableAt two_ne_zero
  have hgrad : ∀ a b, DifferentiableAt ℝ (gradient (G a b)) x := fun a b =>
    differentiableAt_pi.2 fun i => (((hG a b).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hcurl : curl (mcForm f i j) x = ∑ k, gradient (H i k) x ⨯₃ gradient (G k j) x := by
    have e : ∀ s : Finset (Fin n), curl (fun y => ∑ k ∈ s, H i k y • gradient (G k j) y) x =
        ∑ k ∈ s, gradient (H i k) x ⨯₃ gradient (G k j) x := fun s => by
      induction s using Finset.induction_on with
      | empty => funext l; fin_cases l <;> simp [curl, gradient_const]
      | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        rw [curl_add ((hHd i k).fun_smul (hgrad k j)) (DifferentiableAt.fun_sum fun l _ =>
          (hHd i l).fun_smul (hgrad l j)), curl_smul (hHd i k) (hgrad k j), curl_gradient (hG k j),
          smul_zero, add_zero, ih]
    exact e Finset.univ
  have hdH : ∀ a b, gradient (H a b) x = -∑ l, mcForm f a l x * (fun _ => H l b x) :=
    gradient_matrixEntries_inv hx (hf.differentiableOn two_ne_zero |>.differentiableAt hU)
  rw [hcurl]
  simp only [hdH]
  have hmul : ∀ (u : Fin 3 → ℂ) (c : ℂ), u * (fun _ => c) = c • u := fun u c =>
    funext fun a => mul_comm _ _
  simp only [hmul, LinearMap.map_neg₂, map_sum, LinearMap.map_smul₂, LinearMap.coe_sum,
    Finset.sum_apply, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  simp only [mcForm, map_sum, map_smul, G, H]

/-- **Invariance under an isometry that multiplies the map on the left by a constant.** -/
theorem mcForm_vecMul_jacobian (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace)
    (hf : DifferentiableAt ℝ (matrixEntries f) (coords (γ p))) (M : SL(n, ℂ))
    (h : ∀ᶠ q in 𝓝 p, f (γ q) = M * f q) (hf' : DifferentiableAt ℝ (matrixEntries f) (coords p))
    (i j : Fin n) :
    mcForm f i j (coords (γ p)) ᵥ* jacobian γ p = mcForm f i j (coords p) := by
  have hd : ∀ x', DifferentiableAt ℝ (matrixEntries f) x' →
      ∀ a b, DifferentiableAt ℝ (fun y => matrixEntries f y a b) x' := fun x' hx' a b =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hx' a) b
  have hg : ∀ k, gradient (fun y => matrixEntries f y k j) (coords (γ p)) ᵥ* jacobian γ p =
      ∑ l, M k l • gradient (fun y => matrixEntries f y l j) (coords p) := fun k => by
    rw [← gradient_comp γ p (hd _ hf k j), gradient_congr (g := fun y => ∑ l, M k l *
      matrixEntries f y l j) (eventually_nhds_coords (h.mono fun q hq => by
        simp only [coordinateMap_coords, matrixEntries_coords, hq]
        exact (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul M (f q)) k) j).trans
          Matrix.mul_apply)),
      gradient_sum _ fun l _ => (differentiableAt_const _).fun_mul (hd _ hf' l j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gradient_mul (differentiableAt_const _) (hd _ hf' l j), gradient_const, smul_zero,
      add_zero]
  have hsv : (∑ k, matrixEntries (fun p => (f p)⁻¹) (coords (γ p)) i k •
      gradient (fun y => matrixEntries f y k j) (coords (γ p))) ᵥ* jacobian γ p =
      ∑ k, matrixEntries (fun p => (f p)⁻¹) (coords (γ p)) i k •
        (gradient (fun y => matrixEntries f y k j) (coords (γ p)) ᵥ* jacobian γ p) := by
    rw [sum_vecMul]
    exact Finset.sum_congr rfl fun k _ => smul_vecMul _ _ _
  rw [mcForm, hsv, mcForm]
  simp only [hg, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, matrixEntries_coords, matrixEntries_coords, h.self_of_nhds,
    _root_.mul_inv_rev]
  congr 1
  calc _ = (((f p)⁻¹ * M⁻¹) * M : SL(n, ℂ)).1 i l := by
        exact (Matrix.mul_apply.symm.trans (congrFun (congrFun
          (Matrix.SpecialLinearGroup.coe_mul ((f p)⁻¹ * M⁻¹) M).symm i) l) : _)
    _ = _ := by rw [inv_mul_cancel_right]

/-- **The density times the cube of the height is invariant.** -/
theorem heightCube_mul_cubicDensity {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ moebius.range) (p : UpperHalfSpace)
    (hf : DifferentiableAt ℝ (matrixEntries f) (coords (γ p)))
    (hf' : DifferentiableAt ℝ (matrixEntries f) (coords p)) (M : SL(n, ℂ))
    (h : ∀ᶠ q in 𝓝 p, f (γ q) = M * f q) :
    heightCube (γ p) * cubicDensity f (coords (γ p)) =
      heightCube p * cubicDensity f (coords p) := by
  rw [cubicDensity_eq_sum_triple (x := coords (γ p)) (γ p).t_pos hf,
    cubicDensity_eq_sum_triple (x := coords p) p.t_pos hf', mul_left_comm,
    mul_left_comm (heightCube p)]
  refine congrArg _ ?_
  simp only [Finset.mul_sum, heightCube]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => t_pow_three_mul_triple_eq hγ
      (mcForm_vecMul_jacobian γ p hf M h hf' i j) (mcForm_vecMul_jacobian γ p hf M h hf' j k)
      (mcForm_vecMul_jacobian γ p hf M h hf' k i)

/-- **The density vanishes where `g⁻¹ dg` is triangular.** -/
theorem cubicDensity_eq_zero (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x)
    (h : ∀ i j, j < i → mcForm f i j x = 0) : cubicDensity f x = 0 := by
  rw [cubicDensity_eq_sum_triple hx hf, Finset.sum_eq_zero, mul_zero]
  intro i _
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : j < i
  · simp [h i j h1]
  by_cases h2 : k < j
  · simp [h j k h2]
  by_cases h3 : i < k
  · simp [h k i h3]
  obtain rfl : i = j := le_antisymm (not_lt.1 h1) ((not_lt.1 h2).trans (not_lt.1 h3))
  obtain rfl : i = k := le_antisymm (not_lt.1 h2) (not_lt.1 h3)
  simp

end FiniteTypeFoundations

end
