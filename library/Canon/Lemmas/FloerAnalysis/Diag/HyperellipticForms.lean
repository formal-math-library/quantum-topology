/-
The holomorphic one-forms of a hyperelliptic surface, and generic divisors on it.
-/
import Canon.Lemmas.FloerAnalysis.Diag.FormPrimitives
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Holomorphic forms on hyperelliptic surfaces

A hyperelliptic surface is described by two affine pieces `y ^ 2 = p x` and `v ^ 2 = q u`, glued
by `u = 1 / x`, `v = y u ^ (g + 1)`.  The forms `x ^ k dx / y`, `k < g`, are holomorphic, and their
determinant at `g` points is a Vandermonde determinant.  So no sphere passes through a divisor of
points with distinct values of `x` and with `y ≠ 0`, and any finite set of points is moved to such
points by a diffeomorphism.

## Main results

* `FloerAnalysis.Diag.IsHyperellipticModel.eq_apply_zero`: spheres through generic divisors are
  constant.
* `FloerAnalysis.Diag.IsHyperellipticModel.exists_diffeomorph_forall_eq_apply_zero`: finitely
  many points can be put in general position.
-/

open Filter Set Topology Function Polynomial

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The functions `x`, `y` map the open piece `U` holomorphically to the smooth affine curve
`y ^ 2 = p x`. -/
structure IsAffinePiece (p : ℂ[X]) (x y : S → ℂ) (U : Set S) : Prop where
  /-- The piece is open. -/
  isOpen : IsOpen U
  /-- The function `x` is holomorphic on the piece. -/
  mdifferentiableAt_x : ∀ t ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x t
  /-- The function `y` is holomorphic on the piece. -/
  mdifferentiableAt_y : ∀ t ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) y t
  /-- The equation of the curve. -/
  sq_eq : ∀ t ∈ U, y t ^ 2 = p.eval (x t)
  /-- The polynomial has simple roots. -/
  derivative_ne_zero : ∀ z, p.eval z = 0 → p.derivative.eval z ≠ 0

/-- The coefficient of the form `A(x) dx / y = 2 A(x) dy / p'(x)` in the charts. -/
def pieceForm (p A : ℂ[X]) (x y : S → ℂ) (t : S) : ℂ :=
  if y t = 0 then 2 * A.eval (x t) / p.derivative.eval (x t) * coordDeriv y t
  else A.eval (x t) / y t * coordDeriv x t

variable [IsManifold 𝓘(ℂ) ω S] {p : ℂ[X]} {x y : S → ℂ} {U : Set S}

/-- The differential of the equation of an affine piece. -/
theorem IsAffinePiece.two_mul_coordDeriv (h : IsAffinePiece p x y U) {t : S} (ht : t ∈ U) :
    2 * y t * coordDeriv y t = p.derivative.eval (x t) * coordDeriv x t := by
  have h1 := coordDeriv_congr (G := fun z => y z * y z) (G' := (fun w => p.eval w) ∘ x) (t := t)
    (by filter_upwards [h.isOpen.mem_nhds ht] with z hz; rw [← pow_two, h.sq_eq z hz]; rfl)
  rw [coordDeriv_mul (h.mdifferentiableAt_y t ht) (h.mdifferentiableAt_y t ht),
    coordDeriv_comp p.differentiableAt (h.mdifferentiableAt_x t ht), p.deriv] at h1
  linear_combination h1

/-- The form of an affine piece is locally a holomorphic function times a differential. -/
theorem IsAffinePiece.exists_mul_coordDeriv (h : IsAffinePiece p x y U) (A : ℂ[X]) {s : S}
    (hs : s ∈ U) :
    ∃ F G : S → ℂ, ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F t ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t ∧ pieceForm p A x y t = F t * coordDeriv G t := by
  have hU : ∀ᶠ t in 𝓝 s, t ∈ U := h.isOpen.mem_nhds hs
  by_cases hy : y s = 0
  · have hp : p.derivative.eval (x s) ≠ 0 :=
      h.derivative_ne_zero _ (by rw [← h.sq_eq s hs, hy, zero_pow two_ne_zero])
    refine ⟨(fun w => 2 * A.eval w / p.derivative.eval w) ∘ x, y, ?_⟩
    have hne : ∀ᶠ t in 𝓝 s, p.derivative.eval (x t) ≠ 0 :=
      ((p.derivative.continuous.continuousAt).comp
        (h.mdifferentiableAt_x s hs).continuousAt).eventually_ne hp
    filter_upwards [hU, hne] with t ht hpt
    refine ⟨(mdifferentiableAt_iff_differentiableAt.2 ?_).comp t (h.mdifferentiableAt_x t ht),
      h.mdifferentiableAt_y t ht, ?_⟩
    · exact ((differentiableAt_const _).mul A.differentiableAt).div p.derivative.differentiableAt
        hpt
    · unfold pieceForm
      split_ifs with hyt
      · rfl
      · rw [Function.comp_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hyt hpt]
        linear_combination -A.eval (x t) * h.two_mul_coordDeriv ht
  · refine ⟨fun t => ((fun w => A.eval w) ∘ x) t * ((fun w : ℂ => w⁻¹) ∘ y) t, x, ?_⟩
    filter_upwards [hU, (h.mdifferentiableAt_y s hs).continuousAt.eventually_ne hy] with t ht hyt
    refine ⟨((mdifferentiableAt_iff_differentiableAt.2 A.differentiableAt).comp t
      (h.mdifferentiableAt_x t ht)).mul ((mdifferentiableAt_iff_differentiableAt.2
        (differentiableAt_inv hyt)).comp t (h.mdifferentiableAt_y t ht)),
      h.mdifferentiableAt_x t ht, ?_⟩
    simp [pieceForm, hyt, div_eq_mul_inv]

/-- The functions `x`, `y` on `U₀` and `u`, `v` on `U₁` describe `S` as a hyperelliptic surface
of genus `g`. -/
structure IsHyperellipticModel (g : ℕ) (p q : ℂ[X]) (x y u v : S → ℂ) (U₀ U₁ : Set S) :
    Prop where
  /-- The piece over the finite values of `x`. -/
  left : IsAffinePiece p x y U₀
  /-- The piece over the non-zero values of `x`. -/
  right : IsAffinePiece q u v U₁
  /-- The two pieces cover the surface. -/
  cover : U₀ ∪ U₁ = univ
  /-- The two polynomials correspond. -/
  eval_eq : ∀ z : ℂ, z ≠ 0 → q.eval z = z ^ (2 * g + 2) * p.eval z⁻¹
  /-- The first coordinates correspond. -/
  mul_eq_one : ∀ t ∈ U₀ ∩ U₁, u t * x t = 1
  /-- The second coordinates correspond. -/
  eq_mul_pow : ∀ t ∈ U₀ ∩ U₁, v t = y t * u t ^ (g + 1)
  /-- Off the branch points `x` is a coordinate. -/
  coordDeriv_ne_zero : ∀ t ∈ U₀, y t ≠ 0 → coordDeriv x t ≠ 0
  /-- There is a point off the branch points. -/
  exists_ne_zero : ∃ t ∈ U₀, y t ≠ 0

namespace IsHyperellipticModel

variable {g : ℕ} {q : ℂ[X]} {u v : S → ℂ} {U₀ U₁ : Set S}

/-- The two expressions of the form `x ^ k dx / y` agree on the overlap. -/
theorem pieceForm_eq (h : IsHyperellipticModel g p q x y u v U₀ U₁) {k m : ℕ}
    (hkm : k + m + 1 = g) {t : S} (h₀ : t ∈ U₀) (h₁ : t ∈ U₁) :
    pieceForm q (-X ^ m) u v t = pieceForm p (X ^ k) x y t := by
  have hux := h.mul_eq_one t ⟨h₀, h₁⟩
  have hv := h.eq_mul_pow t ⟨h₀, h₁⟩
  have hu0 : u t ≠ 0 := fun h0 => by simp [h0] at hux
  have hx : x t = (u t)⁻¹ := eq_inv_of_mul_eq_one_right hux
  have hU := (h.left.isOpen.inter h.right.isOpen).mem_nhds ⟨h₀, h₁⟩
  have hxinv : x =ᶠ[𝓝 t] (fun w : ℂ => w⁻¹) ∘ u := by
    filter_upwards [hU] with z hz
    exact eq_inv_of_mul_eq_one_right (h.mul_eq_one z hz)
  have hx' : coordDeriv x t = -(u t ^ 2)⁻¹ * coordDeriv u t := by
    rw [coordDeriv_congr hxinv,
      coordDeriv_comp (differentiableAt_inv hu0) (h.right.mdifferentiableAt_x t h₁), deriv_inv]
  unfold pieceForm
  by_cases hy : y t = 0
  · have hv0 : v t = 0 := by simp [hv, hy]
    have hp0 : p.eval (u t)⁻¹ = 0 := by
      rw [← hx, ← h.left.sq_eq t h₀, hy, zero_pow two_ne_zero]
    have hp : p.derivative.eval (u t)⁻¹ ≠ 0 := h.left.derivative_ne_zero _ hp0
    have hq : q.derivative.eval (u t) = -(u t ^ (2 * g)) * p.derivative.eval (u t)⁻¹ := by
      have h1 : HasDerivAt (fun z => q.eval z) (q.derivative.eval (u t)) (u t) := q.hasDerivAt _
      have h2 := (hasDerivAt_pow (2 * g + 2) (u t)).fun_mul
        ((p.hasDerivAt (u t)⁻¹).comp (u t) (hasDerivAt_inv hu0))
      rw [h1.unique (h2.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hu0] with z hz using h.eval_eq z hz))]
      simp only [Function.comp_apply, hp0, mul_zero, zero_add]
      field_simp
      ring
    have hv' : coordDeriv v t = coordDeriv y t * u t ^ (g + 1) := by
      have he : v =ᶠ[𝓝 t] fun z => y z * ((fun w : ℂ => w ^ (g + 1)) ∘ u) z := by
        filter_upwards [hU] with z hz
        exact h.eq_mul_pow z hz
      rw [coordDeriv_congr he, coordDeriv_mul (h.left.mdifferentiableAt_y t h₀)
        ((mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_pow _)).comp t
          (h.right.mdifferentiableAt_x t h₁)), hy]
      simp
    rw [if_pos hv0, if_pos hy, hq, hv', hx]
    subst hkm
    simp only [eval_neg, eval_pow, eval_X, inv_pow]
    field_simp
    ring
  · have hv0 : v t ≠ 0 := by rw [hv]; exact mul_ne_zero hy (pow_ne_zero _ hu0)
    rw [if_neg hv0, if_neg hy, hv, hx', hx]
    subst hkm
    simp only [eval_neg, eval_pow, eval_X, inv_pow]
    field_simp
    ring

/-- A hyperelliptic surface has primitive systems of the forms `x ^ k dx / y`, `k < g`. -/
theorem exists_isPrimitiveSystem (h : IsHyperellipticModel g p q x y u v U₀ U₁) (k : Fin g) :
    ∃ H : S → S → ℂ, IsPrimitiveSystem H ∧ ∀ t ∈ U₀, y t ≠ 0 →
      coordDeriv (H t) t = x t ^ (k : ℕ) / y t * coordDeriv x t := by
  classical
  obtain ⟨m, hkm⟩ : ∃ m, (k : ℕ) + m + 1 = g := ⟨g - 1 - k, by omega⟩
  set ξ : S → ℂ := fun t =>
    if t ∈ U₀ then pieceForm p (X ^ (k : ℕ)) x y t else pieceForm q (-X ^ m) u v t with hξdef
  have hξ : ∀ t ∈ U₁, ξ t = pieceForm q (-X ^ m) u v t := fun t ht => by
    by_cases h₀ : t ∈ U₀
    · simp [hξdef, h₀, h.pieceForm_eq hkm h₀ ht]
    · simp [hξdef, h₀]
  obtain ⟨H, hH, hH'⟩ := FloerAnalysis.Diag.exists_isPrimitiveSystem (ξ := ξ) fun s => by
    rcases (h.cover.ge (mem_univ s) : s ∈ U₀ ∨ s ∈ U₁) with hs | hs
    · obtain ⟨F, G, hFG⟩ := h.left.exists_mul_coordDeriv (X ^ (k : ℕ)) hs
      refine ⟨F, G, ?_⟩
      filter_upwards [hFG, h.left.isOpen.mem_nhds hs] with t ⟨h1, h2, h3⟩ ht
      exact ⟨h1, h2, by simp [hξdef, ht, ← h3]⟩
    · obtain ⟨F, G, hFG⟩ := h.right.exists_mul_coordDeriv (-X ^ m) hs
      refine ⟨F, G, ?_⟩
      filter_upwards [hFG, h.right.isOpen.mem_nhds hs] with t ⟨h1, h2, h3⟩ ht
      exact ⟨h1, h2, (hξ t ht).trans h3⟩
  refine ⟨H, hH, fun t ht hy => ?_⟩
  simp [hH' t, hξdef, ht, pieceForm, hy]

/-- There are as many points as one likes with distinct values of `x` and off the branch
points. -/
theorem exists_injective_comp (h : IsHyperellipticModel g p q x y u v U₀ U₁) (n : ℕ) :
    ∃ b : Fin n → S, (∀ i, b i ∈ U₀ ∧ y (b i) ≠ 0) ∧ Injective fun i => x (b i) := by
  obtain ⟨t, ht, hy⟩ := h.exists_ne_zero
  set c := chartAt ℂ t
  have hmem := mem_chart_source ℂ t
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) t
  have hgood : ∀ᶠ z in 𝓝 t, z ∈ U₀ ∧ y z ≠ 0 :=
    Filter.Eventually.and (h.left.isOpen.mem_nhds ht)
      ((h.left.mdifferentiableAt_y t ht).continuousAt.eventually_ne hy)
  have hd : ∀ᶠ z in 𝓝 (c t), z ∈ c.target ∧ (c.symm z ∈ U₀ ∧ y (c.symm z) ≠ 0) := by
    have hct := c.continuousAt_symm (c.map_source hmem)
    rw [ContinuousAt, c.left_inv hmem] at hct
    exact Filter.Eventually.and (c.open_target.mem_nhds (c.map_source hmem))
      (hct.eventually hgood)
  have han : AnalyticAt ℂ (x ∘ c.symm) (c t) := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 (hd.mono fun z hz => ?_)
    have := differentiableAt_comp_symm hc (c.map_target hz.1)
      (h.left.mdifferentiableAt_x _ hz.2.1)
    rwa [c.right_inv hz.1] at this
  have hmap := han.hasStrictDerivAt.map_nhds_eq (h.coordDeriv_ne_zero t ht hy)
  have himg : (x ∘ c.symm) '' {z | z ∈ c.target ∧ (c.symm z ∈ U₀ ∧ y (c.symm z) ≠ 0)} ∈
      𝓝 ((x ∘ c.symm) (c t)) := hmap ▸ image_mem_map hd
  have hinf := infinite_of_mem_nhds _ himg
  have : Infinite _ := hinf.to_subtype
  let emb := fun i : Fin n => Infinite.natEmbedding
    ((x ∘ c.symm) '' {z | z ∈ c.target ∧ (c.symm z ∈ U₀ ∧ y (c.symm z) ≠ 0)}) (i : ℕ)
  choose z hz hzx using fun i => (emb i).2
  refine ⟨fun i => c.symm (z i), fun i => (hz i).2, fun i j hij => ?_⟩
  have he : emb i = emb j := Subtype.ext ((hzx i).symm.trans (hij.trans (hzx j)))
  exact Fin.val_injective ((Infinite.natEmbedding _).injective he)

section

omit [IsManifold 𝓘(ℂ) ω S]

variable [RiemannSurface S] [Nonempty S]

/-- A sphere through `g` points with distinct values of `x`, none of them a branch point, is
constant. -/
theorem eq_apply_zero
    (h : IsHyperellipticModel g p q x y u v U₀ U₁) {a : Fin g → S} (ha : ∀ i, a i ∈ U₀)
    (hy : ∀ i, y (a i) ≠ 0) (hinj : Injective fun i => x (a i))
    {f f' : ℂ → SymmetricProductSpace S g} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f)
    (hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f') (hff' : ∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹)
    (h0 : f 0 = SymmetricProductSpace.mk a) (z : ℂ) : f z = f 0 := by
  choose H hH hH' using h.exists_isPrimitiveSystem
  refine eq_apply_zero_of_det_ne_zero hH ?_ hf hf' hff' h0 z
  have he : (Matrix.of fun i k => deriv (H i (a k) ∘ (chartAt ℂ (a k)).symm)
      (chartAt ℂ (a k) (a k))) = Matrix.of fun i k =>
        (coordDeriv x (a k) / y (a k)) * (Matrix.vandermonde fun j => x (a j)).transpose i k := by
    ext i k
    refine (hH' i (a k) (ha k) (hy k)).trans ?_
    simp [Matrix.vandermonde_apply]
    ring
  rw [he, Matrix.det_mul_row, Matrix.det_transpose]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ =>
    div_ne_zero (h.coordDeriv_ne_zero _ (ha k) (hy k)) (hy k))
    (Matrix.det_vandermonde_ne_zero_iff.2 hinj)

/-- Finitely many points are carried, by a diffeomorphism that preserves every orientation, to
points in general position: no non-constant sphere passes through a divisor of `g` distinct
points among the preimages. -/
theorem exists_diffeomorph_forall_eq_apply_zero [ConnectedSpace S]
    (h : IsHyperellipticModel g p q x y u v U₀ U₁) {P : Set S} (hP : P.Finite) :
    ∃ ψ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) S, o.Preserves o ψ) ∧
      ∀ a : Fin g → S, Injective a → (∀ i, ψ (a i) ∈ P) →
        ∀ f f' : ℂ → SymmetricProductSpace S g,
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f' →
          (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a →
          ∀ z, f z = f 0 := by
  obtain ⟨n, e, he, her⟩ := hP.fin_param
  obtain ⟨b, hb, hbx⟩ := h.exists_injective_comp n
  obtain ⟨ψ, hψ, -, hψo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (M := S) (by simp [Complex.finrank_real_complex]) isOpen_univ
    isPreconnected_univ (fun z _ => BoundarylessManifold.isInteriorPoint) (x := b) (y := e)
    (fun i j hij => hbx (congrArg x hij)) he (fun _ => mem_univ _) (fun _ => mem_univ _)
  refine ⟨ψ, hψo, fun a ha haP f f' hf hf' hff' h0 => ?_⟩
  have hab : ∀ i, ∃ j, a i = b j := fun i => by
    obtain ⟨j, hj⟩ := her.ge (haP i)
    exact ⟨j, ψ.injective (hj.symm.trans (hψ j).symm)⟩
  choose j hj using hab
  refine h.eq_apply_zero (fun i => hj i ▸ (hb _).1) (fun i => hj i ▸ (hb _).2) ?_ hf hf' hff' h0
  intro i i' hii
  apply ha
  rw [hj i, hj i']
  exact congrArg b (hbx (by simpa [hj] using hii))

end

end IsHyperellipticModel

end FloerAnalysis.Diag
