import Canon.Geometry.Manifold.Complex.SymmetricDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Filter Set TopologicalSpace ComplexManifold ComplexConjugate
open scoped Manifold Topology ContDiff

namespace ComplexManifold.Sanity

/-- A holomorphic germ on `ℂ` has a representative differentiable near `p`. -/
lemma exists_rep {p : ℂ} (φ : holomorphicGerms ℂ p) :
    ∃ f : ℂ → ℂ, (∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) ∧ (f : Germ (𝓝 p) ℂ) = φ := by
  obtain ⟨f, hf, h⟩ := φ.2
  exact ⟨f, hf.mono fun x hx ↦ hx.differentiableAt, h⟩

/-- The derivative at `p` of a germ at `p`. -/
noncomputable def germDeriv (p : ℂ) (φ : Germ (𝓝 p) ℂ) : ℂ :=
  Quotient.liftOn' φ (fun f ↦ deriv f p) fun _ _ h ↦ Filter.EventuallyEq.deriv_eq h

/-- The tangent vector `d/dz` at `p ∈ ℂ`. -/
noncomputable def ddz (p : ℂ) : HolomorphicTangentSpace ℂ p where
  toFun φ := germDeriv p φ.1
  map_add' φ ψ := by
    obtain ⟨f, hf, hφ⟩ := exists_rep φ
    obtain ⟨g, hg, hψ⟩ := exists_rep ψ
    show germDeriv p (φ.1 + ψ.1) = germDeriv p φ.1 + germDeriv p ψ.1
    rw [← hφ, ← hψ]
    show deriv (fun y ↦ f y + g y) p = deriv f p + deriv g p
    exact deriv_add hf.self_of_nhds hg.self_of_nhds
  map_smul' c φ := by
    obtain ⟨f, hf, hφ⟩ := exists_rep φ
    show germDeriv p (((fun _ ↦ c : ℂ → ℂ) : Germ (𝓝 p) ℂ) * φ.1) = c * germDeriv p φ.1
    rw [← hφ]
    show deriv (fun y ↦ c * f y) p = c * deriv f p
    exact deriv_const_mul c hf.self_of_nhds
  map_one_eq_zero' := by
    show deriv (fun _ : ℂ ↦ (1 : ℂ)) p = 0
    exact deriv_const p 1
  leibniz' φ ψ := by
    obtain ⟨f, hf, hφ⟩ := exists_rep φ
    obtain ⟨g, hg, hψ⟩ := exists_rep ψ
    show germDeriv p (φ.1 * ψ.1) =
      Germ.value φ.1 * germDeriv p ψ.1 + Germ.value ψ.1 * germDeriv p φ.1
    rw [← hφ, ← hψ]
    show deriv (f * g) p = f p * deriv g p + g p * deriv f p
    rw [(hf.self_of_nhds.hasDerivAt.mul hg.self_of_nhds.hasDerivAt).deriv]
    ring

/-- The germ of the coordinate `z` at `p`. -/
noncomputable def coord (p : ℂ) : holomorphicGerms ℂ p :=
  ⟨((id : ℂ → ℂ) : Germ (𝓝 p) ℂ), id, Eventually.of_forall fun _ ↦ mdifferentiableAt_id, rfl⟩

lemma ddz_coord (p : ℂ) : ddz p (coord p) = 1 := by
  show deriv (id : ℂ → ℂ) p = 1
  exact deriv_id p

lemma ddz_ne_zero (p : ℂ) : ddz p ≠ 0 := fun h ↦ by
  have := ddz_coord p
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

/-- `T_p ℂ` is one-dimensional over `ℂ`: every derivation is `D(z) · d/dz` (Hadamard's lemma
`f = f(p) + (z - p) · dslope f p`). -/
theorem finrank_holomorphicTangentSpace_complex (p : ℂ) :
    Module.finrank ℂ (HolomorphicTangentSpace ℂ p) = 1 := by
  rw [finrank_eq_one_iff_of_nonzero' (ddz p) (ddz_ne_zero p)]
  intro D
  refine ⟨D (coord p), Derivation.ext fun φ ↦ ?_⟩
  obtain ⟨f, hf, hφ⟩ := exists_rep φ
  have hs : {x | DifferentiableAt ℂ f x} ∈ 𝓝 p := hf
  have hd : DifferentiableOn ℂ (dslope f p) {x | DifferentiableAt ℂ f x} :=
    (Complex.differentiableOn_dslope hs).mpr fun x hx ↦ hx.differentiableWithinAt
  have hg : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ (dslope f p) y :=
    hf.eventually_nhds.mono fun y hy ↦ hd.differentiableAt hy
  let G : holomorphicGerms ℂ p :=
    ⟨((dslope f p : ℂ → ℂ) : Germ (𝓝 p) ℂ), dslope f p,
      hg.mono fun y h ↦ h.mdifferentiableAt, rfl⟩
  have key : φ = algebraMap ℂ _ (f p) + (coord p - algebraMap ℂ _ p) * G := by
    apply Subtype.ext
    rw [← hφ]
    show (f : Germ (𝓝 p) ℂ) =
      ((fun x ↦ f p + (x - p) * dslope f p x : ℂ → ℂ) : Germ (𝓝 p) ℂ)
    congr 1
    funext x
    have := sub_smul_dslope f p x
    rw [smul_eq_mul] at this
    linear_combination -this
  rw [Derivation.smul_apply]
  show D (coord p) * germDeriv p φ.1 = D φ
  rw [← hφ]
  show D (coord p) * deriv f p = D φ
  rw [key, map_add, D.map_algebraMap, zero_add, D.leibniz, map_sub, D.map_algebraMap, sub_zero]
  show D (coord p) * deriv f p = (p - p) * D G + dslope f p p * D (coord p)
  rw [sub_self, zero_mul, zero_add, dslope_same, mul_comm]

/-- In complex dimension `0` the tangent space is `0`: every holomorphic germ on `ℂ⁰` is
constant. -/
theorem subsingleton_holomorphicTangentSpace_zero (p : Fin 0 → ℂ) :
    Subsingleton (HolomorphicTangentSpace (Fin 0 → ℂ) p) := by
  refine ⟨fun D D' ↦ Derivation.ext fun φ ↦ ?_⟩
  obtain ⟨f, -, hφ⟩ := φ.2
  have : φ = algebraMap ℂ _ (f p) := by
    apply Subtype.ext
    rw [← hφ]
    show (f : Germ (𝓝 p) ℂ) = ((fun _ ↦ f p : (Fin 0 → ℂ) → ℂ) : Germ (𝓝 p) ℂ)
    congr 1
    funext x
    rw [Subsingleton.elim x p]
  rw [this, D.map_algebraMap, D'.map_algebraMap]

/-- `z ↦ -z` is an automorphism of the complex manifold `ℂ`. -/
theorem neg_mem_holomorphicAutomorphismGroup :
    Equiv.neg ℂ ∈ holomorphicAutomorphismGroup ℂ ℂ :=
  ⟨mdifferentiable_iff_differentiable.mpr differentiable_neg,
    mdifferentiable_iff_differentiable.mpr differentiable_neg⟩

/-- Complex conjugation as a permutation of `ℂ`. -/
def conjPerm : Equiv.Perm ℂ :=
  Function.Involutive.toPerm (conj : ℂ → ℂ) fun z ↦ Complex.conj_conj z

/-- Complex conjugation, a diffeomorphism and an isometry of `ℂ`, is not holomorphic. -/
theorem conjPerm_notMem_holomorphicAutomorphismGroup :
    conjPerm ∉ holomorphicAutomorphismGroup ℂ ℂ := by
  rintro ⟨h, -⟩
  have hd : DifferentiableAt ℂ (conj : ℂ → ℂ) 0 := (h 0).differentiableAt
  have hL := (hd.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE.hasFDerivAt (x := (0 : ℂ)))
  have e1 : fderiv ℂ (conj : ℂ → ℂ) 0 1 = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hL
  have eI : fderiv ℂ (conj : ℂ → ℂ) 0 Complex.I = -Complex.I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hL
  have hI : fderiv ℂ (conj : ℂ → ℂ) 0 Complex.I = Complex.I := by
    have := (fderiv ℂ (conj : ℂ → ℂ) 0).map_smul Complex.I 1
    simpa [e1] using this
  rw [eI] at hI
  norm_num [Complex.ext_iff] at hI

/-- The involution of an open `U ⊆ ℂ` given by `g` with `g ∘ g = id` on `U`. -/
def involPerm (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U) (hg : ∀ z ∈ U, g (g z) = z) :
    Equiv.Perm U where
  toFun z := ⟨g z, hU z z.2⟩
  invFun z := ⟨g z, hU z z.2⟩
  left_inv z := Subtype.ext (hg z z.2)
  right_inv z := Subtype.ext (hg z z.2)

lemma involPerm_mem (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U)
    (hg : ∀ z ∈ U, g (g z) = z) (hd : ∀ z ∈ U, ContDiffAt ℂ ∞ g z) :
    involPerm U g hU hg ∈ holomorphicAutomorphismGroup ℂ U := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (involPerm U g hU hg) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro z
    have := (contMDiffAt_subtype_iff (U := U) (f := g) (x := z)
      (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ∞)).mpr
      (contMDiffAt_iff_contDiffAt.mpr (hd z z.2))
    exact this
  have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (involPerm U g hU hg) := hc.mdifferentiable (by simp)
  exact ⟨h, h⟩

/-- `z ↦ -z` is a holomorphic symmetry at `0` of a `(-1)`-stable open `U ∋ 0`. -/
lemma neg_isHolomorphicSymmetryAt (U : Opens ℂ) (hU : ∀ z ∈ U, -z ∈ U) (h0 : (0 : ℂ) ∈ U) :
    IsHolomorphicSymmetryAt ℂ (⟨0, h0⟩ : U)
      (involPerm U (fun z ↦ -z) hU fun z _ ↦ neg_neg z) := by
  refine ⟨involPerm_mem _ _ _ _ fun z _ ↦ contDiff_neg.contDiffAt,
    Equiv.ext fun z ↦ Subtype.ext ?_, Subtype.ext neg_zero,
    Eventually.of_forall fun z hz ↦ Subtype.ext ?_⟩
  · show -(-(z : ℂ)) = z
    exact neg_neg _
  · have := congrArg Subtype.val hz
    change -(z : ℂ) = z at this
    change (z : ℂ) = 0
    linear_combination -this / 2

/-- The Möbius involution `z ↦ (a - z) / (1 - ā z)` of the unit disc, swapping `a, 0`. -/
noncomputable def mobius (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

lemma normSq_one_sub_conj_mul (a z : ℂ) : Complex.normSq (1 - conj a * z) =
    Complex.normSq (a - z) + (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma normSq_lt_one_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : Complex.normSq z < 1 := by
  rw [mem_ball_zero_iff] at hz
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

lemma mobius_den_ne_zero {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have := normSq_one_sub_conj_mul a z
  rw [h, map_zero] at this
  nlinarith [Complex.normSq_nonneg (a - z), normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]

lemma mobius_mem {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mobius a z ∈ Metric.ball (0 : ℂ) 1 := by
  have hpos : 0 < Complex.normSq (1 - conj a * z) :=
    Complex.normSq_pos.mpr (mobius_den_ne_zero ha hz)
  have key : Complex.normSq (mobius a z) < 1 := by
    rw [mobius, map_div₀, div_lt_one hpos, normSq_one_sub_conj_mul]
    nlinarith [normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (mobius a z), Complex.sq_norm (mobius a z)]

lemma mobius_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : mobius a (mobius a z) = z := by
  have hd := mobius_den_ne_zero ha hz
  have h1 := mobius_den_ne_zero ha ha
  have e1 : 1 - conj a * mobius a z = (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  have e2 : a - mobius a z = z * (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  show (a - mobius a z) / (1 - conj a * mobius a z) = z
  rw [e1, e2, div_eq_iff (div_ne_zero h1 hd), mul_div_assoc]

lemma contDiffAt_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ContDiffAt ℂ ∞ (mobius a) z := by
  show ContDiffAt ℂ ∞ (fun w ↦ (a - w) / (1 - conj a * w)) z
  exact (contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (mobius_den_ne_zero ha hz)

/-- The open unit disc is a bounded symmetric domain (`Hol` is transitive through the
Möbius involutions, and `z ↦ -z` is a symmetry at `0`). -/
theorem isBoundedSymmetricDomain_ball : IsBoundedSymmetricDomain (Metric.ball (0 : ℂ) 1) := by
  let U : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m (a : U) : Equiv.Perm U := involPerm U (mobius a) (fun z hz ↦ mobius_mem a.2 hz)
    (fun z hz ↦ mobius_mobius a.2 hz)
  have hm (a : U) : m a ∈ holomorphicAutomorphismGroup ℂ U :=
    involPerm_mem _ _ _ _ fun z hz ↦ contDiffAt_mobius a.2 hz
  refine ⟨⟨Metric.isOpen_ball, Metric.isConnected_ball one_pos, fun x y ↦ ⟨m y * m x,
    mul_mem (hm y) (hm x), Subtype.ext ?_⟩, ⟨⟨0, Metric.mem_ball_self one_pos⟩, _,
    neg_isHolomorphicSymmetryAt U (fun z hz ↦ ?_) (Metric.mem_ball_self one_pos)⟩⟩,
    Metric.isBounded_ball⟩
  · show mobius y (mobius x x) = y
    simp [mobius]
  · show -z ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hz

/-- The open unit disc `{z : ℂ | |z| < 1}` is a symmetric domain: Milne, Introduction to Shimura
varieties, p. 10, Example: Bounded symmetric domains (the disc `D₁`). -/
theorem isSymmetricDomain_ball : IsSymmetricDomain (Metric.ball (0 : ℂ) 1) :=
  isBoundedSymmetricDomain_ball.1

/-- `ℂ` is a symmetric domain under the source's definition (translations-by-reflection
`z ↦ x + y - z` make `Hol(ℂ)` transitive, `z ↦ -z` is a symmetry at `0`), but it is not bounded. -/
theorem isSymmetricDomain_univ_and_not_bounded :
    IsSymmetricDomain (univ : Set ℂ) ∧ ¬ IsBoundedSymmetricDomain (univ : Set ℂ) := by
  let U : Opens ℂ := ⟨univ, isOpen_univ⟩
  refine ⟨⟨isOpen_univ, isConnected_univ, fun x y ↦ ?_, ⟨⟨0, mem_univ _⟩, _,
    neg_isHolomorphicSymmetryAt U (fun z _ ↦ mem_univ _) (mem_univ _)⟩⟩,
    fun h ↦ NormedSpace.unbounded_univ (𝕜 := ℂ) (E := ℂ) h.2⟩
  refine ⟨involPerm U (fun z ↦ (x : ℂ) + y - z) (fun _ _ ↦ mem_univ _)
    (fun z _ ↦ by show (x : ℂ) + y - ((x : ℂ) + y - z) = z; ring), involPerm_mem _ _ _ _
    fun z _ ↦ (contDiff_const.sub contDiff_id).contDiffAt, Subtype.ext ?_⟩
  show (x : ℂ) + y - x = y
  ring

/-- `ℂ ∖ ℝ` (open, homogeneous, with symmetries, but disconnected) is not a symmetric domain. -/
theorem not_isSymmetricDomain_im_ne_zero : ¬ IsSymmetricDomain {z : ℂ | z.im ≠ 0} := by
  intro h
  obtain ⟨z, -, h1, h2⟩ := h.isConnected.isPreconnected {z | 0 < z.im} {z | z.im < 0}
    (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const)
    (fun z hz ↦ (Ne.lt_or_gt hz).elim Or.inr Or.inl)
    ⟨Complex.I, show Complex.I.im ≠ 0 by simp, show 0 < Complex.I.im by simp⟩
    ⟨-Complex.I, show (-Complex.I).im ≠ 0 by simp, show (-Complex.I).im < 0 by simp⟩
  exact lt_asymm (show (0 : ℝ) < z.im from h1) (show z.im < 0 from h2)

/-- The empty set is not a symmetric domain (it has no point at which to have a symmetry). -/
theorem not_isSymmetricDomain_empty : ¬ IsSymmetricDomain (∅ : Set ℂ) := fun h ↦ by
  obtain ⟨p, -⟩ := h.exists_isHolomorphicSymmetryAt
  exact p.2

/-- The identity is not a holomorphic symmetry at `0` of `ℂ`: `0` is not an isolated fixed point. -/
theorem one_not_isHolomorphicSymmetryAt_zero :
    ¬ IsHolomorphicSymmetryAt ℂ (0 : ℂ) (1 : Equiv.Perm ℂ) := by
  rintro ⟨-, -, -, h⟩
  have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x = 0 := nhdsWithin_le_nhds (h.mono fun x hx ↦ hx rfl)
  obtain ⟨x, hx, hx'⟩ := (h1.and self_mem_nhdsWithin).exists
  exact hx' hx

end ComplexManifold.Sanity
