/-
The standard three-fold covering in the axis coordinates.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.AxisCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The fibres of the standard three-fold covering

In the coordinates `(z, θ)` the covering is `(z, θ) ↦ (z³ - 3 z, θ)`, and it maps the circle
`z₂ = 0` to itself by `a ↦ a³`.  A value of the cubic has three roots, except `± 2`, which have
one double root `∓ 1` and one simple root `± 2`.

## Main results

* `BranchedCover.contMDiff_cubicCover`, `BranchedCover.z₂_cubicCover_eq_zero_iff`.
* `BranchedCover.preimage_cubicCover_axisPoint`, `BranchedCover.natCard_preimage_cubicCover`.
* `BranchedCover.isLocalDiffeomorphAt_cubicCover_axisPoint`.
-/

open Metric Set Function Knot.OpenBook
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-! ### Complex coordinates -/

/-- The coordinates of the point in the direction of a pair. -/
theorem z₁_unitPoint {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    z₁ (unitPoint a b h).1 = ((pairLength a b)⁻¹ : ℝ) * a := by
  apply Complex.ext <;> simp [unitPoint, pt]

/-- The second coordinate of the point in the direction of a pair. -/
theorem z₂_unitPoint {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    z₂ (unitPoint a b h).1 = ((pairLength a b)⁻¹ : ℝ) * b := by
  apply Complex.ext <;> simp [unitPoint, pt]

/-- A point of the sphere is determined by its complex coordinates. -/
theorem eq_of_z₁_z₂ {x y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : z₁ x.1 = z₁ y.1) (h₂ : z₂ x.1 = z₂ y.1) : x = y :=
  Subtype.ext (by rw [← pt_z₁_z₂ x.1, h₁, h₂, pt_z₁_z₂])

/-- The first coordinate of the unnormalised covering. -/
def cubicNum (p : ℂ × ℂ) : ℂ :=
  p.1 ^ 3 - 3 * p.1 * (‖p.2‖ : ℂ) ^ 2

/-- The unnormalised covering. -/
def cubicPair (p : ℂ × ℂ) : ℂ × ℂ :=
  (cubicNum p, p.2 * (‖p.2‖ : ℂ) ^ 2)

/-- The first coordinate of the covering. -/
theorem z₁_cubicCover (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : z₁ (cubicCover x).1 =
    ((pairLength (cubicPair (z₁ x.1, z₂ x.1)).1 (cubicPair (z₁ x.1, z₂ x.1)).2)⁻¹ : ℝ) *
      (cubicPair (z₁ x.1, z₂ x.1)).1 :=
  z₁_unitPoint _

/-- The second coordinate of the covering. -/
theorem z₂_cubicCover (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : z₂ (cubicCover x).1 =
    ((pairLength (cubicPair (z₁ x.1, z₂ x.1)).1 (cubicPair (z₁ x.1, z₂ x.1)).2)⁻¹ : ℝ) *
      (cubicPair (z₁ x.1, z₂ x.1)).2 :=
  z₂_unitPoint _

/-- The unnormalised covering is smooth. -/
theorem contDiff_cubicPair : ContDiff ℝ ∞ cubicPair := by
  have h : ContDiff ℝ ∞ fun p : ℂ × ℂ => (‖p.2‖ : ℂ) ^ 2 := by
    simp only [← Complex.ofReal_pow]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_snd.norm_sq ℂ)
  exact ((contDiff_fst.pow 3).sub ((contDiff_const.mul contDiff_fst).mul h)).prodMk
    (contDiff_snd.mul h)

/-- The projection of nonzero pairs to the sphere is smooth. -/
theorem contDiffAt_inv_pairLength_smul_pt {v : ℂ × ℂ} (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => (pairLength v.1 v.2)⁻¹ • pt v.1 v.2) v := by
  have hpos : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 ≠ 0 := by rcases hv with h | h <;> positivity
  have hs : ContDiff ℝ ∞ fun v : ℂ × ℂ => ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 :=
    (contDiff_fst.norm_sq ℂ).add (contDiff_snd.norm_sq ℂ)
  have h1 : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => (pairLength v.1 v.2)⁻¹) v :=
    (hs.contDiffAt.sqrt hpos).inv (pairLength_pos hv).ne'
  have h2 : ContDiff ℝ ∞ (fun v : ℂ × ℂ => pt v.1 v.2) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [pt] <;> simp
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  exact h1.smul h2.contDiffAt

/-- The covering as a map into `ℝ⁴`. -/
theorem coe_cubicCover (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : (cubicCover x).1 =
    (pairLength (cubicPair (z₁ x.1, z₂ x.1)).1 (cubicPair (z₁ x.1, z₂ x.1)).2)⁻¹ •
      pt (cubicPair (z₁ x.1, z₂ x.1)).1 (cubicPair (z₁ x.1, z₂ x.1)).2 :=
  rfl

/-- The covering is smooth. -/
theorem contMDiff_cubicCover : ContMDiff (𝓡 3) (𝓡 3) ∞ cubicCover := by
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      cubicPair (z₁ x.1, z₂ x.1) :=
    contDiff_cubicPair.contMDiff.comp (contMDiff_z₁.prodMk_space contMDiff_z₂)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x => (cubicCover x).1 := by
    intro x
    rw [show (fun x => (cubicCover x).1) =
      (fun v : ℂ × ℂ => (pairLength v.1 v.2)⁻¹ • pt v.1 v.2) ∘
        fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
          cubicPair (z₁ x.1, z₂ x.1) from funext coe_cubicCover]
    exact ((contDiffAt_inv_pairLength_smul_pt (v := cubicPair (z₁ x.1, z₂ x.1))
      (cubicCover_ne_zero x)).contMDiffAt).comp x (hP x)
  exact hf.codRestrict_sphere fun x => (cubicCover x).2

/-- The covering is continuous. -/
theorem continuous_cubicCover : Continuous cubicCover :=
  contMDiff_cubicCover.continuous

/-- The circle `z₂ = 0` is the preimage of itself. -/
theorem z₂_cubicCover_eq_zero_iff {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    z₂ (cubicCover x).1 = 0 ↔ z₂ x.1 = 0 := by
  rw [z₂_cubicCover, mul_eq_zero]
  simp [cubicPair, cubicNum, (pairLength_pos (cubicCover_ne_zero x)).ne']

/-- On the circle `z₂ = 0` the covering is `a ↦ a³`. -/
theorem z₁_cubicCover_of_z₂_eq_zero {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hx : z₂ x.1 = 0) :
    z₁ (cubicCover x).1 = z₁ x.1 ^ 3 := by
  have h1 : ‖z₁ x.1‖ = 1 := mem_axis_iff_norm_z₁.1 hx
  rw [z₁_cubicCover]
  simp [cubicPair, cubicNum, hx, pairLength, h1]

/-- A point over axis coordinates has axis coordinates with the same angle. -/
theorem preimage_cubicCover_axisPoint (W : ℂ) (θ : ℝ) :
    cubicCover ⁻¹' {axisPoint (W, θ)} = (fun z => axisPoint (z, θ)) '' {z | cubic z = W} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_image, mem_ofPred_eq]
  constructor
  · intro hx
    have hz : z₂ x.1 ≠ 0 := fun h => z₂_axisPoint_ne_zero (W, θ)
      (by rw [← hx]; exact z₂_cubicCover_eq_zero_iff.2 h)
    obtain ⟨⟨z, φ⟩, rfl⟩ := exists_axisPoint_eq hz
    rw [cubicCover_axisPoint] at hx
    obtain ⟨h1, k, hk⟩ := axisPoint_eq_iff.1 hx
    simp only at h1 hk
    exact ⟨z, h1, by rw [hk, axisPoint_add_int_mul_two_pi]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [cubicCover_axisPoint, hz]

/-- At a fixed angle the axis coordinates are injective. -/
theorem injective_axisPoint_left (θ : ℝ) : Injective fun z => axisPoint (z, θ) :=
  fun _ _ h => (axisPoint_eq_iff.1 h).1

/-! ### Roots of the cubic -/

/-- The cubic less its value at a root, factored. -/
theorem cubic_sub_eq (r z : ℂ) :
    cubic z - cubic r = (z - r) * (z ^ 2 + r * z + r ^ 2 - 3) := by
  rw [cubic, cubic]
  ring

/-- The roots of a value of the cubic, from one root and a square root. -/
theorem cubic_eq_iff {r d z : ℂ} (hd : d ^ 2 = 12 - 3 * r ^ 2) :
    cubic z = cubic r ↔ z = r ∨ z = (-r + d) / 2 ∨ z = (-r - d) / 2 := by
  have h : cubic z - cubic r = (z - r) * ((z - (-r + d) / 2) * (z - (-r - d) / 2)) := by
    rw [cubic_sub_eq]
    linear_combination (z - r) / 4 * hd
  rw [← sub_eq_zero, h, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The cubic takes the values `∓ 2` at `± 1` and `± 2` at `± 2`. -/
theorem cubic_special :
    cubic 1 = -2 ∧ cubic (-1) = 2 ∧ cubic 2 = 2 ∧ cubic (-2) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [cubic]

/-- The roots of the value `2`. -/
theorem cubic_eq_two_iff {z : ℂ} : cubic z = 2 ↔ z = -1 ∨ z = 2 := by
  rw [show (2 : ℂ) = cubic 2 from cubic_special.2.2.1.symm,
    cubic_eq_iff (d := 0) (by norm_num)]
  norm_num [cubic]
  tauto

/-- The roots of the value `-2`. -/
theorem cubic_eq_neg_two_iff {z : ℂ} : cubic z = -2 ↔ z = 1 ∨ z = -2 := by
  rw [show (-2 : ℂ) = cubic (-2) from cubic_special.2.2.2.symm,
    cubic_eq_iff (d := 0) (by norm_num)]
  norm_num [cubic]
  tauto

/-- The cubic takes every value. -/
theorem exists_cubic_eq (W : ℂ) : ∃ z, cubic z = W := by
  obtain ⟨s, hs⟩ := Complex.cos_surjective (W / 2)
  exact ⟨2 * Complex.cos (s / 3), by
    rw [cubic_two_mul_cos, show 3 * (s / 3) = s by ring, hs]; ring⟩

/-- A value other than `± 2` has three roots. -/
theorem ncard_cubic_eq {W : ℂ} (h₁ : W ≠ 2) (h₂ : W ≠ -2) : {z | cubic z = W}.ncard = 3 := by
  obtain ⟨r, hr⟩ := exists_cubic_eq W
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (12 - 3 * r ^ 2) two_pos
  have hset : {z | cubic z = W} = {r, (-r + d) / 2, (-r - d) / 2} := by
    ext z
    simp [← hr, cubic_eq_iff hd]
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : (r - 2) * (r + 2) = 0 := by linear_combination (1 / 3 : ℂ) * hd
    rcases mul_eq_zero.1 this with h | h
    · exact h₁ (by rw [← hr, sub_eq_zero.1 h]; exact cubic_special.2.2.1)
    · exact h₂ (by rw [← hr, eq_neg_of_add_eq_zero_left h]; exact cubic_special.2.2.2)
  have hr1 : ∀ e : ℂ, e ^ 2 = d ^ 2 → r ≠ (-r + e) / 2 := by
    intro e he h
    have : (r - 1) * (r + 1) = 0 := by
      linear_combination (3 * r + e) / 6 * h + (1 / 12 : ℂ) * he + (1 / 12 : ℂ) * hd
    rcases mul_eq_zero.1 this with h | h
    · exact h₂ (by rw [← hr, sub_eq_zero.1 h]; exact cubic_special.1)
    · exact h₁ (by rw [← hr, eq_neg_of_add_eq_zero_left h]; exact cubic_special.2.1)
  rw [hset, Set.ncard_eq_three]
  refine ⟨_, _, _, hr1 d rfl, by simpa [sub_eq_add_neg] using hr1 (-d) (neg_sq d), ?_, rfl⟩
  intro h
  exact hd0 (by linear_combination h)

/-- Off the two branch circles the covering has three sheets. -/
theorem natCard_preimage_cubicCover {y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hy : y ∉ cubicBranch) :
    Nat.card (cubicCover ⁻¹' {y}) = 3 := by
  rw [Nat.card_coe_set_eq]
  by_cases hz : z₂ y.1 = 0
  · have hA : ‖z₁ y.1‖ = 1 := mem_axis_iff_norm_z₁.1 hz
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z₁ y.1) three_pos
    have ha0 : a ≠ 0 := fun h => by simp [← ha, h] at hA
    have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    set ζ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
    have hset : {b : ℂ | b ^ 3 = z₁ y.1} = (fun i : Fin 3 => a * ζ ^ (i : ℕ)) '' univ := by
      ext b
      simp only [mem_ofPred_eq, image_univ, mem_range]
      constructor
      · intro hb
        obtain ⟨i, hi, hbi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := b / a)
          (by rw [div_pow, hb, ha, div_self (ha ▸ pow_ne_zero 3 ha0)])
        exact ⟨⟨i, hi⟩, by rw [hbi, mul_div_cancel₀ _ ha0]⟩
      · rintro ⟨i, rfl⟩
        rw [mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, hζ.pow_eq_one, one_pow, mul_one, ha]
    have hinj : InjOn (fun i : Fin 3 => a * ζ ^ (i : ℕ)) univ := fun i _ j _ h =>
      Fin.ext (hζ.pow_inj i.2 j.2 (mul_left_cancel₀ ha0 h))
    have hn : ∀ b : ℂ, b ^ 3 = z₁ y.1 → ‖b‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
      intro b hb
      have h3 : ‖b‖ ^ 3 = 1 := by rw [← norm_pow, hb, hA]
      rw [(pow_eq_one_iff_of_nonneg (norm_nonneg b) (by norm_num)).1 h3]
      norm_num
    have hfib : (fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => z₁ x.1) ''
        (cubicCover ⁻¹' {y}) = {b | b ^ 3 = z₁ y.1} := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage, mem_singleton_iff] at hx
        have hx0 : z₂ x.1 = 0 := z₂_cubicCover_eq_zero_iff.1 (by rw [hx]; exact hz)
        show z₁ x.1 ^ 3 = z₁ y.1
        rw [← z₁_cubicCover_of_z₂_eq_zero hx0, hx]
      · intro hb
        refine ⟨⟨pt b 0, pt_mem_sphere (hn b hb)⟩, ?_, z₁_pt b 0⟩
        have h0 : z₂ (pt b 0) = 0 := z₂_pt b 0
        refine eq_of_z₁_z₂ ?_ ?_
        · rw [z₁_cubicCover_of_z₂_eq_zero h0]
          exact (z₁_pt b 0).symm ▸ hb
        · rw [hz]
          exact z₂_cubicCover_eq_zero_iff.2 h0
    have hxinj : InjOn (fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => z₁ x.1)
        (cubicCover ⁻¹' {y}) := fun x hx x' hx' h =>
      eq_of_z₁_z₂ h (by
        rw [mem_preimage, mem_singleton_iff] at hx hx'
        rw [z₂_cubicCover_eq_zero_iff.1 (by rw [hx]; exact hz),
          (z₂_cubicCover_eq_zero_iff (x := x')).1 (by rw [hx']; exact hz)])
    rw [← hxinj.ncard_image, hfib, hset, hinj.ncard_image, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · obtain ⟨⟨W, θ⟩, rfl⟩ := exists_axisPoint_eq hz
    rw [preimage_cubicCover_axisPoint, ncard_image_of_injective _ (injective_axisPoint_left θ)]
    refine ncard_cubic_eq ?_ ?_ <;> rintro rfl
    · exact hy (.inl ⟨θ, rfl⟩)
    · exact hy (.inr ⟨θ, rfl⟩)

/-! ### The covering as a local diffeomorphism -/

/-- Off the critical circles the covering is a local diffeomorphism at points with `z₂ ≠ 0`. -/
theorem isLocalDiffeomorphAt_cubicCover_axisPoint {q : ℂ × ℝ} (hq : q.1 ^ 2 ≠ 1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ cubicCover (axisPoint q) := by
  set T : ℂ × ℝ → ℂ × ℝ := fun q => (cubic q.1, q.2) with hT
  have hTd : ContDiff ℝ ∞ T := by
    unfold T cubic
    exact ((contDiff_fst.pow 3).sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have h0 : 3 * q.1 ^ 2 - 3 ≠ 0 := fun h => hq (by linear_combination h / 3)
  have hd : HasFDerivAt T
      (((3 * q.1 ^ 2 - 3) • (1 : ℂ →L[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ)) q := by
    have h1 : HasDerivAt cubic (3 * q.1 ^ 2 - 3) q.1 := by
      have := ((hasDerivAt_id q.1).pow 3).sub ((hasDerivAt_id q.1).const_mul (3 : ℂ))
      show HasDerivAt (fun z : ℂ => z ^ 3 - 3 * z) _ _
      simpa [Pi.sub_def] using! this
    exact (h1.complexToReal_fderiv.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) T q) := by
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine ⟨fun a b hab => ?_, fun b => ⟨((3 * q.1 ^ 2 - 3)⁻¹ * b.1, b.2), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      exact Prod.ext (mul_left_cancel₀ h0 h1) h2
    · refine Prod.ext ?_ rfl
      show (3 * q.1 ^ 2 - 3) * ((3 * q.1 ^ 2 - 3)⁻¹ * b.1) = b.1
      rw [mul_inv_cancel_left₀ h0]
  have hq0 : axisPoint q ∈ (axisCoords q.2).target :=
    (axisCoords q.2).map_source' ⟨mem_univ _, by simp [Real.pi_pos]⟩
  have hinv : (axisCoords q.2).symm (axisPoint q) = q :=
    (axisCoords q.2).left_inv' ⟨mem_univ _, by simp [Real.pi_pos]⟩
  have h1 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (axisCoords q.2).symm (axisPoint q) :=
    (axisCoords q.2).symm.isLocalDiffeomorphAt _ _ _ hq0
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ T q :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hTd.contMDiff y) hbij
  obtain ⟨Φ, hΦ, heq⟩ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (axisPoint ∘ T ∘ (axisCoords q.2).symm) (axisPoint q) := by
    have h12 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (T ∘ (axisCoords q.2).symm)
        (axisPoint q) := IsLocalDiffeomorphAt.comp (hg := hinv.symm ▸ h2) (hf := h1)
    exact IsLocalDiffeomorphAt.comp (hg := isLocalDiffeomorph_axisPoint _) (hf := h12)
  refine ⟨{
    toPartialEquiv := Φ.toPartialEquiv.restr (axisCoords q.2).target
    open_source := Φ.open_source.inter (axisCoords q.2).open_target
    open_target := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (axisCoords q.2).open_target
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }, ⟨hΦ, hq0⟩, ?_⟩
  rintro y ⟨hyΦ, hy⟩
  show cubicCover y = Φ y
  rw [← heq hyΦ]
  show cubicCover y = axisPoint (T ((axisCoords q.2).symm y))
  conv_lhs => rw [← (axisCoords q.2).right_inv' hy]
  exact cubicCover_axisPoint _

end BranchedCover
