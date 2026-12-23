/-
The swept surface is a surface with the plat as its edge.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Model
import Canon.Lemmas.Knot.SurfaceLocal

/-!
# The swept surface is a spanning surface

The two equations of the standard surface are independent along its edge, and the first one is
regular on the surface.  Between two saddles the twisted surface is the image of the standard one
under a diffeomorphism, elsewhere it is the standard one.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.isCompact_surface`
* `Knot.SliceRibbon.Lisca.Chessboard.isSurfaceAt_surface`,
  `Knot.SliceRibbon.Lisca.Chessboard.isSurfaceWithEdgeAt_surface`: the local conditions.
* `Knot.SliceRibbon.Lisca.Chessboard.isSpanningSurface_surface`: a link with the image of the
  edge is spanned by the surface when this is connected.
-/

open scoped ContDiff Manifold Topology
open Set Filter Real

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### The cups -/

theorem cupFall_le_sq {z : ℝ} (h : z ^ 2 ≤ 1) : cupFall z ≤ z ^ 2 := by
  have h1 := Canon.PlatModel.one_sub_heightCutoff_pos z
  have h2 : 0 ≤ Canon.PlatModel.heightCutoff (z ^ 2) :=
    mul_nonneg (sq_nonneg z) (smoothTransition.nonneg _)
  rw [cupFall, Canon.PlatModel.verticalStretch, inv_pow, sq_sqrt h1.le]
  have h3 : 1 - z ^ 2 ≤ (1 - Canon.PlatModel.heightCutoff (z ^ 2))⁻¹ * (1 - z ^ 2) :=
    le_mul_of_one_le_left (by linarith) ((one_le_inv₀ h1).2 (by linarith))
  linarith

theorem sq_eq_one_of_cupFall_eq_one {z : ℝ} (h : cupFall z = 1) : z ^ 2 = 1 := by
  rcases lt_or_ge |z| (1 / 2) with hz | hz
  · have : z ^ 2 < 1 := by nlinarith [sq_abs z, abs_nonneg z]
    linarith [cupFall_le_sq this.le]
  · rwa [cupFall_of_half_le hz] at h

theorem hasDerivAt_cupFall_of_sq_eq_one {z : ℝ} (h : z ^ 2 = 1) :
    HasDerivAt cupFall (2 * z) z := by
  refine ((hasDerivAt_pow 2 z).congr_of_eventuallyEq ?_).congr_deriv (by simp)
  have hz : 1 / 2 < |z| := by nlinarith [sq_abs z, abs_nonneg z]
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz] with w hw
  exact cupFall_of_half_le hw.le

/-! ### The equations of the standard surface -/

theorem level_eq_zero_cases {p : EuclideanSpace ℝ (Fin 3)} (h : level n p = 0) :
    (1 + pattern n (p 2)) * p 0 ≠ 0 ∨ (1 - pattern n (p 2)) * p 1 ≠ 0 ∨
      (p 0 = 0 ∧ p 1 = 0 ∧ pattern n (p 2) = 0) := by
  by_contra hc
  simp only [not_or, not_not, mul_eq_zero] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  rw [level] at h
  rcases h0 with e | e <;> rcases h1 with e' | e'
  · linarith
  · rw [e'] at h
    nlinarith
  · rw [e] at h
    nlinarith
  · rw [e, e'] at h
    exact h2 ⟨e, e', by linarith⟩

theorem hasDerivAt_level_line (p v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => level n (p + t • v))
      (deriv (pattern n) (p 2) * v 2 / 2 * ((1 - p 0 ^ 2) + (1 - p 1 ^ 2)) -
        (1 + pattern n (p 2)) * p 0 * v 0 + (1 - pattern n (p 2)) * p 1 * v 1) 0 := by
  have hc : ∀ j, HasDerivAt (fun t : ℝ => (p + t • v) j) (v j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (p j)
  have hD : HasDerivAt (fun t : ℝ => pattern n ((p + t • v) 2))
      (deriv (pattern n) (p 2) * v 2) 0 :=
    (((contDiff_pattern n).differentiable (by simp)) (p 2)).hasDerivAt.comp_of_eq 0 (hc 2)
      (by simp)
  have h := ((((hD.const_add 1).div_const 2).mul (((hc 0).pow 2).const_sub 1)).sub
    (((hD.const_sub 1).div_const 2).mul (((hc 1).pow 2).const_sub 1)))
  refine h.congr_deriv ?_
  simp
  ring

theorem fderiv_level_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (level n) p v =
      deriv (pattern n) (p 2) * v 2 / 2 * ((1 - p 0 ^ 2) + (1 - p 1 ^ 2)) -
        (1 + pattern n (p 2)) * p 0 * v 0 + (1 - pattern n (p 2)) * p 1 * v 1 := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := (((contDiff_level n).differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)
  exact h.unique (hasDerivAt_level_line p v)

theorem fderiv_rim_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rim n) p v = 2 * p 0 * v 0 + 2 * p 1 * v 1 +
      deriv cupFall (platHeight n (p 2)) * (v 2 / (5 * (n + 2))) := by
  have hc : ∀ j, HasDerivAt (fun t : ℝ => (p + t • v) j) (v j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (p j)
  have hz : HasDerivAt (fun t : ℝ => platHeight n ((p + t • v) 2)) (v 2 / (5 * (n + 2))) 0 :=
    ((hc 2).sub_const _).div_const _
  have hf : HasDerivAt (fun t : ℝ => cupFall (platHeight n ((p + t • v) 2)))
      (deriv cupFall (platHeight n (p 2)) * (v 2 / (5 * (n + 2)))) 0 :=
    ((contDiff_cupFall.differentiable (by simp)) (platHeight n (p 2))).hasDerivAt.comp_of_eq 0 hz
      (by simp)
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := (((contDiff_rim n).differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)
  refine h.unique ?_
  refine (((((hc 0).pow 2).add ((hc 1).pow 2)).add hf).sub_const 2).congr_deriv ?_
  simp

theorem exists_fderiv_level_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (h : level n p = 0) :
    ∃ v, fderiv ℝ (level n) p v ≠ 0 := by
  rcases level_eq_zero_cases h with h0 | h1 | ⟨e0, e1, e2⟩
  · exact ⟨!₂[1, 0, 0], by simpa [fderiv_level_apply] using h0⟩
  · exact ⟨!₂[0, 1, 0], by simpa [fderiv_level_apply] using h1⟩
  · refine ⟨!₂[0, 0, 1], ?_⟩
    obtain ⟨k, hk, hk'⟩ := pattern_eq_zero_iff.1 e2
    rw [fderiv_level_apply, e0, e1, hk', (hasDerivAt_pattern hk).deriv]
    rcases neg_one_pow_eq_or ℝ (n - k) with e | e <;> simp [e]

theorem deriv_pattern_of_notMem {u : ℝ} (h : u ∉ Icc (-(3 / 2) : ℝ) (n + 2)) :
    deriv (pattern n) u = 0 ∧ (pattern n u = 1 ∨ pattern n u = -1) := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · refine ⟨((hasDerivAt_const u ((-1 : ℝ) ^ n)).congr_of_eventuallyEq ?_).deriv, ?_⟩
    · filter_upwards [Iio_mem_nhds (show u < -(1 / 4) by linarith)] with w hw
      exact pattern_of_le hw.le
    · rw [pattern_of_le (by linarith)]
      exact neg_one_pow_eq_or ℝ n
  · refine ⟨((hasDerivAt_const u (-1 : ℝ)).congr_of_eventuallyEq ?_).deriv,
      Or.inr (pattern_of_ge (by linarith))⟩
    filter_upwards [Ioi_mem_nhds (show (n : ℝ) + 1 / 4 < u by linarith)] with w hw
    exact pattern_of_ge hw.le

theorem exists_fderiv_rim_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (h : level n p = 0)
    (hr : rim n p = 0) :
    ∃ w, fderiv ℝ (level n) p w = 0 ∧ fderiv ℝ (rim n) p w ≠ 0 := by
  by_cases hu : p 2 ∈ Icc (-(3 / 2) : ℝ) (n + 2)
  · rw [rim_eq_of_mem_Icc hu] at hr
    rw [level] at h
    have hx : p 0 ^ 2 = 1 := by linear_combination -h + (1 - pattern n (p 2)) / 2 * hr
    have hy : p 1 ^ 2 = 1 := by linear_combination hr - hx
    refine ⟨!₂[(1 - pattern n (p 2)) * p 1, (1 + pattern n (p 2)) * p 0, 0], ?_, ?_⟩
    · rw [fderiv_level_apply]
      simp
      ring
    · rw [fderiv_rim_apply]
      simp
      intro e
      have hxy : p 0 * p 1 = 0 := by linear_combination e / 4
      rcases mul_eq_zero.1 hxy with e0 | e0 <;> simp [e0] at hx hy
  obtain ⟨hd, hp⟩ := deriv_pattern_of_notMem hu
  have hcases : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 + cupFall (platHeight n (p 2)) = 2 → b ^ 2 = 1 →
      a ≠ 0 ∨ deriv cupFall (platHeight n (p 2)) ≠ 0 := by
    intro a b hab hb
    by_contra hc
    simp only [not_or, not_not] at hc
    have hfall : cupFall (platHeight n (p 2)) = 1 := by
      rw [hc.1] at hab
      linarith
    have hz := sq_eq_one_of_cupFall_eq_one hfall
    rw [(hasDerivAt_cupFall_of_sq_eq_one hz).deriv] at hc
    have h0 : platHeight n (p 2) = 0 := by linarith [hc.2]
    rw [h0] at hz
    norm_num at hz
  have hd0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [rim, sub_eq_zero] at hr
  rcases hp with e | e
  · have hx : p 0 ^ 2 = 1 := by
      rw [level, e] at h
      linarith
    rcases hcases (a := p 1) (b := p 0) (by linarith) hx with h1 | h1
    · exact ⟨!₂[0, 1, 0], by simp [fderiv_level_apply, e], by simp [fderiv_rim_apply, h1]⟩
    · exact ⟨!₂[0, 0, 1], by simp [fderiv_level_apply, hd],
        by simp [fderiv_rim_apply, h1, hd0]⟩
  · have hy : p 1 ^ 2 = 1 := by
      rw [level, e] at h
      linarith
    rcases hcases (a := p 0) (b := p 1) hr hy with h1 | h1
    · exact ⟨!₂[1, 0, 0], by simp [fderiv_level_apply, e], by simp [fderiv_rim_apply, h1]⟩
    · exact ⟨!₂[0, 0, 1], by simp [fderiv_level_apply, hd],
        by simp [fderiv_rim_apply, h1, hd0]⟩

/-! ### The standard surface -/

theorem isSurfaceAt_standard {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardSurface n \ standardEdge n) :
    IsSurfaceAt (standardSurface n) p := by
  obtain ⟨⟨hl, hr⟩, hne⟩ := hp
  obtain ⟨v, hv⟩ := exists_fderiv_level_ne_zero hl
  refine isSurfaceAt_of_levelSet (U := {q | rim n q < 0})
    (isOpen_lt (contDiff_rim n).continuous continuous_const)
    (hr.lt_of_ne fun e => hne ⟨hl, e⟩) (contDiff_level n).contMDiff.contMDiffOn ?_ ?_
  · rw [mfderiv_eq_fderiv]
    intro e
    exact hv (by rw [show fderiv ℝ (level n) p = 0 from e]; rfl)
  · ext q
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

theorem isSurfaceWithEdgeAt_standard {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardEdge n) :
    IsSurfaceWithEdgeAt (standardSurface n) (standardEdge n) p := by
  obtain ⟨v, hv⟩ := exists_fderiv_level_ne_zero hp.1
  obtain ⟨w, hw, hw'⟩ := exists_fderiv_rim_ne_zero hp.1 hp.2
  refine isSurfaceWithEdgeAt_of_levelSet (U := univ) isOpen_univ (mem_univ p)
    (f := level n) (h := fun q => -rim n q) (v := v) (w := w)
    (contDiff_level n).contMDiff.contMDiffOn (contDiff_rim n).neg.contMDiff.contMDiffOn ?_ ?_ ?_
    ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact hv
  · rw [mfderiv_eq_fderiv]
    exact hw
  · rw [mfderiv_eq_fderiv, fderiv_fun_neg]
    exact fun e => hw' (neg_eq_zero.1 e)
  · ext q
    simp [standardSurface]
  · ext q
    simp [standardEdge]

/-! ### The twisted surface -/

/-- A point lies in the interior of a slab with turns or off all of them. -/
theorem slab_or_notMem (n : ℕ) (u : ℝ) :
    (∃ i < n, u ∈ Ioo ((i : ℝ) + 1 / 4) (i + 3 / 4)) ∨
      u ∈ ⋂ i ∈ Finset.range n, (Icc ((i : ℝ) + 1 / 3) (i + 2 / 3))ᶜ := by
  by_cases h : ∃ i < n, u ∈ Ioo ((i : ℝ) + 1 / 4) (i + 3 / 4)
  · exact Or.inl h
  · refine Or.inr (mem_iInter₂.2 fun i hi hu => h ⟨i, Finset.mem_range.1 hi, ?_⟩)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Near each point the surface and its edge are the images of the standard ones under one
diffeomorphism. -/
theorem exists_local_standard (c : Fin n → ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
        (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ p ∈ U ∧
      surface n c ∩ U = ψ '' standardSurface n ∩ U ∧ edge n c ∩ U = ψ '' standardEdge n ∩ U := by
  rcases slab_or_notMem n (p 2) with ⟨i, _, hi⟩ | h
  · refine ⟨bandMap n c i, {q | q 2 ∈ Ioo ((i : ℝ) + 1 / 4) (i + 3 / 4)},
      isOpen_Ioo.preimage (by fun_prop), hi, ?_, ?_⟩ <;>
      ext q <;> simp only [mem_inter_iff, and_congr_left_iff] <;> intro hq
    · exact (mem_surface_iff_of_slab ⟨by linarith [hq.1], hq.2⟩).1
    · exact (mem_surface_iff_of_slab ⟨by linarith [hq.1], hq.2⟩).2
  · refine ⟨Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞,
      {q | q 2 ∈ ⋂ i ∈ Finset.range n, (Icc ((i : ℝ) + 1 / 3) (i + 2 / 3))ᶜ},
      (isOpen_biInter_finset fun _ _ => isClosed_Icc.isOpen_compl).preimage (by fun_prop), h,
      ?_, ?_⟩ <;>
      ext q <;> simp only [mem_inter_iff, and_congr_left_iff, Diffeomorph.coe_refl, image_id] <;>
      intro hq
    · exact (mem_surface_iff_of_notMem fun i hi hm =>
        mem_iInter₂.1 hq i (Finset.mem_range.2 hi) (Ioo_subset_Icc_self hm)).1
    · exact (mem_surface_iff_of_notMem fun i hi hm =>
        mem_iInter₂.1 hq i (Finset.mem_range.2 hi) (Ioo_subset_Icc_self hm)).2

theorem isSurfaceAt_surface {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ surface n c \ edge n c) :
    IsSurfaceAt (surface n c) p := by
  obtain ⟨ψ, U, hU, hpU, hS, hE⟩ := exists_local_standard c p
  obtain ⟨q, hq, rfl⟩ := (hS.subset ⟨hp.1, hpU⟩).1
  refine ((isSurfaceAt_standard ⟨hq, fun he => hp.2 ?_⟩).image ψ le_rfl).of_inter_eq hU hpU hS.symm
  exact (hE.symm.subset ⟨mem_image_of_mem _ he, hpU⟩).1

theorem isSurfaceWithEdgeAt_surface {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ edge n c) :
    IsSurfaceWithEdgeAt (surface n c) (edge n c) p := by
  obtain ⟨ψ, U, hU, hpU, hS, hE⟩ := exists_local_standard c p
  obtain ⟨q, hq, rfl⟩ := (hE.subset ⟨hp, hpU⟩).1
  exact ((isSurfaceWithEdgeAt_standard hq).image ψ le_rfl).of_inter_eq hU hpU hS.symm hE.symm

theorem standardSurface_bounds {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ standardSurface n) :
    p 0 ^ 2 ≤ 2 ∧ p 1 ^ 2 ≤ 2 ∧ |platHeight n (p 2)| ≤ 2 := by
  have h0 := sq_nonneg (p 0)
  have h1 := sq_nonneg (p 1)
  have hf := cupFall_nonneg (platHeight n (p 2))
  have hr := h.2
  rw [rim] at hr
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra hc
  rw [cupFall_of_half_le (z := platHeight n (p 2)) (by linarith)] at hr
  nlinarith [sq_abs (platHeight n (p 2)), abs_nonneg (platHeight n (p 2))]

theorem isCompact_standardSurface (n : ℕ) : IsCompact (standardSurface n) := by
  have hd : (0 : ℝ) < 5 * (n + 2) := by positivity
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (contDiff_level n).continuous continuous_const).inter
      (isClosed_le (contDiff_rim n).continuous continuous_const)
  · refine isBounded_iff_forall_norm_le.2 ⟨√(4 + (2 * (5 * (n + 2)) + (n + 1)) ^ 2), fun p hp => ?_⟩
    obtain ⟨h0, h1, h2⟩ := standardSurface_bounds hp
    rw [EuclideanSpace.norm_eq]
    refine sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [platHeight, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le] at h2
    have : p 2 ^ 2 ≤ (2 * (5 * (n + 2)) + (n + 1)) ^ 2 := by
      rw [sq_le_sq]
      rw [abs_of_nonneg (a := 2 * (5 * ((n : ℝ) + 2)) + (n + 1)) (by positivity), abs_le]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      constructor <;> linarith [h2.1, h2.2]
    linarith

theorem isCompact_surface (n : ℕ) (c : Fin n → ℤ) : IsCompact (surface n c) := by
  have h : surface n c =
      (standardSurface n ∩ {p | ∀ i < n, p 2 ∉ Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3)}) ∪
        ⋃ i ∈ Finset.range n,
          bandMap n c i '' standardSurface n ∩ {p | p 2 ∈ Icc ((i : ℝ) + 1 / 3) (i + 2 / 3)} := by
    ext p
    simp only [mem_union, mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · intro hp
      by_cases h : ∀ i < n, p 2 ∉ Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3)
      · exact Or.inl ⟨(mem_surface_iff_of_notMem h).1.1 hp, h⟩
      · push Not at h
        obtain ⟨i, hi, hm⟩ := h
        exact Or.inr ⟨i, hi, (mem_surface_iff_of_slab
          ⟨by linarith [hm.1], by linarith [hm.2]⟩).1.1 hp, Ioo_subset_Icc_self hm⟩
    · rintro (⟨hp, h⟩ | ⟨i, _, hp, hm⟩)
      · exact (mem_surface_iff_of_notMem h).1.2 hp
      · exact (mem_surface_iff_of_slab ⟨by linarith [hm.1], by linarith [hm.2]⟩).1.2 hp
  rw [h]
  refine ((isCompact_standardSurface n).inter_right ?_).union
    (Finset.isCompact_biUnion _ fun i _ =>
      ((isCompact_standardSurface n).image (bandMap n c i).continuous).inter_right
        (isClosed_Icc.preimage (by fun_prop)))
  rw [show {p : EuclideanSpace ℝ (Fin 3) | ∀ i < n, p 2 ∉ Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3)} =
    ⋂ i ∈ Finset.range n, {p : EuclideanSpace ℝ (Fin 3) | p 2 ∈
        (Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3))ᶜ} by ext; simp]
  exact isClosed_biInter fun i _ => isOpen_Ioo.isClosed_compl.preimage (by fun_prop)

/-- A link on the edge is spanned by the surface, if this is connected. -/
theorem isSpanningSurface_surface {k : ℕ} (hk : 0 < k) {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.carrier = edge n c) (hconn : IsConnected (surface n c)) :
    L.IsSpanningSurface (surface n c) := by
  refine ⟨isCompact_surface n c, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine ⟨L ⟨0, hk⟩ 0, hconn.isPreconnected.subset_connectedComponentIn hp Subset.rfl ?_,
      Link.apply_mem_carrier L _ _⟩
    have hm := Link.apply_mem_carrier L ⟨0, hk⟩ 0
    rw [hL] at hm
    exact ⟨hm.1, hm.2.le⟩
  · exact isSurfaceAt_surface (hL ▸ hp)
  · rw [hL] at hp ⊢
    exact isSurfaceWithEdgeAt_surface hp

end Knot.SliceRibbon.Lisca.Chessboard
