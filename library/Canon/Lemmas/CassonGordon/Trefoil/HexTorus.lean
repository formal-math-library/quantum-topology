/-
The torus of the hexagonal lattice and its embedding as a plane cubic.
-/
import Canon.Lemmas.CassonGordon.Trefoil.HexLattice
import Canon.Lemmas.Manifold.FlatTorusMatrix

/-!
# The torus of the hexagonal lattice

The point `(a, b)` of the flat torus is the class of `a + b ω` modulo `ℤ + ℤω`.  Multiplication by
`ω` becomes the turn of order three, whose fixed points are the multiples of
`cusp = 1 / (1 - ω)`, and `(℘, ℘′)` is a bijection of the punctured torus onto the cubic
`Q ^ 2 = 4 P ^ 3 - g₃`.

## Main definitions

* `Knot.CassonGordon.Hex.toComplex`, `Knot.CassonGordon.Hex.wp`, `Knot.CassonGordon.Hex.wpd`.
* `Knot.CassonGordon.Hex.turn`, `Knot.CassonGordon.Hex.cusp`, `Knot.CassonGordon.Hex.slope`.

## Main results

* `Knot.CassonGordon.Hex.eq_of_wp_eq`, `Knot.CassonGordon.Hex.exists_of_sq_eq`: the bijection.
* `Knot.CassonGordon.Hex.wp_eq_zero_iff`, `Knot.CassonGordon.Hex.turn_eq_self_iff`,
  `Knot.CassonGordon.Hex.wpd_eq_zero_iff`.
-/

open Set Filter Topology Complex
open scoped Real PeriodPair Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj lift proj_lift matrixMap latticeMap)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The plane of the lattice coordinates. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)` of the plane is `a + b ω`. -/
def toComplex : Plane ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0 : ℂ) + (x 1 : ℂ) * omega
      invFun := fun z => WithLp.toLp 2 ![z.re - z.im / omega.im * omega.re, z.im / omega.im]
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring
      left_inv := fun x => by
        have := omega_im_pos.ne'
        ext i
        fin_cases i <;> simp [this]
      right_inv := fun z => by
        have := omega_im_pos.ne'
        apply Complex.ext <;> simp [this] }

theorem toComplex_apply (x : Plane) : toComplex x = x 0 + x 1 * omega := rfl

theorem proj_eq_proj_iff {x y : Plane} :
    proj x = proj y ↔ toComplex y - toComplex x ∈ hexLattice := by
  rw [← map_sub, Manifold.FlatTorus.proj_eq_proj_iff, mem_lattice_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    exact ⟨a, b, by simp [toComplex_apply, ha, hb]⟩
  · rintro ⟨a, b, h⟩
    have h' : toComplex (y - x) = toComplex (WithLp.toLp 2 ![(a : ℝ), b]) := by
      rw [h, toComplex_apply]
      simp
    intro i
    have h0 := toComplex.injective h'
    fin_cases i
    · exact ⟨a, by simpa using congrArg (fun v : Plane => v 0) h0⟩
    · exact ⟨b, by simpa using congrArg (fun v : Plane => v 1) h0⟩

theorem proj_eq_zero_iff {x : Plane} : proj x = 0 ↔ toComplex x ∈ hexLattice := by
  rw [← Manifold.FlatTorus.proj_zero, proj_eq_proj_iff, map_zero, zero_sub, neg_mem_iff]

theorem proj_neg (x : Plane) : proj (-x) = -proj x :=
  eq_neg_of_add_eq_zero_left
    (by rw [← Manifold.FlatTorus.proj_add, neg_add_cancel, Manifold.FlatTorus.proj_zero])

/-- `℘` on the torus, with the junk value `0` at the origin. -/
def wp (q : FlatTorus 2) : ℂ := ℘[periods] (toComplex (lift q))

/-- `℘′` on the torus, with the junk value `0` at the origin. -/
def wpd (q : FlatTorus 2) : ℂ := periods.derivWeierstrassP (toComplex (lift q))

/-- The ratio `℘ / ℘′` on the torus. -/
def slope (q : FlatTorus 2) : ℂ := wp q / wpd q

theorem periodic_eq {f : ℂ → ℂ} (hf : ∀ z, ∀ l : hexLattice, f (z + l) = f z) (x : Plane) :
    f (toComplex (lift (proj x))) = f (toComplex x) := by
  have h : toComplex x - toComplex (lift (proj x)) ∈ hexLattice :=
    proj_eq_proj_iff.1 (proj_lift (proj x))
  simpa using (hf (toComplex (lift (proj x))) ⟨_, h⟩).symm

@[simp] theorem wp_proj (x : Plane) : wp (proj x) = ℘[periods] (toComplex x) :=
  periodic_eq periods.weierstrassP_add_coe x

@[simp] theorem wpd_proj (x : Plane) : wpd (proj x) = periods.derivWeierstrassP (toComplex x) :=
  periodic_eq periods.derivWeierstrassP_add_coe x

theorem slope_proj (x : Plane) : slope (proj x) = ratio (toComplex x) := by
  simp [slope, ratio]

theorem proj_toComplex_symm_notMem {z : ℂ} (hz : z ∉ hexLattice) : proj (toComplex.symm z) ≠ 0 :=
  fun h => hz (by simpa using proj_eq_zero_iff.1 h)

theorem wp_neg (q : FlatTorus 2) : wp (-q) = wp q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [← proj_neg, wp_proj, wp_proj, map_neg, periods.weierstrassP_neg]

theorem wpd_neg (q : FlatTorus 2) : wpd (-q) = -wpd q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [← proj_neg, wpd_proj, wpd_proj, map_neg, periods.derivWeierstrassP_neg]

/-- The cubic holds off the origin. -/
theorem wpd_sq {q : FlatTorus 2} (hq : q ≠ 0) : wpd q ^ 2 = 4 * wp q ^ 3 - periods.g₃ := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [wp_proj, wpd_proj]
  exact deriv_sq fun h => hq (proj_eq_zero_iff.2 h)

/-- The matrix of multiplication by `ω` in the basis `1, ω`. -/
def turnMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

/-- The turn of order three. -/
def turn (q : FlatTorus 2) : FlatTorus 2 := matrixMap turnMatrix q

theorem toComplex_latticeMap_turnMatrix (x : Plane) :
    toComplex (latticeMap turnMatrix x) = omega * toComplex x := by
  simp only [toComplex_apply, Manifold.FlatTorus.latticeMap_apply, turnMatrix, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  linear_combination (-(x 1 : ℂ)) * omega_sq

theorem turn_proj (x : Plane) : turn (proj x) = proj (latticeMap turnMatrix x) :=
  Manifold.FlatTorus.matrixMap_proj _ x

theorem turn_zero : turn 0 = 0 := by
  rw [← Manifold.FlatTorus.proj_zero, turn_proj, map_zero, Manifold.FlatTorus.proj_zero]

theorem turn_add (p q : FlatTorus 2) : turn (p + q) = turn p + turn q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective p
  obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [← Manifold.FlatTorus.proj_add, turn_proj, turn_proj, turn_proj, map_add,
    Manifold.FlatTorus.proj_add]

theorem turn_turn_turn (q : FlatTorus 2) : turn (turn (turn q)) = q := by
  rw [turn, turn, turn, ← Manifold.FlatTorus.matrixMap_mul, ← Manifold.FlatTorus.matrixMap_mul,
    show turnMatrix * turnMatrix * turnMatrix = 1 by decide, Manifold.FlatTorus.matrixMap_one]

theorem continuous_turn : Continuous turn := Manifold.FlatTorus.continuous_matrixMap _

@[simp] theorem wp_turn (q : FlatTorus 2) : wp (turn q) = omega * wp q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [turn_proj, wp_proj, wp_proj, toComplex_latticeMap_turnMatrix, weierstrassP_omega_mul]

@[simp] theorem wpd_turn (q : FlatTorus 2) : wpd (turn q) = wpd q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [turn_proj, wpd_proj, wpd_proj, toComplex_latticeMap_turnMatrix, derivWeierstrassP_omega_mul]

@[simp] theorem slope_turn (q : FlatTorus 2) : slope (turn q) = omega * slope q := by
  simp [slope, mul_div_assoc]

theorem turn_eq_zero_iff {q : FlatTorus 2} : turn q = 0 ↔ q = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ turn_zero⟩
  rw [← turn_turn_turn q, h, turn_zero, turn_zero]

/-- `℘` of large modulus only occurs near the origin, where it determines the point up to sign. -/
theorem exists_bound_injective :
    ∃ R : ℝ, ∀ p q : FlatTorus 2, p ≠ 0 → q ≠ 0 → R < ‖wp p‖ → R < ‖wp q‖ →
      wp p = wp q → wpd p = wpd q → p = q := by
  -- `℘ / ℘′` is injective near the origin
  have hF : AnalyticAt ℂ ratio 0 := (analyticAt_ratio (.inl (zero_mem _)))
  have hd : deriv ratio 0 ≠ 0 := deriv_ratio_ne_zero (.inl (zero_mem _))
  obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 (0 : ℂ), InjOn ratio U := by
    let e := hF.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
    exact ⟨(e.toOpenPartialHomeomorph _).source, (e.toOpenPartialHomeomorph _).open_source.mem_nhds
      e.mem_toOpenPartialHomeomorph_source, (e.toOpenPartialHomeomorph _).injOn⟩
  obtain ⟨U', hU'U, hU'o, h0U'⟩ := mem_nhds_iff.1 hU
  -- the part of the torus off this neighbourhood is compact
  have hVo : IsOpen (proj '' (toComplex ⁻¹' U') : Set (FlatTorus 2)) :=
    Manifold.FlatTorus.isOpenMap_proj _ (hU'o.preimage toComplex.continuous)
  have h0V : (0 : FlatTorus 2) ∈ proj '' (toComplex ⁻¹' U') :=
    ⟨0, by simpa using h0U', Manifold.FlatTorus.proj_zero⟩
  have hcomp : IsCompact ((proj '' (toComplex ⁻¹' U'))ᶜ : Set (FlatTorus 2)) :=
    hVo.isClosed_compl.isCompact
  have hcont : ContinuousOn wp ((proj '' (toComplex ⁻¹' U'))ᶜ : Set (FlatTorus 2)) := by
    intro q hq
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
    have hx : toComplex x ∉ hexLattice := fun h => hq (proj_eq_zero_iff.2 h ▸ h0V)
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (wp ∘ proj) x := by
      rw [show wp ∘ proj = ℘[periods] ∘ toComplex from funext wp_proj]
      exact (hasDerivAt hx).continuousAt.comp toComplex.continuous.continuousAt
    rw [ContinuousAt, ← (Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)).map_nhds_eq x]
    exact h1
  obtain ⟨R, hR⟩ := (hcomp.image_of_continuousOn hcont).isBounded.exists_norm_le
  refine ⟨R, fun p q hp hq hpR hqR hw hd' => ?_⟩
  have hnear : ∀ p : FlatTorus 2, R < ‖wp p‖ → ∃ x, toComplex x ∈ U' ∧ proj x = p := fun p hpR => by
    by_contra h
    exact (hR _ ⟨p, fun ⟨x, hx, hxp⟩ => h ⟨x, hx, hxp⟩, rfl⟩).not_gt hpR
  obtain ⟨x, hxU, rfl⟩ := hnear p hpR
  obtain ⟨y, hyU, rfl⟩ := hnear q hqR
  have hx : toComplex x ∉ hexLattice := fun h => hp (proj_eq_zero_iff.2 h)
  have hy : toComplex y ∉ hexLattice := fun h => hq (proj_eq_zero_iff.2 h)
  rw [wp_proj, wp_proj] at hw
  rw [wpd_proj, wpd_proj] at hd'
  have := hinj (hU'U hxU) (hU'U hyU) (by rw [ratio, ratio, hw, hd'])
  rw [toComplex.injective this]

theorem isConnected_compl_zero : IsConnected ({0}ᶜ : Set (FlatTorus 2)) := by
  have hc : IsConnected ((hexLattice : Set ℂ))ᶜ := by
    refine Set.Countable.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex]) ?_
    have := periods.latticeEquivProd.toEquiv.countable_iff.2 inferInstance
    exact Set.countable_coe_iff.1 this
  have h : ({0}ᶜ : Set (FlatTorus 2)) = (proj ∘ toComplex.symm) '' ((hexLattice : Set ℂ))ᶜ := by
    ext q
    constructor
    · intro hq
      obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
      exact ⟨toComplex x, fun h => hq (proj_eq_zero_iff.2 h), by simp⟩
    · rintro ⟨z, hz, rfl⟩
      exact proj_toComplex_symm_notMem hz
  rw [h]
  exact hc.image _
    (Manifold.FlatTorus.continuous_proj.comp toComplex.symm.continuous).continuousOn

theorem continuousAt_wp {q : FlatTorus 2} (hq : q ≠ 0) :
    ContinuousAt wp q ∧ ContinuousAt wpd q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have hx : toComplex x ∉ hexLattice := fun h => hq (proj_eq_zero_iff.2 h)
  have key : ∀ (f : FlatTorus 2 → ℂ) (g : ℂ → ℂ), (∀ y, f (proj y) = g (toComplex y)) →
      ContinuousAt g (toComplex x) → ContinuousAt f (proj x) := fun f g hfg hg => by
    rw [ContinuousAt, ← (Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)).map_nhds_eq x]
    have : ContinuousAt (f ∘ proj) x := by
      rw [show f ∘ proj = g ∘ toComplex from funext hfg]
      exact hg.comp toComplex.continuous.continuousAt
    exact this
  exact ⟨key _ _ wp_proj (hasDerivAt hx).continuousAt,
    key _ _ wpd_proj (differentiableAt_deriv hx).continuousAt⟩

/-- Near a point the values of `℘` and `℘′` determine the point. -/
theorem exists_injOn_nhds {q : FlatTorus 2} (hq : q ≠ 0) :
    ∃ U ∈ 𝓝 q, U.InjOn fun p => (wp p, wpd p) := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  set z := toComplex x
  have hz : z ∉ hexLattice := fun h => hq (proj_eq_zero_iff.2 h)
  obtain ⟨W, hW, hWinj⟩ : ∃ W ∈ 𝓝 z, W.InjOn fun w => (℘[periods] w,
      periods.derivWeierstrassP w) := by
    rcases deriv_ne_zero_or hz with h | h
    · have hs := (periods.analyticOnNhd_weierstrassP z hz).hasStrictDerivAt
      rw [periods.deriv_weierstrassP] at hs
      let e := hs.hasStrictFDerivAt_equiv h
      exact ⟨(e.toOpenPartialHomeomorph _).source,
        (e.toOpenPartialHomeomorph _).open_source.mem_nhds e.mem_toOpenPartialHomeomorph_source,
        fun a ha b hb hab => (e.toOpenPartialHomeomorph _).injOn ha hb (congrArg Prod.fst hab)⟩
    · let e :=
        (periods.analyticOnNhd_derivWeierstrassP z hz).hasStrictDerivAt.hasStrictFDerivAt_equiv h
      exact ⟨(e.toOpenPartialHomeomorph _).source,
        (e.toOpenPartialHomeomorph _).open_source.mem_nhds e.mem_toOpenPartialHomeomorph_source,
        fun a ha b hb hab => (e.toOpenPartialHomeomorph _).injOn ha hb (congrArg Prod.snd hab)⟩
  refine ⟨proj '' (toComplex ⁻¹' W), Manifold.FlatTorus.isOpenMap_proj.image_mem_nhds
    (toComplex.continuous.continuousAt.preimage_mem_nhds hW), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  simp only [wp_proj, wpd_proj] at hab
  rw [toComplex.injective (hWinj ha hb hab)]

/-- `℘` takes every value. -/
theorem exists_weierstrassP_eq (c : ℂ) : ∃ z ∉ hexLattice, ℘[periods] z = c := by
  by_contra hno
  push Not at hno
  -- otherwise `(℘ - c)⁻¹`, extended by `0`, is entire and periodic
  classical
  let h : ℂ → ℂ := fun z => if z ∈ hexLattice then 0 else (℘[periods] z - c)⁻¹
  have hper : ∀ z, ∀ l : hexLattice, h (z + l) = h z := fun z l => by
    by_cases hz : z ∈ hexLattice
    · simp [h, hz, add_mem hz l.2]
    · have : z + (l : ℂ) ∉ hexLattice := fun h' => hz (by simpa using sub_mem h' l.2)
      simp [h, hz, this]
  have hoff : ∀ z ∉ hexLattice, DifferentiableAt ℂ h z := fun z hz => by
    have : DifferentiableAt ℂ (fun w => (℘[periods] w - c)⁻¹) z :=
      ((hasDerivAt hz).differentiableAt.sub_const c).inv (sub_ne_zero.2 (hno z hz))
    exact this.congr_of_eventuallyEq ((eventually_notMem hz).mono fun w hw => if_neg hw)
  have hat : ∀ l ∈ hexLattice, DifferentiableAt ℂ h l := fun l hl => by
    set P := ℘[periods - l]
    set k := 1 / l ^ 2 + c
    have hP : AnalyticAt ℂ P l := periods.analyticAt_weierstrassPExcept l
    have hden : DifferentiableAt ℂ (fun w => 1 + (w - l) ^ 2 * (P w - k)) l :=
      (analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).mul
        (hP.sub analyticAt_const))).differentiableAt
    have h1 : DifferentiableAt ℂ (fun w => (w - l) ^ 2 / (1 + (w - l) ^ 2 * (P w - k))) l :=
      ((differentiableAt_id.sub_const l).pow 2).div hden (by simp)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [periods.compl_lattice_sdiff_singleton_mem_nhds l] with w hw
    by_cases hwl : w = l
    · simp [h, hwl, hl]
    · have hwΛ : w ∉ hexLattice := fun h' => hw ⟨h', hwl⟩
      have hne : (w - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hwl)
      have hval : ℘[periods] w = P w + (1 / (w - l) ^ 2 - 1 / l ^ 2) :=
        (periods.weierstrassPExcept_add ⟨l, hl⟩ w).symm
      rw [show h w = (℘[periods] w - c)⁻¹ from if_neg hwΛ, hval,
        show 1 + (w - l) ^ 2 * (P w - k) =
          (P w + (1 / (w - l) ^ 2 - 1 / l ^ 2) - c) * (w - l) ^ 2 by
          simp only [k]
          linear_combination (mul_inv_cancel₀ hne).symm]
      rw [div_mul_cancel_right₀ hne]
  have hdiff : Differentiable ℂ h := fun z => by
    by_cases hz : z ∈ hexLattice
    exacts [hat z hz, hoff z hz]
  have hbdd : Bornology.IsBounded (range h) := by
    refine (isCompact_range ((Manifold.FlatTorus.isQuotientMap_proj (d := 2)).continuous_iff.2
      (show Continuous ((fun q => h (toComplex (lift q))) ∘ proj) from ?_))).isBounded.subset ?_
    · rw [show (fun q => h (toComplex (lift q))) ∘ proj = h ∘ toComplex from
        funext (periodic_eq hper)]
      exact hdiff.continuous.comp toComplex.continuous
    · rintro _ ⟨z, rfl⟩
      exact ⟨proj (toComplex.symm z), by simp [periodic_eq hper]⟩
  have h0 := hdiff.apply_eq_apply_of_bounded hbdd (periods.ω₁ / 2) 0
  rw [show h 0 = 0 from if_pos (zero_mem _),
    show h (periods.ω₁ / 2) = (℘[periods] (periods.ω₁ / 2) - c)⁻¹ from
      if_neg periods.ω₁_div_two_notMem_lattice, inv_eq_zero, sub_eq_zero] at h0
  exact hno _ periods.ω₁_div_two_notMem_lattice h0

/-- **Every point of the cubic is a value.** -/
theorem exists_of_sq_eq {P Q : ℂ} (h : Q ^ 2 = 4 * P ^ 3 - periods.g₃) :
    ∃ q : FlatTorus 2, q ≠ 0 ∧ wp q = P ∧ wpd q = Q := by
  obtain ⟨z, hz, rfl⟩ := exists_weierstrassP_eq P
  set q : FlatTorus 2 := proj (toComplex.symm z)
  have hq : q ≠ 0 := proj_toComplex_symm_notMem hz
  have hwp : wp q = ℘[periods] z := by simp [q]
  have h2 : Q ^ 2 = wpd q ^ 2 := by rw [h, wpd_sq hq, hwp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact ⟨q, hq, hwp, h3.symm⟩
  · exact ⟨-q, neg_ne_zero.2 hq, by rw [wp_neg, hwp], by rw [wpd_neg, h3]⟩

theorem not_tendsto_wp_of_tendsto_zero {ι : Type*} {l : Filter ι} [l.NeBot] {qs : ι → FlatTorus 2}
    (h0 : ∀ i, qs i ≠ 0) (h : Tendsto qs l (𝓝 0)) (c : ℂ) :
    ¬ Tendsto (fun i => wp (qs i)) l (𝓝 c) := by
  intro hc
  have hmap : 𝓝[≠] (0 : FlatTorus 2) ≤ map proj (𝓝[≠] (0 : Plane)) := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hs)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨proj '' t, ?_, ?_⟩
    · rw [← Manifold.FlatTorus.proj_zero]
      exact Manifold.FlatTorus.isOpenMap_proj.image_mem_nhds ht
    · rintro _ ⟨⟨x, hx, rfl⟩, hne⟩
      exact hts ⟨hx, fun hx0 => hne (hx0 ▸ Manifold.FlatTorus.proj_zero)⟩
  -- `z²℘ z` tends to one at the origin
  have hP : AnalyticAt ℂ ℘[periods - (0 : ℂ)] 0 := periods.analyticAt_weierstrassPExcept 0
  have hone : Tendsto (fun x : Plane => toComplex x ^ 2 * ℘[periods] (toComplex x)) (𝓝[≠] 0)
      (𝓝 1) := by
    have h1 : Tendsto (fun x : Plane => 1 + toComplex x ^ 2 * ℘[periods - (0 : ℂ)] (toComplex x))
        (𝓝[≠] 0) (𝓝 1) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : ContinuousAt (fun z : ℂ => 1 + z ^ 2 * ℘[periods - (0 : ℂ)] z) 0 :=
        (analyticAt_const.add ((analyticAt_id.pow 2).mul hP)).continuousAt
      simpa [Function.comp_def] using
        (this.tendsto).comp (show Tendsto toComplex (𝓝 (0 : Plane)) (𝓝 0) from
          by simpa using toComplex.continuous.tendsto (0 : Plane))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hz : toComplex x ≠ 0 := fun h => hx (toComplex.map_eq_zero_iff.1 h)
    have := periods.weierstrassPExcept_add ⟨0, zero_mem _⟩ (toComplex x)
    rw [← this]
    simp
    field_simp
    ring
  have hinf : Tendsto (fun q => ‖wp q‖) (𝓝[≠] (0 : FlatTorus 2)) atTop := by
    refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) hmap
    have h2 : Tendsto (fun x : Plane => ‖toComplex x‖ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa [Pi.pow_def] using ((toComplex.continuous.norm).pow 2).tendsto (0 : Plane)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact pow_pos (norm_pos_iff.2 fun h => hx (toComplex.map_eq_zero_iff.1 h)) 2
    have h3 := Tendsto.atTop_mul_pos one_pos h2.inv_tendsto_nhdsGT_zero
      (by simpa using hone.norm)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hz : toComplex x ≠ 0 := fun h => hx (toComplex.map_eq_zero_iff.1 h)
    simp only [Function.comp_apply, wp_proj, Pi.inv_apply]
    field_simp
  exact not_tendsto_atTop_of_tendsto_nhds hc.norm
    (hinf.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall h0⟩))

/-- Near a point with the values of another there is a point with the values of the nearby one. -/
theorem eventually_exists_near {p q : FlatTorus 2} (hp : p ≠ 0) (hq : q ≠ 0) (hw : wp p = wp q)
    (hd : wpd p = wpd q) {U : Set (FlatTorus 2)} (hU : U ∈ 𝓝 q) :
    ∀ᶠ p' in 𝓝 p, ∃ q' ∈ U, q' ≠ 0 ∧ wp p' = wp q' ∧ wpd p' = wpd q' := by
  obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  set z := toComplex y
  have hz : z ∉ hexLattice := fun h => hq (proj_eq_zero_iff.2 h)
  have hA : ContinuousAt (fun w => proj (toComplex.symm w)) z :=
    (Manifold.FlatTorus.continuous_proj.comp toComplex.symm.continuous).continuousAt
  have hgood : ∀ᶠ w in 𝓝 z, proj (toComplex.symm w) ∈ U ∧ w ∉ hexLattice :=
    Eventually.and (p := fun w => proj (toComplex.symm w) ∈ U)
      (hA.preimage_mem_nhds (by simpa [z] using hU)) (eventually_notMem hz)
  rw [wp_proj] at hw
  rw [wpd_proj] at hd
  by_cases h0 : periods.derivWeierstrassP z = 0
  · have h1 : deriv periods.derivWeierstrassP z ≠ 0 :=
      (deriv_ne_zero_or hz).resolve_left (not_not.2 h0)
    obtain ⟨V, hV, hVP⟩ : ∃ V ∈ 𝓝 z, ∀ w ∈ V, (proj (toComplex.symm w) ∈ U ∧ w ∉ hexLattice) :=
      ⟨_, hgood, fun w hw => hw⟩
    have hP0 : ℘[periods] z ≠ 0 := fun h => g₃_ne_zero (by
      have := deriv_sq hz
      rw [h0, h] at this
      simpa using this.symm)
    -- near `℘ z` the cube determines the value
    obtain ⟨Wc, hWc, hcube⟩ : ∃ Wc ∈ 𝓝 (℘[periods] z), Wc.InjOn fun u : ℂ => u ^ 3 := by
      have hs := hasStrictDerivAt_pow 3 (℘[periods] z)
      let e := hs.hasStrictFDerivAt_equiv (by simp [hP0])
      exact ⟨(e.toOpenPartialHomeomorph _).source,
        (e.toOpenPartialHomeomorph _).open_source.mem_nhds e.mem_toOpenPartialHomeomorph_source,
        (e.toOpenPartialHomeomorph _).injOn⟩
    have hV' : V ∩ ℘[periods] ⁻¹' Wc ∈ 𝓝 z :=
      inter_mem hV ((hasDerivAt hz).continuousAt.preimage_mem_nhds hWc)
    have himg :
        periods.derivWeierstrassP '' (V ∩ ℘[periods] ⁻¹' Wc) ∈ 𝓝 (periods.derivWeierstrassP z) := by
      have hs := (periods.analyticOnNhd_derivWeierstrassP z hz).hasStrictDerivAt
      rw [← hs.map_nhds_eq h1]
      exact image_mem_map hV'
    filter_upwards [(continuousAt_wp hp).2.preimage_mem_nhds (hd ▸ himg),
      (continuousAt_wp hp).1.preimage_mem_nhds (hw ▸ hWc), isOpen_compl_singleton.mem_nhds hp]
      with p' ⟨w, ⟨hwV, hwW⟩, hweq⟩ hpW hp'0
    obtain ⟨hwU, hwΛ⟩ := hVP w hwV
    refine ⟨_, hwU, proj_toComplex_symm_notMem hwΛ, ?_, by simp [hweq]⟩
    rw [wp_proj, ContinuousLinearEquiv.apply_symm_apply]
    refine hcube hpW hwW ?_
    have e1 := wpd_sq hp'0
    have e2 := deriv_sq hwΛ
    rw [hweq, e1] at e2
    linear_combination e2 / 4
  · obtain ⟨ε, hε, hsign⟩ : ∃ ε > (0 : ℝ), ∀ a b : ℂ, ‖a - periods.derivWeierstrassP z‖ < ε →
        ‖b - periods.derivWeierstrassP z‖ < ε → a ^ 2 = b ^ 2 → a = b := by
      refine ⟨‖periods.derivWeierstrassP z‖, norm_pos_iff.2 h0, fun a b ha hb hab => ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab with h | h
      · exact h
      · subst h
        have h2 :
            ‖(-b - periods.derivWeierstrassP z) + (b - periods.derivWeierstrassP z)‖ <
              2 * ‖periods.derivWeierstrassP z‖ :=
          (norm_add_le _ _).trans_lt (by linarith)
        rw [show (-b - periods.derivWeierstrassP z) + (b - periods.derivWeierstrassP z) = -(2 *
            periods.derivWeierstrassP z) by ring,
          norm_neg, norm_mul, Complex.norm_ofNat] at h2
        exact absurd h2 (lt_irrefl _)
    have hV' : ∀ᶠ w in 𝓝 z, (proj (toComplex.symm w) ∈ U ∧ w ∉ hexLattice) ∧
        ‖periods.derivWeierstrassP w - periods.derivWeierstrassP z‖ < ε :=
      hgood.and (by
        filter_upwards [(differentiableAt_deriv hz).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ hε)] with w hw
        simpa [Metric.mem_ball, dist_eq_norm] using hw)
    have himg : ℘[periods] '' {w | (proj (toComplex.symm w) ∈ U ∧ w ∉ hexLattice) ∧
        ‖periods.derivWeierstrassP w - periods.derivWeierstrassP z‖ < ε} ∈ 𝓝 (℘[periods] z) := by
      have hs := (periods.analyticOnNhd_weierstrassP z hz).hasStrictDerivAt
      rw [periods.deriv_weierstrassP] at hs
      rw [← hs.map_nhds_eq h0]
      exact image_mem_map hV'
    filter_upwards [(continuousAt_wp hp).1.preimage_mem_nhds (hw ▸ himg),
      (continuousAt_wp hp).2.preimage_mem_nhds (Metric.ball_mem_nhds _ hε),
      isOpen_compl_singleton.mem_nhds hp] with p' ⟨w, ⟨⟨hwU, hwΛ⟩, hwd⟩, hweq⟩ hp'd hp'0
    refine ⟨_, hwU, proj_toComplex_symm_notMem hwΛ, by simp [hweq], ?_⟩
    rw [wpd_proj, ContinuousLinearEquiv.apply_symm_apply]
    refine hsign _ _ (by simpa [Metric.mem_ball, dist_eq_norm, hd] using hp'd) hwd ?_
    rw [wpd_sq hp'0, deriv_sq hwΛ, hweq]

/-- **The values determine the point.** -/
theorem eq_of_wp_eq {p q : FlatTorus 2} (hp : p ≠ 0) (hq : q ≠ 0) (hw : wp p = wp q)
    (hd : wpd p = wpd q) : p = q := by
  classical
  obtain ⟨R, hR⟩ := exists_bound_injective
  -- the set of points whose fibre is a single point is open and closed
  let S : Set (FlatTorus 2) := {p | p ≠ 0 ∧ ∀ q, q ≠ 0 → wp p = wp q → wpd p = wpd q → p = q}
  have hfib : ∀ p : FlatTorus 2, p ≠ 0 → ∀ᶠ p' in 𝓝 p, ∀ q', q' ≠ 0 → wp p' = wp q' →
      wpd p' = wpd q' → (∀ q, q ≠ 0 → wp p = wp q → wpd p = wpd q → p = q) → p' = q' := by
    intro p hp
    obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds hp
    by_contra hne
    obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
    push Not at hbad
    choose qs hqs hw hd hall hne' using hbad
    obtain ⟨l, φ, hφ, hl⟩ := CompactSpace.tendsto_subseq qs
    have hpt := hns.comp hφ.tendsto_atTop
    have hl0 : l ≠ 0 := by
      intro hl0
      -- the values of `℘` are bounded along the sequence
      have hb : Tendsto (fun i => wp (qs (φ i))) atTop (𝓝 (wp p)) := by
        rw [show (fun i => wp (qs (φ i))) = fun i => wp (ns (φ i)) from funext fun i => (hw _).symm]
        exact (continuousAt_wp hp).1.tendsto.comp hpt
      exact not_tendsto_wp_of_tendsto_zero (fun i => hqs (φ i)) (hl0 ▸ hl) _ hb
    have hwl : wp p = wp l ∧ wpd p = wpd l :=
      ⟨tendsto_nhds_unique (((continuousAt_wp hp).1.tendsto.comp hpt).congr fun i => hw (φ i))
        ((continuousAt_wp hl0).1.tendsto.comp hl),
      tendsto_nhds_unique (((continuousAt_wp hp).2.tendsto.comp hpt).congr fun i => hd (φ i))
        ((continuousAt_wp hl0).2.tendsto.comp hl)⟩
    obtain rfl := hall 0 l hl0 hwl.1 hwl.2
    obtain ⟨i, hi, hi'⟩ := ((hpt.eventually_mem hU).and (hl.eventually_mem hU)).exists
    exact hne' _ (hinj hi hi' (Prod.ext (hw _) (hd _)))
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp, hall⟩
    filter_upwards [hfib p hp, isOpen_compl_singleton.mem_nhds hp] with p' h hp'
    exact ⟨hp', fun q hq hw hd => h q hq hw hd hall⟩
  have hclosed : ∀ p : FlatTorus 2, p ≠ 0 → p ∉ S → ∀ᶠ p' in 𝓝 p, p' ∉ S := by
    intro p hp hpS
    obtain ⟨q, hq, hw, hd, hpq⟩ : ∃ q, q ≠ 0 ∧ wp p = wp q ∧ wpd p = wpd q ∧ p ≠ q := by
      by_contra h
      push Not at h
      exact hpS ⟨hp, fun q hq hw hd => h q hq hw hd⟩
    obtain ⟨Up, Uq, hUp, hUq, hpU, hqU, hdis⟩ := t2_separation hpq
    filter_upwards [(eventually_exists_near hp hq hw hd (hUq.mem_nhds hqU)),
      hUp.mem_nhds hpU] with p' ⟨q', hq', hq'0, hw', hd'⟩ hp'U ⟨_, hall⟩
    exact Set.disjoint_left.1 hdis hp'U (hall q' hq'0 hw' hd' ▸ hq')
  obtain ⟨p₀, hp₀, hp₀R⟩ : ∃ p₀ : FlatTorus 2, p₀ ≠ 0 ∧ R < ‖wp p₀‖ := by
    obtain ⟨z, hz, hzv⟩ := exists_weierstrassP_eq (|R| + 1 : ℝ)
    refine ⟨proj (toComplex.symm z), proj_toComplex_symm_notMem hz, ?_⟩
    rw [wp_proj, ContinuousLinearEquiv.apply_symm_apply, hzv, Complex.norm_real, Real.norm_eq_abs]
    have := le_abs_self R
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hmem : p₀ ∈ S := ⟨hp₀, fun q hq hw hd => hR p₀ q hp₀ hq hp₀R (hw ▸ hp₀R) hw hd⟩
  have hsub : ({0}ᶜ : Set (FlatTorus 2)) ⊆ S := by
    refine isConnected_compl_zero.isPreconnected.subset_of_closure_inter_subset hopen
      ⟨p₀, hp₀, hmem⟩ fun p ⟨hcl, hp⟩ => ?_
    by_contra hpS
    obtain ⟨p', hp', hp'S⟩ := mem_closure_iff_nhds.1 hcl _ (hclosed p hp hpS)
    exact hp' hp'S
  exact (hsub hp).2 q hq hw hd

/-- The point `1 / (1 - ω)`, fixed by the turn. -/
def cusp : FlatTorus 2 := proj (WithLp.toLp 2 ![2 / 3, 1 / 3])

/-- The class of one half, a zero of `℘′`. -/
def halfPoint : FlatTorus 2 := proj (WithLp.toLp 2 ![1 / 2, 0])

theorem toComplex_cusp : (1 - omega) * toComplex (WithLp.toLp 2 ![2 / 3, 1 / 3]) = 1 := by
  simp [toComplex_apply]
  linear_combination (-1 / 3 : ℂ) * omega_sq

theorem cusp_ne_zero : cusp ≠ 0 := by
  rw [cusp, ← Manifold.FlatTorus.proj_zero, Ne, Manifold.FlatTorus.proj_eq_proj_iff]
  intro h
  obtain ⟨n, hn⟩ := h 1
  have h3 : ((3 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    simp at hn
    linarith
  have := Int.cast_injective h3
  omega

theorem two_nsmul_cusp : cusp + cusp = -cusp := by
  rw [cusp, ← Manifold.FlatTorus.proj_add, ← proj_neg, Manifold.FlatTorus.proj_eq_proj_iff]
  intro i
  fin_cases i
  · exact ⟨-2, by simp; norm_num⟩
  · exact ⟨-1, by simp; norm_num⟩

theorem cusp_ne_neg : cusp ≠ -cusp := fun h => cusp_ne_zero (by
  have h3 := two_nsmul_cusp
  rw [← h] at h3
  exact add_eq_left.1 h3)

theorem turn_cusp : turn cusp = cusp := by
  rw [cusp, turn_proj, proj_eq_proj_iff, toComplex_latticeMap_turnMatrix, ← one_sub_mul,
    toComplex_cusp]
  exact mem_lattice_iff.2 ⟨1, 0, by simp⟩

theorem wp_cusp : wp cusp = 0 := by
  have h := wp_turn cusp
  rw [turn_cusp] at h
  by_contra hne
  exact omega_ne_one ((mul_eq_right₀ hne).1 h.symm)

theorem turn_neg (q : FlatTorus 2) : turn (-q) = -turn q :=
  eq_neg_of_add_eq_zero_left (by rw [← turn_add, neg_add_cancel, turn_zero])

/-- **The zeros of `℘`.** -/
theorem wp_eq_zero_iff {q : FlatTorus 2} (hq : q ≠ 0) : wp q = 0 ↔ q = cusp ∨ q = -cusp := by
  refine ⟨fun h => ?_, ?_⟩
  · have h2 : wpd q ^ 2 = wpd cusp ^ 2 := by rw [wpd_sq hq, wpd_sq cusp_ne_zero, h, wp_cusp]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact .inl (eq_of_wp_eq hq cusp_ne_zero (by rw [h, wp_cusp]) h3)
    · exact .inr (eq_of_wp_eq hq (neg_ne_zero.2 cusp_ne_zero) (by rw [h, wp_neg, wp_cusp])
        (by rw [h3, wpd_neg]))
  · rintro (rfl | rfl) <;> simp [wp_neg, wp_cusp]

/-- **The fixed points of the turn.** -/
theorem turn_eq_self_iff {q : FlatTorus 2} : turn q = q ↔ q = 0 ∨ q = cusp ∨ q = -cusp := by
  refine ⟨fun h => ?_, ?_⟩
  · refine or_iff_not_imp_left.2 fun hq => (wp_eq_zero_iff hq).1 ?_
    have h1 := wp_turn q
    rw [h] at h1
    by_contra hne
    exact omega_ne_one ((mul_eq_right₀ hne).1 h1.symm)
  · rintro (rfl | rfl | rfl) <;> simp [turn_zero, turn_cusp, turn_neg]

theorem wpd_halfPoint : wpd halfPoint = 0 := by
  have h : -halfPoint = halfPoint := by
    rw [halfPoint, ← proj_neg, Manifold.FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp; norm_num⟩
    · exact ⟨0, by simp⟩
  have h1 := wpd_neg halfPoint
  rw [h] at h1
  exact CharZero.eq_neg_self_iff.1 h1

theorem halfPoint_ne_zero : halfPoint ≠ 0 := by
  rw [halfPoint, ← Manifold.FlatTorus.proj_zero, Ne, Manifold.FlatTorus.proj_eq_proj_iff]
  intro h
  obtain ⟨n, hn⟩ := h 0
  have h2 : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    simp at hn
    push_cast
    linarith
  have := Int.cast_injective h2
  omega

theorem wp_halfPoint_ne_zero : wp halfPoint ≠ 0 := fun h => g₃_ne_zero (by
  have := wpd_sq halfPoint_ne_zero
  rw [h, wpd_halfPoint] at this
  simpa using this.symm)

/-- **The zeros of `℘′`**: one orbit of the turn. -/
theorem wpd_eq_zero_iff {q : FlatTorus 2} (hq : q ≠ 0) :
    wpd q = 0 ↔ q = halfPoint ∨ q = turn halfPoint ∨ q = turn (turn halfPoint) := by
  have hne : ∀ {r : FlatTorus 2}, r ≠ 0 → turn r ≠ 0 := fun hr h => hr (turn_eq_zero_iff.1 h)
  refine ⟨fun h => ?_, ?_⟩
  · have h3 : (wp q - wp halfPoint) * (wp q - omega * wp halfPoint) *
        (wp q - omega * (omega * wp halfPoint)) = 0 := by
      have e1 := wpd_sq hq
      have e2 := wpd_sq halfPoint_ne_zero
      rw [h] at e1
      rw [wpd_halfPoint] at e2
      linear_combination (-1 / 4 : ℂ) * e1 + (1 / 4 : ℂ) * e2 -
        (wp q ^ 2 * wp halfPoint - omega * wp q * wp halfPoint ^ 2) * omega_sq -
        wp halfPoint ^ 3 * omega_pow_three
    simp only [mul_eq_zero, sub_eq_zero] at h3
    rcases h3 with (h3 | h3) | h3
    · exact .inl (eq_of_wp_eq hq halfPoint_ne_zero h3 (by rw [h, wpd_halfPoint]))
    · exact .inr (.inl (eq_of_wp_eq hq (hne halfPoint_ne_zero) (by rw [h3, wp_turn])
        (by rw [h, wpd_turn, wpd_halfPoint])))
    · exact .inr (.inr (eq_of_wp_eq hq (hne (hne halfPoint_ne_zero))
        (by rw [h3, wp_turn, wp_turn]) (by rw [h, wpd_turn, wpd_turn, wpd_halfPoint])))
  · rintro (rfl | rfl | rfl) <;> simp [wpd_halfPoint]

end Knot.CassonGordon.Hex

end
