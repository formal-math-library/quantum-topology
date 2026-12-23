/-
A row of discs in one chart of a closed surface and the degree between two of them.
-/
import Canon.Lemmas.Surface.ClosedTypes.Split
import Canon.Lemmas.Surface.SimpleLoopTwoPoints
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A row of discs

In one chart of a closed surface the round discs about the points `0, 3, 6, …` of the real line
are a system of discs, each parametrised so that its unit circle is the round circle.  Off these
discs a map to the circle, the quotient of the distances to two centres cut off far away, has
degree one round the first of the two, minus one round the second and zero round the others.

## Main results

* `Surface.exists_discRow`: the discs.
* `Surface.exists_degreeMap_discRow`: the map to the circle.
-/

open Set Metric Topology Function

noncomputable section

namespace Surface

/-- The radius of the discs of a row. -/
def rowRadius : ℝ := (Real.sqrt 2)⁻¹

theorem rowRadius_pos : 0 < rowRadius := by unfold rowRadius; positivity

theorem rowRadius_lt : rowRadius < 3 / 4 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : 0 < Real.sqrt 2 := by positivity
  rw [rowRadius, inv_lt_comm₀ h0 (by norm_num)]
  nlinarith

/-- The centres of the discs of a row are three apart. -/
theorem three_le_norm_row_sub {i j : ℕ} (h : i ≠ j) :
    3 ≤ ‖((3 * i : ℕ) : ℂ) - ((3 * j : ℕ) : ℂ)‖ := by
  have hr : ((3 * i : ℕ) : ℂ) - ((3 * j : ℕ) : ℂ) = (((3 * i : ℕ) : ℝ) - (3 * j : ℕ) : ℝ) := by
    push_cast; ring
  rw [hr, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by push_cast; linarith)]
    push_cast; linarith
  · have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by push_cast; linarith)]
    push_cast; linarith

/-- A point near one centre is off the discs of the others. -/
theorem notMem_ball_row {i : ℕ} {z : ℂ} (h₁ : rowRadius ≤ ‖z - (3 * i : ℕ)‖)
    (h₂ : ‖z - (3 * i : ℕ)‖ < 9 / 4) (j : ℕ) : z ∉ ball ((3 * j : ℕ) : ℂ) rowRadius := by
  intro hz
  rw [mem_ball, dist_eq_norm] at hz
  rcases eq_or_ne i j with rfl | hij
  · linarith
  · have := three_le_norm_row_sub hij
    have htri := norm_sub_le_norm_sub_add_norm_sub ((3 * i : ℕ) : ℂ) z ((3 * j : ℕ) : ℂ)
    rw [norm_sub_rev ((3 * i : ℕ) : ℂ) z] at htri
    linarith [rowRadius_lt]

/-- The complex coordinates of the plane. -/
def planeComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem planeComplex_circlePlane (z : Circle) : planeComplex (circlePlane z) = (z : ℂ) := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [circlePlane]

/-- **The row.** Some chart of the whole plane carries the round discs about `0, 3, …` onto a
system of discs of the surface. -/
theorem exists_discRow (g n : ℕ) :
    ∃ (c : ℂ → standard g) (E : Fin n → EuclideanSpace ℝ (Fin 2) → standard g),
      IsOpenEmbedding c ∧ (∀ i, IsOpenEmbedding (E i)) ∧
      Pairwise (fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) ∧
      (∀ (i : Fin n) z, E i (circlePlane z) = c ((3 * i : ℕ) + rowRadius • (z : ℂ))) ∧
      ⋃ i, E i '' ball 0 1 = c '' ⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius := by
  obtain ⟨E₀, hE₀, -⟩ := exists_isOfType g 1
  let c : ℂ → standard g := fun z => E₀ 0 (planeComplex.symm z)
  have hc : IsOpenEmbedding c :=
    (hE₀ 0).comp planeComplex.symm.toHomeomorph.isOpenEmbedding
  let sq : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall
  have hsq : ∀ w, sq w = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w := fun w => rfl
  have hnorm : ∀ w, ‖sq w‖ < rowRadius ↔ ‖w‖ < 1 := fun w => by
    rw [hsq, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), rowRadius,
      inv_mul_lt_iff₀ (by positivity), ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖w‖ ^ 2 by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hw := norm_nonneg w
    have s1 := Real.sqrt_nonneg (1 + ‖w‖ ^ 2)
    have s2 := Real.sqrt_nonneg (2 : ℝ)
    constructor <;> intro h
    · by_contra hge
      nlinarith [mul_self_lt_mul_self (by positivity) h, not_lt.1 hge]
    · by_contra hge
      nlinarith [mul_self_le_mul_self s1 (not_lt.1 hge), h]
  have hcirc : ∀ z : Circle, sq z = rowRadius • (z : ℂ) := fun z => by
    rw [hsq, Circle.norm_coe, rowRadius]
    norm_num
  have hlt : ∀ w, ‖sq w‖ < 1 := fun w => by
    have := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (x := w) (mem_univ _)
    exact mem_ball_zero_iff.1 this
  have hsqo : IsOpenEmbedding sq :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  let d : Fin n → ℂ → ℂ := fun i w => (3 * i : ℕ) + sq w
  have hd : ∀ i, IsOpenEmbedding (d i) := fun i =>
    (Homeomorph.addLeft ((3 * i : ℕ) : ℂ)).isOpenEmbedding.comp hsqo
  have hball : ∀ i, d i '' ball 0 1 = ball ((3 * i : ℕ) : ℂ) rowRadius := fun i => by
    ext z
    simp only [mem_image, mem_ball, dist_eq_norm, sub_zero, d]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using (hnorm w).2 hw
    · intro hz
      obtain ⟨w, -, hw⟩ : z - (3 * i : ℕ) ∈ sq '' univ := by
        rw [show sq '' univ = ball 0 1 from
          (OpenPartialHomeomorph.univUnitBall (E := ℂ)).image_source_eq_target]
        exact mem_ball_zero_iff.2 (hz.trans (by linarith [rowRadius_lt]))
      exact ⟨w, (hnorm w).1 (by rwa [hw]), by rw [hw]; ring⟩
  refine ⟨c, fun i v => c (d i (planeComplex v)), hc,
    fun i => (hc.comp (hd i)).comp planeComplex.toHomeomorph.isOpenEmbedding, fun i j hij => ?_,
    fun i z => by simp only [d, planeComplex_circlePlane, hcirc], ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨v', -, hv'⟩
    have h := hc.injective hv'
    have h3 := three_le_norm_row_sub (fun e => hij (Fin.ext e) : (i : ℕ) ≠ j)
    rw [show ((3 * i : ℕ) : ℂ) - (3 * j : ℕ) = sq (planeComplex v') - sq (planeComplex v) by
      simp only [d] at h; linear_combination -h] at h3
    linarith [norm_sub_le (sq (planeComplex v')) (sq (planeComplex v)), hlt (planeComplex v'),
      hlt (planeComplex v)]
  · rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    show (c ∘ d i ∘ planeComplex) '' ball 0 1 = _
    rw [← hball i, image_comp, image_comp, LinearIsometryEquiv.image_ball, map_zero]

/-- **The degree between two discs.** -/
theorem exists_degreeMap_discRow {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {c : ℂ → X} (hc : IsOpenEmbedding c) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    ∃ f : C(↥(c '' ⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ, Circle),
      ∀ (i : Fin n) (ε : ℤˣ) (γ : C(Circle, ↥(c '' ⋃ i : Fin n,
        ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ)),
        (∀ u, (γ u : X) = c ((3 * i : ℕ) + rowRadius • ((u ^ (ε : ℤ) : Circle) : ℂ))) →
          Circle.degree (f.comp γ) = if i = i₀ then (ε : ℤ) else if i = i₁ then -(ε : ℤ) else 0 := by
  classical
  set p : ℂ := ((3 * i₀ : ℕ) : ℂ) with hp
  set q : ℂ := ((3 * i₁ : ℕ) : ℂ) with hq
  have ha := rowRadius_pos
  set R : ℝ := 10 * (n + 1) with hR
  have hcentre : ∀ i : Fin n, ‖((3 * i : ℕ) : ℂ)‖ ≤ 3 * n := fun i => by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.mul_le_mul_left 3 i.2.le
  let ρ : ℂ → ℝ := fun z => max 0 (min 1 (‖z‖ - R))
  let Q : ℂ → ℂ := fun z => (1 - ρ z : ℝ) * ((z - p) / (z - q)) + (ρ z : ℝ)
  set Z := (c '' ⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ
  have hoff : ∀ z, c z ∈ Z → z ≠ p ∧ z ≠ q := fun z hz => by
    constructor <;> rintro rfl <;>
      exact hz ⟨_, mem_iUnion.2 ⟨_, mem_ball_self ha⟩, rfl⟩
  have hQc : ∀ z, z ≠ q → ContinuousAt Q z := fun z hz => by
    have h : z - q ≠ 0 := sub_ne_zero.2 hz
    simp only [Q, ρ]
    fun_prop (disch := assumption)
  have hQne : ∀ z, z ≠ p → z ≠ q → Q z ≠ 0 := fun z h1 h2 h0 => by
    have hρ0 : 0 ≤ ρ z := le_max_left _ _
    have hρ1 : ρ z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hw : (z - p) / (z - q) ≠ 0 := div_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)
    rcases hρ0.eq_or_lt with hρ | hρ
    · exact hw (by simpa [Q, ← hρ] using h0)
    have hz : R < ‖z‖ := by
      by_contra hle
      have : ρ z = 0 := max_eq_left ((min_le_right _ _).trans (by linarith [not_lt.1 hle]))
      linarith
    have hd : ‖(z - p) / (z - q) - 1‖ < 1 := by
      rw [show (z - p) / (z - q) - 1 = (q - p) / (z - q) by
        field_simp [sub_ne_zero.2 h2]; ring, norm_div, div_lt_one (norm_pos_iff.2 (sub_ne_zero.2 h2))]
      linarith [norm_sub_le q p, norm_sub_norm_le z q, hcentre i₀, hcentre i₁]
    have hre : 0 < ((z - p) / (z - q)).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hd.le)).1
      have h' : |((z - p) / (z - q) - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hd
      rw [Complex.sub_re, Complex.one_re] at h'
      linarith [(abs_lt.1 h').1]
    have h := congrArg Complex.re h0
    simp only [Q, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.zero_re] at h
    nlinarith [mul_nonneg (sub_nonneg.2 hρ1) hre.le]
  let ι : X → ℂ := Function.extend c Q fun _ => 1
  have hι : ∀ z, ι (c z) = Q z := fun z => hc.injective.extend_apply _ _ _
  have hfar : ∀ x, x ∉ c '' closedBall 0 (R + 1) → ι x = 1 := fun x hx => by
    by_cases h : ∃ z, c z = x
    · obtain ⟨z, rfl⟩ := h
      have hz : R + 1 < ‖z‖ := by
        by_contra hle
        exact hx ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
      have : ρ z = 1 := by
        rw [show ρ z = max 0 (min 1 (‖z‖ - R)) from rfl, min_eq_left (by linarith),
          max_eq_right zero_le_one]
      simp [hι, Q, this]
    · exact Function.extend_apply' _ _ _ h
  have hιc : ∀ x ∈ Z, ContinuousAt ι x := fun x hx => by
    by_cases h : x ∈ c '' closedBall 0 (R + 1)
    · obtain ⟨z, -, rfl⟩ := h
      exact (hc.continuousAt_iff (g := ι)).1 <| (hQc z (hoff z hx).2).congr
        (Filter.Eventually.of_forall fun w => (hι w).symm)
    · exact (continuousAt_const (y := (1 : ℂ))).congr <| Filter.eventually_of_mem
        ((((isCompact_closedBall (0 : ℂ) (R + 1)).image hc.continuous).isClosed.isOpen_compl).mem_nhds
          h) fun w hw => (hfar w hw).symm
  let ιZ : C(Z, ℂ) := ⟨fun x => ι x,
    continuous_iff_continuousAt.2 fun x => (hιc x x.2).comp continuousAt_subtype_val⟩
  have hιne : ∀ x : Z, ιZ x ≠ 0 := fun x => by
    show ι (x : X) ≠ 0
    by_cases h : ∃ z, c z = (x : X)
    · obtain ⟨z, hz⟩ := h
      rw [← hz, hι]
      exact hQne z (hoff z (hz ▸ x.2)).1 (hoff z (hz ▸ x.2)).2
    · rw [show ι (x : X) = 1 from Function.extend_apply' _ _ _ h]
      exact one_ne_zero
  refine ⟨Disc.directionFrom 0 ιZ hιne, fun i ε γ hγ => ?_⟩
  -- the two directions along the circle
  let w : C(Circle, ℂ) :=
    ⟨fun u => (3 * i : ℕ) + rowRadius • ((u ^ (ε : ℤ) : Circle) : ℂ), continuous_const.add
      ((continuous_subtype_val.comp (continuous_zpow (G := Circle) (ε : ℤ))).const_smul rowRadius)⟩
  have hwc : ∀ u, w u ∈ closedBall (((3 * i : ℕ) : ℂ)) rowRadius := fun u => by
    show _ + rowRadius • ((u ^ (ε : ℤ) : Circle) : ℂ) ∈ _
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg ha.le]
  have hcen : ∀ j : Fin n, j ≠ i →
      ((3 * j : ℕ) : ℂ) ∉ closedBall (((3 * i : ℕ) : ℂ)) rowRadius := fun j hj h => by
    rw [mem_closedBall, dist_eq_norm] at h
    linarith [three_le_norm_row_sub (fun e => hj (Fin.ext e) : (j : ℕ) ≠ i), rowRadius_lt]
  have hwp : ∀ u, w u ≠ p ∧ w u ≠ q := fun u =>
    hoff (w u) (by rw [← show (γ u : X) = c (w u) from hγ u]; exact (γ u).2)
  let Dp := Disc.directionFrom p w fun u => (hwp u).1
  let Dq := Disc.directionFrom q w fun u => (hwp u).2
  have hdir : (Disc.directionFrom 0 ιZ hιne).comp γ =
      ⟨fun z => Dp z ^ (1 : ℤ) * Dq z ^ (-1 : ℤ),
        ((continuous_zpow 1).comp Dp.continuous).mul ((continuous_zpow (-1)).comp Dq.continuous)⟩ := by
    ext u : 1
    apply Circle.ext
    have hρ : ρ (w u) = 0 := by
      have h1 : ‖w u‖ ≤ R := by
        have := (norm_le_norm_add_norm_sub' (w u) ((3 * i : ℕ) : ℂ))
        have h2 := mem_closedBall_iff_norm.1 (hwc u)
        linarith [hcentre i, rowRadius_lt]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hval : ιZ (γ u) = (w u - p) / (w u - q) := by
      show ι (γ u : X) = _
      rw [show (γ u : X) = c (w u) from hγ u, hι]
      simp [Q, hρ]
    simp only [ContinuousMap.comp_apply, Disc.coe_directionFrom, sub_zero, hval,
      ContinuousMap.coe_mk, zpow_one, zpow_neg, Circle.coe_mul, Circle.coe_inv, Dp, Dq]
    rw [norm_div, Complex.ofReal_div]
    have h1 : ((‖w u - p‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hwp u).1))
    have h2 : ((‖w u - q‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hwp u).2))
    field_simp
  rw [hdir, Circle.degree_zpow_mul_zpow]
  have hself : ∀ (o : ℂ) (hw : ∀ u, w u ≠ o), o = ((3 * i : ℕ) : ℂ) →
      Circle.degree (Disc.directionFrom o w hw) = (ε : ℤ) := by
    rintro o hw rfl
    refine Eq.trans (congrArg Circle.degree ?_) (Circle.degree_zpow (ε : ℤ))
    ext u : 1
    apply Circle.ext
    rw [Disc.coe_directionFrom,
      show w u - ((3 * i : ℕ) : ℂ) = rowRadius • ((u ^ (ε : ℤ) : Circle) : ℂ) from add_sub_cancel_left _ _,
      norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg ha.le, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ha.ne')]
    rfl
  have hother : ∀ (o : ℂ) (hw : ∀ u, w u ≠ o), o ∉ closedBall (((3 * i : ℕ) : ℂ)) rowRadius →
      Circle.degree (Disc.directionFrom o w hw) = 0 := fun o hw ho => by
    have h := SimpleLoop.degree_directionFrom_comp_of_mem_closedBall w o hw
      (α := ContinuousMap.id Circle) ha.le hwc ho
    rwa [ContinuousMap.comp_id] at h
  rcases eq_or_ne i i₀ with rfl | h₀
  · simp [Dp, Dq, hself p _ hp, hother q _ (hcen i₁ hne.symm)]
  · rw [if_neg h₀]
    rcases eq_or_ne i i₁ with rfl | h₁
    · simp [Dp, Dq, hself q _ hq, hother p _ (hcen i₀ hne)]
    · simp [Dp, Dq, h₁, hother p _ (hcen i₀ h₀.symm), hother q _ (hcen i₁ h₁.symm)]

end Surface
