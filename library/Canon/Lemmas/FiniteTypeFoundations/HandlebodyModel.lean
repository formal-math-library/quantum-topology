/-
The cube with handles is the standard handlebody.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.BranchedCover.BridgeModel.RadialBend
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyModel.TubeBody
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The cube with handles is the standard handlebody

`FiniteTypeFoundations.standardHandlebody g` is a cube with `g` solid half tubes on its top face and
`Manifold3.handlebody g` is a disc with `g` holes times an interval.  For `g = 0` both are convex.
For `g > 0` the first is carried to a disc with holes times an interval, where the radii of the
holes depend on the height, and the holes are then bent to constant radii.

## Main results

* `FiniteTypeFoundations.HandlebodyModel.nonempty_homeomorph_handlebody`: the two are homeomorphic.
-/

open Set BranchedCover.BridgeModel

noncomputable section

namespace FiniteTypeFoundations.HandlebodyModel

/-- Homeomorphisms that move points of disjoint sets only, taken together. -/
theorem exists_glued {X : Type*} [TopologicalSpace X] {B : ℕ → Set X}
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {Φ : ℕ → X ≃ₜ X}
    (hΦ : ∀ k, ∀ x ∉ B k, Φ k x = x) (m : ℕ) :
    ∃ Θ : X ≃ₜ X, ∀ x, (∀ k < m, x ∈ B k → Θ x = Φ k x) ∧ ((∀ k < m, x ∉ B k) → Θ x = x) := by
  induction m with
  | zero => exact ⟨Homeomorph.refl X, fun x => ⟨fun k hk => absurd hk k.not_lt_zero, fun _ => rfl⟩⟩
  | succ m ih =>
    obtain ⟨Θ, hΘ⟩ := ih
    refine ⟨(Φ m).trans Θ, fun x => ⟨fun k hk hx => ?_, fun hx => ?_⟩⟩
    · show Θ (Φ m x) = _
      rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hkm
      · have h1 : Φ k x ∈ B k := by
          by_contra h1
          rw [(Φ k).injective (hΦ k _ h1)] at h1
          exact h1 hx
        exact (hΘ _).2 fun j hj hxj => disjoint_left.1 (hB j k hj.ne) hxj h1
      · rw [hΦ m x fun hxm => disjoint_left.1 (hB k m hkm.ne) hx hxm]
        exact (hΘ x).1 k hkm hx
    · show Θ (Φ m x) = _
      rw [hΦ m x (hx m m.lt_succ_self)]
      exact (hΘ x).2 fun k hk => hx k (hk.trans m.lt_succ_self)

/-- The holes of a disc are bent to the radius `1 / 4`. -/
theorem exists_rounded (g : ℕ) : ∃ Θ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), ∀ q, (Θ q).2 = q.2 ∧
    (‖(Θ q).1‖ ≤ g + 1 ↔ ‖q.1‖ ≤ g + 1) ∧
    ∀ k < g, (1 / 4 ≤ ‖(Θ q).1 - k‖ ↔ 1 / 4 - breadth q.2 ≤ ‖q.1 - k‖) := by
  have hA : Continuous fun s => 1 / 4 - breadth s := by unfold breadth; fun_prop
  have hA0 : ∀ s, 0 < 1 / 4 - breadth s := fun s => by linarith [(breadth_mem s).2]
  have hA1 : ∀ s, 1 / 4 - breadth s < 9 / 20 := fun s => by linarith [(breadth_mem s).1]
  choose Φ h2 hn hfix using fun k : ℕ => exists_homeomorph_radial 0 (9 / 20) le_rfl (k : ℂ) hA
    (continuous_const (y := (1 : ℝ) / 4)) hA0 hA1 (fun _ => by norm_num) fun _ => by norm_num
  have hsep : ∀ i j : ℕ, i ≠ j → ∀ w : ℂ, ‖w - i‖ < 9 / 20 → 9 / 20 ≤ ‖w - j‖ := by
    intro i j hij w hw
    have h1 : (1 : ℝ) ≤ ‖((i : ℂ) - j)‖ := by
      rw [show ((i : ℂ) - j) = (((i : ℝ) - j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij) : (i : ℤ) - j ≠ 0)
    have h3 : ‖((i : ℂ) - j)‖ ≤ ‖w - j‖ + ‖w - i‖ := by
      calc ‖((i : ℂ) - j)‖ = ‖(w - j) - (w - i)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  obtain ⟨Θ, hΘ⟩ := exists_glued (B := fun k => {q : ℂ × ℝ | ‖q.1 - k‖ < 9 / 20})
    (fun i j hij => disjoint_left.2 fun q hi hj => (hsep i j hij _ hi).not_gt hj)
    (fun k q hq => hfix k q (.inr (not_lt.1 hq))) g
  refine ⟨Θ, fun q => ?_⟩
  by_cases h : ∃ k < g, ‖q.1 - k‖ < 9 / 20
  · obtain ⟨k, hk, hqk⟩ := h
    rw [(hΘ q).1 k hk hqk]
    have hmono : StrictMono fun r => bend 0 (1 / 4 - breadth q.2) (1 / 4) (9 / 20) r :=
      fun r r' h => bend_lt_bend (hA0 _) (hA1 _) (by norm_num) (by norm_num) h
    have hΦk : ‖(Φ k q).1 - k‖ < 9 / 20 := by
      have h3 := hmono hqk
      beta_reduce at h3
      rwa [bend_of_ge (hA1 _) le_rfl, ← hn] at h3
    have hin : ∀ w : ℂ, ‖w - k‖ < 9 / 20 → ‖w‖ ≤ (g : ℝ) + 1 := fun w hw => by
      have h1 := norm_sub_norm_le w (k : ℂ)
      have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      rw [Complex.norm_natCast] at h1
      linarith
    refine ⟨h2 k q, iff_of_true (hin _ hΦk) (hin _ hqk), fun j hj => ?_⟩
    rcases eq_or_ne k j with rfl | hkj
    · have h3 := hmono.le_iff_le (a := 1 / 4 - breadth q.2) (b := ‖q.1 - k‖)
      beta_reduce at h3
      rwa [bend_apply_self (hA0 _) (hA1 _), ← hn] at h3
    · refine iff_of_true ?_ ?_
      · linarith [hsep k j hkj _ hΦk]
      · linarith [hsep k j hkj _ hqk, hA1 q.2]
  · push Not at h
    rw [(hΘ q).2 fun k hk => not_lt.2 (h k hk)]
    exact ⟨rfl, Iff.rfl, fun k hk => iff_of_true (by linarith [h k hk]) (by
      linarith [h k hk, hA1 q.2])⟩

/-- The distance of a real number from the centres `0, …, g - 1`. -/
def gap (g : ℕ) (x : ℝ) : ℝ := Metric.infDist x ((fun k : ℕ => (k : ℝ)) '' Iio g)

theorem continuous_gap (g : ℕ) : Continuous (gap g) := Metric.continuous_infDist_pt _

/-- The nearest centre is at most as far as any. -/
theorem gap_le {g k : ℕ} (hk : k < g) (x : ℝ) : gap g x ≤ |x - k| :=
  (Metric.infDist_le_dist_of_mem (mem_image_of_mem (fun k : ℕ => (k : ℝ)) (mem_Iio.2 hk))).trans_eq
    (Real.dist_eq _ _)

/-- Some centre is the nearest one. -/
theorem exists_gap_eq {g : ℕ} (hg : 0 < g) (x : ℝ) : ∃ k < g, gap g x = |x - k| := by
  have hc := ((finite_Iio g).image fun k : ℕ => (k : ℝ)).isCompact
  obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ :=
    hc.exists_infDist_eq_dist ⟨_, mem_image_of_mem _ (mem_Iio.2 hg)⟩ x
  exact ⟨k, hk, h.trans (Real.dist_eq _ _)⟩

/-- A centre at distance less than one half is the nearest one. -/
theorem gap_eq {g k : ℕ} (hk : k < g) {x : ℝ} (hx : |x - k| < 1 / 2) : gap g x = |x - k| := by
  obtain ⟨j, hj, h⟩ := exists_gap_eq (Nat.zero_lt_of_lt hk) x
  rcases eq_or_ne j k with rfl | hjk
  · exact h
  · have h1 := gap_le hk x
    have h2 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hjk) : (j : ℤ) - k ≠ 0)
    have h3 := abs_sub_le (j : ℝ) x k
    rw [abs_sub_comm (j : ℝ) x] at h3
    linarith

theorem norm_mk_sub (x z : ℝ) (k : ℕ) : ‖(⟨x, z⟩ : ℂ) - k‖ = √((x - k) ^ 2 + z ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- The coordinates `x` and `z` as one complex number. -/
def complexCoords : Triple ≃ₜ ℂ × ℝ :=
  Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl ℝ)

/-- **The disc with holes times an interval is the handlebody.** -/
theorem exists_homeomorph_holedDisc {g : ℕ} (hg : 0 < g) :
    ∃ Θ : Triple ≃ₜ ℂ × ℝ, ∀ q, q ∈ holedDisc (gap g) g ↔ Θ q ∈ Manifold3.handlebody g := by
  obtain ⟨Θ, hΘ⟩ := exists_rounded g
  let a : ℝ ≃ₜ ℝ := (Homeomorph.addRight (1 : ℝ)).trans (Homeomorph.mulRight₀ (1 / 2) (by norm_num))
  refine ⟨(complexCoords.trans Θ).trans ((Homeomorph.refl ℂ).prodCongr a),
    fun ⟨⟨x, z⟩, s⟩ => ?_⟩
  obtain ⟨h2, hw, hh⟩ := hΘ (⟨x, z⟩, s)
  show _ ↔ ((Θ (⟨x, z⟩, s)).1, ((Θ (⟨x, z⟩, s)).2 + 1) * (1 / 2)) ∈ _
  simp only [holedDisc, Manifold3.handlebody, Manifold3.discWithHoles, mem_ofPred_eq, mem_prod,
    mem_Icc]
  have h3 : (1 / 4 - breadth s) ^ 2 ≤ gap g x ^ 2 + z ^ 2 ↔
      ∀ k < g, 1 / 4 ≤ ‖(Θ (⟨x, z⟩, s)).1 - k‖ := by
    have hb : 0 ≤ 1 / 4 - breadth s := by linarith [(breadth_mem s).2]
    have h4 : ∀ k < g, (1 / 4 ≤ ‖(Θ (⟨x, z⟩, s)).1 - k‖ ↔
        (1 / 4 - breadth s) ^ 2 ≤ |x - k| ^ 2 + z ^ 2) := fun k hk => by
      rw [hh k hk, norm_mk_sub, Real.le_sqrt hb (by positivity), sq_abs]
    rw [forall₂_congr h4]
    constructor
    · intro h k hk
      have h5 : gap g x ^ 2 ≤ |x - k| ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg (gap_le hk x) 2
      linarith
    · intro h
      obtain ⟨k, hk, hx⟩ := exists_gap_eq hg x
      rw [hx]
      exact h k hk
  rw [h2, hw, h3, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_left (by positivity), abs_le]
  constructor
  · rintro ⟨⟨h4, h5⟩, h6⟩
    exact ⟨h6, by linarith, by linarith⟩
  · rintro ⟨h6, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, h6⟩

/-- The stretched coordinates. -/
def stretch (g : ℕ) : Space ≃ₜ Triple where
  toFun q := (((((g : ℝ) + 1) / 2 * (q 0 + 1) - 1), q 2), q 1)
  invFun p := !₂[(p.1.1 + 1) / (((g : ℝ) + 1) / 2) - 1, p.2, p.1.2]
  left_inv q := by
    have : ((g : ℝ) + 1) / 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp
    field_simp
    ring
  right_inv p := by
    have : ((g : ℝ) + 1) / 2 ≠ 0 := by positivity
    ext <;> simp
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- In the stretched coordinates the cube with handles is the box with half tubes. -/
theorem mem_standardHandlebody_iff {g : ℕ} (hg : 0 < g) (q : Space) :
    q ∈ standardHandlebody g ↔ stretch g q ∈ roundBody (gap g) (Icc (-1) g) := by
  have hg0 : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = ((g : ℝ) + 1) / 2 * (q 0 + 1) - 1 := ⟨_, rfl⟩
  have h1 : |q 0| ≤ 1 ↔ X ∈ Icc (-1 : ℝ) g := by
    rw [abs_le, mem_Icc, hX]
    constructor
    · rintro ⟨h, h'⟩
      constructor <;> nlinarith
    · rintro ⟨h, h'⟩
      constructor
      · by_contra hc
        nlinarith
      · by_contra hc
        nlinarith
  have h2 : (√(gap g X ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 + q 1 ^ 2 ≤ 1 / 144 ↔
      ∃ i, coreDistSq g i q ≤ (1 / 12) ^ 2 := by
    have h3 : ∀ i : Fin g, coreDistSq g i q =
        (√(|X - (i : ℕ)| ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 + q 1 ^ 2 := fun i => by
      rw [coreDistSq, sq_abs, show handleCoord g i q = X - (i : ℕ) by rw [handleCoord, hX]; ring]
    constructor
    · intro h
      obtain ⟨k, hk, hx⟩ := exists_gap_eq hg X
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [h3, ← hx]
      linarith
    · rintro ⟨i, hi⟩
      rw [h3] at hi
      have h4 : √(|X - (i : ℕ)| ^ 2 + q 2 ^ 2) ≤ 1 / 3 := by
        have := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (q 1)] :
          (√(|X - (i : ℕ)| ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2) (by norm_num)
        linarith [this.2]
      have h5 : |X - (i : ℕ)| ≤ √(|X - (i : ℕ)| ^ 2 + q 2 ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (q 2)])
      rw [gap_eq i.2 (by linarith)]
      linarith
  show _ ↔ _ - 1 ∈ _ ∧ (_ ∧ |q 1| ≤ 1 ∨ 0 < q 2 ∧
    (√(gap g (_ - 1) ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 + q 1 ^ 2 ≤ 1 / 144)
  rw [← hX, ← h1, h2]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h3, h4 | ⟨h4, h5⟩⟩
    · exact Or.inl ⟨h4, h3⟩
    · rcases h4.eq_or_lt with h6 | h6
      · have h7 : q 2 ∈ Icc (-2 : ℝ) 0 := ⟨by linarith, h6.ge⟩
        exact Or.inl ⟨h7, h3⟩
      · exact Or.inr ⟨h6, h5⟩
  · rintro (⟨h4, h3⟩ | ⟨h4, h5⟩)
    · exact ⟨h3, Or.inl h4⟩
    · refine ⟨?_, Or.inr ⟨h4.le, h5⟩⟩
      have h6 := h2.2 h5
      refine abs_le_of_sq_le_sq ?_ zero_le_one
      linarith [sq_nonneg (√(gap g X ^ 2 + q 2 ^ 2) - 1 / 4)]

/-- With handles some homeomorphism of space carries the one body onto the other. -/
theorem exists_homeomorph_handlebody_of_pos {g : ℕ} (hg : 0 < g) :
    ∃ Θ : Space ≃ₜ ℂ × ℝ, ∀ q, q ∈ standardHandlebody g ↔ Θ q ∈ Manifold3.handlebody g := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hfar : ∀ x : ℝ, (∀ k < g, 1 / 4 ≤ |x - (k : ℕ)|) → 1 / 4 ≤ gap g x := fun x h => by
    obtain ⟨k, hk, hx⟩ := exists_gap_eq hg x
    exact hx ▸ h k hk
  have hO : Continuous fun x : ℝ => √(max 1 (((g : ℝ) + 1) ^ 2 - x ^ 2)) := by fun_prop
  obtain ⟨Θ, hΘ⟩ : Carried (roundBody (gap g) (Icc (-1) g)) (holedDisc (gap g) g) :=
    (carried_cutBody (continuous_gap g) _).trans <| (carried_slopedBody _).trans <|
      (carried_thickBody (continuous_gap g) _).trans <|
      (carried_holedBody (continuous_gap g) (fun _ => Metric.infDist_nonneg) _ hO fun x =>
        Real.one_le_sqrt.2 (le_max_left _ _)).trans <|
      (carried_cutDisc hg1 fun x hx => hfar x fun k _ => by
        rw [abs_of_nonpos (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])]
        linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]).trans <|
      carried_holedDisc hg1 fun x hx => hfar x fun k hk => by
        have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
        exact le_abs.2 (Or.inl (by linarith))
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_holedDisc hg
  exact ⟨((stretch g).trans Θ).trans Φ, fun q =>
    (mem_standardHandlebody_iff hg q).trans ((hΘ _).trans (hΦ _))⟩

/-- Without handles both bodies are convex. -/
theorem nonempty_homeomorph_handlebody_zero :
    Nonempty (standardHandlebody 0 ≃ₜ Manifold3.handlebody 0) := by
  -- the box, in the same space as the handlebody
  let A : Set (ℂ × ℝ) := (Icc (-1) 0 ×ℂ Icc (-2) 0) ×ˢ Icc (-1) 1
  have hA : ∀ q, q ∈ standardHandlebody 0 ↔ complexCoords (stretch 0 q) ∈ A := fun q => by
    rw [show complexCoords (stretch 0 q) = (⟨((0 : ℕ) + 1) / 2 * (q 0 + 1) - 1, q 2⟩, q 1) from rfl]
    simp only [standardHandlebody, A, mem_ofPred_eq, mem_prod, Complex.mem_reProdIm, abs_le,
      mem_Icc, IsEmpty.exists_iff, and_false, or_false, Nat.cast_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, h4⟩, h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  have hAc : IsClosed A := (isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Icc
  have hB : Manifold3.handlebody 0 = Metric.closedBall 0 1 ×ˢ Icc 0 1 := by
    ext q
    simp [Manifold3.handlebody, Manifold3.discWithHoles]
  obtain ⟨h, -, h₁, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := A) ((((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)).prod (convex_Icc _ _)) (by
      rw [interior_prod_eq, Complex.interior_reProdIm, interior_Icc, interior_Icc, interior_Icc]
      exact ⟨(⟨-1 / 2, -1⟩, 0), ⟨by norm_num, by norm_num⟩, by norm_num⟩)
    (((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _)).prod
      (Metric.isBounded_Icc _ _))
  obtain ⟨h', -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := Manifold3.handlebody 0) (by
      rw [hB]
      exact (convex_closedBall _ _).prod (convex_Icc _ _)) (by
      rw [hB, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
      exact ⟨(0, 1 / 2), Metric.mem_ball_self one_pos, by norm_num, by norm_num⟩)
    (by
      rw [hB]
      exact Metric.isBounded_closedBall.prod (Metric.isBounded_Icc _ _))
  rw [hAc.closure_eq] at h₁
  rw [hB, (Metric.isClosed_closedBall.prod isClosed_Icc).closure_eq, ← hB] at h₂
  refine ⟨((((stretch 0).trans complexCoords).trans h).trans h'.symm).subtype fun q => ?_⟩
  rw [hA, ← h.injective.mem_set_image, h₁, ← h₂]
  rw [h'.image_eq_preimage_symm]
  rfl

/-- **The cube with `g` handles is the standard handlebody of genus `g`.** -/
theorem nonempty_homeomorph_handlebody (g : ℕ) :
    Nonempty (standardHandlebody g ≃ₜ Manifold3.handlebody g) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact nonempty_homeomorph_handlebody_zero
  · obtain ⟨Θ, hΘ⟩ := exists_homeomorph_handlebody_of_pos hg
    exact ⟨Θ.subtype hΘ⟩

end FiniteTypeFoundations.HandlebodyModel
