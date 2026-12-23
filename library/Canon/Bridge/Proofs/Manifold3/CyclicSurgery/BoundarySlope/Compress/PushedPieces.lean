/-
The two pieces of a split with one tube of the first piece given to the second.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Collar

/-!
# The tube on an annulus of the first piece

In the collar of the torus the first piece lies, over the open window of angles between `l - 1`
and `l + 2`, above the annulus `l` only.  When the part of it below height one is given to the
second piece, the two new pieces meet in the surface tubed along the annulus, pushed off the
torus.  At each of its points this surface has a chart `H² × ℝ` with the pieces on the two
sides: a corner is flattened by the change of coordinates of a tubed surface.

## Main definitions

* `CyclicSurgery.Split.band`, `window`: the angles of the annulus and an open set about them.
* `CyclicSurgery.Split.pushedOne`, `pushedTwo`, `pushedTube`: the new pieces and their surface.

## Main results

* `CyclicSurgery.Split.exists_pushed_chart`: the charts.
* `CyclicSurgery.Split.torus_mem_pushedTube_iff`: the trace on the torus.
-/

open Set Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The point of the circle at the angle `t * π / num`. -/
def rimAngle (t : ℝ) : Circle := Circle.exp (π * t / S.num)

/-- The angles of the annulus `l`. -/
def band (l : ℕ) : Set Circle := S.rimAngle '' Icc (l : ℝ) (l + 1)

/-- The open window of angles about the annulus `l`. -/
def window (l : ℕ) : Set Circle := S.rimAngle '' Ioo ((l : ℝ) - 1) (l + 2)

/-- The part of the collar over the window below height one. -/
def notch (l : ℕ) : Set M := S.collar '' {p | p.1.2 ∈ S.window l ∧ p.2 < 1}

/-- The tube: the part of the collar over the annulus up to height one. -/
def tube (l : ℕ) : Set M := S.collar '' {p | p.1.2 ∈ S.band l ∧ p.2 ≤ 1}

/-- The first piece without the tube. -/
def pushedOne (l : ℕ) : Set M := S.pieceOne \ S.notch l

/-- The second piece with the tube. -/
def pushedTwo (l : ℕ) : Set M := S.pieceTwo ∪ S.tube l

/-- The surface tubed along the annulus and pushed off the torus. -/
def pushedTube (l : ℕ) : Set M := S.pushedOne l ∩ S.pushedTwo l

theorem continuous_rimAngle : Continuous S.rimAngle :=
  Circle.exp.continuous.comp (by fun_prop)

/-- Angles agree when they differ by whole turns. -/
theorem rimAngle_eq_iff {s t : ℝ} :
    S.rimAngle s = S.rimAngle t ↔ ∃ m : ℤ, s = t + m * (2 * S.num) := by
  have hn : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  refine Circle.exp_eq_exp.trans (exists_congr fun m => ?_)
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]
    field_simp

/-- Every point of the circle has an angle. -/
theorem exists_rimAngle_eq (θ : Circle) : ∃ t, S.rimAngle t = θ := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective θ
  have hn : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  exact ⟨x * S.num / π, congrArg Circle.exp (by field_simp)⟩

/-- The height test at an angle. -/
theorem im_rimAngle_pow (t : ℝ) : ((S.rimAngle t : ℂ) ^ S.num).im = sin (π * t) :=
  S.im_exp_pow_num t

theorem isCompact_band (l : ℕ) : IsCompact (S.band l) := isCompact_Icc.image S.continuous_rimAngle

theorem isOpen_window (l : ℕ) : IsOpen (S.window l) := by
  have hn : π / (S.num : ℝ) ≠ 0 := div_ne_zero pi_ne_zero (Nat.cast_ne_zero.2 S.num_pos.ne')
  have e : S.rimAngle = Circle.exp ∘ Homeomorph.mulLeft₀ _ hn :=
    funext fun t => congrArg Circle.exp (mul_div_right_comm π t (S.num : ℝ))
  rw [window, e]
  exact (isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ _ hn).isOpenMap) _ isOpen_Ioo

theorem band_subset_window (l : ℕ) : S.band l ⊆ S.window l :=
  image_mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Over the window the first piece is over the annulus. -/
theorem mem_band_of_mem_window {l : ℕ} (hl : Odd l) {θ : Circle} (hθ : θ ∈ S.window l)
    (h : ((θ : ℂ) ^ S.num).im ≤ 0) : θ ∈ S.band l := by
  obtain ⟨t, ht, rfl⟩ := hθ
  rw [S.im_rimAngle_pow, show π * t = π * (t - l) + l * π by ring, sin_add_nat_mul_pi,
    hl.neg_one_pow, neg_one_mul, neg_nonpos] at h
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra hlt
    have := sin_neg_of_neg_of_neg_pi_lt (x := π * (t - l)) (by nlinarith [pi_pos, not_le.1 hlt])
      (by nlinarith [pi_pos, ht.1])
    linarith
  · by_contra hlt
    have : 0 < sin (π * (t - l) - π) := sin_pos_of_pos_of_lt_pi
      (by nlinarith [pi_pos, not_le.1 hlt]) (by nlinarith [pi_pos, ht.2])
    rw [sin_sub_pi] at this
    linarith

/-- The height test is not positive on the annulus. -/
theorem im_pow_nonpos_of_mem_band {l : ℕ} (hl : Odd l) {θ : Circle} (hθ : θ ∈ S.band l) :
    ((θ : ℂ) ^ S.num).im ≤ 0 := by
  obtain ⟨t, ht, rfl⟩ := hθ
  rw [S.im_rimAngle_pow]
  have := neg_one_pow_mul_sin_nonneg (l := l) ht
  rw [hl.neg_one_pow, neg_one_mul, neg_nonneg] at this
  exact this

theorem collar_mem_pushedOne (l : ℕ) (p : (Circle × Circle) × ℝ≥0) :
    S.collar p ∈ S.pushedOne l ↔
      ((p.1.2 : ℂ) ^ S.num).im ≤ 0 ∧ ¬ (p.1.2 ∈ S.window l ∧ p.2 < 1) := by
  rw [pushedOne, mem_sdiff, S.collar_mem_pieceOne, notch,
    S.isOpenEmbedding_collar.injective.mem_set_image, mem_ofPred_eq]

theorem collar_mem_pushedTwo (l : ℕ) (p : (Circle × Circle) × ℝ≥0) :
    S.collar p ∈ S.pushedTwo l ↔
      0 ≤ ((p.1.2 : ℂ) ^ S.num).im ∨ p.1.2 ∈ S.band l ∧ p.2 ≤ 1 := by
  rw [pushedTwo, mem_union, S.collar_mem_pieceTwo, tube,
    S.isOpenEmbedding_collar.injective.mem_set_image, mem_ofPred_eq]

/-- The low part of the collar is closed. -/
theorem isClosed_collar_low [T2Space M] : IsClosed (S.collar '' {p | p.2 ≤ 1}) := by
  refine (IsCompact.image ?_ S.isOpenEmbedding_collar.continuous).isClosed
  have : {p : (Circle × Circle) × ℝ≥0 | p.2 ≤ 1} = univ ×ˢ Icc 0 1 := by ext p; simp
  rw [this]
  exact isCompact_univ.prod isCompact_Icc

theorem isClosed_pushedOne (l : ℕ) : IsClosed (S.pushedOne l) :=
  S.isClosed_pieceOne.sdiff (S.isOpenEmbedding_collar.isOpenMap _
    (((S.isOpen_window l).preimage (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)))

theorem isClosed_pushedTwo [T2Space M] (l : ℕ) : IsClosed (S.pushedTwo l) := by
  refine S.isClosed_pieceTwo.union (IsCompact.image ?_ S.isOpenEmbedding_collar.continuous).isClosed
  have : {p : (Circle × Circle) × ℝ≥0 | p.1.2 ∈ S.band l ∧ p.2 ≤ 1} =
      (univ ×ˢ S.band l) ×ˢ Icc 0 1 := by ext p; simp
  rw [this]
  exact (isCompact_univ.prod (S.isCompact_band l)).prod isCompact_Icc

theorem isClosed_pushedTube [T2Space M] (l : ℕ) : IsClosed (S.pushedTube l) :=
  (S.isClosed_pushedOne l).inter (S.isClosed_pushedTwo l)

theorem pushedOne_union_pushedTwo {l : ℕ} (hl : Odd l) :
    S.pushedOne l ∪ S.pushedTwo l = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases (S.union_eq_univ ▸ mem_univ x : x ∈ S.pieceOne ∪ S.pieceTwo) with h | h
  · by_cases hn : x ∈ S.notch l
    · obtain ⟨p, ⟨hw, h1⟩, rfl⟩ := hn
      exact .inr (.inr ⟨p, ⟨S.mem_band_of_mem_window hl hw ((S.collar_mem_pieceOne p).1 h),
        h1.le⟩, rfl⟩)
    · exact .inl ⟨h, hn⟩
  · exact .inr (.inl h)

/-- The pushed surface meets the torus in the circles off the annulus. -/
theorem torus_mem_pushedTube_iff {l : ℕ} (hl : Odd l) (q : Circle × Circle) :
    S.torus q ∈ S.pushedTube l ↔ ((q.2 : ℂ) ^ S.num).im = 0 ∧ q.2 ∉ S.band l := by
  show S.collar (q, 0) ∈ S.pushedTube l ↔ _
  rw [pushedTube, mem_inter_iff, collar_mem_pushedOne, collar_mem_pushedTwo]
  simp only [zero_lt_one, and_true, zero_le_one]
  constructor
  · rintro ⟨⟨h1, hw⟩, h2⟩
    have hb : q.2 ∉ S.band l := fun hb => hw (S.band_subset_window l hb)
    exact ⟨le_antisymm h1 (h2.resolve_right hb), hb⟩
  · rintro ⟨h0, hb⟩
    exact ⟨⟨h0.le, fun hw => hb (S.mem_band_of_mem_window hl hw h0.le)⟩, .inl h0.ge⟩

/-- The collar in angles. -/
def rimChart (p : ℝ × ℝ × ℝ≥0) : M := S.collar ((Circle.exp p.1, S.rimAngle p.2.1), p.2.2)

theorem isLocalHomeomorph_rimChart : IsLocalHomeomorph S.rimChart := by
  have hn : π / (S.num : ℝ) ≠ 0 := div_ne_zero pi_ne_zero (Nat.cast_ne_zero.2 S.num_pos.ne')
  have hθ : IsLocalHomeomorph S.rimAngle := by
    have e : S.rimAngle = Circle.exp ∘ Homeomorph.mulLeft₀ _ hn :=
      funext fun t => congrArg Circle.exp (mul_div_right_comm π t (S.num : ℝ))
    rw [e]
    exact isLocalHomeomorph_circleExp.comp (Homeomorph.mulLeft₀ _ hn).isLocalHomeomorph
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨a, ha, hae⟩ := isLocalHomeomorph_circleExp p.1
  obtain ⟨b, hb, hbe⟩ := hθ p.2.1
  have : Nonempty ((Circle × Circle) × ℝ≥0) := ⟨((1, 1), 0)⟩
  refine ⟨((a.prod (b.prod (OpenPartialHomeomorph.refl ℝ≥0))).transHomeomorph
    (Homeomorph.prodAssoc Circle Circle ℝ≥0).symm).trans
      (S.isOpenEmbedding_collar.toOpenPartialHomeomorph _), ?_, fun x _ => ?_⟩
  · simp [ha, hb]
  · show S.rimChart x = S.collar ((a x.1, b x.2.1), x.2.2)
    rw [rimChart, hae, hbe]

/-- Height one becomes level zero, above height zero. -/
def liftHeight : OpenPartialHomeomorph ℝ≥0 ℝ where
  toFun h := (h : ℝ) - 1
  invFun x := (x + 1).toNNReal
  source := Ioi 0
  target := Ioi (-1)
  map_source' h hh := by
    have : (0 : ℝ) < h := hh
    show (-1 : ℝ) < h - 1
    linarith
  map_target' x hx := Real.toNNReal_pos.2 (by linarith [show (-1 : ℝ) < x from hx])
  left_inv' h _ := by simp
  right_inv' x hx := by
    show ((x + 1).toNNReal : ℝ) - 1 = x
    rw [Real.coe_toNNReal _ (by linarith [show (-1 : ℝ) < x from hx])]
    ring
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (NNReal.continuous_coe.sub continuous_const).continuousOn
  continuousOn_invFun := (continuous_real_toNNReal.comp (by fun_prop)).continuousOn

/-- The coordinates about a point of a straight line of the surface at any height. -/
def lineHomeo (σ t₀ : ℝ) (hσ : σ ≠ 0) : ℝ × ℝ × ℝ≥0 ≃ₜ EuclideanHalfSpace 2 × ℝ where
  toFun p := (⟨!₂[(p.2.2 : ℝ), p.1], by simp⟩, -(σ * (π * (p.2.1 - t₀))))
  invFun q := (q.1.1 1, t₀ - q.2 / (σ * π), ⟨q.1.1 0, q.1.2⟩)
  left_inv p := by
    refine Prod.ext (by simp) (Prod.ext ?_ (NNReal.eq (by simp; rfl)))
    show t₀ - -(σ * (π * (p.2.1 - t₀))) / (σ * π) = p.2.1
    field_simp
    ring
  right_inv q := by
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp; rfl)) ?_
    show -(σ * (π * (t₀ - q.2 / (σ * π) - t₀))) = q.2
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Near a zero the height test has the sign of the linear one. -/
theorem sin_sign_iff {t₀ t : ℝ} (h₀ : sin (π * t₀) = 0) (h : |t - t₀| < 1) :
    (sin (π * t) ≤ 0 ↔ cos (π * t₀) * (π * (t - t₀)) ≤ 0) ∧
      (0 ≤ sin (π * t) ↔ 0 ≤ cos (π * t₀) * (π * (t - t₀))) := by
  set σ := cos (π * t₀)
  set z := π * (t - t₀) with hz
  have hσ : σ ≠ 0 := fun e => by nlinarith [sin_sq_add_cos_sq (π * t₀), h₀, e]
  have hs : sin (π * t) = σ * sin z := by
    rw [show π * t = π * t₀ + z by rw [hz]; ring, sin_add, h₀, zero_mul, zero_add]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 h
  have hlo' : -π < z := by rw [hz]; nlinarith [pi_pos]
  have hhi' : z < π := by rw [hz]; nlinarith [pi_pos]
  rw [hs]
  rcases lt_trichotomy z 0 with hz' | hz' | hz'
  · have := sin_neg_of_neg_of_neg_pi_lt hz' hlo'
    constructor <;> constructor <;> intro hp <;>
      rcases hσ.lt_or_gt with hc | hc <;> nlinarith
  · simp [hz']
  · have := sin_pos_of_pos_of_lt_pi hz' hhi'
    constructor <;> constructor <;> intro hp <;>
      rcases hσ.lt_or_gt with hc | hc <;> nlinarith

/-- A local coordinate system in angles gives a chart of the manifold. -/
theorem exists_chart_of_angles {Y : Type*} [TopologicalSpace Y] (G : OpenPartialHomeomorph
      (ℝ × ℝ × ℝ≥0) Y) {p : ℝ × ℝ × ℝ≥0} (hp : p ∈ G.source) :
    ∃ c : OpenPartialHomeomorph M Y, S.rimChart p ∈ c.source ∧
      ∀ y ∈ c.source, ∃ x ∈ G.source, S.rimChart x = y ∧ c y = G x := by
  obtain ⟨e, he, hee⟩ := S.isLocalHomeomorph_rimChart p
  refine ⟨e.symm.trans G, ⟨?_, ?_⟩, fun y hy => ⟨e.symm y, hy.2, ?_, rfl⟩⟩
  · rw [hee]
    exact e.map_source he
  · rw [hee]
    show e.symm (e p) ∈ G.source
    rwa [e.left_inv he]
  · rw [hee]
    exact e.right_inv hy.1

/-- **The charts of the pushed surface.**  At each of its points the pushed surface has a chart
`H² × ℝ` with the first piece above and the second below. -/
theorem exists_pushed_chart [T2Space M] {l : ℕ} (hl : Odd l)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    {x : M} (hx : x ∈ S.pushedTube l) :
    ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ), x ∈ c.source ∧
      ∀ y ∈ c.source, (y ∈ S.pushedOne l ↔ 0 ≤ (c y).2) ∧ (y ∈ S.pushedTwo l ↔ (c y).2 ≤ 0) := by
  let half := (Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)
  by_cases hr : x ∈ range S.collar
  swap
  · -- away from the collar nothing has changed
    have hxs : x ∈ S.surface :=
      ⟨hx.1.1, hx.2.resolve_right fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hflat x hxs hr
    refine ⟨(Φ.restrOpen _ S.isClosed_collar_low.isOpen_compl).trans half,
      ⟨⟨hxΦ, fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩⟩, by simp [half, Canon.euclideanToHalfSpace]⟩,
      fun y hy => ?_⟩
    obtain ⟨hyΦ, hyl⟩ : y ∈ Φ.source ∧ y ∉ S.collar '' {p | p.2 ≤ 1} := hy.1
    refine ⟨Iff.trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩ (hΦ y hyΦ).1,
      Iff.trans ⟨fun h => h.resolve_right ?_, .inl⟩ (hΦ y hyΦ).2⟩
    · rintro ⟨p, hp, rfl⟩
      exact hyl ⟨p, hp.2.le, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hyl ⟨p, hp.2, rfl⟩
  obtain ⟨⟨⟨u, θ⟩, h⟩, rfl⟩ := hr
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t₁, rfl⟩ := S.exists_rimAngle_eq θ
  rw [pushedTube, mem_inter_iff, collar_mem_pushedOne, collar_mem_pushedTwo] at hx
  obtain ⟨⟨hx1, hxw⟩, hx2⟩ := hx
  simp only at hx1 hxw hx2
  by_cases hb : S.rimAngle t₁ ∈ S.band l
  · -- on the tube or above one of its circles
    obtain ⟨t₀, ht₀, hte⟩ := hb
    rw [← hte] at hx1 hxw hx2 ⊢
    have h1 : 1 ≤ h := not_lt.1 fun hh =>
      hxw ⟨S.band_subset_window l (mem_image_of_mem _ ht₀), hh⟩
    have hpos : 0 < h := lt_of_lt_of_le one_pos h1
    -- the two sides over the window of the point
    have hsides : ∀ t : ℝ, t ∈ Ioo ((l : ℝ) - 1) (l + 2) → ∀ r : ℝ≥0, ∀ u : Circle,
        (S.collar ((u, S.rimAngle t), r) ∈ S.pushedOne l ↔ sin (π * t) ≤ 0 ∧ 0 ≤ (r : ℝ) - 1) ∧
          (S.collar ((u, S.rimAngle t), r) ∈ S.pushedTwo l ↔
            0 ≤ sin (π * t) ∨ (r : ℝ) - 1 ≤ 0) := by
      intro t ht r u
      have hw : S.rimAngle t ∈ S.window l := mem_image_of_mem _ ht
      rw [collar_mem_pushedOne, collar_mem_pushedTwo, S.im_rimAngle_pow, sub_nonneg, sub_nonpos]
      constructor
      · exact and_congr_right fun _ => ⟨fun hh => by
          exact_mod_cast not_lt.1 fun hh' => hh ⟨hw, hh'⟩, fun hh hh' =>
            absurd hh'.2 (not_lt.2 (by exact_mod_cast hh))⟩
      · refine ⟨fun hh => hh.imp_right fun hh' => by exact_mod_cast hh'.2, fun hh => ?_⟩
        rcases le_or_gt 0 (sin (π * t)) with hs | hs
        · exact .inl hs
        · refine .inr ⟨S.mem_band_of_mem_window hl hw (by rw [S.im_rimAngle_pow]; exact hs.le), ?_⟩
          exact_mod_cast hh.resolve_left hs.not_ge
    by_cases h0 : sin (π * t₀) = 0
    · -- a corner or a line above a corner
      have ht₀l : t₀ = l ∨ t₀ = l + 1 := by
        by_contra hne
        push Not at hne
        have h1' : 0 < sin (π * (t₀ - l)) := sin_pos_of_pos_of_lt_pi
          (mul_pos pi_pos (by linarith [lt_of_le_of_ne ht₀.1 (Ne.symm hne.1)]))
          (mul_lt_of_lt_one_right pi_pos (by linarith [lt_of_le_of_ne ht₀.2 hne.2]))
        rw [show π * t₀ = π * (t₀ - l) + l * π by ring, sin_add_nat_mul_pi, mul_eq_zero] at h0
        exact h1'.ne' (h0.resolve_left (pow_ne_zero _ (by norm_num)))
      have hσ : cos (π * t₀) ≠ 0 := fun e => by nlinarith [sin_sq_add_cos_sq (π * t₀), h0, e]
      let lift := (OpenPartialHomeomorph.refl ℝ).prod
        ((OpenPartialHomeomorph.refl ℝ).prod liftHeight)
      let G : OpenPartialHomeomorph (ℝ × ℝ × ℝ≥0) (EuclideanHalfSpace 2 × ℝ) :=
        ((lift.restrOpen {x | |x.2.1 - t₀| < 1} (isOpen_lt (by fun_prop)
          continuous_const)).transHomeomorph (cornerHomeo π (cos (π * t₀)) t₀ pi_ne_zero hσ)).trans
          half
      obtain ⟨c, hc, hcs⟩ := S.exists_chart_of_angles G (p := (s, t₀, h))
        (by simp [G, lift, half, liftHeight, hpos, Canon.euclideanToHalfSpace])
      refine ⟨c, hc, fun y hy => ?_⟩
      obtain ⟨⟨s', t, r⟩, ⟨⟨hr', ht⟩, -⟩, rfl, hcy⟩ := hcs y hy
      have ht' : |t - t₀| < 1 := ht
      obtain ⟨ha, hb⟩ := abs_lt.1 ht'
      obtain ⟨hs1, hs2⟩ := hsides t (by
        constructor <;> rcases ht₀l with e | e <;> linarith) r (Circle.exp s')
      obtain ⟨hn1, hn2⟩ := sin_sign_iff h0 ht'
      rw [hcy]
      show (_ ↔ 0 ≤ min ((r : ℝ) - 1) (-(cos (π * t₀) * (π * (t - t₀))))) ∧
        (_ ↔ min ((r : ℝ) - 1) (-(cos (π * t₀) * (π * (t - t₀)))) ≤ 0)
      rw [le_min_iff, min_le_iff, neg_nonneg, neg_nonpos, ← hn1, ← hn2]
      exact ⟨hs1.trans and_comm, hs2.trans or_comm⟩
    · -- an inner point of the pushed annulus
      have hneg : sin (π * t₀) < 0 := by
        rw [S.im_rimAngle_pow] at hx1
        exact lt_of_le_of_ne hx1 h0
      let lift := (OpenPartialHomeomorph.refl ℝ).prod
        ((OpenPartialHomeomorph.refl ℝ).prod liftHeight)
      let G : OpenPartialHomeomorph (ℝ × ℝ × ℝ≥0) (EuclideanHalfSpace 2 × ℝ) :=
        ((lift.restrOpen {x | sin (π * x.2.1) < 0 ∧ x.2.1 ∈ Ioo ((l : ℝ) - 1) (l + 2)}
          ((isOpen_lt (f := fun x : ℝ × ℝ × ℝ≥0 => sin (π * x.2.1)) (by fun_prop)
            continuous_const).inter (isOpen_Ioo.preimage (f := fun x : ℝ × ℝ × ℝ≥0 => x.2.1)
              (by fun_prop)))).transHomeomorph faceHomeo).trans half
      obtain ⟨c, hc, hcs⟩ := S.exists_chart_of_angles G (p := (s, t₀, h)) (by
        simp [G, lift, half, liftHeight, hpos, hneg, Canon.euclideanToHalfSpace]
        exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
      refine ⟨c, hc, fun y hy => ?_⟩
      obtain ⟨⟨s', t, r⟩, ⟨⟨hr', ht⟩, -⟩, rfl, hcy⟩ := hcs y hy
      obtain ⟨hts, htI⟩ : sin (π * t) < 0 ∧ t ∈ Ioo ((l : ℝ) - 1) (l + 2) := ht
      obtain ⟨hs1, hs2⟩ := hsides t htI r (Circle.exp s')
      rw [hcy]
      show (_ ↔ 0 ≤ (r : ℝ) - 1) ∧ (_ ↔ (r : ℝ) - 1 ≤ 0)
      exact ⟨hs1.trans (and_iff_right hts.le), hs2.trans (or_iff_right hts.not_ge)⟩
  · -- a line of another circle, down to the torus
    have h0 : sin (π * t₁) = 0 := by
      rw [S.im_rimAngle_pow] at hx1 hx2
      exact le_antisymm hx1 (hx2.resolve_right fun hh => hb hh.1)
    have hσ : cos (π * t₁) ≠ 0 := fun e => by nlinarith [sin_sq_add_cos_sq (π * t₁), h0, e]
    let G : OpenPartialHomeomorph (ℝ × ℝ × ℝ≥0) (EuclideanHalfSpace 2 × ℝ) :=
      (lineHomeo (cos (π * t₁)) t₁ hσ).toOpenPartialHomeomorph.restrOpen
        {x | |x.2.1 - t₁| < 1} (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨c, hc, hcs⟩ := S.exists_chart_of_angles G (p := (s, t₁, h)) (by simp [G])
    refine ⟨c, hc, fun y hy => ?_⟩
    obtain ⟨⟨s', t, r⟩, ⟨-, ht⟩, rfl, hcy⟩ := hcs y hy
    have ht' : |t - t₁| < 1 := ht
    -- near the line the first piece is off the window
    have hoff : S.rimAngle t ∉ S.band l := by
      rintro ⟨t₂, ht₂, he⟩
      obtain ⟨m, hm⟩ := S.rimAngle_eq_iff.1 he
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h0
      have hk' : (k : ℝ) = t₁ := mul_right_cancel₀ pi_ne_zero (hk.trans (mul_comm _ _))
      obtain ⟨ha, hb'⟩ := abs_lt.1 ht'
      have e1 : ((l : ℤ) - 1 : ℝ) < ((k + m * (2 * S.num) : ℤ) : ℝ) := by
        push_cast
        linarith [ht₂.1]
      have e2 : ((k + m * (2 * S.num) : ℤ) : ℝ) < ((l : ℤ) + 2 : ℝ) := by
        push_cast
        linarith [ht₂.2]
      have e1' : (l : ℤ) - 1 < k + m * (2 * S.num) := by exact_mod_cast e1
      have e2' : k + m * (2 * S.num) < (l : ℤ) + 2 := by exact_mod_cast e2
      refine hb ⟨((k + m * (2 * S.num) : ℤ) : ℝ), ⟨?_, ?_⟩, S.rimAngle_eq_iff.2 ⟨m, ?_⟩⟩
      · exact_mod_cast (show (l : ℤ) ≤ k + m * (2 * S.num) by omega)
      · exact_mod_cast (show k + m * (2 * S.num) ≤ (l : ℤ) + 1 by omega)
      · push_cast
        rw [hk']
    obtain ⟨hn1, hn2⟩ := sin_sign_iff h0 ht'
    rw [hcy]
    show (S.collar _ ∈ _ ↔ 0 ≤ -(cos (π * t₁) * (π * (t - t₁)))) ∧
      (S.collar _ ∈ _ ↔ -(cos (π * t₁) * (π * (t - t₁))) ≤ 0)
    rw [collar_mem_pushedOne, collar_mem_pushedTwo, S.im_rimAngle_pow, neg_nonneg, neg_nonpos,
      ← hn1, ← hn2]
    exact ⟨and_iff_left_of_imp fun hs hw =>
        hoff (S.mem_band_of_mem_window hl hw.1 (by rw [S.im_rimAngle_pow]; exact hs)),
      or_iff_left fun hh => hoff hh.1⟩

end CyclicSurgery.Split

end
