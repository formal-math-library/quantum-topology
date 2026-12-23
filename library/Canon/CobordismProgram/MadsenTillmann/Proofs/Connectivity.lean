import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts
import Canon.CobordismProgram.ThomZoom.Proofs.ThomStage
import Canon.Lemmas.CobordismProgram.MadsenTillmann.AvoidPlanes

/-!
# The Madsen–Tillmann spectrum is connective after the shift by `d`

A cube of dimension `m` in the `n`-th Thom space, with `m + d < n`, is moved off the zero section
by a small perturbation orthogonal to the planes, then stretched to the base point.

## Main results

* `CobordismProgram.MadsenTillmann.homotopic_const_part`
* `CobordismProgram.MadsenTillmann.subsingleton_homotopyGroup_partSpectrum`
* `CobordismProgram.MadsenTillmann.subsingleton_homotopyGroup_shift`
-/

open CategoryTheory Set Metric Module SequentialSpectrum Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

open StableGluing Submanifolds

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The orthogonal projection onto the plane of a point over `ℝ^n`. -/
def planeProj (n : ℕ) :
    C(stage θ n, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  ⟨fun x => (planeMap θ _ (stageValue θ n x)).1, continuous_subtype_val.comp
    ((planeMap θ _).continuous.comp (stageValue θ n).continuous)⟩

/-- The projection is an orthogonal projection. -/
theorem isStarProjection_planeProj {n : ℕ} (x : stage θ n) : IsStarProjection (planeProj θ n x) :=
  (planeMap θ _ (stageValue θ n x)).2.1

/-- A vector killed by the projection is orthogonal to the plane. -/
theorem sum_mul_eq_zero {n : ℕ} (x : stage θ n) {v : EuclideanSpace ℝ (Fin n)}
    (h : planeProj θ n x v = 0) : ∀ w ∈ (θ x.1).1, ∑ i : Fin n, v i * w i = 0 := by
  intro w hw
  obtain ⟨u, rfl⟩ := x.2 hw
  have hu : u ∈ (planeMap θ _ (stageValue θ n x)).toSubmodule :=
    (SetLike.ext_iff.1 (planeMap_stageValue θ n x) u).2 hw
  have hfix : planeProj θ n x u = u := (mem_toSubmodule_iff _ u).1 hu
  have hinner : inner ℝ v u = 0 := by
    rw [← hfix]
    have hs : inner ℝ (planeProj θ n x v) u = inner ℝ v (planeProj θ n x u) :=
      (isStarProjection_planeProj θ x).isSelfAdjoint.isSymmetric v u
    exact hs.symm.trans (by rw [h, inner_zero_left])
  rw [PiLp.inner_apply] at hinner
  rw [← hinner]
  exact Finset.sum_congr rfl fun i _ => by
    simp [TopCat.finiteCoordinates_apply, mul_comm]

/-- The point of the base of a point of the disc bundle. -/
abbrev discPoint {n : ℕ} (p : Disc θ n) : stage θ n := ⟨p.1.1, p.2.1⟩

/-- The base point depends continuously on the point of the disc bundle. -/
theorem continuous_discPoint {n : ℕ} : Continuous (discPoint θ (n := n)) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- A weight that vanishes from the length one on. -/
def outerWeight (r : ℝ) : ℝ := max 0 (1 - r)

/-- A weight that vanishes from the length one half on. -/
def innerWeight (r : ℝ) : ℝ := max 0 (1 - 2 * r)

/-- The inner weight is continuous. -/
theorem continuous_innerWeight : Continuous innerWeight :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

/-- A continuous function on the Thom space from one on the disc bundle that vanishes at the
length one. -/
def weighted {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(Disc θ n, F)) :
    C(ThomSpace θ n, F) :=
  ⟨Quot.lift (Sum.elim (fun p => outerWeight ‖p.1.2‖ • f p) fun _ => 0) (by
      rintro _ _ ⟨p, rfl, rfl, hp⟩
      simp [outerWeight, hp]),
    continuous_quot_lift _ (continuous_sum_dom.2
      ⟨((continuous_const.max (continuous_const.sub (continuous_norm.comp
        (continuous_snd.comp continuous_subtype_val)))).smul f.continuous), continuous_const⟩)⟩

/-- A small vector moved into the complement of the plane and added. -/
def moveDisc {n : ℕ} (q : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) × Disc θ n) :
    Disc θ n :=
  ⟨(q.2.1.1, q.2.1.2 + innerWeight ‖q.2.1.2‖ • (q.1.1 - planeProj θ n (discPoint θ q.2) q.1.1)),
    q.2.2.1, sum_mul_eq_zero θ (discPoint θ q.2) (by
      rw [map_add, map_smul, map_sub, show planeProj θ n (discPoint θ q.2) q.2.1.2 = 0 from
        planeMap_stageValue_apply θ n q.2, show planeProj θ n (discPoint θ q.2)
          (planeProj θ n (discPoint θ q.2) q.1.1) = planeProj θ n (discPoint θ q.2) q.1.1 from
          grassmannian_apply_apply _ _, sub_self, smul_zero, add_zero]),
    by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ innerWeight _ from le_max_left _ _)]
      have h1 := norm_sub_le q.1.1 (planeProj θ n (discPoint θ q.2) q.1.1)
      have h2 := norm_apply_le_of_isStarProjection
        (isStarProjection_planeProj θ (discPoint θ q.2)) q.1.1
      have h3 : ‖q.1.1‖ ≤ 1 / 8 := mem_closedBall_zero_iff.1 q.1.2
      rcases le_total (1 - 2 * ‖q.2.1.2‖) 0 with hr | hr
      · simp [innerWeight, max_eq_left hr, q.2.2.2.2]
      · rw [innerWeight, max_eq_right hr]
        nlinarith [norm_nonneg q.2.1.2,
          norm_nonneg (q.1.1 - planeProj θ n (discPoint θ q.2) q.1.1)]⟩

/-- The move does not change a vector of length one. -/
theorem norm_moveDisc {n : ℕ} (w : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
    {p : Disc θ n} (h : ‖p.1.2‖ = 1) : ‖(moveDisc θ (w, p)).1.2‖ = 1 := by
  show ‖p.1.2 + innerWeight ‖p.1.2‖ • _‖ = 1
  rw [h, show innerWeight 1 = 0 by norm_num [innerWeight], zero_smul, add_zero, h]

/-- The Thom space moved by small vectors. -/
def move {n : ℕ} (q : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) × ThomSpace θ n) :
    ThomSpace θ n :=
  Quot.lift (Sum.elim (fun p => ThomSpace.mk θ (moveDisc θ (q.1, p))) fun _ => ThomSpace.base θ n)
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact ThomSpace.mk_eq_base θ (norm_moveDisc θ q.1 hp)) q.2

/-- Moving is continuous. -/
theorem continuous_move {n : ℕ} : Continuous (move θ (n := n)) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have hd : Continuous (moveDisc θ (n := n)) := by
    refine Continuous.subtype_mk ((continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd)).prodMk ?_) _
    have hw : Continuous fun q : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) × Disc θ n =>
        q.1.1 := continuous_subtype_val.comp continuous_fst
    have hv : Continuous fun q : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) × Disc θ n =>
        q.2.1.2 := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact hv.add ((continuous_innerWeight.comp hv.norm).smul (hw.sub
      (((planeProj θ n).continuous.comp ((continuous_discPoint θ).comp continuous_snd)).clm_apply
        hw)))
  have h : Continuous (Sum.elim
      (fun q : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) × Disc θ n =>
        ThomSpace.mk θ (moveDisc θ q))
      (fun _ : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) × Unit => ThomSpace.base θ n) ∘
        Homeomorph.prodSumDistrib) :=
    ((continuous_quot_mk.comp (continuous_inl.comp hd)).sumElim continuous_const).comp
      (Homeomorph.continuous _)
  refine h.congr ?_
  rintro ⟨t, p | u⟩ <;> rfl

/-- Moving keeps the parts. -/
theorem move_mem_part {T : Set X} {n : ℕ} (w : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
    {z : ThomSpace θ n} (hz : z ∈ part θ T n) : move θ (w, z) ∈ part θ T n := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact hz.imp id fun h => norm_moveDisc θ w h
  · trivial

/-- Moving by zero changes nothing. -/
theorem move_zero {n : ℕ} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall (0 : _) (1 / 8))
    (z : ThomSpace θ n) : move θ (⟨0, h0⟩, z) = z := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext rfl (by simp [moveDisc])))
  · rfl

variable (T : Set X)

/-- **A low cube contracts.** -/
theorem homotopic_const_part {m n : ℕ} (hmn : m + d < n)
    (γ : GenLoop (Fin m) (part θ T n) ⟨ThomSpace.base θ n, base_mem_part θ T n⟩) :
    GenLoop.Homotopic γ GenLoop.const := by
  let g : C((Fin m → I), ThomSpace θ n) := ⟨fun y => (γ y).1,
    continuous_subtype_val.comp γ.1.continuous⟩
  let K : Set (Fin m → I) := {y | radius θ n (g y) ≤ 1 / 4}
  have hKc : IsClosed K :=
    isClosed_le ((continuous_radius θ n).comp g.continuous) continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have hrep : ∀ y : K, ∃ p : Disc θ n, g y.1 = ThomSpace.mk θ p ∧ ‖p.1.2‖ ≤ 1 / 4 := by
    rintro ⟨y, hy⟩
    obtain ⟨p | u, hp⟩ := Quot.exists_rep (g y)
    · exact ⟨p, hp.symm, by rw [mem_ofPred_eq, ← hp] at hy; exact hy⟩
    · rw [mem_ofPred_eq, ← hp] at hy
      exact absurd hy (by show ¬ ((1 : ℝ) ≤ 1 / 4); norm_num)
  choose rep hrep hsmall using hrep
  let vecMap : C(Disc θ n, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  let projMap : C(Disc θ n, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (planeProj θ n).comp ⟨discPoint θ, continuous_discPoint θ⟩
  have hout : ∀ y : K, 0 < outerWeight (radius θ n (g y.1)) := fun y =>
    lt_max_of_lt_right (sub_pos.2 (lt_of_le_of_lt y.2 (by norm_num)))
  have hcut : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(Disc θ n, F)) (y : K),
      (outerWeight (radius θ n (g y.1)))⁻¹ • weighted θ f (g y.1) = f (rep y) := by
    intro F _ _ f y
    have h := hout y
    rw [hrep y] at h ⊢
    show _ • (outerWeight ‖(rep y).1.2‖ • f (rep y)) = _
    exact inv_smul_smul₀ h.ne' _
  have hcont : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(Disc θ n, F)),
      Continuous fun y : K => f (rep y) := by
    intro F _ _ f
    have hr : Continuous fun y : K => outerWeight (radius θ n (g y.1)) :=
      (continuous_const.max (continuous_const.sub ((continuous_radius θ n).comp
        (g.continuous.comp continuous_subtype_val))))
    exact ((hr.inv₀ fun y => (hout y).ne').smul ((weighted θ f).continuous.comp
      (g.continuous.comp continuous_subtype_val))).congr (hcut f)
  let P : C(K, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y => projMap (rep y), hcont projMap⟩
  have hin : ∀ y : K, 0 < innerWeight ‖(rep y).1.2‖ := fun y =>
    lt_max_of_lt_right (by linarith [hsmall y])
  let G : C(K, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y => (innerWeight ‖(rep y).1.2‖)⁻¹ • vecMap (rep y),
      ((continuous_innerWeight.comp (hcont vecMap).norm).inv₀ fun y => (hin y).ne').smul
        (hcont vecMap)⟩
  obtain ⟨w₀, hw₀, havoid⟩ := exists_small_avoiding (e := fun y : K => fun i => ((y.1 i : I) : ℝ))
    (continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val))
    (fun y y' h => Subtype.ext (funext fun i => Subtype.ext (congrFun h i)))
    (by simpa using hmn) P (fun y => isStarProjection_planeProj θ _)
    (fun y => (planeMap θ _ (stageValue θ n (discPoint θ (rep y)))).2.2) G
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨v, hv⟩ := w₀.exists_extension hKc.isClosedEmbedding_subtypeVal
  let b : (Fin m → I) → EuclideanSpace ℝ (Fin n) := fun y =>
    ((1 / 8 : ℝ) / max (1 / 8) ‖v y‖) • v y
  have hbmem : ∀ (t : I) y, (t : ℝ) • b y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) := by
    intro t y
    have h0 : (0 : ℝ) < max (1 / 8) ‖v y‖ := lt_max_of_lt_left (by norm_num)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 8 / max (1 / 8) ‖v y‖)]
    refine le_trans (mul_le_of_le_one_left (by positivity) t.2.2) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h0]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hbc : Continuous b :=
    (continuous_const.div (continuous_const.max v.continuous.norm)
      fun y => (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 8)).ne').smul v.continuous
  let M : C(I × (Fin m → I), ThomSpace θ n) :=
    ⟨fun p => move θ (⟨(p.1 : ℝ) • b p.2, hbmem p.1 p.2⟩, g p.2), (continuous_move θ).comp
      ((((continuous_subtype_val.comp continuous_fst).smul
        (hbc.comp continuous_snd)).subtype_mk _).prodMk (g.continuous.comp continuous_snd))⟩
  have hpos : ∀ y, 0 < radius θ n (M (1, y)) := by
    intro y
    by_cases hy : y ∈ K
    · have hb : b y = w₀ ⟨y, hy⟩ := by
        have h' : v y = w₀ ⟨y, hy⟩ := DFunLike.congr_fun hv ⟨y, hy⟩
        show ((1 / 8 : ℝ) / max (1 / 8) ‖v y‖) • v y = _
        rw [h', max_eq_left (hw₀ _), div_self (by norm_num : (1 / 8 : ℝ) ≠ 0), one_smul]
      show 0 < radius θ n (move θ (⟨((1 : I) : ℝ) • b y, _⟩, g y))
      rw [show g y = ThomSpace.mk θ (rep ⟨y, hy⟩) from hrep ⟨y, hy⟩]
      show 0 < ‖(rep ⟨y, hy⟩).1.2 + innerWeight _ • _‖
      refine norm_pos_iff.2 fun h0 => havoid ⟨y, hy⟩ ?_
      have e : ((1 : I) : ℝ) • b y = w₀ ⟨y, hy⟩ := by rw [Set.Icc.coe_one, one_smul, hb]
      set p := rep ⟨y, hy⟩ with hpdef
      change p.1.2 + innerWeight ‖p.1.2‖ •
        (((1 : I) : ℝ) • b y - planeProj θ n (discPoint θ p) (((1 : I) : ℝ) • b y)) = 0 at h0
      rw [e] at h0
      have hz : P ⟨y, hy⟩ (G ⟨y, hy⟩) = 0 := by
        show planeProj θ n (discPoint θ p) ((innerWeight ‖p.1.2‖)⁻¹ • p.1.2) = 0
        rw [map_smul, show planeProj θ n (discPoint θ p) p.1.2 = 0 from
          planeMap_stageValue_apply θ n p, smul_zero]
      show P ⟨y, hy⟩ (G ⟨y, hy⟩ + w₀ ⟨y, hy⟩) = G ⟨y, hy⟩ + w₀ ⟨y, hy⟩
      rw [map_add, hz, zero_add]
      have h1 := congrArg ((innerWeight ‖p.1.2‖)⁻¹ • ·) h0
      simp only [smul_add, smul_smul,
        inv_mul_cancel₀ (show innerWeight ‖p.1.2‖ ≠ 0 from (hin ⟨y, hy⟩).ne'), one_smul,
        smul_zero] at h1
      show planeProj θ n (discPoint θ p) (w₀ ⟨y, hy⟩) = (innerWeight ‖p.1.2‖)⁻¹ • p.1.2 + _
      rw [← sub_eq_zero]
      linear_combination (norm := module) -h1
    · have hy' : 1 / 4 < radius θ n (g y) := lt_of_not_ge hy
      show 0 < radius θ n (move θ (⟨_, hbmem 1 y⟩, g y))
      generalize g y = z at hy' ⊢
      obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
      · set a := (⟨_, hbmem 1 y⟩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
        have ha : ‖a.1‖ ≤ 1 / 8 := mem_closedBall_zero_iff.1 a.2
        have h2 := norm_apply_le_of_isStarProjection
          (isStarProjection_planeProj θ (discPoint θ p)) a.1
        have h3 := norm_sub_le a.1 (planeProj θ n (discPoint θ p) a.1)
        have hr : 1 / 4 < ‖p.1.2‖ := hy'
        show 0 < ‖p.1.2 + innerWeight ‖p.1.2‖ • (a.1 - planeProj θ n (discPoint θ p) a.1)‖
        have h4 := norm_sub_le
          (p.1.2 + innerWeight ‖p.1.2‖ • (a.1 - planeProj θ n (discPoint θ p) a.1))
          (innerWeight ‖p.1.2‖ • (a.1 - planeProj θ n (discPoint θ p) a.1))
        rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ innerWeight _ from le_max_left _ _)] at h4
        have h5 : innerWeight ‖p.1.2‖ ≤ 1 / 2 := max_le (by norm_num) (by linarith)
        nlinarith [norm_nonneg (a.1 - planeProj θ n (discPoint θ p) a.1)]
      · exact zero_lt_one
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ y, ε ≤ radius θ n (M (1, y)) := by
    obtain ⟨y₀, -, hle⟩ := (isCompact_univ (X := Fin m → I)).exists_isMinOn univ_nonempty
      ((continuous_radius θ n).comp
        (M.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
    exact ⟨_, hpos y₀, fun y => hle (mem_univ y)⟩
  let L : I → {l : ℝ // 1 ≤ l} := fun s =>
    ⟨1 + s * (max 1 (1 / ε) - 1), by nlinarith [s.2.1, le_max_left (1 : ℝ) (1 / ε)]⟩
  have hL : Continuous L :=
    (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
  have hb1 : ∀ y, y ∈ Cube.boundary (Fin m) → g y = ThomSpace.base θ n := fun y hy =>
    congrArg Subtype.val (γ.2 y hy)
  let γ₁ : GenLoop (Fin m) (part θ T n) ⟨ThomSpace.base θ n, base_mem_part θ T n⟩ :=
    ⟨⟨fun y => ⟨M (1, y), move_mem_part θ _ (γ y).2⟩,
      (M.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      fun y hy => Subtype.ext (congrArg (fun z => move θ (_, z)) (hb1 y hy))⟩
  have h₁ : GenLoop.Homotopic γ γ₁ := ⟨{
    toFun := fun p => ⟨M p, move_mem_part θ _ (γ p.2).2⟩
    continuous_toFun := M.continuous.subtype_mk _
    map_zero_left := fun y => Subtype.ext (by
      refine Eq.trans (congrArg (fun a => move θ (a, g y)) (Subtype.ext ?_))
        (move_zero θ (mem_closedBall_self (by norm_num)) (g y))
      show ((0 : I) : ℝ) • b y = 0
      rw [Set.Icc.coe_zero, zero_smul])
    map_one_left := fun y => rfl
    prop' := fun s y hy => Subtype.ext
      ((congrArg (fun z => move θ (_, z)) (hb1 y hy)).trans (hb1 y hy).symm) }⟩
  refine h₁.trans ⟨{
    toFun := fun p => ⟨stretch θ (L p.1, M (1, p.2)),
      stretch_mem_part θ _ (γ₁ p.2).2⟩
    continuous_toFun := ((continuous_stretch θ).comp ((hL.comp continuous_fst).prodMk
      (M.continuous.comp (continuous_const.prodMk continuous_snd)))).subtype_mk _
    map_zero_left := fun y => Subtype.ext ((congrArg (fun a => stretch θ (a, M (1, y)))
      (Subtype.ext (by simp [L] : (L 0).1 = 1))).trans (stretch_one θ _))
    map_one_left := fun y => Subtype.ext (by
      show stretch θ (L 1, M (1, y)) = ThomSpace.base θ n
      have hl : (L 1).1 = max 1 (1 / ε) := by simp [L]
      have hz := hεle y
      generalize M (1, y) = z at hz ⊢
      obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
      · refine ThomSpace.mk_eq_base θ (norm_stretchDisc_eq_one θ _ ?_)
        rw [hl]
        calc (1 : ℝ) = 1 / ε * ε := by field_simp
          _ ≤ max 1 (1 / ε) * ‖p.1.2‖ := mul_le_mul (le_max_right _ _) hz hε.le
                (zero_le_one.trans (le_max_left _ _))
      · rfl)
    prop' := fun s y hy => Subtype.ext (by
      show stretch θ (L s, M (1, y)) = M (1, y)
      rw [show M (1, y) = ThomSpace.base θ n from congrArg Subtype.val (γ₁.2 y hy)]
      rfl) }⟩

/-- The parts of the Thom spectrum shifted by `d` have no homotopy in negative degrees. -/
theorem subsingleton_homotopyGroup_partSpectrum {k : ℤ} (hk : k < 0) :
    Subsingleton ((partSpectrum θ d T).homotopyGroup k) := by
  refine subsingleton_of_forall_eq 1 fun z => ?_
  obtain ⟨j, x, rfl⟩ := homotopyGroupOf_surjective _ k z
  induction x using Quotient.inductionOn with
  | _ γ =>
    refine (congrArg _ (Quotient.sound ?_)).trans
      (map_one ((partSpectrum θ d T).homotopyGroupOf k j))
    exact homotopic_const_part θ T (by omega) γ

/-- The whole shifted spectrum is its part over the whole base. -/
def partUnivIso : partSpectrum θ d univ ≅ spectrumShift (madsenTillmann θ) d where
  hom := restrictInclusion
  inv :=
    { app := fun k => ⟨fun z => ⟨z, (part_univ θ (d + k)).ge (mem_univ z)⟩,
        continuous_id.subtype_mk _⟩
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The shifted Madsen–Tillmann spectrum is connective.** -/
theorem subsingleton_homotopyGroup_shift {k : ℤ} (hk : k < 0) :
    Subsingleton ((spectrumShift (madsenTillmann θ) d).homotopyGroup k) := by
  have := subsingleton_homotopyGroup_partSpectrum θ univ hk
  exact ((weakEquivalences_of_isIso (partUnivIso θ).hom) k).2.subsingleton

end CobordismProgram.MadsenTillmann
