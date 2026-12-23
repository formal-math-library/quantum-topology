import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Cross

/-!
# Frames of stages and planar maps into them

A frame of a stage consists of the stage with a product neighbourhood in which its disc near the
rim and its sockets have their own coordinates.  A planar map lays the disc less the parallel
subdiscs into the stage, from the rim down to the crosses of the sockets.

## Main definitions

* `DiscEmbedding.StageEmbedding.stageFibre`, `DiscEmbedding.StageEmbedding.blendFibre`: fibres.
* `DiscEmbedding.StageEmbedding.stageRoom`: the handle less the open children, by its pieces.
* `DiscEmbedding.StageEmbedding.IsStageFrame`: frames.
* `DiscEmbedding.StageEmbedding.IsPlanarMap`: planar maps.
-/

open Set Metric Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding.StageEmbedding

open SaddleBlock StageHandle

/-- The fibre coordinate of a disc read from that of a handle: across the levels first. -/
def stageFibre (μ : ℝ) (b : ℂ) : ℂ := ⟨b.im, μ * b.re⟩

/-- The factor between the round and the square fibre coordinate. -/
def squareFactor (b : ℂ) : ℝ := ‖b‖ / ‖(b.im, b.re)‖

theorem square_eq_smul (b : ℂ) : square b = squareFactor b • (b.im, b.re) := rfl

/-- Between the square fibre coordinate, for `l = 0`, and the round one, for `l = 1`. -/
def blendFibre (μ l : ℝ) (b : ℂ) : ℂ :=
  (1 - l) • (⟨(square b).1, μ * (square b).2⟩ : ℂ) + l • stageFibre μ b

theorem continuous_stageFibre (μ : ℝ) : Continuous (stageFibre μ) := by
  unfold stageFibre
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The fibre coordinates of stage models keep the norm. -/
theorem _root_.DiscEmbedding.norm_stageFibre {ν : ℝ} (hν : |ν| = 1) (w : ℂ) :
    ‖stageFibre ν w‖ = ‖w‖ := by
  have h2 : ν * ν = 1 := by rw [← abs_mul_abs_self ν, hν, one_mul]
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  simp only [stageFibre]
  congr 1
  linear_combination (w.re * w.re) * h2

theorem continuous_blendFibre (μ : ℝ) : Continuous fun q : ℝ × ℂ => blendFibre μ q.1 q.2 := by
  have h1 := continuous_square.comp (continuous_snd (X := ℝ) (Y := ℂ))
  have h2 := (continuous_stageFibre μ).comp (continuous_snd (X := ℝ) (Y := ℂ))
  unfold blendFibre
  simp only [Complex.mk_eq_add_mul_I]
  exact ((continuous_const.sub continuous_fst).smul
    ((continuous_ofReal.comp h1.fst).add ((continuous_ofReal.comp
      (continuous_const.mul h1.snd)).mul continuous_const))).add (continuous_fst.smul h2)

theorem blendFibre_eq_smul (μ l : ℝ) (b : ℂ) :
    blendFibre μ l b = ((1 - l) * squareFactor b + l) • stageFibre μ b := by
  refine Complex.ext ?_ ?_ <;> simp [blendFibre, square_eq_smul, stageFibre] <;> ring

theorem blendFibre_zero_left (μ : ℝ) (b : ℂ) :
    blendFibre μ 0 b = ⟨(square b).1, μ * (square b).2⟩ := by
  simp [blendFibre]

theorem blendFibre_one_left (μ : ℝ) (b : ℂ) : blendFibre μ 1 b = stageFibre μ b := by
  simp [blendFibre]

variable {μ l : ℝ}

theorem abs_blendFibre_le (hμ : |μ| = 1) (hl : l ∈ Icc (0 : ℝ) 1) (b : ℂ) :
    |(blendFibre μ l b).re| ≤ ‖b‖ ∧ |(blendFibre μ l b).im| ≤ ‖b‖ := by
  have hs : |(square b).1| ≤ ‖b‖ ∧ |(square b).2| ≤ ‖b‖ := by
    rw [← norm_square b]
    exact ⟨norm_fst_le (square b), norm_snd_le (square b)⟩
  have key : ∀ x y : ℝ, |x| ≤ ‖b‖ → |y| ≤ ‖b‖ → |(1 - l) * x + l * y| ≤ ‖b‖ := fun x y hx hy => by
    have h := abs_add_le ((1 - l) * x) (l * y)
    rw [abs_mul, abs_mul, abs_of_nonneg hl.1, abs_of_nonneg (sub_nonneg.2 hl.2)] at h
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hl.2),
      mul_le_mul_of_nonneg_left hy hl.1]
  refine ⟨?_, ?_⟩
  · simpa [blendFibre, stageFibre] using key _ _ hs.1 (abs_im_le_norm b)
  · simpa [blendFibre, stageFibre] using key (μ * (square b).2) (μ * b.re)
      (by rw [abs_mul, hμ, one_mul]; exact hs.2)
      (by rw [abs_mul, hμ, one_mul]; exact abs_re_le_norm b)

theorem norm_blendFibre_le (hμ : |μ| = 1) (hl : l ∈ Icc (0 : ℝ) 1) (b : ℂ) :
    ‖blendFibre μ l b‖ ≤ 2 * ‖b‖ := by
  linarith [Complex.norm_le_abs_re_add_abs_im (blendFibre μ l b), (abs_blendFibre_le hμ hl b).1,
    (abs_blendFibre_le hμ hl b).2]

theorem blendFibre_injective (hμ : |μ| = 1) (hl : l ∈ Icc (0 : ℝ) 1) :
    Function.Injective (blendFibre μ l) := by
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
  have hinj : Function.Injective (stageFibre μ) := fun a b h => by
    simp only [stageFibre, Complex.mk.injEq] at h
    exact Complex.ext (mul_left_cancel₀ hμ0 h.2) h.1
  have hk : ∀ b : ℂ, b ≠ 0 → 0 < (1 - l) * squareFactor b + l := fun b hb => by
    have hf : 0 < squareFactor b := div_pos (norm_pos_iff.2 hb) (norm_pos_iff.2 fun h => hb <| by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Complex.ext h2 h1)
    rcases hl.1.eq_or_lt with h | h
    · rw [← h]; simpa using hf
    · nlinarith [hl.2]
  intro a b h
  rw [blendFibre_eq_smul, blendFibre_eq_smul] at h
  have hlin : ∀ (t : ℝ) (x : ℂ), stageFibre μ (t • x) = t • stageFibre μ x := fun t x => by
    refine Complex.ext ?_ ?_ <;> simp [stageFibre]; ring
  rw [← hlin, ← hlin] at h
  have h1 := hinj h
  by_cases ha : a = 0
  · rw [ha, smul_zero] at h1
    by_contra hne
    exact hne (ha.trans ((smul_eq_zero.1 h1.symm).resolve_left
      (hk b fun hb => hne (ha.trans hb.symm)).ne').symm)
  by_cases hb : b = 0
  · rw [hb, smul_zero] at h1
    exact absurd ((smul_eq_zero.1 h1).resolve_left (hk a ha).ne') ha
  set t := ((1 - l) * squareFactor b + l) / ((1 - l) * squareFactor a + l)
  have ht : 0 < t := div_pos (hk b hb) (hk a ha)
  have hab : a = t • b := by
    rw [show t = ((1 - l) * squareFactor a + l)⁻¹ * ((1 - l) * squareFactor b + l) from
      div_eq_inv_mul _ _, mul_smul, ← h1, inv_smul_smul₀ (hk a ha).ne']
  have hf : squareFactor a = squareFactor b := by
    rw [hab, squareFactor, squareFactor, norm_smul,
      show ((t • b).im, (t • b).re) = t • (b.im, b.re) by simp, norm_smul,
      mul_div_mul_left _ _ (norm_ne_zero_iff.2 ht.ne')]
  rw [hf] at h1
  exact smul_right_injective ℂ (hk b hb).ne' h1

/-- The fibre coordinate of a socket read from that of its stage, and conversely. -/
def socketFibre (ε : Bool) (v : ℂ) : ℂ := holeLevel ε • conj v

theorem socketFibre_socketFibre : ∀ (ε : Bool) (v : ℂ), socketFibre ε (socketFibre ε v) = v
  | false, v => by simp [socketFibre, holeLevel]
  | true, v => by simp [socketFibre, holeLevel]

theorem norm_socketFibre : ∀ (ε : Bool) (v : ℂ), ‖socketFibre ε v‖ = ‖v‖
  | false, v => by simp [socketFibre, holeLevel]
  | true, v => by simp [socketFibre, holeLevel]

theorem abs_re_socketFibre : ∀ (ε : Bool) (v : ℂ), |(socketFibre ε v).re| = |v.re|
  | false, v => by simp [socketFibre, holeLevel]
  | true, v => by simp [socketFibre, holeLevel]

variable {n : ℕ}

/-- The unit disc less the open parallel subdiscs. -/
def planarDisc (n : ℕ) : Set ℂ :=
  closedBall 0 1 ∩ {a | ∀ j, a ∉ parallelDisc n j '' ball 0 1}

theorem planar_eq (n : ℕ) : planar n = planarDisc n ×ˢ closedBall 0 1 := by
  ext ⟨a, b⟩
  simp [planar, planarDisc, Prod.norm_def]
  tauto

theorem isCompact_planarDisc (n : ℕ) : IsCompact (planarDisc n) := by
  refine (isCompact_closedBall 0 1).inter_right ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun j => ?_
  have hn : ((2 * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 j.pos.ne'))
  exact (((Homeomorph.mulRight₀ ((2 * n : ℝ) : ℂ)⁻¹ (inv_ne_zero hn)).trans
    (Homeomorph.addLeft (((2 * (j : ℝ) + 1) / n - 1 : ℝ) : ℂ))).isOpenMap _
      isOpen_ball).isClosed_compl

/-- How round the fibres are at a point of the disc: fully at the rim, not at all at the parallel
subdiscs. -/
def roundness (n : ℕ) (a : ℂ) : ℝ := max 0 (min 1 ((‖a‖ - 1) * (2 * n + 2) + 1))

theorem continuous_roundness (n : ℕ) : Continuous (roundness n) := by unfold roundness; fun_prop

theorem roundness_mem (n : ℕ) (a : ℂ) : roundness n a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem roundness_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : roundness n a = 1 := by
  simp [roundness, ha]

theorem roundness_parallelDisc (j : Fin n) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    roundness n (parallelDisc n j a) = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have h2 : |(2 * (j : ℝ) + 1) / n - 1| ≤ 1 - 1 / n := by
    rw [abs_le, div_sub_one hn.ne', le_div_iff₀ hn, div_le_iff₀ hn]
    constructor <;> field_simp <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  have h1 : ‖parallelDisc n j a‖ ≤ 1 - 1 / (2 * n) := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    have h3 : ‖a‖ / (2 * (n : ℝ)) ≤ 1 / (2 * n) := by gcongr
    have h4 : 1 / (n : ℝ) = 1 / (2 * n) + 1 / (2 * n) := by ring
    linarith
  refine max_eq_left (min_le_of_right_le ?_)
  have h5 : 1 ≤ 1 / (2 * (n : ℝ)) * (2 * n + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * n + 2 by positivity)]

/-- The handle less the open children, by its pieces. -/
def stageRoom (n : ℕ) : Set (ℂ × ℂ) := planar n ∪ ⋃ j, stage n j '' stageDomain

theorem isCompact_stageRoom (n : ℕ) : IsCompact (stageRoom n) := by
  rw [stageRoom, planar_eq]
  exact ((isCompact_planarDisc n).prod (isCompact_closedBall _ _)).union
    (isCompact_iUnion fun j => isCompact_stageDomain.image (continuous_stage j))

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A frame of a stage: a product neighbourhood `N` of the stage `S` of the disc `D`, in which the
sockets `C` have their own coordinates, as the disc near its rim does, up to the sign `e` in the
second fibre coordinate. -/
structure IsStageFrame (J : ModelWithCorners ℝ EM HM) (D : ℂ × ℂ → M) (e : ℝ)
    (C : Fin n → Bool → ℂ × ℂ → M) (c : Bool → ℝ) (φ : Bool → ℝ → ℝ) (S : Set M)
    (N : M × ℂ → M) (κ : ℝ) : Prop where
  /-- The size is positive. -/
  pos : 0 < κ
  /-- The sign is a sign. -/
  abs_sign : |e| = 1
  /-- The sockets of each punctured torus cross once. -/
  crossing : ∀ j, IsCrossing J (C j) c φ κ
  /-- Different punctured tori have disjoint sockets. -/
  disjoint : ∀ i j, i ≠ j → ∀ ε ε' (z z' : ℂ), |z.im| ≤ κ → |z'.im| ≤ κ →
    C i ε (z, 0) ≠ C j ε' (z', 0)
  /-- The stage is compact. -/
  isCompact : IsCompact S
  /-- The neighbourhood is continuous. -/
  continuousOn : ContinuousOn N (S ×ˢ closedBall 0 κ)
  /-- It is injective. -/
  injOn : InjOn N (S ×ˢ closedBall 0 κ)
  /-- It extends the inclusion of the stage. -/
  apply_zero : ∀ x ∈ S, N (x, 0) = x
  /-- The bands of the sockets lie in the stage. -/
  socket_mem : ∀ j ε (z : ℂ), |z.im| ≤ κ → C j ε (z, 0) ∈ S
  /-- At the sockets it has their coordinates. -/
  socket_eq : ∀ j ε (z v : ℂ), |z.im| ≤ κ → ‖v‖ ≤ κ →
    N (C j ε (z, 0), v) = C j ε (z, socketFibre ε v)
  /-- At the rim it has those of the disc. -/
  rim_eq : ∀ x : ℂ, 1 - κ ≤ ‖x‖ → ‖x‖ ≤ 1 →
    D (x, 0) ∈ S ∧ ∀ v : ℂ, ‖v‖ ≤ κ → N (D (x, 0), v) = D (x, ⟨v.re, e * v.im⟩)
  /-- Near the rim it is nothing but the disc. -/
  rim_unique : ∀ s ∈ S, ∀ x v w : ℂ, |‖x‖ - 1| ≤ κ → ‖v‖ ≤ κ → ‖w‖ ≤ κ → N (s, w) = D (x, v) →
    ‖x‖ ≤ 1 ∧ s = D (x, 0)
  /-- The sockets are away from the rim. -/
  rim_socket : ∀ j ε (z x : ℂ), |z.im| ≤ κ → |‖x‖ - 1| ≤ κ → C j ε (z, 0) ≠ D (x, 0)

/-- A planar map: the disc less the parallel subdiscs into the stage, with the rim pushed in by
`σ`, joining the crosses along the parallel circles and meeting them only there. -/
structure IsPlanarMap (D : ℂ × ℂ → M) (S : Set M) (κ σ : ℝ) (β : Fin n → ℝ × ℝ × ℝ → M)
    (θ : ℂ → M) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn θ (planarDisc n)
  /-- It is injective. -/
  injOn : InjOn θ (planarDisc n)
  /-- It goes into the stage. -/
  mapsTo : MapsTo θ (planarDisc n) S
  /-- It joins the crosses. -/
  seam : ∀ j, ∀ p ∈ edge, θ (parallelDisc n j (edgeMap p)) = β j p
  /-- It meets a cross only there. -/
  meet : ∀ j, ∀ a ∈ planarDisc n, ∀ p ∈ surface, θ a = β j p →
    a ∈ parallelDisc n j '' sphere 0 1
  /-- The rim. -/
  rim : ∀ a : ℂ, ‖a‖ = 1 → θ a = D ((1 - σ : ℝ) • a, 0)
  /-- Near the rim it stays within the pushed in rim. -/
  rim_le : ∀ a ∈ planarDisc n, ∀ x : ℂ, |‖x‖ - 1| ≤ κ → θ a = D (x, 0) →
    ‖x‖ ≤ 1 - σ ∧ (‖x‖ = 1 - σ → ‖a‖ = 1)

end DiscEmbedding.StageEmbedding
