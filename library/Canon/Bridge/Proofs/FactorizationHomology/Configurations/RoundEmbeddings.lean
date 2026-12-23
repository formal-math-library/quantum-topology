/-
Embeddings of planes in planes that are round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Families

/-!
# Round embeddings of planes

An embedding of planes in planes is read in the discs by the radial identification of the plane
with the open unit disc. It is round when every map read so is affine in the point of the disc;
it then is the embedding of a configuration of round discs, continuously in tame families.

## Main definitions

* `FactorizationHomology.Bridge.discRead`: an embedding of planes read in the discs.
* `FactorizationHomology.Bridge.IsRoundEmbedding`, `IsRoundEmbedding.config`.
* `FactorizationHomology.Bridge.ofDiscRead`: the embedding with given readings in the discs.
-/

open Set Metric Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {m n : ℕ}

/-- The inverse of the radial identification of the plane with the open unit disc. -/
def spreadBall (z : ℂ) : ℂ :=
  (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm z

theorem squeeze_spreadBall {z : ℂ} (hz : ‖z‖ < 1) : squeeze 1 (spreadBall z) = z := by
  rw [congrFun squeeze_one_eq (spreadBall z)]
  exact (OpenPartialHomeomorph.univUnitBall (E := ℂ)).right_inv (mem_ball_zero_iff.2 hz)

theorem contDiffOn_spreadBall : ContDiffOn ℝ ∞ spreadBall (ball (0 : ℂ) 1) :=
  OpenPartialHomeomorph.contDiffOn_univUnitBall_symm

/-- An embedding with values in the unit disc read on the plane. -/
theorem IsPlaneEmbedding.spreadBall {g : ℂ → ℂ} (hg : IsPlaneEmbedding g)
    (hb : ∀ v, ‖g v‖ < 1) : IsPlaneEmbedding (Bridge.spreadBall ∘ g) := by
  have hs : ContDiff ℝ ∞ (Bridge.spreadBall ∘ g) :=
    contDiffOn_spreadBall.comp_contDiff hg.contDiff fun v => mem_ball_zero_iff.2 (hb v)
  have e : squeeze 1 ∘ (Bridge.spreadBall ∘ g) = g := funext fun v => squeeze_spreadBall (hb v)
  refine ⟨hs, fun v v' h => hg.injective ?_, fun v => ?_⟩
  · rw [← congrFun e v, ← congrFun e v']
    exact congrArg (squeeze 1) h
  · have h1 := hg.det_pos v
    rw [← e, fderiv_comp v (isPlaneEmbedding_squeeze_one.differentiable _)
      (hs.differentiable (by simp) _)] at h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
    exact pos_of_mul_pos_right h1 (isPlaneEmbedding_squeeze_one.det_pos _).le

/-- The maps of an embedding of planes read in the discs. -/
def discRead (f : PlanesEmbedding m n) (i : Fin m) : ℂ → ℂ :=
  squeeze 1 ∘ complexMap f i

theorem isPlaneEmbedding_discRead (f : PlanesEmbedding m n) (i : Fin m) :
    IsPlaneEmbedding (discRead f i) :=
  isPlaneEmbedding_squeeze_one.comp (isPlaneEmbedding_complexMap f i)

theorem norm_discRead_lt (f : PlanesEmbedding m n) (i : Fin m) (v : ℂ) : ‖discRead f i v‖ < 1 :=
  norm_squeeze_one_lt _

theorem discRead_ne (f : PlanesEmbedding m n) {i j : Fin m} (hij : i ≠ j)
    (h : f.index i = f.index j) (v w : ℂ) : discRead f i v ≠ discRead f j w := fun e => by
  have e' := planeCoords.symm.injective (isPlaneEmbedding_squeeze_one.injective e)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact f.apart i j hlt h _ _ e'
  · exact f.apart j i hlt h.symm _ _ e'.symm

/-- Embeddings with the same indices and readings are equal. -/
theorem eq_of_discRead {f g : PlanesEmbedding m n} (hi : f.index = g.index)
    (h : ∀ i v, discRead f i v = discRead g i v) : f = g :=
  PlanesEmbedding.ext' hi (funext fun i => funext fun p => planeCoords.symm.injective <| by
    have := isPlaneEmbedding_squeeze_one.injective (h i (planeCoords.symm p))
    simpa [complexMap] using this)

theorem discRead_spreadConfig (c : Canon.DiscConfiguration m n) (i : Fin m) :
    discRead (spreadConfig c) i = fun v => c.centre i + c.scale i * squeeze 1 v :=
  funext fun v => by
    rw [discRead, Function.comp_apply, complexMap_spreadConfig,
      squeeze_spreadMap (c.scale_ne_zero i) (c.inside i)]

/-- Every plane of the embedding is a round disc. -/
def IsRoundEmbedding (g : PlanesEmbedding m n) : Prop :=
  ∀ i, ∃ c a : ℂ, discRead g i = fun v => c + a * squeeze 1 v

theorem isRoundEmbedding_spreadConfig (c : Canon.DiscConfiguration m n) :
    IsRoundEmbedding (spreadConfig c) :=
  fun i => ⟨_, _, discRead_spreadConfig c i⟩

theorem squeeze_one_ne_zero {v : ℂ} (hv : v ≠ 0) : squeeze 1 v ≠ 0 := fun h =>
  hv (isPlaneEmbedding_squeeze_one.injective (h.trans (squeeze_apply_zero 1).symm))

/-- The centre of a plane of an embedding, read in the disc. -/
def readCentre (g : PlanesEmbedding m n) (i : Fin m) : ℂ :=
  discRead g i 0

/-- The factor of a round plane of an embedding. -/
def readScale (g : PlanesEmbedding m n) (i : Fin m) : ℂ :=
  (discRead g i 1 - readCentre g i) / squeeze 1 1

theorem IsRoundEmbedding.discRead_eq {g : PlanesEmbedding m n} (h : IsRoundEmbedding g)
    (i : Fin m) : discRead g i = fun v => readCentre g i + readScale g i * squeeze 1 v := by
  obtain ⟨c, a, ha⟩ := h i
  have hc : readCentre g i = c := by simp [readCentre, ha, squeeze_apply_zero]
  have ha' : readScale g i = a := by
    rw [readScale, hc, ha]
    field_simp [squeeze_one_ne_zero one_ne_zero]
    ring
  rw [hc, ha', ha]

theorem norm_add_norm_le_one {c a : ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → ‖c + a * z‖ < 1) :
    ‖c‖ + ‖a‖ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (h 0 (by simp)).le
  obtain ⟨d, hd, hcd⟩ : ∃ d : ℂ, ‖d‖ = 1 ∧ c = (‖c‖ : ℂ) * d := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨1, by simp, by simp⟩
    · have : (‖c‖ : ℂ) ≠ 0 := by simpa using hc
      exact ⟨c / ‖c‖, by simp [hc], by field_simp⟩
  by_contra! hlt
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hc1 : ‖c‖ < 1 := by simpa using h 0 (by simp)
  set s := (1 - ‖c‖) / ‖a‖
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hapos.le
  have hs1 : s < 1 := by rw [div_lt_one hapos]; linarith
  have hz := h ((s * ‖a‖ : ℝ) * d / a) (by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs0 hapos.le),
      hd, mul_one, mul_div_assoc, div_self hapos.ne', mul_one]
    exact hs1)
  rw [mul_div_cancel₀ _ ha] at hz
  conv at hz => lhs; rw [hcd]
  rw [← add_mul, norm_mul, hd, mul_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hapos.ne'] at hz
  linarith

theorem norm_add_norm_le_norm_sub {c c' a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → c + a * z ≠ c' + a' * w) :
    ‖a‖ + ‖a'‖ ≤ ‖c - c'‖ := by
  by_contra! hlt
  set S := ‖a‖ + ‖a'‖
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hapos' : 0 < ‖a'‖ := norm_pos_iff.2 ha'
  have hS : 0 < S := by positivity
  have hd : ‖c' - c‖ < S := by rwa [norm_sub_rev]
  have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  refine h ((c' - c) * (‖a‖ / S : ℝ) / a) (-((c' - c) * (‖a'‖ / S : ℝ)) / a') ?_ ?_ ?_
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one hapos, ← mul_div_assoc, div_lt_iff₀ hS, mul_comm]
    exact mul_lt_mul_of_pos_left hd hapos
  · rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one hapos', ← mul_div_assoc, div_lt_iff₀ hS, mul_comm]
    exact mul_lt_mul_of_pos_left hd hapos'
  · rw [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ ha']
    push_cast
    field_simp
    rw [show (S : ℂ) = (‖a‖ : ℂ) + (‖a'‖ : ℂ) from Complex.ofReal_add _ _]
    ring

theorem IsRoundEmbedding.readScale_ne_zero {g : PlanesEmbedding m n} (h : IsRoundEmbedding g)
    (i : Fin m) : readScale g i ≠ 0 := fun h0 => by
  have := (isPlaneEmbedding_discRead g i).injective (a₁ := 0) (a₂ := 1)
    (by simp [h.discRead_eq i, h0])
  exact zero_ne_one this

/-- The configuration of round discs of a round embedding. -/
def IsRoundEmbedding.config {g : PlanesEmbedding m n} (h : IsRoundEmbedding g) :
    Canon.DiscConfiguration m n where
  target := g.index
  centre := readCentre g
  scale := readScale g
  scale_ne_zero := h.readScale_ne_zero
  inside i := norm_add_norm_le_one fun z hz => by
    have := norm_discRead_lt g i (Bridge.spreadBall z)
    simpa only [h.discRead_eq i, squeeze_spreadBall hz] using this
  separated i j hij ht :=
    norm_add_norm_le_norm_sub (h.readScale_ne_zero i) (h.readScale_ne_zero j) fun z w hz hw => by
      have := discRead_ne g hij ht (Bridge.spreadBall z) (Bridge.spreadBall w)
      simpa only [h.discRead_eq i, h.discRead_eq j, squeeze_spreadBall hz,
        squeeze_spreadBall hw] using this

theorem IsRoundEmbedding.spreadConfig_config {g : PlanesEmbedding m n} (h : IsRoundEmbedding g) :
    spreadConfig h.config = g :=
  eq_of_discRead rfl fun i v => by rw [discRead_spreadConfig, h.discRead_eq i]; rfl

theorem IsRoundEmbedding.config_eq {g : PlanesEmbedding m n} (h : IsRoundEmbedding g)
    {c : Canon.DiscConfiguration m n} (e : g = spreadConfig c) : h.config = c := by
  subst e
  have hc : ∀ i, readCentre (spreadConfig c) i = c.centre i := fun i => by
    simp [readCentre, discRead_spreadConfig, squeeze_apply_zero]
  refine Canon.DiscConfiguration.ext rfl (funext hc) (funext fun i => ?_)
  show readScale (spreadConfig c) i = c.scale i
  simp [readScale, hc i, discRead_spreadConfig, squeeze_one_ne_zero one_ne_zero]

variable {T : Type*} [TopologicalSpace T]

/-- Round embeddings of a tame family have continuous configurations. -/
theorem IsTame.continuous_config {H : T → PlanesEmbedding m n} (hH : IsTame H)
    (hr : ∀ t, IsRoundEmbedding (H t)) : Continuous fun t => (hr t).config := by
  have hp : ∀ i (z : ℂ), Continuous fun t => discRead (H t) i z := fun i z =>
    isPlaneEmbedding_squeeze_one.contDiff.continuous.comp
      ((hH.continuous_map i).comp (f := fun t => (t, z)) (by fun_prop))
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ((continuous_pi fun i => hp i 0).prodMk
    (continuous_pi fun i => ((hp i 1).sub (hp i 0)).div_const _)))
  show Continuous fun t => (H t).index
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact continuous_of_const fun t => isEmptyElim t
  · exact (continuous_const (y := (H t₀).index)).congr fun t => funext fun i => hH.index_eq t₀ t i

/-- The embedding of planes with given readings in the discs. -/
def ofDiscRead (index : Fin m → Fin n) (g : Fin m → ℂ → ℂ) (hg : ∀ i, IsPlaneEmbedding (g i))
    (hb : ∀ i v, ‖g i v‖ < 1)
    (ha : ∀ i j, i ≠ j → index i = index j → ∀ v w, g i v ≠ g j w) : PlanesEmbedding m n where
  index := index
  map i := planeCoords ∘ (Bridge.spreadBall ∘ g i) ∘ planeCoords.symm
  smooth i := planeCoords.contDiff.comp
    (((hg i).spreadBall (hb i)).contDiff.comp planeCoords.symm.contDiff)
  injective i := planeCoords.injective.comp
    (((hg i).spreadBall (hb i)).injective.comp planeCoords.symm.injective)
  positive i p := by
    rw [det_fderiv_conj p ((hg i).spreadBall (hb i)).differentiable]
    exact ((hg i).spreadBall (hb i)).det_pos _
  apart i j hij ht p q e := by
    have e' := congrArg (squeeze 1) (planeCoords.injective e)
    simp only [Function.comp_apply, squeeze_spreadBall (hb _ _)] at e'
    exact ha i j hij.ne ht _ _ e'

theorem complexMap_ofDiscRead (index : Fin m → Fin n) (g : Fin m → ℂ → ℂ)
    (hg : ∀ i, IsPlaneEmbedding (g i)) (hb : ∀ i v, ‖g i v‖ < 1)
    (ha : ∀ i j, i ≠ j → index i = index j → ∀ v w, g i v ≠ g j w) (i : Fin m) :
    complexMap (ofDiscRead index g hg hb ha) i = Bridge.spreadBall ∘ g i :=
  funext fun v => by simp [complexMap, ofDiscRead]

theorem discRead_ofDiscRead (index : Fin m → Fin n) (g : Fin m → ℂ → ℂ)
    (hg : ∀ i, IsPlaneEmbedding (g i)) (hb : ∀ i v, ‖g i v‖ < 1)
    (ha : ∀ i j, i ≠ j → index i = index j → ∀ v w, g i v ≠ g j w) (i : Fin m) :
    discRead (ofDiscRead index g hg hb ha) i = g i :=
  funext fun v => by
    rw [discRead, Function.comp_apply, complexMap_ofDiscRead]
    exact squeeze_spreadBall (hb i v)

/-- Readings with continuous derivatives give a tame family. -/
theorem isTame_ofDiscRead (index : Fin m → Fin n) (g : T → Fin m → ℂ → ℂ)
    (hg : ∀ t i, IsPlaneEmbedding (g t i)) (hb : ∀ t i v, ‖g t i v‖ < 1)
    (ha : ∀ t i j, i ≠ j → index i = index j → ∀ v w, g t i v ≠ g t j w)
    (hc : ∀ i, Continuous fun q : T × ℂ => g q.1 i q.2)
    (hc' : ∀ i, Continuous fun q : T × ℂ => fderiv ℝ (g q.1 i) q.2) :
    IsTame fun t => ofDiscRead index (g t) (hg t) (hb t) (ha t) := by
  have hm : ∀ i (q : T × ℂ), g q.1 i q.2 ∈ ball (0 : ℂ) 1 := fun i q =>
    mem_ball_zero_iff.2 (hb _ _ _)
  refine ⟨fun _ _ _ => rfl, fun i => ?_, fun i => ?_⟩
  · simp only [complexMap_ofDiscRead]
    exact contDiffOn_spreadBall.continuousOn.comp_continuous (hc i) (hm i)
  · have e : ∀ q : T × ℂ, fderiv ℝ (Bridge.spreadBall ∘ g q.1 i) q.2 =
        (fderiv ℝ Bridge.spreadBall (g q.1 i q.2)).comp (fderiv ℝ (g q.1 i) q.2) := fun q =>
      fderiv_comp q.2 ((contDiffOn_spreadBall.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (hm i q))) ((hg q.1 i).differentiable _)
    simp only [complexMap_ofDiscRead, e]
    exact ((contDiffOn_spreadBall.continuousOn_fderiv_of_isOpen isOpen_ball
      (by simp)).comp_continuous
      (hc i) (hm i)).clm_comp (hc' i)

end FactorizationHomology.Bridge

end
