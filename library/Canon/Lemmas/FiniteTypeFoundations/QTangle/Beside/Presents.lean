import Canon.Lemmas.FiniteTypeFoundations.Monoidal.DisjointUnion
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.LayerImage
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Picture
import Canon.Lemmas.Tangle.Coloured.Tensor
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# Diagrams side by side present tangles side by side

When two diagrams present two framed tangles and these are carried to the two sides of a seam in
one box, the diagram of the two side by side presents their union.  The pictures are first put in
the two halves of the box, that of the first in the upper part and that of the second in the lower
one; then the heights are made linear, the two isotopies run, and the straight division of the box
moves to the seam.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.presents`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set
open scoped ContDiff
open TangleB (IsIncrDiffeo)

variable {a c a' c' a'' c'' : ℕ}

/-- An affine map with positive slope is an increasing diffeomorphism. -/
theorem isIncrDiffeo_mul_add {r : ℝ} (hr : 0 < r) (d : ℝ) :
    IsIncrDiffeo fun z : ℝ => r * z + d :=
  ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun t => by simpa using hr,
    fun y => ⟨(y - d) / r, by field_simp; ring⟩⟩

/-- A convex combination of increasing diffeomorphisms is one. -/
theorem IsIncrDiffeo.convexComb {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsIncrDiffeo fun z => (1 - u) * f z + u * g z := by
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), fun t => ?_, fun y => ?_⟩
  · rw [deriv_fun_add ((hf.1.differentiable (by simp) t).const_mul _)
      ((hg.1.differentiable (by simp) t).const_mul _), deriv_const_mul, deriv_const_mul]
    · rcases hu.2.eq_or_lt with h | h
      · rw [h, sub_self, zero_mul, zero_add, one_mul]
        exact hg.2.1 t
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hf.2.1 t))
          (mul_nonneg hu.1 (hg.2.1 t).le)
    · exact hg.1.differentiable (by simp) t
    · exact hf.1.differentiable (by simp) t
  · obtain ⟨x₁, h₁⟩ := hf.2.2 y
    obtain ⟨x₂, h₂⟩ := hg.2.2 y
    have hc : Continuous fun z => (1 - u) * f z + u * g z :=
      (continuous_const.mul hf.1.continuous).add (continuous_const.mul hg.1.continuous)
    have hm : ∀ {x}, x ≤ x₁ → x ≤ x₂ → (1 - u) * f x + u * g x ≤ y := fun {x} e₁ e₂ => by
      nlinarith [mul_le_mul_of_nonneg_left ((hf.strictMono.monotone e₁).trans h₁.le)
          (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left ((hg.strictMono.monotone e₂).trans h₂.le) hu.1]
    have hM : ∀ {x}, x₁ ≤ x → x₂ ≤ x → y ≤ (1 - u) * f x + u * g x := fun {x} e₁ e₂ => by
      nlinarith [mul_le_mul_of_nonneg_left (h₁.ge.trans (hf.strictMono.monotone e₁))
          (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left (h₂.ge.trans (hg.strictMono.monotone e₂)) hu.1]
    exact intermediate_value_univ (min x₁ x₂) (max x₁ x₂) hc
      ⟨hm (min_le_left _ _) (min_le_right _ _), hM (le_max_left _ _) (le_max_right _ _)⟩

/-- The heights of a box can be moved so that a given one gets above the middle. -/
theorem exists_levelMap_above {b h H : ℝ} (hb : 0 < b) (hbh : b ≤ h) (hH : 0 < H) :
    ∃ k, IsIncrDiffeo k ∧ k 0 = 0 ∧ k h = H ∧ H / 2 < k b := by
  have hr : 0 < H / (4 * h) := by have := hb.trans_le hbh; positivity
  have e : H / (4 * h) * b + 3 * H / 4 ∈ Ioi (H / 2) := by
    show H / 2 < _
    nlinarith [mul_pos hr hb]
  obtain ⟨k, hk, k0, k1⟩ := (isIncrDiffeo_mul_add one_pos 0).exists_glue
    (isIncrDiffeo_mul_add hr (3 * H / 4)) hb (by
      show 1 * 0 + 0 < _
      linarith [show H / 2 < _ from e])
  refine ⟨k, hk, by rw [k0 0 le_rfl]; ring, ?_, by rw [k1 b le_rfl]; exact e⟩
  rw [k1 h hbh]
  field_simp [(hb.trans_le hbh).ne']
  ring

/-- The heights of a box can be moved so that a given one gets below the middle. -/
theorem exists_levelMap_below {b h H : ℝ} (hb : 0 < b) (hbh : b < h) (hH : 0 < H) :
    ∃ k, IsIncrDiffeo k ∧ k 0 = 0 ∧ k h = H ∧ k b < H / 2 := by
  have hr : 0 < H / (4 * h) := by have := hb.trans hbh; positivity
  have e : H / (4 * h) * b + 0 < H / 2 := by
    have : H / (4 * h) * b ≤ H / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨k, hk, k0, k1⟩ := (isIncrDiffeo_mul_add hr 0).exists_glue
    (isIncrDiffeo_mul_add one_pos (H - h)) hbh (by
      show H / (4 * h) * b + 0 < 1 * h + (H - h)
      linarith)
  exact ⟨k, hk, by rw [k0 0 hb.le]; ring, by rw [k1 h le_rfl]; ring, by rw [k0 b le_rfl]; exact e⟩

/-- A point of the image comes from a point of the tangle. -/
theorem IsLayerEmbedding.exists_of_mem_carrier_image {T : FramedTangleB a c} {χ : ℝ × ℝ → ℝ}
    {k : ℝ → ℝ} {w h : ℝ} (H : IsLayerEmbedding T.toTangleB χ k w h) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ H.image.carrier) : ∃ p ∈ T.carrier, layerMap χ k p = q := by
  obtain ⟨κ, t, ht, rfl⟩ := H.image.toTangleB.mem_carrier_iff_comp.1 hq
  exact ⟨T.toTangleB.comp κ t, T.toTangleB.mem_carrier_iff_comp.2 ⟨κ, t, ht, rfl⟩,
    by rcases κ with i | j <;> rfl⟩

/-- Images on the two sides of a seam are disjoint. -/
theorem disjoint_image_of_seam {T : FramedTangleB a c} {U : FramedTangleB a' c'}
    {χ χ' : ℝ × ℝ → ℝ} {k k' m : ℝ → ℝ} {w h : ℝ} (HT : IsLayerEmbedding T.toTangleB χ k w h)
    (HU : IsLayerEmbedding U.toTangleB χ' k' w h)
    (hT : ∀ p ∈ T.carrier, χ (p.1, p.2.2) < m (k p.2.2))
    (hU : ∀ p ∈ U.carrier, m (k' p.2.2) < χ' (p.1, p.2.2)) :
    Disjoint HT.image.carrier HU.image.carrier := by
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨p, hp, rfl⟩ := HT.exists_of_mem_carrier_image hq
  obtain ⟨p', hp', e⟩ := HU.exists_of_mem_carrier_image hq'
  have e1 : χ' (p'.1, p'.2.2) = χ (p.1, p.2.2) := (congrArg Prod.fst e :)
  have e3 : k' p'.2.2 = k p.2.2 := (congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) e :)
  have := hU p' hp'
  rw [e1, e3] at this
  exact lt_irrefl _ ((hT p hp).trans this)

/-- The straight map `x ↦ r * x + d` on every level, mixed with `χ` in the ratio `w`. -/
def mixedMap (χ : ℝ × ℝ → ℝ) (r d w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - w) * (r * p.1 + d) + w * χ p

theorem contDiff_mixedMap {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (r d : ℝ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => mixedMap χ r d (ρ q.1) q.2 := by
  unfold mixedMap
  exact ((contDiff_const.sub (hρ.comp contDiff_fst)).mul
    ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add contDiff_const)).add
      ((hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd))

theorem deriv_mixedMap_pos {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r d w x z : ℝ} (hr : 0 < r)
    (hw : w ∈ Icc (0 : ℝ) 1) (hd : 0 < deriv (fun t => χ (t, z)) x) :
    0 < deriv (fun t => mixedMap χ r d w (t, z)) x := by
  have h1 : HasDerivAt (fun t => (1 - w) * (r * t + d)) ((1 - w) * (r * 1)) x :=
    (((hasDerivAt_id x).const_mul r).add_const d).const_mul (1 - w)
  have h2 : HasDerivAt (fun t => χ (t, z)) (deriv (fun t => χ (t, z)) x) x :=
    ((hχ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasDerivAt
  rw [show deriv (fun t => mixedMap χ r d w (t, z)) x =
    (1 - w) * (r * 1) + w * deriv (fun t => χ (t, z)) x from (h1.add (h2.const_mul w)).deriv]
  rcases hw.2.eq_or_lt with h | h
  · rw [h]; linarith
  · exact add_pos_of_pos_of_nonneg (by nlinarith) (mul_nonneg hw.1 hd.le)

/-- The time change of the three stages: zero before the stage, one after it. -/
def stage (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - n)

theorem stage_mem (n : ℕ) (s : ℝ) : stage n s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_stage (n : ℕ) : ContDiff ℝ ∞ (stage n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The earlier stages are over when a later one has begun. -/
theorem stage_eq_one {n m : ℕ} (h : n < m) {s : ℝ} (hs : stage m s ≠ 0) : stage n s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 0 < 3 * s - m := not_le.1 fun hle => hs (Real.smoothTransition.zero_of_nonpos hle)
  have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  linarith

theorem stage_zero (n : ℕ) : stage n 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

theorem stage_one {n : ℕ} (h : n ≤ 2) : stage n 1 = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (n : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

/-- The heights of the first stage. -/
def heightMap (k : ℝ → ℝ) (r s : ℝ) (z : ℝ) : ℝ :=
  (1 - stage 0 s) * k z + stage 0 s * (r * z)

/-- One of the two tangles during the three stages: the heights are made linear, the isotopy
runs, and the straight map becomes `χ`. -/
theorem exists_stagedFamily {L : FramedTangleB a c} {F : ℝ → FramedTangleB a c}
    (hF : FramedTangleB.IsSmoothFamily F) (hL : IsNumberedReparam (F 1) L) {χ : ℝ × ℝ → ℝ}
    {k : ℝ → ℝ} {W H d : ℝ} (HL : IsLayerEmbedding L.toTangleB χ (fun z => H / L.height * z) W H)
    (hd : 0 ≤ d) (hdW : d + W / 2 ≤ W) (hk : IsIncrDiffeo k) (hk0 : k 0 = 0)
    (hkh : k L.height = H) :
    ∃ E : ∀ s, IsLayerEmbedding (F (stage 1 s)).toTangleB
        (mixedMap χ (W / 2 / L.width) d (stage 2 s)) (heightMap k (H / L.height) s) W H,
      FramedTangleB.IsSmoothFamily (fun s => (E s).image) ∧
      ∀ s, ∀ p ∈ (F (stage 1 s)).carrier,
        W / 2 / L.width * p.1 + d ∈ Ioo d (d + W / 2) ∧ (stage 2 s ≠ 0 → p ∈ L.carrier ∧
          heightMap k (H / L.height) s p.2.2 = H / L.height * p.2.2) := by
  have e := hL.choose_spec.choose_spec.1
  have hw : ∀ s, (F s).width = L.width := fun s => (hF.1.width_eq s 1).trans e.1
  have hh : ∀ s, (F s).height = L.height := fun s => (hF.1.height_eq s 1).trans e.2.1
  have hcar : (F 1).toTangleB.carrier = L.toTangleB.carrier :=
    TangleB.IsReparam.carrier_eq ⟨1, 1, _, _, e⟩
  have hr : 0 < W / 2 / L.width := div_pos (half_pos HL.width_pos) L.width_pos
  have hlin : IsIncrDiffeo fun z : ℝ => H / L.height * z := HL.diffeo
  have key : ∀ s, ∀ p ∈ (F (stage 1 s)).carrier,
      W / 2 / L.width * p.1 + d ∈ Ioo d (d + W / 2) ∧ (stage 2 s ≠ 0 → p ∈ L.carrier ∧
        heightMap k (H / L.height) s p.2.2 = H / L.height * p.2.2) := by
    intro s p hp
    have hp1 := (F (stage 1 s)).toTangleB.fst_mem_Ioo_of_mem_carrier hp
    rw [hw] at hp1
    refine ⟨⟨by nlinarith [hp1.1], ?_⟩, fun h2 => ⟨?_, ?_⟩⟩
    · have : W / 2 / L.width * p.1 < W / 2 / L.width * L.width :=
        mul_lt_mul_of_pos_left hp1.2 hr
      rw [div_mul_cancel₀ _ L.width_pos.ne'] at this
      linarith
    · rw [← hcar, ← stage_eq_one one_lt_two h2]
      exact hp
    · rw [heightMap, stage_eq_one two_pos h2]
      ring
  have hE : ∀ s, IsLayerEmbedding (F (stage 1 s)).toTangleB
      (mixedMap χ (W / 2 / L.width) d (stage 2 s)) (heightMap k (H / L.height) s) W H := by
    intro s
    refine ⟨HL.width_pos, ?_, fun x z hz => ?_, IsIncrDiffeo.convexComb hk hlin (stage_mem 0 s),
      by simp [heightMap, hk0], ?_, fun p hp => ?_⟩
    · exact (contDiff_mixedMap HL.contDiff _ _ contDiff_const).comp
        (contDiff_prodMk_right (0 : ℝ))
    · exact deriv_mixedMap_pos HL.contDiff hr (stage_mem 2 s)
        (HL.deriv_pos x z (hh (stage 1 s) ▸ hz))
    · rw [heightMap, hh, hkh, div_mul_cancel₀ _ L.height_pos.ne']
      ring
    · obtain ⟨h0, h1⟩ := key s p hp
      unfold mixedMap
      by_cases h2 : stage 2 s = 0
      · rw [h2]
        constructor <;> linarith [h0.1, h0.2]
      · obtain ⟨hpL, -⟩ := h1 h2
        obtain ⟨g1, g2⟩ := HL.mem p hpL
        obtain ⟨m1, m2⟩ := stage_mem 2 s
        constructor
        · nlinarith [mul_pos (lt_of_le_of_ne m1 (Ne.symm h2)) g1,
            mul_nonneg (sub_nonneg.2 m2) (hd.trans h0.1.le)]
        · nlinarith [mul_lt_mul_of_pos_left g2 (lt_of_le_of_ne m1 (Ne.symm h2)),
            mul_le_mul_of_nonneg_left (h0.2.le.trans hdW) (sub_nonneg.2 m2)]
  refine ⟨hE, IsLayerEmbedding.isSmoothFamily_image (hF.comp (contDiff_stage 1))
    (contDiff_mixedMap HL.contDiff _ _ (contDiff_stage 2)) ?_ hE, key⟩
  unfold heightMap
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => stage 0 q.1 := (contDiff_stage 0).comp contDiff_fst
  exact ((contDiff_const.sub h0).mul (hk.1.comp contDiff_snd)).add
    (h0.mul (contDiff_const.mul contDiff_snd))

namespace QTangleDecomposition

variable {X Y : Type}

/-- A picture keeps when the box is rescaled. -/
theorem IsPictureAt.of_isRescalingVia {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
    {T T' : TangleB a c} {z : ℕ → ℝ} (h : D.IsPictureAt e T z) {f g : ℝ → ℝ}
    (hT : T.IsRescalingVia T' f g) : D.IsPictureAt e T' (g ∘ z) := by
  obtain ⟨hf, hg, hf0, hfw, hg0, hgh, ha, hc⟩ := hT
  have e : T.rescale f g hf hg hf0 hg0 = T' :=
    TangleB.ext_of hfw hgh (fun i t => (ha i t).symm) fun j t => (hc j t).symm
  exact e ▸ h.rescale hf hg hf0 hg0

/-- A rescaling keeps the blackboard framing. -/
theorem isBlackboard_of_isRescaling {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (h : T.IsRescaling T') : T'.IsBlackboard := by
  obtain ⟨f, g, -, hA, hC⟩ := h
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · rw [hA, hT.1 i t ht]
    simp
  · rw [hC, hT.2 j t]
    simp

variable {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X} {B : QTangleDecomposition Y}
  {eA : X ≃ Fin a ⊕ Fin c} {eB : Y ≃ Fin a' ⊕ Fin c'} {L : FramedTangleB a c}
  {L' : FramedTangleB a' c'} {χ χ' : ℝ × ℝ → ℝ} {m : ℝ → ℝ} {W H : ℝ}

/-- **Diagrams side by side present tangles side by side**: the images of two presented tangles
on the two sides of a seam in one box. -/
theorem IsBeside.presents (hD : D.IsBeside A B) (hA : A.Presents eA L) (hB : B.Presents eB L')
    (σ : Fin a ⊕ Fin a' ≃ Fin a'') (τ : Fin c ⊕ Fin c' ≃ Fin c'')
    (hL : IsLayerEmbedding L.toTangleB χ (fun z => H / L.height * z) W H)
    (hL' : IsLayerEmbedding L'.toTangleB χ' (fun z => H / L'.height * z) W H)
    (hm : ∀ p ∈ L.carrier, χ (p.1, p.2.2) < m (H / L.height * p.2.2))
    (hm' : ∀ p ∈ L'.carrier, m (H / L'.height * p.2.2) < χ' (p.1, p.2.2))
    (hd : Disjoint hL.image.carrier hL'.image.carrier) :
    D.Presents ((Equiv.sumCongr eA eB).trans (unionComponents σ τ))
      (disjointUnion hL.image hL'.image σ τ rfl rfl hd) := by
  obtain ⟨TA, TA₁, hTAb, hTAd, hTAr, FA, hFA, hA0, hA1⟩ := hA
  obtain ⟨TB, TB₁, hTBb, hTBd, hTBr, FB, hFB, hB0, hB1⟩ := hB
  obtain ⟨zA, hzA⟩ := hTAd.exists_isPictureAt
  obtain ⟨zB, hzB⟩ := hTBd.exists_isPictureAt
  have hbA := isBlackboard_of_isRescaling hTAb hTAr
  have hbB := isBlackboard_of_isRescaling hTBb hTBr
  obtain ⟨fA, gA, hvA, -⟩ := hTAr
  obtain ⟨fB, gB, hvB, -⟩ := hTBr
  replace hzA := hzA.of_isRescalingVia hvA
  replace hzB := hzB.of_isRescalingVia hvB
  set yA := gA ∘ zA
  set yB := gB ∘ zB
  have eA0 := hA0.choose_spec.choose_spec.1
  have eB0 := hB0.choose_spec.choose_spec.1
  have wA : TA₁.width = L.width :=
    eA0.1.trans ((hFA.1.width_eq 0 1).trans hA1.choose_spec.choose_spec.1.1)
  have wB : TB₁.width = L'.width :=
    eB0.1.trans ((hFB.1.width_eq 0 1).trans hB1.choose_spec.choose_spec.1.1)
  have tA : TA₁.height = L.height :=
    eA0.2.1.trans ((hFA.1.height_eq 0 1).trans hA1.choose_spec.choose_spec.1.2.1)
  have tB : TB₁.height = L'.height :=
    eB0.2.1.trans ((hFB.1.height_eq 0 1).trans hB1.choose_spec.choose_spec.1.2.1)
  have hW : 0 < W := hL.width_pos
  have hH : 0 < H := hL.height_pos
  obtain ⟨k, hk, hk0, hk1, hkb⟩ := exists_levelMap_above (b := yA A.levels.length)
    hzA.bottom_pos ((hzA.mem_Ioo le_rfl).2.le.trans tA.le) hH
  obtain ⟨k', hk', hk0', hk1', hkb'⟩ := exists_levelMap_below (b := yB 0)
    (hzB.mem_Ioo (Nat.zero_le _)).1 (tB ▸ hzB.top_lt) hH
  obtain ⟨EA, hEA, keyA⟩ := exists_stagedFamily hFA hA1 hL le_rfl (by linarith) hk hk0 hk1
  obtain ⟨EB, hEB, keyB⟩ := exists_stagedFamily hFB hB1 hL' (d := W / 2) (half_pos hW).le
    (by linarith) hk' hk0' hk1'
  have hdis : ∀ s, Disjoint (EA s).image.carrier (EB s).image.carrier := fun s => by
    refine disjoint_image_of_seam (m := fun z => (1 - stage 2 s) * (W / 2) + stage 2 s * m z)
      (EA s) (EB s) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨h0, h1⟩ := keyA s p hp
      unfold mixedMap
      by_cases h2 : stage 2 s = 0
      · rw [h2]; linarith [h0.2]
      · obtain ⟨hpL, e⟩ := h1 h2
        rw [e]
        have hlt := mul_lt_mul_of_pos_left (hm p hpL) ((stage_mem 2 s).1.lt_of_ne' h2)
        have := mul_le_mul_of_nonneg_left (h0.2.le.trans_eq (zero_add _))
          (sub_nonneg.2 (stage_mem 2 s).2)
        linarith
    · obtain ⟨h0, h1⟩ := keyB s p hp
      unfold mixedMap
      by_cases h2 : stage 2 s = 0
      · rw [h2]; linarith [h0.1]
      · obtain ⟨hpL, e⟩ := h1 h2
        rw [e]
        have hlt := mul_lt_mul_of_pos_left (hm' p hpL) ((stage_mem 2 s).1.lt_of_ne' h2)
        have := mul_le_mul_of_nonneg_left h0.1.le (sub_nonneg.2 (stage_mem 2 s).2)
        linarith
  -- the drawn tangle
  set r := W / 2 / L.width
  set r' := W / 2 / L'.width
  have hr : 0 < r := div_pos (half_pos hW) L.width_pos
  have hr' : 0 < r' := div_pos (half_pos hW) L'.width_pos
  have hrW : r * TA₁.width = W / 2 := by rw [wA, div_mul_cancel₀ _ L.width_pos.ne']
  have hrW' : r' * TB₁.width = W / 2 := by rw [wB, div_mul_cancel₀ _ L'.width_pos.ne']
  have HA : IsLayerEmbedding TA₁.toTangleB (fun p => r * p.1 + 0) k W H :=
    ⟨hW, (contDiff_const.mul contDiff_fst).add contDiff_const, fun x z _ => by simpa using hr,
      hk, hk0, tA ▸ hk1, fun p hp => by
        obtain ⟨h1, h2⟩ := TA₁.toTangleB.fst_mem_Ioo_of_mem_carrier hp
        exact ⟨by nlinarith, by nlinarith⟩⟩
  have HB : IsLayerEmbedding TB₁.toTangleB (fun p => r' * p.1 + W / 2) k' W H :=
    ⟨hW, (contDiff_const.mul contDiff_fst).add contDiff_const, fun x z _ => by simpa using hr',
      hk', hk0', tB ▸ hk1', fun p hp => by
        obtain ⟨h1, h2⟩ := TB₁.toTangleB.fst_mem_Ioo_of_mem_carrier hp
        exact ⟨by nlinarith, by nlinarith⟩⟩
  have hdT : Disjoint HA.image.carrier HB.image.carrier :=
    disjoint_image_of_seam (m := fun _ => W / 2) HA HB
      (fun p hp => by
        have := (TA₁.toTangleB.fst_mem_Ioo_of_mem_carrier hp).2
        nlinarith)
      (fun p hp => by
        have := (TB₁.toTangleB.fst_mem_Ioo_of_mem_carrier hp).1
        nlinarith)
  set T := disjointUnion HA.image HB.image σ τ rfl rfl hdT with hTdef
  set e := (Equiv.sumCongr eA eB).trans (unionComponents σ τ) with he
  -- its picture
  have hf := TangleB.isIncrDiffeo_mul_left hr
  have hf' := TangleB.isIncrDiffeo_mul_left hr'
  set PA := TA₁.toTangleB.rescale (fun x => r * x) k hf hk (mul_zero r) hk0 with hPA
  set PB := TB₁.toTangleB.rescale (fun x => r' * x) k' hf' hk' (mul_zero r') hk0' with hPB
  have hl : ∀ κ, T.toTangleB.comp (unionComponents σ τ (.inl κ)) = PA.comp κ := fun κ => by
    refine (comp_disjointUnion HA.image HB.image σ τ rfl rfl hdT (.inl κ)).trans ?_
    rcases κ with i | j <;> funext t <;>
      exact Prod.ext (add_zero _) rfl
  have hr2 : ∀ κ, T.toTangleB.comp (unionComponents σ τ (.inr κ)) =
      fun t => PB.comp κ t + (PA.width, 0, 0) := fun κ => by
    refine (comp_disjointUnion HA.image HB.image σ τ rfl rfl hdT (.inr κ)).trans ?_
    rcases κ with i | j <;> funext t <;>
      exact Prod.ext (congrArg (_ + ·) hrW.symm)
        (Prod.ext (add_zero _).symm (add_zero _).symm)
  have hten : PA.IsTensor PB T.toTangleB := by
    refine ⟨(show k TA₁.height = k' TB₁.height by rw [tA, tB, hk1, hk1']),
      (show H = k TA₁.height by rw [tA, hk1]),
      (show W = r * TA₁.width + r' * TB₁.width by rw [hrW, hrW']; ring), ?_⟩
    ext ⟨q, v⟩
    simp only [TangleB.mem_orientedCarrier_iff_comp, mem_union, mem_image]
    rw [← (unionComponents σ τ).exists_congr_right, Sum.exists]
    have hdom : ∀ κ : Fin a ⊕ Fin c, TangleB.familyDomain (unionComponents σ τ (.inl κ)) =
        TangleB.familyDomain κ := by rintro (i | j) <;> rfl
    have hdom' : ∀ κ : Fin a' ⊕ Fin c', TangleB.familyDomain (unionComponents σ τ (.inr κ)) =
        TangleB.familyDomain κ := by rintro (i | j) <;> rfl
    refine or_congr (exists_congr fun κ => ?_) ?_
    · rw [hl, hdom]
    · constructor
      · rintro ⟨κ, t, ht, u, hu, he⟩
        rw [hdom'] at ht
        rw [hr2, deriv_add_const, Prod.mk.injEq] at he
        exact ⟨(PB.comp κ t, u • deriv (PB.comp κ) t), ⟨κ, t, ht, u, hu, rfl⟩,
          Prod.ext he.1.symm he.2.symm⟩
      · rintro ⟨⟨q', v'⟩, ⟨κ, t, ht, u, hu, he⟩, hq⟩
        refine ⟨κ, t, by rwa [hdom'], u, hu, ?_⟩
        rw [hr2, deriv_add_const, Prod.mk.injEq]
        rw [Prod.mk.injEq] at he hq
        exact ⟨by rw [← hq.1, he.1], by rw [← hq.2, he.2]⟩
  have hcl : ∀ w, D.closed w = (e w).isRight := fun w => by
    rw [hD.closed]
    rcases w with x | y
    · show A.closed x = (unionComponents σ τ (.inl (eA x))).isRight
      rw [hzA.closed]
      rcases eA x with i | j <;> rfl
    · show B.closed y = (unionComponents σ τ (.inr (eB y))).isRight
      rw [hzB.closed]
      rcases eB y with i | j <;> rfl
  have hdraw : D.Draws e T.toTangleB :=
    hD.draws (hzA.rescale hf hk (mul_zero r) hk0) (hzB.rescale hf' hk' (mul_zero r') hk0')
      (hkb'.trans hkb) hten hcl (fun x => hl (eA x)) fun y => hr2 (eB y)
  refine ⟨T, T,
    isBlackboard_disjointUnion _ _ σ τ rfl rfl hdT (HA.isBlackboard_image hbA)
      (HB.isBlackboard_image hbB), hdraw, FramedTangleB.IsRescaling.refl T,
    fun s => disjointUnion (EA s).image (EB s).image σ τ rfl rfl (hdis s),
    isSmoothFamily_disjointUnion hEA hEB σ τ (fun _ => rfl) (fun _ => rfl) hdis, ?_, ?_⟩
  · refine isNumberedReparam_disjointUnion σ τ _ _ _ ?_ ?_
    · have ek : heightMap k (H / L.height) 0 = k := by
        funext z; simp [heightMap, stage_zero]
      have eχ : mixedMap χ r 0 (stage 2 0) = fun p => r * p.1 + 0 := by
        funext p; simp [mixedMap, stage_zero]
      have key : ∀ {χ₁ k₁} (h₁ : IsLayerEmbedding (FA (stage 1 0)).toTangleB χ₁ k₁ W H),
          χ₁ = (fun p => r * p.1 + 0) → k₁ = k → IsNumberedReparam HA.image h₁.image := by
        rintro χ₁ k₁ h₁ rfl rfl
        refine HA.isNumberedReparam_image ?_
        rwa [stage_zero]
      exact key _ eχ ek
    · have ek : heightMap k' (H / L'.height) 0 = k' := by
        funext z; simp [heightMap, stage_zero]
      have eχ : mixedMap χ' r' (W / 2) (stage 2 0) = fun p => r' * p.1 + W / 2 := by
        funext p; simp [mixedMap, stage_zero]
      have key : ∀ {χ₁ k₁} (h₁ : IsLayerEmbedding (FB (stage 1 0)).toTangleB χ₁ k₁ W H),
          χ₁ = (fun p => r' * p.1 + W / 2) → k₁ = k' → IsNumberedReparam HB.image h₁.image := by
        rintro χ₁ k₁ h₁ rfl rfl
        refine HB.isNumberedReparam_image ?_
        rwa [stage_zero]
      exact key _ eχ ek
  · refine isNumberedReparam_disjointUnion σ τ _ _ _ ?_ ?_
    · have ek : heightMap k (H / L.height) 1 = fun z => H / L.height * z := by
        funext z; simp [heightMap, stage_one]
      have eχ : mixedMap χ r 0 (stage 2 1) = χ := by
        funext p; simp [mixedMap, stage_one]
      have key : ∀ {χ₁ k₁} (h₁ : IsLayerEmbedding (FA (stage 1 1)).toTangleB χ₁ k₁ W H),
          χ₁ = χ → k₁ = (fun z => H / L.height * z) → IsNumberedReparam h₁.image hL.image := by
        rintro χ₁ k₁ h₁ rfl rfl
        refine h₁.isNumberedReparam_image ?_
        rwa [stage_one one_le_two]
      exact key _ eχ ek
    · have ek : heightMap k' (H / L'.height) 1 = fun z => H / L'.height * z := by
        funext z; simp [heightMap, stage_one]
      have eχ : mixedMap χ' r' (W / 2) (stage 2 1) = χ' := by
        funext p; simp [mixedMap, stage_one]
      have key : ∀ {χ₁ k₁} (h₁ : IsLayerEmbedding (FB (stage 1 1)).toTangleB χ₁ k₁ W H),
          χ₁ = χ' → k₁ = (fun z => H / L'.height * z) → IsNumberedReparam h₁.image hL'.image := by
        rintro χ₁ k₁ h₁ rfl rfl
        refine h₁.isNumberedReparam_image ?_
        rwa [stage_one one_le_two]
      exact key _ eχ ek

end QTangleDecomposition

end FiniteTypeFoundations
