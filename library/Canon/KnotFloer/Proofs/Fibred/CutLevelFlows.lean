/-
Flows along the levels of the rounded cuts.
-/
import Canon.KnotFloer.Proofs.Fibred.SlabBottom
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# Flows along the levels of the rounded cuts

On each band of regular levels of the product of the gauge and the height one flow moves the
points from level to level and keeps where the suture function of the cuts is negative.  Just
inside one cut another flow lowers this function along the band of its sutures and keeps the
level.

## Main results

* `FarFloer.FibredDetection.exists_pairFlow`
* `FarFloer.FibredDetection.exists_levelFlow`
* `FarFloer.FibredDetection.exists_cutSignFlow`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

section

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Subtracting a constant changes no differential. -/
private theorem mfderiv_sub_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : N → V} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x) (c : V) :
    mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => f y - c) x = mfderiv (𝓡 3) 𝓘(ℝ, V) f x := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) (f x)).sub_const c).hasMFDerivAt).comp x hf.hasMFDerivAt
  rw [show (fun y => f y - c) = (fun v => id v - c) ∘ f from rfl, h.mfderiv]
  exact ContinuousLinearMap.id_comp _

/-- The parts of the differential of a pair of functions. -/
private theorem mfderiv_pair_fst_snd {f g : N → ℝ} {y : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y)
    {v : TangentSpace (𝓡 3) y} {p : ℝ × ℝ}
    (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, g z)) y v = p) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = p.1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y v = p.2 := by
  have : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, g z)) y
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
  rw [this.mfderiv] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Near a compact set where `f` is regular and the pair `(f, g)` is submersive at the zeros of
`g`, a flow has given speeds of `f` and, where `g` is small, of `g`. -/
theorem exists_pairFlow {C : Set N} (hC : IsCompact C) {f g : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hpair : ∀ x ∈ C, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x))
    (a c : ℝ) :
    ∃ θ > (0 : ℝ), ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N),
      IsFlowOf Φ X ∧ IsOpen V ∧ C ⊆ V ∧ ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = a ∧
        (|g y| < θ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y (X y) = c) := by
  obtain ⟨θ, hθ, hθC⟩ := exists_pos_subset
    (V := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)})
    isOpen_interior hC hg.continuous.abs fun x hx h => mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv_prod hf hg (hpair x hx (abs_nonpos_iff.1 h)))
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = a ∧ (|g y| < θ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y v = c)}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {e : ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y w = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (s • v + t • w) = e := fun {f e} h1 h2 => by
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (add_smul s t e).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun h => key (hv.2 h) (hw.2 h)⟩
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  obtain ⟨Φ, X, V, hΦ, hV, hCV, hX⟩ := exists_flow_mem_of_local hC Q hQ fun x hx => by
    by_cases hxθ : |g x| ≤ θ
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hf.prodMk_space hg).contMDiffOn (mem_univ x) (interior_subset (hθC x hx hxθ) :) (a, c)
      exact ⟨U, Y, hU, hxU, hY, fun y hy =>
        have h := mfderiv_pair_fst_snd (hd hf y) (hd hg y) (hYv y hy)
        ⟨h.1, fun _ => h.2⟩⟩
    · have h1 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) :=
        LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x).toLinearMap)
          fun h => hreg x hx (ContinuousLinearMap.coe_injective h)
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        hf.contMDiffOn (mem_univ x) h1 a
      exact ⟨U ∩ {y | θ < |g y|}, Y, hU.inter (isOpen_lt continuous_const hg.continuous.abs),
        ⟨hxU, not_le.1 hxθ⟩, hY.mono inter_subset_left,
        fun y hy => ⟨hYv y hy.1, fun h => absurd hy.2 h.not_gt⟩⟩
  exact ⟨θ, hθ, Φ, X, V, hΦ, hV, hCV, hX⟩

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {ε : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The product of the gauge and the height is smooth. -/
theorem contMDiff_cutGauge_mul_height (hφ : P.IsSheet φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => cutGauge φ x * P.height x :=
  (contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where this product is positive the height is. -/
theorem height_pos_of_cutGauge_mul {x : N} (h : 0 < cutGauge φ x * P.height x) :
    0 < P.height x :=
  pos_of_mul_pos_right h (Complex.normSq_nonneg _)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The open piece less the sheet is where this product is positive. -/
theorem cutInterior_eq : cutInterior P φ = {x | 0 < cutGauge φ x * P.height x} :=
  Set.ext fun x => ⟨fun h => mul_pos (cutGauge_pos_of_ne h.2) h.1,
    fun h => ⟨height_pos_of_cutGauge_mul h, fun h1 => by simp [cutGauge, h1] at h⟩⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The levels up to an admissible width are regular, and submersive with the suture function of
the cuts on its zeros. -/
theorem regular_of_cutGauge_mul_mem (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε) {x : N}
    (hx : cutGauge φ x * P.height x ∈ Ioc 0 ε) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cutGauge φ y * P.height y) x ≠ 0 ∧
      (P.cutSign φ x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (cutGauge φ y * P.height y, P.cutSign φ y)) x)) := by
  obtain ⟨hh, hreg⟩ := hε.2 _ hx
  have hG := (contMDiff_cutGauge_mul_height hφ x).mdifferentiableAt (by simp)
  have h0 : P.cutHeight φ (cutGauge φ x * P.height x) x = 0 := sub_self _
  refine ⟨fun h => hh.regular x h0 (((mfderiv_sub_const hG _)).trans h), fun hs => ?_⟩
  have h := mfderiv_sub_const (hG.prodMk_space
    ((contMDiff_cutSign (P := P) hφ.contMDiff x).mdifferentiableAt (by simp)))
    ((cutGauge φ x * P.height x, 0) : ℝ × ℝ)
  have he : (fun y => (cutGauge φ y * P.height y, P.cutSign φ y) -
      ((cutGauge φ x * P.height x, 0) : ℝ × ℝ)) =
      fun y => (P.cutHeight φ (cutGauge φ x * P.height x) y, P.cutSign φ y) :=
    funext fun y => Prod.ext rfl (sub_zero _)
  rw [← h, he]
  exact hreg x h0 hs

variable [T2Space N] [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The band of the levels from a positive one up is compact. -/
theorem isCompact_levelBand (hφ : P.IsSheet φ) (a b : ℝ) :
    IsCompact {x | 0 ≤ P.height x ∧ cutGauge φ x * P.height x ∈ Icc a b} :=
  P.isCompact_side.of_isClosed_subset
    ((isClosed_le continuous_const P.continuous_height).inter (isClosed_Icc.preimage
      ((Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
        P.continuous_height))) fun _ hx => hx.1

/-- **From level to level.** -/
theorem exists_levelFlow (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε) {a : ℝ} (ha : 0 < a) :
    ∃ η₀ > (0 : ℝ), ∃ Φ : ℝ → N → N, Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ ∀ x r, cutGauge φ x * P.height x ∈ Icc a (ε + η₀) →
        cutGauge φ x * P.height x + r ∈ Icc a (ε + η₀) →
          cutGauge φ (Φ r x) * P.height (Φ r x) = cutGauge φ x * P.height x + r ∧
            (P.cutSign φ (Φ r x) < 0 ↔ P.cutSign φ x < 0) := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := contMDiff_cutGauge_mul_height hφ
  have hS := contMDiff_cutSign (P := P) hφ.contMDiff
  obtain ⟨θ, hθ, Φ, X, V, hΦ, hV, hCV, hX⟩ := exists_pairFlow (isCompact_levelBand hφ a ε) hG hS
    (fun x hx => (regular_of_cutGauge_mul_mem hφ hε ⟨ha.trans_le hx.2.1, hx.2.2⟩).1)
    (fun x hx => (regular_of_cutGauge_mul_mem hφ hε ⟨ha.trans_le hx.2.1, hx.2.2⟩).2) 1 0
  obtain ⟨η₀, hη₀, hbox⟩ := exists_pos_subset hV
    (P.isCompact_side.inter_right (isClosed_le continuous_const hG.continuous))
    (f := fun x => G x - ε) (hG.continuous.sub continuous_const)
    fun x hx h => hCV ⟨hx.1, hx.2, sub_nonpos.1 h⟩
  refine ⟨η₀, hη₀, Φ, hΦ.contMDiff.continuous, hΦ.map_zero, fun x r hx hr => ?_⟩
  set B : Set N := {y | G y ∈ Icc a (ε + η₀)}
  have hBV : B ⊆ V := fun y hy => hbox y
    ⟨(height_pos_of_cutGauge_mul (ha.trans_le hy.1)).le, hy.1⟩ (by linarith [hy.2])
  have hγ : Continuous fun q => Φ (q * r) x :=
    hΦ.contMDiff.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
  have hlin : ∀ q, 0 ≤ q → (∀ p ∈ Icc 0 q, Φ (p * r) x ∈ V) →
      G (Φ (q * r) x) = G x + q * r := by
    intro q hq hmem
    rw [hΦ.apply_eq_add_mul hG (c := 1) fun s hs => ?_, one_mul]
    obtain ⟨p, hp, rfl⟩ : s ∈ (fun p => p * r) '' Icc 0 q := by
      rw [← uIcc_of_le hq, image_mul_const_uIcc]
      simpa using hs
    exact (hX _ (hmem p hp)).1
  have hmem := forall_mem_of_bootstrap (isClosed_Icc.preimage hG.continuous) hV hBV hγ (T := 1)
    (by simpa [B, hΦ.map_zero] using hx) fun q hq hmem => by
      show G (Φ (q * r) x) ∈ Icc a (ε + η₀)
      rw [hlin q hq.1 hmem]
      constructor <;> nlinarith [hx.1, hx.2, hr.1, hr.2, hq.1, hq.2]
  have hband : ∀ p ∈ Icc (0 : ℝ) 1, Φ (p * r) x ∈ V := fun p hp => hBV (hmem p hp)
  refine ⟨by simpa using hlin 1 zero_le_one hband, ?_⟩
  -- the sign is followed from the earlier end
  have hsign : ∀ y T, 0 ≤ T → (∀ p ∈ Icc 0 T, Φ p y ∈ V) →
      (P.cutSign φ (Φ T y) < 0 ↔ P.cutSign φ y < 0) := by
    intro y T hT hy
    rcases flow_eq_or_le hΦ hS hθ hT (fun p hp h => (hX _ (hy p hp)).2 h) with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h T (right_mem_Icc.2 hT)]
    · exact iff_of_false (by linarith) (by linarith)
    · exact iff_of_true (by linarith) (by linarith)
  rcases le_total 0 r with h | h
  · refine hsign x r h fun p hp => ?_
    rcases h.eq_or_lt with h' | h'
    · simpa [show p = 0 by linarith [hp.1, hp.2], ← h', hΦ.map_zero]
        using hband 0 (left_mem_Icc.2 zero_le_one)
    · simpa [div_mul_cancel₀ p h'.ne'] using
        hband (p / r) ⟨div_nonneg hp.1 h, (div_le_one h').2 hp.2⟩
  · have key := hsign (Φ r x) (-r) (neg_nonneg.2 h) fun p hp => by
      rw [← hΦ.map_add]
      rcases h.eq_or_lt with h' | h'
      · simpa [show p = 0 by linarith [hp.1, hp.2], h', hΦ.map_zero]
          using hband 0 (left_mem_Icc.2 zero_le_one)
      · simpa [div_mul_cancel₀ _ h'.ne] using
          hband ((p + r) / r) ⟨div_nonneg_of_nonpos (by linarith [hp.2]) h,
            (div_le_one_of_neg h').2 (by linarith [hp.1])⟩
    rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero] at key
    exact key.symm

/-- **Down the band of the sutures of one cut**, at each level just inside it. -/
theorem exists_cutSignFlow (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε) :
    ∃ Φ : ℝ → N → N, Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∃ e > (0 : ℝ), ∀ x, cutGauge φ x * P.height x ∈ Icc ε (ε + e) → |P.cutSign φ x| ≤ e →
        ∀ r ∈ Icc 0 (P.cutSign φ x + e),
          cutGauge φ (Φ r x) * P.height (Φ r x) = cutGauge φ x * P.height x ∧
            P.cutSign φ (Φ r x) = P.cutSign φ x - r := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := contMDiff_cutGauge_mul_height hφ
  have hS := contMDiff_cutSign (P := P) hφ.contMDiff
  obtain ⟨θ, hθ, Φ, X, V, hΦ, hV, hCV, hX⟩ := exists_pairFlow (isCompact_levelBand hφ ε ε) hG hS
    (fun x hx => (regular_of_cutGauge_mul_mem hφ hε ⟨hε.1.trans_le hx.2.1, hx.2.2⟩).1)
    (fun x hx => (regular_of_cutGauge_mul_mem hφ hε ⟨hε.1.trans_le hx.2.1, hx.2.2⟩).2) 0 (-1)
  obtain ⟨e₁, he₁, hbox⟩ := exists_pos_subset hV
    (P.isCompact_side.inter_right (isClosed_le continuous_const hG.continuous))
    (f := fun x => G x - ε) (hG.continuous.sub continuous_const)
    fun x hx h => hCV ⟨hx.1, hx.2, sub_nonpos.1 h⟩
  set e := min e₁ (θ / 2)
  have he : 0 < e := lt_min he₁ (half_pos hθ)
  have heθ : e < θ := (min_le_right _ _).trans_lt (half_lt_self hθ)
  refine ⟨Φ, hΦ.contMDiff.continuous, hΦ.map_zero, e, he, fun x hx hsx r hr => ?_⟩
  set B : Set N := {y | G y ∈ Icc ε (ε + e) ∧ |P.cutSign φ y| ≤ e}
  have hBV : B ⊆ V ∩ {y | |P.cutSign φ y| < θ} := fun y hy => ⟨hbox y
    ⟨(height_pos_of_cutGauge_mul (hε.1.trans_le hy.1.1)).le, hy.1.1⟩
    (by linarith [hy.1.2, min_le_left e₁ (θ / 2)]), show |P.cutSign φ y| < θ from
      hy.2.trans_lt heθ⟩
  have hlin : ∀ p, 0 ≤ p → (∀ q ∈ Icc 0 p, Φ q x ∈ V ∩ {y | |P.cutSign φ y| < θ}) →
      G (Φ p x) = G x ∧ P.cutSign φ (Φ p x) = P.cutSign φ x - p := by
    intro p hp hq
    refine ⟨?_, ?_⟩
    · rw [hΦ.apply_eq_add_mul hG (c := 0) fun q hq' => ?_, zero_mul, add_zero]
      rw [uIcc_of_le hp] at hq'
      exact (hX _ (hq q hq').1).1
    · rw [hΦ.apply_eq_add_mul hS (c := -1) fun q hq' => ?_]
      · ring
      rw [uIcc_of_le hp] at hq'
      exact (hX _ (hq q hq').1).2 (hq q hq').2
  have hmem := forall_mem_of_bootstrap
    ((isClosed_Icc.preimage hG.continuous).inter (isClosed_le hS.continuous.abs continuous_const))
    (hV.inter (isOpen_lt hS.continuous.abs continuous_const)) hBV
    (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun p => Φ p x) (T := r)
    (show Φ 0 x ∈ B by rw [hΦ.map_zero]; exact ⟨hx, hsx⟩) fun p hp hq => by
      obtain ⟨h1, h2⟩ := hlin p hp.1 hq
      show G (Φ p x) ∈ Icc ε (ε + e) ∧ |P.cutSign φ (Φ p x)| ≤ e
      rw [h1, h2, abs_le]
      exact ⟨hx, by linarith [hp.2, hr.2], by linarith [hp.1, (abs_le.1 hsx).2]⟩
  exact hlin r hr.1 fun q hq => hBV (hmem q hq)

end FarFloer.FibredDetection
