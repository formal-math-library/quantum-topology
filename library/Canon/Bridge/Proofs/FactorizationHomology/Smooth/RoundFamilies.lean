/-
Tame families of embeddings of the plane in an open set deformed into round ones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Deformation
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.RoundEmbeddings

/-!
# Deforming families of plane maps into round ones

A family of embeddings of the plane in an open set `V`, continuous with its derivatives, is moved
inside `V` into round maps `v ↦ c + a * squeeze 1 v` with `c` the image of the origin. No
compactness is asked for: the factor by which a map is shrunk first depends continuously on it.

## Main definitions

* `FactorizationHomology.Bridge.IsTameInto`: such a family.

## Main results

* `FactorizationHomology.Bridge.exists_margin`: a margin of an open set.
* `FactorizationHomology.Bridge.exists_roundDeformation`: the deformation.
-/

open Set Metric Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

variable {T : Type*} [TopologicalSpace T] {V : Set ℂ} {f : T → ℂ → ℂ}

/-- A family of embeddings of the plane in a set, continuous with its derivatives. -/
structure IsTameInto (V : Set ℂ) (f : T → ℂ → ℂ) : Prop where
  embedding : ∀ t, IsPlaneEmbedding (f t)
  mem : ∀ t v, f t v ∈ V
  continuous : Continuous fun q : T × ℂ => f q.1 q.2
  continuous_fderiv : Continuous fun q : T × ℂ => fderiv ℝ (f q.1) q.2

theorem IsTameInto.comp (hf : IsTameInto V f) {T' : Type*} [TopologicalSpace T'] (ψ : C(T', T))
    {h : T' → ℂ → ℂ} (hh : IsTameInto univ h) : IsTameInto V fun x => f (ψ x) ∘ h x where
  embedding x := (hf.embedding _).comp (hh.embedding x)
  mem x v := hf.mem _ (h x v)
  continuous := hf.continuous.comp ((ψ.continuous.comp continuous_fst).prodMk hh.continuous)
  continuous_fderiv := by
    simp only [fun q : T' × ℂ => fderiv_comp (f := h q.1) (g := f (ψ q.1)) q.2
      ((hf.embedding _).differentiable _) ((hh.embedding q.1).differentiable _)]
    exact (hf.continuous_fderiv.comp ((ψ.continuous.comp continuous_fst).prodMk
      hh.continuous)).clm_comp hh.continuous_fderiv

/-- An open set of the plane has a continuous margin. -/
theorem exists_margin (hV : IsOpen V) :
    ∃ ε : C(ℂ, ℝ), ∀ z ∈ V, 0 < ε z ∧ ball z (ε z) ⊆ V := by
  rcases eq_empty_or_nonempty Vᶜ with h | h
  · exact ⟨.const ℂ 1, fun z _ => ⟨one_pos, by simp [compl_empty_iff.1 h]⟩⟩
  · exact ⟨⟨fun z => infDist z Vᶜ, continuous_infDist_pt _⟩, fun z hz =>
      ⟨(hV.isClosed_compl.notMem_iff_infDist_pos h).1 (fun hz' => hz' hz),
        ball_infDist_compl_subset⟩⟩

theorem linearFix_smul {c : ℝ} (hc : c ≠ 0) (L : ℂ →L[ℝ] ℂ) (s : ℝ) :
    linearFix (c • L) s = linearFix L s := by
  have ha : complexPart (c • L) = (c : ℂ) * complexPart L := by
    simp [complexPart, Complex.real_smul]
    ring
  have hb : antiPart (c • L) = (c : ℂ) * antiPart L := by
    simp [antiPart, Complex.real_smul]
    ring
  simp only [linearFix, ha, hb, map_mul, Complex.normSq_ofReal, ← mul_sub]
  rcases eq_or_ne (Complex.normSq (complexPart L) - Complex.normSq (antiPart L)) 0 with h | h
  · simp [h]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h' : ((Complex.normSq (complexPart L) - Complex.normSq (antiPart L) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast h
  congr 1 <;> push_cast at h' ⊢ <;> field_simp

theorem isTameInto_scale {a w : T → ℝ} (ha : Continuous a) (hw : Continuous w)
    (ha' : ∀ t, a t ≠ 0) (hw' : ∀ t, w t ≠ 0) :
    IsTameInto univ fun t v => a t • shrinkMap (w t) v where
  embedding t := (isPlaneEmbedding_real_smul (ha' t)).comp (isPlaneEmbedding_shrinkMap (hw' t))
  mem _ _ := trivial
  continuous := (ha.comp continuous_fst).smul (continuous_uncurry_shrinkMap.comp
    (f := fun q : T × ℂ => (w q.1, q.2)) (by fun_prop))
  continuous_fderiv := by
    have e : ∀ q : T × ℂ, fderiv ℝ (fun v => a q.1 • shrinkMap (w q.1) v) q.2 =
        a q.1 • fderiv ℝ (shrinkMap (w q.1)) q.2 := fun q =>
      (((isPlaneEmbedding_shrinkMap (hw' q.1)).differentiable q.2).hasFDerivAt.const_smul
        (a q.1)).fderiv
    simp only [e]
    exact (ha.comp continuous_fst).smul (continuous_fderiv_shrinkMap.comp
      (f := fun q : T × ℂ => (w q.1, q.2)) (by fun_prop))

section Straighten

variable (hf : IsTameInto V f) {ε : C(ℂ, ℝ)} (hε : ∀ z ∈ V, 0 < ε z ∧ ball z (ε z) ⊆ V)
include hf hε

/-- Maps small enough for their margins. -/
theorem exists_scale :
    ∃ c : C(T, ℝ), (∀ t, c t ∈ Ioc (0 : ℝ) 1) ∧ ∀ t (s : I) v,
      ‖deformMap (fun z => f t (c t • z)) (1 / 2) s v‖ < ε (f t 0) / 2 := by
  let M : T → ℝ := fun t => sSup ((fun z => ‖fderiv ℝ (f t) z‖) '' closedBall (0 : ℂ) 1)
  let K : T → ℝ := fun t =>
    sSup ((fun s : ℝ => ‖linearFix (fderiv ℝ (f t) 0) s‖) '' Icc (0 : ℝ) 1)
  have hdet : ∀ t z, 0 < LinearMap.det (fderiv ℝ (f t) z : ℂ →ₗ[ℝ] ℂ) := fun t =>
    (hf.embedding t).det_pos
  have hMc : Continuous fun q : T × ℂ => ‖fderiv ℝ (f q.1) q.2‖ := hf.continuous_fderiv.norm
  have hKc : Continuous fun q : T × ℝ => ‖linearFix (fderiv ℝ (f q.1) 0) q.2‖ :=
    (continuous_linearFix hdet hf.continuous_fderiv).norm
  have hM : Continuous M := (isCompact_closedBall (0 : ℂ) 1).continuous_sSup hMc
  have hK : Continuous K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuous_sSup hKc
  have hMle : ∀ t z, ‖z‖ ≤ 1 → ‖fderiv ℝ (f t) z‖ ≤ M t := fun t z hz =>
    le_csSup ((isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      (hMc.comp (Continuous.prodMk_right t)).continuousOn) ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have hKle : ∀ t s, s ∈ Icc (0 : ℝ) 1 → ‖linearFix (fderiv ℝ (f t) 0) s‖ ≤ K t := fun t s hs =>
    le_csSup (isCompact_Icc.bddAbove_image
      (hKc.comp (Continuous.prodMk_right t)).continuousOn) ⟨s, hs, rfl⟩
  have hM0 : ∀ t, 0 ≤ M t := fun t => (norm_nonneg _).trans (hMle t 0 (by simp))
  have hK0 : ∀ t, 0 ≤ K t := fun t => (norm_nonneg _).trans (hKle t 0 ⟨le_rfl, zero_le_one⟩)
  have hpos : ∀ t, 0 < ε (f t 0) := fun t => (hε _ (hf.mem t 0)).1
  have hB : ∀ t, 0 < 2 * (K t * M t + 1) := fun t =>
    mul_pos two_pos (add_pos_of_nonneg_of_pos (mul_nonneg (hK0 t) (hM0 t)) one_pos)
  refine ⟨⟨fun t => min 1 (ε (f t 0) / (2 * (K t * M t + 1))), continuous_const.min
    (((ε.continuous.comp (hf.continuous.comp (Continuous.prodMk_left 0)))).div
      (continuous_const.mul ((hK.mul hM).add continuous_const)) fun t => (hB t).ne')⟩,
    fun t => ⟨lt_min one_pos (div_pos (hpos t) (hB t)), min_le_left _ _⟩, fun t s v => ?_⟩
  set c : ℝ := min 1 (ε (f t 0) / (2 * (K t * M t + 1)))
  have hc : 0 < c := lt_min one_pos (div_pos (hpos t) (hB t))
  have hd : ∀ z, fderiv ℝ (fun z => f t (c • z)) z = c • fderiv ℝ (f t) (c • z) := fun z => by
    refine ((((hf.embedding t).differentiable (c • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul c))).fderiv.trans ?_
    ext x
    simp
  have hw : |(1 - (s : ℝ)) * (1 / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_of_pos one_half_pos]
    exact mul_le_of_le_one_left one_half_pos.le (sub_le_self _ s.2.1)
  have hstraight := norm_straightMap_le (f := fun z => f t (c • z)) (M := c * M t)
    (fun z hz => by
      rw [hd, norm_smul, Real.norm_of_nonneg hc.le]
      refine mul_le_mul_of_nonneg_left (hMle t _ ?_) hc.le
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans hz) hw v
  have hfix : linearFix (fderiv ℝ (fun z => f t (c • z)) 0) (s : ℝ) =
      linearFix (fderiv ℝ (f t) 0) s := by rw [hd, smul_zero, linearFix_smul hc.ne']
  show ‖deformMap (fun z => f t (c • z)) (1 / 2) s v‖ < _
  rw [deformMap, norm_smul, hfix, Real.norm_of_nonneg one_half_pos.le]
  have h1 := ((linearFix (fderiv ℝ (f t) 0) (s : ℝ)).le_of_opNorm_le (hKle t s s.2) _).trans
    (mul_le_mul_of_nonneg_left hstraight (hK0 t))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 one_half_pos.le) ?_
  have h2 : c * (2 * (K t * M t + 1)) ≤ ε (f t 0) :=
    (le_div_iff₀ (hB t)).1 (min_le_right _ _)
  nlinarith

/-- A family in an open set is moved in it into round maps about the images of the origin. -/
theorem exists_roundDeformation :
    ∃ (a : C(T, ℂ)) (g h : T × I → ℂ → ℂ), IsTameInto V g ∧ IsTameInto V h ∧
      (∀ t, g (t, 0) = f t) ∧ (∀ t, g (t, 1) = h (t, 0)) ∧
      ∀ t, h (t, 1) = (fun v => f t 0 + a t * squeeze 1 v) ∧ a t ≠ 0 ∧ ‖a t‖ < ε (f t 0) := by
  obtain ⟨c, hc, hsmall⟩ := exists_scale hf hε
  let f' : T → ℂ → ℂ := fun t z => f t (c t • z)
  have hscale : IsTameInto univ fun (t : T) (z : ℂ) => c t • z := by
    simpa only [shrinkMap_one] using
      isTameInto_scale c.continuous continuous_const (fun t => (hc t).1.ne') fun _ => one_ne_zero
  have hf' : IsTameInto V f' := hf.comp (.id T) hscale
  have hC : ∀ t, ContDiff ℝ ∞ (f' t) := fun t => (hf'.embedding t).contDiff
  have hdet : ∀ t z, 0 < LinearMap.det (fderiv ℝ (f' t) z : ℂ →ₗ[ℝ] ℂ) := fun t =>
    (hf'.embedding t).det_pos
  have hzero : ∀ t, f' t 0 = f t 0 := fun t => congrArg (f t) (smul_zero _)
  have hg : IsTameInto V fun x : T × I => f x.1 ∘
      fun v => (1 - (x.2 : ℝ) + x.2 * c x.1) • shrinkMap (1 - (x.2 : ℝ) / 2) v :=
    hf.comp ⟨Prod.fst, continuous_fst⟩ (isTameInto_scale (by fun_prop) (by fun_prop)
      (fun x => ne_of_gt (by nlinarith [x.2.2.1, x.2.2.2, (hc x.1).1, (hc x.1).2]))
      fun x => ne_of_gt (by linarith [x.2.2.2]))
  let h : T × I → ℂ → ℂ := fun x v => f' x.1 0 + deformMap (f' x.1) (1 / 2) x.2 v
  have hh : IsTameInto V h := by
    refine ⟨fun x => (isPlaneEmbedding_deformMap (hC x.1) (hdet x.1) ⟨one_half_pos, le_rfl⟩ le_rfl
      (hf'.embedding x.1).injective.injOn x.2).const_add _, fun x v => ?_, ?_, ?_⟩
    · refine (hε _ (hf.mem x.1 0)).2 (mem_ball_iff_norm.2 ?_)
      simp only [h, hzero, add_sub_cancel_left]
      exact (hsmall x.1 x.2 v).trans (half_lt_self (hε _ (hf.mem x.1 0)).1)
    · exact ((hf'.continuous.comp (f := fun q : (T × I) × ℂ => (q.1.1, (0 : ℂ))) (by fun_prop)).add
        (continuous_deformMap hdet hf'.continuous_fderiv _) :)
    · simp only [h, fderiv_const_add]
      exact continuous_fderiv_deformMap hC hdet hf'.continuous_fderiv _
  have hcp : Continuous fun t => complexPart (fderiv ℝ (f' t) 0) := by
    have hL : Continuous fun t => fderiv ℝ (f' t) 0 :=
      hf'.continuous_fderiv.comp (Continuous.prodMk_left 0)
    unfold complexPart
    fun_prop
  refine ⟨⟨fun t => ((1 / 2 : ℝ) : ℂ) * complexPart (fderiv ℝ (f' t) 0),
    continuous_const.mul hcp⟩, _, h, hg, hh, fun t => ?_, fun t => ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · funext v
    simp
  · funext v
    show f t ((1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * c t) • shrinkMap (1 - ((1 : I) : ℝ) / 2) v) =
      f' t 0 + deformMap (f' t) (1 / 2) 0 v
    rw [deformMap_zero (hC t), add_sub_cancel]
    norm_num [f']
  · funext v
    simp [h, hzero, deformMap_one (hdet t)]
  · exact mul_ne_zero (by norm_num) (complexPart_ne_zero (hdet t 0))
  · have h2 := hsmall t 1 (spreadBall (1 / 2))
    rw [deformMap_one (hdet t), norm_mul, squeeze_spreadBall (by norm_num), norm_div, norm_one,
      Complex.norm_two] at h2
    show ‖((1 / 2 : ℝ) : ℂ) * complexPart (fderiv ℝ (f' t) 0)‖ < ε (f t 0)
    linarith

end Straighten

end FactorizationHomology.Bridge

end
