/-
Finitely many balls of space turned at once into windows of one horizontal band.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SpaceMotion
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Windows in one band

Disjointly embedded copies of space meet a link in their bands `|y 2| ≤ a` only inside a ball.
A motion of space carries the balls to copies scaled by one number, with centres at one height and
different abscissas, and leaves in the band of this height nothing else than strands that are
monotone in the height, apart in the abscissa from the balls and from each other.

## Main results

* `SkeinStructure.NullType.exists_windowPosition`
-/

open Set Function Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

variable {m n : ℕ}

/-- The upward unit vector. -/
abbrev upVector : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- Representatives with pairwise different abscissas of finitely many nonempty open sets. -/
theorem exists_abscissa_injective {m : ℕ} {U : Fin m → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ p : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, p i ∈ U i) ∧ Injective fun i => p i 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨p, hp, hinj⟩ := ih (fun i => hU i.succ) (fun i => hne i.succ)
    obtain ⟨q, hq⟩ := hne 0
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU 0) q hq
    obtain ⟨x, hx, hxp⟩ :=
      ((Ioo_infinite (show q 0 < q 0 + δ by linarith)).sdiff (finite_range fun i => p i 0)).nonempty
    refine ⟨Fin.cons (q + (x - q 0) • EuclideanSpace.single 0 1) p, Fin.cases ?_ hp, ?_⟩
    · have e : (fun i => (Fin.cons (q + (x - q 0) • EuclideanSpace.single 0 1) p :
          Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) i 0) = Fin.cons x fun i => p i 0 := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [e]
      exact Fin.cons_injective_iff.2 ⟨hxp, hinj⟩
    · refine hball ?_
      rw [mem_ball_iff_norm, Fin.cons_zero, add_sub_cancel_left, norm_smul, PiLp.norm_single]
      simp only [norm_one, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hx.1, hx.2]

/-- **Straightened and levelled.** A motion carries balls of disjointly embedded copies of space
to copies scaled by one number, with centres at height `0` and far apart in the abscissa. -/
theorem exists_isMotion_level {φ : Fin m → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ i, Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) {r : ℝ} (hr : 0 < r) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
      (b : Fin m → EuclideanSpace ℝ (Fin 3)), IsMotion Φ ∧ 0 < ε ∧ (∀ i, b i 2 = 0) ∧
        (Pairwise fun i j => 15 * ε * r < |b i 0 - b j 0|) ∧
        ∀ i y, ‖y‖ ≤ 4 * r → Φ (φ i y) = b i + ε • y := by
  classical
  obtain ⟨p, hp, hinj⟩ := exists_abscissa_injective (fun i => (hφ i).1.isOpen_range)
    (fun i => range_nonempty (φ i))
  choose v hv using hp
  set φ' : Fin m → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i y => φ i (y + v i) with hφ'
  have hs : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => (hφ i).2.1.contDiff
  have hφ'p : ∀ i, Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (φ' i) := fun i =>
    Canon.isPositiveEmbedding_of_det_fderiv_pos ((hs i).comp (contDiff_id.add contDiff_const))
      ((hφ i).1.injective.comp (add_left_injective _)) fun y => by
        rw [show fderiv ℝ (φ' i) y = fderiv ℝ (φ i) (y + v i) from fderiv_comp_add_right _]
        exact Canon.Skein.SpaceBracket.det_pos_of_isPositiveEmbedding (hφ i) _
  have hd' : Pairwise fun i j => Disjoint (range (φ' i)) (range (φ' j)) := fun i j hij =>
    (hd hij).mono (range_subset_iff.2 fun y => mem_range_self (y + v i))
      (range_subset_iff.2 fun y => mem_range_self (y + v j))
  have h0 : ∀ i, φ' i 0 = p i := fun i => by simp [hφ', hv]
  set B : ℝ := ∑ i, ‖v i‖
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (4 * r + B)) :=
    isCompact_closedBall _ _
  have hstr := Canon.AmbientIsotopy.exists_straighten_charts hφ'p hd' hK
    (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (fun _ => by simp [ContinuousLinearMap.det])
  have hsep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      15 * ε * r < |(p i - ε • v i) 0 - (p j - ε • v j) 0| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun ε h => absurd hij h
    have h : ∀ᶠ ε in 𝓝 (0 : ℝ), 15 * ε * r < |(p i 0 - ε * v i 0) - (p j 0 - ε * v j 0)| := by
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simpa [sub_eq_zero] using hinj.ne hij
    exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds h).mono fun ε hε _ => by simpa using hε
  obtain ⟨ε, ⟨hε : 0 < ε, hsep'⟩, ψ, hψ⟩ :=
    ((eventually_mem_nhdsWithin.and hsep).and hstr).exists
  set b₀ : Fin m → EuclideanSpace ℝ (Fin 3) := fun i => p i - ε • v i with hb₀
  have hb₀inj : Injective fun i => b₀ i 0 := fun i j h => by
    by_contra hij
    have := hsep' i j hij
    rw [show (b₀ i) 0 = (b₀ j) 0 from h, sub_self, abs_zero] at this
    nlinarith
  obtain ⟨f, hf, hfeq⟩ := TangleB.exists_contDiff_eq_near (List.ofFn fun i => b₀ i 0)
    (show 0 < 5 * ε * r by positivity)
    (fun x hx y hy hxy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      have := hsep' i j fun h => hxy (by rw [h])
      linarith)
    (Function.extend (fun i => b₀ i 0) (fun i => -b₀ i 2) 0)
  refine ⟨_, ε, fun i => b₀ i - b₀ i 2 • upVector,
    (isMotion_heightShift hf).comp (IsMotion.of_ambientIsotopy ψ), hε,
    fun i => by simp, fun i j hij => ?_, fun i y hy => ?_⟩
  · simpa [hb₀] using hsep' i j hij
  · have hmem : y - v i ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (4 * r + B) := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖v i‖ ≤ B := Finset.single_le_sum (f := fun i => ‖v i‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      linarith [norm_sub_le y (v i)]
    have h1 : ψ.toFun 1 (φ i y) = b₀ i + ε • y := by
      have h2 := hψ i _ hmem
      rw [h0] at h2
      simp only [hφ', sub_add_cancel, ContinuousLinearMap.id_apply] at h2
      rw [h2, hb₀, smul_sub]
      module
    have h3 : |(b₀ i + ε • y) 0 - b₀ i 0| < 5 * ε * r := by
      have h4 : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos hε]
      nlinarith
    rw [comp_apply, h1, hfeq _ (List.mem_ofFn.2 ⟨i, rfl⟩) _ h3, hb₀inj.extend_apply]
    module

/-- **Regular heights.** Every interval holds a height at which no component of a link of space
is horizontal. -/
theorem exists_regular_height
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {u v : ℝ}
    (huv : u < v) :
    ∃ w ∈ Ioo u v, ∀ c t, L c t 2 = w → deriv (fun s => L c s 2) t ≠ 0 := by
  have hd : ∀ c, Differentiable ℝ fun s => L c s 2 := fun c =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      (contMDiff_iff_contDiff.1 (L.contMDiff c))).differentiable (n := ∞) (by simp)
  have hnull : volume (⋃ c, (fun s => L c s 2) '' {t | deriv (fun s => L c s 2) t = 0}) = 0 := by
    refine measure_iUnion_null fun c => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => L c s 2) t))
      (fun t _ => (hd c t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt) fun t ht => ?_
    rw [mem_ofPred_eq] at ht
    rw [ht]
    simp [ContinuousLinearMap.det]
  by_contra h
  push Not at h
  have hsub : Ioo u v ⊆ ⋃ c, (fun s => L c s 2) '' {t | deriv (fun s => L c s 2) t = 0} :=
    fun w hw => by
      obtain ⟨c, t, ht, hzero⟩ := h w hw
      exact mem_iUnion.2 ⟨c, t, hzero, ht⟩
  have := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- Near a point where the height is not critical a component has one point at every height. -/
theorem exists_nhds_injOn_height
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {c : Fin n} {t : ℝ}
    (h : deriv (fun s => L c s 2) t ≠ 0) : ∃ U ∈ 𝓝 t, InjOn (fun s => L c s 2) U := by
  have hs : HasStrictDerivAt (fun s => L c s 2) (deriv (fun s => L c s 2) t) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      (contMDiff_iff_contDiff.1 (L.contMDiff c))).contDiffAt.hasStrictDerivAt (n := ∞) (by simp)
  refine ⟨_, hs.eventually_left_inverse h, fun a ha b hb hab => ?_⟩
  exact ha.symm.trans ((congrArg _ hab).trans hb)

/-- A regular level of a link is a finite set. -/
theorem finite_level
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {w : ℝ}
    (hw : ∀ c t, L c t 2 = w → deriv (fun s => L c s 2) t ≠ 0) :
    {p | ∃ c t, p = L c t ∧ L c t 2 = w}.Finite := by
  have hfin : ∀ c, {t ∈ Icc 0 (2 * Real.pi) | L c t 2 = w}.Finite := fun c => by
    have hc : Continuous fun s => L c s 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (L.contMDiff c).continuous
    have hK : IsCompact {t ∈ Icc 0 (2 * Real.pi) | L c t 2 = w} :=
      isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
    choose! U hU hinj using fun t (ht : t ∈ {t ∈ Icc 0 (2 * Real.pi) | L c t 2 = w}) =>
      exists_nhds_injOn_height L (hw c t ht.2)
    obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover U hU
    refine (T.finite_toSet.biUnion (t := fun t => U t ∩ {s | L c s 2 = w})
      fun t ht => Set.Subsingleton.finite fun a ha b hb =>
        hinj t (hT t ht) ha.1 hb.1 (ha.2.trans hb.2.symm)).subset fun s hs => ?_
    · obtain ⟨t, ht, hs'⟩ := mem_iUnion₂.1 (hcov hs)
      exact mem_iUnion₂.2 ⟨t, ht, hs', hs.2⟩
  refine (finite_iUnion fun c => (hfin c).image (L c)).subset ?_
  rintro _ ⟨c, t, rfl, ht⟩
  obtain ⟨s, hs, he⟩ := (L.periodic c).exists_mem_Ico₀ Real.two_pi_pos t
  exact mem_iUnion.2 ⟨c, s, ⟨Ico_subset_Icc_self hs, he ▸ ht⟩, he.symm⟩

/-- Smooth functions with compact support take given values at finitely many points outside a
closed set, and vanish on it. -/
theorem exists_contDiff_values {Q F : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Q.Finite)
    (hF : IsClosed F) (hQF : Disjoint Q F) (v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ q ∈ Q, G q = v q) ∧ ∀ p ∈ F, G p = 0 := by
  have hball : ∀ q, ∃ ρ > 0, q ∈ Q → ∀ p ∈ (Q \ {q}) ∪ F, ρ ≤ dist p q := fun q => by
    by_cases hq : q ∈ Q
    · have hc : IsClosed ((Q \ {q}) ∪ F) := hQ.sdiff.isClosed.union hF
      have hn : q ∉ (Q \ {q}) ∪ F := fun h =>
        h.elim (fun h => h.2 rfl) (Set.disjoint_left.1 hQF hq)
      obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hc.isOpen_compl q hn
      exact ⟨ρ, hρ, fun _ p hp => not_lt.1 fun hlt => h (mem_ball.2 hlt) hp⟩
    · exact ⟨1, one_pos, fun h => absurd h hq⟩
  choose ρ hρ hfar using hball
  let χ : ∀ q : EuclideanSpace ℝ (Fin 3), ContDiffBump q := fun q =>
    ⟨ρ q / 2, ρ q, half_pos (hρ q), half_lt_self (hρ q)⟩
  refine ⟨fun p => ∑ q ∈ hQ.toFinset, v q * χ q p,
    ContDiff.sum fun q _ => contDiff_const.mul (χ q).contDiff,
    HasCompactSupport.intro (hQ.isCompact_biUnion fun q _ => isCompact_closedBall q (ρ q))
      fun p hp => Finset.sum_eq_zero fun q hq => ?_,
    fun q hq => (Finset.sum_eq_single_of_mem q (hQ.mem_toFinset.2 hq) fun p hp hpq => ?_).trans ?_,
    fun p hp => Finset.sum_eq_zero fun q hq => ?_⟩
  · rw [ContDiffBump.zero_of_le_dist, mul_zero]
    exact not_lt.1 fun h => hp (mem_iUnion₂.2 ⟨q, hQ.mem_toFinset.1 hq, mem_closedBall.2 h.le⟩)
  · have h := hfar p (hQ.mem_toFinset.1 hp) q (Or.inl ⟨hq, fun h => hpq h.symm⟩)
    rw [(χ p).zero_of_le_dist h, mul_zero]
  · rw [(χ q).one_of_mem_closedBall (mem_closedBall_self (half_pos (hρ q)).le), mul_one]
  · rw [(χ q).zero_of_le_dist (hfar q (hQ.mem_toFinset.1 hq) p (Or.inr hp)), mul_zero]

/-- **Spreading in the abscissa.** A motion that keeps the heights and fixes a closed set gives
finitely many points outside it different abscissas, none of them among given numbers. -/
theorem exists_isMotion_spread {Q F : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Q.Finite)
    (hF : IsClosed F) (hQF : Disjoint Q F) {X : Set ℝ} (hX : X.Finite) :
    ∃ Φ, IsMotion Φ ∧ (∀ p ∈ F, Φ p = p) ∧ (∀ p, Φ p 2 = p 2) ∧
      (∀ q ∈ Q, Φ q 0 ∉ X) ∧ InjOn (fun q => Φ q 0) Q := by
  classical
  obtain ⟨e, hQe⟩ : ∃ e : EuclideanSpace ℝ (Fin 3) → ℕ, InjOn e Q := by
    have := hQ.to_subtype
    obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin Q
    exact ⟨fun q => if h : q ∈ Q then f ⟨q, h⟩ else 0, fun a ha b hb h => by
      simpa [dif_pos ha, dif_pos hb, Fin.val_inj] using h⟩
  obtain ⟨G, hG, hGc, hGQ, hGF⟩ := exists_contDiff_values hQ hF hQF fun q => (e q : ℝ) + 1
  have hsupp : HasCompactSupport fun p => G p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    hGc.smul_right
  have hG' : ContDiff ℝ ∞ fun p => G p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    hG.smul contDiff_const
  obtain ⟨M, hM⟩ := (hG'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let bad : Set ℝ := (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (z.2 0 - z.1 0) / ((e z.1 : ℝ) - e z.2)) '' (Q ×ˢ Q) ∪
    (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => (z.2 - z.1 0) / ((e z.1 : ℝ) + 1)) '' (Q ×ˢ X)
  have hbad : bad.Finite := ((hQ.prod hQ).image _).union ((hQ.prod hX).image _)
  obtain ⟨lam, hlam, hgood⟩ :=
    ((Ioo_infinite (show (0 : ℝ) < 1 / (2 * (M + 1)) by positivity)).sdiff hbad).nonempty
  have hmot : IsMotion fun p => p + (lam * G p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    refine IsMotion.of_isSupportedDiffeotopic (Canon.isSupportedDiffeotopic_add
      ((contDiff_const.mul hG).smul contDiff_const) (fun p => ?_) ?_)
    · rw [← NNReal.coe_le_coe, coe_nnnorm]
      push_cast
      have e1 : (fun q => (lam * G q) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
          lam • fun q => G q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        funext q
        simp [smul_smul]
      rw [e1, fderiv_const_smul (hG'.differentiable (by simp) p), norm_smul,
        Real.norm_of_nonneg hlam.1.le]
      have := (lt_div_iff₀ (by positivity)).1 hlam.2
      nlinarith [hM p,
        norm_nonneg (fderiv ℝ (fun q => G q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p)]
    · simpa [mul_smul, Pi.smul_def'] using hsupp.smul_left (f := fun _ => lam)
  refine ⟨_, hmot, fun p hp => by simp [hGF p hp], fun p => by simp, fun q hq h => ?_,
    fun q hq q' hq' h => ?_⟩
  · refine hgood (Or.inr ⟨(q, q 0 + lam * ((e q : ℝ) + 1)), ⟨hq, ?_⟩, ?_⟩)
    · simpa [hGQ q hq] using h
    · simp only [add_sub_cancel_left]
      exact mul_div_cancel_right₀ _ (Nat.cast_add_one_pos (e q)).ne'
  · by_contra hne
    have hen : (e q : ℝ) - e q' ≠ 0 :=
      sub_ne_zero.2 (Nat.cast_injective.ne fun h' => hne (hQe hq hq' h'))
    refine hgood (Or.inl ⟨(q, q'), ⟨hq, hq'⟩, ?_⟩)
    have h' : q 0 + lam * ((e q : ℝ) + 1) = q' 0 + lam * ((e q' : ℝ) + 1) := by
      simpa [hGQ q hq, hGQ q' hq'] using h
    rw [div_eq_iff hen]
    linarith

/-- **Shrinking near several points.** -/
theorem exists_isMotion_shrink_all (b : Fin m → EuclideanSpace ℝ (Fin 3)) {η R₁ R₂ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hb : Pairwise fun i j => 3 * R₂ < ‖b i - b j‖) :
    ∃ Φ, IsMotion Φ ∧ (∀ i y, ‖y‖ ≤ R₁ → Φ (b i + y) = b i + η • y) ∧
      (∀ p, (∀ i, R₂ ≤ ‖p - b i‖) → Φ p = p) ∧
      ∀ i y, ‖y‖ < R₂ → ∃ k, η ≤ k ∧ Φ (b i + y) = b i + k • y := by
  classical
  have hfar : ∀ i j y, i ≠ j → ‖y‖ < R₂ → R₂ ≤ ‖b i + y - b j‖ := fun i j y hij hy => by
    have h1 := hb hij
    have h2 : ‖b i - b j‖ ≤ ‖b i + y - b j‖ + ‖y‖ := by
      calc ‖b i - b j‖ = ‖(b i + y - b j) - y‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith [norm_nonneg y]
  have key : ∀ s : Finset (Fin m), ∃ Φ, IsMotion Φ ∧
      (∀ i ∈ s, ∀ y, ‖y‖ ≤ R₁ → Φ (b i + y) = b i + η • y) ∧
      (∀ p, (∀ i ∈ s, R₂ ≤ ‖p - b i‖) → Φ p = p) ∧
      ∀ i ∈ s, ∀ y, ‖y‖ < R₂ → ∃ k, η ≤ k ∧ Φ (b i + y) = b i + k • y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, ⟨fun _ x => x, contDiff_snd, fun _ => rfl, rfl, fun _ => injective_id,
        fun _ x => by simpa using injective_id⟩, by simp, fun p _ => rfl, by simp⟩
    | insert j s hj ih =>
      obtain ⟨Φ, hΦ, hA, hB, hC⟩ := ih
      obtain ⟨Ψ, hΨ, hA', hB', hC'⟩ := exists_isMotion_shrink (b j) hη hη1 hR₁ hR
      have hfix : ∀ i ∈ s, ∀ y, ‖y‖ < R₂ → Ψ (b i + y) = b i + y := fun i hi y hy =>
        hB' _ (hfar i j y (fun h => hj (h ▸ hi)) hy)
      have hout : ∀ y, ‖y‖ < R₂ → Φ (b j + y) = b j + y := fun y hy =>
        hB _ fun i hi => hfar j i y (fun h => hj (h ▸ hi)) hy
      have hk : ∀ y, ‖y‖ < R₂ → ‖y‖ = ‖b j + y - b j‖ := fun y _ => by simp
      refine ⟨Φ ∘ Ψ, hΦ.comp hΨ, fun i hi y hy => ?_, fun p hp => ?_, fun i hi y hy => ?_⟩
      · have hy2 : ‖y‖ < R₂ := hy.trans_lt hR
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [comp_apply, hA' y hy]
          refine hout _ ?_
          rw [norm_smul, Real.norm_of_nonneg hη.le]
          exact (mul_le_of_le_one_left (norm_nonneg y) hη1).trans_lt hy2
        · rw [comp_apply, hfix i hi y hy2, hA i hi y hy]
      · rw [comp_apply, hB' p (hp j (Finset.mem_insert_self _ _)),
          hB p fun i hi => hp i (Finset.mem_insert_of_mem hi)]
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · obtain ⟨k, hk1, hk2⟩ := hC' y
          refine ⟨k, hk1, ?_⟩
          rw [comp_apply, hk2]
          refine hout _ (not_le.1 fun hge => ?_)
          -- the image is not fixed outside, and the motion is injective
          have hfixk : Ψ (b i + k • y) = b i + k • y := hB' _ (by simpa using hge)
          obtain ⟨g, -, -, rfl, hgi, -⟩ := hΨ
          have := hgi 1 (hfixk.trans hk2.symm)
          rw [add_right_inj] at this
          rw [this] at hge
          linarith
        · rw [comp_apply, hfix i hi y hy]
          exact hC i hi y hy
  obtain ⟨Φ, hΦ, hA, hB, hC⟩ := key Finset.univ
  exact ⟨Φ, hΦ, fun i => hA i (Finset.mem_univ i), fun p hp => hB p fun i _ => hp i,
    fun i => hC i (Finset.mem_univ i)⟩

/-- The height of a component of a link is smooth. -/
theorem contDiff_height
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n) :
    ContDiff ℝ ∞ fun s => L c s 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
    (contMDiff_iff_contDiff.1 (L.contMDiff c))

/-- The derivative of the height is the height of the velocity. -/
theorem deriv_height
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n)
    (t : ℝ) :
    deriv (fun s => L c s) t 2 = deriv (fun s => L c s 2) t :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((contMDiff_iff_contDiff.1 (L.contMDiff c)).differentiable (by simp) t).hasDerivAt).deriv).symm

/-- Every point of a link has a parameter in the first period with the same vertical speed. -/
theorem exists_mem_Icc
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n)
    (t : ℝ) :
    ∃ s ∈ Icc 0 (2 * Real.pi), L c s = L c t ∧
      deriv (fun x => L c x 2) s = deriv (fun x => L c x 2) t := by
  refine ⟨t - toIocDiv Real.two_pi_pos 0 t • (2 * Real.pi), ?_, (L.periodic c).sub_zsmul_eq _, ?_⟩
  · have h := toIocMod_mem_Ioc Real.two_pi_pos 0 t
    rw [zero_add] at h
    exact Ioc_subset_Icc_self h
  · rw [← deriv_comp_sub_const]
    congr 1
    funext x
    rw [(L.periodic c).sub_zsmul_eq]

/-- **A margin round a regular level.** If at a regular height the points of a link in a closed
set have different abscissas, none of them among given numbers, then so do they at all near
heights. -/
theorem exists_band_margin
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) {w : ℝ} {X : Set ℝ} (hX : X.Finite)
    (hreg : ∀ c t, L c t 2 = w → deriv (fun s => L c s 2) t ≠ 0)
    (havoid : ∀ c t, L c t ∈ C → L c t 2 = w → L c t 0 ∉ X)
    (hinj : ∀ c t c' t', L c t ∈ C → L c t 2 = w → L c' t' ∈ C → L c' t' 2 = w →
      L c' t' 0 = L c t 0 → L c' t' = L c t) :
    ∃ δ > 0, ∀ c t, L c t ∈ C → |L c t 2 - w| ≤ δ → deriv (fun s => L c s 2) t ≠ 0 ∧
      (∀ x ∈ X, δ ≤ |L c t 0 - x|) ∧
      ∀ c' t', L c' t' ∈ C → L c' t' 2 = L c t 2 → L c' t' 0 = L c t 0 → L c' t' = L c t := by
  set P := Fin n × ℝ
  have hLc : Continuous fun p : P => L p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun c => (L.contMDiff c).continuous
  have hz : Continuous fun p : P => L p.1 p.2 2 :=
    continuous_prod_of_discrete_left.2 fun c => (contDiff_height L c).continuous
  have hx : Continuous fun p : P => L p.1 p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hLc
  have hd : Continuous fun p : P => deriv (fun s => L p.1 s 2) p.2 :=
    continuous_prod_of_discrete_left.2 fun c => (contDiff_height L c).continuous_deriv (by simp)
  set K : Set P := (univ ×ˢ Icc 0 (2 * Real.pi)) ∩ {p | L p.1 p.2 ∈ C}
  have hK : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).inter_right (hC.preimage hLc)
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ K, |L p.1 p.2 2 - w| ≤ δ →
      deriv (fun s => L p.1 s 2) p.2 ≠ 0 ∧ ∀ x ∈ X, δ < |L p.1 p.2 0 - x| := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    by_cases hw : L p.1 p.2 2 = w
    · have ha : ∀ᶠ z : ℝ × P in 𝓝 (0, p), deriv (fun s => L z.2.1 s 2) z.2.2 ≠ 0 :=
        (hd.comp continuous_snd).continuousAt.eventually_ne (hreg _ _ hw)
      have hb : ∀ᶠ z : ℝ × P in 𝓝 (0, p), ∀ x ∈ X, z.1 < |L z.2.1 z.2.2 0 - x| :=
        hX.eventually_all.2 fun x hxX => continuous_fst.continuousAt.eventually_lt
          (((hx.comp continuous_snd).sub continuous_const).abs).continuousAt
          (abs_pos.2 (sub_ne_zero.2 fun h => havoid _ _ hp.2 hw (h ▸ hxX)))
      exact (ha.and hb).mono fun z hz _ => hz
    · have ha : ∀ᶠ z : ℝ × P in 𝓝 (0, p), z.1 < |L z.2.1 z.2.2 2 - w| :=
        continuous_fst.continuousAt.eventually_lt
          (((hz.comp continuous_snd).sub continuous_const).abs).continuousAt
          (abs_pos.2 (sub_ne_zero.2 hw))
      exact ha.mono fun z hz h => absurd h (not_le.2 hz)
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ q ∈ K ×ˢ K, L q.1.1 q.1.2 2 = w + e → L q.2.1 q.2.2 2 = w + e →
      L q.2.1 q.2.2 0 = L q.1.1 q.1.2 0 → L q.2.1 q.2.2 = L q.1.1 q.1.2 := by
    refine (hK.prod hK).eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨⟨c, t⟩, c', t'⟩ := q
    by_cases hzt : L c t 2 = w
    swap
    · have ha : ∀ᶠ z : ℝ × P × P in 𝓝 (0, ((c, t), (c', t'))),
          L z.2.1.1 z.2.1.2 2 - z.1 ≠ w :=
        ((hz.comp (continuous_fst.comp continuous_snd)).sub
          continuous_fst).continuousAt.eventually_ne (by simpa using hzt)
      exact ha.mono fun z hz h => absurd (sub_eq_iff_eq_add.2 h) hz
    by_cases hzt' : L c' t' 2 = w
    swap
    · have ha : ∀ᶠ z : ℝ × P × P in 𝓝 (0, ((c, t), (c', t'))),
          L z.2.2.1 z.2.2.2 2 - z.1 ≠ w :=
        ((hz.comp (continuous_snd.comp continuous_snd)).sub
          continuous_fst).continuousAt.eventually_ne (by simpa using hzt')
      exact ha.mono fun z hz _ h => absurd (sub_eq_iff_eq_add.2 h) hz
    by_cases hxx : L c' t' 0 = L c t 0
    swap
    · have ha : ∀ᶠ z : ℝ × P × P in 𝓝 (0, ((c, t), (c', t'))),
          L z.2.2.1 z.2.2.2 0 - L z.2.1.1 z.2.1.2 0 ≠ 0 :=
        ((hx.comp (continuous_snd.comp continuous_snd)).sub
          (hx.comp (continuous_fst.comp continuous_snd))).continuousAt.eventually_ne
          (sub_ne_zero.2 hxx)
      exact ha.mono fun z hz _ _ h => absurd (sub_eq_zero.2 h) hz
    obtain ⟨hcc, k, hk⟩ := L.injective (hinj c t c' t' hq.1.2 hzt hq.2.2 hzt' hxx)
    obtain ⟨U, hU, hUi⟩ := exists_nhds_injOn_height L (hreg c t hzt)
    have hone : ∀ᶠ p : P in 𝓝 (c, t), p.1 = c ∧ p.2 ∈ U := by
      rw [nhds_prod_eq, nhds_discrete]
      exact ((eventually_pure.2 rfl : ∀ᶠ x in pure c, x = c).prod_mk hU)
    have htwo : ∀ᶠ p : P in 𝓝 (c', t'), p.1 = c ∧ p.2 - k * (2 * Real.pi) ∈ U := by
      rw [nhds_prod_eq, nhds_discrete]
      have hsub : ∀ᶠ u in 𝓝 t', u - k * (2 * Real.pi) ∈ U :=
        ((continuous_id.sub continuous_const).continuousAt (x := t'))
          (show U ∈ 𝓝 (t' - k * (2 * Real.pi)) by
            rwa [show t' - k * (2 * Real.pi) = t by linarith])
      exact ((eventually_pure.2 hcc : ∀ᶠ x in pure c', x = c).prod_mk hsub)
    have hboth : ∀ᶠ z : ℝ × P × P in 𝓝 (0, ((c, t), (c', t'))),
        (z.2.1.1 = c ∧ z.2.1.2 ∈ U) ∧ (z.2.2.1 = c ∧ z.2.2.2 - k * (2 * Real.pi) ∈ U) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (hone.prod_mk htwo).prod_inr (𝓝 0)
    refine hboth.mono fun z ⟨⟨e1, hu1⟩, e2, hu2⟩ hz1 hz2 _ => ?_
    have per : ∀ u : ℝ, L c (u - k * (2 * Real.pi)) = L c u := fun u => by
      rw [← zsmul_eq_mul]
      exact (L.periodic c).sub_zsmul_eq k
    have heq : z.2.2.2 - k * (2 * Real.pi) = z.2.1.2 := hUi hu2 hu1 (by
      show L c (z.2.2.2 - k * (2 * Real.pi)) 2 = L c z.2.1.2 2
      rw [per, ← e2, hz2, e2, ← e1, hz1])
    rw [e1, e2, ← heq, per]
  obtain ⟨δ, ⟨hδ : 0 < δ, h1', h2'⟩⟩ := (eventually_mem_nhdsWithin.and
    ((h1.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e, |e| ≤ δ → _ from by
      obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h2
      filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ e he
      exact h (by simpa [Real.dist_eq] using he.trans_lt hδ.2)))).exists
  refine ⟨δ, hδ, fun c t hCt hwt => ?_⟩
  obtain ⟨s, hs, hsL, hsd⟩ := exists_mem_Icc L c t
  have hp : ((c, s) : P) ∈ K := ⟨⟨mem_univ _, hs⟩, by simpa [hsL] using hCt⟩
  obtain ⟨hd', hx'⟩ := h1' (c, s) hp (by simpa [hsL] using hwt)
  refine ⟨hsd ▸ hd', fun x hxX => by simpa [hsL] using (hx' x hxX).le, fun c' t' hC' hz' hx0 => ?_⟩
  obtain ⟨s', hs', hsL', -⟩ := exists_mem_Icc L c' t'
  have hp' : ((c', s') : P) ∈ K := ⟨⟨mem_univ _, hs'⟩, by simpa [hsL'] using hC'⟩
  have h := h2' (L c t 2 - w) hwt ((c, s), (c', s')) ⟨hp, hp'⟩
    (by simp only; rw [hsL]; ring) (by simp only; rw [hsL', hz']; ring)
    (by simp only; rw [hsL, hsL', hx0])
  simpa [hsL, hsL'] using h

/-- A motion is injective. -/
theorem IsMotion.injective {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsMotion Φ) : Injective Φ := by
  obtain ⟨g, -, -, rfl, h, -⟩ := hΦ
  exact h 1

/-- **Windows in one band.** A motion carries the balls of disjointly embedded copies of space
to copies scaled by one number with centres at one height and far apart in the abscissa; in the
band of this height it leaves, beside what the balls hold, strands that are monotone in the
height and apart in the abscissa from the balls and from each other. -/
theorem exists_windowPosition {φ : Fin m → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ i, Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {a r : ℝ}
    (ha : 0 < a) (har : a ≤ r)
    (hin : ∀ i y c t, |y 2| ≤ a → φ i y = L c t → ‖y‖ ≤ r) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η M : ℝ)
      (ctr : Fin m → EuclideanSpace ℝ (Fin 3)), IsMotion Φ ∧ 0 < η ∧ (∀ i, ctr i 2 = M) ∧
        (Pairwise fun i j => 4 * η * r < |ctr i 0 - ctr j 0|) ∧
        (∀ i y, ‖y‖ ≤ 2 * r → Φ (φ i y) = ctr i + η • y) ∧
        ∀ c t, |Φ (L c t) 2 - M| ≤ η * (a / 2) →
          (∃ i y, ‖y‖ ≤ r ∧ |y 2| ≤ a / 2 ∧ φ i y = L c t) ∨
          (deriv (fun s => Φ (L c s)) t 2 ≠ 0 ∧ (∀ i, 2 * η * r < |Φ (L c t) 0 - ctr i 0|) ∧
            ∀ c' t', Φ (L c' t') 2 = Φ (L c t) 2 → Φ (L c' t') 0 = Φ (L c t) 0 →
              L c' t' = L c t) := by
  have hr : 0 < r := ha.trans_le har
  obtain ⟨Φ₁, ε, b, hΦ₁, hε, hb, hsep, hΦ₁φ⟩ := exists_isMotion_level hφ hd hr
  obtain ⟨L₁, hL₁, -⟩ := hΦ₁.exists_link L
  obtain ⟨w, hw, hreg⟩ := exists_regular_height L₁
    (show -(ε * a / 8) < ε * a / 8 by nlinarith [mul_pos hε ha])
  have hwabs : |w| ≤ ε * a / 8 := abs_le.2 ⟨hw.1.le, hw.2.le⟩
  have hεa : 0 < ε * a := mul_pos hε ha
  have hεar : ε * a ≤ ε * r := mul_le_mul_of_nonneg_left har hε.le
  set c₃ : Fin m → EuclideanSpace ℝ (Fin 3) := fun i => b i + w • upVector with hc₃
  have hc₃z : ∀ i, c₃ i 2 = w := fun i => by simp [hc₃, hb]
  have hc₃x : ∀ i, c₃ i 0 = b i 0 := fun i => by simp [hc₃]
  have hupn : ∀ x : ℝ, ‖x • upVector‖ = |x| := fun x => by simp [norm_smul]
  -- near a centre there is only what the chart shows
  have hchart : ∀ i y, ‖y‖ ≤ 4 * r → Φ₁ (φ i y) = c₃ i + (ε • y - w • upVector) := fun i y hy => by
    rw [hΦ₁φ i y hy, hc₃]
    module
  set F : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, closedBall (c₃ i) (13 / 5 * ε * r)
  have hF : IsClosed F := isClosed_iUnion_of_finite fun i => isClosed_closedBall
  have hball : ∀ i c t, ‖L₁ c t - c₃ i‖ ≤ 13 / 5 * ε * r →
      |L₁ c t 2 - w| ≤ 3 / 4 * (ε * a) →
      ∃ y, φ i y = L c t ∧ ‖y‖ ≤ r ∧ L₁ c t = c₃ i + (ε • y - w • upVector) ∧
        ‖L₁ c t - c₃ i‖ ≤ 9 / 8 * (ε * r) ∧ L₁ c t 2 - w = ε * y 2 - w := by
    intro i c t hd' hz
    set v := L₁ c t - c₃ i with hv
    set y := ε⁻¹ • (v + w • upVector) with hy
    have hεy : ε • y = v + w • upVector := smul_inv_smul₀ hε.ne' _
    have hn : ε * ‖y‖ ≤ 13 / 5 * ε * r + ε * a / 8 := by
      rw [← abs_of_pos hε, ← Real.norm_eq_abs, ← norm_smul, hεy, Real.norm_eq_abs, abs_of_pos hε]
      exact (norm_add_le _ _).trans (add_le_add hd' ((hupn w).le.trans hwabs))
    have hy4 : ‖y‖ ≤ 4 * r := le_of_mul_le_mul_left (by nlinarith) hε
    have heq : φ i y = L c t := hΦ₁.injective (by
      rw [hchart i y hy4, hεy, ← hL₁, hv]
      abel)
    have hv2 : v 2 = L₁ c t 2 - w := by simp [hv, hc₃z]
    have hεy2 : ε * y 2 = L₁ c t 2 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hεy
      simpa [hv2] using this
    have hy2 : |y 2| ≤ a := by
      refine le_of_mul_le_mul_left ?_ hε
      rw [← abs_of_pos hε, ← abs_mul, hεy2, abs_of_pos hε]
      have := abs_sub_abs_le_abs_sub (L₁ c t 2) w
      linarith
    have hyr := hin i y c t hy2 heq
    have hv' : v = ε • y - w • upVector := by rw [hεy]; abel
    refine ⟨y, heq, hyr, by rw [← hv', hv]; abel, ?_, by rw [hεy2]⟩
    rw [hv']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε.le, hupn]
    nlinarith
  obtain ⟨Φ₂, hΦ₂, hfix, hkeep, havoid, hinj₂⟩ := exists_isMotion_spread
    ((finite_level L₁ hreg).subset sdiff_subset :
      ({p | ∃ c t, p = L₁ c t ∧ L₁ c t 2 = w} \ F).Finite)
    hF disjoint_sdiff_left (finite_range fun i => c₃ i 0)
  obtain ⟨L₂, hL₂, -⟩ := hΦ₂.exists_link L₁
  have hL₂z : ∀ c, (fun s => L₂ c s 2) = fun s => L₁ c s 2 := fun c => by
    funext s
    rw [hL₂, hkeep]
  have hsame : ∀ i c t, ‖L₂ c t - c₃ i‖ ≤ 13 / 5 * ε * r → L₁ c t = L₂ c t := fun i c t h => by
    have := hfix (L₂ c t) (mem_iUnion.2 ⟨i, mem_closedBall_iff_norm.2 h⟩)
    exact (hΦ₂.injective (this.trans (hL₂ c t))).symm
  set C : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, 5 / 2 * ε * r ≤ ‖p - c₃ i‖}
  have hCc : IsClosed C := by
    rw [show C = ⋂ i, {p | 5 / 2 * ε * r ≤ ‖p - c₃ i‖} by ext; simp [C]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have hout : ∀ c t, L₂ c t ∈ C → L₂ c t 2 = w →
      L₁ c t ∈ {p | ∃ c t, p = L₁ c t ∧ L₁ c t 2 = w} \ F := by
    intro c t hC hz
    have hz1 : L₁ c t 2 = w := (congrFun (hL₂z c) t).symm.trans hz
    refine ⟨⟨c, t, rfl, hz1⟩, fun hmem => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    rw [mem_closedBall_iff_norm] at hi
    have he : L₂ c t = L₁ c t := by rw [hL₂, hfix _ hmem]
    obtain ⟨y, -, -, -, h, -⟩ := hball i c t hi (by
      rw [hz1, sub_self, abs_zero]
      positivity)
    have := hC i
    rw [he] at this
    nlinarith
  obtain ⟨δ, hδ, hmargin⟩ := exists_band_margin L₂ hCc (finite_range fun i => c₃ i 0)
    (w := w) (fun c t h => by
      simpa only [hL₂z] using hreg c t ((congrFun (hL₂z c) t).symm.trans h))
    (fun c t hC hz => by rw [hL₂]; exact havoid _ (hout c t hC hz))
    (fun c t c' t' hC hz hC' hz' hx => by
      rw [hL₂, hL₂] at hx ⊢
      rw [hinj₂ (hout c' t' hC' hz') (hout c t hC hz) hx])
  set η₀ := min 1 (δ / (4 * (ε * r)))
  have hεr : 0 < ε * r := mul_pos hε hr
  have hη₀ : 0 < η₀ := lt_min one_pos (div_pos hδ (by positivity))
  have hη₀1 : η₀ ≤ 1 := min_le_left _ _
  have hη₀δ : η₀ * (4 * (ε * r)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hfar : ∀ i j, i ≠ j → 15 * ε * r < ‖c₃ i - c₃ j‖ := fun i j hij => by
    refine (hsep hij).trans_le ?_
    rw [← hc₃x, ← hc₃x, ← PiLp.sub_apply, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  obtain ⟨Φ₃, hΦ₃, hsmall, hfix₃, hray⟩ := exists_isMotion_shrink_all c₃ (R₁ := 11 / 5 * ε * r)
    (R₂ := 12 / 5 * ε * r) hη₀ hη₀1 (by positivity) (by nlinarith)
    (fun i j hij => by nlinarith [hfar i j hij])
  set Φ := Φ₃ ∘ Φ₂ ∘ Φ₁
  have hΦL : ∀ c t, Φ (L c t) = Φ₃ (L₂ c t) := fun c t => by rw [hL₂, hL₁]; rfl
  have hval : ∀ i y, ‖y‖ ≤ 2 * r →
      Φ (φ i y) = (c₃ i - (η₀ * w) • upVector) + (η₀ * ε) • y := fun i y hy => by
    have hn : ‖ε • y - w • upVector‖ ≤ 17 / 8 * (ε * r) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hε.le, hupn]
      nlinarith
    simp only [Φ, comp_apply]
    rw [hchart i y (by linarith), hfix _ (mem_iUnion.2 ⟨i, mem_closedBall_iff_norm.2 (by
      rw [add_sub_cancel_left]; nlinarith)⟩), hsmall i _ (by nlinarith)]
    module
  have hband' : ∀ c t, |Φ (L c t) 2 - (w - η₀ * w)| ≤ η₀ * ε * (a / 2) →
      |Φ₃ (L₂ c t) 2 - w| ≤ η₀ * (5 / 8 * (ε * a)) := fun c t hband => by
    rw [← hΦL]
    have h : Φ (L c t) 2 - w = (Φ (L c t) 2 - (w - η₀ * w)) + -(η₀ * w) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hη₀]
    nlinarith [mul_le_mul_of_nonneg_left hwabs hη₀.le]
  have hinner : ∀ c t, L₂ c t ∉ C → |Φ (L c t) 2 - (w - η₀ * w)| ≤ η₀ * ε * (a / 2) →
      ∃ i y, ‖y‖ ≤ r ∧ |y 2| ≤ a / 2 ∧ φ i y = L c t ∧
        Φ (L c t) = (c₃ i - (η₀ * w) • upVector) + (η₀ * ε) • y := fun c t hC hband => by
    obtain ⟨i, hi⟩ : ∃ i, ‖L₂ c t - c₃ i‖ < 5 / 2 * ε * r := by
      simpa [C] using hC
    have hv : |L₂ c t 2 - w| ≤ 5 / 8 * (ε * a) := by
      by_cases hi' : ‖L₂ c t - c₃ i‖ < 12 / 5 * ε * r
      · obtain ⟨k, hk, hΦk⟩ := hray i _ hi'
        rw [add_sub_cancel] at hΦk
        have h := hband' c t hband
        rw [hΦk] at h
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc₃z,
          add_sub_cancel_left, abs_mul, abs_of_pos (hη₀.trans_le hk)] at h
        exact le_of_mul_le_mul_left
          ((mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans h) hη₀
      · have h := hband' c t hband
        rw [hfix₃ _ fun j => ?_] at h
        · exact h.trans (mul_le_of_le_one_left (by positivity) hη₀1)
        by_cases hij : i = j
        · exact hij ▸ not_lt.1 hi'
        · linarith [hfar i j hij, norm_sub_le_norm_sub_add_norm_sub (c₃ i) (L₂ c t) (c₃ j),
            norm_sub_rev (c₃ i) (L₂ c t)]
    have hle : ‖L₂ c t - c₃ i‖ ≤ 13 / 5 * ε * r := by linarith
    have he := hsame i c t hle
    obtain ⟨y, hy, hyr, -⟩ := hball i c t (he ▸ hle) (by rw [he]; linarith)
    have hΦy := hval i y (by linarith)
    rw [hy] at hΦy
    refine ⟨i, y, hyr, ?_, hy, hΦy⟩
    rw [hΦy] at hband
    simp [hc₃z, abs_mul, abs_of_pos hη₀, abs_of_pos hε] at hband
    exact le_of_mul_le_mul_left hband (mul_pos hη₀ hε)
  refine ⟨Φ, η₀ * ε, w - η₀ * w, fun i => c₃ i - (η₀ * w) • upVector,
    hΦ₃.comp (hΦ₂.comp hΦ₁), mul_pos hη₀ hε, fun i => by simp [hc₃z],
    fun i j hij => ?_, hval, fun c t hband => ?_⟩
  · have := hsep hij
    have := mul_le_mul_of_nonneg_right hη₀1 hεr.le
    simp [hc₃x]
    nlinarith
  by_cases hC : L₂ c t ∈ C
  · refine Or.inr ?_
    have hR₂ : ∀ p ∈ C, ∀ i, 12 / 5 * ε * r ≤ ‖p - c₃ i‖ := fun p hp i => by linarith [hp i]
    have hmove : ∀ p ∈ C, Φ₃ p = p := fun p hp => hfix₃ p (hR₂ p hp)
    have hb' := hband' c t hband
    rw [hmove _ hC] at hb'
    have hδ' : η₀ * (5 / 8 * (ε * a)) ≤ δ :=
      (mul_le_mul_of_nonneg_left (by linarith) hη₀.le).trans hη₀δ
    obtain ⟨hder, hxd, huniq⟩ := hmargin c t hC (hb'.trans hδ')
    have hx₂ : ∀ i, 2 * (η₀ * ε) * r < |Φ (L c t) 0 - (c₃ i - (η₀ * w) • upVector) 0| := fun i => by
      rw [hΦL, hmove _ hC]
      have := hxd (c₃ i 0) ⟨i, rfl⟩
      simp
      nlinarith
    refine ⟨?_, hx₂, fun c' t' hz hx => ?_⟩
    · have hev : (fun s => Φ (L c s)) =ᶠ[𝓝 t] fun s => L₂ c s := by
        have ho : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ i, 12 / 5 * ε * r < ‖p - c₃ i‖} := by
          rw [ofPred_forall]
          exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
        filter_upwards [(L₂.contMDiff c).continuous.continuousAt
          (ho.mem_nhds fun i => by linarith [hC i])] with s hs
        rw [hΦL, hfix₃ _ fun i => (hs i).le]
      rw [hev.deriv_eq, deriv_height]
      exact hder
    by_cases hC' : L₂ c' t' ∈ C
    · rw [hΦL, hΦL, hmove _ hC, hmove _ hC'] at hz hx
      have h := huniq c' t' hC' hz hx
      rw [hL₂, hL₂, hL₁, hL₁] at h
      exact hΦ₁.injective (hΦ₂.injective h)
    · exfalso
      obtain ⟨i, y, hyr, -, -, hΦy⟩ := hinner c' t' hC' (by rw [hz]; exact hband)
      have h := hx₂ i
      rw [← hx, hΦy] at h
      simp [abs_mul, abs_of_pos hη₀, abs_of_pos hε] at h
      have h0 : |y 0| ≤ r := (PiLp.norm_apply_le y 0).trans hyr
      nlinarith [mul_pos hη₀ hε]
  · obtain ⟨i, y, hyr, hy2, hy, -⟩ := hinner c t hC hband
    exact Or.inl ⟨i, y, hyr, hy2, hy⟩

end SkeinStructure.NullType

end
