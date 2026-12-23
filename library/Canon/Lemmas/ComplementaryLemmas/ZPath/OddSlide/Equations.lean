/-
Coorientations in a handle slide of dimension three.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.FiberDetForm
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide.Lines

/-!
# Equations of the descending and the ascending manifolds

In the family of dimension three we give functions that vanish on the descending and the ascending
manifolds of the critical points. Their derivatives give coorientations.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath

theorem detForm_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {L : V →L[ℝ] Fin k → ℝ} {v : Fin k → V} (h : 0 < detForm L v) : detForm L ≠ 0 := fun h0 ↦ by
  simp [h0] at h

namespace OddSlide

/-- The form `a dt + b dx + c dw + d dv`. -/
def cov (a b c d : ℝ) : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ) + lin b c d ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)

theorem cov_apply (a b c d : ℝ) (v : ℝ × (Fin 3 → ℝ)) :
    cov a b c d v = a * v.1 + b * v.2 0 + c * v.2 1 + d * v.2 2 := by
  simp [cov, lin, add_assoc]

/-- A function that vanishes on the descending manifold of `(0, 0, 0)`. -/
def gD (z : ℝ × (Fin 3 → ℝ)) : ℝ := 6 * (1 - z.2 0) * z.2 1 -
  z.1 * (3 * z.2 0 - 2 * z.2 0 ^ 2) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)

/-- A function that vanishes on the ascending manifold of `(1, 0, 0)`. -/
def gA (z : ℝ × (Fin 3 → ℝ)) : ℝ := 6 * z.2 0 * z.2 1 +
  z.1 * (1 + z.2 0 - 2 * z.2 0 ^ 2) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)

/-- The derivative of `gD`. -/
def gD' (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  cov (-((3 * z.2 0 - 2 * z.2 0 ^ 2) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)))
    (-(6 * z.2 1) - z.1 * (3 - 4 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2) +
      2 * z.1 * (3 * z.2 0 - 2 * z.2 0 ^ 2) * z.2 0 * z.2 1 ^ 2)
    (6 * (1 - z.2 0) + 2 * z.1 * (3 * z.2 0 - 2 * z.2 0 ^ 2) * z.2 0 ^ 2 * z.2 1) 0

/-- The derivative of `gA`. -/
def gA' (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  cov ((1 + z.2 0 - 2 * z.2 0 ^ 2) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2))
    (6 * z.2 1 + z.1 * (1 - 4 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2) -
      2 * z.1 * (1 + z.2 0 - 2 * z.2 0 ^ 2) * z.2 0 * z.2 1 ^ 2)
    (6 * z.2 0 - 2 * z.1 * (1 + z.2 0 - 2 * z.2 0 ^ 2) * z.2 0 ^ 2 * z.2 1) 0

theorem hasFDerivAt_fst (z : ℝ × (Fin 3 → ℝ)) :
    HasFDerivAt (fun z : ℝ × (Fin 3 → ℝ) ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)) z :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt

theorem hasFDerivAt_coord (i : Fin 3) (z : ℝ × (Fin 3 → ℝ)) :
    HasFDerivAt (fun z : ℝ × (Fin 3 → ℝ) ↦ z.2 i)
      (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)) z :=
  (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt

theorem hasFDerivAt_gD (z : ℝ × (Fin 3 → ℝ)) : HasFDerivAt gD (gD' z) z := by
  have ht := hasFDerivAt_fst z
  have hx := hasFDerivAt_coord 0 z
  have hw := hasFDerivAt_coord 1 z
  refine ((((hx.const_sub 1).const_mul 6).mul hw).sub ((ht.mul ((hx.const_mul 3).sub
    ((hx.pow 2).const_mul 2))).mul (((hx.pow 2).mul (hw.pow 2)).const_sub 1))).congr_fderiv ?_
  ext v
  · simp [gD', cov]
    ring
  · simp [gD', cov, lin]
    ring

theorem hasFDerivAt_gA (z : ℝ × (Fin 3 → ℝ)) : HasFDerivAt gA (gA' z) z := by
  have ht := hasFDerivAt_fst z
  have hx := hasFDerivAt_coord 0 z
  have hw := hasFDerivAt_coord 1 z
  refine (((hx.const_mul 6).mul hw).add ((ht.mul ((hx.const_add 1).sub
    ((hx.pow 2).const_mul 2))).mul (((hx.pow 2).mul (hw.pow 2)).const_sub 1))).congr_fderiv ?_
  ext v
  · simp [gA', cov]
    ring
  · simp [gA', cov, lin]
    ring

/-- Equations of the tangent spaces of the descending manifold of a critical point. -/
def eqD (y : Fin 3 → ℝ) (z : ℝ × (Fin 3 → ℝ)) : ℕ → ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ
  | 0 => if y 0 = 0 then gD' z else cov 0 1 0 0
  | 1 => if y 1 = 0 then cov 0 0 0 1 else cov 0 0 1 0
  | _ => cov 0 0 0 1

/-- Equations of the tangent spaces of the ascending manifold of a critical point. -/
def eqA (y : Fin 3 → ℝ) (z : ℝ × (Fin 3 → ℝ)) (_ : ℕ) : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  if y 0 = 0 then cov 0 1 0 0 else -gA' z

theorem continuous_eqD (y : Fin 3 → ℝ) (k : ℕ) :
    Continuous fun z ↦ ContinuousLinearMap.pi fun j : Fin k ↦ eqD y z j := by
  refine continuous_clm_apply.2 fun v ↦ continuous_pi fun ⟨j, _⟩ ↦ ?_
  change Continuous fun z ↦ eqD y z j v
  rcases j with _ | _ | j <;> simp only [eqD] <;> try split_ifs
  all_goals
    simp only [gD', cov_apply]
    fun_prop

theorem continuous_eqA (y : Fin 3 → ℝ) (k : ℕ) :
    Continuous fun z ↦ ContinuousLinearMap.pi fun j : Fin k ↦ eqA y z j := by
  refine continuous_clm_apply.2 fun v ↦ continuous_pi fun j ↦ ?_
  change Continuous fun z ↦ eqA y z j v
  simp only [eqA]
  split_ifs <;> simp only [gA', cov_apply, neg_apply] <;> fun_prop

/-- The functions with the derivatives `eqD`. -/
def funD (y : Fin 3 → ℝ) (z : ℝ × (Fin 3 → ℝ)) : ℕ → ℝ
  | 0 => if y 0 = 0 then gD z else z.2 0 - 1
  | 1 => if y 1 = 0 then z.2 2 else z.2 1 - y 1
  | _ => z.2 2

/-- The functions with the derivatives `eqA`. -/
def funA (y : Fin 3 → ℝ) (z : ℝ × (Fin 3 → ℝ)) (_ : ℕ) : ℝ := if y 0 = 0 then z.2 0 else -gA z

theorem hasFDerivAt_funD (y : Fin 3 → ℝ) (k : ℕ) (z : ℝ × (Fin 3 → ℝ)) :
    HasFDerivAt (fun z ↦ fun j : Fin k ↦ funD y z j)
      (ContinuousLinearMap.pi fun j : Fin k ↦ eqD y z j) z := by
  have h (i : Fin 3) (c : ℝ) : HasFDerivAt (fun z : ℝ × (Fin 3 → ℝ) ↦ z.2 i - c)
      (cov 0 (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0)) z := by
    refine ((hasFDerivAt_coord i z).sub_const c).congr_fderiv ?_
    ext v
    · simp [cov]
    · fin_cases i <;> simp [cov, lin]
  have h2 : HasFDerivAt (fun z : ℝ × (Fin 3 → ℝ) ↦ z.2 2) (cov 0 0 0 1) z := by
    simpa using h 2 0
  refine hasFDerivAt_pi.2 fun ⟨j, _⟩ ↦ ?_
  change HasFDerivAt (fun z ↦ funD y z j) (eqD y z j) z
  rcases j with _ | _ | j <;> simp only [eqD, funD]
  · split_ifs
    exacts [hasFDerivAt_gD z, by simpa using h 0 1]
  · split_ifs
    exacts [h2, by simpa using h 1 (y 1)]
  · exact h2

theorem hasFDerivAt_funA (y : Fin 3 → ℝ) (k : ℕ) (z : ℝ × (Fin 3 → ℝ)) :
    HasFDerivAt (fun z ↦ fun j : Fin k ↦ funA y z j)
      (ContinuousLinearMap.pi fun j : Fin k ↦ eqA y z j) z := by
  refine hasFDerivAt_pi.2 fun j ↦ ?_
  change HasFDerivAt (fun z ↦ funA y z j) (eqA y z j) z
  simp only [eqA, funA]
  split_ifs
  · refine (hasFDerivAt_coord 0 z).congr_fderiv ?_
    ext v <;> simp [cov, lin]
  · exact (hasFDerivAt_gA z).neg

/-- The point of a critical locus. -/
def pt (p : Set Tot) : Fin 3 → ℝ :=
  open scoped Classical in if h : p.Nonempty then h.some.2 else 0

theorem pt_eq (y : Fin 3 → ℝ) : pt {z | z.2 = y} = y := by
  have h : {z : Tot | z.2 = y}.Nonempty := ⟨⟨0, y⟩, rfl⟩
  exact (dif_pos h).trans h.some_mem

theorem exists_locus {p : Set Tot} (hp : IsCriticalLocus f p) :
    pt p ∈ crit ∧ p = {z | z.2 = pt p} := by
  obtain ⟨y, hy, rfl⟩ :=
    (HandleSlide.isCriticalLocus_iff isSlide.countable mem_fiberwiseCriticalSet_iff).1 hp
  rw [pt_eq]
  exact ⟨hy, rfl⟩

theorem morseIndex_eq {p : Set Tot} (hp : IsCriticalLocus f p) {i : ℕ}
    (hi : ∀ x ∈ p, morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f x.proj) (trivializationCoord x) = i) :
    ind (pt p) = i := by
  obtain ⟨h, hp'⟩ := exists_locus hp
  exact (morseIndex_fiberRep 0 h).symm.trans
    (hi ⟨0, pt p⟩ (hp'.ge (show (⟨0, pt p⟩ : Tot).2 = pt p from rfl)))

/-- Vectors of the fibre that are normal to the descending manifold of a critical point. -/
def normal (y : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => if y 0 = 0 then ![0, 1, 0] else ![1, 0, 0]
  | 1 => if y 1 = 0 then ![0, 0, 1] else ![0, 1, 0]
  | _ => ![0, 0, 1]

theorem descending_spec {y : Fin 3 → ℝ} (hy : y ∈ crit) {z : ℝ × (Fin 3 → ℝ)}
    (hz : (⟨z.1, z.2⟩ : Tot) ∈ descendingManifold ξ {z | z.2 = y}) {k : ℕ} (hk : k = 3 - ind y) :
    (fun j : Fin k ↦ funD y z j) = 0 ∧
      0 < detForm (ContinuousLinearMap.pi fun j : Fin k ↦ eqD y z j) fun j ↦ (0, normal y j) := by
  simp only [crit, mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | hy
  · obtain ⟨hs, hx, h, h2⟩ := mem_descendingManifold_zero.1 hz
    obtain rfl : k = 2 := by simpa [ind] using hk
    refine ⟨funext (Fin.forall_fin_two.2 ⟨?_, by simp [funD, h2]⟩), ?_⟩
    · simp [funD, gD]
      linear_combination h
    · rw [detForm_apply, Matrix.det_fin_two]
      simp [eqD, gD', cov_apply, normal]
      have hx1 := sub_pos.2 hx.2
      have hx3 : 0 < 3 - 2 * z.2 0 := by linarith
      have hx0 := hx.1
      have htw : 0 ≤ z.1 * z.2 1 := by
        refine (mul_nonneg_iff_of_pos_left (show 0 < 6 * (1 - z.2 0) by positivity)).1 ?_
        have : 0 ≤ z.1 ^ 2 * (z.2 0 * (3 - 2 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)) := by
          positivity
        linear_combination this - z.1 * h
      have : 0 ≤ 2 * (z.1 * z.2 1) * (z.2 0 * (3 - 2 * z.2 0)) * z.2 0 ^ 2 := by positivity
      linarith
  · obtain ⟨h0, h1, h2⟩ := mem_descendingManifold_one.1 hz
    obtain rfl : k = 2 := by simpa [ind] using hk
    refine ⟨funext (Fin.forall_fin_two.2 ⟨?_, by simp [funD, h2]⟩), ?_⟩
    · simp [funD, h0]
    · rw [detForm_apply, Matrix.det_fin_two]
      simp [eqD, cov_apply, normal]
  · have he : ∃ e : ℝ, e ^ 2 = 1 ∧ y = ![1, e, 0] := by
      rcases hy with rfl | rfl
      exacts [⟨1, by norm_num, rfl⟩, ⟨-1, by norm_num, rfl⟩]
    obtain ⟨e, he, rfl⟩ := he
    have he0 : e ≠ 0 := by rintro rfl; norm_num at he
    have h := eq_of_mem_descendingManifold he hz
    obtain rfl : k = 3 := by simpa [ind, he0] using hk
    refine ⟨funext (forall_three.2 ⟨?_, ?_, ?_⟩), ?_⟩
    · simp [funD, h]
    · simp [funD, h, he0]
    · simp [funD, h]
    · rw [detForm_apply, Matrix.det_fin_three]
      simp [eqD, cov_apply, normal, he0]

theorem ascending_spec {y : Fin 3 → ℝ} (hy : y ∈ crit) {z : ℝ × (Fin 3 → ℝ)}
    (hz : (⟨z.1, z.2⟩ : Tot) ∈ ascendingManifold ξ {z | z.2 = y}) {k : ℕ} (hk : k = ind y) :
    (fun j : Fin k ↦ funA y z j) = 0 ∧ ∃ v : Fin k → Fin 3 → ℝ,
      0 < detForm (ContinuousLinearMap.pi fun j : Fin k ↦ eqA y z j) fun j ↦ (0, v j) := by
  simp only [crit, mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | hy
  · have h := mem_ascendingManifold_zero.1 hz
    obtain rfl : k = 1 := by simpa [ind] using hk
    refine ⟨funext fun j ↦ ?_, ![![1, 0, 0]], ?_⟩
    · simp [funA, show z.2 0 = 0 from h]
    · rw [detForm_apply, Matrix.det_fin_one]
      simp [eqA, cov_apply]
  · obtain ⟨hs, hx, h⟩ := mem_ascendingManifold_one.1 hz
    obtain rfl : k = 1 := by simpa [ind] using hk
    refine ⟨funext fun j ↦ ?_, ![![0, -1, 0]], ?_⟩
    · simp [funA, gA]
      linear_combination -h
    · rw [detForm_apply, Matrix.det_fin_one]
      simp [eqA, gA', cov_apply]
      have hx1 := sub_nonneg.2 hx.2
      have hx0 := hx.1
      have htw : 0 ≤ -(z.1 * z.2 1) := by
        refine (mul_nonneg_iff_of_pos_left (show 0 < 6 * z.2 0 by positivity)).1 ?_
        have : 0 ≤ z.1 ^ 2 * ((1 - z.2 0) * (1 + 2 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)) := by
          positivity
        linear_combination this + z.1 * h
      have : 0 ≤ 2 * -(z.1 * z.2 1) * ((1 - z.2 0) * (1 + 2 * z.2 0)) * z.2 0 ^ 2 := by positivity
      linarith
  · obtain rfl : k = 0 := by rcases hy with rfl | rfl <;> simpa [ind] using hk
    refine ⟨Subsingleton.elim _ _, ![], ?_⟩
    rw [detForm_apply, Matrix.det_isEmpty]
    exact one_pos

/-- The saddles and the minima. -/
theorem crit_cases {y : Fin 3 → ℝ} (hy : y ∈ crit) :
    (y = ![0, 0, 0] ∨ y = ![1, 0, 0]) ∧ ind y = 1 ∨ ∃ e : ℝ, e ^ 2 = 1 ∧ y = ![1, e, 0] := by
  simp only [crit, mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  exacts [.inl ⟨.inl rfl, by simp [ind]⟩, .inl ⟨.inr rfl, by simp [ind]⟩,
    .inr ⟨1, by norm_num, rfl⟩, .inr ⟨-1, by norm_num, rfl⟩]

theorem isIIPoint {t : ℝ} {w : Fin 3 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ HandleSlide.α t w p q i) :
    t = 0 ∧ w 0 ∈ Ioo 0 1 ∧ w = ![w 0, 0, 0] ∧ p = locus 0 0 ∧ q = locus 1 0 ∧ i = 1 := by
  obtain ⟨-, hp, hq, hpi, hqi, ⟨hD, hA⟩, hc⟩ := h
  replace hc : w ∉ crit := fun h ↦ hc ((mem_fiberwiseCriticalSet_iff _).2 h)
  replace hpi := morseIndex_eq hp hpi
  replace hqi := morseIndex_eq hq hqi
  obtain ⟨hy, hp⟩ := exists_locus hp
  obtain ⟨hy', hq⟩ := exists_locus hq
  generalize pt p = y at *
  generalize pt q = y' at *
  subst hp hq
  change (⟨t, w⟩ : Tot) ∈ _ at hD
  change (⟨t, w⟩ : Tot) ∈ _ at hA
  rcases crit_cases hy with ⟨hy0, hi⟩ | ⟨e, he, rfl⟩
  · have hi1 : i = 1 := hpi.symm.trans hi
    rcases crit_cases hy' with ⟨hy0', hi'⟩ | ⟨e', he', rfl⟩
    · rcases hy0 with rfl | rfl <;> rcases hy0' with rfl | rfl
      · obtain ⟨hs, hx, h, h2⟩ := mem_descendingManifold_zero.1 hD
        have h0 := mem_ascendingManifold_zero.1 hA
        refine absurd (mem_crit_iff.2 ⟨.inl ⟨h0, ?_⟩, h2⟩) hc
        rw [h0] at h
        simpa using h
      · obtain ⟨hs, hx, h, h2⟩ := mem_descendingManifold_zero.1 hD
        obtain ⟨-, hx', h'⟩ := mem_ascendingManifold_one.1 hA
        have ht : t * (1 - w 0 ^ 2 * w 1 ^ 2) = 0 := by
          linear_combination (-w 0) * h + (1 - w 0) * h'
        have ht : t = 0 := (mul_eq_zero.1 ht).resolve_right hs.ne'
        rw [ht] at h'
        exact ⟨ht, ⟨hx'.1, hx.2⟩, funext (forall_three.2 ⟨rfl, by simpa [hx'.1.ne'] using h', h2⟩),
          rfl, rfl, hi1⟩
      · obtain ⟨h1, -⟩ := mem_descendingManifold_one.1 hD
        have h0 := mem_ascendingManifold_zero.1 hA
        exact absurd (h0.symm.trans h1) zero_ne_one
      · obtain ⟨h1, -, h2⟩ := mem_descendingManifold_one.1 hD
        obtain ⟨-, -, h⟩ := mem_ascendingManifold_one.1 hA
        refine absurd (mem_crit_iff.2 ⟨.inr ⟨h1, .inl ?_⟩, h2⟩) hc
        rw [h1] at h
        simpa using h
    · have : e' ≠ 0 := by rintro rfl; norm_num at he'
      simp [ind, this] at hqi
      exact absurd (hqi.trans hi1) zero_ne_one
  · exact absurd ((eq_of_mem_descendingManifold he hD).symm ▸ hy) hc

theorem isCoorientationD {p : Set Tot} (hp : IsCriticalLocus f p) :
    IsCoorientationAlongPullback HandleSlide.α (descendingManifold ξ p) fun z ↦
      detForm (ContinuousLinearMap.pi fun j : Fin (3 - ind (pt p)) ↦ eqD (pt p) z j) := by
  obtain ⟨hy, hp⟩ := exists_locus hp
  refine isCoorientationAlongPullback_detForm (by norm_num [HandleSlide.α])
    (hasFDerivAt_funD (pt p) _) (continuous_eqD (pt p) _) fun z _ hz ↦ ?_
  rw [hp] at hz
  obtain ⟨h, hv⟩ := descending_spec hy hz rfl
  exact ⟨h, detForm_ne_zero hv⟩

theorem isCoorientationA {p : Set Tot} (hp : IsCriticalLocus f p) :
    IsCoorientationAlongPullback HandleSlide.α (ascendingManifold ξ p) fun z ↦
      detForm (ContinuousLinearMap.pi fun j : Fin (ind (pt p)) ↦ eqA (pt p) z j) := by
  obtain ⟨hy, hp⟩ := exists_locus hp
  refine isCoorientationAlongPullback_detForm (by norm_num [HandleSlide.α])
    (hasFDerivAt_funA (pt p) _) (continuous_eqA (pt p) _) fun z _ hz ↦ ?_
  rw [hp] at hz
  obtain ⟨h, v, hv⟩ := ascending_spec hy hz rfl
  exact ⟨h, detForm_ne_zero hv⟩

end OddSlide

end ComplementaryLemmas.ZPath
